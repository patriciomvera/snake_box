import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2539143 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16241279000) (lf 90119) (lf 90119)) (lf 10773348927599370633250) (lf 869298094524989600) (lf 16175177901)) (node (node (lf 43432789794827) (lf 11677769774) (lf 43432789794827) (lf 43432789794827)) (lf 7315234859) (lf 6241787981) (lf 1693419987324829752)) (node (node (lf 10182981059645553156114) (lf 131956428636256) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 32439284441139) (lf 5973385299) (lf 3506479)) (node (lf 846764701413228684) (lf 66524279021593) (lf 1585320401323032608) (lf 3211625))) (node (node (node (lf 4764852231) (lf 131951865233436) (lf 4764852231) (lf 4764852231)) (lf 56628540203047) (lf 1630279) (lf 132506990543024)) (node (node (lf 113810124955787) (lf 133053121708086) (lf 113810124955787) (lf 113810124955787)) (lf 1360113478899417126) (lf 114363102445710) (lf 1933500)) (node (node (lf 47832446984199) (lf 136355683172466) (lf 47832446984199) (lf 47832446984199)) (lf 1482805) (lf 1540279456911474758) (lf 3440961)) (node (lf 720663361889681550) (lf 3959840795) (lf 1941733) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 133051511095326) (lf 40133852274697) (lf 40133852274697)) (lf 8486322021408760414342) (lf 1035941177416278150) (lf 134706483585203)) (node (node (lf 97316511015053) (lf 123158187999296) (lf 97316511015053) (lf 97316511015053)) (lf 35737416622121) (lf 132505178595533) (lf 3391755)) (node (lf 17044376608787) (lf 12685058197) (lf 66526426882121) (lf 3359055)) (node (lf 18143888220177) (lf 35738221977629) (lf 1908841) (lf 86871082516496))) (node (node (node (lf 13624369291) (lf 15033720928) (lf 13624369291) (lf 13624369291)) (lf 1400875) (lf 14027399305) (lf 2040051)) (node (node (lf 1812127763) (lf 13825253454) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 8265082710607389065360) (lf 3490079)) (node (lf 10671579283) (lf 12282388631) (lf 1117012018962530504) (lf 3440993)) (node (lf 106113677893777) (lf 12953559197) (lf 9150666052579048063176) (lf 10469212184)))) (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (lf 1417385) (lf 106115221553312) (lf 16175177901)) (node (node (lf 43433863536647) (lf 133052584837166) (lf 43433863536647) (lf 43433863536647)) (lf 11879686315) (lf 15906480331) (lf 16711884985)) (node (node (lf 1237015) (lf 15436914790) (lf 1237015) (lf 1237015)) (lf 63225610002451) (lf 6241853525) (lf 3309875)) (node (lf 18144022454287) (lf 136902151184565) (lf 15101198496) (lf 3285391))) (node (node (node (lf 10134560903) (lf 10940039198) (lf 10134560903) (lf 10134560903)) (lf 88859811084653856798556166) (lf 47834057990151) (lf 7852679267)) (node (node (lf 113811198697607) (lf 113262180548666) (lf 113811198697607) (lf 113811198697607)) (lf 97318524510351) (lf 62127843434573) (lf 3187075)) (node (lf 100615985488007) (lf 7852171315) (lf 14564384979) (lf 3547567)) (node (lf 87421510402190) (lf 103916399648923) (lf 1612345848116297798) (lf 3473785))) (node (node (node (lf 1812062219) (lf 12214255651) (lf 1812062219) (lf 1812062219)) (lf 3825606697) (lf 5973286983) (lf 1099011914909499570)) (node (node (lf 114910844559501) (lf 131954281152576) (lf 114910844559501) (lf 114910844559501)) (lf 62126769446959) (lf 114912858284177) (lf 3178773)) (node (lf 32437673615371) (lf 1499191) (lf 66526963769417) (lf 3539279)) (node (lf 53328528777233) (lf 106115557187757) (lf 66528037642313) (lf 102264245534736))) (node (node (node (lf 42333143965709) (lf 16107462768) (lf 42333143965709) (lf 42333143965709)) (lf 10994520700901422022666) (lf 1663051) (lf 1990887)) (node (node (lf 5570453523) (lf 133054732320846) (lf 5570453523) (lf 5570453523)) (lf 106114751766673) (lf 63227757764691) (lf 3227941)) (node (lf 12550627475) (lf 35737953558581) (lf 1720522) (lf 3539297)) (node (lf 864779649745649808) (lf 1581121) (lf 15906660555) (lf 11677319192)))) (node (node (node (node (lf 1335443) (lf 105563585773596) (lf 1335443) (lf 1335443)) (lf 1876141) (lf 811075) (lf 1657386792527921200)) (node (node (lf 113809185431691) (lf 12214362166) (lf 113809185431691) (lf 113809185431691)) (lf 11879686285) (lf 1695823) (lf 136904835801273)) (node (node (lf 47830433718279) (lf 16242221170) (lf 47830433718279) (lf 47830433718279)) (lf 102816485367955) (lf 7852433429) (lf 3473719)) (node (lf 1288047087694594070) (lf 1116998273120780456) (lf 16309346531) (lf 3482023))) (node (node (node (lf 11208351879) (lf 105563719991326) (lf 11208351879) (lf 11208351879)) (lf 127005338443943) (lf 118211393167559) (lf 7718330451)) (node (node (lf 7600842263877932630150) (lf 15369453626) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 792729753094504590) (lf 44535523123217) (lf 3293443)) (node (lf 963870386419851410) (lf 7852236853) (lf 14430036119) (lf 3293509)) (node (lf 35736342749213) (lf 103366643826842) (lf 15638257891) (lf 3187075))) (node (node (node (lf 5033517067) (lf 12885426211) (lf 5033517067) (lf 5033517067)) (lf 11879653543) (lf 7047159881) (lf 13724904574675183108148)) (node (node (lf 7674566190327676371080) (lf 14362001475) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416572945) (lf 132506252353741) (lf 3490073)) (node (lf 102815008792731) (lf 1396146674501828646) (lf 136903762043093) (lf 3359063)) (node (lf 53330676293657) (lf 12685107381) (lf 108807751488355205353373736) (lf 117657408552976))) (node (node (node (lf 1171471) (lf 16644333688) (lf 1171471) (lf 1171471)) (lf 12550774955) (lf 13893214411) (lf 1892535)) (node (node (lf 10403111059) (lf 15369683030) (lf 10403111059) (lf 10403111059)) (lf 132504104607913) (lf 14430150867) (lf 3162407)) (node (lf 33537051025429) (lf 66524816023607) (lf 14094516378) (lf 3309923)) (node (lf 319523) (lf 1441187618913452080) (lf 15839543498) (lf 548888)))) (node (node (node (node (lf 1543577607) (lf 123155772080156) (lf 1543577607) (lf 1543577607)) (lf 30239724216359) (lf 1745097) (lf 132507057660081)) (node (node (lf 96217938927759) (lf 12214640694) (lf 96217938927759) (lf 96217938927759)) (lf 15906218125) (lf 1504245711217672206) (lf 16443613373)) (node (node (lf 47832446984211) (lf 133056342933606) (lf 47832446984211) (lf 47832446984211)) (lf 133603213598867) (lf 16443449557) (lf 3277117)) (node (lf 88521357615255) (lf 4094124083) (lf 893029) (lf 3178869))) (node (node (node (lf 13356032135) (lf 123155906297886) (lf 13356032135) (lf 13356032135)) (lf 127005875364007) (lf 127008023109831) (lf 16443662563)) (node (node (lf 1187857) (lf 136351925076026) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 62128917192781) (lf 3482023)) (node (lf 48929945329673) (lf 16443154611) (lf 66526426882133) (lf 3162443)) (node (lf 53328528793625) (lf 1548349) (lf 15504007367) (lf 3416479))) (node (node (node (lf 10403045515) (lf 13825761358) (lf 10403045515) (lf 10403045515)) (lf 15637815465) (lf 14564270279) (lf 16712114389)) (node (node (lf 1204243) (lf 16241279043) (lf 1204243) (lf 1204243)) (lf 97318524526737) (lf 123709085524113) (lf 3359007)) (node (lf 102814874558603) (lf 101717107957911) (lf 136904298930389) (lf 3539287)) (node (lf 123705863954589) (lf 106115557138589) (lf 136905372803273) (lf 126453501706256))) (node (node (node (lf 25840603766799) (lf 11677491246) (lf 25840603766799) (lf 25840603766799)) (lf 12550758539) (lf 13893197963) (lf 66527500640313)) (node (node (lf 14161240211) (lf 136353804124246) (lf 14161240211) (lf 14161240211)) (lf 8855301943827497320616) (lf 14430134419) (lf 3162411)) (node (lf 103914386186381) (lf 66524816023605) (lf 1843297) (lf 3457383)) (node (lf 1368227) (lf 106115557171377) (lf 1941613) (lf 827416))))) (node (node (node (node (node (lf 155659) (lf 16643981336) (lf 155659) (lf 155659)) (lf 1384611) (lf 106115490054320) (lf 1941709)) (node (node (lf 43433863536651) (lf 15369355310) (lf 43433863536651) (lf 43433863536651)) (lf 7315267629) (lf 7315529805) (lf 16712114409)) (node (node (lf 99516339626131) (lf 133055940280416) (lf 99516339626131) (lf 99516339626131)) (lf 63225610018867) (lf 6241820755) (lf 3522863)) (node (lf 846763051944411276) (lf 106115288719541) (lf 1585320401054597152) (lf 3342697))) (node (node (node (lf 2617434119) (lf 133051376877596) (lf 2617434119) (lf 2617434119)) (lf 56628003266567) (lf 47834058006599) (lf 132506722107568)) (node (node (lf 113811198697611) (lf 136351656640566) (lf 113811198697611) (lf 113811198697611)) (lf 1360113478899417102) (lf 113813011087502) (lf 16376496316)) (node (lf 84023517438318590189256710) (lf 3825639475) (lf 1540279456911474710) (lf 3473729)) (node (lf 87971601793174) (lf 3959775259) (lf 2007269) (lf 3375481))) (node (node (node (lf 9740205152083657170950) (lf 136350046027806) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1384489) (lf 1035945575462789254) (lf 16309313747)) (node (node (lf 114908697059469) (lf 12885729344) (lf 114908697059469) (lf 114908697059469)) (lf 26941189333009) (lf 114912858316945) (lf 3457297)) (node (lf 17044376608779) (lf 16443220149) (lf 66526426882073) (lf 3440975)) (node (lf 35736342732825) (lf 35738221912093) (lf 66528037642343) (lf 10939924496))) (node (node (node (lf 13624500363) (lf 15435874339) (lf 13624500363) (lf 13624500363)) (lf 32438747504683) (lf 15638143177) (lf 2040039)) (node (node (lf 3422740499) (lf 15369617486) (lf 3422740499) (lf 3422740499)) (lf 106114751783057) (lf 8855378520966094717072) (lf 3522847)) (node (lf 102815008776331) (lf 12282290327) (lf 1117015867454570696) (lf 3473761)) (node (lf 123705863938193) (lf 12685058205) (lf 8855486620552901755048) (lf 10603446296)))) (node (node (node (node (lf 1335431) (lf 95667980976156) (lf 1335431) (lf 1335431)) (lf 1482921) (lf 581699) (lf 1974385)) (node (node (lf 43433863667727) (lf 136351119769646) (lf 43433863667727) (lf 43433863667727)) (lf 12684992683) (lf 15906513101) (lf 136905641238745)) (node (node (lf 17044108140563) (lf 16107044965) (lf 17044108140563) (lf 17044108140563)) (lf 92487031301390908245950482) (lf 7852466261) (lf 3326259)) (node (lf 17044242358287) (lf 136902151184553) (lf 123709555343520) (lf 3375473))) (node (node (node (lf 11208302727) (lf 95668115193886) (lf 11208302727) (lf 11208302727)) (lf 88859811120682653817520134) (lf 56630151012359) (lf 7852679251)) (node (node (lf 113811198828687) (lf 117660227125306) (lf 113811198828687) (lf 113811198828687)) (lf 97318524477583) (lf 44535523155985) (lf 3227907)) (node (lf 118208171532423) (lf 4094107701) (lf 14564384967) (lf 3178821)) (node (lf 1318945) (lf 103916399583387) (lf 1612345848116297766) (lf 3506553))) (node (node (node (lf 2885804043) (lf 12215148598) (lf 2885804043) (lf 2885804043)) (lf 7046832169) (lf 7047028807) (lf 2007157)) (node (node (lf 97317584773257) (lf 133053792796736) (lf 97317584773257) (lf 97317584773257)) (lf 62125695688721) (lf 132506252353743) (lf 3277077)) (node (lf 10404224881745549475850) (lf 31339772796967) (lf 53332287234073) (lf 3195219)) (node (lf 53330676293661) (lf 106115557187741) (lf 66528037642281) (lf 105562780467216))) (node (node (node (lf 86321394720907) (lf 16241279011) (lf 86321394720907) (lf 86321394720907)) (lf 102816082665643) (lf 43435877294091) (lf 1990871)) (node (node (lf 10134659219) (lf 136353267253326) (lf 10134659219) (lf 10134659219)) (lf 132504104607917) (lf 47834460741651) (lf 3260709)) (node (lf 12550627467) (lf 66524279136309) (lf 1720474) (lf 3162467)) (node (lf 1008894837821505680) (lf 35738222010417) (lf 15906660523) (lf 12214255640)))) (node (node (node (node (lf 89070240874630) (lf 10469531676) (lf 89070240874630) (lf 89070240874630)) (lf 1876149) (lf 696397) (lf 1657386792527724592)) (node (node (lf 87420906365063) (lf 113261912113206) (lf 87420906365063) (lf 87420906365063)) (lf 15906250925) (lf 1504246261309063238) (lf 1121530463204868280)) (node (node (lf 47832447000599) (lf 16643981413) (lf 47832447000599) (lf 47832447000599)) (lf 133603213615283) (lf 14564368595) (lf 3506487)) (node (lf 1288047087694594062) (lf 1116998273120764072) (lf 1089997568963535010) (lf 3506545))) (node (node (node (lf 13355835527) (lf 10603749406) (lf 13355835527) (lf 13355835527)) (lf 100616656707719) (lf 113812943986823) (lf 7718330419)) (node (node (lf 7600842271574581174410) (lf 126456320278586) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 96768768688270) (lf 62128917192783) (lf 3326211)) (node (lf 963870385950048390) (lf 12416622771) (lf 972895731106496662) (lf 3342661)) (node (lf 53328528793629) (lf 103366643761306) (lf 128108608643239) (lf 3219847))) (node (node (node (lf 80396297311661228071944203) (lf 12886237248) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 12416524455) (lf 5973286921) (lf 16712114419)) (node (node (lf 7674638247921714299016) (lf 15033172035) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446953) (lf 123709085556881) (lf 3522841)) (node (lf 10671595675) (lf 1396146674501828630) (lf 123709622509769) (lf 3424599)) (node (lf 53330676293649) (lf 103916399599773) (lf 132506789404873) (lf 123154966773776))) (node (node (node (lf 17043571204107) (lf 100067235512366) (lf 17043571204107) (lf 17043571204107)) (lf 102816082649227) (lf 1679563) (lf 1761463)) (node (node (lf 12013723795) (lf 126458199326806) (lf 12013723795) (lf 12013723795)) (lf 132503030800529) (lf 16309199059) (lf 3211559)) (node (lf 85835946946058649289785356) (lf 66524279136297) (lf 53332555767837) (lf 3342691)) (node (lf 352291) (lf 1441187618913452064) (lf 15839543466) (lf 13825064984)))) (node (node (node (node (lf 4764803079) (lf 10469810204) (lf 4764803079) (lf 4764803079)) (lf 56628003282983) (lf 1745101) (lf 132506789224625)) (node (node (lf 113810124972175) (lf 15369420854) (lf 113810124972175) (lf 113810124972175)) (lf 1433647) (lf 114912858300559) (lf 1999084)) (node (node (lf 30238650327047) (lf 136354877866086) (lf 30238650327047) (lf 30238650327047)) (lf 6863008549520194945170) (lf 14564368533) (lf 3350935)) (node (lf 88521357615247) (lf 4094124075) (lf 958565) (lf 3277173))) (node (node (node (lf 7305658333200028598407) (lf 15369224222) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005338427527) (lf 118211393151111) (lf 16443662547)) (node (node (lf 82209907429036952849072140) (lf 12885450816) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416622125) (lf 62128917192777) (lf 3514795)) (node (lf 84628054252200188107210772) (lf 12685090997) (lf 53332287348809) (lf 3244363)) (node (lf 35736342749201) (lf 35738222026805) (lf 15504007335) (lf 3383707))) (node (node (node (lf 11476787339) (lf 14362001443) (lf 11476787339) (lf 11476787339)) (lf 12416524425) (lf 15638012103) (lf 16712114357)) (node (node (lf 1812111379) (lf 16643981379) (lf 1812111379) (lf 1812111379)) (lf 132503030849709) (lf 132505178546321) (lf 3408159)) (node (lf 10537361547) (lf 12416639155) (lf 136904298930377) (lf 3244381)) (node (lf 106113677910161) (lf 12953559221) (lf 136905372803241) (lf 131951059927056))) (node (node (node (lf 43432789811215) (lf 113261375242286) (lf 43432789811215) (lf 43432789811215)) (lf 6862972516324592599178) (lf 1663115) (lf 1693419988130267224)) (node (node (lf 14161436819) (lf 15033213024) (lf 14161436819) (lf 14161436819)) (lf 8855234388183685070992) (lf 16309182611) (lf 3359023)) (node (lf 6936696433977169445004) (lf 35737953443865) (lf 53332555800657) (lf 3506535)) (node (lf 1400995) (lf 106115557171361) (lf 1639370194458083372) (lf 1875992))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 86871887822876) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417379) (lf 106115490054304) (lf 1941677)) (node (node (lf 25840603750407) (lf 126455514972206) (lf 25840603750407) (lf 25840603750407)) (lf 7315365933) (lf 7315628109) (lf 16712114393)) (node (node (lf 116558702747794) (lf 136354475212896) (lf 116558702747794) (lf 116558702747794)) (lf 32439284424723) (lf 7852433491) (lf 3162419)) (node (lf 846764701413179532) (lf 106115288719529) (lf 15101264080) (lf 3244397))) (node (node (node (lf 4764917767) (lf 136349911810076) (lf 4764917767) (lf 4764917767)) (lf 56628540137479) (lf 56630151028807) (lf 1085497268139327664)) (node (node (lf 96217938911367) (lf 105565599039546) (lf 96217938911367) (lf 96217938911367)) (lf 1360113478899384334) (lf 1712209) (lf 16376496316)) (node (lf 100615985488019) (lf 4094074931) (lf 1540279456911376406) (lf 3506497)) (node (lf 87971601793166) (lf 11584825526706189451290) (lf 1892455) (lf 3424633))) (node (node (node (lf 92918464454791) (lf 11677319203) (lf 92918464454791) (lf 92918464454791)) (lf 3825541159) (lf 1646665) (lf 16309313715)) (node (node (lf 97317584773263) (lf 15369502784) (lf 97317584773263) (lf 97317584773263)) (lf 62125695688745) (lf 123709085573321) (lf 3490065)) (node (lf 32437673631771) (lf 16443154581) (lf 66526963769429) (lf 3457359)) (node (lf 53328528777241) (lf 11658617006051033448476) (lf 62129454243881) (lf 95667175669776))) (node (node (node (lf 15944059559947) (lf 15436374118) (lf 15944059559947) (lf 15944059559947)) (lf 25841543503883) (lf 14564270217) (lf 2040023)) (node (node (lf 5570224147) (lf 126457662455886) (lf 5570224147) (lf 5570224147)) (lf 132504104607919) (lf 8855446076609772716176) (lf 3178789)) (node (lf 10671579275) (lf 828762948696850582) (lf 1117015867454554312) (lf 3490145)) (node (lf 123708011454621) (lf 12684992669) (lf 9150634525732254580904) (lf 286744)))) (node (node (node (node (lf 1204363) (lf 100066027552796) (lf 1204363) (lf 1204363)) (lf 1876137) (lf 614467) (lf 62129454063665)) (node (node (lf 87420906365067) (lf 102266795671606) (lf 87420906365067) (lf 87420906365067)) (lf 15906218155) (lf 14027432077) (lf 136905641238713)) (node (node (lf 30238650343447) (lf 16108003440) (lf 30238650343447) (lf 30238650343447)) (lf 92487031319405306755432466) (lf 7852499029) (lf 3359031)) (node (lf 10551681742394114621454) (lf 1116998273120780468) (lf 1859683) (lf 3441009))) (node (node (node (lf 13355786375) (lf 100066161770526) (lf 13355786375) (lf 13355786375)) (lf 100617059377319) (lf 98531217785703672605851654) (lf 7852679219)) (node (node (lf 6420178585566483398790) (lf 123157785346106) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 792729753094504590) (lf 53331750412361) (lf 3260675)) (node (lf 118209782210711) (lf 7852204085) (lf 14430134471) (lf 3195205)) (node (lf 18144022470681) (lf 102816351084699) (lf 1612345848116068390) (lf 3539321))) (node (node (node (lf 5033287691) (lf 12482723875) (lf 5033287691) (lf 5033287691)) (lf 7046897705) (lf 7047094345) (lf 66528306159701)) (node (node (lf 114910844690577) (lf 136352327729216) (lf 114910844690577) (lf 114910844690577)) (lf 35737416605713) (lf 123709085573265) (lf 3162391)) (node (lf 87421711769747) (lf 31339772698647) (lf 66526963769369) (lf 3293523)) (node (lf 35736342700049) (lf 12953559227) (lf 108807456308923179341512744) (lf 9664225296))) (node (node (node (lf 918828891648401546) (lf 16241680498) (lf 918828891648401546) (lf 918828891648401546)) (lf 11745468587) (lf 1486229663507824650) (lf 1990839)) (node (node (lf 12013707411) (lf 123159664394326) (lf 12013707411) (lf 12013707411)) (lf 132503030833297) (lf 63227757748243) (lf 3309861)) (node (lf 6862900449933387776138) (lf 35737953558569) (lf 1654938) (lf 3228003)) (node (lf 1008911880453079196) (lf 35737953509409) (lf 15906463915) (lf 12482723864)))) (node (node (node (node (lf 1105927) (lf 113260167282716) (lf 1105927) (lf 1105927)) (lf 1026919682631073954) (lf 11953940565911115726914) (lf 1657386792259289136)) (node (node (lf 96216999387271) (lf 117659958689846) (lf 96216999387271) (lf 96216999387271)) (lf 12684992653) (lf 1504246261309063182) (lf 942139)) (node (node (lf 30238650327059) (lf 16644874360) (lf 30238650327059) (lf 30238650327059)) (lf 102816619585683) (lf 16443416787) (lf 3522871)) (node (lf 1288047087694561294) (lf 1531963) (lf 827491) (lf 3539313))) (node (node (node (lf 11208417415) (lf 113260301500446) (lf 11208417415) (lf 11208417415)) (lf 127004935774343) (lf 118210990497927) (lf 7718199347)) (node (node (lf 7600842271574581174406) (lf 131953878499386) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 96768768655502) (lf 53331750412305) (lf 3350935)) (node (lf 963870386419851398) (lf 12685058227) (lf 1777753) (lf 3162439)) (node (lf 18144022437905) (lf 846779546229620890) (lf 15638257863) (lf 3244411))) (node (node (node (lf 9597722763) (lf 1335363) (lf 9597722763) (lf 9597722763)) (lf 15637749927) (lf 7047028745) (lf 16443662549)) (node (node (lf 7674638256168252850316) (lf 15435874371) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446929) (lf 132505178579089) (lf 3244315)) (node (lf 102814874558611) (lf 1396146674501730326) (lf 136904298930391) (lf 3473751)) (node (lf 88521357631633) (lf 12685107373) (lf 132506789404841) (lf 9664503824))) (node (node (node (lf 25839664226315) (lf 102266258800686) (lf 25839664226315) (lf 25839664226315)) (lf 12550791339) (lf 1695947) (lf 1117025763931635894)) (node (node (lf 14161207443) (lf 131955757547606) (lf 14161207443) (lf 14161207443)) (lf 132504104607889) (lf 14295916691) (lf 3309863)) (node (lf 103914654638235) (lf 66524279136281) (lf 53332555702301) (lf 3359079)) (node (lf 417827) (lf 1441187618913386528) (lf 15839346858) (lf 14362001432)))) (node (node (node (node (lf 1543626759) (lf 15369207836) (lf 1543626759) (lf 1543626759)) (lf 56628540153895) (lf 1876173) (lf 132506990739664)) (node (node (lf 113811198713999) (lf 126456051843126) (lf 113811198713999) (lf 113811198713999)) (lf 26941189349415) (lf 114363102478534) (lf 16376496316)) (node (node (lf 47830836371463) (lf 133057014022256) (lf 47830836371463) (lf 47830836371463)) (lf 8929043885775664726162) (lf 1098997070630109332) (lf 3375425)) (node (lf 88521357582479) (lf 4094124059) (lf 1876195) (lf 3309941))) (node (node (node (lf 13745036271623) (lf 126454441230366) (lf 13745036271623) (lf 13745036271623)) (lf 8486322024707362447522) (lf 127007486173319) (lf 16443662515)) (node (node (lf 82209907429036952849072136) (lf 113262583201856) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 26941189365777) (lf 62128917192721) (lf 3547567)) (node (lf 84628054252200188107210760) (lf 12416622741) (lf 66526963769431) (lf 3293515)) (node (lf 53328528793617) (lf 35738222026797) (lf 15503777959) (lf 9663873040))) (node (node (node (lf 13624270987) (lf 14362632278) (lf 13624270987) (lf 13624270987)) (lf 15637881001) (lf 14564335817) (lf 16443416757)) (node (node (lf 3422724115) (lf 117661569302606) (lf 3422724115) (lf 3422724115)) (lf 106114751783081) (lf 132506252353681) (lf 3440927)) (node (lf 12550643867) (lf 100617327796375) (lf 9150593986187843240136) (lf 3318163)) (node (lf 123705863954577) (lf 106115557073053) (lf 132506789159081) (lf 133050571571216))) (node (node (node (lf 43433863553039) (lf 117659421818926) (lf 43433863553039) (lf 43433863553039)) (lf 3288703019) (lf 6241755211) (lf 1693419988130267192)) (node (node (lf 29139004497941) (lf 15369764960) (lf 29139004497941) (lf 29139004497941)) (lf 8855301943827363070096) (lf 1089988771796639890) (lf 3440943)) (node (lf 720662262378037388) (lf 66524816023593) (lf 1585320401323098192) (lf 3539303)) (node (lf 1466531) (lf 106115557105825) (lf 1974509) (lf 15435874328))))) (node (node (node (node (node (lf 1138823) (lf 10469269532) (lf 1138823) (lf 1138823)) (lf 1482915) (lf 106115489988768) (lf 16175177933)) (node (node (lf 43432789794823) (lf 131953073193006) (lf 43432789794823) (lf 43432789794823)) (lf 7315234829) (lf 14027432139) (lf 16712114361)) (node (node (lf 116560313360530) (lf 15435874405) (lf 116560313360530) (lf 116560313360530)) (lf 63225878470707) (lf 5704933397) (lf 3277107)) (node (lf 1302559) (lf 136902151184567) (lf 15101264032) (lf 3342701))) (node (node (node (lf 4765048839) (lf 10603487262) (lf 4765048839) (lf 4765048839)) (lf 88858040197222780681601030) (lf 56630687948871) (lf 1990771)) (node (node (lf 113810124955783) (lf 12482797626) (lf 113810124955783) (lf 113810124955783)) (lf 1360112928808026126) (lf 53331750412365) (lf 3162371)) (node (lf 118208171532435) (lf 3557187605) (lf 1540278906820018198) (lf 3522881)) (node (lf 87971601760398) (lf 103916399648939) (lf 57731273252903) (lf 3449251))) (node (node (node (lf 110510650499207) (lf 11678277678) (lf 110510650499207) (lf 110510650499207)) (lf 2751782921) (lf 5436416071) (lf 16309182643)) (node (node (lf 114909770817679) (lf 126456722931776) (lf 114909770817679) (lf 114909770817679)) (lf 35737416622097) (lf 132505178595529) (lf 3522833)) (node (lf 32437673615379) (lf 9002857885867424759956) (lf 53332287332377) (lf 3490127)) (node (lf 35736342732817) (lf 106115557187765) (lf 66527500754985) (lf 100065222246416))) (node (node (node (lf 24740957921293) (lf 16107044899) (lf 24740957921293) (lf 24740957921293)) (lf 32438747488267) (lf 15638012041) (lf 2039991)) (node (node (lf 3422773267) (lf 131955220676686) (lf 3422773267) (lf 3422773267)) (lf 132503030849681) (lf 1728595) (lf 3195173)) (node (lf 12550660251) (lf 1515577) (lf 14161633435) (lf 3514795)) (node (lf 123708011454609) (lf 7084401006900703232156) (lf 9150666052578913616040) (lf 1335320)))) (node (node (node (node (lf 1335435) (lf 102265050841116) (lf 1335435) (lf 1335435)) (lf 1482925) (lf 680003) (lf 1657386792527921232)) (node (node (lf 96216999387275) (lf 105565330604086) (lf 96216999387275) (lf 96216999387275)) (lf 12685025453) (lf 15906480269) (lf 136905641107641)) (node (node (lf 47830836387863) (lf 16241279077) (lf 47830836387863) (lf 47830836387863)) (lf 102816619602099) (lf 6241820693) (lf 3424567)) (node (lf 10551681742394114621454) (lf 1116994424628740264) (lf 13060808269526108487714) (lf 3457393))) (node (node (node (lf 10134610055) (lf 102265185058846) (lf 10134610055) (lf 10134610055)) (lf 96218610196615) (lf 98531217821732469624815622) (lf 64329148424243)) (node (node (lf 7600770206283894702214) (lf 12483076154) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 96768768688294) (lf 62127843434569) (lf 3285391)) (node (lf 118209782145159) (lf 4094074901) (lf 14430134423) (lf 3227973)) (node (lf 18144022470673) (lf 103366643826858) (lf 1612345298024710182) (lf 3162491))) (node (node (node (lf 2885902347) (lf 12483584058) (lf 2885902347) (lf 2885902347)) (lf 7046766601) (lf 5436416009) (lf 66528306159669)) (node (node (lf 6493974569610265067656) (lf 13825065027) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446957) (lf 132505178595473) (lf 3424537)) (node (lf 87421711769739) (lf 30239992635415) (lf 123709622509781) (lf 3342675)) (node (lf 53328528744465) (lf 103916399665309) (lf 108807751456828358694338600) (lf 113259361976336))) (node (node (node (lf 918828892453707914) (lf 16643981347) (lf 918828892453707914) (lf 918828892453707914)) (lf 102815948431499) (lf 13893214411) (lf 1892567)) (node (node (lf 14161191059) (lf 14362124374) (lf 14161191059) (lf 14161191059)) (lf 106114751733905) (lf 12470512450370236071954) (lf 3326245)) (node (lf 1286173) (lf 35737953558553) (lf 14094516378) (lf 3260771)) (node (lf 1008911880453062800) (lf 11806208974138999439392) (lf 15235375275) (lf 12885426200)))) (node (node (node (node (lf 1006706695) (lf 117658213859356) (lf 1006706695) (lf 1006706695)) (lf 1368103) (lf 1679561) (lf 132507057856721)) (node (node (lf 113809185431687) (lf 123157516910646) (lf 113809185431687) (lf 113809185431687)) (lf 15906349229) (lf 1504246261309030414) (lf 25368084538)) (node (node (lf 47830836371475) (lf 131956831289446) (lf 47830836371475) (lf 47830836371475)) (lf 133603213631667) (lf 14295916693) (lf 3522875)) (node (lf 1288046537603203086) (lf 33539064487963) (lf 860261) (lf 3359091))) (node (node (node (lf 13355901063) (lf 117658348077086) (lf 13355901063) (lf 13355901063)) (lf 100617059360903) (lf 127007083520135) (lf 13651113095330339110962)) (node (node (lf 7600842271574514024582) (lf 133053390143546) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 96218677297294) (lf 62127843434513) (lf 3449251)) (node (lf 48929945346057) (lf 12148170901) (lf 53332287348821) (lf 3342663)) (node (lf 35736342749209) (lf 102816283967642) (lf 15638257831) (lf 3342715))) (node (node (node (lf 10403029131) (lf 13825064995) (lf 10403029131) (lf 10403029131)) (lf 12416589993) (lf 14027399367) (lf 16443662517)) (node (node (lf 7674638256168252850312) (lf 16107044931) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783085) (lf 132506252353737) (lf 3391773)) (node (lf 10537361555) (lf 1396146124410372118) (lf 136903762043081) (lf 3490135)) (node (lf 106113677910173) (lf 12685107357) (lf 136904835915977) (lf 15369109520))) (node (node (node (lf 17043571204103) (lf 105564793733166) (lf 17043571204103) (lf 17043571204103)) (lf 11745452171) (lf 13893197963) (lf 2039929)) (node (node (lf 12013756563) (lf 133055269191766) (lf 12013756563) (lf 12013756563)) (lf 7084346957107568115856) (lf 16309215443) (lf 3326247)) (node (lf 103914386186389) (lf 35737953542169) (lf 1567303803253391388) (lf 3424615)) (node (lf 811043) (lf 1441187618644951072) (lf 15168258218) (lf 15033171992)))) (node (node (node (node (lf 2617368583) (lf 126454307012636) (lf 2617368583) (lf 2617368583)) (lf 30239724199943) (lf 125358554317000) (lf 132506990739632)) (node (node (lf 96217938911371) (lf 131953610063926) (lf 96217938911371) (lf 96217938911371)) (lf 26941189316623) (lf 114363102478478) (lf 1999036)) (node (node (lf 47832447049751) (lf 136355548954736) (lf 47832447049751) (lf 47832447049751)) (lf 8929061900174174208146) (lf 1761367) (lf 3408193)) (node (lf 87421577519247) (lf 3959840811) (lf 1908965) (lf 3342709))) (node (node (node (lf 22541666230281) (lf 131951999451166) (lf 22541666230281) (lf 22541666230281)) (lf 8486285992611741450374) (lf 963883583378350214) (lf 134706483716307)) (node (node (lf 82209907429036952849055752) (lf 117660629778496) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695688749) (lf 123709085573325) (lf 3326217)) (node (lf 1269787) (lf 16443187381) (lf 53332287348761) (lf 3342667)) (node (lf 53330676293663) (lf 35738222026781) (lf 1044962122311188646) (lf 85771570872336))) (node (node (node (lf 11476885643) (lf 15033172003) (lf 11476885643) (lf 11476885643)) (lf 8560118009301034123400) (lf 15638077641) (lf 9150688575524852891828)) (node (node (lf 5570207763) (lf 123159127523406) (lf 5570207763) (lf 5570207763)) (lf 97318524493969) (lf 8855446076609906966728) (lf 3473695)) (node (lf 102815008776339) (lf 12282388647) (lf 1117015867454570708) (lf 3375457)) (node (lf 123708011454623) (lf 12953559213) (lf 136904835670185) (lf 136349106503696))) (node (node (node (lf 25840603750411) (lf 123156980039726) (lf 25840603750411) (lf 25840603750411)) (lf 4094009387) (lf 7315497035) (lf 1693419988130136120)) (node (node (lf 46731190542357) (lf 126458870415456) (lf 46731190542357) (lf 46731190542357)) (lf 1466419) (lf 1744981) (lf 3457327)) (node (lf 846764701413228692) (lf 66524816023577) (lf 1585320401323098144) (lf 3178857)) (node (lf 1859747) (lf 106115288670369) (lf 16175177933) (lf 16107044888))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x248e3e982cb10fd 0x21da492c5990bf5 0x1f2a493c2cb05aa 0x249e49387c50592) (w 0x107a494c4b30925 0x115c24f492b88ba 0x1e4151492d8946 0x24c63dd8774925f)) (q (w 0x1c74499c7bb0db1 0x1bf249bc191126b 0x24ee3bb89398f4e 0x24f647f85c31209) (w 0x170c49fc54d0ff9 0x250e3dd871c9283 0x247c480854d0ffd 0x2b602d80ac928b))) (q (q (w 0x1c9a4a3c4c3093d 0x1e9c36e49498d7a 0x24fc47f494b8eee 0x1aec392493f9236) (w 0x1e924a6c6e107ee 0x2546390894f8f4e 0x25561fb89538cfa 0x255e3d287a70f19)) (q (w 0x1af43d649598c2a 0x1bea4adc6e30cfe 0x1e9c3b0495d8f76 0x25862c1895f8f4a) (w 0x6fc2c149638cfe 0x259e2e1867a92cb 0x6544b4c9330ebd 0x25b63dd87a292d7)))) (q (q (q (w 0x25be35b87a50cfd 0x1e8a4b8c7bb0ebd 0x12f43ec49739262 0x12f43e04975922e) (w 0x1e9c3904977907e 0x25ee35c877892f3 0x1c3237dc9430df5 0x15343fa494392da)) (q (w 0x25fe23a856892fb 0x1e2a495c4871255 0x132420f49818f76 0x1af437149838986) (w 0x1e163d087848dc7 0x1ba610085fb0dd2 0x10542fd87850e5d 0x1b163b386c48bf7))) (q (q (w 0xa823c2c275056d 0x18fc2f849858442 0x1e2a4c4c569130f 0x150c3fb498b92ba) (w 0x263e16483f6931b 0x264637f87910dbd 0x20824c9c4210945 0x73c2c14995877e)) (q (w 0x6ec3e94997897a 0xc640094999837e 0x1334250499b83fa 0x267e0ee81a6933b) (w 0x1b94382c7b10e09 0x6a2185c2010616 0xdc41a849a1825a 0x1dd64c087749347))))) (q (q (q (q (w 0x255c30849a58c1e 0x1742fa49a78d02 0x26440c949a98566 0x6e408681949357) (w 0x26be199831a935b 0x26c6145828d0d39 0x18724d9c1df034d 0xf840c049b58bfa)) (q (w 0x1624289892a936f 0x26e62b6856b0b0e 0x6524ddc5fd0be1 0x22924dec3f5126a) (w 0xec24dfc3e107ae 0x2ac0d249c187ae 0x271642e80129387 0x271e43980ab1125))) (q (q (w 0x1d924e4c3e11061 0x273639289cb8ece 0x10224e7c7910e89 0x135c2c549d185e2) (w 0x1d1e3b3874693a7 0x1adc38749d58e02 0x27664b4858093af 0x276e0ab815b0025)) (q (w 0x276a4eec3e10309 0x4a4efc15d109e 0x2184009485390a6 0x213e427801290c3) (w 0x1cca4eec1e513b9 0x278637784150d6a 0x101a4f1c4390939 0x27961ef86a10526)))) (q (q (q (w 0xa9437fc6b90dfd 0x12fc20f49e78e46 0x27ae46288bd13d3 0x19fa4f6c7bb0e19) (w 0x27b438e49ef92a2 0x1c4a4f9c35513e3 0x1b841aa89f58d76 0x16842d1869a93ef)) (q (w 0x15a44fdc92b13f3 0x1e9c3a949fd8b12 0x1494500c6dd13ff 0x28163dd87509407) (w 0x260436c4a078f46 0x28264eb86dc8db3 0x282e30a86bd0f29 0x283637089f506ad))) (q (q (w 0x1c9c29386bd0eb1 0x212e42580128e4f 0x1d0a507c6bd0e05 0xb5c2034a1193fe) (w 0x23e250ac3df1427 0x285e45f889506e2 0x225c44a853d1145 0x286e502875e9433)) (q (w 0x241250ec6bb0dc1 0x287e44b88c106e2 0x21f41e382dd0429 0xa3c45588f110ba) (w 0x288e05582b29443 0x1c020c7ca03031d 0x1aee37082a50d76 0x1bac18686af0e0d)))))) (q (q (q (q (q (w 0x23c442e82148d5f 0x1c1e39584148dc3 0x21762d085a30d39 0x1ad610086b50ddd) (w 0x692377c0f50ad5 0xf341d84a25813e 0x28a64ae875e944f 0x6a2515c9cd07e9)) (q (w 0x2844294a2d82ce 0x28c613a82ae945f 0x58c519c09f0351 0x28be51788bc946b) (w 0x6a251bc2750be9 0x16442f94a398156 0x28f64f383f49477 0x49451fc1610345))) (q (q (w 0x290e3dd87409483 0x291e24b8a458ebe 0x16b20c6ca090319 0x273c36f4a498eee) (w 0x2922526c4971497 0x25ec3aa46b78d6e 0x24e649c870e9493 0xf7c527c2eb080d)) (q (w 0x21ec526819494a3 0x280c0ca4a4d9056 0x2956415887d14a7 0x207a52bc239056d) (w 0x22da52cc8b3077e 0x16b252dc823077e 0x25340ca4a5d8b86 0x2986423801294bf)))) (q (q (q (w 0xaca42cc8590025 0x26440ca4a6384e6 0x7e411f4a65854a 0x187c22f85e4847f) (w 0xb7415a4a678c42 0x51440f4a69845a 0xeba535c8b3107a 0x188a536c3c7061e)) (q (w 0x1e3a537c45d08c6 0x1842fa4a718d72 0x21f429e888a94e7 0xa2c14b85f494eb) (w 0x106420d84e494ef 0xe3c12b840694f3 0x29ee19f8687071a 0xe3253ec43d0941))) (q (q (w 0xe3a1c6c3910416 0xfda1c8c209041e 0x139c2b84a7f858e 0x1eec3cb4a8188d2) (w 0x2a0e129823c8f2f 0xeba542c4f1083d 0x2a261308a8785fe 0x1282545c43b0945)) (q (w 0x19ac48c4a8d894a 0x19a447b4a8f8cde 0xec2548ca8f11e6 0x1fd2549c3330676) (w 0x24e41534a9583a2 0x2a663d886a6952f 0x2a6e10080050dca 0x19fa54ec5c10cf9))))) (q (q (q (q (w 0x153433f4a9f8c9a 0x24141ba87f69543 0x246c33788f89547 0x198c33288f2954b) (w 0xdbc3fa4aa5954a 0x198433288f6954f 0x248433588f89553 0x19b447b4aab9552)) (q (w 0x19ac4504aad912a 0xfd2556caad0ce6 0x12557c2a30df6 0x110a353c6a90d4e) (w 0x127c33886a988ae 0x3423b81330946 0x1282558c1a9000e 0x1bbc0d44ab3806e))) (q (q (w 0x5945584ab582c2 0xd544a186809563 0x128c354849e9287 0x7e40fd82b68d53) (w 0xdbc1b88802956f 0x8f60fc823c9573 0x9ea55dc1670ad5 0x16c0ae89db0152)) (q (w 0x2af6263841e93b7 0x19fa35ec6bd0e2d 0x1994475471786ea 0x11d42f84abf91ba) (w 0x2a861ba8aa09583 0x16ba561c1090351 0x16742c94ac58442 0x29c0d34ac783fe)))) (q (q (q (w 0x2b2e35c87109593 0x2b3602f80610bed 0x128a567c5f90be5 0x117c2704ad188ea) (w 0x17da569c61f0c42 0x268a56ac05b00ba 0x1a0256bc3f713e2 0x17f42f94ad98b86)) (q (w 0x26064c0874095b7 0x1a6a35cc6b90e45 0xe415a4add8c96 0x1ae635c878e95bf) (w 0x1a7a3c7c3750fe5 0x1a6a570c64b0772 0xdd43fa4ae38bfa 0x2b9e1b8883095cb))) (q (q (w 0x2ba633386651129 0x2bae02f805b0349 0x2bb633186610b25 0x2bbe33686710b25) (w 0x128c24f843109c9 0x5a427c857095e3 0x25c13d801315e7 0x197a57ac05b013a)) (q (w 0x27c41a94af78a32 0xd4a57dc3f315f3 0x6361ba810d031a 0x15aa56ec5f915b9) (w 0xd0c34d4afd82d2 0xa4c1594aff8d42 0xa3c1594b01851a 0x2c043508b038516))))))) (q (q (q (q (q (q (w 0x2c1612882b29603 0xadc12880350481 0x14b42b44b078566 0x1de656587789613) (w 0x15c2565c5f90d35 0x1a72585c1a90a5e 0x13cc2b44b0d8c96 0x2c4631d869a961f)) (q (w 0x1a7c32483350635 0x145427e4b138cda 0x2c5e1c28402962b 0x1a8258cc2ef019d) (w 0x2c761dc8b1b8bf2 0xa8a58fc5d30c39 0x25e41f94b219316 0x59c1db470f8e1e))) (q (q (w 0x2c8e325867e92f3 0x68a39cc7b10e71 0x132c2c24b2583be 0x29c0558a60964f) (w 0x21ec05288589653 0x68c02c81611652 0x11d42b84b2b834e 0x2cbe1e6869e965b)) (q (w 0xf34598c6590d3d 0x2cd615c86129667 0xb2444382c70fb5 0x28143c54b378536) (w 0x2cee1ba88cc9673 0x15c259ec5670351 0x1e9c3bb4b3f89ee 0x2d0621c84a28eef)))) (q (q (q (w 0x27ae45e84c513d5 0x28ba5a1c0ab093d 0x1d02517c8bd014e 0x25b633f874192da) (w 0xbf25a2c1610351 0x9642f24b47841e 0x107a5a4c61d0c42 0x119420f4b4b8a32)) (q (w 0x154c20f4b4d8a32 0xa3c1f34b4f8a9e 0x2d4e0ec858896a3 0x107a49cc9390541) (w 0x1e8c591455b8ab6 0x2d562a1867e9647 0x1e2a5abc2ff076d 0x1de41aa4b5993da))) (q (q (w 0x9dc15b4b5b8b5a 0x27a626289e896bb 0x128a590cb210c25 0x132c24e4b5f8156) (w 0x1c0e505870296c3 0xd4a3f3c7e70025 0xcec2034a0b93ae 0x83c17d8b638812)) (q (w 0x2a643954b658416 0x2a6a395c415000a 0x4a54cc301060a 0x95c1c742038406) (w 0x2da6203840516cf 0x6925b5c4d7083d 0x15842c34b6d811a 0x26ca5b7c4170836))))) (q (q (q (q (w 0xeda5b8c1a501e2 0x27841004b73862e 0x162422e858693c3 0x2dde28c869a96eb) (w 0x2de6439836f0fd1 0x6925bdc2210ff9 0x15fa5bec08d03ba 0x12f42c14a2b9456)) (q (w 0x2e063b3879296ff 0x12725c1c4730ad9 0x14fc2bf4b8588ea 0x2e2603c87c6970f) (w 0x1abc1004b8b90e6 0x64450085228d5f 0xa1e14389e0971b 0x2e3e07b83a902d9))) (q (q (w 0x16225c8c10f0321 0x4f25c9c1e709a6 0x164a1c0c03f0702 0x6522c9c66b0cde) (w 0x197a5cac3531412 0xfca320c3390c82 0x78c2714b9793de 0x106c20c85850b0e)) (q (w 0x2e6e0b383b09733 0x160a5cec2f10c3d 0x2e862928b9f9436 0x1a0415c85c10c45) (w 0x156a5d1c37f07ee 0x13445b5455b8ab2 0xce41a183ae96d7 0x2e9e4b48582974b)))) (q (q (q (w 0x1ec25a8ba98326 0x2eb60a281909757 0x170c2a689610d01 0x1ef40d787e092c3) (w 0x2c1658282b6975f 0x2ec60308059093d 0x11c45d9c6030be1 0x1d965c08764976b)) (q (w 0x17da5c0c1530349 0x6e43f44bb788f6 0x160c52284929773 0x27d64fa87569777) (w 0x644504ca0906a5 0x148c5008194977b 0x2f065d38190977f 0x6425e1c4b30c1d))) (q (q (w 0x9e45b94a039406 0x2f1e2568582978b 0x2f263e281cf0fd1 0x10125e5c1b31015) (w 0xf5c4054bcd87c2 0x2f4608787e8979f 0x1fa25e9cbb91055 0x1ccc20a4bd58a9a)) (q (w 0x5745e581908e67 0x2f442924bcb827e 0x2f662a187e897af 0x16125edc37f10ed) (w 0x25cc3404bdd894a 0x221444385c30b52 0x1c364b8870c97bf 0x16a24b8c0a10351)))))) (q (q (q (q (q (w 0xdd43f449a5934a 0x2e825f1c87317c3 0x1fa25f2c11303a2 0x12cc4d24be78a7e) (w 0x1d9c3ab4be98b86 0x259c4ab860e8eaf 0x2fae44288870b86 0x192238ac7290e29)) (q (w 0x4c32a856b01ee 0x211c2b485e908f6 0x127c019849c97db 0x2fc65f3887c97df) (w 0x2fae44384b317d5 0x2fce30787650af9 0x2fba5fac25d0811 0x26043074bf78996))) (q (q (w 0x16225fcc4b31252 0x6442528bfb8356 0x1e9c3c586dd0c1e 0x14943a887530f76) (w 0x59c5894751823e 0x4fc5ec87511056 0x170c5fc887f0ad6 0x21cc2fc8847110e)) (q (w 0x109c330888b0cda 0x1d46335887d10f6 0x1d423a9c2f10805 0x11a42f484750bfa) (w 0x2fb40048655161e 0x20aa3a8c669110a 0x110a3ddc7c50136 0x184a423c49d17de)))) (q (q (q (w 0x15842c24b138966 0x107c244856897db 0x14823a8c8830ea2 0x47c0c84b399672) (w 0x2ffe1bf87e897fb 0x1e72600c4f3083d 0x105432887310eba 0x30162e185a89807)) (q (w 0x3002397c72f0829 0x1d463a888830c06 0x15a2603c6530d35 0x14d45eb4c0988e6) (w 0x1cc6398841497af 0x19ea605c2830bf5 0x74c3dd4c0d92be 0x29142c047bb837e))) (q (q (w 0x12d40de807b092a 0x1e4436f8192981f 0x1ec24b87458e8a 0x291e52385829823) (w 0x2e82609c3f510ed 0xd4a60ac10f0372 0x1d044b34c17823e 0x301444347419252)) (q (w 0x25441f94c19910a 0x1a6a60ec6811837 0xf2c1d84c1f8caa 0x17045f086809843) (w 0x308e3a8869a97c3 0x25fc43d84270925 0x19f43d287a70e86 0x14642c284a517c6))))) (q (q (q (q (w 0x221444385c30c96 0x107c2438bec984b 0x21f43368883184a 0x17c423486611116) (w 0x1d443358c230c72 0x2f644b6849297db 0x132c43d842717c6 0x220c5f68b49094a)) (q (w 0x222c43e866d110a 0x17c4234864b0cc2 0x1d443358c230c72 0x2fb6213892892db) (w 0x1d0c5f6847510f5 0x192c4b387a50f4e 0x195420f47a588d2 0x1e944438b49090e))) (q (q (w 0x17c44b6887f14ea 0x1d444418c230c72 0x1984445887d110a 0x160a3d2c6690cd6) (w 0x85c2d5496d894a 0x309650385209847 0x64a613c37f172d 0xdbc1fb4c2980f6)) (q (w 0x30b603d87c49857 0x197a18fc1fd063d 0x7f418e465f8b46 0x9ee0fd827a863b) (w 0xc6a120c1f90481 0x167c2f0431b83fa 0x178e2cf85e28bc3 0x17922f3c59f0bcd)))) (q (q (q (w 0x7f44d745e58b3e 0x2ca60508b28935f 0x2d32541c1f91505 0x168c57b4b4d8b46) (w 0x2bb60ff8aec95ef 0x1902577c1ff15dd 0x7fc2c946418b46 0x17362cb85cc8b27)) (q (w 0x10ba328c59b0ca1 0x1034236442f8816 0x9a60f9826888db 0x17422e7c5970b9d) (w 0x7d418645d18b2e 0x89e0f88226861b 0x8aa277c40f09dd 0x7c4114422b83e2))) (q (q (w 0x10b6205842c8453 0x2d722c7c1f70b1d 0x2b9447c4b5d813e 0x2ade55b8b06985f) (w 0xc2a558c0a11561 0x7ec4ed430b83ea 0x2bd60fd8af493b7 0x12583c53f17c9)) (q (w 0x1acc00246b18d62 0x1aae35580048d67 0x14a002c6ad0009 0x1b9410040538d82) (w 0x1b0637382008d5b 0x802372c6eb0401 0x1cb420a42018dda 0x1b9e3da8696882b)))))))) (q (q (q (q (q (q (q (w 0x1a5a375c7b70d2d 0x1ee436b46978f5e 0x14e3dc80528daf 0x1b0a367c7a70d9d) (w 0x1d9c36846c38f22 0x1b1e39486c68da3 0x1daa369c7290da5 0x1ec439a46ed8f62)) (q (w 0x1b363d886cc8e53 0x1be2378c7b10de1 0x1ec434b46f98f62 0x1cb63d9874a8d2f) (w 0x1052360c7b30d81 0x1e843b644158f66 0x1aae3d086aa8e6b 0x1dba397c7a10e5d))) (q (q (w 0x1e24002474b8f12 0x1b963c486e4800b 0x1d3239ec75d0e79 0x1d74358474d8eba) (w 0x1cc63ae87308d63 0x1bda35fc71b0d7d 0x1c6c38546f78e36 0x1ace38d86b28e17)) (q (w 0x4a0fcc1f90025 0x7fc0094207840e 0x7ee0fd801283ff 0x4a0fec1fd0025) (w 0x21540094205840a 0x1d7641480128e37 0x4a3b3c8650025 0x21a4009476b90da)))) (q (q (q (w 0x1dbe40480128edb 0x4a3c4c8710025 0x2c10a40138f86 0x3e00782148017) (w 0x163a008c0110429 0x190210ac5950822 0x17c539458f8a2a 0x1e460de8baa8c83)) (q (w 0x1e863d288831801 0x17c23d3cc2512cd 0x1e8432187af88e6 0x26ba3a8c7a50ea2) (w 0x2c0fe435986b2 0xefc1f947a5801e 0xfd435c86128f63 0x1c2635887088f67))) (q (q (w 0x1ed633f8a070a45 0x2d223dbc46f108d 0x1d1424c47b98c0e 0x20260c9882a8f87) (w 0x5f2414c1510761 0x21560a781a500aa 0x3072432c3dd080d 0x30b424a486986fe)) (q (w 0x184a436c4a509ba 0xd04083487194e2 0x68c0be818101d6 0x2eae0f1858894e7) (w 0x25443404be589a6 0x1704612c3f71803 0x30b6310861d0572 0x3c008800b14c1))))) (q (q (q (q (w 0x1d163a284949863 0x6d4619c07b096e 0x30de1e686a0986b 0x1a8432583b9172d) (w 0x202c0a9882a9873 0x15aa61dc1c3036e 0x30fe09f8c3d89ce 0x310e5c88c418a46)) (q (w 0x149a622c10f1719 0x44c3da4c478212 0xe241c58c308f6b 0x24d41f94c499106) (w 0x183c4c084929897 0x2cd62fc8b34989b 0x17c25ffcbff07ed 0x145434f4c4f8bf2))) (q (q (w 0x314e1838bbc98a3 0x183a62ac1130a45 0x316634d8c578bf2 0x109c290875514e2) (w 0xc40fc4c5b8b86 0x1ed61ba87b498bb 0x150c08781b5177d 0xfcc570867e977f)) (q (w 0x2524630c7a318bf 0x1732631c759140a 0x1b0636087818f02 0x15b2632c10d10e5) (w 0x24c0d34c6788ea 0x109c03d818e98d3 0xd4c316867c831f 0x1b74635c9d7129e)))) (q (q (q (w 0x170c439810d0322 0x20ac3f488850ce6 0x1d4444484e303ba 0x161c0d58585110e) (w 0x19bc3398be312fe 0x107c278856b027e 0x18ac4b74c6d9106 0x25be5c88c450dba)) (q (w 0x139c637cc630a45 0xdfc4b7813f0ad6 0x20ac43b87e9021e 0x222427181dd03ce) (w 0x21f45ec81ab0ea2 0x31c62c3858518da 0x2e44639c13f18cd 0x1d6463bc6e318eb))) (q (q (w 0x2b4263cc10f0a46 0x318c2908c7b8842 0x77c594887706fe 0x13d43f48c791056) (w 0x2f64638897f09ce 0x161c0d58c6d10fa 0x29825ecc883083e 0x31b62b38bb117de)) (q (w 0x19fa5eccbd91115 0x2f8c638c3530c5e 0x275c4a7867110e6 0x63c5df86dd110a) (w 0x150c087807b1722 0x6ac0ef87e91056 0x1fa42a18c2698f3 0x1a8434d83b90c96)))))) (q (q (q (q (q (w 0x4fc63c88770bfa 0x21ec3a888890ad6 0x1f142c381ab164e 0x2efa613c58509ba) (w 0x77c3f4882b00f6 0x31f628a8ae298f3 0x309e441841f184e 0x21b463fca4b1851)) (q (w 0x21d2436c4dd0f8a 0x20ac0b38c818d2a 0x11a409f886d1907 0x21f427885690ad6) (w 0x161443d81ab184e 0x107c5ec8b270b0e 0x1d44444888b1106 0x1a7c1e68c8090db))) (q (q (w 0x30ec4b78c8297b3 0x21da613c13f06fe 0x2f662b58c2717b2 0x2f62613c1b51721) (w 0x146443e87e90a6a 0x107c436854f0a26 0x1d44444888b1106 0x2f6617d840290db)) (q (w 0x107c43685590b0d 0x1cdc2164c3b9106 0x4fc0c84c818d66 0x321609f856a9907) (w 0x11a4643c13f0ad9 0x322e32c869a9913 0x139c646c4690ad1 0xfcc31a8726991f)))) (q (q (q (w 0x21dc1dc8b7915f6 0x21d432c8b330d3e 0x109c3f481130d2a 0x21cc331888510f6) (w 0x1c9e332887d0cce 0x2b345bcc3ab04f5 0xa5c23a856d0bee 0x1c9c32c869f0d36)) (q (w 0x222461d81ab15da 0x220c20f886d0ea2 0x21b6300861e8e4f 0x30ee1fb86b90c29) (w 0x197a648c3430d41 0x324e34d86a10686 0x28aa618c8831861 0xa3c6184a2b8396))) (q (q (w 0x86010842e992b 0x159264bc0870e55 0x2ddc64945658836 0x326e0e883f29933) (w 0x1e0264ec2f5080d 0x115c30e4415882a 0x117c30f478188b6 0x842494c9f8c42)) (q (w 0x7424c4021892a 0x1942650c4290a4a 0x328e33d8681065a 0x3296240847d0925) (w 0x124c026801d0d65 0x3942774ca7892e 0x1d3a654c5210a4a 0x149407284ef194e))))) (q (q (q (q (w 0x78420340e58a42 0x32b60e287e89957 0x15de397875b0aed 0x11b23adc5ff0f5d) (w 0x1ebe24b8493009a 0x183c30a84851815 0x2de42b54c0b8b86 0x17cc28a828b08f6)) (q (w 0x2b8c64986a10be2 0x220460588870bfa 0x1694563888b10f2 0x32be35a878296f3) (w 0x32c61f989cd0afd 0x1a841d5828b04f5 0x32b44054cb38ad6 0x64c04086b2996b))) (q (q (w 0x45c21186e30e66 0x160c5e08bbb0ed2 0x15cc2ba81b3002a 0x5a4405882b14c2) (w 0x11ec09f815d02ce 0x22042b4856b08d2 0x15b265bc84510f2 0x32ee0b58cb988f6)) (q (w 0x148465ec62b12cd 0x1d7c3b08a05129e 0x30c432e8c92997f 0x1cfa660c5d505da) (w 0xce432f4cc3994e 0x26d46608620998b 0x221c3e285fd15c6 0x330625284b3096a)))) (q (q (q (w 0x1c4663c4690929 0x20ac0b381a90ada 0x20aa664c109023e 0x139c2b581671796) (w 0x290c5028cc90a46 0x2f2e3b4875f0dc6 0x1ed443b864b165d 0x32dc3f484e703a2)) (q (w 0x2f2e5e5857d0b06 0x2f2a664c62b0a45 0x222c33888731982 0x1a5443a8a7510fa) (w 0x10646494bcb9112 0x12cc44385fd1692 0x32ca660c883094a 0x2b8c2f98c930a2a))) (q (q (w 0x192c3d34ccb8bfa 0x15f465b84e718b6 0x32ec6658887197e 0x109c5638a751116) (w 0x2f2c660887d110a 0x2f2e444869510ea 0x1b8c0c84c5b8cd2 0x32fe1e683b2996f)) (q (w 0x32cc660c6390be5 0x15a423d85fd15c6 0x1d0456e8c4c9967 0x32cc44384b30b86) (w 0x1d06442856908d2 0x327c32b85dd1929 0x17f457189b50d42 0x325625284b3110e))))))) (q (q (q (q (q (q (w 0x316c44284270e81 0x222c43e8a751796 0x32ce2fe86a08e83 0x14144b34ccd879a) (w 0x28144a780e50a42 0x15f43af87611486 0xec2667c4270966 0xefc5154cd182ba)) (q (w 0x1e8464a84929457 0x109c2b68b8308d2 0x17f44c38ae28f43 0x1dc439e87ae930f) (w 0x12cc6678215194a 0x159c4c388871832 0x189c42288790f42 0x14843aa897b139e))) (q (q (w 0x1e86442842709ce 0x222a60cc0810e55 0x29d43a08bcb0f42 0x332a3a0c87d18b6) (w 0x1fa23d0c8830b26 0x6cc5e0867318ca 0x5740b3880b1056 0x160a5e5c56b027e)) (q (w 0x1a7c4e583d7196a 0x2fac307864b0f26 0x170c2598c930bf2 0x19bc4458887110a) (w 0x221c2598bcb09e2 0x1a5443a8cbb0f42 0xc723d0c7411112 0x2fae1d98bcb866a)))) (q (q (q (w 0x31962f68c5b876e 0x1e864458bd50f41 0x1e822b2c4170ac9 0x328a3a0c7410cd6) (w 0x1e1c3cf89250826 0xa0c124832d0d6a 0x253c30a89670d02 0x2fcc3b1876114e2)) (q (w 0x26d2124c5c30afa 0x2582141c45d08c6 0x3e427e432d86ea 0x11cc60487878ada) (w 0x2dac2c447a18836 0x32562138520924b 0x221265ac4e70a41 0x281465a4ccb8cd2))) (q (q (w 0x24942a78586999f 0x135c268872699a7 0x106c6494cd58b0a 0x2dd42c487270916) (w 0x274e14189d299af 0x335e3a08cd710fd 0x106c66cc6031925 0x336e3a0887f0e4e)) (q (w 0x184c3ca894917fd 0x6ac4458877124e 0x197c2f68ba497ff 0xf34273869f0ad2) (w 0x1a5443a8bff18f2 0x221c25284d90f8a 0x222c4448cd50b0a 0x21fc64985f919ae))))) (q (q (q (q (w 0x337666d84190e82 0x25be0878c4112dd 0x7743e284b717fd 0xdfc631896f1056) (w 0x324c2fc81ab10ee 0x21fc66d87e90832 0x335c66e85350e82 0x15a24b7c8891116)) (q (w 0x139c5d28cdd8bda 0x1f1434f8c790cbe 0x21d44b781e7079a 0x324c2fe88870d2a) (w 0x222c444874110fe 0x21f466d841919ae 0x82c19f8bd892df 0xf34302869f0cbe))) (q (q (w 0x17e45ff869510ea 0x106466b88891926 0x136466a8887094a 0x336c4b785530b0a) (w 0x1d424b7c74110fe 0x1d0443f896f16ea 0x44c088822697b3 0x14942d686f705a6)) (q (w 0x2814498877307ee 0x1eb43d182151292 0x70c1bf868117be 0x150c44388850b86) (w 0x44640588770fd2 0x3352113cae107e5 0x21fc4b787510506 0x77c08846f78e82)))) (q (q (q (w 0x2f44526411183b2 0x109c088882b00f6 0x222c2488669110a 0x1bdc5ec81ab0c4e) (w 0x1d4426c87c5094a 0x16143a0887f12de 0x21f2088c74110fe 0x4464b781110cd6)) (q (w 0x29c433f8add0c25 0xfdc3908723129e 0x21dc49384b706fe 0x6ac0ee81df0f8a) (w 0x1a040f38bda949b 0x281403d87a30f8a 0x170c2138bd714aa 0x2934415810f0356))) (q (q (w 0x2f6437b88870a6a 0x1fa42a9887d1116 0x21fc4b787510222 0x4464b78ccb0e82) (w 0x15ac0d184e7188d 0x2e7415c8c128def 0x107c61885d9193e 0x196c1dc84730516)) (q (w 0x1a842f885f30cb2 0x1d0644185fd15c6 0x25be3d787390e0d 0xa2c6568bcf04f5) (w 0x1a842f885f308f6 0x17644da4a4d8bfa 0x1294259888714ab 0x2f3e17a862095c3)))))) (q (q (q (q (q (w 0x2b844438c7d083d 0x2eea570c8830966 0x2b842b6846917ce 0x22142138b830ad6) (w 0x1bda5e8c1110cc6 0x124c0d5874313fe 0x199443e842717a2 0x15ac2b6846915c2)) (q (w 0x198c44281671706 0x20ac34a88750222 0x149a37bc87f1112 0x3062570c4ed022e) (w 0x126427484ad094e 0x328457085210926 0x154420f4bd1884e 0x32145fe45518aae))) (q (q (w 0x20464b455789ce 0x2b845e884990a6e 0x2b8625384ad084e 0x187239fc73f08d9) (w 0x1e1c2b44bd18bfe 0x181453b86a08f0f 0x1d06526874097af 0x124a526c1570ad5)) (q (w 0x109c3ab874715c2 0x2f661f086a095c3 0x1a825edc4731765 0x1a7a5efc60507aa) (w 0x304e32d8bff87a2 0x2b8260cc6630221 0x1d042f8872508d2 0x211443c88810bfa)))) (q (q (q (w 0x2f9c5d047418222 0x12cc3338873023e 0x22245638741110e 0x21f460c8885084e) (w 0x21fc5dc811110fe 0xecc07b831c8e83 0x19943a04ae1875e 0x1e1a37bc6f70222)) (q (w 0x1c9c249841908d2 0x1d0643e87a1084e 0x4fc0b38c271055 0x44c29384e70ad6) (w 0x1d0c3f486e313fe 0x21cc3a084270e92 0x1f143318667110a 0x21f43d0872709b2))) (q (q (w 0x1614252869510ea 0x1d0637b81111112 0x1d025dcc07b14bd 0x1e823a0c1110cca) (w 0x1bdc3a0855b0aaa 0x313a37bc1111106 0xf94350474188d2 0x1c9a60cc60517cf)) (q (w 0x26d2393c4190836 0x2dac5e84c4796d6 0x313e252862097a3 0x64263cc2970d3d) (w 0x17e45f94c85821a 0x325e0b383b297e7 0x44608886610ded 0x100a37bca7118ad))))) (q (q (q (q (w 0x290c4b74ca18792 0x26c0ea81a4995b 0x54c04d81a49997 0x73c415880b0f8a) (w 0x1fa40d581b9038a 0x335e289897e99ab 0x20260388b291011 0x9ea594c46f0f0d)) (q (w 0x2445304cdb851a 0x181434e4cdf812e 0x338e28a897e99c3 0x2ca262ac53f18a9) (w 0x322c20f4b298836 0x339609f88089917 0x11d442384190f0d 0x339e3b28612908f))) (q (q (w 0x6ac15c8ce98b02 0x31241e684050806 0x33ae1d5869e9893 0x33b620f856d0cb2) (w 0x1f1449381d319d1 0x312443b8ced0992 0x2224443869510ea 0x12942fb828d0bf2)) (q (w 0x21ec23a85f10916 0x17f44418aed0222 0x21ec23a85f1108e 0x2bb433286630222) (w 0x107a423c87f1106 0x16c24f487599b2 0x1572624c4790bee 0x33662fe828316ee)))) (q (q (q (w 0x25fc2b684f919c9 0x2bcc5304ce588ea 0xa346248bef04f6 0x312623a85f10bee) (w 0x25fc2b680f918d9 0x20244c94c6d88ea 0x139c09f80f90a42 0x264e23a897f0ada)) (q (w 0x15fa674ccd50afd 0x12945f9495f92be 0x170c23a8c490be2 0x2214088887b110e) (w 0x2b062fe8ac097e7 0x21fc088887b17e6 0x220c2c988471116 0xb4c35a4bf38cde))) (q (q (w 0x2f545f94c49859e 0x2f56423888b10fe 0x171e2e3821d0b55 0xd4a5f9c3cd075d) (w 0x47c0ca462f8c5e 0x29d44c9887c99db 0x21ec43f884717aa 0x28143b486e30222)) (q (w 0xf342024cef8ebe 0x21ec66a8cee99e3 0x21ec674887f0222 0x211c5ea8a750222) (w 0x12944da484790fe 0x33a60f0840497ab 0x20221c3c3870809 0x202a404c13f02d2))))))))) (q (q (q (q (q (q (q (q (w 0x13ec41581b3149a 0x2f4a405ccdf0136 0x20ae0d58109034e 0x127a5e9c45b0939) (w 0x337c5308cef88f2 0x337c26484a10866 0x13ec0b485708867 0x11c623889468993)) (q (w 0x220c2198cdf083e 0x13062608abc8867 0x107a3dbc4170f6d 0x251e2fe828316ee) (w 0x157620b841b0ab9 0xeda530c5d51739 0x2f8430e4abd8632 0x327c17a8bc897c3))) (q (q (w 0x14923ddc7bb10ee 0x202c250882b0842 0x1eac50289cb0afe 0x1f145f186810f46) (w 0x44443d84a5097a 0x19ac53a887d0cda 0x19a444288870b86 0x221c12486611116)) (q (w 0x221431388451102 0x222c3358a750cd2 0x253c5f042498cc2 0x12843dd857f0ec2) (w 0x17f43a88781098e 0x19ac53a866d10e6 0x15aa3a8c6611116 0x1d4412447818752)))) (q (q (q (w 0x21fc423811110f6 0x1d46398879c8493 0x183c3ddc7650b05 0x202e29e85828f8b) (w 0x264a415c4211519 0x1da43af86e3140a 0x31b4252887f0b06 0x15aa422c11110f6)) (q (w 0x13ec526484789ea 0x221e60685829103 0x264e20d86071925 0x21fc422866314e9) (w 0x21ea526c66f10fa 0x202253ac11112fe 0x1da413d84a30dc6 0x21f42c18acd0a5a))) (q (q (w 0x2f5c252856d0bee 0x21fc6368475108a 0x2934563811110f6 0x1b64672452d94ea) (w 0x19942228af116f2 0x338c58a841f0866 0x17f413d83ab0d3e 0x17dc2f88acd01f2)) (q (w 0x11d45ed8bd70ada 0x44443d888312fe 0x15ec5268ac7110a 0x924296850910fe) (w 0x10ce245841e8493 0x21ec12484f712fd 0x1d9430a42498222 0x2112296c4bd16fe))))) (q (q (q (q (w 0x21fc124887d17e2 0x44466a887a8493 0x3162124c87f0492 0x4940d1457b8c96) (w 0x116622c8b848db3 0x31b2404c64b0d3d 0x21ec124872713d2 0x2e52088c8830222)) (q (w 0x195c34f4249821a 0x211632b869c8e4f 0x13f243fc71506a9 0x1a2c30e488381f6) (w 0x1012345c6070d36 0xcfc34e4885867e 0x12f46738b7e949b 0x2a3613983b294eb))) (q (q (w 0x2232578c14d1095 0x7343f54b7982ce 0x11d427d85709793 0x228c2a187ea97af) (w 0x2f8e0e787ea97c3 0xeda5f8c37f1145 0x7143f54c0d84ea 0x31b62c885f698b3)) (q (w 0x2bc266ac2e30569 0x9e41db4af1829e 0x15341bf8cb099cb 0x339e37d82a29963) (w 0x33ce0a381490d65 0x33d615d82c10d59 0xb0615d82c10401 0xeda67bc1670ae1)))) (q (q (q (w 0x33ee1d98cf9866a 0x226c008800f1095 0x33fe25a87c699fb 0x33f2680c15d0765) (w 0xf5c3504cfd8016 0x341604a82b49a07 0xaca683c10f0fd5 0x9d41d94d0985ce)) (q (w 0x343616d82b29a17 0xada687c0a30945 0x1a7a688cb050482 0xe415b4d13866a) (w 0x15b407c85689a2b 0x294e0878a529a2f 0x69268cc2e70569 0x34760a88d1b83b2))) (q (q (w 0x1f1a68fc5130ad5 0x1582690c1a50132 0xc4c1d74d2396ea 0x349e28c85609a4b) (w 0x34a60b1815f1095 0x158a695ca450929 0x328a2afc55f0832 0x226c67e45638ea2)) (q (w 0x328e26685888ea3 0x219267ecc591019 0x54c665486585d2 0x6e40e2882d101a) (w 0x328c44b4ccb8fd6 0x1012665c1ab1996 0x2ba44514d2d87b2 0xad2697c54d0a7e)))))) (q (q (q (q (q (w 0x170c6124d31813a 0x16f41204c258592 0x1a044b985ac9a67 0xdc298813292e7) (w 0x34d612a82408a63 0x212a69bc94f12cd 0x102269cc0970122 0x8c41574d3b83b6)) (q (w 0xecc07b83ae9a7b 0x350600681329a7f 0x21cc4e3809919fd 0x5fc14a806c938f) (w 0x145432f429582fa 0x1e743284cff8c76 0x11fc307479d8652 0x1dec3a384a90926))) (q (q (w 0x20126a1c9310f16 0xce418e4d458392 0x35262fc86129a8f 0x7f26a5c7750b55) (w 0x299a6a6c0f3005e 0xa926a7c20905b6 0x121c27047038e06 0x27ce4f983f69aa3)) (q (w 0x7f26a9c12b10c1 0x49c51f4d5581e6 0x1e344a7867c947f 0x356613f8a9a9aaf) (w 0xada6adc27318b5 0x27ca6aec1fb03f2 0x4ac0d349f386de 0xefc0e383f49abf)))) (q (q (q (w 0x130e26187d29ac3 0xecc1db83c70639 0x17dc66d85f09ac7 0x359609381a299b7) (w 0x359e3fa81270fcd 0x17da6b4c1650349 0x86c54d4d6b88ea 0xb2c3e4421b8446)) (q (w 0x35be2fc85f49adb 0xa841ab826116ad 0x35ce18383509ae3 0xa82615c2c91855) (w 0xbac65046fb8df6 0x1c744f683509943 0x35de1648aae9aeb 0x35e60b080f50351))) (q (q (w 0x27126bdc1530ad9 0x35026bec129024a 0x9846b74d41800e 0x35fe25286129adf) (w 0x15aa6c0c22111fd 0x15aa6c1c41f09e6 0x1c40d44c5198a2 0x110e22d84429b0b)) (q (w 0x6926c3c335063d 0x19c54d4d89829e 0x176430e406780ca 0x17cc24485f69537) (w 0x363625b8c109b17 0x363e03e808b0f81 0x363c41a80790f9d 0x364e21384969b23))))) (q (q (q (q (w 0x1f126cac4b70c29 0x360444b47c58966 0x34ae69585829b03 0x47c5c64d978966) (w 0x366e08f85229b33 0x230441881bd0f95 0x20d40a288149b3b 0x5144104d9f9152)) (q (w 0x297a6d0c8b5107e 0x18042f94da3821a 0x369e08f8b949b4b 0x12626d4c4b30929) (w 0x36ae4738917084e 0x1d0a6d6c2c91179 0x109c5f686b78d6e 0x22f404588309b5f))) (q (q (w 0x148431885a89b63 0x18c62138a051262 0x36ce3ee82e31195 0x2444007800b0ed5) (w 0xb7416b800a9b6b 0xb7416b8db49b6f 0xb7416b87a49b73 0x3c005884e9b77)) (q (w 0x2940d34dbd9162 0x7ec0fc82ae9b7f 0x31726e0c00f0016 0x317615982af00b2) (w 0xeca6dec0111b79 0x34fc62e4dc382c6 0x37060088dc09b8b 0x1d726e2cdc50765)))) (q (q (q (w 0x4441d800b001e 0x444294dc79076 0x3726462800b001e 0x81a6e5c0a510a5) (w 0x372a6e6c09f014a 0x257c33f4dcb813e 0x373e29e88be92bf 0x37460af816310a5)) (q (w 0xeba6e9c0fb0ae1 0x2bbc1ad85f3052e 0x109c45f429784e2 0x19a43358dd5918e) (w 0x376619d83ae9baf 0x376e12b8253055d 0x2b82522ca450b05 0x31e434d4ddd87aa))) (q (q (w 0x377e13682b698f3 0x17ca6f0c6091a9d 0x37961368de38c0a 0x379e1358b030765) (w 0x239a6ecc3331bb1 0x203a6f4c4b5097a 0x12f44b04deb838a 0x12526f7c1cf1bdb)) (q (w 0x17f430f4df19486 0x37d60a68d649be7 0x37de2c385350d01 0x37e62c4848d0309) (w 0x4a6b2c15f1ac9 0x37ee0528099013e 0x37f609580a50351 0x37fe1c4838b0015))))))) (q (q (q (q (q (q (w 0xec2700c0330351 0x2c40d44e03863a 0x3802703cd551c0b 0x2a4c7014e018256) (w 0x69402d83b29c07 0x35341d84e0982c6 0x194c34e4d4d834a 0x383621388929c17)) (q (w 0x1ba707c4271139 0x384606780d7091a 0x10126a6ce091a99 0x9d46ec4e09878e) (w 0x38561e883ae9c27 0x1e1270bc2750bed 0x101270cc1a7006a 0x102253dc69f14f6))) (q (q (w 0x384c2024e1b8716 0x73c53a4e13878e 0x8ec15a4e1d8a9a 0x34161178d049c3f) (w 0xab611780950559 0x35d41f84e2185be 0x134c26c841e9c47 0xbc01a82b49c4b)) (q (w 0xb8416d8dc69c4f 0x11ec0ad856c9c53 0x38b62a687e29c57 0x38be04880970eb9) (w 0x1842718c4b30b01 0x38d61648e338b86 0x38de17682f31b8d 0x28462908a110925)))) (q (q (q (w 0x100a680c3d71a01 0x6c0214e39879a 0x2f42c1849708a6 0x32445714453896a) (w 0x1a544204c918bfa 0x38f61b787e29c77 0x1a7271fc06102d9 0x17f4720c65b07a2)) (q (w 0x39160e887e29c87 0x1612723c5db1be5 0x2c1c3f14e4996d6 0x12942608835084e) (w 0x19647248839136a 0xbc412b88310d26 0x20b42ed883b1c8e 0x20f433288370cce))) (q (q (w 0x1a14571483b8cc6 0xbc471c483b9076 0x390c41d8dc69c97 0x20bc3308e3a9077) (w 0x17f434e483b9076 0x185e30b869a9c87 0x15aa726c4db083d 0xf8c34f4e4f82ba)) (q (w 0x97423185e69ca3 0x7143f144638d22 0x27541524691900a 0x1ed62a187b49ca7) (w 0xfe020803f13c1 0x1fb24f0c475093d 0x1fd272ac8b90a86 0x138a72bc7eb0ce6))))) (q (q (q (q (w 0x179a72cc0ab0132 0x150c3c44e5b88be 0x14f44c64e5d8fce 0x200c29f8904931b) (w 0x25f44764e5f931a 0x39861c2840892fb 0x106c2714e6385ba 0x5940fc4e658832)) (q (w 0x25f447c4e6782c2 0x19cc4e24e699cbe 0x200429f89029cd7 0xb5c1ef84029cdb) (w 0x39c602d82ae9cdf 0x199c3398dcf1199 0x210c29e88369b9f 0x371a739c6670ce6))) (q (q (w 0x26a273ac3dd07b2 0x39c415a49a984ee 0x15c247806c9ce3 0x39de0bf81850d42) (w 0x39e61c583891b8d 0x1f8a73dc6691081 0x95415a4e7d8226 0x57c7354e7f84b2)) (q (w 0x3212735c9a102c6 0xc441d84c85835a 0xecc1398d549d03 0x74c41c4e838762) (w 0x224a4ccc9990f82 0x1d42742c89f0966 0x1faa743c2e905de 0x2d3c2c54e89836a)))) (q (q (q (w 0x3a2e04588928b17 0x160a683cd071129 0x3a244164e8d8966 0x3a3e1f386a09d13) (w 0x2bba576c59d15d9 0x16742c94aef8b3a 0x337e04e8cde8b27 0x36726bec12d1af9)) (q (w 0xe469949999332 0x25f64c6897c9a67 0x1e924c6c09b1c5d 0x18b43ce47a58022) (w 0x131e2638a9a8f3b 0x34326cec2111bc1 0x84414b4d0d84da 0x305629f8c14852f))) (q (q (w 0x2d210dc1f10435 0x4d2059c0b3000e 0x353a05ac1310012 0x346ad41318422) (w 0x32c60e88cb0826b 0x125a6a7c1db0169 0x356e21384b500fa 0x36f2662c63d1989)) (q (w 0x240b64dbd9162 0x4343f64de1800e 0x5340bf4e2f911a 0x1012081c3d90206) (w 0x1c45614a4d949a 0x3a461c884029587 0x3a4e1c183db0805 0x100a74ac9310b59)))))) (q (q (q (q (q (w 0x3a666e08e978706 0x85274dc4270b59 0x170474a4e9d8ee6 0x167c2d0861e9d2b) (w 0x82c338823e9d3f 0xd943368d86847f 0x1b626c3c009005e 0x7144084ea1829a)) (q (w 0x3a9605281fc9d47 0x1f0237bc6f70f51 0x12cc25b883903ce 0x106c27185848f53) (w 0x18c13d4ea78832 0x2f32754c5f30be2 0xfe434e4bcd83ae 0x173e65785ce9d57))) (q (q (w 0x3572657c1d71a59 0x237a696c1250252 0x267a756c7d3096e 0x2a4559499f8132) (w 0x3ac60e787e29d5f 0x248273ace750809 0x3572759c9190b86 0x36dc0078eb58022)) (q (w 0x1e2275bc2d705ba 0x2454005800f0022 0x1c23c86a89d73 0x3af613a8dc49d77) (w 0x17c2247c48f00dd 0xec275fc6210936 0xbc458b4ec181e2 0x3b0e2a187e2962f)))) (q (q (q (w 0x7fa762c6090d41 0x1674005800f0022 0x3b2618787a49d8f 0x3b2e3ee84b711d1) (w 0x128a38cc6e50e31 0x178a56fc0a915be 0x3b36349858508be 0x2f4a767cbe11129)) (q (w 0x19f25e9c5e308be 0x374c1d84ed18b86 0x5043594dd382d2 0x5742b64ed38286) (w 0x3b5e04a82b69dab 0x3b6617482ef1d91 0x1cca76dc317075d 0x12f44b14edd9892))) (q (q (w 0x3b8611b82b69dbf 0x17ca771cad50f09 0xb2c3e04ee58526 0x3ba62e185aa9dcf) (w 0x3172775c4cb0c45 0x109c41a4eed82d2 0x39621380e49ddf 0xdd42a181131285)) (q (w 0x3bc618383529287 0xec2779c0c7015d 0x4ac6b34ef587a2 0x443f34d678a3e) (w 0x1fec00587fb001e 0x3be61358d3e9def 0x3bee008800b03f5 0x44007800b10b1))))) (q (q (q (q (w 0x8bc1574efd91c6 0x239411088929dff 0x24ee49d82a49e03 0x2c781c1fb15b5) (w 0x196c7638011001e 0xbac3a98e430b46 0x1a546de47538806 0x19846da83cd1e0b)) (q (w 0x3c1e3a983df07b6 0x3c1c784c9f90021 0x1d4e3a983db07be 0x1d4e3a982f11c8d) (w 0x3c0a723c4d5083d 0x1d4c1c4838b1d8e 0xe5413d8ada9e07 0x1d4c1c4838b1d8e))) (q (q (w 0xf3434e4f078536 0x168c78388b11e17 0xe2c1c48f030016 0x37ca781c5fd0ea6) (w 0x3c2d1859f1d56 0xe241c585fd1e06 0xfe46f94eab8ea6 0xe2c75580110b3e)) (q (w 0x168c34e87530712 0xe242fe8eab0022 0x37021fcc7530716 0x30c41728eab9d3e) (w 0x1d4c1c5838907f2 0x1a743468df287f3 0xfe41ef82eb0ea6 0x1f447443f98bfa)))) (q (q (q (w 0x22cc34a89188d1b 0x30c634a88a08ea7 0x4343fa4f03911a 0x8845ad4f07823e) (w 0x44005886096b7 0x7043fb4f0d801e 0x1ef2787c7d31032 0x1b2788c1c9038a)) (q (w 0x15e0c2817f00ae 0x1fb4417810f1155 0x341e7838d069e27 0x3c560da81b90fa5) (w 0x3c3278bc00f0025 0x28a415148fd91fa 0x4400587669453 0x1012484c909001e))) (q (q (w 0xdd43fe4f0d87b6 0x36d60088db49e33 0x299278dc3751001 0x275424a4f1d8442) (w 0x88448d4f1f8546 0x133c3114f219146 0x38c4045896a9e47 0x256e4ad8c849e4b)) (q (w 0x109c793c08b0931 0x3cae08f83549e53 0xa94150804b1ab1 0x3cbe0a28c849e5b) (w 0xfc2798c1db080d 0x18a42d54f338df6 0x378a79ac67d0c53 0x109c3e14de384e2)))))))) (q (q (q (q (q (q (q (w 0x1de63bc85aa9e6f 0x68a79cc2610541 0xb241fa4f3b805e 0x3cfe0db87f69e7b) (w 0x3d061b781b707e5 0x237a7a1c30506ad 0x22c5324f458116 0x3d2679f88c09e8f)) (q (w 0x3d2e163807914bd 0x2322385c70b0f3d 0xbe23cfcb37124e 0xb8c20342f984ae) (w 0xdbc57c8c2a9e9b 0x342604c8d089e9f 0x2f3a7a8c2e9080d 0x341c6294bcf8bfa))) (q (q (w 0x8bc15a4c53912a 0x3d560ef81a49ea7 0x23727abc079106d 0xdfc64d4f5988ea) (w 0x1a044a883f09937 0x3d7613a8d009eb7 0x5446a6cd4d0345 0x3d8673486809ebf)) (q (w 0x3d8e16c82df0dc1 0xfca5e3c549178d 0x341c41b4f65942e 0x3da60aa89c49ecf) (w 0x1fd27b5c15d18cd 0x1c44f04f6d836e 0x3dc668b89c49edf 0x1f447b9c09d13c1)))) (q (q (q (w 0x129425984bd11ba 0x2a5654a88ec9eeb 0x17ea7bbc0990349 0x9dc15945fb890a) (w 0x298e0478a629ef3 0x345a7bdc0a30565 0x39a44434f7d88ea 0x3e062348da89eff)) (q (w 0x3e0e05482370569 0x2e5a5b6c14f16d9 0x11d45f74f859cd2 0x3e2638a83509f0f) (w 0x2fda7c5c0a51389 0xb6c3704bf788ea 0x11cc2fa4f8d85c2 0x3e4668381909f1f))) (q (q (w 0x1fd27c9c2d51b29 0x17c4e24f95839a 0x3e660e187f49f2f 0x3c41598e271f2d) (w 0x3e6e1ee86e09f2f 0x51440b81e51371 0x1eda7cec8f1027e 0xf647cd4f9f897e)) (q (w 0x3e860dc87f49f37 0x3e8e4768e691dbd 0x3d02657c389195d 0x341c1b78af995f2) (w 0x1a9a7d2c8950fea 0xb8c6554fa78236 0x3ea668383529957 0x3eae3e881cf0fe9))))) (q (q (q (q (w 0x3eb61f183e50dc1 0x15da7d7c5d51be5 0x184c2848549090a 0x12f447c858116fe) (w 0x23d43308a711396 0xfd417087230e4a 0x23bc46883b91f5a 0x184a7d8c2b902de)) (q (w 0x3ece3918a711636 0x285c7dac64b1539 0x301c34d861f11f2 0x3ede2e18a90980f) (w 0x188276ec4b91db9 0x3ee632a869916d6 0x1f4269ac0311a69 0x23b47d682df1f62))) (q (q (w 0x194c55088f89f5b 0x3eb67d6869f0c96 0x170c33e8add0c21 0x24cc1d081909f63) (w 0xfcc38e8fa51f77 0x1fd41b788371a0e 0xe645054fa5912a 0xe74505c1910dba)) (q (w 0x341c44a836f1f4a 0x22ac45f87f5106e 0x24cc38e8f409f4b 0x3efe4f485849f7b) (w 0x3e927e0c69511ed 0x3e9645f88371eda 0x23d27d6cfad11d9 0x3d6c60f85c30c32)))) (q (q (q (w 0x23cc33088f90ac2 0x2dd42c486690a6a 0xae47d681d90b0e 0xdbc1f98721129e) (w 0x170c47a4f5b8fea 0x18ec3408fad95c6 0x15ac5488aab1cd2 0x3f0e47b81530cc2)) (q (w 0x3eb27e2cae311e9 0x23e42b086810caa 0x19a4330853511e6 0x3f0c0ec858716ea) (w 0xdbc1f98721129e 0x22ac18388f70fea 0x3eb67d288bf112a 0x22fc44a8f5b1f49))) (q (q (w 0xad27adc8ab1f82 0x85c5ae88811f16 0x3d6c7e0889506a2 0xdbc1f9871d13da) (w 0x22544558fad0fea 0x2e027adcfa5117e 0x6ac7ca87d10132 0x3d6e45f8fa51eb6)) (q (w 0x348e0ec8d230b0d 0x258c2fe8f7511e9 0x23e469188ed1cd2 0x1a8432586530caa) (w 0x192c5714d238d3e 0x69c7cb81a49f17 0xdbc6918fc09f2f 0xee47d288950fea)))))) (q (q (q (q (q (w 0x348e45588bf1eb6 0x162471285190d3d 0x1fd40e888ed0b0e 0x348c0d58f950fa2) (w 0x22fc4788f5b0772 0xd0c57182fc9a47 0x348c14783e70416 0x23e471988f505ce)) (q (w 0x1a6c33088f30bf2 0x3d6e3918a710cd2 0xfba7d6c2e111e9 0x70c44a836f1eb6) (w 0x22ac40b83bf0fea 0xf9c1a188bf0572 0x22ac7e0828f1a46 0x1b847198fac9eb7))) (q (q (w 0x195c2fc829311f2 0x1a7c35088f30ca6 0x3d6c7e082b90cd2 0xdbc1f7872314e2) (w 0xefc3fa81c3112a 0xae44558d23102e 0x17f460343ef917e 0x258455543ef87de)) (q (w 0x301e31388ed1eea 0xb547d8866111f1 0x23d460381dd0fa2 0x3e9433488f307de) (w 0x1c8c5388721129e 0x22543fa836f07e6 0x22ac6918817077e 0x3d6e4558fc1117e)))) (q (q (q (w 0x1eb433089491ec9 0x348c40b83bf07de 0x301a1f7c8bf1156 0x1c843fa894f1bee) (w 0x23e450b85c307e6 0x23cc1f788f50cc2 0x348c40b83bf0cd2 0x3f047ad88bf1156)) (q (w 0x194c34f43ef9156 0x22fc7cc83ee980f 0x2aa21f7cd23102e 0x192c7d14d238d2a) (w 0x195c7e04df78d3e 0xb7437083db0d3e 0xcfc34f4f5b85ae 0xfbc7ad88aa9ecb))) (q (q (w 0x3e8e12e8df29eb7 0x37de7d18df711e9 0xe443e88f650dc2 0x101c20181e106ce) (w 0x23b47d088f907c2 0x3d942014fa587de 0x31c5694fad87b6 0x15a473f84870936)) (q (w 0x1a6467f8b9d0c42 0x1b847d1840915c6 0x1b8c7c8449b87be 0x192c7bf4b9d8f2a) (w 0x2e7430785f90d36 0x1a545488f750b86 0x23e44768fa1028a 0x205c7d6849b11ea))))) (q (q (q (q (w 0x22ac1f78f5b1f4a 0x1fd4734895a8937 0x23e444a869f0c96 0x22ac7d28817028a) (w 0x126c1f7840306ce 0x313c4b1449b9eb6 0x39a4571864b0d32 0x3e8c20481ab185e)) (q (w 0xf7c37088f911da 0x256e44a83ef1f5a 0x37bc5cec6951521 0x30bc627c7d10fea) (w 0x3dd647688f903b6 0x3e5c1b38099189d 0x23e444a8f750812 0x2582627c8f511da))) (q (q (w 0x256c6274f758966 0x3d6c24d88371156 0x37dc1c7495b87de 0x3cc40d58c2f0fa2) (w 0x3eb44ad84070806 0xfbc44a849b106e 0x2b8a24dcf5b11f2 0x129462b495b9f72)) (q (w 0x14d432585850d36 0x170c340867d189f 0x29c4479895b11ea 0x1b7436f8669129e) (w 0x23c46298c8511ee 0x205c0d688ab028a 0x3d6c3fa837507c2 0x225447c83ef0936)))) (q (q (q (w 0x192c768495b906e 0x253c34f88f311ea 0xe3c36e86691f46 0x314c7d68c8511ee) (w 0x225447c8ae50806 0x205c0a287f50356 0x3d6c4ad840703ca 0x22ac41b849b07de)) (q (w 0x2dbc72c82b492b7 0xf7c37082531f46 0x10242038b750b12 0x126c4ad81df16c6) (w 0x22ac6918f5b07de 0x126e1ef86e087df 0x256e34a866111ed 0x48c01282150b5d))) (q (q (w 0xc1467a86ed0d9a 0xd441aa8d730602 0x112c2e841238442 0x2a72225c5ab0b5e) (w 0xbd479145d1929e 0x1bb602f856c8d9b 0x1ab410a824b0b55 0x21435986a70ee6)) (q (w 0x88415082a700fe 0xa9c1a78196953b 0x315e08a8fa698a7 0x99c10f82191531) (w 0x2b941aa4cf584c6 0x1012691c1a70212 0x1c41524d738712 0x1acc74e85c69bef))))))) (q (q (q (q (q (q (w 0xa822e3c3051532 0xc141cf8a9d0576 0x27b449889a30602 0xfcc34a871d12ba) (w 0x2a8254ec221037e 0xb2409188f51f16 0x27b4498894f0542 0x88438e872112ba)) (q (w 0x216c47688d1153a 0x2e0c6c1412391de 0x205c2fe8153193e 0xae416481cb11ea) (w 0x3a7647883f107e6 0x48c4f6839f1345 0x1a5447b8e9d0e3a 0x23e450b8a9d106e))) (q (q (w 0x23b442d88ef11a2 0x48e44a8221117e 0x48a54ecdf311e9 0x22ac1f7887d12b6) (w 0x48c5ce88aa8247 0x2e7632c84c08247 0x88471a8b591345 0x24e649c89a296b3)) (q (w 0x17f447a8b591521 0x1a541cc86a10bf2 0xfbc43e889511f2 0x22fc45581230772) (w 0x1a7c32988f696b3 0x48c1dc8b590d2a 0x170c54e41239156 0xa942d682b90b82)))) (q (q (q (w 0x126a012c01d004a 0x307c723449b87b6 0x1f442fe8621193e 0x23c415f82bd11ea) (w 0x76c6914a9d8572 0x1fc03a88370fa2 0x17f4533407580e2 0x2a6412182c511ea)) (q (w 0x7415c8a9d00ea 0x23bc46882a70542 0x169447c885b11e2 0xbc46f940758442) (w 0x2a762e085c311ea 0x126c37085fd1089 0x2a762e18a9d11ea 0x15143a5879b0ca1))) (q (q (w 0x16ac33e8681042a 0x23d41758df28e97 0x1e6e2e085c3153a 0x2a764a787770e95) (w 0x1d6110807506a9 0x27b44bd87a30e95 0x2a7437e80750e22 0xc0411088f711f2)) (q (w 0x23dc3cd839f15ca 0x21f447681230d2a 0x225447c88ab07de 0x1d2e79887d08e23) (w 0xd444f687a31ec1 0xfbc43e88950442 0x22ac34a88f70f36 0x30bc388812311f2))))) (q (q (q (q (w 0x17c66d4123912a 0x237423a8c6d0ada 0x1c462c8887d0116 0x22ac34a81231521) (w 0x21403f86b08247 0x22ac4ad8122953b 0x256e32a869e8247 0x1374572c5fd0c41)) (q (w 0xb2416388f50fa2 0x941aa4b598572 0x25744f689310b8e 0x3ccc38e826704c6) (w 0x23bc4688b5907e2 0x1622012c22110b6 0x99e0ee826389ba 0x17f45728c1f16d5))) (q (q (w 0x126c42286e08b8f 0x17f42e382eb05e2 0x79c651449b91e2 0x315e62b86ac8b8f) (w 0x348e45f8aa71129 0x94723c66911e5 0x391a012c69511ee 0xfbc43e88950442)) (q (w 0x391e455869511ee 0x965ac80251c45 0x941cc839b1271 0x225447c8a171c8e) (w 0x48c45588bf16b2 0x1a5455483ef10fa 0x264415140259156 0x1e41658f2f1273)))) (q (q (q (w 0x7943e887f5102e 0x3edc3404b5983ce 0x1d438888f29c47 0x283c371871518a6) (w 0x161c29a8e230f5a 0x21f444a839f16b2 0x23dc24d88f507de 0x947ce88f90d2a)) (q (w 0x63203ac8ab0246 0x79c3e887f500f2 0x388c47a418d8356 0x1a5447b80250936) (w 0x3ea2388c1231156 0x14d438887ad0e2a 0x225403a818d0b0e 0x3e7447c83ef10fa))) (q (q (w 0x1d64558123004a 0x1e6c38886f7183d 0x23cc29a8561094a 0x19a42c38b750b12) (w 0xdd403a883703be 0x126c47a889511f2 0x943fa869511ee 0x23dc33088ab0246)) (q (w 0x17da012c8ab0d2a 0xa4c2fa40758dda 0x135472641238512 0xfbe19d869c831b) (w 0xfba24dc2e11f45 0x1a5455643ef867e 0xd2437bc8ab0ddb 0x1d6c6454711804a)))))) (q (q (q (q (q (w 0x2d6603e84948f37 0x194258fc4db163d 0x142e33e86810a16 0x322a629c28f15c9) (w 0x177420f44d589aa 0x391e2ad85869c47 0x22fa726cf6d106d 0x1740914e9d9f2a)) (q (w 0x3c8e1b8880c8247 0x223a384c7090619 0x25ac2c14f3399da 0x1aac36a814a92d7) (w 0x1b564c882a68297 0x12940694991832a 0x143654f5b8572 0x102c20785269ec3))) (q (q (w 0x3dfe15a81109edb 0xae40388217053e 0x7d40738708853f 0x387e0548e1e8e13) (w 0x2ff27c8c2d107ed 0xf127cac11f1412 0x28c58243c58e32 0x3e5e2138ac48e33)) (q (w 0x52a7cec2df1ea5 0x3b5a7d0c081010e 0x85c3c24fa584ea 0x14ec2568ba09f4f) (w 0x2a415b4fa98846 0x1f3c25987da9f5b 0x1c341a94fb19bd2 0x3ede29f87ee8e1b)))) (q (q (q (w 0x3ee61b7811315f5 0x3f0e13582d90565 0x1faa745ce8b1059 0x1fba5f8cab917e2) (w 0x39f259dcab91676 0x369273ec51f1a0e 0x22c0ca4da584e2 0xad27e4c10f1f8f)) (q (w 0x3bea7e5c2df045a 0x17f43ed4efb801e 0x36d64888db49f9b 0x3f3e163807d155d) (w 0x163c2b7c5ed0add 0x57434f83b10d42 0x3f4e6808fd187ae 0x2c4a438c8710dbd))) (q (q (w 0x11ec2fa4b138592 0x22f403e87ca9fab 0x3f661798fae9faf 0x3f6e58987651c61) (w 0x1d9671887651785 0xf127eec2c91b61 0x3f7e195827f048a 0x3f862ba85730e65)) (q (w 0x364a49dc93b0b59 0x2472729c2211ca6 0x165c33d4fe38bfa 0x27c4795459b8b36) (w 0x3da60ac8f689fcb 0x3f9e0078ec91de9 0x3fa60b5816910b1 0x3c5e00580111e2d))))) (q (q (q (q (w 0x33a7f5c69511d1 0x19a44724fed80e2 0x5640aa88609fdf 0x2a5e54b835682b3) (w 0x3fc65218a0501c9 0x1a0274dc2211d35 0x16ba7f9c3710a7a 0x3c8c4124ff5884e)) (q (w 0x224c1b888ea9e47 0x2c008876e9fef 0xf8c6de4ff9801e 0x443b64ffb87ca) (w 0x2052008c00f0016 0x26fc4084ffd8396 0x4006274872a9fff 0x2292801c1b31021))) (q (q (w 0xa2477d50058d2a 0x40261ef8ec4a00f 0x22e2805c1450325 0x403645988b51da2) (w 0x403e1ef83db1d8d 0x6f43df501185e2 0x3b9c41f50138366 0x82c10782fa9dcf)) (q (w 0x404c6a287c0a02b 0x22a4045882e9a8b 0x35b66b688b4a027 0x114a80bc1b31759) (w 0x30ca229cfe10d7e 0x17e4590501988d2 0x6bc40c4b2184c2 0x407623d8202a037)))) (q (q (q (w 0x100a7a8c3c91ea1 0x744464501f85d6 0x6e43f750218ffe 0x6fc7225023837e) (w 0x1ef41748ef69c8b 0x1f82812c1bd0372 0x6ce34881b90366 0x7aa348c5fd14c1)) (q (w 0x409e202840305ea 0x2e9a008c90d0021 0x3fba5d3cfc90966 0x2e1c2b985630b86) (w 0x1a544a7875f11d2 0x1b7449984bb0972 0x23ac6cf90171782 0x22a447088cf102a))) (q (q (w 0x2ea27f7c10f174e 0x1fb404584b3028a 0x405e3f087ff0fe6 0x40a645a86951239) (w 0x22aa7f7d0171fde 0x109c48b50179f82 0x22c5d38a532057 0x1fcc2a688eaa05b)) (q (w 0xe0c5ef8dc6a05f 0x38ec4175031870a 0x40d677d83aea067 0x14b281bc54d1171) (w 0xba479850398b86 0x40f677d8bf2a077 0x1efa78bc7d71e2d 0x3c4678887e1039e)))))))))) (q (q (q (q (q (q (w 0x3fe677b81c51ff1 0x231a81fc3df2075 0x40dc3f650418b86 0x410e34a8800a06f) (w 0x78470d50458fda 0x12cc4a2504785de 0x15e42bf8581205e 0x3ac60de8eb0a093)) (q (w 0x3ac43e081b90f79 0x27461c289d09d63 0x2072825c1510765 0x20767fc8ef7038a) (w 0x1f3c4738def11c9 0x36f27fcc7f311d6 0x3ec44b5504d8706 0xf84674504f9b22))) (q (q (w 0x23a45d3891c99d3 0x22d2828c53f0372 0x414434a88a9174e 0x14fc0dc902c974f) (w 0x1b8c5028c42a05b 0x192c5aa87ad0f46 0x3aa2621c10f0d3e 0x402456390538bfa)) (q (w 0x279482650558ce2 0x3fbc0f0869519d2 0xa6c82a904f20a2 0x199c087853f0372) (w 0x2b5475d4fef8cda 0x2bbc23a8cdb209b 0x413e28f829b0ce2 0xe0c8134fef9fde)))) (q (q (q (w 0xebc1d88efb02ba 0xf3442e90091d92 0x1b743158d36a04f 0xec409f8b91188a) (w 0x21745ef88eb1d92 0x23944738667079a 0x14fc0dc8671205a 0x3fbc813866d20a2)) (q (w 0x3344f0502d8af2 0x101417d80c520a3 0x17dc77d83831d2e 0x217423a8aef17be) (w 0x409c8169057879a 0x3fbe7f785790536 0x6e414d9053174d 0x19b4577904f0a7e))) (q (q (w 0x220a5d3cfef0412 0x57472783b118a2 0x101417781eb1107 0x2e9c1e6866d1c72) (w 0x15e428f8fef070a 0x21960f08864974f 0x1f72641c6e31905 0x365a7f7c8e9096a)) (q (w 0x199c47c502d8116 0x12cc4b5504f8ce6 0x14542b5496b8116 0x416e13c85f6a0b3) (w 0x407a82ec54d209d 0xe14725501f87be 0x40248298e4ba04e 0x409e2bc829b15de))))) (q (q (q (q (w 0x1a82670c3df19c1 0x36d282fc3df0c0a 0x418682f8f059e0a 0x19b45d38673202d) (w 0xd2433986f6a0c7 0x41960f0817e8def 0x170c81687410f89 0x413c47988f511ba)) (q (w 0x41743388ac70ce6 0x19b48138ba70372 0x1f441779056a0cf 0xa6c71c82b90a5a) (w 0xe14370506991ea 0x170c5ef90690706 0x19cc82788f311ea 0x418c833905d0ce2))) (q (q (w 0x2e9e0dc8ba7204e 0x2e9c417866d1c75 0x160c318875e9c77 0x415c41a86318966) (w 0x1f041778673106e 0x199c42185c30a5a 0x6ac4208e390572 0x392c41f83cd080a)) (q (w 0xa6c2bc8e3b0cda 0x39cc5d38671107a 0x2e9c71d9031174e 0x38ee14982fa974f) (w 0x170c25e82cb0c29 0x409e3c586149ce7 0x33a415c892f0f79 0x410a818c3e10806)))) (q (q (q (w 0x410e5d387ed0cda 0x14b2827c53d1489 0x7ec2fb505d8596 0x26ae4d582a2a0c7) (w 0x38e47258e3b186d 0x13c070814a9c97 0x40c40c981950446 0x1e5450786e3054a)) (q (w 0x1ff433388031ce6 0x392c17887ff0ce2 0x7ac3de816f00f2 0x15e414d87e50fe2) (w 0x38e415c8395174e 0x410c1e684050356 0x2fcc6488efa9c97 0xf3442e8ca11d92))) (q (q (w 0x22c82b87f29943 0xec4130813f1356 0xbd41778ed917e6 0x101415c81ab1c96) (w 0x21745d3829b1c72 0x3bda725d043079a 0x392c1c1838517be 0x3282725d043174e)) (q (w 0x1f8a650ce3905e2 0x3ec25d3cba71c96 0x22aa725c4a50942 0x9ea76cc7ed0a7e) (w 0x2346b44aeb95d6 0x40c60948c689ad3 0x1f72527c3dd149d 0xa64247468d8d1a)))))) (q (q (q (q (w 0x123e14d879e8533 0x3fea3cfc3491cf9 0x147c7354e7d87ae 0x2db60ea8b6c9cd7) (w 0x361a5e8c41d17a1 0x3cc7604d878062 0x3fee81290229d83 0x173a533ce9f14cd)) (q (w 0x144c75345cf8b2e 0x17ee2cc85fa9d4f 0x3d2a67ac1f519e9 0x7d454c4f4b8376) (w 0x220e1eb88829533 0x2e022b1c59b0ac5 0x77c5b8459b83ae 0x40e0eb810296e3))) (q (q (w 0x15b2812c4b50929 0x16843d2504380ba 0x29b653685f3075e 0x3a7c1ad82972069) (w 0x4a409281faa06b 0x419e0fe83b6a0af 0x41a63b781c50fcd 0x4c3c48e1d0ed9)) (q (w 0x28a42c140138fce 0x1c400980a71f62 0xbc42fc83610352 0xc5476486a104f2) (w 0x32fc1d882610512 0x76c0d583cd10ba 0x15e45d38e690572 0x199c71c8ba702ce)))) (q (w 0x28a61468efa8027 0xe141c186a1192e 0xf3442e8ba70026 0x40f63d2903c8027) (w 0x10141c2838317be 0x4e1e6885d0026 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1080962878159519856),(9,7896075761092389511215),(16,827042477460455760500823244872),(18,117660227911766),(31,16617053857904990317674203731435069449),(41,126033247002113479417102347),(43,61662153550824910076674192),(51,16616688715103144019930474951534026758),(58,15168258187),(86,6420237140058287759494),(89,927837191354318991),(90,117659959279767),(114,465561775529117575319551556915063255744546),(129,869294244556415123),(136,1425454),(145,97318390063243),(152,9150670557827942441133),(154,8929066404873044705419),(165,163425615864559321056148537350),(172,8264983604474263158880),(198,1085492868750647441),(199,2089306092920087586909012038434833),(217,86871888371745),(252,91819019944070),(253,94018043199622),(254,98416089710726),(255,124804368777350),(256,14905419600110310195234),(257,92918531571846),(258,95117554827398),(259,99515601338502),(266,23757471843),(269,2089335797133173826439968242941962),(275,1441216206551318560),(276,10847144907794660253702),(277,10847144912192706764806),(286,1035927981531660455),(287,824258249289425030),(288,1035927981128999046),(292,16926990841650492131713038),(305,132506251952273),(307,132506251944081),(308,1342104577746755594),(317,837765199746654346),(321,16175014089),(323,18112759891526742782501742838389424141),(330,61661120465599488792330378),(331,102816753836205),(332,130302598029450),(335,3288653839),(342,6494042137350382952583),(352,122105197422654854925770786),(380,8855301948225745174700),(389,282280554095039643588122443794),(390,11289920815357093109778),(397,837769598330101906),(398,1089971177462849682),(399,1089973376486105234),(406,299615645461932312131952443417),(428,837771247530205330),(448,693282995252667918627511648273),(451,1121502422705299616),(454,136352328261814),(456,136351858475181),(482,247606446115881701997610811420),(503,15839207605),(508,16712081601),(522,2271889873848535144671761798807592),(534,12027736546106405347334),(535,12027736550504451858438),(537,1067478470241165512),(545,1049465171377447046),(549,891425031574052344718489354278),(553,17678366104435189346673272208154565777410110947572537050144782),(556,119310971953353),(561,131957033476281),(566,181424519471114),(568,113813211979918),(583,1080969473349263407),(589,132503567720617),(608,1085492868750647503),(609,8265082711157211136016),(611,1121528814205788361),(612,133604220297363),(618,75264524664629064541733009),(631,1522279351851835410),(645,113652751966364216383176756),(662,34155991763778151360233489),(664,109413622014098),(680,1121521666105204940),(683,10551929468962868559903),(685,1121521666642092236),(686,1117015867454570701),(687,136354476007638),(689,7626485626920758319577906935300162),(690,136354476007629),(695,130306222153882),(699,30226576963107594317611036),(701,1657388991886721104),(709,8412728725739174199456),(711,136355885244595),(713,1859799),(717,106113543676046),(739,123708951240849),(742,13282160193960348811304),(743,297137347494716228791800496162),(744,1896143544348737592),(752,1117024664621465800),(753,1080992019110232232),(754,1117020816129196200),(755,1117024664621220008),(765,4021809089018348453932),(779,134156593733841),(788,13208395741161340067878),(791,93696068076206599713513494),(792,2332756910304692370853152015638560),(800,15838961803),(808,1675403390463148084),(815,1117027414004367540),(837,1121528812930728141),(838,8929151952371149299727),(840,132506654875817),(843,26106282042),(851,14351864145614343323654),(852,8486466158039661658246),(853,14647012050793696149510),(854,14315123789751604543522),(855,2312442300355490579888528234397714),(856,14942159955973048975366),(857,15089733908562725388294),(858,15089887040847405711394),(859,1508763056686546982),(860,3023169),(861,1292559484488826894),(862,3547451),(863,3350793),(864,2271889873848535090615370251567138),(865,3481873),(866,3514641),(867,3547409),(870,1085495067438227601),(871,3449113),(872,3514649),(873,3547417),(874,1292558934397468686),(875,3416349),(876,824246703410593939),(880,963869287847886934),(881,3547423),(882,14794739135668052885538),(883,26576044090),(884,32946918275615548856664098),(885,27381350458),(886,5771845686),(887,10336002195),(888,3186983),(891,12483747926),(892,3186987),(893,1445681871819456550),(895,3481903),(897,34155991687194967395319822),(898,3186995),(899,14315123807345938333762),(900,282270278373146871828672757766),(901,3055923),(902,1589801458478759958),(903,1400655222267117600),(904,14362820694),(906,3547447),(907,13872496542762075086873),(908,932341341543014539),(909,80273610948675),(915,16308994229),(916,3187015),(917,2028448957264014187361744988487686),(918,3219795),(919,14647165200672710262850),(920,14942313105852063088706),(921,15052993570294320398402),(922,3252579),(924,3187019),(926,3318091),(927,224305472954378),(928,15167496267),(930,24181431311140196295327758),(931,3514703),(933,64684652639368610373615632),(934,3318099),(936,819754099772031030),(937,133056343523430),(939,3514711),(941,16175087821),(942,711649014735487006),(946,34156139369260889183739936),(947,1035908187906162790),(949,1089951383434608754),(950,1080944184179867760),(951,702641815480746012),(954,3023207),(955,3449191),(956,1400676665629884454),(960,115461406023859),(962,102816082608270),(963,133055269994698),(964,1116972981198831736),(967,927808048926761015),(968,3579064710499651502097),(971,3383667),(973,9187564045975227744456),(974,222109201236019),(975,86867257516055),(976,16242098381),(978,1026919683100868776),(979,299616552525258930575983132742),(980,58336611359628461123166238),(983,12323911273100780077126),(984,11806208973589243494429),(985,34156139261156903793066016),(986,4464634531228745654297),(987,1035945575999725773),(988,74962293182703809416765640),(989,1661881594719895584),(993,23879015370781403396653070),(994,34156139369260888915304480),(1011,80273610948632),(1028,1540213),(1029,12987052816778589241376),(1038,6641602578040792817697),(1044,846779546229530781),(1045,113808983597127),(1053,1121528809910419486),(1058,133606502006965),(1059,14295449747),(1061,819735405792378934),(1063,837749804301860922),(1065,864771402066083904),(1066,720663362090991755),(1068,927821796849270862),(1070,1876156),(1072,1008886590141939808),(1074,106114483200145),(1076,36573843362462369484898329),(1078,132506721845421),(1080,1292595222710714416),(1082,1117025763797401800),(1087,1950089428668301334),(1088,16308740243),(1089,133055269789853),(1090,1103488024195801248),(1091,36574286156395326617550880),(1150,1008905284121591904),(1156,1035926881885814886),(1169,8264925050529462878257),(1170,1085492869623087264),(1171,864786795631353905),(1172,12322934001327489499206),(1173,1026940026280878283),(1174,113813011112078),(1175,11142049619144025038865),(1176,3383655),(1177,3383583),(1178,2629919),(1179,1445673074652561430),(1180,1292559484488859662),(1181,31435871654537908059422734),(1182,9150621011627119288416),(1183,1117019166458298457),(1184,8486047271590759768153),(1185,4464580488031405129753),(1186,1117024664016519257),(1187,132506453745868),(1188,3547457),(1189,2941215),(1190,1292568830941724704),(1191,3449209),(1192,3088705),(1193,1445722008624889912),(1194,36574286156377732283760672),(1195,3088753),(1196,1697919188905623600),(1197,16309199036),(1198,3383599),(1199,36574286124867380446691360),(1200,299615645461932312132019552281),(1201,36574286124865180886564896),(1202,12986944725439260139551),(1203,13872496542763753201752),(1204,2892063),(1205,279803768576604364068803043350),(1206,1585381974309797920),(1207,6774572421017909044438524787998786),(1208,932332544376094859),(1209,36573843430029008950460454),(1210,8855473062466563088465),(1211,8855148803293056737310),(1212,102816283967647),(1213,3481959),(1214,123159664599129),(1215,1720527),(1216,3023183),(1217,1026937277300465809),(1218,11142297321521979711530),(1219,133606837739722),(1220,134706483790026),(1221,3023151),(1222,932325396946477086),(1223,11806425149669892284448),(1224,14206428078128464511811598),(1225,136355684163789),(1226,8855139778499468304443),(1227,12987016787981636935697),(1228,1008911880251637793),(1229,1094477525801844870),(1230,1013423728900579470),(1231,1013406134097330321),(1232,968374535870169230),(1233,11437526296992653131814),(1234,34156139369264188121284678),(1235,36574175493949131160223792),(1236,129754184671371),(1237,14508844018487257410519054),(1238,10551974489564368805902),(1239,837771247731761298),(1240,16375980203),(1241,1013416029701980302),(1242,16175136976),(1243,869282699550081164),(1244,125359426371738),(1245,16175087818),(1246,19647258394216945615552526),(1247,103914385440826),(1248,102816283861146),(1249,932341340871843994),(1250,963850593868234838),(1251,55011991501149145550733358),(1252,851267201528234014),(1253,3514721),(1254,2892097),(1255,3481935),(1256,1085473625350676640),(1257,132506252288160),(1258,2744623),(1259,3449143),(1260,1292586425543950368),(1261,7637726759670443630735),(1262,1013416029567746188),(1263,86322065752122),(1264,13960339598),(1265,1040449725382910154),(1266,12953428128),(1267,1445681871819423758),(1268,1026944424327389391),(1269,8301989711202151415872),(1270,3383607),(1271,1445722008624758840),(1272,2629943),(1273,19647073926779507122053142),(1274,2810167),(1275,1292563883072208918),(1276,229),(1277,119311240405195),(1278,1013429227398774944),(1279,3449175),(1280,2810143),(1281,26599578080260235488083990),(1282,3383639),(1283,3088727),(1284,1292563883072307222),(1285,151046518514938761147261861910),(1286,1292563332980850710),(1287,3547439),(1288,26599578134329822517215302),(1289,869298093920985248),(1290,106114617548960),(1291,9150548936445525671993),(1292,9150593984536427307062),(1293,2892119),(1294,3514655),(1295,9150593972441799458873),(1296,64684652643872754857623598),(1297,932341891634380959),(1298,788217906391629963),(1299,106115422896282),(1300,1067478468093370536),(1301,29319845722916825340444701),(1302,102815008735374),(1303,7084265876919165763648),(1304,102816149790886),(1305,788217356300238987),(1306,842269348257251467),(1307,129755929600175),(1308,932341340804694166),(1309,133606502359210),(1310,19647258394225192422604814),(1311,118208238706835),(1312,100616052662419),(1313,3383631),(1314,1508759207389298720),(1315,29319698112943135964528654),(1316,2941271),(1317,2744607),(1318,1062955627549466784),(1319,1085473624679514269),(1320,132504104575136),(1321,26599578080260235488075790),(1322,136905372598473),(1323,1040432130981970062),(1324,8486340029205837258813),(1325,8929061886975671803965),(1326,13208413754460270542886),(1327,19647110820264355939139598),(1328,1085497268072095913),(1329,842269899086766219),(1330,14508844000472858901004302),(1331,9150670557827942449320),(1332,869295345141883022),(1333,8486340030308973068315),(1334,559607235364606335574051471528),(1335,132505715417264),(1336,3481969),(1337,7822140150614940926092),(1338,34156139337730741036646417),(1339,13557538989),(1340,1080987070167130256),(1341,106115490037920),(1342,1040445877024571527),(1343,11806208971939372072977),(1344,10335445067),(1345,1035929631336022183),(1346,1026938926702100680),(1347,103366643761203),(1348,103366642786347),(1349,968387732895285383),(1350,846779546028163211),(1351,14429339750),(1352,7651246166),(1353,102816753819802),(1354,1008923970047057953),(1355,16624574905800796888285198),(1356,2028404386284037923462673126735878),(1357,1121528814205796553),(1358,122406174417886809864421391),(1359,13872496542212319518776),(1360,13872496542762679066649),(1361,1117015859333111863),(1362,8053899350),(1363,963817603619823671),(1364,16711041110),(1365,8053997654),(1366,7651115062),(1367,19647258394225192691040270),(1368,117661637009547),(1369,936862532081139847),(1370,10671513742),(1371,8486322025257252348046),(1372,136343804387383),(1373,14094393503),(1374,1094477525197996179),(1375,113257751429198),(1376,16175087823),(1377,87421509361679),(1378,13208332681418425950255),(1379,16242229475),(1380,932333094467453063),(1381,1998957),(1382,15167873163),(1383,15167996013),(1384,13893157006),(1385,72846488503903778604712080),(1386,15167774859),(1387,299601136617913825975664427040),(1388,13872496541113814548536),(1389,16175087786),(1390,958573),(1391,932356185352691847),(1392,8929070911221921120426),(1393,1999089),(1394,16174940336),(1395,7084261359569871495198),(1396,16710811702),(1397,6862972516324592582815),(1398,2040035),(1399,1859767),(1400,6715331001493094449206),(1401,118211057508499),(1402,64987400666154528100458639),(1403,1117027414004408500),(1404,160950341060676716899353174038),(1405,19647258430258388293386262),(1406,14094393491),(1407,1933493),(1408,11745468558),(1409,103915594293390),(1410,96218677321870),(1411,29319661219450040407744537),(1412,14430060743),(1413,968384981230633102),(1414,15839232117),(1415,16309199050),(1416,16309387475),(1417,111225344855148633803726895),(1418,1103514963975757970),(1419,1085473625686335657),(1420,58336906516558436010918024),(1421,1540205),(1422,892989),(1423,1085497268072161425),(1424,71635164107590728847581198),(1425,1855617744771940408),(1426,1013416029702013078),(1427,132506252411087),(1428,133055269953741),(1429,720663361620656174),(1430,14094557338),(1431,16376144059),(1432,16711852220),(1433,136903493427387),(1434,1657454966879428688),(1435,1080943079768596527),(1436,1661876646850478150),(1437,136352327213111),(1438,950371132476932238),(1439,133605092835482),(1440,1040449725315760270),(1441,936862535503962271),(1442,87421241942158),(1443,8855301946026721869968),(1444,74962293209726508034818248),(1445,1103507267595632840),(1446,134704738697353),(1447,1026944424662982860),(1448,7084401006900703273116),(1449,123709018071197),(1450,13872496542762007986201),(1451,102815746965555),(1452,12322785372643845857297),(1453,31435871654542306642878486),(1454,96218408804491),(1455,932356186829086879),(1456,1085491219147604166),(1457,106115020226720),(1458,8855306449626147848336),(1459,1116994424628740273),(1460,9150454358654328406176),(1461,1085492869623087313),(1462,87421711687819),(1463,1117016417008984224),(1464,1013416029701955726),(1465,1094477526070542490),(1466,15101141152),(1467,15839469781),(1468,819742553758187574),(1469,1035858154019414040),(1470,1013397337668722827),(1471,12987016787981636993041),(1472,87971601817742),(1473,1679514),(1474,13960339654),(1475,12986944727638752886809),(1476,6715263390866586460175),(1477,6715398548333900587023),(1478,26599578134303431016529942),(1479,6973675491067398676618),(1480,10551929440923711389721),(1481,123708817023121),(1482,16926990841650492131688462),(1483,36574286084320138514333728),(1484,8855450584058294812829),(1485,103366643826847),(1486,9187582063122516156623),(1487,1544788004408262688),(1488,29319698144468883111936022),(1489,7626978365443625745080110658355225),(1490,134702725243050),(1491,869295344000442415),(1492,29319698112917294823981070),(1493,123709018054801),(1494,10551803340134145040406),(1495,702640708921843736),(1496,114363102093451),(1497,15168282826),(1498,15168299213),(1499,15167996043),(1500,195614173317910347790000766993),(1501,29319698112943136233275424),(1502,16926990841650492131721238),(1503,36573216146123571549315086),(1504,29319698112917294823981078),(1505,13577312604388730871887),(1506,1094477526070411403),(1507,12987052816778052313120),(1508,819690869933482001),(1509,1089975025887764626),(1510,106115221414045),(1511,132505111371921),(1512,1085495068646342861),(1513,8855486620551492485288),(1514,16175136849),(1515,133604555571347),(1516,15839273117),(1517,1851597),(1518,15101263953),(1519,1532077),(1520,1116992769119412278),(1521,819708462119526417),(1522,123708816728209),(1523,15839109277),(1524,299615645646426784365235789894),(1525,73146911988722182323912850),(1526,100949475365906288218857546),(1527,114363102478471),(1528,136351656190009),(1529,106115422896298),(1530,1049444827861950624),(1531,132506252337287),(1532,34156139369260888311283782),(1533,15101198369),(1534,10551929453568162258970),(1535,16376094901),(1536,1445722007819452472),(1537,289712427268365160154757873716),(1538,13208413754460270772294),(1539,16712097980),(1540,1720525),(1541,61146942257473754413815136910865662018),(1542,102816284008602),(1543,3579082724901046706193),(1544,24181431293125797785845777),(1545,16711639221),(1546,3579060207452397232153),(1547,11437373169657520209951),(1548,1417373),(1549,1697892797673570336),(1550,36573843362462369485094944),(1551,16309387477),(1552,869297544366366874),(1553,1612380482799722594),(1554,299615645461891771489036132384),(1555,10551929440373620023313),(1556,10551893412126692425745),(1557,96718234826095207838384153),(1558,596758433233301074223644999712),(1559,1117010361103884343),(1560,133053121257526),(1561,34155069322960886986653713),(1562,34155069322960336895287313),(1563,15839273147),(1564,74055413859582765645103136),(1565,34155991687204313848217632),(1566,1261651),(1567,679963),(1568,1540279456911024150),(1569,465502028024365126823541202969),(1570,26599578134303431016529945),(1571,1085495068847775956),(1572,123616834470152191827386402),(1573,1292568831210225696),(1574,34156139369251542462447686),(1575,13577817012495402729561),(1576,14295728282),(1577,132505111339181),(1578,12618009843415447429145),(1579,16616688722534411402086030355577626634),(1580,819708462119526429),(1581,8929066404872709161106),(1582,792729753094414482),(1583,113650833504966254321401888),(1584,124531165881497916893757472),(1585,12655011418502538395680),(1586,73148756757709544305672338),(1587,1695898),(1588,720663361621205127),(1589,127243907144476693860114454),(1590,133606166577322),(1591,299608089085196348100224221206),(1592,7626953570371634206016490371997718),(1593,1695771),(1594,10552469903115632762905),(1595,15975812660786240938009),(1596,1999021),(1597,13892698183),(1598,16174981331),(1599,12359674331350228484113),(1600,2068998919981883390543564107759622),(1601,1950143852950315030),(1602,10551785325185745502233),(1603,1654811),(1604,614427),(1605,1121526064889823432),(1606,1720395),(1607,680011),(1608,1974453),(1609,136355684122836),(1610,12618036865563303231567),(1611,103366643761311),(1612,136355684122841),(1613,11806461196059701379097),(1614,1085473625686147217),(1615,132506990485680),(1616,1085473625619234999),(1617,123708950970513),(1618,1504253408134668358),(1619,8296332496021207130562548075782162),(1620,103375628089503363965288518),(1621,869298093920854161),(1622,8376882779706391007930357639594050),(1623,1121502422235340957),(1624,4464548965583463874585),(1625,1974460),(1626,1540347076943732806),(1627,1950076232918056982),(1628,1261707),(1629,1532043),(1630,113643491673817066601381971),(1631,106115422830746),(1632,134706483789994),(1633,6775144348107096136484854834585618),(1634,136355885252787),(1635,1504313881341321230),(1636,12618099930801560543254),(1637,932345188155047969),(1638,16174817467),(1639,1860102650487038022),(1640,103366643826845),(1641,1085492869623111840),(1642,869290946491195534),(1643,14564368591),(1644,1117025213773193430),(1645,1017924578943811722),(1646,15906521259),(1647,932325396946477102),(1648,16376144045),(1649,16443416783),(1650,102816283836555),(1651,1445681871819456526),(1652,106115221397649),(1653,134152969347227),(1654,10551929453568162258958),(1655,114363101986955),(1656,106115422945440),(1657,123615100291544634567647238),(1658,247607957310063223079140941863),(1659,115462278439071),(1660,851283146058317978),(1661,102816485294234),(1662,819740900598399009),(1663,136355885244596),(1664,12550750365),(1665,15839223965),(1666,792729753027223687),(1667,117659958239255),(1668,1085463728873529489),(1669,103366643802266),(1670,132502896615566),(1671,932356186829086859),(1672,8486322025257252274310),(1673,16376045747),(1674,896312544523829383),(1675,1654931),(1676,1085463728604979342),(1677,1013397337870123150),(1678,1013412731167154318),(1679,14564368538),(1680,55012581873554787681091600),(1681,963875885588070457),(1682,1094478076094881962),(1683,1117027412326662344),(1684,6899902026121131114550),(1685,29319698112943136232964110),(1686,6752296548333794738314),(1687,819708464468508697),(1688,932341891634348177),(1689,109413622153383),(1690,1049465169229701263),(1691,15532703509397612847192),(1692,7637771781922016583734),(1693,869295894964723857),(1694,1040428282691272873),(1695,103366643761299),(1696,117659959222411),(1697,13245271208861257801798),(1698,711654512695975969),(1699,1103514961828012178),(1700,1657454962584191024),(1701,1661885444017373222),(1702,846779545021571226),(1703,7896075758342134489233),(1704,8265082710607321956496),(1705,67707778714526292569571424),(1706,98416425255046),(1707,1661894790738673720),(1708,16616688737389691836617105506075492358),(1709,100949106403997718168330257),(1710,788210208669253766),(1711,968361891486351495),(1712,11806208973588706598929),(1713,73147133372170714242826386),(1714,968376734960574611),(1715,968361341193633816),(1716,87971601719435),(1717,15168299178),(1718,8855274904080005603375),(1719,13556883499),(1720,6288294749438710112992674367979542),(1721,1121502422705283232),(1722,1445686270402904102),(1723,34154552751084675411476494),(1724,116009148244110),(1725,13557293213),(1726,824246153117778006),(1727,1657439569421631536),(1728,8486511180284925698087),(1729,1094500067468443802),(1730,87421510402063),(1731,6973707030560253272199),(1732,720663362090942603),(1733,15168282794),(1734,34155069304946488477171729),(1735,711647911263723535),(1736,927828394320977935),(1737,12322888959833724805134),(1738,13577312602188029493265),(1739,34155733468823776722681870),(1740,26599578134316075467399194),(1741,12617969311018801094687),(1742,1117025214175502509),(1743,7600896314770914394139),(1744,8855274911783164182555),(1745,160949132097932079029763121166),(1746,132506319282349),(1747,26296202859679909463449614),(1748,12322934001327489499150),(1749,827016490278240978391219650574),(1750,7600923311624432263215),(1751,279805884750272098667825020966),(1752,7600923336362504347663),(1753,8929021365024385925136),(1754,1089970077414260850),(1755,8412584591307564245127),(1756,73147133340642768407642226),(1757,68915892971992665942253714),(1758,837768498281513018),(1759,788217906391597191),(1760,8412526042313250930856),(1761,846779545692659851),(1762,846779546095444138),(1763,810742502202261534),(1764,864790096045736000),(1765,7084337941660231131200),(1766,815247750492995727),(1767,864791740279365696),(1768,7084391984856363483200),(1769,111063292403859),(1770,8486466149785069477952),(1771,1094480267869478976),(1772,102816753819818),(1773,101716571013289),(1774,8929066404873380405418),(1775,96218878623886),(1776,837756402579759239),(1777,15168135341),(1778,15168037037),(1779,842269349196808334),(1780,1080977166776803345),(1781,6862891410292029530137),(1782,299615645461932298936269348881),(1783,36574175471427282584936465),(1784,1860030631871332366),(1785,16175136944),(1786,968361891486474387),(1787,1360165705768886310),(1788,8301958174457740894356),(1789,788217355763310608),(1790,968370137823658119),(1791,9187505475537685807239),(1792,968383331963191431),(1793,73146948904731627220058258),(1794,510083890325488161882828259462),(1795,510085402036187522577743298694),(1796,869297544769216672),(1797,136905507045564),(1798,7600878270131204579382),(1799,8486321976872633163830),(1800,435806883542358030672054009992),(1801,869297544567840928),(1802,102816485359786),(1803,124258371461295),(1804,6899870501473763836039),(1805,1121502421899878560),(1806,36574175493945280184918033),(1807,1040445325188653191),(1808,788223404620783751),(1809,8892380107599735521449),(1810,1026944424327389329),(1811,96768768532615),(1812,8892141388779454971934),(1813,1286283),(1814,711635268088307742),(1815,837769590141607959),(1816,12987016787981905813536),(1817,13577348635934797389872),(1818,111225640025577860217970735),(1819,8892141388778314014750),(1820,106115422945456),(1821,8855504605810728960144),(1822,711604479078096926),(1823,7490215850328657715346),(1824,136905036882101),(1825,16376537276),(1826,86867928686625),(1827,1121521666641985696),(1828,1085492869623120084),(1829,8855328947281171587153),(1830,963857187447775265),(1831,14094393501),(1832,16376045725),(1833,255041945181199821217651351566),(1834,1116994968142667834),(1835,5771804696),(1836,72543260834744847966658703),(1837,1117024664621293736),(1838,9150242661980829327447),(1839,136354474958935),(1840,869295345208991904),(1841,869295345141883040),(1842,1080981022584717456),(1843,91819892498566),(1844,136354475982937),(1845,7932942225441410891910),(1846,1089994262777110615),(1847,106115221545133),(1848,96768768655499),(1849,111225640025575111036100625),(1850,58337459954917691727519774),(1851,6936750478822166659216),(1852,9187347845151808798750),(1853,127004197142558),(1854,103915124400186),(1855,128104850071694),(1856,846779546430816403),(1857,6936818041062713122950),(1858,8855364996965891448886),(1859,7121262966551994310710),(1860,819741997224173585),(1861,7600878300365559554063),(1862,12987016787981637378080),(1863,8707727996186025885852),(1864,9150454358654328373421),(1865,106115154485424),(1866,1860114746121437222),(1867,869298094457921712),(1868,564558995521729838427049132200),(1869,108202698242195238399959087),(1870,963875879145185297),(1871,16175112368),(1872,824246703410618515),(1873,7084252339176946802713),(1874,6604722595743782789258),(1875,8855450582408893153424),(1876,1062973769357050028),(1877,8892141388229699272872),(1878,8265069165717538734161),(1879,936862533691826311),(1880,86871083065377),(1881,9150675058121249792105),(1882,564555066033151200969620537478),(1883,8412584591307564245134),(1884,1116991675178483832),(1885,1035945575932084363),(1886,103366643810479),(1887,8892393617298770231439),(1888,103366643605651),(1889,711635267551420446),(1890,16174776493),(1891,124806650757288),(1892,8412557571359201657000),(1893,8929151952371149840465),(1894,616567892894588976283856076968),(1895,1117010367546597430),(1896,13872496542763753201720),(1897,123615100178952994481725446),(1898,13557522589),(1899,788223404419457159),(1900,963872581348958266),(1901,1094478076094898346),(1902,153824247165813226898073070772647151149090),(1903,299616552525231908976138125329),(1904,824254950485901447),(1905,1017916331868340363),(1906,124256693625002),(1907,8855148803289835233310),(1908,13208413754460270772262),(1909,1085495068646301872),(1910,842269899086971035),(1911,7600770183740147687454),(1912,11437499272096421175318),(1913,63173974858589153736605830),(1914,102816485359770),(1915,98967590600728),(1916,846779546028318867),(1917,1026919682631098536),(1918,927840490828922958),(1919,792729753094529159),(1920,8486430115490425069607),(1921,133053390700598),(1922,1089973376486047912),(1923,117651435413527),(1924,98967590600851),(1925,134156257861819),(1926,106115221594272),(1927,1008892088102420513),(1928,85771571437601),(1929,963872585442344983),(1930,1008885483583037465),(1931,810742502202146832),(1932,1035894441594265655),(1933,1089937637928017975),(1934,255032272593907155633241767950),(1935,24181431311148993462222862),(1936,9150620988537844391975),(1937,9150404801458388541468),(1938,279803768724178316658479456278),(1939,12322780866295170981919),(1940,100949106358957323512569887),(1941,11437373169657520111647),(1942,3367548648892260790728930442054176270729756678),(1943,10551803352778528759833),(1944,869298093987979409),(1945,708159737625585710627062800398),(1946,931039112868091513011654033446),(1947,255041945144283802426570653710),(1948,1360181098931675174),(1949,720663361889624199),(1950,11806425149670160719904),(1951,1008859097451470879),(1952,11806208974138932191257),(1953,11437247068317056942099),(1954,8265069139324829949967),(1955,23878056036510077672480790),(1956,1008911876089978911),(1957,2398328957001978265617),(1958,869298093920878737),(1959,279794095952431733781381193750),(1960,869297544030847121),(1961,792729753027199111),(1962,1013416029702013070),(1963,7895918079570966880271),(1964,117661367976014),(1965,5350195369497797992497),(1966,12550791325),(1967,846779545021571229),(1968,10219793473103403761670),(1969,7896017208799139078230),(1970,12617982133),(1971,963870386419318807),(1972,7896048723000072126550),(1973,13893066909),(1974,188022327369750),(1975,13960339471),(1976,963881380193812566),(1977,114363102257297),(1978,299615645461932311582263738393),(1979,788217906391629969),(1980,96768768458891),(1981,932341891634380939),(1982,1695891),(1983,96768164479022),(1984,12323339334091253866510),(1985,932345739992227975),(1986,5030592243525210099403866614726688),(1987,13960339591),(1988,1950089428668399654),(1989,1974389),(1990,8892294512816187367510),(1991,15839371434),(1992,11806208971938969419793),(1993,13577312602188029632529),(1994,26296202859679909463449626),(1995,108202661326189092844003375),(1996,963817603619627037),(1997,7896075762190894997590),(1998,788222853254332551),(1999,1035951623716331725),(2000,1602473784304346536324238242103311),(2001,132503567728809),(2002,842269348726972551),(2003,102816082411559),(2004,3579060206902842753046),(2005,963849491604750369),(2006,932341341542989959),(2007,132506654736553),(2008,1080977169931051089),(2009,1445758842062897200),(2010,1693488165703065656),(2011,864744460742484032),(2012,26296534923593984359268377),(2013,15237276345301798739990),(2014,10588723865274101784601),(2015,1026944424595849423),(2016,133055268962363),(2017,842269349196734606),(2018,134154780803158),(2019,10551893420373096783894),(2020,86441406191725022686732313),(2021,824254950418817166),(2022,130301792485392),(2023,23878683284360327426474001),(2024,136351992602781),(2025,16644530333),(2026,15839084683),(2027,7600923328665922953231),(2028,132506654679185),(2029,279807093454708262015361998880),(2030,62266763971508573785415695),(2031,247606446115904219445924741148),(2032,123314123386407213708361757),(2033,133056812695664),(2034,11843201539279130247199),(2035,68915671624570731414896779),(2036,927844337978490958),(2037,133054732025915),(2038,6493974569610130817039),(2039,8929151952371149709393),(2040,68623707732133345900019043124610875426),(2041,113643491624268673533354039),(2042,13208332681419566997542),(2043,9150512902143969075257),(2044,614090803521155588701427449912),(2045,6641625096034969722911),(2046,7600761173241754034209),(2047,864795036599402524),(2048,156546505898354161178027518096747805097990),(2049,7084252339176946802719),(2050,105565599457344),(2051,1026919682966642856),(2052,16174817453),(2053,10551803340134145040398),(2054,931005871798895159290219675704),(2055,124807523311784),(2056,1085492317719601329),(2057,7600896314764337471503),(2058,1080963428250927248),(2059,133055269781590),(2060,61357154665405053803905041),(2061,8264843959342521901073),(2062,111611772813446),(2063,132504104665261),(2064,1080969471202172961),(2065,105559626096671),(2066,12322861933837510909966),(2067,1855545175863590960),(2068,133057014612080),(2069,8855473044873370263623),(2070,279803768576604378913216659487),(2071,1117005963795832910),(2072,824246703410520199),(2073,133053390503966),(2074,596743925348990730188419891368),(2075,1116994968679555130),(2076,299615645461932316529529192465),(2077,869298093786652817),(2078,8412584595156056244392),(2079,106114483216529),(2080,8486367031562886520896),(2081,10335936651),(2082,16241868824),(2083,1121502421430018193),(2084,106394622792125094088638496),(2085,846779545692659869),(2086,1035952173472145547),(2087,12359863518272464486432),(2088,932342440450465934),(2089,1085491767493902508),(2090,8929309605300975100078),(2091,824252750724522122),(2092,16443416730),(2093,124258371461259),(2094,34155991763778151293124625),(2095,1581229),(2096,1089977225179463848),(2097,1017924576259162246),(2098,7121289975503831335057),(2099,6899847980176219652230),(2100,5756041752418271895585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539143,get4 s2539143 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539143 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e43e482cb2071 0x2462835c8b51166 0x1f7448e89211ce6 0x160c3b1869514e2) (w 0x41ac2b684751f62 0x41ae14d90550ce2 0x39a40ed81ab0026 0x17da836c579174e)) (q (w 0xc7c1b28233203a 0x3c12119c20b15de 0x8cc17d840307b6 0xa6c0b2816104f6) (w 0x41b40cc81db0026 0x418217dd05f174e 0x4c17d83850706 0xbee009829b20aa))) (q (q (w 0x10245e682ef1e21 0x4a41195061903a 0x2b3466d8161203a 0xa6c57782ef20d6) (w 0x417c5758f05174e 0x2e9c73484090026 0x10141ed829b0af2 0x10141ed906105f6)) (q (w 0x417c17d8ba7179a 0xe141c18f048467 0x4c82f823305f7 0xf6c80a8e968027) (w 0x4e33380128467 0x3c325d3c2ef1cc1 0x19b40094e618706 0x339443040138ce6)))) (q (q (q (w 0x664094812506c2 0x3a5e34a88ac86c3 0x314464b84fd0add 0xd841b2831502ce) (w 0xd9c71c8e3b04a2 0xf3435085f9134e 0x248c4768e5f120a 0x77c480893d03b6)) (q (w 0x77c4818e970ce2 0xd846668e9686c3 0x4c0ef829b1206 0x18544c08d9286c3) (w 0xd8633683608adf 0x3082491c4211709 0x3bbc41e49a782ba 0x3bbe2a187bc9843))) (q (q (w 0x20fc35085f91c65 0x41861e688431dce 0xe141c183ff2069 0x259a650c3cd1942) (w 0x41843c6894f1012 0x19c441e8ca1107e 0x20e40f38843079a 0x1a5441750358026)) (q (w 0x1f8c2a1903520c3 0xd8442088371086 0x220c0f550358cda 0x31c568436186c2) (w 0x108421388df170a 0x1d6463b88de9107 0x220c52985250116 0xd8473487f7021e))))) (q (q (q (q (w 0x40d40d5867111fe 0x240c74b801311da 0x338c73243618026 0x1a7c57b865f0b0a) (w 0xf3465082331107 0x8ce1b081e70536 0x1f7463bc6950f91 0x22cc65e85229943)) (q (w 0x1a5472a88b9116a 0x41ae4bf88e8997b 0xb2c6ca906d89ce 0x248448e8eb3177e) (w 0x253c4ff8a71197a 0x43c0ca86dd0dbe 0x41c634a87eca0df 0x3284822807920dd))) (q (q (w 0x8cc82a8671202e 0x6ac14d836103ce 0x8ce333866d206a 0xeba1b0cb6d10c1) (w 0x138c2c4435b86b6 0x4a4564503596de 0x41ce72a88aaa0df 0xd9281dc3c92075)) (q (w 0x1efa11fc335047e 0x2ebc3f15075836a 0x20fc0d68820975f 0xf241e38eb8a0ef) (w 0x16244958786a0f3 0x2ebc0d69074a0f7 0x41f674b8902a0eb 0x335c81a507f8026)))) (q (q (q (w 0x41fc2c38b7520f6 0x10141e68ba7041a 0xf341ef8f050466 0x2e9e1198e61080a) (w 0x18145148ec917e5 0x1a7a83fc85d0d42 0x41f4840c58715ee 0x4c5d3838520fe)) (q (w 0x3c1283fc2331cc2 0xe1483f83cd07be 0xf7e1198e61174e 0x2944009908111f9) (w 0x41525d3ce6113a2 0xa6c1ef8ba7079a 0x2342119c6670466 0x19b411943df9eda))) (q (q (w 0x38cc4ab89668467 0x2e9e16e811092af 0x7f27b6c22d1461 0x9d45365055862a) (w 0x22ac29e88ac94db 0x23cc2a187fca0ff 0xad40ce8364a103 0x420e68b876a833b)) (q (w 0x34da842c07b14a5 0x406c41c4d378a7a 0x4426a2cd450fa6 0x2d8c75542338466) (w 0x27464e8811105ca 0x1ffa509c3dd1425 0x6b440c4eaba0ee 0x41de0b38b24a037)))))) (q (q (q (q (q (w 0x421e48b82cb0fb1 0x26aa844c4f70ad1 0x6b4411508b80f2 0x6b4401508d9002) (w 0x8ce3398232a11f 0x417c53682dd1ed9 0x29b61198ac7079a 0x2c5c1728d9d1d31)) (q (w 0x29b63368a6c962f 0x2ebc40281c10f81 0x29e43c34bafa0ea 0x3a66055847513c2) (w 0x22e445a90391165 0x2474759852ca073 0x22a281cd0390d2a 0x11a48128feb9fd6))) (q (q (w 0x66c18f80fb0ae2 0x8b4534819d00e2 0xae420183db1e0a 0x32843af8a432072) (w 0x39bc74c8fb10b06 0x6ac0ef81db1cd2 0x77c83e8a6d0466 0xb74782419d94da)) (q (w 0x29b40ce8e610812 0x67633682331cde 0x242447e8ded0fad 0x3bdc0088eb91b82) (w 0xe0c1b3823320be 0x76c0ef81ab070a 0x36d218fc19d07fe 0x1f5e6de86950cda)))) (q (q (q (w 0xe0c1c2831f142a 0x6761198a6d033a 0x253c4ff8cbd11d1 0x65452986dd084e) (w 0x8b45348d3100e2 0xc7e822810f05c6 0x1d4a1c1c6951165 0x40cc7829017063e)) (q (w 0xb8c20183db1cd2 0x67482f81ab03d6 0x41f218fca6d0466 0x100c15c8ca12072) (w 0x6ac18f8ce907c2 0x2b4218fca6d1cd2 0xbec18f490980e2 0x22d217dd05f14da))) (q (q (w 0x14f4480431f8d2a 0x22e265ec91f11ea 0x3a664908e6f8d2a 0x3a6429e8fc120fd) (w 0x17e44ab4ef7a0fa 0xff434f864b0d42 0x3df41014fc18572 0x29a47388d87015e)) (q (w 0x100c1ed8dc1045a 0xfec62150399162 0x40e2621c1ab06ce 0x79c34a88b31f82) (w 0x2e340c7906c9f83 0x246445b8823028a 0x6ac0878c431f82 0x79c650904503ca))))) (q (q (q (q (w 0x3a6480b90292066 0x417c0ce823314da 0x150c80b418f85f6 0x29b40c790451d32) (w 0x67683f88b8831f 0x3c120c7c66d031d 0x8cc50a8e6314da 0x63e336818f1cc2)) (q (w 0x63a17dc94f0ac5 0x77c057418f8ce6 0x327c063848709c2 0x17f45728ebf0be2) (w 0x8b45348e711b0e 0x274458b8ac7070a 0x3a7c749866d1b82 0x8cc14d82e51b3a))) (q (q (w 0x63e3388a6d031e 0x364a119c08f1ef1 0xdfc61249d18966 0x214c3b687e7142b) (w 0xdfc3f34a698ece 0x39144184a6d90a6 0x73c3e54b17a046 0xa847ee82a69887)) (q (w 0x398e0af86d89cc3 0x253c4c790410d01 0x160c3b487611292 0x372c0e98dfa9ce3) (w 0x3a7e0e887e69d27 0x3a4c0d281631ba2 0x2c5c7318b170356 0x7443f64e638356)))) (q (q (q (w 0x75436c4e93914a 0xecc1ea8fe69ef3 0x3f7623b856c9f83 0x22f281cccbb10a5) (w 0x19cc45f86311efa 0x170c33688cb2072 0x18c63f7854d118e 0x20446e883d71a99)) (q (w 0x18c40d581c5162e 0x9bc7f346318fde 0x63c318426f9f82 0x41741bf87bc8c63) (w 0x39c26e8c5c3184a 0x37443fe897506fe 0x39c62fc86a29ba3 0x35a7e0c0f515f9))) (q (q (w 0x7b417c839304b6 0x12947e081a906ca 0x272c1508583042e 0x1c74392807112ba) (w 0xf5c6e883f5155e 0xec413882610772 0x29a418a83b71dea 0xb242bc818f1976)) (q (w 0x29a217cc1110c62 0x63c17c816b02d2 0x153472b42f98222 0xbe61a482f90a7a) (w 0x1f841c9c3d71ebd 0x6ac0e581d1162e 0xbe6318818f05f2 0x984318c3b9155d))))))) (q (q (q (q (q (q (w 0x3d7e1db83b11ba3 0xecc1d8831503f5 0x15b42f6869a9fcf 0xdfc5cb864b2073) (w 0x1bee37d83f4a0db 0x32f41dc906d0ffd 0xc543398fe7076e 0x23242bc8cbb0eda)) (q (w 0x1db2836c2f9031e 0x41fe0b5907582d2 0xbe481082f920da 0x1eec30a42f9831e) (w 0x2460488cee8f77 0x1bda810c6951195 0x40b447246f78a7a 0x310e62187eea05b))) (q (q (w 0x229434a866d1195 0x424617c818f20db 0x29b43f98bd72089 0x81410387d697af) (w 0x11d466d47d78406 0x2f5a84acac72127 0x30943dd837f0966 0x1bdc08885c30592)) (q (w 0x13ec2b54bd7831e 0x1d9c34a8919212f 0x32e417c8bd71166 0x22048194bd7a122) (w 0x1f9c36c88050db2 0x6ac0e581bf03a2 0xbe465c909117ae 0x20440e287ee97af)))) (q (q (q (w 0x400c4185091829e 0x1a5433688e8a007 0x1294259849f1152 0x18416485c30f76) (w 0x44417c906d00b2 0x239284ccbd7031e 0x24cc75d81930116 0x15a448c871d09ee)) (q (w 0x20f452c869507ea 0xb2409f90991166 0x1640ad816500c2 0x63c08882f920da) (w 0x426617c86f717ae 0x1c8284ac66d2129 0x28ac1fa857305f6 0x233c40a8695077e))) (q (q (w 0xbee2e190951152 0x12ec17d81570fad 0x170c3dd84b30972 0x11a481642fb8592) (w 0x58468b897f107a 0x44417d876701f2 0x2f5c83690990dee 0x1f8217dc18f05f2)) (q (w 0x56c4024a2b829e 0x5843b74a2b9456 0x55c402502d82a6 0x744515902d0eba) (w 0x41b417d81cb037e 0xbee17c818f17ae 0x22d434a866d1239 0xbe617c82fb1457))))) (q (q (q (q (w 0xbee7188c491fc1 0x17cc11685a104dd 0xc5c56382731dc6 0x2462137c273076e) (w 0xc5e45986950cda 0x23925dbc277176d 0x2f5e25284b31762 0x17e42c68d4b0c21)) (q (w 0xae410b85f50bee 0x342e18c5d056e 0x32e402f805900c2 0xae43d94d4b85f2) (w 0x56c62e85f914b2 0x352c4638bd70bea 0x32e4030805f02d6 0x2f5e17c818f001a))) (q (q (w 0xeda6a5c10f0ff9 0x40b613a8ee3862a 0x1f5c0fe81fb076d 0x1f143a08bbaa12b) (w 0x22a23a0c4b3084e 0x1d047f550998d2a 0x19b484dcac71efa 0x170c81687110a7a)) (q (w 0x42748168316a13b 0x2f5c17c90950ce6 0x17dc23a8fe8a12b 0x271429e82750e82) (w 0x19cc3eb85c303fe 0x426c38847418ece 0x1bdc2e1866d0ce6 0x42543a08169062e)))) (q (q (q (w 0x201218bc2f917ae 0x400c37bc1cb037e 0x2f5e74f88528e83 0x53c0e581d10fc1) (w 0x28943eb4e9fa122 0x5845eb47d78db2 0x6ac73187d71d3e 0xbe40c78317162e)) (q (w 0x9be1378a2a862f 0x9bc515902d0ed9 0x28aa137c31705f2 0x9be18b826f20fe) (w 0x1aa217cc09f1341 0x329439f431788ea 0x109c7188bed0d66 0x272c18b88eb0106))) (q (q (w 0x88c38e87251486 0x3d7c37d83f500e2 0x236c437888b0592 0x1e2406c88f91236) (w 0xee481683b704c2 0x32e43c48fe7062a 0x9bc48f818f119a 0x88c84b8e988447)) (q (w 0x19cc1378cb90f12 0x57c0b187888447 0x1cfe0b58788862f 0x88e111826f02d2) (w 0x9bc111866d1d31 0x3a845b687888447 0x6fc41287df1086 0x88c0d581cb03a6)))))) (q (q (q (q (q (w 0x88e0c7826f119a 0x419a11fca93047d 0x3e42137d02d04ea 0x1ee420f47d786fa) (w 0x2b6c1458ec48f73 0xaba4d0d0531117 0x414a5ebc2e1045a 0x3f9a731cadb0516)) (q (w 0x3145724a8d951a 0x326c4004e9f818e 0xce619c8d129f23 0x344e5718c9119fd) (w 0x88a801cdd51179 0x7ea689c56b1a26 0x344c0b48adb159a 0xf9a833c223158e))) (q (q (w 0x55c1f3507f8676 0x4c40fd8c910d42 0x17f456d89a1159a 0x88c0c78ac720ce) (w 0x1ef2098c66d1a26 0x242689c1d303a2 0x13b48004091899e 0x40061f3869e89db)) (q (w 0xcec1b24c7998f2 0x336c21e8ac6a0cf 0x4246003847515a2 0x17da84ac1750d3d) (w 0x1f8a675c47519d6 0x1fca84dc83f142a 0x180c34d509d836e 0x25c60b28970a13f)))) (q (q (q (w 0x15b2850c0ab1ab9 0x58442350a382d6 0x106c2448786908f 0x167c2d0861ca14b) (w 0x11dc5d8856c8b3f 0x263c16489e69763 0x2860508cee93cf 0x1842677c4f915f9)) (q (w 0x11ec2b450a78592 0x2d3c2458c98a153 0x17e43d950ab8aaa 0x2d3c2948c08a15b) (w 0x17cc1d586a0a15f 0x11be2378b4ea163 0x30ea851c4772145 0x17fc5a750b385aa))) (q (q (w 0x154c23789e31692 0x1e7c7b345ff964e 0x278e11083550f3f 0x1ef27b3c1671a99) (w 0x4ac63450b5838e 0x42de0a68a7298d3 0x21d45a784f71811 0x1fca85cc54f13f2)) (q (w 0x7343df50bb8a86 0x42d43f050bd8386 0x42fe4a487b0a16b 0x1ba65cc1651971) (w 0x34606880d70522 0x4ec09e80fd007d 0x3f60ef8586807f 0x3442148cb4f0b0d))))) (q (q (q (q (w 0x243420f50c184e6 0x431635c83f0a187 0x692863c0ef020d 0x29c0d450c995aa) (w 0x2b42866c12b2197 0x16842f850cf887a 0x42f485a459d8b3a 0x1fb40e1880ea16b)) (q (w 0x434659d888ea17b 0x434e0dd81b10f7d 0xb54086836f1771 0x78c45287ed0f92) (w 0x20e25dcc1ab03ca 0x3ac675887f71e2a 0x237c45e81d30f9d 0x35ce1ec8d729e2b))) (q (q (w 0x20c286ac2e70f95 0x435e40887ef035a 0x355286cc1b70fc1 0x43449b50db8256) (w 0x7343e950dd9e82 0x386a689cd130fee 0x276461450df85e2 0x327475849d9896a)) (q (w 0x43860db87bc993b 0x3cc1ac50e38376 0x43961458aea86b3 0x386a86cc1b121b1) (w 0x6ec3e750e785ba 0x20e2874c8bd106a 0x1d0446088190362 0x230479f88388e83)))) (q (q (q (w 0x27dc0c84f3f962e 0x43b62fe8c9ea1d7 0x43be41a84b3107d 0xfc2878c3790d59) (w 0x310c46050f38592 0x3ff445e4c439a26 0x26564ca88c89ffb 0x386a87acbf107ed)) (q (w 0x70c40250f785de 0x435e86b90d90fc6 0x1c7286cc4b71875 0x8843e34df19be2) (w 0xbcc6de50f98fb2 0x96c06750fb85da 0x43fe74988aca1fb 0x1f9a7a9c2e11ea5))) (q (q (w 0x4347e3510196da 0x336e2c68cdaa207 0xfcc15c83b91b89 0x10145b28b66a20b) (w 0xae479c4b65880e 0x245c110889e96cf 0x1fb2883c2c91e73 0x27dc7e351098372)) (q (w 0x442e16a90d893ef 0x123c25b807d0e05 0x27da886c8c90f96 0x71c3e0510f821a) (w 0x44141fb5111900a 0x3ff67fe88dea20b 0x27da7fccff911bd 0x1e92889c10d06ea)))))))) (q (q (q (q (q (q (q (w 0x2fcc6e2831305ba 0x44561e6885d04ea 0x3cf22edc5db0c39 0xdfc6255117926a) (w 0x434e86991109897 0xae403882170561 0x1c541fb819506aa 0xada158c9490dc6)) (q (w 0xc541ae81fd005e 0x3b860178ee0a223 0x36d288cc68b0ab5 0x293e86f8a4f1ae6) (w 0x20b26b9c2b30221 0x2a5a3cfcd070f3e 0x22c52950df8442 0x28065008526a237))) (q (q (w 0x65243fc87f0eb1 0x8844fb511d9496 0x44860188240a23f 0x448e1c583891b81) (w 0x34d61578d350565 0x20dc44a8f1d11e5 0x3d5e7ab87d09e3b 0x38e41e6838915c1)) (q (w 0x1ec88e8d92a24b 0x247447489191d96 0x447642087dd11ee 0x26f2893c07b0329) (w 0x1daa894c07b05aa 0x36240d3812b024e 0xae470d512b83ae 0x44be4e68582a25b)))) (q (q (q (w 0x184a898c9350325 0x1d7c3c58581090a 0x7b406751338972 0x44de2a68800a26b) (w 0x36a205ec4bd0179 0x3ecc1fb51399496 0x44f604e87dca277 0x1e449cc9390329)) (q (w 0x45060e88800a27f 0x143e28780db0e55 0x13c01182451ab1 0x64c15282a301c2) (w 0xcac3718a0f032a 0x13e8978a7e8047 0x1cae0a881d50345 0xfd26acc24d0b9d))) (q (q (w 0x8e4a483f70046 0x42c09d80db0321 0x24c046876a81b7 0x450e23d8d7a8217) (w 0x36d28a2c6631231 0xf741ec81791632 0x6ac0858b809633 0x451e40081cf0fba)) (q (w 0xf840bd80c11e61 0x451c07580f1034a 0x6ac40081cf0fba 0x2002075d1411196) (w 0x3ae0758823038a 0x3ac42081b91001 0x53408581a681d7 0x21043ee88230346))))) (q (q (q (q (w 0x20040dc81cf038a 0x612075c1ab01d6 0x146c20385890192 0x240c2c385891c4a) (w 0x451e48881ab01d6 0xf6458c825b1b69 0x419258cc1ab228e 0x1624712851b07c2)) (q (w 0x240c48881ab0b0e 0x63c1c88b1901d6 0x2f940d585870ab6 0x2c6648880eb1206) (w 0x2fee0758bfb1205 0x3894061851b13b9 0x24442c38b1917f6 0x33a40d580eb1206))) (q (q (w 0x389c1ec8eb693bb 0x34b428d813300ae 0x27a45b889b31b12 0x15e50980ab097e) (w 0x284c65790e71b69 0x117402b90349427 0x123485b876a80af 0x2d3c2a7809f014a)) (q (w 0x6ac50980572256 0x6d442080eb1206 0x182c40089dd0fba 0x29ca02bc91117f6) (w 0x2d3c2a7848d02a6 0x210407589030356 0x24445fd8801036a 0xa52509c9dd0fba)))) (q (q (q (w 0x215628d885502a6 0x240c0d58b6f0ac2 0x20040da884101d6 0x27743ee8bfb08ba) (w 0x2bac2fa4a139426 0x5440838df907ba 0x122c2468a73029a 0x32bc2ad8559090e)) (q (w 0x210407589030356 0x24445fd8801036a 0x284c4ee87dd00ae 0x24945b7885480af) (w 0x2474527891119a6 0x2104075890300ae 0x20044ee87dd036a 0x240c0d585870356))) (q (q (w 0x42c87e405781d6 0x35a4423840900de 0xf6c1e68f0505de 0x134c2c385190d3e) (w 0x240c0d589111c4a 0x7043ee903f01d6 0x423442088011046 0x240c0d5858900ae)) (q (w 0x33d4152405781d6 0xf760b18ce4820f 0x389428981530ad5 0x1f7441185870b12) (w 0x6dc0e681c31082 0x240c02b88cb1002 0x15e48881ab01d6 0xf845c88c4b1195)))))) (q (q (q (q (q (w 0x200449088f70772 0x14642ac854f0d3e 0x121e0868aac81d7 0x1b8c40080571722) (w 0x12cc2c18bc10ed2 0x247447480eb1206 0x54c4208ae308ea 0x15c2b4856b027e)) (q (w 0x3ae28985190a6a 0x2c12245c1d500d9 0x2496088885584ea 0x122e0c1848b02fd) (w 0x122c077852909f9 0x12cc89740ef9832 0x240c4908c9b13bb 0x24445a785511002))) (q (q (w 0x36146cb4a138a6a 0x13f407a8b531206 0xee41f088cb1426 0x23a44a3891d01de) (w 0x11a4239892b0ad6 0x24446bd815308ea 0x3be075853500ae 0x19c445085571b35)) (q (w 0x109c3718a051232 0x160c5dd87690ebe 0x23a44a3891d0966 0x15c488847508e6) (w 0x3bc42084690a6a 0x24822abc90311ee 0x3b2c48e8ba32232 0x253c4e7871d092a)))) (q (q (q (w 0x449c36e86df1266 0x14d448888e900f6 0x2d52509c10f0fba 0x24cc4a7871d044e) (w 0x309a113c37f0dba 0xdfc1138c631882 0x284c594855b1242 0x1f744658801021e)) (q (w 0x155c2c481e303ca 0x210429a805711ee 0x2444495846901de 0x122464c455781d6) (w 0x24ae4888b4f0aaa 0x64409f85290ad5 0x1c7462f4a1380ae 0x293e36e8933129e))) (q (q (w 0x284a58cc71d18c1 0x15c1bf8a4f090e 0x147c07788410a6a 0x284e2ab88011242) (w 0x4f400b80490a1d 0x1b4c4d681910276 0x257c3d684810dc6 0xdd4086867f12c6)) (q (w 0x63c34f88a10c96 0x200450988cb07c2 0x3264244841f088a 0x236448789111242) (w 0x3ac29a805710d6 0x24ac48180ef1082 0x11cc2a840ef8aae 0x3be2ab891101de))))) (q (q (q (q (w 0xa941fb8fdf07e9 0x1b7c49986ff0e3a 0xb2404581931356 0x15a429487868913) (w 0x3ae71580eb01de 0x15a42788bb3083d 0x161448140ef9222 0x291a2abc4a50966)) (q (w 0xee4738492b8966 0x252453883f51626 0xb242c187690ec6 0x291e8a08a138966) (w 0x1946328870b0619 0x14645238cd711d1 0x774420470b8a6a 0x3b2c02b85891f92))) (q (q (w 0x24cc5388613094a 0x23a41f8871d0e46 0x335c2fc83b906fe 0x1a7c47b89211002) (w 0x240c5a785591932 0x106c48882c90e16 0x2b8c48e45598a32 0x1c1a2acc5190ab2)) (q (w 0x275c795470b8d2e 0x117422c4a478dba 0x1176165892e88b3 0x1e12497c1670ad9) (w 0x28c0fe4a4f846e 0x3c41db4b539f5a 0x43c3f74b71862a 0x2fee0da87ee9767)))) (q (q (q (w 0x3b241578123056d 0x3a091c27306ba 0x309e1398de7160a 0xd92620c9810929) (w 0x49c4294c239846 0x28040cb4c4b8256 0x1352630cbb318bf 0x17543dc44d589b6)) (q (w 0x105c20d84d117a2 0x2f467118c468f73 0x1a7a672d0d510ed 0x20ec4214d898676) (w 0x388e6bc84fc9bf3 0x4fc2498a4b17f9 0x39c62b4856b08d2 0x3ad6007800b1d69))) (q (q (w 0x37645704d0d9a1a 0x3f7e0798bca9bb3 0xa9a832c2b70221 0x44c447508d93aa) (w 0x2fc486850b78fde 0x7747128588a1a3 0x439e0db8fc8a1ab 0x161a87ec1e30b0d)) (q (w 0x196c6c4511983ba 0x44be0ec8586a257 0x1d1263fcc7f0929 0x15a42b58469027e) (w 0x149c6478498a283 0x1b7436f89ff139e 0x1f0a8a3cced023e 0x17f43cd5149827e))))))) (q (q (q (q (q (q (w 0x452e23484988f37 0x12525f3c60917cd 0x45364e78585094a 0x1a7c19d86170d25) (w 0x107a30bc65b0b0a 0x131c6454847908e 0x81c27a851c898f 0x17f426343418682)) (q (w 0x167c33186650f6e 0x2b8c2d18b9c898f 0x3c4468988c08b47 0x131e2d184c6973b) (w 0x1a822d1c8e30f35 0x21ec78086fb0772 0x6344548f1504ea 0x2a6c34a8c470572))) (q (q (w 0x98420c85d921da 0x198456d85a311d2 0x2bb42fe88bd11c6 0x131e33184c70cce) (w 0x168e08681b713e5 0x437237dc6650f0d 0x15ec33e487b836e 0x2a6e4a187f291c7)) (q (w 0x148a78acff71179 0x184a86ec543021e 0x6dc5c8514f85aa 0x454e09f8c0ca2a3) (w 0x1efc3f0810f224d 0x15aa8aac1ab03ce 0x57c1db915781f6 0x27c05289c50e22)))) (q (q (q (w 0x2bc7b182aea2b3 0x2400680fb165a 0x1c441d983b7066a 0x24cc41b8193027e) (w 0x1c445f83f50e3a 0x456e2fc8a369ec7 0xf0c12280690dd1 0xa9405d86130656)) (q (w 0x1b1c3c5898f07ea 0x1d245218949141e 0x16cc1574069838e 0x21b437041c78c36) (w 0x3e341578d3d0b66 0x7043fa45b384ea 0xd24574818e8d8f 0xf1c7b3486d804a))) (q (q (w 0x2a4a8aec1ab10da 0x20dc0d6881702ba 0xf1c20287f522ba 0x27128aec1ab10da) (w 0x2c945be80931f82 0x23b40d688371eaa 0x101c1e58817038a 0x457437082ef0fea)) (q (w 0x3f060d5886d1ea2 0x1bc4e28093019d 0x2dbc7e0816302be 0x7140d688ed106e) (w 0xf2c12d88170fea 0xbbc70d84070812 0x21b47a8915d0dc2 0x3e6445f486d8356))))) (q (q (q (q (w 0xf5c7604e1b90da 0x2df43958093138a 0x386c40b87111a3a 0x3b0643688bf1c9a) (w 0x1c4476081511c99 0x386c40b886d117e 0x21b643688bf152a 0x23b254ac3cb0765)) (q (w 0x347270dc86d1f56 0x63a68ec1511e76 0x20dc68e8025070e 0x73445f8e1b036a) (w 0x1fd40e088170356 0x361a1c3c86d0fa2 0x69c1c38f9b070a 0x20dc68e80251afa))) (q (q (w 0x7040da88bf102e 0x6ac00387f5039a 0xe1670d886d0fa2 0x205a1c3c667031d) (w 0x412c41b4d1d8d8e 0x401c0e081b5102e 0x1f4447883890fea 0x95c1c3802510da)) (q (w 0x35f60d58407080a 0x35f40d5838716d1 0x68c08181329afb 0x205c0da8f69106e) (w 0x6ac6be86c70fea 0x941c2886d0fa2 0xf2c68e4103870e 0x1f441c380250206)))) (q (q (q (w 0x21b43e88e9d10da 0x4ce4a681928207 0x188a061c0c302f9 0x18342c1417d8baa) (w 0x1c743af868107ee 0xe1636e8933129e 0x9ac1e482d71b89 0x10fe019843e8c1b)) (q (w 0xf261e383c90dc1 0x339a363c16903f5 0x21b6164898f0116 0x3d7a4a6c9331851) (w 0xee40388afb05fe 0x68c6a681a50212 0xacc89082ae99cf 0x35f616485a29a3b))) (q (q (w 0x28b21e4c3c90809 0x40c3fa89f30212 0x88416480711b0f 0x3716012887d112a) (w 0x35c650787151ae1 0x1e5430985f9186d 0x1f4416584bd1ae2 0x6a40d2810903b6)) (q (w 0xbbc1e44e1b82ce 0x371470d88be8793 0x21f444a8221004a 0x35f43fa4dc580e2) (w 0x225411088bf1c37 0x393643e8dc5106e 0x38e21e4c3c90811 0x22c46e807120a2)))))) (q (q (q (q (q (w 0x20dc7ab8e4d0792 0x371643e80251b8a 0x3d52726c1e70791 0x21f47268f5702ce) (w 0x27cc3fa4e9d80e2 0x361c7ab4ec18212 0x361e45f82c900e2 0x40c0ee8ec1034d)) (q (w 0x3b0470d88369d83 0x3a7445f82c91b0e 0x940388dc511da 0x361e43e88950442) (w 0x40c45f8aa713cd 0x2a9e43e88950442 0x1e7c78e82b91c71 0x9455383c903b6))) (q (q (w 0x361c43e85a50206 0x93c22a8042954f 0x1b1425e80bd0e06 0x10e16582a50e02) (w 0x1694081879f1e39 0x21f455387d10596 0x41dc45f4dc59b0e 0x21f408187f51856)) (q (w 0x1afc3994e1b8212 0x115409b85090086 0x2dfc38185810032 0x23b425e9133017a) (w 0x40c46888ef1c36 0x1c7438089cb0d8a 0x1f4416582a512ba 0xa1a00cc87d0442)))) (q (q (q (w 0x2ec12784550a12 0x2dfc38186130b02 0x1b1425e9133017a 0x25743c587011396) (w 0x33c2021c2cb054a 0x1fd461588bf03be 0xc8c02188ed0206 0x371400c835506ae)) (q (w 0x1bf44ae89d70e3a 0x2a9c3e882cb054a 0x23bc01282211b0e 0x225408188d110b6) (w 0x12dc5ac401990fa 0x15b4234847511ba 0x30ac38e8a4302ce 0x77c3fa87d1117e))) (q (q (w 0x26e2021c10303ba 0x225402180bb82ce 0x10e012887d11e2 0x59c3318a1719cd) (w 0x225408183e90592 0x2f601288f310fa 0x6405e8cf1117d 0x17e470e40bd804a)) (q (w 0x198c09bc8f90d42 0xf343e887f50572 0x6447981db1c72 0x2f4012804311da) (w 0x1f4404d89e0817b 0x129425984bd11ba 0x40c3318c2f2276 0x319a127c87d0592))))) (q (q (q (q (w 0x4164649428782ce 0x237458985f90d36 0x29c40b38663050e 0x93c1dc8f3d0e46) (w 0x225408180bd117e 0x23cc012866910fa 0x10e02188ed0032 0x2b84130879f1271)) (q (w 0xb2c71c83cd202a 0x182c08187d11eae 0x19a4021883710fa 0x2f600c88f3004a) (w 0x24e404589e111b9 0x93e0818cbf04c2 0x25f42a582810b9d 0x24e430986150432))) (q (q (w 0x22c2598f4712d6 0x1b7c4f08a7111ba 0xc84127813f0322 0xba406680c50dc2) (w 0x216c71c82b905de 0x23b41e487f50206 0x9405e879f1c9a 0x20dc00c887d112a)) (q (w 0x3ec18e40bd8086 0x15ac1d98335049f 0xa8c09f82611ebe 0x1c74499895d0326) (w 0x40c3318a17131e 0x22fc1648043106e 0x19a4012887d017a 0x3dc205ec01911e6)))) (q (q (q (w 0x428c5688475087a 0x2f4038808b11ba 0x94021883710fa 0xe3200cc01911e6) (w 0x641f488f30cc6 0x98417f89788087 0x10c11082a106a2 0x27b44ae82c9112a)) (q (w 0x641b3898f0e3a 0x2f6012810310fa 0x1c744f689e31129 0x21f400c8367131e) (w 0x10e02180bd0206 0x376205ec43d1389 0x3c7449c866904c2 0x22fc1e680190206))) (q (q (w 0x61c7ab80250086 0xf2643e87d10596 0x31440ca89831edd 0x2374389813f143a) (w 0xf244fb835521d6 0x19a447982210f3e 0x21f447888950206 0x22fc1e6801906ce)) (q (w 0x11560c380250086 0x2b4433a8dd30179 0x22c46e90a308ea 0x2f643e802500e2) (w 0x101c55081e711d9 0x18b436e82b9129e 0x2f412481951272 0x21f444a810311f2))))))))) (q (q (q (q (q (q (q (q (w 0x376413088f706ce 0x22fc1e6801908aa 0xf243fa80250086 0x3bea05ec1870f3e) (w 0x2f41c5838904e2 0x6422a8dd911e2 0x9402188bf079a 0x23b46f687d0817b)) (q (w 0xf2608181df03b6 0x2da422ac33f165d 0x19a447983c90b9f 0x1fd401283cd06ce) (w 0xb2c3a543c991f2 0x4dc47646bf8572 0x3cc420387d103be 0x59c5494137879a))) (q (q (w 0x376409b8257200e 0x1fd400c88f10792 0xf3405e88370d7e 0x21f402188bf004a) (w 0x382c1388dd8826f 0xe243708025079a 0xa3464b43c98716 0xe2c1c486e10792)) (q (w 0xf3405e8837026e 0x640128043117e 0x10e2528f6e8033 0x1c7405ec2752209) (w 0x180c2398a36826f 0x1a7c32c89e88793 0x9d454346bf8b0a 0x4da362c9ed06a2)))) (q (q (q (w 0x6445f8d230206 0x1c43c2474b804a 0x3bb441b82510326 0x1b84606813f02ce) (w 0x9d41ea83d105fe 0x24cc4f686c506a2 0x6444a81030e96 0x3eb2362cd23004a)) (q (w 0x183488a474b8476 0x9436280190feb 0x278e0c9883690b7 0x2a9e1d7833915c1) (w 0x1b1413a885b079a 0x3c2a362c0250032 0x29c425b86130bf2 0x64c7d686df11ba))) (q (q (w 0x4fc02c8837138a 0x34fc3e88ba51b9a 0x288417186e11a16 0xabc03882b905ba) (w 0x40c13a87850c1a 0x9400c829b072a 0x454a306c6c5042e 0x20dc7b181931796)) (q (w 0xfd438e91591266 0x304c3308ae10772 0x1c430688bf0206 0x9d415782b90f0a) (w 0x643628217004a 0x2f2c8ac8f6290b7 0x1e1430681030772 0x9413a82af0572))))) (q (q (q (q (w 0x288600c86c5042e 0x82c1078fa505f9 0x34fc5708059138a 0x1e14306860b1a16) (w 0x85c0128275055e 0x20da5acc0190d8a 0x1640c989c5014a 0x1c45e58c0d027e)) (q (w 0x24cc36282170f0a 0x216c50b80bd0e3a 0x40c00c860d117e 0x278a4e2cb59004a) (w 0x278e081813f02be 0x27144f18a211819 0x1e1403889c596b2 0x1c7449986c5042e))) (q (q (w 0x22fc42d8a17017a 0x9408180190c1a 0x18e45658e3293c7 0xae44f1866911e6) (w 0x1b1410b8275055e 0x2f43918a7111f2 0x183445f885b142e 0x278e01281030032)) (q (w 0x38cc47986691389 0x29c44f185f30bf2 0x2f438e87231266 0xae442d88f9142e) (w 0x9d43c282af00e2 0x1b1410b860d117e 0x6608180250032 0x18361e88ba50d39)))) (q (q (q (w 0x128a362c27515b5 0x92c360485b8b7a 0x23d436280248497 0x17f430646c18032) (w 0x1b0456385b304ea 0x16ce00c88f5004a 0x1dfc39480211eb1 0x19fc33e84510b9a)) (q (w 0x23e450b8f8b08d2 0x1c843318a43129e 0x22fc25283f50e3a 0x29841dc89b50572) (w 0x2b8412185d51f5e 0x40c3068ddd0dc2 0x942fa8ac70b4a 0x173600c88f50bfa))) (q (q (w 0x187415c85c112a9 0x32cc47a461d8c42 0x338c57146c18032 0x3f3c46e877f8982) (w 0x26d43e88cb30772 0x23c408185d505e6 0x1b024aac8bf158e 0x1b0601286e107a2)) (q (w 0x21f436089551f5d 0x2b1c00c88f50b66 0x942e6827104c2 0x23d401285fd186e) (w 0x174439045cd8032 0xf5c0ae8c508ba3 0x23e450b8f8492ab 0x3f3c3e884dd09aa)))))) (q (q (q (q (q (w 0x1a8432588bf0772 0x40c0128ae3199a 0x23d42fe887d11e2 0x11d446e82610032) (w 0x23d456d85fd0be2 0x16ce2e685b30032 0x26d413882590d81 0x6447a8adb15ca)) (q (w 0x16ce2d980250b9a 0x17365728b6715b5 0x100a1f7c5fd07dd 0xbc401283cd1f46) (w 0x2716370801911ea 0x23d41fc8391203d 0x17f478543918032 0x23d41c889c50cae))) (q (q (w 0xe4601285b30032 0x23b42528e6912c5 0x29bc2ee8e490c46 0x23c40818607083e) (w 0x3e3432a864b11f2 0x195c37086a10cae 0xe442d98a171c86 0x16cc330801911ea)) (q (w 0x65408d8ed28c0f 0x647e249c58326 0x187c2e883f293c7 0x194c34c88f9142e) (w 0xf447c689e30c96 0x40c01286070772 0x22fc2d9801911ea 0x2a8422945d18722)))) (q (q (q (w 0x1f45e382c70b02 0x272c46e87d111da 0x2dac521894f0d86 0x1c9425284c1031a) (w 0x187438e87210e46 0xf5c34c83f3102e 0x40c46888ef0772 0x285c659864b11e2)) (q (w 0x2254329865511f2 0x942d9801911ea 0x174443e8391117e 0xe4637089e30486) (w 0xe461c8820b0d81 0x23d41c883d51d89 0x2b4200cc0250032 0x1ec63f40258072))) (q (q (w 0x228c56c889c8723 0x1c743d18ba288a7 0x14143158ca88b67 0x1cca2e8c74f0a42) (w 0x3552254c4af0952 0x12be3c28c0d006a 0x401a303c6691861 0x1876203840504ae)) (q (w 0x18e0318b0b1a81 0x9cc09a8669156d 0x1b8601b8ad08d83 0x205e05587339472) (w 0x16fc30d8e7f1cb5 0x2ac370487d8cc6 0x13cc4f48a18912b 0x148434a88a10cc2))))) (q (q (q (q (w 0x1c742b48a0509ce 0x6444d888f1ac2 0x18ec323834691e3 0x29e42b48e23020a) (w 0xff40ef8db707fe 0x3343e388f105ca 0x278440684210876 0x223423a815315a2)) (q (w 0x226c15a87850572 0x22540d388170012 0x9605580250156 0x2ac68885bd056d) (w 0x41601280ab15a2 0x9dc1a3c1611095 0x966338025020a 0x1ec2082c5b50885))) (q (q (w 0x2ada221c1ab21a2 0x212c0b281a900c6 0x18e4468607156a 0x18c69486c11469) (w 0x12ba031cab51096 0x17b458845b5800e 0x1a54450856d0ad6 0xd415b85b5111a)) (q (w 0x22722dac0630352 0x149445084270cd2 0x28142c385350d2a 0x22341df83f50e3a) (w 0x223c0e18167101a 0x66408480251126 0x1fac09580190b6a 0x20340318e270572)))) (q (q (q (w 0x36dc1ed8a7a8b7b 0x226c0cc8e270b7a 0x114a031c5b500c6 0x19a43308ecf21a2) (w 0x1a544a788a10cd6 0x223416a8d610e42 0x324474745bd911e 0x2c042de889f0bfa)) (q (w 0x26cc4cf87c7101a 0x18e2da816700c6 0x18c052809f068d 0x16d644d89b8868f) (w 0x1a5444645bd868e 0x12645408520902f 0x3b3c38e8a43140a 0x1a5445086610886))) (q (q (w 0x77c447889d084e 0x1c444986070032 0x110c28f86ec8887 0x15ac07d8c0c8887) (w 0x16f4221888d0c0f 0x27c052884b068e 0x18e012880d00c6 0x54c03181d90b69)) (q (w 0x34bc3f5406380c6 0x110e234892e868f 0x290c34a8493111a 0xd1c44b45b5884e) (w 0xae469e434780c6 0xf443a8888f07ea 0x342c5ef8cbf0772 0x59c34a888d04ea))))))) (q (q (q (q (q (q (w 0x1da44a48695111a 0x160c3af85b5113a 0x225c25a81ab068e 0xd1e012889300c6) (w 0x12ba2dac5fd1925 0x12be0b38a2d026a 0xd1c3e38099102e 0x2f8c44b43478c4e)) (q (w 0x355460645bd80c6 0xd1c6948a250346 0x12ba1a3c695111a 0x22343138347014a) (w 0x2946af43478d2a 0x6a434a8b78895f 0x2941a380190256 0x212c27c8aba8ddb))) (q (q (w 0x1a544468d29026a 0x189c1a380190dda 0x57c13a8abc868f 0x1ba376c3471142) (w 0x1794069872b082e 0x212c117802b006a 0xb9c13982b50c46 0x1f1c44f8fc31a12)) (q (w 0x12944e384b50966 0x225c01288930536 0x2284330866900c6 0x212a395c6ed068e) (w 0x1bb451a8a2d014a 0x6ac2de8d208ddb 0x59c37681091742 0x198450c88970e56)))) (q (q (q (w 0x227421380630cd6 0x9444988a10cd2 0x33f22dec347155a 0x364c0d580711702) (w 0x1d544e788971742 0x19ac3308a190a4a 0x19a444e842700c6 0x2ab401288931142)) (q (w 0xb9c57246ed868e 0x12d425987c7113e 0x9444986ed094a 0x3a52376c063112e) (w 0xad431185b3042e 0x76c17387eb111e 0x69c3e3889f0356 0x12944e384b50966))) (q (q (w 0x286445188970536 0x109c031866b0cc2 0x224c4508669113a 0x4241a38aad004a) (w 0x42fc3b4472b8dda 0x160c44790d1101a 0x69c0d581db03aa 0x198450c88970132)) (q (w 0x18c1a388a10cd6 0x1bb408485bd111a 0x330c3d745bd8e56 0x3fc4290841309d6) (w 0x160c3af8a43140a 0x2945784413884e 0x7240d181a7101a 0x16f43e384130356))))) (q (q (q (q (w 0x286437681090e56 0x19ac3348661113a 0x225c1a388a1155a 0x2244012889300c6) (w 0xb4487840259092 0x18e1fa83f3059a 0xec20e4c5532171 0xf34597856b0b1e)) (q (w 0x15a471f856a859b 0xd1e0b5876c85a3 0x13ae11b8a8d1a7e 0x2a34275827320e9) (w 0xf5400844eb846e 0x8b611684eb07a2 0x410a1afc35f076d 0x9cc11682b700b2))) (q (q (w 0x376c147801089d7 0xd922c7c33b055e 0x6ec79b435b86b6 0x4fc234883f11ce) (w 0x17dc03880a50152 0x245c3c282751a16 0x11a42fb45bd958e 0xfd438e8a431b56)) (q (w 0x1c4052883f0376 0xee41d38fad056e 0xae416f87db0b7a 0xaba2decac71462) (w 0x16f4008826b1dca 0x19c4563867311ea 0x1db4187822d0cda 0xe1c46484eb062a)))) (q (q (q (w 0xd942c7835a8023 0x4613a822d0022 0x1db2116c93707e5 0x4415b8ee100b2) (w 0xd6c11b834686b7 0xd1e0088b71076e 0x232441f81bb1379 0xae46dd809f0fb6)) (q (w 0xabc8888071011e 0xd1c187835d056e 0x2dc4084890d0772 0x16488843478022) (w 0xebc1d9835d056e 0x1ffa008c011068e 0x9d40084347836e 0x22e41b888a48023))) (q (q (w 0x210402b8cec86b7 0x408c460435d9142 0xf7413c8bea89d7 0x163e31d856a87bb) (w 0x16f6104860914cd 0x16fa376c2c90541 0xdd43ef4437886e 0xb8469e472b8f7a)) (q (w 0x2d8c7099014912b 0x149c28084ee91e3 0xdbc40045018a4a 0x24de0898800921b) (w 0x261235cc6b91625 0x252450783f50736 0x278e33788f6938f 0x17da50bc3bb0401)))))) (q (q (q (q (q (w 0x200223cc47904ee 0xe745574a219e5e 0x44c41fa4a6f9356 0x29bc1cd83a314f3) (w 0x345c1014a818116 0x278423a8bb10066 0x29848074a8d970a 0x20462b819094c3)) (q (w 0xe741de83bb06da 0x290c1fa83f7092a 0x1e543c589490dc6 0x21ec40043bb8c26) (w 0x2a061648a8095e3 0x445a580c47500e9 0xb2453781930736 0x222465587dc8737))) (q (q (w 0x184a537c08b00f6 0xbc46da4b0b9882 0x3ac2c34b1185d6 0xcfc6da4b5983ca) (w 0x2d9e203840504ae 0x2aaa243c51f090d 0x15c5e08b718a9a 0x12cc5c288e896f3)) (q (w 0x20042438b79094a 0x147c278841f086a 0x17f448e86031222 0x3ac2c38903027e) (w 0x24445c1841e96f3 0x43c5cf85229747 0x1b7a5cfc8011cda 0x20040879127229a)))) (q (q (q (w 0x3ac02b87dd00f6 0x2b8c23a8b9897c7 0x2c2a5f5c5150ada 0x38843ee82d500f6) (w 0x232c7828a811112 0x17b41f083e3116e 0x1a7c4aa8c190bf2 0x247423480570d36)) (q (w 0x255623a88e915c6 0x11d448e88e90966 0x13d43b5851515c6 0x3ac5f589030ada) (w 0x2a065d1856d08f6 0x3404351828d0915 0x1814245428d87ae 0x1ae479e46a38d46))) (q (q (w 0x29411782b68d73 0x17e42f686b91112 0xf944658f050d36 0x1a8c1dc83e107c6) (w 0x2b8c23a891d11d2 0x145c02b876b051a 0x211c0758beb1206 0x2a044208d7b0836)) (q (w 0x24442b58ba30a2a 0x15ac54088412286 0x23dc77b8d98851b 0x19bc56385f687cb) (w 0x1a8e2b48d17162a 0x198c33883e51141 0x161c5bc85f7158e 0x17d4351869f02ea))))) (q (q (q (q (w 0x35ec42080eb00ae 0x345c3b5856d027e 0x20021f2c56909ce 0x1a8e47b8ef7188a) (w 0x1a8c3338af11141 0xf840ba88cb0b0e 0x3ac02b869f0772 0x15a42738b15027e)) (q (w 0x15b468b8d7b1082 0x276e4ed84a28d47 0x20043ca810d196d 0x276c47485570c1e) (w 0x24743328aad1d66 0x17c421a85f90bfa 0x3ac02b8ac701de 0x15b409f8d7b1082))) (q (q (w 0x306428f8d170ed6 0x1a8c33783e50d46 0x240c81287dc87cb 0xf845ac8a6f1956) (w 0xd4c1cc887b1196 0x8844eb89cf1112 0x64487586dd0dbe 0x2ab4400810d06ea)) (q (w 0x54c4208a8f1556 0x147c2348057027e 0xae41dd8db28d47 0x1ec04588890566) (w 0x125403881a91082 0x3acc307878b1486 0x17e42f6891d0aae 0x19945568c930b6a)))) (q (q (q (w 0x2364435866f0a5e 0x3ac45b8057121e 0x147c23a88e908d2 0x22dc351856b09e2) (w 0xeee1f2847511d2 0x3fbc7368a452049 0x1c448181d50fba 0x15c711912f0346)) (q (w 0x3d447b88e901d6 0x15ac146841909fa 0x160c3338ef68d47 0x290c371875f06ba) (w 0x23dc02b84950e92 0x2e7c48149db9206 0x276a522c05721fa 0x29143ee8be300f6))) (q (q (w 0x139c47b88e901d6 0xeec35188410ad6 0x1a8e1f2846908ea 0x155c48e8a550b69) (w 0x106435189db894a 0x11d447480eb051a 0x10644ed428d87ca 0x22842138e708d47)) (q (w 0x15c33186671232 0x246411c88a093b7 0x17b4213811f056e 0x3bdc6498bbb1782) (w 0x222487e890313b6 0xe44038808b0fba 0x3ac02b86a30e8a 0x23dc23a88e908d2)))))))) (q (q (q (q (q (q (w 0x3e7478246a38832 0x22c32e87dd1112 0x45044aa839100e2 0x11d4474846900ae) (w 0x11cc488841f1832 0x3fbc1798f048e8b 0x24744818c9115ca 0x1d1425285570b0a)) (q (w 0x21043b586a31832 0x4fc0a981570ace 0x11d447483bb051a 0x2b92075c0eb07ca) (w 0x12cc45a8c9121f6 0xa362528bab20fa 0x41f445a89470b09 0xa3465084b5096e))) (q (q (w 0x1e1a146c4a51162 0x106c2398bdb0b26 0x2a3473e869e8777 0x129414688a919c6) (w 0xa3645883bb083e 0x11484882df019d 0x2fbc2c384e5012e 0x277c0ba81791cfa)) (q (w 0x335c2b68ae30d3e 0xeec20f847519c6 0x89c8a843e59162 0x3a6481981b70d47) (w 0x411409f8153202e 0x2e644dc8b4f0ab6 0x137c73289bf03c6 0xeec20f8ae30d3e)))) (q (q (q (w 0x45023a2c3e51162 0x6fc87d80451fda 0x161c83e84df09c2 0xa344df817502f2) (w 0x277c28c83e51152 0x14542b581532066 0x22c41dd841f0e8a 0x2e6426f49558416)) (q (w 0x32cc4aa8f0493b7 0x1d1428c89db0cba 0x22c41dd841f1832 0x9644da474587ca) (w 0xdfc4b1495595ca 0x6fc522d045206e 0x15ac74c81532066 0x26fc32585150cb2))) (q (q (w 0x252464d904494ab 0x17e474c86130f2a 0x41f452a869b0d26 0x22d44df83b90b0a) (w 0x96412b82b912aa 0x272c4b24a559cfa 0x40cc2c4879320fa 0x17e40a981750c26)) (q (w 0x295429a8b771a3e 0x255445a89bf0572 0x12240884a559cfa 0x17b483e8c5d037e) (w 0x5d42b490330b12 0x144c09f815302ae 0x22bc0b78b771a3e 0x26fc1f288a9109a))))) (q (q (q (q (w 0x295473e8955116a 0xeec20f828d0e8a 0x3b643c84a6f9162 0x8bc15a80951942) (w 0x6fc27884890222 0x54c0bb90330a3a 0x22bc0b7813f13be 0x2c2a0bbc9bf109a)) (q (w 0x35c08880710592 0xa5442780451c42 0x145c27a84690bda 0x1a640bb856b0ada) (w 0x255445a89bf0bf2 0x35e07586951cfa 0x30cc03880d51941 0x11a481981bf2282))) (q (q (w 0x15a409f815302f2 0x35c34d85150ad6 0x22d44df83e51152 0xa3452a8e7d12aa) (w 0x41f445883bb083e 0x1a543a28a6f0b0a 0x3bfc08840d581d6 0x213c2fc85ed0d72)) (q (w 0x15b428a84f50d36 0x3540d581750ad6 0x2954537858520fa 0x26fc73e8955116a) (w 0x22c41dd841f0772 0x1d141f288a9051a 0x229206ac0eb0d2a 0x45040d581bf080e)))) (q (q (q (w 0x22a462e81112026 0x1c4045906481af 0x35c15c82511616 0x40cc23485ed20fa) (w 0x15a47828585116a 0x17e42fe815302ae 0x314428a865d0a32 0x1d1406a869f0d42)) (q (w 0x107c14683e51152 0x1a544588c190776 0x21ec82240d581d6 0x35e6498667111a) (w 0x106409f81532066 0x1a544df83b901aa 0x21ec446417781d6 0x199c44641799f96))) (q (q (w 0x35420c80d6851b 0x3ac34a89bf0772 0xc247d0819481af 0xdbc38e8afb1266) (w 0x6dc34a8f41021a 0x324c822828d07cb 0x106434a884d114e 0x326c4e689648913)) (q (w 0x145e74c9045206e 0x3540b7848901ad 0x11d445489bf0772 0x3ac34a81770ada) (w 0x106433284fc81af 0x43b47d88b068913 0xaa40ea907d084e 0x22cc4468ea90be6)))))) (q (q (q (q (w 0x2bb455a81a3225e 0x405c34286630cce 0x324c24484f901ea 0x26fc20c8c190d36) (w 0x41142b684751152 0x5dc2b580d72066 0x35e075869501aa 0x29120bbc1530915)) (q (w 0x15b423a88a90966 0x5dc81981bf1d32 0x122e5228e988913 0x22a206bc0d70d41) (w 0x30408689e112d6 0x100444681110192 0x3060dc818f1956 0x1c4064c4751259))) (q (q (w 0xe1425981931152 0x22941bf848b070b 0x39dc0c2813f0182 0x40dc74c8c1902fe) (w 0xe12060d0450372 0x12241bf848b027e 0x41140dc90371d32 0x61620b81772066)) (q (w 0x223465083751dbd 0x614452818f03c2 0x22d481b81b90182 0x192c07586950bfa) (w 0x5dc819833f1d32 0x35c34c865f068a 0x35420b84191832 0x19bc45540c1a08a)))) (q (q (w 0x24cc4a78b91201a 0xfdc09f871d0e42 0x229416a818306fe 0x6ac0f28ca100da) (w 0x30483e8b7503c6 0xd140bb9033208a 0x306420b8e990cbe 0x17f445a80d50832)) (q (w 0x1a6432580eb0d2a 0x2ee4446406d81ae 0x76433388a92066 0x22c45ba855b0d7e) (w 0xc1882e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1080966727188471920),(9,106115153797167),(12,14362787926),(16,827042477460455760500823244872),(17,71946493676246668789299004826024402958),(18,100067303481398),(31,209530010094338696736556621852831749666599765115322385),(33,13892198415),(39,240186966941167111731060932625),(41,126033247002113479417102347),(43,16241279009),(49,7870367244415686452791706793541649),(51,16616688715103144019930474951534026758),(52,455997149047937053395895111328681188007950),(54,9150688575522033868938),(58,15168258187),(72,132505043869835),(80,114363102126219),(86,6420237140058287759494),(89,927837191354318991),(90,117659959279767),(93,1026944422649266335),(94,11806758476516061282336),(96,5050919222297773850835434127368250),(97,63172277740117775260721295),(100,13893181582),(104,515044717463179285298995609736),(106,1089981073469972618),(107,1090000864679272586),(109,708186330525489717430808944659),(114,465561775529117575319551556915063255744546),(117,1089973374942265458),(119,8929242063402266329202),(126,123709555220639),(129,14362001441),(130,128107467563142),(131,50180385245266858240042181398203031566),(133,8928940284290255675506),(136,1425454),(145,564557181948514960797456326795),(152,1117019163707097185),(153,19647110820264355939172366),(154,8929066404873044705419),(155,15200959386078618779680),(165,163425615864559321056148537350),(172,8264983604474263158880),(187,61662153550824360320860298),(188,253199161279672280399260483932268899024921),(190,1085494517749383337),(198,1085492868750647441),(206,9150593984536695742522),(217,86871888371745),(227,72846377854976078946623658),(228,136354543116503),(252,91819019944070),(253,94018043199622),(254,98416089710726),(255,124804368777350),(256,14905419600110310195234),(257,92918531571846),(258,95117554827398),(259,99515601338502),(266,23757471843),(269,2089335797133173826439968242941962),(273,9150666050926625734753),(275,10588976081697312604185),(276,10847144907794660253702),(277,10847144912192706764806),(278,19647258430245742634549270),(281,96768768483467),(286,1035927981531660455),(287,467997858884264306003884032134),(288,1035927981128999046),(292,16926990841650492131713038),(293,2271889873848535090615370587144226),(295,1089987120515678387),(305,132506251952273),(307,132506251944081),(308,1342104577746755594),(311,6899906538516784431238),(317,837765199746654346),(321,16175014089),(323,13893066911),(326,136901680382006),(328,1026944424528674976),(330,61661120465599488792330378),(331,102816753836205),(332,130302598029450),(335,3288653839),(342,6494042137350382952583),(344,8782716688776668839248514517295126),(352,122105197422654854925770786),(358,136352395387034),(360,945858186933665938),(380,7932924206644854997131),(381,32154296149512646441001482581962825534671677554717),(389,282280554095039643588122443794),(390,11289920815357093109778),(395,9150427321111833264248),(397,837769598330101906),(398,1089971177462849682),(399,131953878524016),(406,299615645461932312131952443417),(412,1482931),(416,73752444949302858809950342),(419,1080925487582421023),(428,102266997989527),(429,9150449853946866901047),(430,86447125146319662665621518),(431,842273747042099354),(432,67705712670180088998838368),(448,693282995252667918627511648273),(449,126456320385126),(451,1581239),(454,136352328261814),(456,24181431311140196295327761),(457,102815075917981),(461,279794096099992167325771186190),(477,1982669),(482,247606446115881701997610811420),(484,13758849199),(494,73146911988711186133827723),(495,188030850195478),(498,156543016248890053419431181136566428065817),(503,16174751925),(508,16712081601),(521,155185875094005305429377127046687840534551),(522,2271889873848535144671761798807592),(534,12027736546106405347334),(535,12027736550504451858438),(537,1067478470241165512),(539,8560329705973458714759),(543,963883583378350223),(545,12550660171),(549,891425031574052344718489354278),(553,931005871429744064899861381174),(554,106115422953653),(556,14564319433),(558,11142342353119804121105),(561,131957033476281),(566,181424519471114),(567,8412728726839155613899),(568,113813211979918),(572,124258706907275),(579,968336594128019479),(583,1080969473349263407),(589,132503567720617),(596,123314603015258981840576578),(599,968370137890807943),(608,1085492868750647503),(609,8265082711157211136016),(611,136905372467278),(612,133604220297363),(618,9187564045975227605137),(629,1008911873942495263),(630,19109680895795185690677187267669344262),(631,1522279351851835410),(640,103375628089502813068115986),(645,113652751966364216383176756),(647,16617236399593237087901235419493253126),(651,5030636800903258029946234116456479),(662,34155991763778151360233489),(664,109413622014098),(680,1121521666105204940),(683,8929196971874681757775),(684,8929201529900201680943),(685,1121521666642092236),(686,1117015867454570701),(687,136354476007638),(689,7626485626920758319577906935300162),(690,136354476007629),(695,279805884750227058823260405774),(699,30226576963107594317611036),(701,1657388991886721104),(709,8412728725739174199456),(711,16443662490),(713,1859799),(717,106113543676046),(718,1876170),(719,16175112400),(721,2398324453952576544793),(729,1020135437826175646525613670425),(730,136355684163796),(734,1117025214175510701),(739,123708951240849),(742,11142918912289538433062),(743,74960522106099007418187936),(744,15054083459546891345990),(749,1121528814205796521),(752,1117024664621465800),(753,1080992019110232232),(754,1117020816129196200),(755,1117024664621220008),(765,4021809089018348453932),(767,74962293173694961364369615),(771,102816082509971),(774,129754922918058),(779,1121528813467664565),(782,8412584595705812050080),(788,13208395741161340067878),(791,93696068076206599713513494),(792,57124143269719434202447886),(800,15838961803),(808,35365286459710967164330002),(815,1117027414004367540),(837,1121528812930728141),(838,8929151952371149299727),(840,132506654875817),(843,26106282042),(849,36573216069562928042557465),(851,14351864145614343323654),(852,8486466158039661658246),(853,14647012050793696149510),(854,14315123789751604543522),(855,2312442300355490579888528234397714),(856,14942159955973048975366),(857,15089733908562725388294),(858,15089887040847405711394),(859,1508763056686546982),(860,279807093454649707523289243680),(861,1292559484488826894),(862,3547451),(864,56523997470041351514079371),(865,3481873),(866,132506319282351),(867,842267148965462150),(870,1085495067438227601),(871,3449113),(872,3514649),(873,3547417),(874,1292558934397468686),(875,3416349),(876,824246703410593939),(880,113809588076679),(881,3547423),(882,14794739135668052885538),(883,26576044090),(884,32946918275615548856664098),(885,27381350458),(886,11142342363015744405542),(887,10336002195),(888,3186983),(891,711654509541597217),(892,3186987),(893,136905439740106),(895,3481903),(897,34155991687194967395319822),(898,3186995),(899,14315123807345938333762),(900,282270278373146871828672757766),(901,34458075586175828362805306),(902,1589801458478759958),(903,1400655222267117600),(904,14362820694),(906,3547447),(907,13872496542762075086873),(908,932341341543014539),(909,80273610948675),(915,16308994229),(916,3187015),(917,1116971876250738704),(918,3219795),(919,14647165200672710262850),(920,14942313105852063088706),(921,7637740263872054542471),(922,3252579),(924,3187019),(926,3318091),(927,9150427318912206028920),(928,1008911880251736097),(931,3514703),(933,1040445325121503367),(934,3318099),(936,819754099772031030),(937,133056343523430),(939,3514711),(941,16175087821),(942,711649014735487006),(946,34156139369260889183739936),(947,1035908187906162790),(949,1089951383434608754),(950,1080944184179867760),(951,702641815480746012),(954,3023207),(955,3449191),(956,1400676665629884454),(959,132506453680335),(960,115461406023859),(962,102816082608270),(963,133055269994698),(964,1116972981198831736),(967,927808048926761015),(968,3579064710499651502097),(971,3383667),(973,1121528813669073096),(974,222109201236019),(975,117659959279639),(976,16242098381),(978,1026919683100868776),(979,299616552525258930575983132742),(980,58336611359628461123166238),(983,12323911273100780077126),(984,11806208973589243494429),(985,34156139261156903793066016),(986,4464634531228745654297),(987,1035945575999725773),(988,9150670553429560631465),(989,34155991763778153507848224),(993,23879015370781403396653070),(994,34156139369260888915304480),(1003,11806461178465904492561),(1011,80273610948632),(1018,133603616317615),(1028,1540213),(1029,12987052816778589241376),(1035,102266796138550),(1038,6641602578040792817697),(1044,846779546229530781),(1045,113808983597127),(1053,1121528809910419486),(1058,133606502006965),(1059,1026932878649581715),(1061,819735405792378934),(1063,837749804301860922),(1065,864771402066083904),(1066,102816082632846),(1068,927821796849270862),(1069,1040445326933418126),(1070,1876156),(1072,1008886590141939808),(1074,106114483200145),(1076,36573843362462369484898329),(1078,279798327561762288056119066655),(1080,1292595222710714416),(1082,1117025763797401800),(1085,2398346975798534291481),(1086,571996610170284746407102693518),(1087,1544765462204956694),(1088,16308740243),(1089,74962330121226302499750032),(1090,1103488024195801248),(1091,36574286156395326617550880),(1093,16175087789),(1098,1085494515534741673),(1137,113652604392411076951146552),(1144,8855306452925152493712),(1150,1008905284121591904),(1156,13893156879),(1158,1089933786348986423),(1169,13960339527),(1170,102815679758382),(1171,864786795631353905),(1172,12322934001327489499206),(1173,34155733468823776454246414),(1174,113813011112078),(1175,13557522591),(1176,3383655),(1177,3383583),(1178,2629919),(1179,1089933787825365015),(1180,14508844018487257410486286),(1181,31435871654537908059422734),(1182,9150621011627119288416),(1183,1117019166458298457),(1184,8486047271590759768153),(1185,4464580488031405129753),(1186,1117024664016519257),(1187,132506453745868),(1188,3547457),(1189,2941215),(1190,15237366406848918536209),(1191,3449209),(1192,3088705),(1193,1445722008624889912),(1194,16174940329),(1195,36574286196933771584536624),(1196,1697919188905623600),(1197,16309199036),(1198,3383599),(1199,36574286124867380446691360),(1200,299615645461932312132019552281),(1201,36574286124865180886564896),(1203,13872496542763753201752),(1204,2892063),(1205,279803768576604364068803043350),(1206,1585381974309797920),(1207,6774572421017909044438524787998786),(1208,113810125013131),(1209,36573843430029008950460454),(1210,8855473062466563088465),(1211,8855148803293056737310),(1212,102816283967647),(1213,3481959),(1214,123159664599129),(1215,1720527),(1216,3023183),(1217,1026937277300465809),(1218,11142297321521979711530),(1219,133606837739722),(1220,134706483790026),(1221,3023151),(1222,932325396946477086),(1223,11806425149669892284448),(1224,14206428078128464511811598),(1225,136355684163789),(1226,8855301932278463569979),(1227,12987016787981636935697),(1228,1008911880251637793),(1229,1094477525801844870),(1230,1013423728900579470),(1231,1013406134097330321),(1232,132506319274158),(1233,11437526296992653131814),(1234,34156139369264188121284678),(1235,106115422896285),(1236,129754184671371),(1237,14508844018487257410519054),(1238,10551974489564368805902),(1239,837771247731761298),(1240,16375980203),(1241,1013416029701980302),(1242,16175136976),(1243,869282699550081164),(1244,125359426371738),(1245,16175087818),(1246,19647258394216945615552526),(1247,103914385440826),(1248,102816283861146),(1249,932341340871843994),(1250,8296213649545309759541139105619982),(1251,1072087206259336866963938205728),(1252,851267201528234014),(1253,3514721),(1255,3481935),(1256,100949475365906288218857486),(1257,132506252288160),(1258,2744623),(1259,3449143),(1260,29319845682366284873023505),(1261,594276508710496062912792690845),(1262,11843318655411645177888),(1263,86322065752122),(1264,13960339598),(1265,133056410042454),(1266,12953428128),(1267,34154552733070276633559054),(1268,1026944424327389391),(1269,8301989711202151415872),(1270,3383607),(1271,1445722008624758840),(1272,2629943),(1273,19647073926779507122053142),(1274,2810167),(1275,195611453197918226425913270294),(1276,229),(1277,119311240405195),(1278,1013429227398774944),(1279,3449175),(1280,1292580927314640918),(1281,26599578080260235488083990),(1282,3383639),(1283,3088727),(1284,1292563883072307222),(1285,151046518514938761147261861910),(1286,1292563332980850710),(1287,3547439),(1288,26599578134329822517215302),(1289,604148894904734397926891446304),(1290,299615645461891771488432029721),(1291,1000285777286429109445917474850),(1292,9150593984536427307062),(1293,2892119),(1294,3514655),(1295,9150593972441799458873),(1296,86447124840020458218971165),(1297,932341891634380959),(1298,788217906391629963),(1299,106115422896282),(1300,1067478468093370536),(1301,131953879081072),(1302,102815008735374),(1303,7084265876919165763648),(1304,102816149790886),(1305,788217356300238987),(1306,842269348257251467),(1307,129755929600175),(1308,932341340804694166),(1309,133606502359210),(1310,19647258394225192422604814),(1311,118208238706835),(1312,100616052662419),(1313,3383631),(1315,10588822942266880737311),(1316,2941271),(1317,2744607),(1318,1062955627549466784),(1319,842273747377438855),(1320,132504104575136),(1321,26599578080260235488075790),(1323,1040432130981970062),(1324,8486340029205837258813),(1325,8929061886975671803965),(1326,13208413754460270542886),(1327,19647110820264355939139598),(1328,8892393620048891617469),(1329,842269899086766219),(1330,14508844000472858901004302),(1331,9150670557827942449320),(1332,39881505303169422041218592422609936416),(1333,8486340030308973068315),(1334,7084207325725359808569),(1336,3481969),(1337,7822140150614940926092),(1338,34156139337730741036646417),(1339,13557538989),(1340,19647258394216945615585294),(1341,106115490037920),(1342,1040445877024571527),(1343,11806208971939372072977),(1345,1035929631336022183),(1346,1026938926702100680),(1347,103366643761203),(1348,103366642786347),(1349,968387732895285383),(1350,13960339625),(1352,7651246166),(1353,102816753819802),(1354,869297543829495962),(1355,16624574905800796888285198),(1356,2028404386284037923462673126735878),(1357,62264144290641435446140966),(1358,122406174417886809864421391),(1359,13872496542212319518776),(1360,13872496542762679066649),(1361,1117015859333111863),(1362,8053899350),(1363,1089974476467519658),(1364,16711041110),(1365,8053997654),(1366,7651115062),(1367,19647258394225192691040270),(1368,117661637009547),(1369,936862532081139847),(1371,8486322025257252348046),(1372,136343804387383),(1373,14094393503),(1374,1094477525197996179),(1375,113257751429198),(1376,16175087823),(1377,87421509361679),(1378,13208332681418425950255),(1379,16242229475),(1380,932333094467453063),(1381,1998957),(1382,15167873163),(1383,15167996013),(1384,13893157006),(1385,72846488503903778604712080),(1386,15167774859),(1387,299601136617913825975664427040),(1388,13872496541113814548536),(1389,16175087786),(1390,958573),(1391,932356185352691847),(1392,8929070911221921120426),(1393,1999089),(1394,16174940336),(1395,7084261359569871495198),(1396,16710811702),(1397,6862972516324592582815),(1398,2040035),(1399,1859767),(1401,118211057508499),(1402,64987400666154528100458639),(1403,1117027414004408500),(1404,160950341060676716899353174038),(1405,19647258430258388293386262),(1406,14094393491),(1407,1933493),(1408,15168299147),(1409,103915594293390),(1410,96218677321870),(1411,29319661219450040407744537),(1412,14430060743),(1413,34156139261164601313984526),(1414,15839232117),(1415,16309199050),(1416,8929309605300572397682),(1417,111225344855148633803726895),(1418,1103514963975757970),(1419,105563720261665),(1420,15200662100674456518688),(1421,1540205),(1422,892989),(1423,1085497268072161425),(1424,71635164107590728847581198),(1425,1855617744771940408),(1426,1013416029702013078),(1427,132506252411087),(1428,133055269953741),(1429,720663361620656174),(1430,14094557338),(1431,16376144059),(1432,16711852220),(1433,136903493427387),(1434,1657454966879428688),(1435,1080943079768596527),(1436,1661876646850478150),(1437,136352327213111),(1438,950371132476932238),(1439,133605092835482),(1440,1040449725315760270),(1441,936862535503962271),(1442,87421241942158),(1443,8855301946026721869968),(1444,74962293209726508034818248),(1445,1103507267595632840),(1446,134704738697353),(1447,1026944424662982860),(1448,7084401006900703273116),(1449,62568515887658852229988495),(1450,13872496542762007986201),(1451,102815746965555),(1453,31435871654542306642878486),(1454,96218408804491),(1455,932356186829086879),(1456,1085491219147604166),(1457,106115020226720),(1458,614090802156015483349516943504),(1459,74055635544825806093287538),(1460,9150454358654328406176),(1461,1085492869623087313),(1462,87421711687819),(1463,1117016417008984224),(1464,513463689807577113),(1465,1094477526070542490),(1466,15101141152),(1467,15839469781),(1469,1035858154019414040),(1470,1013397337668722827),(1471,12987016787981636993041),(1472,87971601817742),(1473,1679514),(1474,13960339654),(1475,12986944727638752886809),(1476,6715263390866586460175),(1477,6715398548333900587023),(1478,26599578134303431016529942),(1479,6973675491067398676618),(1480,10551929440923711389721),(1481,123708817023121),(1482,16926990841650492131688462),(1483,36574286084320138514333728),(1485,103366643826847),(1486,1008911880117420065),(1488,29319698144468883111936022),(1490,134702725243050),(1491,106114751733806),(1492,29319698112917294823981070),(1494,10551803340134145040406),(1495,86871888756769),(1496,13960339595),(1497,864738961506164759),(1498,15168299213),(1499,15168037003),(1501,29319698112943136233275424),(1502,16926990841650492131721238),(1503,36573216146123571549315086),(1504,29319698112917294823981078),(1505,13577312604388730871887),(1506,1094477526070411403),(1507,12987052816778052313120),(1508,819690869933482001),(1509,1089975025887764626),(1510,106115221414045),(1511,132505111371921),(1512,8892357587952331227305),(1513,8855486620551492485288),(1514,16175136849),(1515,1085468127255675049),(1516,15839273117),(1517,1851597),(1518,15101263953),(1519,1532077),(1520,1116992769119412278),(1522,123708816728209),(1523,16174653597),(1524,299615645646426784365235789894),(1526,100949475365906288218857546),(1527,114363102478471),(1528,136351656190009),(1529,106115422896298),(1530,1049444827861950624),(1531,132506252337287),(1532,34156139369260888311283782),(1533,864726315042070545),(1534,10551929453568162258970),(1535,16376094901),(1536,1445722007819452472),(1537,289712427268365160154757873716),(1538,13208413754460270772294),(1539,16712097980),(1540,1720525),(1541,61146942257473754413815136910865662018),(1542,102816284008602),(1543,3579082724901046706193),(1544,24181431293125797785845777),(1545,16711639221),(1546,3579060207452397232153),(1547,11437373169657520209951),(1548,1417373),(1549,1697892797673570336),(1550,36573843362462369485094944),(1551,16309387477),(1552,8486430102296889712670),(1553,886420685468344603951529517154),(1554,299615645461891771489036132384),(1555,68915671611061580860604555),(1556,10551893412126692425745),(1557,96718234826095207838384153),(1558,596758433233301074223644999712),(1561,34155069322960886986653713),(1562,34155069322960336895287313),(1563,15839273147),(1564,74055413859582765645103136),(1565,34155991687204313848217632),(1566,1261651),(1567,679963),(1569,123158188392481),(1570,26599578134303431016529945),(1571,1085495068847775956),(1572,123616834470152191827386402),(1573,7932964730244871307328),(1574,34156139369251542462447686),(1575,13577817012495402729561),(1576,14295728282),(1577,132505111339181),(1578,12618009843415447429145),(1580,819708462119526429),(1581,8929066404872709161106),(1582,792729753094414482),(1583,26297162157915291007500302),(1584,475395272247743958994548637710),(1585,12655011418502538395680),(1586,73148756757709544305672338),(1587,1695898),(1588,968361891486376071),(1589,127243907144476693860114454),(1590,133606166577322),(1591,299608089085196348100224221206),(1592,7626953570371634206016490371997718),(1593,1695771),(1594,10552469903115632762905),(1595,102264246001680),(1596,1098983874678390940),(1597,13892698183),(1598,16174981331),(1600,2068998919981883390543564107759622),(1601,1950143852950315030),(1602,10551785325185745502233),(1603,1654811),(1604,614427),(1605,1121526064889823432),(1606,1720395),(1607,680011),(1608,1974453),(1609,136355684122836),(1610,12618036865563303231567),(1611,103366643761311),(1612,136355684122841),(1614,72846045642424522569400353),(1615,132506990485680),(1616,133053390389264),(1617,123708950970513),(1618,1504253408134668358),(1619,8296332496021207130562548075782162),(1622,8376882779706391007930357639594050),(1623,1121502422235340957),(1624,4464548965583463874585),(1625,1974460),(1626,1540347076943732806),(1628,1302667),(1629,1532043),(1630,9150666047630171045977),(1631,106115422830746),(1632,134706483789994),(1634,136355885252787),(1635,1504313881341321230),(1636,12618099930801560543254),(1637,932345188155047969),(1638,16174817467),(1639,1860102650487038022),(1640,103366643826845),(1641,1085492869623111840),(1642,869290946491195534),(1643,14564368591),(1644,1117025213773193430),(1645,909829390988296291),(1646,15906521259),(1647,932325396946477102),(1648,16376144045),(1649,16443416783),(1650,8892195431967533416464),(1652,106115221397649),(1653,1099002567785406619),(1654,10551929453568162258958),(1655,14429937811),(1657,123615100291544634567647238),(1658,247607957310063223079140941863),(1659,115462278439071),(1660,851283146058317978),(1661,102816485294234),(1663,136355885244596),(1664,12550750365),(1665,15839223965),(1666,792729753027223687),(1667,117659958239255),(1668,1085463728873529489),(1669,103366643802266),(1670,8892357563210836279438),(1671,932356186829086859),(1672,8486322025257252274310),(1673,123154966519841),(1674,896312544523829383),(1675,1654931),(1676,1085463728604979342),(1677,1013397337870123150),(1678,8486322025807343861928),(1682,1094478076094881962),(1683,1117027412326662344),(1685,29319698112943136232964110),(1686,6752296548333794738314),(1687,819708464468508697),(1688,932341891634348177),(1689,109413622153383),(1690,8597218666330316988586),(1691,127243907148985244444270679),(1692,7637771781922016583734),(1693,869295894964723857),(1694,1040428282691272873),(1695,103366643761299),(1696,117659959222411),(1697,13245271208861257801798),(1698,1008893188419747873),(1699,1103514961828012178),(1700,1657454962584191024),(1701,1035883995226955799),(1702,846779545021571226),(1703,7896075758342134489233),(1704,8265082710607321956496),(1705,67707778714526292569571424),(1706,98416425255046),(1707,1661894790738673720),(1708,297137347494716231541116469282),(1709,100949106403997718168330257),(1710,788210208669253766),(1713,73147133372170714242826386),(1714,968376734960574611),(1715,968361341193633816),(1716,87971601719435),(1717,15168299178),(1718,8855274904080005603375),(1719,13556883499),(1720,1072112596985051201050039861270),(1721,96768432914478),(1722,1445686270402904102),(1723,34154552751084675411476494),(1724,116009148244110),(1725,13557293213),(1726,34154552728566677006180377),(1727,1657439569421631536),(1728,8486511180284925698087),(1729,1094500067468443802),(1730,87421510402063),(1732,16376078517),(1733,15168282794),(1734,34155069304946488477171729),(1735,711647911263723535),(1736,927828394320977935),(1737,12322888959833724805134),(1738,13577312602188029493265),(1739,34155733468823776722681870),(1741,12617969311018801094687),(1742,1117025214175502509),(1743,7600896314770914394139),(1744,8855274911783164182555),(1745,160949132097932079029763121166),(1746,132506319282349),(1747,26296202859679909463449614),(1748,12322934001327489499150),(1749,827016490278240978391219650574),(1750,7600923311624432263215),(1751,279805884750272098667825020966),(1752,7600923336362504347663),(1753,8929021365024385925136),(1754,1089970077414260850),(1755,8412584591307564245127),(1756,73147133340642768407642226),(1757,68915892971992665942253714),(1758,837768498281513018),(1759,788217906391597191),(1760,8412526042313250930856),(1761,846779545692659851),(1763,810742502202261534),(1764,864790096045736000),(1765,7084337941660231131200),(1767,864791740279365696),(1768,57128054056024804384047118),(1769,111063292403859),(1770,8486466149785069477952),(1771,1094480267869478976),(1772,8929070911222122463402),(1773,101716571013289),(1774,8929066404873380405418),(1775,96218878623886),(1776,837756402579759239),(1777,15168135341),(1778,15168037037),(1779,842269349196808334),(1780,1080977166776803345),(1781,6862891410292029530137),(1783,36574175471427282584936465),(1784,1445699466153246734),(1785,16175136944),(1786,968361891486474387),(1787,1360165705768886310),(1788,1085462078800461854),(1789,788217355763310608),(1790,968370137823658119),(1791,9187505475537685807239),(1792,968383331963191431),(1793,73146948904731627220058258),(1794,510083890325488161882828259462),(1795,510085402036187522577743298694),(1796,869297544769216672),(1798,7600878270131204579382),(1799,8486321976872633163830),(1800,435806883542358030672054009992),(1802,102816485359786),(1803,124258371461295),(1804,6899870501473763836039),(1806,36574175493945280184918033),(1807,1040445325188653191),(1808,788223404620783751),(1810,1026944424327389329),(1811,96768768532615),(1812,8892141388779454971934),(1813,1286283),(1814,711635268088307742),(1815,837769590141607959),(1816,12987016787981905813536),(1817,13577348635934797389872),(1818,111225640025577860217970735),(1819,8892141388778314014750),(1820,106115422945456),(1821,8855504605810728960144),(1822,711604479078096926),(1824,136905036882101),(1825,16376537276),(1826,86867928686625),(1827,1121521666641985696),(1828,1085492869623120084),(1829,8855328947281171587153),(1831,14094393501),(1832,16376045725),(1833,255041945181199821217651351566),(1834,1116994968142667834),(1835,5771804696),(1836,72543260834744847966658703),(1838,9150242661980829327447),(1839,136354474958935),(1840,747778050492341194612722188326),(1841,1085491767695327406),(1842,1080981022584717456),(1843,91819892498566),(1844,136354475982937),(1845,7932942225441410891910),(1846,1089994262777110615),(1847,136351925076083),(1849,111225640025575111036100625),(1850,58337459954917691727519774),(1852,9187347845151808798750),(1853,127004197142558),(1854,103915124400186),(1855,128104850071694),(1856,846779546430816403),(1857,6936818041062713122950),(1858,8855364996965891448886),(1859,7121262966551994310710),(1860,819741997224173585),(1861,7600878300365559554063),(1862,12987016787981637378080),(1864,9150454358654328373421),(1865,864793389546553377),(1867,123157785501792),(1868,136355683713144),(1869,108202698242195238399959087),(1871,132501956862095),(1872,824246703410618515),(1873,7084252339176946802713),(1874,6604722595743782789258),(1875,8855450582408893153424),(1877,1080950782457413665),(1878,8265069165717538734161),(1879,936862533691826311),(1880,123155906691105),(1881,9150675058121249792105),(1882,8412526041763293757582),(1883,8412584591307564245134),(1884,1116991675178483832),(1885,1035945575932084363),(1886,103366643810479),(1887,8892393617298770231439),(1889,711635267551420446),(1890,16174776493),(1891,124806650757288),(1892,8412557571359201657000),(1893,8929151952371149840465),(1894,616567892894588976283856076968),(1895,1117010367546597430),(1896,13872496542763753201720),(1897,123615100178952994481725446),(1898,13557522589),(1899,788223404419457159),(1900,963872581348958266),(1901,1094478076094898346),(1902,153824247165813226898073070772647151149090),(1905,842273747041992851),(1907,8855148803289835233310),(1908,13208413754460270772262),(1909,1085495068646301872),(1910,842269899086971035),(1911,648584872768233488),(1912,11437499272096421175318),(1913,63173974858589153736605830),(1914,102816485359770),(1915,9150675054829426393177),(1916,846779546028318867),(1917,1026919682631098536),(1918,927840490828922958),(1919,792729753094529159),(1920,8486430115490425069607),(1921,133053390700598),(1922,1089973376486047912),(1923,117651435413527),(1924,98967590600851),(1925,134156257861819),(1926,106115221594272),(1927,1008892088102420513),(1928,85771571437601),(1929,963872585442344983),(1930,9150512907648506642489),(1931,810742502202146832),(1932,1035894441594265655),(1933,1089937637928017975),(1935,24181431311148993462222862),(1936,9150620988537844391975),(1937,9150404801458388541468),(1938,279803768724178316658479456278),(1939,12322780866295170981919),(1940,100949106358957323512569887),(1941,11437373169657520111647),(1942,3367548648892260790728930442054176270729756678),(1944,869298093987979409),(1945,708159737625585710627062800398),(1946,931039112868091513011654033446),(1948,8855473083357954695207),(1949,720663361889624199),(1950,11806425149670160719904),(1951,123158188507169),(1952,11806208974138932191257),(1953,11437247068317056942099),(1954,8265069139324829949967),(1955,23878056036510077672480790),(1956,1008911876089978911),(1957,2398328957001978265617),(1958,869298093920878737),(1959,279794095952431733781381193750),(1961,1085463728806281351),(1965,5350195369497797992497),(1966,12550791325),(1967,463043377573595008880301309966),(1968,10219793473103403761670),(1970,12617982133),(1971,103366643679391),(1973,13893066909),(1974,842273747444818089),(1977,114363102257297),(1978,299615645461932311582263738393),(1979,788217906391629969),(1980,6752224489640446550161),(1981,932341891634380939),(1982,1695891),(1983,96768164479022),(1984,12323339334091253866510),(1985,932345739992227975),(1987,13960339591),(1988,1950089428668399654),(1989,1974389),(1991,15839371434),(1992,96722994338300242984181820),(1993,13577312602188029632529),(1994,26296202859679909463449626),(1995,108202661326189092844003375),(1999,1035951623716331725),(2000,1602473784304346536324238242103311),(2002,842269348726972551),(2003,102816082411559),(2004,3579060206902842753046),(2006,932341341542989959),(2007,132506654736553),(2008,1080977169931051089),(2009,1445758842062897200),(2010,1693488165703065656),(2011,864744460742484032),(2012,26296534923593984359268377),(2013,15237276345301798739990),(2014,10588723865274101784601),(2015,1026944424595849423),(2019,10551893420373096783894),(2020,86441406191725022686732313),(2021,824254950418817166),(2022,130301792485392),(2023,23878683284360327426474001),(2024,136351992602781),(2025,16644530333),(2026,15839084683),(2027,7600923328665922953231),(2028,132506654679185),(2029,279807093454708262015361998880),(2030,13892796555),(2031,1089975025887764631),(2032,123314123386407213708361757),(2033,133056812695664),(2034,11843201539279130247199),(2035,6936818045460759527558),(2036,927844337978490958),(2037,133054732910670),(2039,8929151952371149709393),(2040,68623707732133345900019043124610875426),(2041,113643491624268673533354039),(2042,13208332681419566997542),(2043,9150512902143969075257),(2044,614090803521236687582734696504),(2045,6641625096034969722911),(2046,8265069192108703334433),(2047,864795036599402524),(2048,9002875901365378711708),(2049,8486466157489234174016),(2050,105565599457344),(2051,1026919682966642856),(2052,16174817453),(2053,10551803340134145040398),(2054,931005871798895159290219675704),(2055,124807523311784),(2056,1085492317719601329),(2057,7600896314764337471503),(2058,1080963428250927248),(2059,133055269781590),(2060,61357154665405053803905041),(2061,8264843959342521901081),(2062,111611772813446),(2063,132504104665261),(2064,133053792387131),(2065,105559626096671),(2066,12322861933837510909966),(2067,1855545175863590960),(2068,133057014612080),(2069,8855473044873370263623),(2070,842273747377537171),(2071,1117005963795832910),(2072,824246703410520199),(2073,133053390503966),(2074,614090803336724210853124243600),(2075,1116994968679555130),(2076,16375963802),(2077,869297544030838929),(2078,8412584595156056244392),(2079,106114483216529),(2080,8486367031562886520896),(2081,10335936651),(2082,16241868824),(2083,1121502421430018193),(2084,106394622792125094088638496),(2086,1035952173472145547),(2087,12359863518272464486432),(2089,1085491767493902508),(2090,842273747645841542),(2091,824252750724522122),(2092,16443416730),(2093,124258371461259),(2094,34155991763778151293124625),(2095,1581229),(2096,102265185525790),(2097,1017924576259162246),(2098,93469629595694),(2099,6973693518111768363158),(2100,5756041752418271895585),(2101,133055000756302),(2102,105565600014400),(2103,932345738918355079),(2104,12483190808),(2105,1117010367815032890),(2108,9150454359204419666040),(2109,73148424815411904158269600),(2110,133055940870240),(2111,7084401006901038776476),(2112,1035945570160394329),(2113,1089982169760186482),(2114,217903743965704379781087436817),(2115,8855473062466562695215),(2116,16309215434),(2117,14508844018487257410519057),(2118,1508731716511252494),(2119,1116958680500396061),(2120,8929156479064548163719),(2121,1017927327722881162),(2122,134151224402075),(2123,16308715667),(2124,113262180851790),(2125,4868169530502621550888429625278494),(2126,927784408554151967),(2127,1999053),(2128,7637740263871517638790),(2129,13893066891),(2130,133056813514957),(2131,13577312604388730609711),(2132,1720459),(2133,8929251076100085965009),(2134,71633024136651145304473632),(2135,125359426838743),(2136,129757540212891),(2137,34155991687204313848086545),(2138,85771571175457),(2139,864791189852258327),(2141,927808049665204302),(2142,837755296960430113),(2144,69520134529876093897367686),(2145,1080980472493310064),(2146,1661864000654606384),(2147,116562393989269),(2148,1017901487387525259),(2149,932332544376094855),(2150,968387730009702535),(2151,127007485706375),(2152,136352328237113),(2153,711654512695713825),(2154,1026944424326979729),(2155,105563720744993),(2156,279805883864684250897179738129),(2157,968372336846889098),(2158,12618117929806504124441),(2159,31131869222130632009891854),(2160,648554082684100624),(2161,79169199546399),(2162,6973707025061889966239),(2163,86441406191734919298015257),(2164,7600923336367873310753),(2165,16926990787607296603275286),(2166,16174882992),(2167,8855364983771751915550),(2169,11806425149670160793647),(2170,11807033199941621514272),(2171,1121502421430042769),(2172,8486322008206566809616),(2173,8892168412026620747834),(2174,123709554925713),(2175,1008911882129981473),(2176,5866771760855215292440),(2177,86441110935733452277014553),(2179,72544035498842526474166311),(2180,837722860897443871),(2181,34155991682700714220716049),(2182,594269252609454745176567570470),(2183,195611453197918226425913270297),(2185,299605367821352953635194265625),(2187,10588940040805330313248),(2188,123709554942097),(2189,217903743965704388027491803161),(2190,40214015220315684759636426310180667414),(2191,255039526444008785631066185750),(2193,75264044855604722401665196),(2194,75264561364439886183399594),(2195,10551893412126692392977),(2196,279798327561780294207553060881),(2197,16711622837),(2198,1121502421430042673),(2199,123709554942109),(2202,4543735173391625697801987450568840),(2203,1089937637928345689),(2204,10588940058398791647246),(2206,8929156473015153606672),(2207,14508844018487257410486289),(2208,7747992842361058353166),(2210,136905438937190),(2211,26297051477464043292450830),(2212,46848790428935384109146126),(2213,1504313881274138638),(2215,13577312604387119996945),(2216,10551929459065653248025),(2218,5801326277998667512979586556354588),(2219,12013748371),(2221,111063225196653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539143 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x305421386631165 0x1bea0c1c665202e 0x60a0c2c41908ea 0x1a542fe88b50966) (w 0x41f40c288a9208a 0x35434c806d0182 0x1a5406b85fd116a 0x431c2b540c181d6)) (q (w 0x304819815302ee 0x35420c8c19082e 0x1b432d80d70d32 0x2a7c240857680db) (w 0x22bc81b8cb10a2e 0x1c844a78695114e 0x6dc74c837f07e6 0xb546bf40c1a08a))) (q (q (w 0x78c2a98ca10b0a 0x29c4060907d16ea 0x3a641bf83f30e46 0x6dc222816f0cca) (w 0xf9444640c1a08a 0x4444998fcb1722 0xfd403890130e3a 0x61c42688a7137a)) (q (w 0x5de34a88a9036e 0x229c0388fa102f1 0x3d041464179909a 0x24cc113871d1d32) (w 0x80c06c8179032a 0xae41648111055a 0x22a48948ca102ee 0x1e1c78984750bda)))) (q (q (q (w 0x39f40db80c1202e 0x10640b783b9137e 0x17f445a85f901aa 0x61c075869501ae) (w 0x306036869f208a 0x2dd2036c06d0d3d 0xb54585417783b2 0x2c1404c80711942)) (q (w 0x44474986b882f3 0x5dc83e84b302f2 0xee41f089bf1cfa 0x11d42f688a900da) (w 0x3048198d7b08d2 0x35c2fc85fd116a 0x1b6075869501aa 0x75c5e68a930c39))) (q (q (w 0x3060a883d70766 0x35678580131a8d 0xd7206bc36f1b45 0x11a48ad40eb8156) (w 0x60e1b88ad682f3 0xfd40c2cb1d0c25 0x75e7598614831f 0xc720f0caed0be5)) (q (w 0x35400985fd202a 0x1014199861c8027 0x4fc13089aa81ab 0x64a146cf5f075e) (w 0xa3409f83b9222e 0x20a2146c2c91ebe 0x9e46e142ad87ae 0x18b431a87b4868b))))) (q (q (q (q (w 0xf9603c8a64870b 0x3cd2200c36f06a9 0x33b2244c77d0f5a 0x44a2245c11f1402) (w 0xb6c3d245178376 0xc3c5eb82af0a3b 0x109c0dc911a8aef 0x23fc0dc87fc8d0b)) (q (w 0x13aa35fc83d0d73 0x1e1408844eb836e 0x2f940f18e468df7 0x1ed66d688e68e8b) (w 0x20a67e38a4b1e4d 0x2402455c08b1079 0x435a458cfb11d5a 0x9d42f9496587ae))) (q (q (w 0x273625b8496937f 0x1492226c44d1ab1 0x295629f8a458226 0x2ac4e180f1034d) (w 0x29be19c8bf29387 0x1622540c1452115 0x427441a4a8f8996 0x2ad68118f489527)) (q (w 0x3bb24a9c953131d 0x83c6ee4ad78756 0x2c765a78e4895e3 0x259a5acc16b0ed5) (w 0x22c14649678a7a 0x2d660b48b5896f3 0x263a5c8c3d51b69 0x14f42bf4b999aea)))) (q (q (q (w 0x2e8e0458022973f 0x15aa5d5ca051991 0x109c8a34bb989e2 0x29409481a897c7) (w 0x255a60cc16717d7 0x42ac83d4c2f85aa 0x30c62c385890a32 0x21c616a88711851)) (q (w 0x52a514c5a11451 0x5c0b8884d114e 0x4f409d839d0092 0x1b4c1f9819501b6) (w 0x148c3ac89490dc6 0x5c608781b7171a 0x1262614c98f0221 0xf5c6684c419912))) (q (q (w 0x20c40d787ca98af 0x131a63fd0d31022 0x5347bc44c787f2 0x35e0db80d69913) (w 0x17fa2cfc59f1691 0x6f44ec45ff8996 0x2d261068bd093b3 0x92a20ec41d0f71)) (q (w 0xd0c1a0424b8b2e 0x1ee60b18c268683 0x276a276c40f09d9 0x341ee49db8832) (w 0x21c625b887087bb 0x127a01fc1c1007d 0xaca5e8c4cd0136 0x19dc0984c2784ea)))))) (q (q (q (q (q (w 0x32a60b590429937 0x1ee20e4c5550391 0x106c4ed47b9813e 0x21c60dd887093b7) (w 0x52e0a5804919d9 0x1942655c08b0221 0xd4c194851101ba 0x44c1ba87170276)) (q (w 0x1d6438a86d30a86 0x300a06eca050f46 0x160c22384810a1a 0x272c290867f0afe) (w 0x1c843928a05129e 0x250a194c53d0e3a 0x1946110850d8b86 0x5c2601c53d12bd))) (q (q (w 0xf4476341718a86 0x44e40ca4cb187aa 0x2b9e573882c996f 0x422a125c2bb0495) (w 0x10cc24f42bb858e 0x7942c34433925a 0x2c762788b1c925b 0x251a2eec5dd0c49)) (q (w 0x330e2c489f909a2 0x371a393c3db0e4d 0x65a664cf1700f6 0x217481e46bb8d76) (w 0x1540c04cd1879a 0x339e6a485f48303 0x1aee04581450d75 0x1ade21386b71b25)))) (q (q (q (w 0x1fda414c4271051 0x1e92678c1b32036 0xdfc45c4cfd8672 0x22c3f94d1f8fda) (w 0x348e1368d1c9a43 0x34a6004800d015d 0x2232573cae71085 0xdc448f435b86b6)) (q (w 0x100a6a4c89f1192 0x258259ac6a1166a 0x3dd4464496186fe 0x22f446388cd0fde) (w 0xdd46f74d599182 0x210c3f1883f0f82 0x357e41c883d105a 0x358641e909b1085))) (q (q (w 0x1f026bac48f1355 0x20e26bfc83f05aa 0x40bc50a4d879e8a 0x239447387f311d6) (w 0x368e08687ee9b33 0x22c4734dad911e 0xdd47ba4dc3907e 0x373632b8e509b8b)) (q (w 0x2bea28ec2e10a39 0x2d4c15b4ddd86e2 0x11d458789e896a7 0x28a42fb4b0f970a) (w 0x43544604a298be2 0x5844294ded918a 0x3abc59e4e0b82ca 0x214a59ec0ab093e))))) (q (q (q (q (w 0x25fc0558d790e66 0x145410590008e67 0x23145fb89e905fa 0xad46ef80cd03de) (w 0x159c59e84a30072 0x59c0a98e0b12fe 0x3f743994b3d8156 0x1b847054733967a)) (q (w 0x2ac39981a5034e 0x1cce08987fc8dc3 0x20f259ed02b11cd 0x41fa709c89d023e) (w 0x44c82243fb87f6 0xf9a70dc5350a4a 0xe2e19d8f050716 0x41f44e789292051))) (q (q (w 0x386c4a3855b0eaa 0x11a47818aed17b6 0x6423a8feb084e 0x198c3a986670cca) (w 0x8341088f049c47 0x44b4749420d8426 0x29c45d086130356 0x41143aa84b30226)) (q (w 0x22d42ad8e1b20fa 0x17e47818bdb0a6a 0x83471185f10bfa 0x199400c842715da) (w 0x84633187530cce 0x41f4502875f1d19 0x247402b855b1c36 0x109c10882138d2a)))) (q (q (q (w 0x198c3a98bdb0a6a 0x199c33280191e06 0x83471185f10bfa 0x335c3c3421195da) (w 0x386e1068e230cca 0x2e8445281ab1e19 0x41142598113160e 0x14d445a855b20fa)) (q (w 0x17f47818bdb0d12 0x199400c84270be2 0x28a433187530cce 0x2bb470d8feb0422) (w 0x109c109820d1c46 0x17c42fe8e1b1fd6 0x2f6c3a98f030032 0x199c57686651c46))) (q (q (w 0x84629a820d0cc6 0x4112109ce2b00d9 0x15c34a880f038a 0x196c34f46898426) (w 0x131c23a8bd29453 0x2f4e331820b1fd6 0x1eca2ecc5d90f35 0x2fb462487af08fe)) (q (w 0x8543b887730e7a 0x109c52189310b52 0xbec1fa447f8966 0x208c23f871d0ebe) (w 0x2364435890f1196 0x2294583904485f7 0x12cc22282fb0d2a 0x109c2ec90290bc6))))))) (q (q (q (q (q (q (w 0xcec34985c117a6 0x1a2451483b907b6 0xc841058213041a 0x8443338f030cb6) (w 0x405c331875315da 0x185c76642fb8cca 0x198c17d907d2256 0xbee108820b0cb6)) (q (w 0x138c8228c75202d 0x79c33286e32066 0x183c1f3879503be 0x322c59885f90c0a) (w 0x6ac252845f083e 0x84410685870b0a 0x40a417d82130776 0x34c4849433b8b82))) (q (q (w 0x11fe26f84e5209a 0x11f420685951959 0x31344d2853b0f16 0x12cc3e28bc30eca) (w 0x11fc5468feb084e 0x1d4c20490170356 0x95412c8aed0cca 0xe2c78283e70cc6)) (q (w 0x13fc59885f90c0a 0xeec106841f1916 0x170481482fb0426 0x17ca12ac33b20fa) (w 0x3c1430286831362 0x9542eb85df158e 0xa2c350425585f6 0xbec78282598c0a)))) (q (q (q (w 0x124c5ee907c8677 0x3fac213846917da 0x4084452447f88ea 0x181419d81e089bf) (w 0x1a7a19dc2fb1e0a 0x84c104838b0d0e 0x8bc088438b8676 0x137c01d8c2b0b2b)) (q (w 0x6640cd89b3203a 0x3284893903302c2 0x15ac0d5846108ae 0x139c5ba858509b2) (w 0x44c52a852720fa 0x252437189ff208a 0x3fac3a48743084e 0x107c3c3847508fe))) (q (q (w 0x199432c8753202e 0x3c0c1c586930cc6 0x40a412a833b0cce 0x6661dd8211041a) (w 0x401c14482e120a5 0x322c64f8aed03c2 0xeec17d81990bfa 0x1ccc44e4199841a)) (q (w 0x22f20f0cc950a46 0x2782108c8c90966 0x12cc45a4255894a 0x11f4206896e8513) (w 0x19840cc42fb8926 0xca619483f28333 0x14846cd8e0d1c25 0xcee2908c210a46))))) (q (q (q (q (w 0x12cc4728e3311d5 0x286c64a438b8c26 0x1dd460244619d1a 0xdfc421447f9c66) (w 0x19ac38845d78fc6 0xf344b245d98a7a 0x178e0ae89b88bbf 0x181671284dd13b5)) (q (w 0x185e87e8b751695 0x162c5a784cd0c09 0x170c2b7458b97ca 0x181676784528adf) (w 0x1a0e03e82cb1ca5 0x3bf2343c1b107ed 0x2f461446899992 0x16ca399c7ef0ffe))) (q (q (w 0xbc40be45b38a86 0x1cf61f08b6882fb 0x307c5a44775870e 0xcfc3ba479b8bfa) (w 0x26c67e487ee92cb 0x453a4d9d0c50c25 0xb2430949db896e 0x28a676188429437)) (q (w 0x8a413282bd0545 0x1b2c37886a70dca 0x141c19381010d92 0x3a409d838106aa) (w 0x275c37f84270852 0x294c1248bbf0d9e 0x455403d86dd0dbe 0x6ac403881b1026)))) (q (q (q (w 0x201408681e70f7e 0x20341ba854303be 0x1ca436446e5870e 0xc9c0208101085a) (w 0x1b3c09d813d0a0e 0x6545df86dd01d2 0x1e437d46c98a86 0x85c01386c900e2)) (q (w 0x4340f387bf0356 0x20341ba81df100a 0x402013c6e5070e 0xc9c01e80731ec2) (w 0x4f467685230a0e 0x1b4450e87570276 0xd54875871301ce 0x6ac4038813004e))) (q (q (w 0x201408681e70f7e 0x20341ba854303be 0x1046404027870e 0x1b4450e813d01b6) (w 0x2e54389807700e6 0x201c409802706a6 0x4340f387bf0356 0xdd42a181df100a)) (q (w 0x9e3728387101a 0x250c340829f12b1 0x129426588210b86 0xdd42a180710942) (w 0x1b9440a8387101a 0xd542d38680807b 0x65436e894f13ae 0x201408681ab007a)))))) (q (q (q (q (q (w 0x20341ba854303be 0x4f201ec421070e 0x1b2436e801b0d9e 0x150c0868249032a) (w 0x19a441140e786ea 0x203c1c3880d060e 0x4f4020842c860f 0x1c4c67986d10e6e)) (q (w 0x1dc18383531f2a 0x207c013880f01ce 0x6ac4038813007a 0x201408681e70f7e) (w 0x20341ba854303be 0x2082013c6e5070e 0xb9428385110f4e 0x1b2c15a82290202))) (q (q (w 0x1ac400282170dea 0x36c1a98355064e 0x1c54088813b0702 0x1e403986e30da6) (w 0x294c3ac807100ee 0x150c1ba80270a4a 0x1efc0d588071026 0x77c402810d03ce)) (q (w 0x22f2002c387101a 0xcfc6c440279526 0x1060e18802807b 0x1de48281d30fbd) (w 0x3d0a073c3891c11 0x42bc2c241018232 0x27b43178522860f 0x72c3f74327940a)))) (q (q (q (w 0x20621c4c7e10fee 0x7242c2442d8386 0x129425984a19182 0x18be4c989468a23) (w 0x1fbc7ba867321a1 0x3d9a364c8cd118e 0x6ac58b81c51ffe 0x232c26f86950d92)) (q (w 0x116420f46c98fde 0x3e9c452445999ae 0x26d446446cb80e2 0x15345ea85828dcb) (w 0x1b2a37ac57909d6 0x1c544d683551de2 0x337a365c10d0dc6 0x11d44f087cb1a2e))) (q (q (w 0x1bd44648211132e 0x160c34084a50b82 0xa6c36587690f5a 0x434444788cd0a9a) (w 0x1b2e3f7857909d6 0x18b44f080710491 0x1a042e089b50422 0x13ac2a687ad1542)) (q (w 0x143a37ac4a50af2 0xd5400f807f089e 0x26b40c8813d0276 0x1bd437186d30e2a) (w 0x230c2c1857f0902 0x13ac2a688511176 0x1e7200fc10d0af2 0xd4c5508a9f153a))))) (q (q (q (q (w 0x1c544a789ad01b6 0x1da43b086e30da6 0x4343658111003e 0x15e442888bb09d6) (w 0x223c46687ef0a9a 0x164c2fb401fa1a2 0x2b944aa82f6889f 0x13ec0b08b2c8903)) (q (w 0x2332275c8bd145e 0x19b4447450f8cc2 0x232425b86830d97 0x14f428746f58f96) (w 0x325429a8e491182 0x1bd424c874313fe 0x24c33488c71baa 0x13cc6e588530222))) (q (q (w 0x15ac23484e709f6 0x22fc03888c50ada 0x231a287c00709d6 0x425c42946f58cd2) (w 0x19ac28790430e6f 0x161c4a390348a1f 0x413c81247a796ea 0x1e9c4608b9d096a)) (q (w 0x1244462846908e6 0x201e46687cb117e 0x123c25b856f0de9 0x201c2b489871192) (w 0x66408887cb119a 0x66c0a980a50126 0x22fc2878e0b02ce 0x13ae03884eb0cd6)))) (q (q (q (w 0x1abc37c800304d1 0x3edc5d4450f8d5a 0x19ac45f8c67027e 0x2c3c5c288c1094a) (w 0x13ac41888c500e2 0x19b479946af8066 0x11a424c87490dc6 0x19ac45f80710ae2)) (q (w 0x1b2e24586ca900f 0x201c09f8c8d0f85 0x400c418807109ce 0x13ac35788bd0cd6) (w 0x1abc80186cb0cd2 0x22fc275883100e2 0x65a357c6690cd6 0x1d5437189cf1882))) (q (q (w 0x14d45d985250eb2 0x2c3c45e90030b0e 0x19a445f8831118a 0x19ac3578f3f0356) (w 0x1abe038803309d6 0x1b2e02c815710a5 0x15aa403c99b1819 0x214a365c6af0d96)) (q (w 0x1abc36584fb1c56 0x20c40a28c608d97 0x435c24548159022 0x20544528b73111e) (w 0x15c42738c672006 0x20c4038805b00ba 0x1b2c2d2851f09d6 0x345a2b8c6af0e6e)))))))) (q (q (q (q (q (q (q (w 0x400c86b87c308d2 0x147c4188071117a 0x13ec4bf88530b4a 0x15c409f805910a6) (w 0x1bd427586af0d96 0x13ac33588be89d7 0x17042e186e489d7 0x1334265848e8ae3)) (q (w 0x2e745c089988d97 0x2c3433d46e58356 0x1bf477d894f07a2 0x173456d85fd12aa) (w 0x18a433d45cd9bc6 0x2322314c94f0eee 0x12842b885cd0d92 0x23342c988c509be))) (q (q (w 0x231c110866b0cca 0x22f4339888f0cde 0x1b266258a2c8b9b 0x9e41538e6100e2) (w 0x183c2fc85f304c2 0x19bc46382210b26 0x19ac26f8673111e 0x1c43648db08deb)) (q (w 0x98413c82a70d93 0x1e3437a88c915b6 0x23342c986290dfa 0x19bc46382210cca) (w 0x17342528673111e 0x18a633588cb09be 0xae423486c91e3d 0x37cc13082790be2)))) (q (q (q (w 0x170c4648adb0bfa 0x164c26f86290b82 0x19bc4638665119a 0x173425288bd0cd6) (w 0x15c40c688c88b9b 0x283c86884890b86 0x2462d8261054e 0x2cc56a80b71772)) (q (w 0x232c2c988c518ce 0x1c426f82210536 0x19bc4638673111e 0x2ce3358665119a) (w 0x1444730898b0c1d 0x23242fc82610b86 0x159c2da8c930bee 0xbc29a853309e2))) (q (q (w 0x22f405b85cd0066 0x19ac33288cd0b26 0x19bc46382210536 0x2cc02c8673111e) (w 0x25c63f8d74816f 0x17c442982610bfa 0x11d40b4815d0bee 0x20c403884df0b26)) (q (w 0x2cc02c813f0cd6 0x2c2456840b3816e 0x2ce05980b788ea 0x2f0c288c4a50941) (w 0x144424a45718c1e 0x15c43c58a431b52 0x2b6c2fc88c90b86 0x199446685930be6))))) (q (q (q (q (w 0x1282288c66f118e 0x1d1c24a84a5003e 0x144413082a70e02 0x232c45e822108d2) (w 0x231c6d886651062 0x2cc339888f0cde 0x1e2c2b8401f8cd6 0xa9c464895d0b86)) (q (w 0x17c413085f90bfa 0x22f46d8801f0bee 0x199446685930166 0x223c33788c70442) (w 0x15346f6401f8ce6 0x17340b38bb90fde 0x23242e1910d09be 0x8843358665119a))) (q (q (w 0x19cc447866f118e 0x16d2059c8bd003e 0x19944d081671772 0x164c00f829b0cd6) (w 0xa1c26f40b38166 0x7e335801f0166 0x17da059c3c71a49 0x1f2a250c5f11642)) (q (w 0x2e02288d0e317f6 0x2b422b8c1531e76 0x16d61c38853012e 0x1fba2e6c09713c1) (w 0x129426688c1182a 0x10841c388bf0b9a 0x16d61c388530b6a 0x4a4865816709bd)))) (q (q (q (w 0xe1c42985b51062 0x6ac8378f3e8b6b 0x19b42da45cd870e 0x18a6279897e8b6b) (w 0x41b2364c1292195 0x2a452746f5870e 0xa8c2fe848e8dfb 0x2b1c2f885f704c2)) (q (w 0x64c36f86ff0ce2 0x59c63f883100f2 0x19b42b6813f02ba 0x214c37e811108ea) (w 0xe1c2da86f50f96 0x1b260b386c88b6b 0x1bb40c881170435 0xf041e18a0f0dc6))) (q (q (w 0xa343d9879500fe 0x1f647e689270c26 0x1f543e687d10f7e 0xeb415d85f90222) (w 0x2b1c2f885f704c2 0x2fbc252813f0222 0x11d42b6815d21a6 0x10cc6718cea8437)) (q (w 0x1dfc41f84a100e2 0x168410d87c1058e 0x12943388ac70be2 0x44423a856d17de) (w 0x19b42da83870dfa 0x338c34f421b8d92 0x17dc2d084330756 0x19c42b68ac70be2)))))) (q (q (q (q (q (w 0xaee04b866d08ea 0x210447b91511001 0x1b264fc8cfc8b43 0x2400382bb0435) (w 0xaee29e85208437 0x1bd63ed8079107d 0x23cc48d880b11fd 0x1cde50a87f68dfb)) (q (w 0x1f0e40181b71085 0x1dfa3eac02f1565 0x205623a8bef0b3a 0x4423ddc2c90f75) (w 0x18543dd82b91f06 0x206e2c1876314e2 0xee42fc81ab0f65 0xb5434f869b0b0e))) (q (q (w 0x25fc650851519ae 0x231625284cd13d2 0x206c2e186710ea5 0x3a6440a90291dee) (w 0x17341c384df0cce 0x137c462867320fa 0xe1c252866d2052 0x30044c745cd902a)) (q (w 0x3e1a3a9c37f0a86 0x19cc10d45cd8b9a 0x11d42ce45cd8b9a 0x5a4771459d8b9a) (w 0x319a2e6c5f703fe 0x11d485185cd0d8e 0x345c0fd45cd8b3a 0x35aa2cec59d08ea)))) (q (q (q (w 0x19c456346c783fe 0x167433684750bee 0x286c77b8b388b3b 0x1c442108111118a) (w 0x2b4452b85f92052 0x1904252877f0cde 0x15b45d8805f00b2 0x2c04563856909ce)) (q (w 0x6641c3820d09be 0x19b42ce84770b9a 0x3d40788b2c841b 0x16760fd86c689bf) (w 0x173600380a32181 0x8dc13582db055d 0x214c0d8876e8c83 0x20560948de08d8f))) (q (q (w 0x2d1a3b7cd690edd 0x170c859481b8416 0x249e4ee898e918b 0x2360a7808d0341) (w 0x3a0c3dc827319f1 0x2360ea808c829f 0x40b45ae8ea50f09 0x2944274959981a)) (q (w 0x3dda4c3c1a5144a 0x26046ca49dd83ba 0x1fdc4a189049303 0x31543884a57912e) (w 0x2a7e05187889527 0x23322c5c1e30b15 0x1d3427747c38f86 0xd4c074874d8f3a))))) (q (q (q (q (w 0x1da438a811318aa 0x39fa559c75f140a 0x2b946f98a67018e 0x333413d82e515a6) (w 0x2b6c2f8847b08ea 0x19bc332905f0bfa 0x299a583c5930eb6 0x9ec17284090936)) (q (w 0x2b6c2f8847b199a 0x19bc332905f0bfa 0x1ec8a0427b8b26 0x2c7418388e9094a) (w 0x42bc42087dd164e 0x9ec58381df03ce 0x15c48885930eb6 0x253c53888e284f7))) (q (q (w 0x4340ca86dd0dbe 0xc1c40084a506ea 0x15c1c388a11222 0x1994759851f1556) (w 0x238e337827b123a 0x1e543718c870325 0x12f42f885f90c1e 0x15143c58c0a960f)) (q (w 0x365c6078a430a92 0x11a423a88e91b52 0x243c46c84bd160e 0x2bd44f04b0780ae) (w 0x12cc47484751ad6 0x200257ac593094a 0x2c1c3ee8af5065a 0x9ec82f891d1d66)))) (q (q (q (w 0x2a44556866500ae 0x164c28f8aab0cde 0xfc283813a865b 0x141e2d18800807f) (w 0x168e052809f0ed5 0x68c0ed84750161 0x57c006800919ee 0xc740af80f30352)) (q (w 0x325a57ac387049e 0x353257acaf5078e 0x2cb40584b0783be 0x2400680f30352) (w 0xe1c1998e03049e 0xe9c06a81db075a 0x4a079c91115ea 0x3cc2018b110622))) (q (q (w 0x2c1c48180d503b6 0x244457a83ad074e 0x11a42b640139112 0x1a3416580d59e3e) (w 0x4c48e87dd1d96 0x4e47481671112 0xe1c6a68fdf0345 0x9846b140f382ce)) (q (w 0xf7470380130012 0x3cc0ed838702ce 0x44fa009c16718ce 0x8848a240f384c2) (w 0x1b744eb835715eb 0x23a402b8fc6960f 0x2874586c10d165a 0x2c3e08683530e26))))))) (q (q (q (q (q (q (w 0xdd44908b071619 0x3ec400810d161e 0xe1c450888901ee 0x2c1e009884105fe) (w 0x24e40458c6711d1 0xae41c38c5b04c2 0x43420281ab0806 0x4c42088a11112)) (q (w 0x2c1c18e83331796 0x2482583c801070e 0x45144904b0d86ea 0xd4c1ab83750442) (w 0x43464286dd13ae 0x2004587c3871142 0x4c42082ff1112 0x2c1c0ae8823027e))) (q (q (w 0x32141ba8a088027 0x24844008a09821a 0xb14191850e960f 0x26441ab8355057e) (w 0x275c487886b14ca 0x1d32287c1950dba 0x43745aa80e90a0a 0xdd4124866f11ee)) (q (w 0x88448c86631242 0x1b744a789ff0a1e 0xe1c450810d032a 0x289a074c801072a) (w 0x3a4420801302ce 0x2e4c2ad40e99112 0x3a448e42498b0e 0x17e43258f0a81d3)))) (q (q (q (w 0x3a602b80e88a1f 0x69463381db0d19 0x3a4444807102ce 0x10ec59886749623) (w 0x2b44064841f087a 0xf345138b5908e2 0x1f7447483871222 0x2c4442080790116)) (q (w 0x4c44480e900e2 0x79c2c44013999a 0x2c465b3869e81d3 0x2104165810d0d75) (w 0x22840f381df0fba 0x35bc15146bb870e 0x24841658e1d162f 0x390c5308674963b))) (q (q (w 0x247413d85fd1342 0x290c8128469163a 0x1da43af864b141e 0x15341ba858312c6) (w 0x1f747f7868d1002 0x12441c388a103b6 0x66449080571112 0x3f8c2fa4a618026)) (q (w 0x290c8128469163a 0x160c3b4875f141e 0x3fbc3ee89210a9a 0x2aca58ec4910d1a) (w 0x281447b8c550a0a 0x258c48c875f0cde 0x15c2598dc51d1a 0x19d2559c3750a9a))))) (q (q (q (q (w 0x9ec4d08df30b62 0x2c74559891d05ea 0x417c5308aeb1002 0x222402b81991242) (w 0x298600983871142 0x24742528bcf1fdd 0x24842a6896b0b06 0x26b449981990ebe)) (q (w 0xe1c450810d0372 0x2104400808b0922 0x26b6444801314c2 0x94c2df843f1c21) (w 0x102433a846304b6 0x42a478285e905de 0x2d3c28983db0ad2 0x1a7c571869b09c6))) (q (q (w 0x16245ba88750b0e 0x84c1dd89e51862 0x244412dc3870332 0x4c4d689030922) (w 0x117467a8b0e887f 0x228448788d90d76 0x1bfc0a287dd070e 0x77c420900b0dbe)) (q (w 0x1a340f2882300ae 0x2a02231c49103ce 0x402c36f86ff020e 0x150c01f90dc820f) (w 0x198c029892108d6 0x24645488a9900ce 0x88410f829d0696 0x1b6c086814510d6)))) (q (q (q (w 0x402c36e89ff0d9e 0xaf41618301060a 0x23644878057020e 0x24842259144807f) (w 0x1e0c10a803f2226 0xb0c15e86b50ee6 0x21ac5878301020e 0xe1c450890f11b2)) (q (w 0x402c36e8777028a 0x2104411846300ae 0x77c0f287dd0d1a 0x240c400843f03ce) (w 0x22dc4448491135a 0x16e4563403f8026 0x2d844f080ad1ad6 0x2b623a84cb17ee))) (q (q (w 0x35ac5ca8aed1619 0x1174152826119ea 0x1bfc48788d90596 0x15c03c81950dbe) (w 0x25b45c24107821a 0x164c2dc892112fa 0x240c02b8ac715da 0xa765809092843f)) (q (w 0x41c48e80ad043e 0x1e40ca89330ebe 0x22844448187021a 0x15c00988b7070e) (w 0x2b605c803f11d2 0x29c3b581610ad9 0x164c2dc8ab115a2 0x4c23a829d158e)))))) (q (q (q (q (q (w 0x210405cc03f11d2 0x31cc0c840ad815a 0x2e1215ec057020f 0x87c56384cd0b72) (w 0xaf4499875f053a 0x1f7405c8841021a 0x4c1c388a1015a 0x4e400803f11d2)) (q (w 0x3e1c5d884752105 0x160c74684a511d2 0x263c01fc7251396 0x232c1bf81d11112) (w 0x420a056c54d0026 0x2b8a05cc4751f0e 0x2b448e85fd1872 0x20040e8837f0a9a))) (q (q (w 0x2b92056c0131196 0xfdc15c85fd09aa 0x4c46581d11222 0xaf633388a0843f) (w 0x4c465821f06de 0xa1435a86ea843f 0x228410688e91fb6 0x30ac79e837b06ee)) (q (w 0x252410f891d131e 0x243c435857f0ed2 0x4c46581d11112 0x2aa210fc199072a) (w 0x20042bc821f1cda 0x2e210fc0ad1242 0x21fa161c8e9099e 0x139c5558c550226)))) (q (q (q (w 0x2bd488788411576 0x232c1b781d11112 0xb0c1a5c9210026 0x199c45081991976) (w 0xb0e40080ad1242 0x2104411813f1909 0xdde4978ed50ada 0x12142a3854b0e15)) (q (w 0x243c46c8b131d1a 0x222400988cb03a2 0x23a423a837686f7 0x24cc53889cb06f6) (w 0x30ac38e87230e4a 0x199c45082c3123a 0x248410f8199072a 0x20040e88889015a))) (q (q (w 0x13a056c0131196 0x13e0e8837f0a9a 0x13c49083770331 0xdbc53f871d1266) (w 0x222400988cb03a2 0x88421c8918843f 0x1c452a82a511ee 0x12945c289e10842)) (q (w 0x1c744ae8a05043e 0x11d4450836f14fe 0x20040e888e9041a 0x232c05687dd058e) (w 0x66210fc8890026 0x12d402789210696 0xaf444480131196 0x1f7425a804f1242))))) (q (q (q (q (w 0x87c44480131196 0x37da027c801015a 0x199c45089e10442 0x257416386631232) (w 0x4c4658a7f0e3a 0x1612056c7dd1112 0x13c48184cb0a6a 0x3bac54682f6843f)) (q (w 0x1a0461685c10c02 0x253c0568921043e 0x7344448a7f0e42 0x4c46588010fba) (w 0x2b602789030996 0xdbc10fc20d1141 0x232c40080ad057b 0xaf446540ad8026))) (q (q (w 0x1c42dc84a2857b 0x17c41308ac70546 0x11d450d85f90bea 0x1c74391895d14e2) (w 0x2b448e82bd14fe 0x1f740e68889058e 0x2b600988cb1002 0x17d42fc8a1b1fc5)) (q (w 0xa8c24a826108d2 0x1c8c4ae8a4314e2 0x232c1638a7f0e3a 0x248215ec8890026) (w 0xdbc1bf88a10cce 0x23a434682bd0587 0x1f740e68889015a 0x2b600988cb1002)))) (q (q (q (w 0x4c46582c31001 0x210405080b8857b 0x2784450807101ae 0x2b425282c7041a) (w 0x222400988cb1002 0x141420a434b8fba 0x1c5c08985230d02 0x19bc49088f70a86)) (q (w 0x86411089190cc6 0x1c74502890f11b2 0x73453f8721129e 0x1f7444480131196) (w 0x109c8a585f68433 0x19c45568aef1232 0xa9413082191142 0x1a3425584b10546))) (q (q (w 0x290c1a588e91d96 0xaf453f871d12ba 0x1f7416381cd015a 0x200400988cb1112) (w 0x150c2fe8c2c815b 0xd243338921155a 0x137440080131196 0x8660278903015a)) (q (w 0x228488182671081 0xfdc38e89330432 0x240c40080131196 0x86644480ad009e) (w 0x86447480910171 0x240c05684dd00ae 0xae45724091809e 0x13c48184dd0122))))))))) (q (q (q (q (q (q (q (q (w 0x121c47b4091815a 0x1c7449990e71f8e 0x2224048891d131e 0x4c465880100ae) (w 0x28fc634876a8433 0x1bbc0d142bd9ad2 0x156488c434b82c2 0x69c01480d11c4a)) (q (w 0xd2c085876b1702 0x7746b482bd0f42 0x2b448882191082 0x240c00988cb1112) (w 0x35c420410b809e 0x27844508bd100e2 0x23a4266820d08ea 0x24448e82c90216))) (q (q (w 0x200402789031112 0xb0c05680131196 0x4e00988cb1002 0x13e213853d0a49) (w 0x243c46c85730e15 0x12046298ec48123 0x42e1098a5a815b 0x296a0c2c78b0309)) (q (w 0x38643b5406d80da 0x4c685815f0b46 0x232c1c38a7a8433 0x8661dc821900da) (w 0x2b3415ec5bb158d 0x4c10c8b5d144a 0x35045668a328433 0xe1c688866f0b76)))) (q (q (q (w 0x27c13b8b5d000e 0xb0c08588ca8587 0x1b41dc8013068a 0xb0e0b38d0a80db) (w 0x1b61dc801300da 0x2482161c2c30025 0x66447483459566 0xadc5828d3315a2)) (q (w 0xe1c45080131002 0x77c481891d0586 0xee410c806d1196 0x15b42348d968587) (w 0x15ac27c88f71cda 0x2ac2d1819b11d2 0x15c00982c300e2 0x232c48e81df1206))) (q (q (w 0xd12161c21900da 0xaa447484032246 0x228400989110156 0x6641a2434b870e) (w 0x240c1bbc801068b 0x3241dd84e486f7 0x22841bd88e913c2 0x9b413a834b070e)) (q (w 0x76c0ef89030586 0x200403688cb0432 0x1b600983b9123a 0x5e00b83970e11) (w 0x29f425185ef10f9 0x387c21e823b0e96 0xcbc00b42198152 0x4ec09e83530092))))) (q (q (q (q (w 0x1b4c38a835d17fa 0x47c02b88d90dc6 0x22da00bc8411142 0x20245aa42c39a16) (w 0xdd42a180170f5a 0xee41c388a11522 0x142c2e586ac802f 0x1e641e083c3129e)) (q (w 0x2f434b88230e42 0x42c1ca82751a02 0x200400b88cb06fe 0x21ac2d286631242) (w 0x15c48e8013121e 0xdb47c4401780da 0x3e944508795042e 0x17143ee8ec90c22))) (q (q (w 0x23a435688710486 0x17e423a83c10786 0x4fc5ac882305fe 0x26fc70b86970572) (w 0x3af46858d01075e 0x21ac085839504ea 0x37941dc8911121e 0x29bc570432f8026)) (q (w 0x208a1a5c38704ea 0x6641ce8399160e 0x22841a588b70426 0xee419788cb070e) (w 0x24640368841123a 0x1b60098017158e 0x1a82197c4830dd1 0xae44de435d8bda)))) (q (q (q (w 0x21547b688cb00e2 0x316c1dc8123070e 0x4244888d0b181a 0x48e0098273001a) (w 0x2472139c3f51195 0xbc3c2437b85ce 0x3c46064397806a 0x4c1cb876b1aaa)) (q (w 0x53c0918840882b 0x105400983971222 0x2b3415e87848247 0x4c20a812300b2) (w 0xdd41aa412380ae 0xaf639686f2829f 0x15aa1a2c3451205 0x10e607a841581e2))) (q (q (w 0x2acc48181df04b5 0xfcc5d688cb1082 0x1c74109806d1046 0x244438989ed143a) (w 0x48c45b810900ae 0x10f647483750c16 0x91c27782bd0451 0x4ec09e852301fe)) (q (w 0x23dc33a85430b4a 0x2d743b580150256 0x28743ab81911082 0x424009829b0da2) (w 0xb4207fc2171242 0x96c0ef80b50a5e 0x3fc39283f31196 0x84c03683a11046)))))) (q (q (q (q (q (w 0x48c45b80571222 0xd241a288010c16 0xd4c18283550872 0xdd408488e9087a) (w 0x48c45b89211002 0xae4172827281ff 0x91e2a18a448453 0x4492139c2751749)) (q (w 0x6641c3801304ea 0xf445c842bd87fa 0x38cc2fc8afe868b 0x248415c8919123a) (w 0x1c8c5388ae30332 0x2d44465834307ea 0xee40d582b907fa 0x308c450443982ea))) (q (q (w 0x3acc3b98371042a 0xfd40cc8c491242 0x24cc3bb871d07e6 0x5b480580f10dba) (w 0x21ac038819b1082 0x208c1dc81ab121e 0x10f648c88b702ea 0xc2c11b80d90ed5)) (q (w 0xfcc1d283711142 0x16ac3be89490d7a 0xb3c1698773042a 0x4c487886b1892) (w 0x119443a430b842e 0x1cc406984ff0aae 0x2b443b888e91d96 0x111c10a84a50906)))) (q (q (q (w 0x16ac71986150842 0x1c8c4988a7114ba 0x3acc18583f50e3a 0x98410b81991242) (w 0x247421e82b3056a 0xd0c19a88cb15c6 0x243c46c832107b6 0xee409f81ab1222)) (q (w 0x1bc1fd8919116e 0x2b1c6f28acd17b6 0xc2e21c81750026 0x204857832d1205) (w 0x10ac47b86b10a66 0x2b443b888e9084e 0x29742d58421042a 0x246448888d910d6))) (q (q (w 0x1df43718a208687 0x3c407c88410686 0x8bc3b580d902c2 0xad44908eb3042e) (w 0xe1c1fe82bd1142 0x22dc4118db507ce 0x4c5638de5159a 0x37ca078c91d02ea)) (q (w 0xf9c0788e7f07fa 0x2b1c6f2830b1b6a 0x3bca078c1750026 0xaa46f08ae51d7e) (w 0x2b342fe8adb0336 0x8bc07886a0845f 0x8be56380130bfa 0x17f411781750d41))))) (q (q (q (q (w 0x8a6114801282eb 0x175420481750ad5 0x37cc8048db50936 0x4c57185151922) (w 0x8be48890ed083e 0x82415ec21307cd 0x379414581c68617 0x8bc1858a671b6a)) (q (w 0x37cc5728cb31922 0x6644c985fd0026 0xb846488db4838f 0xe5400981c705b6) (w 0x1b48568afe8617 0xd0e465830b123a 0x77447b82270b41 0x16241dd8b4f1002))) (q (q (w 0xd0c25989030b0a 0x4c4888f7311d2 0x2484465830b123a 0xd0a1d2c3950332) (w 0xbf46da83a5094a 0x1a821a1c2b90616 0xd0e1a1828f0526 0x12f47d9806d07e9)) (q (w 0x84c5a843a5923a 0xae448183a507f7 0xb7c3ee820b1196 0x220a1d2c3950026) (w 0xe540cc83a507f6 0xd0c16f820b0616 0x79458843438026 0xb7416b8db507b6)))) (q (q (q (w 0x3c6c4b143a58026 0x192c32d8921226e 0xf6c1c388a10d3e 0x12f416e82d71b6a) (w 0xfa46d9830b123a 0xfee48180130686 0x1a7c22c865d1f7d 0xff61ed89110776)) (q (w 0x21043c58fbb1411 0x96c1ff81df166a 0x248408983fd1d96 0x24442d286631522) (w 0xb8c185891d072a 0x20041ed83871142 0x4c16e82d71b6a 0xd0c1fd83a51046))) (q (q (w 0x192c1ba8d56874b 0x1a7c49081d71d66 0x24741ca81d78332 0xae4185891d1d96) (w 0xf6c1c388a105c6 0xb7416b8db51002 0xfee1d283430026 0x11e40eb84a50171)) (q (w 0xe941fd8013158e 0x22846da83db1002 0xd0c1c382d705ba 0x24741ca80130572) (w 0x44f406441d78616 0x19d407783751bde 0x4c0cc84751242 0x20044508ac71232))))))) (q (q (q (q (q (q (w 0xe961ca81988687 0x61638e818507e9 0x4fc009839d0585 0xbfc60642c38772) (w 0xb6416f8db487f7 0x39b45b842d98026 0x326a1fec5791002 0x188a11cc2370472)) (q (w 0x2b7c3bf8b85020a 0x11d4009891104f6 0x4c1e68ebc820b 0x4c03880ea87ff) (w 0x19d442d82b481d7 0x160c3b486e301d6 0x15e402b88f71dee 0x3ae0cc84750026))) (q (q (w 0x1294075866f0685 0x12f419680ea8687 0x2d0c3ee80711082 0xffc1a18f7313c2) (w 0x4c23a8105123a 0xffc1bb40eb870e 0x23a41c388a1123a 0xeec11740eb81d6)) (q (w 0x8be127856a820b 0x9d477683c7076e 0xe1c00981051d7a 0x423640eb81d6) (w 0x1ca439c842f0042 0x15d4605870712de 0x160c2c08bc70a8a 0x1c945218a711396)))) (q (q (q (w 0x86259871d0e46 0x164c5c2843101dd 0x23a410684750686 0x208c4908f910042) (w 0x236408582130332 0x3ac4658057121e 0x93c59640ef8a3e 0x19cc1274105841a)) (q (w 0x3bb460683350ad6 0x4c0778ebd04ea 0x268c1b8870e81df 0x85c11c82ff1142) (w 0x3bb41dc82af181a 0x4c02b8ebd04ea 0x24745548921038e 0x3ac465851f01de))) (q (q (w 0x11d46cb88e881df 0x2c0c53b807108d2 0x2462196c01300ae 0x83433888e908c2) (w 0x236419483711142 0x41aa194c057121e 0x1c944e583439d1a 0xc8419484e71f22)) (q (w 0x71c48e832d07ce 0x232c08588f700ae 0x3bdc490821301d6 0xcb62bc80ef0332) (w 0x3e421a1c0570685 0x139c1a187691292 0x42c0e3891d0652 0xfca0e3c1991242))))) (q (q (q (q (w 0x24740e38379007e 0x248477b832d1966 0x15e402b810b0332 0x3bc47b80eb1196) (w 0xc48ab876a807f 0x32a477682af076e 0x4c01f8c2704ea 0x3fbc259837a8063)) (q (w 0xb6201fc4910026 0xbf2075c03107a2 0x3be147820b078e 0x17e45218f81146d) (w 0x232c03887b3030a 0x3bc6da82dd10aa 0xae402b80130c16 0xfc075828f0772))) (q (q (w 0xb841a240eb8062 0xc400980eb123a 0x303419a810481d7 0x385c563874b16b2) (w 0x9d407588e908ea 0x25340c240eb8026 0x24744658de911d2 0x2b846dc87dd0436)) (q (w 0x15c48882d90a3a 0xebc69f80310572 0x21046858b59027e 0x4c13a80eb192e) (w 0x3ea423e80908217 0x23a47f7849513b2 0x3e945a980710fba 0x273c1ab82170f0a)))) (q (q (q (w 0x2ff436e86df13ae 0x42c18788a1023e 0x34fc1ca80570a3e 0xebc17f8b59027e) (w 0x208c13a8c971082 0x4c0758d0b02ba 0x15d422480908217 0x15c4ec8c110f22)) (q (w 0x325c420813f072a 0x342c0ae882304ea 0xc401f801301d6 0x3e9410b85068123) (w 0xae400987dd1b66 0x10ec05484a2830b 0x61445041c788ea 0x2443ee82d9061e))) (q (q (w 0x42c47b81c711d2 0xebc64b8b591082 0x4c13a80eb1a16 0xddc45040918062) (w 0x8a4465891d070e 0xc415c805707ea 0xff42c140eb8122 0xb0c07587251396)) (q (w 0x75c018803f00ae 0x24445b803100ae 0x23a463981d6807f 0xc404888b7007e) (w 0x20ac2c1403180ae 0x24cc4ff875f0a4a 0x8ec7d2403f8dba 0x244433188748123)))))) (q (q (q (q (q (w 0x26ca075c41b082e 0x232c16a8b9715ba 0x1f7476587a703be 0x3fc2a18375133e) (w 0x15c00989111002 0xc448189210a3e 0x21ec1d08fb881ff 0x30d46478c448217)) (q (w 0x79c41187dd028a 0x150c08588cb03ca 0x2004018890300ae 0x21ec12d88ca8217) (w 0x42c4dc813f1002 0x244447480ff1082 0xc44818921116e 0x2c042dc8d0e81ff))) (q (q (w 0x86423a8d170ed6 0x19c400b88a101fe 0x278c00980eb0cc6 0x2d6463340eb923a) (w 0x3fe00980eb0432 0xdc41f98ecb1be1 0x215446582d900e2 0xd141e883cd1a7a)) (q (w 0x228400b827500ae 0x198c49080eb0ce2 0x247407f88e90026 0x4c13a8469154e) (w 0x2a9a085c0eb0ce2 0x1eca0c2c01304ea 0xf3416f88cb1d96 0x28c415c8185068a)))) (q (q (q (w 0x385c51b85bb0bf2 0x5c33880ff0216 0x3ac48e80570026 0x27b449b8352802f) (w 0x232c1b883f70e3a 0xebc15c82e505fe 0x4c13a80571d7a 0x225449088a1068a)) (q (w 0x4c13a86630ce2 0x5a075c01713c6 0x5e07588b70616 0x240a075c74f0a01) (w 0x324a07fc03116ea 0xb543d981990bf2 0x247402b88cb00da 0x434471911c8217))) (q (q (w 0x77c420880100f6 0xc448180570216 0x42e3ee88e9002e 0x1eca0c2c3cd0695) (w 0x614465806d05aa 0x3fc08589bf0bf2 0x131426c891d0fba 0x15c00984a509ae)) (q (w 0x5c56380311206 0x2edc05c40ff8832 0x1f7416a87b31d96 0x5c56380570026) (w 0x2bec09f83fa8173 0x21041b7810d10f6 0x1b405c899f1002 0x26fc0c285f91196))))) (q (q (q (q (w 0x2b1c02b80130246 0x240c48e80ff002e 0xc1c33a40b98062 0xd2400b89110332) (w 0x3fc05c80311206 0x10641418e488173 0x240c48880b901ff 0x13c44bf40b98062)) (q (w 0x79c43a8bdb09c6 0x42bc13d85850b0e 0x244400b8ac70cea 0x1a7a085c0311206) (w 0x31c3258c2701e2 0x253c2718ed1019a 0xc1c390858712fe 0xfcc2a78bb909e2))) (q (q (w 0x1b443a8bdb0cea 0x5c563891900ae 0x240c48886770026 0x3c648e88cb0062) (w 0xe44420816702e9 0x137409f84690fba 0x15ac2b488e9094a 0x13c466985ff0b0a)) (q (w 0x1d6c20f86750a9e 0x19dc78d810b01e2 0xc448180571222 0x2e41a48017158e) (w 0x252448680bc81e3 0x109c25284930e92 0x11a42ad88e90b0a 0x385c5558d8b1ad6)))) (q (q (q (w 0x15c488819904ea 0x4c00b8ac71232 0xc448180f11242 0x2ccc20f410b9196) (w 0x24440cc86650f42 0x42c07889210172 0x3fc333859e8173 0x2e410f40f18bfa)) (q (w 0x32cc64882bc81ff 0x2b1c0098d9d0d8a 0x22843338387002e 0x3fc458c40138172) (w 0x13fc400837f0a86 0x244446c886b083e 0x232c00b891900ae 0x129407f88e9070e))) (q (q (w 0x1e843338921155a 0x42e05c88a10ce6 0x1e1c2fc84691899 0x129408584191926) (w 0x246455684270ce6 0x247475980ff11d2 0x228433380170026 0x170c43440138172)) (q (w 0x14d4400891d00da 0x199c2c280f11242 0x240c02b89110026 0x232c00b89190062) (w 0x4e05c88a1070e 0x273200bc1b5224d 0x6040d240319302 0x1b60a5819080af)))))))) (q (q (q (q (q (w 0x154c33587fb10e9 0x392405cc5550a9e 0x13c48a040f18ff6 0x161c0d587e300f6) (w 0x1ef459387f3094a 0x2e4078858509ba 0x32447a98d0c81ff 0x2aec0cd87e71342)) (q (w 0x13c45dc90a9108e 0x19ac56387fb0b0e 0x2e4078841b0832 0x395a078c66f01fe) (w 0x13dc55d40ff8a3e 0x1f9a085c163026a 0xd240858dfd19de 0x279a07fc16701fe))) (q (q (w 0x1ff433282211676 0x1c433987eb0cde 0x59c0d181a90356 0x1fa43f780f10ffe) (w 0xd5a085cd6701fe 0x2cfc62d412396ae 0x17402d812d0297 0x58c00681a50346)) (q (w 0x19cc0a541758216 0x58c006805d00b6 0x52e006814a80b7 0x12dc03e80690929) (w 0x52c23484770fe6 0x1fbc16487f90fca 0x9e43f080f10ffe 0x5d40ec805b1cd6)))) (q (q (q (w 0x1c0b18b7d0f7a 0x16e07f87e90216 0x16c034c66b2089 0x1a540ae87ec80b7) (w 0x1cca07fc66b0026 0x1222085c9330e3a 0x12944a48c3b053e 0x42c0c983070e66)) (q (w 0x1a543f680ff21ae 0x1f8c3f787fb027e 0x2cec335801300b6 0x200c2e1851f1cae) (w 0x1ffc33787fd0cca 0x3194649405b81e2 0x19cc5dc8cef0ada 0x411402d86650cd6))) (q (q (w 0x6ac2c3405b8cd6 0x19f41f6861481ff 0x1c0c25283068217 0x1fa403c82cb0442) (w 0x1fac3fd83cd0696 0x170c335805b070e 0x1ffc401866f0ffa 0x79c2c340f181e2)) (q (w 0x5d602d80b90297 0x1ef407880fd0fc5 0x199402d80b902ea 0x2ddc2b0405b80d2) (w 0x4a034c5fd0506 0x37d43f340b98cd2 0x232078cb6d18d2 0x3a84880408d9a82))))) (q (q (q (w 0x19840094175a062 0x15c437787e68303 0x68c6898175011a 0x1fdc72281530356) (w 0xe2407883e90712 0x6ac1f48d131c8a 0xbbc7fd408d8fee 0x33a4203869f067e)) (q (w 0x3c43f181ab07c2 0x2343f781ab0fee 0x1f9c02a89b681e3 0x15c451f859b02a6) (w 0x2343f780f11d62 0x28fc3f340558356 0x6cc7888d6918d2 0x1563fb81ab00aa))) (q (w 0x3c63ef807b11d5 0xb746688273165d 0xe1c13a8dd882eb 0xf343fa81750806) (w 0x2eb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,557131354289771749364923072537),(5,1026919682631073927),(7,1026919682631073931),(8,1080966727188471920),(9,1982578),(11,10551893411576533925905),(12,14362787926),(15,118210385412143),(16,53337727782236466855428567070469783581),(17,71946493676246668789299004826024402958),(18,100067303481398),(19,927847086958428193),(24,34155991682703462462791694),(30,1515701),(31,710640149700285549333606301718),(32,1116958682647896093),(33,13892198415),(39,103367622153040725921095702),(41,126033247002113479417102347),(42,123159730987032),(43,6936696435076882448523),(45,15101255704),(49,7870367244415686452791706793541649),(51,16616688715103144019930474951534026758),(52,136355616858326),(54,3189124992620875076991142087282901425968005126),(58,15168258187),(59,9150593946049359388705),(70,123149664657432),(72,1040434330005020807),(80,114363102126219),(86,1085481872291905680),(89,1094480824873951402),(90,117659959279767),(91,14430101646),(92,1892466),(93,1026944422649266335),(94,11806758476516061282336),(96,1026926830463213725),(97,63172277740117775260721295),(100,13893181582),(104,515044717463179285298995609736),(106,46546595890025778750242830),(107,2398324453952106733582),(109,708186330525489717430808944659),(110,849263441162063704976221536281),(114,465561775529117575319551556915063255744546),(115,1121502422638174368),(116,123709018349713),(117,123323051687096784127180818),(119,8855288438526643150992),(120,9150512881256066441231),(121,51683349887643250088656913),(126,123709555220639),(127,15101263905),(128,11437373171306787553299),(129,14362001441),(130,1089984921358196890),(131,1288143295029174294),(133,7627097171416228316218063256559649),(136,1425454),(145,93698650868113931151654934),(152,1117019163707097185),(153,19647110820264355939172366),(154,8929066404873044705419),(155,15200959386078618779680),(165,123709555220625),(167,11437526291493953937430),(172,8264983604474263158880),(184,460550267830307604527801688089),(186,106115422871724),(187,123708548309149),(188,102816082141259),(190,1085494517749522601),(192,2039922),(193,36572404367797585294180384),(198,1085492868750647441),(199,111232981829703800906448928),(204,2039994),(206,9150593984536695742522),(217,86871888371745),(227,118211392954503),(228,15101272279),(240,103371643899028217363316815),(252,91819019944070),(253,94018043199622),(254,98416089710726),(255,124804368777350),(256,14905419600110310195234),(257,92918531571846),(258,95117554827398),(259,99515601338502),(262,1695927),(264,8855365002463449587776),(265,16241868957),(266,23757471843),(273,9150666050926625734753),(275,10588976081697312604185),(277,10847144912192706764806),(278,19647258430245742634549270),(279,1089971177462849690),(281,96768768483467),(284,824254950284402785),(286,1035927981531660455),(287,467997858884264306003884032134),(288,1035927981128999046),(291,12618117929805699014681),(292,9187505493130408624273),(293,2271889873847502041422045460684834),(295,1089987120515678387),(298,13892698193),(300,1417387),(301,73148424815405855434817696),(305,132506251952273),(307,132506251944081),(308,1342104577746755594),(311,6899906538516784431238),(313,134702725243055),(321,16175014089),(323,13893066911),(324,8855274878243026100282),(326,463043376060961994285355622414),(328,1026944424528674976),(330,61661120465599488792330378),(331,102816753836205),(332,130302598029450),(334,124258706997422),(342,102816283877533),(344,8782716688776668839248514517295126),(349,12618117935304398225478),(352,122105197422654854925770786),(358,136352395387034),(360,945858186933665938),(380,7932924206644854997131),(381,826974172819597133426425659462),(390,11289920815357093109778),(395,9150427321111833264248),(397,837769598330101906),(398,1089971177462849682),(399,131953878524016),(403,1022573837773095336522956595222),(407,32946918298133546993516578),(412,1482931),(413,846820507706706249576388157522),(416,7969952810479152873606),(419,1080925487582421023),(428,102266997989527),(429,9150449853955188408377),(430,13624639659),(431,842273747042099354),(432,67705712670180088998838368),(448,693282995252667918627511648273),(449,126456320385126),(450,4464630027627306311705),(451,1581239),(453,911198830801286066893874798640),(454,136352328261814),(457,102815075917981),(459,102816082485383),(461,279794096099992167325771186190),(466,2039867),(477,1982669),(482,247606446115881701997610811420),(484,13758849199),(494,8929066404871970963595),(495,188030850195478),(498,14508844000472858901004305),(503,16174751925),(508,16712081601),(512,11437274089914821189654),(521,155185875094005305429377127046687840534551),(522,14094098579),(526,1117025213840203945),(534,8264843959344669401113),(537,8744783628215493673102),(539,8560329705973458714759),(545,12550660171),(550,297137347494756763937762803746),(551,14430060714),(553,931005871429744064899861381174),(554,106115422953653),(556,125358889885900),(558,11142342353119804121105),(560,279805582297415733729571758112),(566,181424519471114),(567,8412728726839155613899),(568,113813211979918),(572,124258706907275),(575,36574175493948582075613232),(580,130568453148416927244681254),(581,26297162157928485549760526),(583,1080969473349263407),(589,132503567720617),(592,68311761801783068609339406),(596,123314603015258981840576578),(599,968370137890807943),(608,1085492868750647503),(609,8265082711157211136016),(611,16712081486),(612,133604220297363),(618,9187564045975227605137),(623,13892771987),(629,133603548848192),(630,2332724718724998253256490438705158),(646,36574175471421784959795225),(647,106115422396525),(648,105562780213279),(651,34155069282443883503075345),(654,8892357563211104788655),(662,34155991763778151360233489),(664,109413622014098),(680,1121521666105204940),(685,1121521666642092236),(686,1117015867454570701),(687,136354476007638),(689,7626485626920758319577906935300162),(690,136354476007629),(695,299615645461887276137289482254),(699,596756014607177867081553363110),(701,1657388991886721104),(709,1026944424528289937),(711,16443662490),(713,1859799),(714,92919940833326),(718,113809252499590),(719,9150670557827942711496),(729,1020135437826175645975857856537),(730,7896138809285666750528),(734,1117025214175510701),(739,123708951240849),(742,8486434621845811880075),(743,74960522106099007418187936),(744,15054083459546891345990),(747,1116979573369020446),(748,1094476972153380953),(749,1121528814205796521),(750,8892393607402762928297),(751,103916399476769),(752,1117024664621465800),(753,1026944422649266333),(754,1117020816129196200),(755,1117024664621220008),(765,4021809089018348453932),(770,931005871429888218022766116918),(771,102816082509971),(774,129754922918058),(779,74055119180115725589389457),(782,8412584595705812050080),(788,16309199055),(791,1117025764669948121),(792,57124143269719434202447886),(800,8892172917275381571719),(808,36574175471421784959868953),(815,1117027414004367540),(833,279805581928444819058503049233),(834,255044967790932804961032200217),(835,11806208971939439173661),(836,62266321312731443424788495),(837,1121528812930728141),(840,132506654875817),(849,36573216069562928042557465),(851,14351864145614343323654),(852,8486466158039661658246),(853,14647012050793696149510),(854,14315123789751604543522),(855,1094480272164970560),(856,14942159955973048975366),(857,15089733908562725388294),(858,15089887040847405711394),(859,31435871731116696058249230),(860,1035951066442899487),(863,1035951070201561121),(864,56523997470041351514079371),(865,3481873),(866,132506319282351),(867,58034195383254618657267743),(868,12013895848),(869,8301976199303757439023),(870,1085495067438227601),(871,3449113),(872,3514649),(873,3547417),(874,1292558934397468686),(875,3416349),(876,824246703410593939),(880,932350687727312960),(881,3547423),(882,1008911879312097313),(883,26576044090),(885,27381350458),(886,11142342363015744405542),(888,3186983),(890,8855148803294063091727),(891,711654509541597217),(892,3186987),(893,102815478431790),(894,871584749544235018415329902624),(895,3481903),(898,3186995),(899,14315123807345938333762),(900,282270278373146871828672757766),(902,1589801458478759958),(904,14362820694),(906,3547447),(907,13872496542762075086873),(908,932341341543014539),(909,80273610948675),(915,16309035189),(917,1116971876250738704),(919,14647165200672710262850),(920,14942313105852063088706),(922,3252579),(923,4543559366863436102777115330863136),(926,9150454355355659141277),(927,9150427318912206028920),(928,1008911880251736097),(930,1121521666641600657),(931,3514703),(933,1040445325121503367),(934,4317051569790614134802),(936,819754099772031030),(937,299615645498780756036223762457),(939,3514711),(941,16175087821),(942,711649014735487006),(946,34156139369260889183739936),(947,1035908187906162790),(950,1080944184179867760),(951,48362899551842422576168988),(954,1116998822540869789),(955,3449191),(956,1400676665629884454),(959,132506453680335),(960,115461406023859),(962,102816082608270),(963,133055269994698),(964,1116972981198831736),(967,927808048926761015),(971,3383667),(973,1094507215703343273),(974,222109201236019),(975,117659959279639),(976,16242098381),(978,1026919683100868776),(980,58336611359628461123166238),(983,12323911273100780077126),(984,11806208973589243494429),(985,34156139261156903793066016),(986,8855365002462174257199),(987,1035945575999725773),(988,8412557569709665673355),(989,279805884528870633537433624608),(993,1116998271308333089),(994,34156139369260888915304480),(1002,114363102060679),(1003,11806461178465904492561),(1018,133603616317615),(1027,8965959889170763694214),(1029,12987052816778589241376),(1034,6863013039924072079495),(1035,102266796138550),(1037,1080969475833340048),(1038,6641602578040792817697),(1044,255041945144283810672975011862),(1053,1121528809910419486),(1058,133606502006965),(1059,1026932878649581715),(1061,819735405792378934),(1063,837749804301860922),(1065,864771402066083904),(1066,102816082632846),(1068,927821796849270862),(1070,1876156),(1072,1008886590141939808),(1074,106114483200145),(1078,279798327561762288056119066655),(1080,34156139256653302219358225),(1082,1117025763797401800),(1088,16308740243),(1089,74962330121226302499750032),(1090,1103488024195801248),(1091,36574286156395326617550880),(1093,16175087789),(1098,1085494515534741673),(1109,8486213898727913283599),(1112,1080987069696835665),(1122,299615645461855742692017045521),(1144,8855306452925152493712),(1150,1008905284121591904),(1156,13893156879),(1169,13960339527),(1170,102815679758382),(1171,279803768576604373966018437152),(1172,12322934001327489499206),(1173,34155733468823776454246414),(1174,123709555220637),(1175,13557522591),(1176,3383655),(1177,3383583),(1178,2629919),(1180,14508844018487257410486286),(1181,31435871654537908059422734),(1182,9150621011627119288416),(1183,1117019166458298457),(1184,8486047271590759768153),(1185,4464580488031405129753),(1186,1117024664016519257),(1187,132506453745868),(1188,3547457),(1189,2941215),(1191,3449209),(1192,3088705),(1193,299616552525263421529146122272),(1194,16174940329),(1195,36574286196933771584536624),(1196,6899906538517589909658),(1197,16309199036),(1198,3383599),(1199,36574286124867380446691360),(1200,299615645461932312132623532057),(1201,36574286124865180886564896),(1202,9150688548583931904157),(1203,113643491678320666228826199),(1204,2892063),(1205,279803768576604364068803043350),(1207,6774572421017909044438524787998786),(1208,113810125013131),(1209,36573843430029008950460454),(1210,8855473062466563088465),(1211,8855148803293056737310),(1212,102816283967647),(1213,3481959),(1214,123159664599129),(1215,1720527),(1217,1026937277300465809),(1218,11142297321521979711530),(1219,56221507693169416856551482),(1220,134706483790026),(1221,3023151),(1222,932325396946477086),(1223,11806425149669892284448),(1224,14206428078128464511811598),(1225,136355684163789),(1226,8855301932278463569979),(1227,12987016787981636935697),(1228,1008911880251637793),(1229,1094477525801844870),(1230,1013423728900579470),(1231,1013406134097330321),(1232,132506319274158),(1233,11437526296992653131814),(1234,34156139369264188121284678),(1235,106115422896285),(1236,129754184671371),(1237,14508844018487257410519054),(1239,837771247731761298),(1240,708159734120668307826235670559),(1242,16175136976),(1244,125359426371738),(1245,16175087818),(1246,19647258394216945615552526),(1247,129757540212911),(1248,102816283861146),(1249,932341340871843987),(1250,8296213649545309759541139105619982),(1251,1072087206259336866963938205728),(1252,851267201528234014),(1253,3514721),(1255,3481935),(1256,100949475365906288218857486),(1257,132506252288160),(1258,2744623),(1259,3449143),(1261,13577312604387052888081),(1262,1013406134097363089),(1263,86322065752122),(1264,13960339598),(1267,34154552733070276633559054),(1268,1026944424327389391),(1269,8301989711202151415872),(1270,3383607),(1271,1445722008624758840),(1272,2629943),(1273,19647073926779507122053142),(1274,2810167),(1275,195611453197918226425913270294),(1276,229),(1277,119311240405195),(1278,1013429227398774944),(1279,3449175),(1280,1292580927314640918),(1281,26599578080260235488083990),(1282,3383639),(1283,3088727),(1284,36572035410387666330664985),(1285,151046518514938761147261861910),(1286,1292563332980850710),(1287,3547439),(1288,26599578134329822517215302),(1289,604148894904734397926891446304),(1290,299615645461891771488432029721),(1291,1000285777286429109445917474850),(1292,9150593984536427307062),(1293,13577312604387119996975),(1294,3514655),(1295,9150593972441799458873),(1297,932341891634380959),(1299,106115422896282),(1300,1116979574979878942),(1301,131953879081072),(1302,102815008735374),(1303,7084265876919165763648),(1304,102816149790886),(1306,842269348257251467),(1307,129755929600175),(1308,932341340804694166),(1309,133606502359210),(1310,19647258394225192422604814),(1311,118208238706835),(1312,100616052662419),(1313,3383631),(1315,10588822942266880737311),(1316,2941271),(1317,2744607),(1318,1062955627549466784),(1319,842273747377438855),(1320,132504104575136),(1321,26599578080260235488075790),(1322,12618009843414642122777),(1323,74961665777164343940145190),(1324,8486340029205837258813),(1326,13208413754460270542886),(1327,19647110820264355939139598),(1329,842269899086766219),(1330,14508844000472858901004302),(1331,9150670557827942449320),(1332,39881505303169422041218592422609936416),(1333,8486340030308973068315),(1334,7084207325725359808569),(1335,106115422920874),(1336,3481969),(1337,7822140150614940926092),(1338,34156139337730741036646417),(1340,19647258394216945615585294),(1345,1035929631336022183),(1346,1026938926702100680),(1347,103366643761203),(1348,103366642786347),(1349,968387732895285383),(1351,132506252337312),(1353,103371053621237204633706521),(1354,869297543829495962),(1355,16624574905800796888285198),(1356,2028404386284037923462673126735878),(1357,62264144290641435446140966),(1358,122406174417886809864421391),(1359,74961038556363733322481784),(1360,13872496542762679066649),(1361,1117015859333111863),(1362,8053899350),(1367,19647258394225192691040270),(1370,123158187483167),(1371,8486322025257252348046),(1372,136343804387383),(1373,14094393503),(1374,1094477525197996179),(1375,113257751429198),(1376,16175087823),(1377,87421509361679),(1378,13208332681418425950255),(1379,16242229475),(1380,932333094467453063),(1381,1998957),(1382,15167873163),(1383,15167996013),(1384,13893157006),(1385,72846488503903778604712080),(1386,15167774859),(1387,851283145722814619),(1388,13872496541113814548536),(1389,16175087786),(1390,958573),(1391,932356185352691847),(1392,8929070911221921120426),(1393,1999089),(1394,16174940336),(1395,9150449851754554531870),(1396,16710811702),(1397,6862972516324592582815),(1398,2040035),(1399,1859767),(1400,1089973926376087722),(1401,118211057508499),(1403,1117027414004408500),(1404,160950341060676716899353174038),(1405,19647258430258388293386262),(1406,14094393491),(1407,1933493),(1408,15168299147),(1409,103915594293390),(1410,96218677321870),(1412,14430060743),(1413,34156139261164601313984526),(1417,111225344855148633803726895),(1418,1103514963975757970),(1419,11142743207571903340558),(1420,15200662100674456518688),(1421,1540205),(1423,1085497268072161425),(1425,1855617744771940408),(1426,1013416029702013078),(1428,133055269953741),(1429,720663361620656174),(1430,14094557338),(1431,16376144059),(1432,16711852220),(1435,1080943079768596527),(1437,136352327213111),(1438,8855473096552094556231),(1439,133605092835482),(1440,1040449725315760270),(1441,936862535503962271),(1442,87421241942158),(1446,134704738697353),(1447,1026944424662982860),(1448,7084401006900703273116),(1453,31435871654542306642878486),(1454,96218408804491),(1455,932356186829086879),(1457,106115020226720),(1458,614090802156015483349516943504),(1460,9150454358654328406176),(1461,1085492869623087313),(1462,87421711687819),(1463,1117016417008984224),(1465,1094477526070542490),(1466,15101141152),(1467,15839469781),(1468,463043376061025054576750100511),(1469,1035858154019414040),(1471,12987016787981636993041),(1472,87971601817742),(1473,1679514),(1474,13960339654),(1475,12986944727638752886809),(1476,6715263390866586460175),(1477,6715398548333900587023),(1478,26599578134303431016529942),(1479,6973675491067398676618),(1481,123708817023121),(1482,16926990841650492131688462),(1483,36574286084320138514333728),(1484,279794095989347741577211330592),(1485,103366643826847),(1487,12987052816778924843040),(1488,29319698144468883111936022),(1489,71946493708433412669367604883407241247),(1491,106114751733806),(1493,15237537589268316872726),(1495,86871888756769),(1498,15168299213),(1499,15168037003),(1500,14430150810),(1501,29319698112943136233275424),(1502,16926990841650492131721238),(1503,36573216146123571549315086),(1504,29319698112917294823981078),(1505,13577312604388730871887),(1506,1094477526070411403),(1508,819690869933482001),(1509,1089975025887764626),(1510,106115221414045),(1515,1085468127255675049),(1516,15839273117),(1517,1851597),(1518,15101263953),(1519,1532077),(1520,1116992769119412278),(1521,31133049944360135990435854),(1522,123708816728209),(1523,16174653597),(1524,299615645646426784365235789894),(1525,824254949747802247),(1526,100949475365906288218857546),(1528,136351656190009),(1529,106115422896298),(1530,1049444827861950624),(1532,34156139369260888311283782),(1534,10551929453568162258970),(1535,16376094901),(1537,36574286124867380379582496),(1538,13208413754460270772294),(1539,16712097980),(1540,1720525),(1542,102816284008602),(1545,16711639221),(1547,11437373169657520209951),(1548,842273747377578119),(1549,1697892797673570336),(1550,36573843362462369485094944),(1551,16309387477),(1552,8486430102296889712670),(1554,299615645461891771489036132384),(1555,102816149790862),(1557,96718234826095207838384153),(1558,596758433233301074223644999712),(1559,299616552525281456820524163089),(1561,34155069322960886986653713),(1563,15839273147),(1565,34155991687204313848217632),(1566,1261651),(1567,679963),(1569,123158188392481),(1571,1085495068847775956),(1572,123616834470152191827386402),(1574,34156139369251542462447686),(1575,13577817012495402729561),(1576,14295728282),(1579,12550815901),(1580,819708462119526429),(1581,8929066404872709161106),(1582,792729753094414482),(1583,26297162157915291007500302),(1585,12655011418502538395680),(1587,1695898),(1588,968361891486376071),(1589,127243907144476693860114454),(1590,133606166577322),(1591,299608089085196348100224221206),(1592,7626953570371634206016490371997718),(1593,1695771),(1595,102264246001680),(1596,1098983874678390940),(1597,13892698183),(1598,16174981331),(1601,1950143852950315030),(1603,1654811),(1604,824246153520504977),(1605,1121526064889823432),(1607,680011),(1608,1974453),(1609,136355684122836),(1610,12618036865563303231567),(1611,103366643761311),(1612,136355684122841),(1613,1035928528602734689),(1614,72846045642424522569400353),(1616,133053390389264),(1617,123708950970513),(1618,1504253408134668358),(1619,8296332496021207130562548075782162),(1620,12550529163),(1621,95662813470735),(1623,1121502422235340957),(1624,124807254859944),(1625,1974460),(1626,1540347076943732806),(1627,279803768244540444497489870862),(1628,1302667),(1629,1532043),(1630,9150666047630171045977),(1631,106115422830746),(1632,134706483789994),(1633,132506252419232),(1634,136355885252787),(1635,1504313881341321230),(1637,932345188155047969),(1638,16174817467),(1639,1860102650487038022),(1640,869297544500707496),(1641,1085492869623111840),(1642,869290946491195534),(1644,1117025213773193430),(1645,909829390988296291),(1646,15906521259),(1648,16376144045),(1649,16443416783),(1650,8892195431967533416464),(1651,13577713458841031147568),(1652,106115221397649),(1654,10551929453568162258958),(1655,14429937811),(1656,1008893188418838559),(1658,247607957310063223079140941863),(1659,115462278439071),(1661,102816485294234),(1663,136355885244596),(1664,12550750365),(1665,15839223965),(1666,792729753027223687),(1667,117659958239255),(1668,1085463728873529489),(1670,8892357563210836279438),(1672,8486322025257252274310),(1673,123154966519841),(1674,896312544523829383),(1675,1654931),(1676,1085463728604979342),(1677,1013397337870123150),(1678,8486322025807343861928),(1679,1116994966531817529),(1680,927767363842146319),(1681,8486322025807343886504),(1683,1117027412326662344),(1684,927828394523099279),(1685,29319698112943136232964110),(1686,6752296548333794738314),(1687,819708464468508697),(1690,8597218666330316988586),(1691,127243907148985244444270679),(1692,7637771781922016583734),(1693,869295894964723857),(1694,1040428282691272873),(1695,103366643761299),(1696,117659959222411),(1697,13245271208861257801798),(1698,1008893188419747873),(1699,1103514961828012178),(1700,9150666030035837517881),(1701,1035883995226955799),(1703,7896075758342134489233),(1704,8265082710607321956496),(1705,67707778714526292569571424),(1706,98416425255046),(1708,5030631862445970944704149973303328),(1709,100949106403997718168330257),(1710,788210208669253766),(1711,614090803521236674389535227934),(1712,5030631862443535442991844153360414),(1714,968376734960574611),(1716,87971601719435),(1717,15168299178),(1718,8855274904080005603375),(1720,1072112596985051201050039861270),(1721,96768432914478),(1723,34154552751084675411476494),(1724,116009148244110),(1725,13557293213),(1726,34154552728566677006180377),(1727,8855148803290908991518),(1728,8486511180284925698087),(1729,1094500067468443802),(1730,87421510402063),(1731,8265069173412978876431),(1733,15168282794),(1734,34155069304946488477171729),(1735,711647911263723535),(1736,927828394320977935),(1737,12322888959833724805134),(1738,13577312602188029493265),(1740,5030631862445306370962464950312992),(1742,1117025214175502509),(1743,7600896314770914394139),(1744,8855274911783164182555),(1745,864726316518465559),(1746,132506319282349),(1747,26296202859679909463449614),(1748,12322934001327489499150),(1749,827016490278240978391219650574),(1750,864791188308484119),(1751,279805884750272098667825020966),(1752,7600923336362504347663),(1755,8412584591307564245127),(1757,68915892971992665942253714),(1758,837768498281513018),(1759,788217906391597191),(1760,8412526042313250930856),(1761,8855364983772758269967),(1762,299615645461932311582196629529),(1763,810742502202261534),(1764,864790096045736000),(1765,7084337941660231131200),(1766,16308936861),(1767,864791740279365696),(1768,57128054056024804384047118),(1769,111063292403859),(1771,1094480267869478976),(1772,8929070911222122463402),(1773,101716571013289),(1774,36572404390318332344270870),(1775,96218878623886),(1776,837756402579759239),(1777,15168135341),(1778,15168037037),(1779,842269349196808334),(1781,6862891410292029530137),(1783,36574175471427282584936465),(1785,16175136944),(1786,968361891486474387),(1788,1085462078800461854),(1789,788217355763310608),(1790,968370137823658119),(1791,9187505475537685807239),(1792,968383331963191431),(1793,73146948904731627220058258),(1794,510083890325488161882828259462),(1797,864778550032515136),(1799,8486321976872633163830),(1800,435806883542358030672054009992),(1801,8486322015906839584791),(1802,102816485359786),(1803,124258371461295),(1808,788223404620783751),(1810,1026944424327389329),(1811,96768768532615),(1812,8892141388779454971934),(1814,711635268088307742),(1815,837769590141607959),(1816,12987016787981905813536),(1817,13577348635934797389872),(1818,111225640025577860217970735),(1819,8892141388778314014750),(1820,106115422945456),(1821,8855504605810728960144),(1822,711604479078096926),(1824,136905036882101),(1825,16376537276),(1828,1085492869623120084),(1829,8855328947281171587153),(1831,14094393501),(1834,1116994968142667834),(1836,72543260834744847966658703),(1838,9150242661980829327447),(1839,136354474958935),(1841,1085491767695327406),(1842,1080981022584717456),(1843,91819892498566),(1844,136354475982937),(1847,136351925076083),(1849,111225640025575111036100625),(1850,58337459954917691727519774),(1852,9187347845151808798750),(1853,127004197142558),(1855,128104850071694),(1856,846779546430816403),(1858,8855364996965891448886),(1859,7121262966551994310710),(1860,819741997224173585),(1861,7600878300365559554063),(1862,12987016787981637378080),(1864,9150454358654328373421),(1867,123157785501792),(1869,108202698242195238399959087),(1871,132501956862095),(1873,7084252339176946802713),(1875,8855450582408893153424),(1877,1080950782457413665),(1880,123155906691105),(1882,8412526041763293757582),(1883,8412584591307564245134),(1884,1116991675178483832),(1885,1035945575932084363),(1886,103366643810479),(1890,16174776493),(1891,124806650757288),(1892,8412557571359201657000),(1895,1117010367546597430),(1896,13872496542763753201720),(1897,123615100178952994481725446),(1898,13557522589),(1899,788223404419457159),(1900,963872581348958266),(1901,1094478076094898346),(1902,153824247165813226898073070772647151149090),(1907,8855148803289835233310),(1908,13208413754460270772262),(1909,1085495068646301872),(1910,842269899086971035),(1911,648584872768233488),(1914,102816485359770),(1915,9150675054829426393177),(1916,846779546028318867),(1917,1026919682631098536),(1918,927840490828922958),(1919,792729753094529159),(1920,8486430115490425069607),(1923,117651435413527),(1924,98967590600851),(1925,134156257861819),(1927,1008892088102420513),(1928,85771571437601),(1930,9150512907648506642489),(1932,1035894441594265655),(1935,24181431311148993462222862),(1936,9150620988537844391975),(1937,9150404801458388541468),(1938,279803768724178316658479456278),(1939,12322780866295170981919),(1940,100949106358957323512569887),(1941,11437373169657520111647),(1942,3367548648892260790728930442054176270729756678),(1944,869298093987979409),(1948,8855473083357954695207),(1950,11806425149670160719904),(1951,123158188507169),(1955,23878056036510077672480790),(1957,2398328957001978265617),(1958,869298093920878737),(1959,279794095952431733781381193750),(1961,1085463728806281351),(1965,5350195369497797992497),(1966,12550791325),(1967,463043377573595008880301309966),(1970,12617982133),(1973,13893066909),(1978,299615645461932311582263738393),(1979,788217906391629969),(1981,932341891634380939),(1982,1695891),(1983,96768164479022),(1987,13960339591),(1989,1974389),(1991,15839371434),(1993,13577312602188029632529),(1994,26296202859679909463449626),(1995,108202661326189092844003375),(1999,1035951623716331725),(2002,842269348726972551),(2004,3579060206902842753046),(2006,932341341542989959),(2007,132506654736553),(2010,1693488165703065656),(2012,26296534923593984359268377),(2014,10588723865274101784601),(2015,1026944424595849423),(2019,10551893420373096783894),(2020,86441406191725022686732313),(2023,23878683284360327426474001),(2024,136351992602781),(2025,16644530333),(2026,15839084683),(2027,7600923328665922953231),(2028,132506654679185),(2030,13892796555),(2032,123314123386407213708361757),(2034,11843201539279130247199),(2035,6936818045460759527558),(2036,927844337978490958),(2037,133054732910670),(2040,68623707732133345900019043124610875426),(2041,113643491624268673533354039),(2042,13208332681419566997542),(2043,9150512902143969075257),(2044,614090803521236687582734696504),(2046,8265069192108703334433),(2049,8486466157489234174016),(2050,105565599457344),(2051,1026919682966642856),(2054,931005871798895159290219675704),(2055,124807523311784),(2056,1085492317719601329),(2057,7600896314764337471503),(2058,1080963428250927248),(2060,61357154665405053803905041),(2062,111611772813446),(2063,132504104665261),(2066,12322861933837510909966),(2067,1855545175863590960),(2070,842273747377537171),(2072,824246703410520199),(2073,133053390503966),(2074,614090803336724210853124243600),(2075,1116994968679555130),(2076,16375963802),(2077,869297544030838929),(2079,106114483216529),(2080,8486367031562886520896),(2083,1121502421430018193),(2084,106394622792125094088638496),(2089,1085491767493902508),(2090,842273747645841542),(2091,824252750724522122),(2092,16443416730),(2093,124258371461259),(2094,34155991763778151293124625),(2096,102265185525790),(2097,1017924576259162246),(2098,93469629595694),(2099,6973693518111768363158),(2100,5756041752418271895585),(2104,12483190808),(2105,1117010367815032890),(2108,9150454359204419666040),(2112,1035945570160394329),(2114,217903743965704379781087436817),(2115,8855473062466562695215),(2116,16309215434),(2118,1508731716511252494),(2119,1116958680500396061),(2120,8929156479064548163719),(2122,134151224402075),(2124,113262180851790),(2127,1999053),(2128,7637740263871517638790),(2130,133056813514957),(2131,13577312604388730609711),(2132,1720459),(2133,8929251076100085965009),(2136,129757540212891),(2137,34155991687204313848086545),(2138,85771571175457),(2139,864791189852258327),(2141,927808049665204302),(2142,837755296960430113),(2145,1080980472493310064),(2148,1017901487387525259),(2149,932332544376094855),(2150,968387730009702535),(2151,127007485706375),(2152,136352328237113),(2154,1026944424326979729),(2155,105563720744993),(2156,279805883864684250897179738129),(2157,968372336846889098),(2158,12618117929806504124441),(2159,31131869222130632009891854),(2160,648554082684100624),(2162,6973707025061889966239),(2164,7600923336367873310753),(2165,16926990787607296603275286),(2166,16174882992),(2167,8855364983771751915550),(2169,11806425149670160793647),(2170,11807033199941621514272),(2171,1121502421430042769),(2172,8486322008206566809616),(2173,8892168412026620747834),(2174,123709554925713),(2175,1008911882129981473),(2177,86441110935733452277014553),(2179,72544035498842526474166311),(2180,837722860897443871),(2181,34155991682700714220716049),(2183,195611453197918226425913270297),(2188,123709554942097),(2191,255039526444008785631066185750),(2195,10551893412126692392977),(2199,123709554942109),(2202,4543735173391625697801987450568840),(2208,7747992842361058353166),(2212,46848790428935384109146126),(2216,10551929459065653248025),(2219,12013748371)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539143 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fd40ba826b15e1 0x9c45784175870e 0x38ec7484185870e 0xf341c38c37180e) (w 0x38e480f82e90412 0x33820ebc18502ea 0x824107838f0ca6 0x6161c3818503ae)) (q (w 0x30dc0ebc5ed0f0d 0xe1c5708b2f0cb2 0x86660983cd0cc2 0x2b846ec90151c71) (w 0x2d9210dc3cd070e 0x2a245ca421f870e 0x14343ec42299272 0x1e43de87df21f2))) (q (q (w 0x88478c42718dea 0x9c453282291e42 0x210c328883c8453 0x9e63f1882d107e) (w 0x8844eb83671e55 0xae484386dd0806 0x9e41388229032a 0x143c3084229870e)) (q (w 0x1b7c4a78a710cf6 0x6542e182cb0dba 0x228c3e3889f113a 0x9e41148be11716) (w 0x6ac0ef81110f3e 0x5d41e68019043e 0x8a666683870432 0x79c138c5cf0809)))) (q (q (q (w 0x8641e683870452 0xf341c382708453 0x3c0428642718432 0x224c47288eb0fe6) (w 0x195c597427b91ce 0x24042e18a56853f 0xaf64828d8111fe 0x864597863d0ce9)) (q (w 0x25ac59e42c3870e 0x2e34273897f04f6 0xb0c1d8813f1406 0x39a41e6879f04f2) (w 0x44415e82710356 0x6410c822902ea 0xb0e1438279870e 0x432c0fe80fb1659))) (q (q (w 0xb660b38b9b12e2 0xb763ff8113113d 0x200c3de8e730ff9 0x227473987c6860f) (w 0xb7418381131146 0x1c5c287838a8617 0xc1c44e891b210e 0xc2c5d08b3d084e)) (q (w 0x1d8c3b08a71129e 0xb0c13d88b10b06 0x44415e827903b6 0x6ac73483870032) (w 0x5d4114821904e2 0x12d45d04229999a 0x333444f4279884e 0x654499875f16fe))))) (q (q (q (q (w 0x73c143882d1716 0x645f081750f8e 0x8641c388930fd6 0x34e401f819084f7) (w 0x11d42b68dd3027e 0x2f841e68287105a 0x224c13d82190032 0x304406427b870e)) (q (w 0x9ec0dc81c5105a 0xe1c3f583cd10ba 0x2da454788f08183 0xe1c1e681ab1996) (w 0x86c079882c84f7 0x87c44f81df0596 0xe1c3e38873079a 0x2e2c4918a5281e7))) (q (q (w 0x2a3c26581df105a 0x645f0817501e6 0x8a413d86690fd6 0xe1c44980c1112e) (w 0x30444b85c70432 0x23c2060c3871126 0x3ce2028b6907de 0x30408482d90f3d)) (q (w 0x3061c383cd1126 0x1d7c52184432049 0x77c44b84b50b06 0x1f410c801917c2) (w 0x3040ba838710e6 0x994100421f8356 0x1cc40a1806500a6 0x334427484ed0642)))) (q (q (q (w 0x227c334817d0026 0x12ac25b81e5000a 0x409424a8897094a 0x1b3c4e78381191e) (w 0x1b7436f84230852 0x449c5298bbf0db6 0x6ac10f879f105a 0x22444248229030a)) (q (w 0x228c00c8be11132 0x21cc03e87eb0432 0x3cc0608175070e 0x8641e683870f8e) (w 0xfbc0be8cd0800b 0xbd42c18403094a 0x25ac499889f0ebe 0x225c3cf882d1f8e))) (q (q (w 0x9c40d581e703b6 0x2f8443980c1000a 0x5d41e683870032 0x161148219030a) (w 0x2ff43f183851085 0xd4c17f83b1027e 0x14943ac86e30e2a 0x1a842f585bf0842)) (q (w 0x97433480131bb2 0xbbc201836704a6 0x3342029c387079a 0x374c0fd406588aa) (w 0x29ba060c5f720b6 0xec06080f38bda 0x353c1e685b70b62 0x19471c80cb018a)))))) (q (q (q (q (q (w 0x14c2f3845b19a2 0x79c0ed8e690f3e 0x86411480050356 0x30dc1c38019030a) (w 0xec0ff85be8183 0x275c31a8357042e 0x280c36e8421171a 0x4fc0b581690322)) (q (w 0x141c380190ada 0x334414f80131cd2 0x5f611481850432 0x5f2079c0f3186d) (w 0x32c0628d4f0182 0x334407980651c72 0x6ac734879f00a6 0x6410c8229000a))) (q (q (w 0x79c0ed8185070e 0x160c193875e8183 0x278487780cb92c6 0x1f8c421883906ea) (w 0x38e406280cd0182 0x334414f801300ca 0x76c734879f00a6 0x8a400281ab03ce)) (q (w 0x6141c380190432 0xbd41f7840280cb 0x1e7c0298cd100ca 0x640f381db1cd2) (w 0xe1c10c8185079a 0x160d580050452 0x19a410d83ad0599 0x333400282290432)))) (q (q (q (w 0x19740eb405382ea 0xf3434f8c371106 0xf3402983af0cd2 0x333400282290432) (w 0x17b4662869c80a7 0x59c5cd892f18a2 0x86c7e981eb00cb 0x1410c8175079a)) (q (w 0x8a43348053199a 0x8641c385ce800b 0x161e68005080a 0x14e07b863d1a8d) (w 0x16a060ccc30b0d 0x3dc592417d821a 0x6161c38359135e 0x9220ebc1e70f7d))) (q (q (w 0xccc20141eb83ce 0x86e17a8d3a8433 0x4a0bec17d1e0d 0x330434d421f8c72) (w 0x92625b86828453 0x2092129c0a915a1 0x1d2c39f425da11e 0x19b45638e1684cb)) (q (w 0x94a030c0610b9a 0x1843c48fad0072 0x41e4868406184ca 0x2ac0ca884284a7) (w 0x94c1aa427180e2 0x85c1fa871d13da 0xee415982b70572 0x94e4519079119a))))) (q (q (q (q (w 0xae415782170245 0x1b740b489bd13ae 0x2a413887891086 0x94c03880a30156) (w 0x41e446683b91146 0x2b42091c3b3041a 0xe40b48c5d0556 0xaac1328d110246)) (q (w 0x48c0b48c5d041a 0x3eb454f82b684a7 0x48e091816904a6 0x2af41058105076d) (w 0x1c64054878902d2 0x47c47c4253960a 0x347412e866f0246 0x28e414783d31086))) (q (q (w 0xc546aa8eb91146 0x5a469f83b719f6 0x48e1298009001a 0x2c0c7bd80a90409) (w 0x33ec1d98eb9051e 0x48c030812304a6 0x47c59f88f880c3 0x233448f85170247)) (q (w 0x1746dd851d0fbe 0x23ac15b82af011e 0xee41db8abd00c2 0x33ec3dc88430766) (w 0x23e5b988a3122a 0x48e0918a0d224d 0xedc17f88eb0376 0x245467d87b91086)))) (q (q (q (w 0xacc02e82171146 0x9041288a630fbe 0x1840478b73000e 0x20940d7812284a7) (w 0x1f7c12988cd0796 0x9441598a6300ba 0x210c04782170482 0x18447589150f72)) (q (w 0x2dcc45183b319f6 0x17600383b705fe 0x24546db8eff20f1 0x23348688af8811f) (w 0xee4401810d011e 0xaba047c8a31086 0x33ec04741238572 0xedc17f8b730766))) (q (q (w 0x6be0528b02811f 0x2940d78b051d71 0xecc02e899b011e 0x1eca02ec3b719f6) (w 0x1f7c0dd84b7159e 0x2fac4218a4f012a 0x23342bb8123123e 0xee45e58387046e)) (q (w 0x2b1c03088eb122a 0x23e1d9800900ba 0x2edc04791570f11 0x1761db805d158e) (w 0x33ec1d983d51d71 0x21546f38eb8811f 0x23a091c27519f6 0x19c45e5408f84ea))))))) (q (q (q (q (q (q (w 0x256411741af9a52 0xecc67d83b7035e 0xb7c11886690246 0x184047805d1a7a) (w 0x43400b408f84ea 0x36543ca88030dc6 0x12091c5c1123e 0x206c09185bf0b26)) (q (w 0xae403088eb1c86 0x2b8445187df1d7a 0x19c46a382750cd2 0x390a091c8430cd2) (w 0x3af448a851d04e6 0x206a0d7c08f0752 0x2b1c5708e1701e6 0x21c2079c3a904ea))) (q (q (w 0x23340dd8c3302f2 0x247c07983131b76 0x23ac09f8915035e 0x23c1d48ebd01ee) (w 0x9d403087df1086 0x6ec80c8e1681e7 0x15dc4668ac7123e 0x48c07983871db6)) (q (w 0x25401988430fbe 0x3af43c482ab014a 0x4fc48a83a901ee 0x184475808f00b2) (w 0x6ec53c403384ea 0x3bc6db80f3919a 0x2bc6948c5d0572 0x18448a80711086)))) (q (q (q (w 0xee40478059027e 0x1f7c13a8033075e 0x48e052831681df 0x3bc04a81690f11) (w 0x3be047812300b2 0x23c13a82e71dd9 0xb94079417981de 0x1f7c6948c5d0572)) (q (w 0x18403880ef02f2 0xcc1d783b9027e 0x23c091884304ea 0x18633580128067) (w 0x62c7698fa91fc1 0x252c2d7408f810e 0x3ce606811081df 0x1f02091c08d0fdd))) (q (q (w 0x6ec3f14179a1c2 0x2a5a0bcc179039a 0x6be0f981f503e2 0x404c03e81db0f91) (w 0x28ec00941bb9152 0x7d60738198839b 0x6ec117c6650009 0x8bc0cc42318d2a)) (q (w 0x4c11881f4845f 0x1f46668ca083eb 0x8c46668fea8463 0x1222118c29b202a) (w 0x23941aa85c30e2a 0x3fac002866f1e02 0x23ac3f9810d06ea 0xe1c00988e7106a))))) (q (q (q (q (w 0x976337800484a7 0x1f8c6e2883d2066 0x94c045883f1086 0x94e6c383871d16) (w 0x94a132ce2d1085 0x7d40d581db03ce 0x4a0fac23105ea 0x19b4009423189ee)) (q (w 0x9c6189801284a7 0x4a13dc6570025 0x164400942878c92 0xaae313865e853f) (w 0x4a161c6430025 0x18fc00942cd8c8a 0xbd6313831c85b3 0x4a183c6550025))) (q (q (w 0x189c27e430b89e6 0xc4e27d8012861f 0x19d218bc6470025 0x18ec009431d8c4e) (w 0xc6618c80128643 0x2c52194cb3f0025 0x189c563432d8c4e 0xd0e3138af68667)) (q (w 0x4a1a2cbc50025 0x189c649434b983e 0xdde313878686b3 0x1e821bdc4c90025) (w 0x189c43a43818c4e 0xe3e3138c988713 0x4a1c8c8810025 0x189c09a43a99b06)))) (q (q (q (w 0xeb63138e02826b 0x2ca21e3cdd70025 0x31b400943d38c4e 0xfbe3138ae087db) (w 0x42921fdc6271105 0x189c4c943fd8c4e 0x10a6313909087ff 0x3bda215c6272155)) (q (w 0x4224009442f8c4e 0x10e63138bca8863 0x351a21ecb730025 0x163c009443f8c4e) (w 0xf7631383dc8887 0x2bc2223c62718b5 0x189c1dd44498c4e 0x112e3cd80128777))) (q (q (w 0x4a22ac7270025 0x262400944639b9a 0x84e313821288cb 0x4a235c5d90025) (w 0x2cc009448192b6 0x120e27580128167 0x93a242c8070025 0x189c12d424f8c4e)) (q (w 0x121e314801284b7 0x4a255c6270c5d 0x189c08244b18d5e 0x13164228012820b) (w 0x7d2009c2290025 0xa044c241f58c4e 0xa064ab889e8453 0x1382264c1671bf9)))))) (q (q (q (q (q (w 0x7ec22344d78156 0x9d4223848489d3 0x13b6339884a89d7 0x1324276902d0049) (w 0x33bc27544ed82ce 0x59c26484ed0692 0x28d404f86c08993 0xbe60b384c905f2)) (q (w 0x1c04f82771a21 0x13265068196813f 0x1136309844d0c21 0xd82275c4bb1db9) (w 0x12cc5dd436198d2 0x13be05e811089db 0x9ce59782730685 0x225c22c80211125))) (q (q (w 0x7241e480bd113e 0x226c44888990956 0x20b40d888a30a3e 0x223c5f8880d05f2) (w 0xf242a8427384e6 0xe22139c89b04e6 0x199444d85530a9e 0xae44a3828089e7)) (q (w 0x17e419f86031c72 0x2cbc61b864b0686 0xa0645185351136 0x1fac50a8947113d) (w 0x223c45185351136 0xa0444781cb0aca 0x19bc44e84f3112e 0x203413981110cca)))) (q (q (q (w 0x105c2aa838884e7 0x9cc40b42818836 0x9cc002881684e7 0x15e41398cd88687) (w 0xe2434589468713 0x160c252889b113e 0xf4c22c43898a6a 0xe247468893082f)) (q (w 0xe2613985351136 0x184c1e185c90bf5 0x3f82279c3f50c2a 0x1c435a892b0846) (w 0x2f413a82b306f2 0xb2416982cf0222 0x224c25984f30572 0x157466c8459113e))) (q (q (w 0x224442488991146 0x15e400c85351136 0xb3e002888f0ae6 0x34f40388d931139) (w 0xb2408882750566 0x63e259818f0572 0x63c44f8381128d 0x2f7c3a884171126)) (q (w 0x1444782cf1826 0x290c34a8a71111a 0x1da43af87631292 0x9cc00c889b0712) (w 0x63e4068c59101a 0x157c29286631c1d 0x28142bc81870f3e 0x1164449857f0ebe))))) (q (q (q (q (w 0xd0c44781cb0702 0x9cc00c818f101a 0x33da167c89b0a6a 0x7845f684e708d2) (w 0x20b42af8663113a 0x290c40b8579059e 0x227c2bf875f140a 0xe0422c8893128e)) (q (w 0x20341a1888f0396 0x14d41398019031e 0x144c1bb418f9136 0x17b44bc42cf8ad2) (w 0xe3c289830f01f6 0xe043cf855b1576 0x225c167889b102e 0x20b21a1c273031e))) (q (q (w 0x15ac55d813f0322 0x70c1138c6f09ce 0x205c002888f21a2 0x14d43f588a30032) (w 0xd0e1a18273101a 0x225c1a183810ab5 0x63e139889b031e 0x340a139c1df21a1)) (q (w 0x15542ad821307fa 0xed21a1c18f1136 0x17b4628830f01f6 0x57476a81c91c9e) (w 0xd0c109838f07ae 0x12345394343831e 0x30c14a4377883e 0x106c2a7851b1a82)))) (q (q (q (w 0x162468d81a306ee 0x30e0ec815302ee 0x26940c2858d050d 0x3a1c21385c30812) (w 0x17e405c8455113a 0x144c1a58019000a 0x12940c78b4f0a32 0x4354449889f1146)) (q (w 0x7ac2c491191726 0x20b444b85c704ce 0x70c0d681c5111e 0x1fac0d5889b101a) (w 0x3cc47b28e86830b 0x43f20e1c3e1179a 0x223c0e888970186 0x6143f5889b0386))) (q (q (w 0xf8430b869e8387 0x6dc44b888f17ca 0x6140e1882d0372 0x6160d5889b0fd6) (w 0x70e0c28e890f8d 0x24b434f868f12c9 0x1fac0e7889707c2 0x2f340c287c70356)) (q (w 0x2f2444741c38386 0x70e0c287c70386 0x70c40681c10fd5 0x26e20c2c1850f8e) (w 0x254422941c382a6 0x2e444790d107e6 0x227c24083b907c2 0x3b3c0c284dd1c4a)))))))) (q (q (q (q (q (q (q (w 0x43f41a1858b0e8a 0x73e0f185891136 0x1a7c2c38b751a4d 0x20b20f5c1e507c2) (w 0x25fc6bd84e702e2 0x7ac44790d108ea 0x3dac00c87eb1146 0x13c42378fbe83d7)) (q (w 0x182133ce4f1daa 0x7ac44d8267102e 0x99e05c889c83d7 0x226c0e1c1d90385) (w 0x2e2c5858892852b 0x3d742fc846908ea 0x205c1eb86a11daa 0x1f1c44784a505aa))) (q (q (w 0x227c87e892d0b0a 0xdde1a18295105a 0x205c7248c7d1c9d 0xdde1bb83431136) (w 0x1cf21c4c19903d5 0x89c89343fd83ca 0x61428f87eb0f3e 0x73c3e388931146)) (q (w 0x223c14a882d0712 0x6641bb846307fa 0x641bb80608713 0x226c2f143898712) (w 0x4dc43944178712 0x1e7c8938f4b1266 0x7ac868889300c2 0xe2414a882d030a)))) (q (q (q (w 0x223c0e787c706ee 0xddc0c0841703ca 0x1a8414785bc826f 0x1a8414581cd0c12) (w 0x6620e6c1810c12 0x198c0e683331b4a 0xccc6ce89a0839f 0x7340e78ec507aa)) (q (w 0x187c2d885f2839f 0x3b14147828b039e 0x10441241cf8c12 0x1dc4664041919a) (w 0x203c0e588ac80ef 0x74409141e5914a 0x8241358d1c83d7 0xdc460d867c84d7))) (q (q (w 0x390c8089052851f 0x6cc41c42959be6 0xf8464e437799e2 0x3a1c4c1ab06ee) (w 0x101c2028257067a 0x2db46348852801f 0x49c6a942579bea 0x105e0e8842c867b)) (q (w 0x48c20b8ea31181 0x35a451f8860882f 0x3c44787441b98d2 0x111c13080d48847) (w 0x123c03884b102ce 0x12dc6e588770c16 0x35651780930f96 0x19cc463856f117d))))) (q (q (q (q (w 0x3543338671119a 0x24c3e5848f096e 0x21dc51780710c16 0x32a442940d59b96) (w 0x141464a40d581aa 0x10b650284b31fe2 0xf12229c0611a0d 0x1eec142824d0656)) (q (w 0x12cc589898f1e7a 0x1d8c53887691292 0x33bc21f424d9d1a 0x223c00289a7165e) (w 0x3d7444f8873049a 0x1a5422c8893128e 0x212444c8535102e 0x63c0b7889b030a))) (q (q (w 0x2e0a0b7c343112e 0x5bc0c7881702ba 0x63e73f8eb482df 0x5fc19b80ed05e9) (w 0x58c09a40ed8762 0x29411d82b6826b 0x5fe0af860682c7 0x58c0bf81fd12f1)) (q (w 0x4d6338813504ea 0x4420b1c37107e5 0x5944274135826a 0x14fc230417f82c2) (w 0xcde1e58406849b 0x1a021a1c109133d 0xf2e29183c5940e 0x2d6297820d0169)))) (q (q (q (w 0x17da203d109105d 0x2b42237c1fb03fe 0x67e63380b5033e 0x5940cf80370b39) (w 0x2d605a80f518ce 0x23fa0cfc9f90b15 0x123649f883d1782 0x26e220fc9f9083d)) (q (w 0x27e44f444f393f2 0x13ee4fc8b4e89ef 0x2daa27ec9f91509 0x27e42ad450193f2) (w 0x2e4fc800a8a0f 0x251a285c9f91915 0x27e4669450d93f2 0x145e4fc8c468a1f))) (q (q (w 0xea228cc9f90f49 0x27e471243a993f2 0x15164fc8e488a37 0x37fa260c9f90981) (w 0x27e46e0454793f2 0x153e4fc8eb68a97 0x3bea2a8c9f91d91 0x27e4215455393f2)) (q (w 0xa464fc82908857 0x343226ac9f909a9 0x27e40c6455793f2 0x15664fc8eb4831b) (w 0x2ea2adc9f9108d 0x27e430e40bb93f2 0x157e4fc90068abb 0x1dfa2b2c9f91305)))))) (q (q (q (q (q (w 0x27e42bb456f93f2 0x10ce4fc84328ae3 0x14722bbc9f90bc5 0x27e47df451d93f2) (w 0x96e4fc825a8b03 0x12aa22cc9f908b1 0x27e414044ab93f2 0x30e4fc80c28503)) (q (w 0x3a0e1c9f90385 0x27e40c7400f93f2 0x53e089814e831f 0x25dc6488e2915c9) (w 0x162e29e8583094a 0x163e468811f07bd 0x1fc22c8c53f0fe1 0x23441ef859b8226))) (q (q (w 0x16861dc8cb28b3b 0x3e2c14745a382c6 0x187c65985c10772 0x1a5405c428f8bfa) (w 0x16e62a187f08b6f 0x14845028b2315c5 0x1445d83710b72 0x198c46d840f0816)) (q (w 0x16dc453866f11a2 0x132c1728c428b6f 0x1c6c3ea8e27099e 0x2ac0d589c3034e) (w 0x150c5d088d28b73 0x1f543f884a50996 0x270c0d3871b0212 0x16ee2dc80ab0816)))) (q (q (q (w 0xae417283f71175 0x1a0425285c10c46 0x25243af87a30b06 0x14f42908759140a) (w 0x16ca2dfc40f0816 0x1fc445d8247140a 0x16fc46984cb03be 0x60446d85b90b76)) (q (w 0x16dc1a4840b013e 0x41e08f81068b67 0x13064f084870981 0x1f340de8a8f11a5) (w 0x41c0d584c1013a 0x47c1ef87590dc6 0x130646885b31066 0x16a425285c11369))) (q (q (w 0x1d544e7897b0926 0x103420583df0b53 0x16ce2db88d50822 0x1044206840b0b51) (w 0x233c2cd85b28b53 0x130603088d10982 0x1b14453459b8d2a 0x16dc26083330b36)) (q (w 0x166e19986c48983 0x2b8a2d9c695114d 0x17f415c861f1f6a 0x6641cf88db0542) (w 0x1e441942a1914e 0x133c63387cd02ce 0x102c2528493119e 0x28b441944cf881a))))) (q (q (q (q (w 0x133c4f088cf1e4e 0x133e206840b00e2 0x234408f89791065 0x11d42fb833300c2) (w 0x126415388cf04c2 0x1dec3a3840d099e 0xa841aa810905fe 0x24c43d1871506a2)) (q (w 0x10442d7877d141e 0x130443c82210816 0x2342150c5b711aa 0x3ac4245859b00c2) (w 0x1c404e8eeb1066 0x102c6138d351446 0x9d42db8349081e 0x133e1b787f08983))) (q (q (w 0x13042dcc2e51176 0xa842dc86228983 0xd242dc8d348b77 0x1822dcc2750b6e) (w 0x16bc1a683df0b36 0x129424987430eee 0x102c2d485b90b76 0x23541508411081a)) (q (w 0xdd43f8434d8b6e 0xdbc10d88ba8b37 0x1f441987cd0fe2 0xd9c20684991e4e) (w 0x8842d7877b0e8e 0x2354205841110f2 0x166c46d421b8b6e 0xa8410d84c70b37)))) (q (q (q (w 0xd3426088ce8437 0x166a10dc2a10436 0x86e10d82a10332 0x236a150c3170ad5) (w 0x2e40c088d5180a 0x2b1218bc4110816 0x268a1a6c4110816 0x6dc3f844c1950e)) (q (w 0xd3433788d48b37 0x28142c7872312f6 0xb242cd83f70e3a 0x325a2d4c21b11ae) (w 0xdc42d4883300ca 0x19bc2c7406591b6 0x24c41a688d5140a 0xd3c33783de8b6f))) (q (q (w 0x20cc4bc82610dda 0x104431b82ff0b6e 0x257410d88d7081e 0xd3446a8797140a) (w 0x414467434f9262 0x1c40d584991ebe 0x102c0b381a90346 0x16a441945b9881a)) (q (w 0x18b41a981090b72 0x1c744f68a43069e 0x1941dc83d107e2 0x235c16488db06e2) (w 0x30ac3f840658436 0x1c7410d88d70b36 0x22ec41988790b6e 0x35c456182a4869f))))))) (q (q (q (q (q (q (w 0x8841a6877d141e 0xd3c0b3866311aa 0x235c45d82c900ca 0x604032c8790436) (w 0xee413084c0869f 0x283c38a90f3130a 0x884602877d1292 0x235c16484110816)) (q (w 0x2352260c3710436 0xd3c46d84c10172 0x19603288791176 0x1f3446981dd0b11) (w 0x3a43e6434f894a 0x124c03e88d3094a 0x103420584991252 0x1c421d8ad081d3))) (q (q (w 0x9846e982a70e36 0x283c5808d6b08ea 0x235460282210efa 0x18412e88db0666) (w 0x102c00283cd0cca 0x21e410d88d70822 0x91c3f844c180ca 0x1d0c3bb834c8b53)) (q (w 0x235c12e80e911aa 0x19426088cf0436 0x1f41a7406590f2 0x1a5403040e99066) (w 0x130603288a7069f 0x16a22dbc0650b65 0x124a2d4c8d10816 0x3c9c24c892901d2)))) (q (q (q (w 0x236c2d48755139e 0x103420584c10332 0x19410d88d710f2 0xa7e14f829c81d3) (w 0x21e42db834d11aa 0x25ec07488cf00ca 0x13042ce40658eaa 0x102c15d406580ca)) (q (w 0x29242d440e9881e 0x102c0cc88db180a 0xaee10d88d70822 0x18446a8c6702ce) (w 0x1d544bd8316869b 0x1841a688330b1e 0x385a18bc21b11ae 0x16cc032834d88ea))) (q (q (w 0x20ca18bc3170666 0x1942c783df0686 0x1a5403082ba8687 0x313215dc8d5114e) (w 0x161446d84a50b86 0xf242fc84fb0cca 0x102c0308333137e 0x235410d88d7081a)) (q (w 0x236a1efc065119e 0x1d0c3bb8c050cca 0x102c1ef88d31252 0x235c46a8411081a) (w 0xaec18b88cf0436 0x12dc1a187cc87bf 0x1d5c494849311a6 0x235c206840b0e8e))))) (q (q (q (q (w 0xf7c18b88cf0436 0x1c6c0af84848687 0x163c419809f014a 0x1c424c874313fe) (w 0x1941a4840d0f0a 0xf7c15d8317119e 0xd0c3bd85af042e 0x57e46a840b0822)) (q (w 0x3e9416f8f090e35 0xabc60989db0f9a 0x2edc13a8de30bf2 0x22ec0af8333137e) (w 0x16bc46d821702ea 0xd0c3bd8793180a 0x235418b88cf0576 0x86c46b84110816))) (q (q (w 0x133c158415f80ca 0x163c08f859b0eb2 0x5d409a88bb1066 0x1940af829b11a2) (w 0x229c13a815f0cde 0x234a032c0650d2a 0x102c494849317ba 0x19405c4175881a)) (q (w 0xa0c2a2406582be 0x94c448415f8832 0x19cc448421b80ca 0x834448428380ca) (w 0x1c45c042bb80ca 0x1f344e781d50932 0x284429084b50eaa 0x2344207840d0816)))) (q (q (q (w 0x164415d88cf0506 0xaee469828311a2 0x2b8c648866719fd 0x59c2b584ed11ae) (w 0x83434a88cf114e 0x22ec0e5840d0816 0x86c0328891070e 0x19cc46841cb8b22)) (q (w 0x224415d88130396 0x236a0e5c8d300ca 0x19cc33388d101d2 0x236a074c0651122) (w 0x17e446b8be90cce 0x104420589bf0d8a 0x194448820d119e 0xaee10d8695114e))) (q (q (w 0x3c9c3a189ff01d1 0x83446782bb10f2 0x72c419840d0816 0xccc46980651122) (w 0x2244338821b11aa 0x19c444840e980ca 0x5d446741cb80ca 0x1d5c290820d0a6a)) (q (w 0x102c602877b0e8e 0xa0c468840f0822 0x72c46a866711b6 0x1f320bac0651122) (w 0x6ac26e83b91f9e 0x3042cf8cb304c2 0x233c2fe815f15b6 0xccc07488bb041a)))))) (q (q (q (q (q (w 0x21e40e5821b0cce 0x235c0328891070e 0x3bb41af40e982ea 0x235c23f82b91462) (w 0x23544df86c50bf2 0x199c33888db15de 0x3a434a88a704ea 0x104403288910436)) (q (w 0x5a40fc40658816 0x3a611b8bb704de 0x399c83091510fd9 0x1df43718695027e) (w 0x170c10b84270b5a 0x41820bac1991cde 0x27743f684e721ba 0x66473786950ad6))) (q (q (w 0x13c65385d08397 0x3a5c21784b312ce 0x3e4c63b81750396 0x1d1c3ab878b0f46) (w 0x109c2d6877b1262 0x19cc73787110b86 0x66484c88a501b2 0x8dc074884d109e)) (q (w 0x2edc1c38695042e 0x5d603285a50666 0x72e230862b110d 0x169430582231d2d) (w 0x31417e421b8332 0x17b415b82af1bb6 0x13d407d836506b2 0x15ac2798d1701ea)))) (q (q (q (w 0x182c34a884f0436 0x3b5a10dc199070e 0xc3c34d8ea70bda 0x15ac2b68673065a) (w 0x170c0e542838012 0x37ec5c041cb8966 0x6fc0e981e520c2 0x3a5c21781cb0356)) (q (w 0x6647378695114a 0x347c88541bf8e22 0x37844cf8c77216a 0x6fc1418213102a) (w 0x42640ba860b0012 0x170c34a8387114a 0x6fe33981991cde 0x41840d886a30fd9))) (q (q (w 0x4fc4ef8161101e 0x1c440df884f0436 0x22947378de50ce6 0x2edc1c386950332) (w 0x6fe0ba85a50666 0x12dc2c480c50fa1 0x12645858427094a 0x9ba0e9c2b900e2)) (q (w 0xfea10dcbb71fd2 0x43a440d83f50772 0x22f410d8fa51832 0x1e2c4a48a4303a6) (w 0x199c0198e330f2a 0x1e14339860b070e 0x385c23489bf0bf2 0xabc15c85a50666))))) (q (q (q (q (w 0x74e0ba81bf04ea 0x199c53a853d0065 0x237410d8fa50f9e 0x19cc1c38ffd11be) (w 0x26fc2fc8d010f0a 0x86e13a82af0572 0x9bc3a091491071 0x23b404a8099084e)) (q (w 0x86c58584b31162 0x11a403882b903a6 0x1e1468082af0bf2 0x9d44df8e170ce6) (w 0x182c5db8175037e 0x5d61c385a50666 0x3a02075c6b301d5 0x63431041bf879e))) (q (q (w 0x86e00888b483a7 0x86a137d067075d 0xe0c106869502ea 0x6dc1b789f68437) (w 0x6dc7de91028507 0xaee3378332856f 0x257c2bf862d0e19 0xc5e1ba810d0372)) (q (w 0x4ac1a1c0930351 0xaee15d89a086bf 0x3a5c0f28021131d 0x203c45781991cde) (w 0x347c03290050d2a 0x1f480287c903ba 0xaec84c81bb063e 0x66428f81110852)))) (q (q (q (w 0x28b46c2817f0426 0x6ee03881a70d2a 0xe0c15dcdc520e1 0x205c0cc8e6f0cde) (w 0x71e0e390990ce6 0x401425288c50705 0x9cc2c2866f18ee 0x22b40e481dd01fa)) (q (w 0x6647378695038e 0x19cc0d381ab145a 0x3d4c57f8556838f 0x6ec0e388b50bfa) (w 0x1a545168d8502fe 0x39fc53341bb80e2 0x1ec3e482e71be6 0x164c4dd84752132))) (q (q (w 0x1c434a85fd0cde 0x110429941c78332 0x13e41ac838f0832 0x1a5416f8d05109e) (w 0x17c423a866f0332 0x37143f6436f8b26 0xdbc57f8558879f 0x11d484c807b0f92)) (q (w 0x164c6f280710be2 0xdbe34a81bb105e 0x17b41208de10ad9 0xad610982b3056a) (w 0xd6c3ca89490d0d 0xae41718e33200a 0x664737882f056a 0xe0c34a8213101e))))))))) (q (q (q (q (q (q (q (q (w 0x17b468b42b58bf2 0xb7c68282b3109e 0x426403d87c9056a 0x19cc337836f016e) (w 0x20bc0e3831f00e2 0x5b20e3c6950376 0xcca0b6c56d1a2e 0x404c23a829d1682)) (q (w 0xace03886950222 0x32aa0e3c1bb038e 0x1c442c875d1aba 0x17b42b38446856b) (w 0x106421a83590a66 0x3d6c307436f99de 0x2974498878b0c22 0x23944738f010b86))) (q (q (w 0x2f7441c43df957e 0x210c2e18bf9189a 0xf7c045883d107e 0x364403885f90bfa) (w 0xb43c281112162 0x14cc03784210072 0xdbc27e856b1c9e 0x11cc23480710a3e)) (q (w 0xccc6f186650ce6 0x71c67782b50cde 0x44d2016c1bb08ea 0x2a0c11e82511c72) (w 0x2ffc005436f8076 0x36441b78045169a 0x3852022c0710222 0x21542ac83df8d92)))) (q (q (q (w 0x393c2f6806f008a 0x7242958529071e 0x1c467782b5005a 0x19cc23a84730376) (w 0x19bc1998de30cca 0x7d4668402d838e 0x34406981ed05de 0x34603780711b22)) (q (w 0x4443c288550481 0x9064558f0083eb 0x102e6cc808b1ac1 0x357470b823b0665) (w 0x724022440d8f0a 0x146c1b740458ce6 0x34c022853309e2 0x94417a8c570532))) (q (q (w 0x378c339823d0416 0x36441998bdb0be2 0x103408881bb1516 0x1c40e3802d15e6) (w 0xae337802b0072 0x11c20f84f10ad1 0xccc5ed8b090076 0x2a2c6c8802b0cde)) (q (w 0x2bcc20681110376 0x11bc03881c7005a 0xae0e3802d15e6 0x32aa016caf308dd) (w 0x1d740fc88590f0a 0x11d4677804580e2 0x59c274402d805a 0xac016812d024e))))) (q (q (q (q (w 0x11e2a68316805b 0x1a5442784f90829 0x2a016c02b005a 0x19bc2f0825f07be) (w 0x137426c8665071a 0x16145ef80cd03ce 0x992069c1c90b0e 0x36c4868840b21d6)) (q (w 0xce417a412d9d16 0x1234110812c8377 0x361c745866f0cca 0x6cc09f812f0212) (w 0x1c401b8ad11b0e 0x57409583970222 0x4b6252802b005a 0x71e64882f30015))) (q (q (w 0x2fcc0f680cf025a 0x364406980090376 0xdc56883970222 0x4ac014803500e2) (w 0x1bc016802b025e 0x342037cbdf02ba 0x34c0ae806f0892 0x2b441cb81111b22)) (q (w 0xa401a8071006e 0xb4015812f0256 0x1bc3018f8e80df 0x1a842978cdc80df) (w 0x1be015806f0756 0x15aa067c51b0b09 0x1be015806f0a5e 0x3b4c35983091411)))) (q (q (q (w 0x3f8402340d180ca 0x72406740d380ca 0x111406880d3115a 0x1ec040841f0f92) (w 0x42644078bb91706 0x378440b882f20e2 0x39bc42688af0426 0xdc568806f0332)) (q (w 0xb400a812f0256 0xae03886950056 0x11ec1598277089d 0x32ec0158cb90056) (w 0x33ec2ac402b8056 0xb613a88551bce 0x348a01bc4750651 0x6d4418406f8412))) (q (q (w 0x33e0bc87ef0f96 0x3812068c2df0221 0x53400680091912 0x20c35340d3824a) (w 0x932096c0650112 0x17b41ac412f89ce 0x7dc7fa8862829b 0x4fc016417983e2)) (q (w 0x6d66768bfd00e2 0x7b63ff810d0505 0xc7a0fcc1691455 0x21c075420982d2) (w 0x25fc4738b3d0102 0x47c5fe86dd13fe 0x219c06c806111ea 0x58441f80f9027e)))))) (q (q (q (q (q (w 0x19410481f9113e 0x25fc5f188e68103 0x36403088f481b3 0x58441f80f90102) (w 0x8240fc889f122e 0x2e40ab81611d56 0x2aba040c169063e 0x2042b540d98572)) (q (w 0xc7c07cc31301d7 0x3ee07d8afc82af 0x20481c415782ae 0x7e60408157076e) (w 0xec2104c08118cd 0x245a105c08102ae 0xadc414889f0ce2 0x15b423487ff021e))) (q (q (w 0x936606811111ea 0x11a479c908d1b55 0x198c333807104c2 0x8246bc8979125e) (w 0x7e415584f911ea 0x303408880eb09ea 0x82c07c83d10102 0x20fc755824c83f3)) (q (w 0xf5c1e688c903f2 0xee410488e70102 0x55c07584f90416 0xe0427a841e8103) (w 0x20418f40eb8ad6 0x8840a740f981f2 0x58c49a8cec82af 0x82e1a3883e83f3)))) (q (q (q (w 0x1ac2126c0650d55 0x194359425180ca 0x996032872e84bf 0x1c1a141c0650e61) (w 0x194353429980ca 0xace032896e8557 0x19a15bc0650ac5 0x194796406780ca)) (q (w 0x39603280e485bf 0x2a6218bc0651539 0x1942fd432980ca 0xd660328cf4868f) (w 0x1c221b7c0651fc1 0x1947f8438180ca 0x8e0328022871b 0x12a21cbc0651389))) (q (q (w 0x19420943df80ca 0x10360328ba28817 0x82207c06509d5 0x194036402180ca) (w 0x23e032808e80db 0x1db2032c0650859 0x28c3b6441181f2 0x104e1c38dce8147)) (q (w 0x2ff220ac53f0d09 0x3aea214c11f1402 0x16402f8477089e 0xc241ab442d9fba) (w 0x5940ad83768613 0x13345d744359fba 0x127c0b2815b086a 0x56e23b8fdd00b2))))) (q (q (q (q (w 0x3f740b5816520c1 0x3f74216805f07da 0x17c1f6416588ee 0x17e7ee8477085a) (w 0xfb621484e70ad1 0x56c2518421027e 0x8345a0801902ca 0x10b47ee805908ee)) (q (w 0x3f740b5805f102e 0x3df48314059841a 0x345c02c81ff00b2 0x56e118856a80bf) (w 0xa8a0b2c2ab0531 0x31c2118c2c700fa 0x25468c42c786e2 0x10d6753830e885b))) (q (q (w 0x110612986710435 0x2b8c6488cff05a1 0x94c33384410426 0x2a168c0a50012) (w 0x19045eb857104de 0xa5c005426f846e 0xbc137881b1bb6 0x9d41578095070e)) (q (w 0xfea14bc23705a2 0x199c33984350f02 0x9bc40d829706ca 0xb4413a8253055e) (w 0xe1c01780950152 0x86a04ac2370012 0x86a137c6a10bfa 0xe1c13783e71922)))) (q (q (q (w 0x1e146ef82130ce2 0x2561298237012a 0x148a105c20b1191 0x9be38e8a05187a) (w 0x36c292801b00d9 0x1b4450e8757027a 0x6e0868c170e26 0x1ab2036c78f11d5)) (q (w 0x11d402f413d8556 0x4502168cf87052f 0x1e2c30743658966 0x1ffc59e824687f7) (w 0x9de13b8fd48883 0x2ef2222c9ef07ed 0x30ea224c375021a 0x574076444f8572))) (q (q (w 0xfa40d589c90426 0x3b61c381b30372 0x6cc0d584630ee9 0x28fc3b740ed81da) (w 0x1dd2230cf1118d2 0x6ac01ecbcd007a 0x6ac076846101da 0x219473c40ed838a)) (q (w 0x411c73a44619d62 0x6ce75881b308c2 0x203c81d80e71039 0x2a52073c1ab21ee) (w 0x21942a98dbd02a2 0x43dc0e280e7195e 0x84a073c1ab01da 0xe9407341c5872a))))))) (q (q (q (q (q (q (w 0x269c0cc40e781da 0x32bc6fa806105ea 0xe1c0d580e71e22 0x6e407681b301da) (w 0x15e402a85790356 0x16e02d87f680ab 0xcf2073cdf506c1 0x54c1f081a300ae)) (q (w 0x1f4a02bc0550356 0x15c40c81c10836 0x15e02a805b0356 0x6ac634834f02fd) (w 0x49c1a7884e81db 0x31a402b80ed164a 0x436c59240ed8356 0x35940fd816712f2))) (q (q (w 0x15c0d580ed18d2 0x2082076c1ab1ad2 0xa420a9c7db0382 0x15c0d58589097e) (w 0x27ec14084308367 0x182c2c48e6509f6 0x3b402b81ab01fa 0x143c0a940fd8366)) (q (w 0x15402d81ab01fa 0x30a02dc0ed00ae 0x15c02d892d070e 0x1624269829080af) (w 0x714030405b8356 0x22b2076c8ad0187 0x1540d580c3066e 0x3c0bd40c3833e)))) (q (q (q (w 0x2182007c3d900d6 0x23f40ac800f037e 0x33a2007c2e905de 0x241c3815d075a) (w 0x23f41ec800f00c2 0x3b417482ef033e 0x1540d580c3033e 0x3c02d8376801f)) (q (w 0x10ac22a400f80ae 0x16242aa838707fa 0x3c5d78eb10b0e 0xcca007c1ab00ae) (w 0x157202ad0530d22 0x7242c34057a1ca 0x33a035c1ab00b7 0x3c79f90d7033e))) (q (q (w 0x3b62b2849e8187 0x44207ec00f082d 0x6c441741539a12 0xb9c0884159901e) (w 0x1a540ac900482f7 0x1ac07e41598426 0x39c0e8825681fb 0x1ac07e81231886)) (q (w 0x3e0d5800f0186 0x1ae05580b5034d 0x442061c421048d 0x2eac3af40e785b6) (w 0x2e5207ecb871806 0xdd400d8449011e 0x21344578385008e 0x3a5c84c881720c2))))) (q (q (q (q (w 0x1294616401b8d2a 0x23e2058ba0808f 0xd4a091c1b50221 0x6d20cfcb1913da) (w 0x2f608880bd126a 0x23fa016c02d0221 0x1a040a782470b4e 0x253c4eb89ff0172)) (q (w 0xb1c29141b186ea 0x6ce4a789d713fe 0x1ba0dac1750221 0x442037c38705ae) (w 0x5540df41c19c2e 0x6fe16d826a82ab 0x7160f981f1054d 0x95e13d83e31c85))) (q (q (w 0x23aa135c2e703a5 0x33b213dce31173e 0x97c3b94281948e 0xee406c425f842a) (w 0x23ac2d1889281b3 0xef450b4291917a 0xaac12880630fae 0x2f9c2318ec680c7)) (q (w 0x165c2cc86108557 0x28e05480a2858f 0x2b8a16dc2470fdd 0xffc876841f20b2) (w 0x43ec7d78dbc85d3 0x202a19bc1cf1922 0x12cc39280211396 0xcf62b782d08043)))) (q (q (q (w 0x1ffa1b0c21302d9 0x30fc22443a58592 0x39543f68c6f070a 0x1a54446835b023e) (w 0x19c4737866f0e22 0x338c84a43bd8172 0x161c2c0856d02da 0x40121ecc05908ea)) (q (w 0x14421dec0b9077a 0x562131c1ab04c6 0xef605c83bd030e 0x9ee5cf827b123d) (w 0xf8e2cb85991785 0x1c4208dc11b0329 0x1bb443343ff80c2 0x328c06741f183e2))) (q (q (w 0x12d4695441b8356 0x19cc3e4819d00f6 0x223464d8239085a 0x1a5445488b9115a) (w 0x17f44d085f108d2 0xf9a215c3bd0666 0x2b4c0c68de10682 0x17f457282e91966)) (q (w 0x1ec81243418956 0x84c1a082e70f92 0x22b42d1871d1486 0x2f6c0c388a91172) (w 0x268413b842b039e 0xccc2fe85f108d2 0x2b0213bc695077a 0x9de13b83bd0666)))))) (q (q (q (q (q (w 0x12cc1a0c9610fd9 0x39bc45a88b31152 0xd8213bc3bd04ee 0x61c13b805908ea) (w 0x1c4465e8cb484ef 0x2b4454585690842 0x16410480a30eda 0x1a5413b40a388ea)) (q (w 0xa1419742099d2e 0xdf41f58e330c2a 0x1f943fe85c306f2 0x9de1bf87ff0ff2) (w 0xf9a142c45907b1 0x32446598b510b7a 0x5f42f682b0865f 0x5d45db881702da))) (q (q (w 0x40344a987ad0222 0x84c34a83331a3e 0x170c0c383bb050a 0x192c3508383063e) (w 0x1a020bac3b90d3e 0x253c5388ed1189e 0x170c1f987210e46 0xc7c0ba8d1f0563)) (q (w 0x1a541098383065e 0x5d610483bd1cde 0x4012104c2e11b91 0x1074225417582ea) (w 0x78c28d858886c3 0xdfe0ba825286fb 0x12cc495818b1741 0x5c43f6418b8a7a)))) (q (q (q (w 0xdfc1ad856b09ce 0x5d445c80610e22 0x43b41d44171827e 0xb6473143a99706) (w 0xf662fe8ae30d42 0x367c41084270315 0x1fca1f5c18714d6 0x47c1ff441d8ea6)) (q (w 0x3c8c4068afb0857 0xb9c34489bc885b 0xf6422982b905c2 0x15b45f384750752) (w 0x112e0c3856b08c6 0x11864518fb91005 0x1d7c0b18e851015 0xcec3ac8a051292))) (q (q (w 0x225a19dc4750a7a 0xcec2298ddd026e 0x56c273871108c2 0x10b42b5844b0ada) (w 0x5141d0839d06fe 0xef40c3813f02e2 0x12f4859415b82ea 0xcee22d859e82e3)) (q (w 0x26d2031c07300c5 0xa3a039c5fd0676 0x282c11642e785ce 0x35441ec85688677) (w 0x43b457281d30a02 0x1c421cec5fd0696 0x246c0ba806117c6 0x10b61bf88a3077a))))) (q (q (q (q (w 0x3c4225c26b0221 0x17f41a5842d0116 0xcba216c49102ea 0x22740278897026e) (w 0x1b744ff85a308a6 0x24cc38e80610e22 0x114a22dc3bd02ea 0x10b422d819102ea)) (q (w 0x2e12216c37f02b6 0xef4148856f00e6 0x24cc22981908523 0x5d421682910e3a) (w 0xcea148c37f02b6 0xdfc45c88a31676 0x3a3448b442d82b6 0x312222dc53d009e))) (q (q (w 0x22bc45a86eb064a 0x58c19d8f9507ee 0x10b411387eb06e2 0x24cc3bb871d02f2) (w 0x1c4422981910dba 0xdfc0ad83bd00c2 0x317a113c29102ea 0xe6c08880a918f6)) (q (w 0x25fc273847500be 0xc960388c7a80bf 0x25fc273805f0a4e 0x2ff436e89ff00bf) (w 0x23ac0308711023e 0xe6e45c891f1146 0x22a478a84530675 0x3122216c1751126)))) (q (q (q (w 0x40340b183f70662 0x22341ad88b50dd6 0x1b744a788af109a 0x227a198c9330e3a) (w 0x64436e89ff00be 0x17c1b8833a80bf 0x5d41de81910662 0x202c25282d080bf)) (q (w 0xcc67cf828485a3 0x27843e384870ac9 0x1b8c0c9807100c6 0x225c16887691292) (w 0x223444c88490662 0x17c08e811f022e 0xe6c0308711085a 0xdfc0ad83bd044e))) (q (q (w 0x17e148818702ea 0x1512031c17500c1 0x321c0c8415b8696 0xf645f38208844f) (w 0x204412b83a90ad6 0x826452813f028a 0x1b744ff804f07fd 0x8241bf84530322)) (q (w 0x5d41de88c7119a 0x82602f88bd1182 0x22f438890030315 0x102c5e0418b80c2) (w 0x18c38842918a7a 0x2324108818b0522 0x21440ba88bd0412 0x23041de88c7119a)))))))) (q (q (q (q (q (q (w 0x10a4447406380be 0x25fc38885b509ce 0x4fc21084311efa 0x16423a8c6715a2) (w 0x17c0ba80630906 0x1f2c2a1908480c7 0x13cc40881e30fde 0x280a0c5c13f028a)) (q (w 0x62c3f7810f0a86 0x229403087112006 0xef44668175117a 0x27aa087c05f00c6) (w 0x120c24889e1090e 0x17c0ba8063021e 0x106a031cab500bf 0x27466d410f830e))) (q (q (w 0x127424f8421180a 0x25541a5818c813b 0x192c08541758bfa 0x17e44a7878b0d36) (w 0x124c62687431486 0x427c16c8bda8217 0x399420f89fd0317 0x6ac2c48b750b0e)) (q (w 0x11a408541e382b2 0xc2c2e184270ad2 0x82c25287c3004e 0x40c0d5858906fa) (w 0x78c013d0d7001e 0x18c3fe815904c6 0xef402f81b7030e 0x42e02f8063021e)))) (q (q (q (w 0x1e2c3c680651a6d 0x62c604410f8a7a 0xe342fc83fa8317 0x62c20f84ff0696) (w 0x2dd42c384a50a6a 0x23242e181590b12 0x40c0d588bd04c6 0x231c4668851001e)) (q (w 0x61c02f810b077a 0x17c031841b00c6 0x18e0cc805f830e 0x42e50781c50045) (w 0x22a20dbc2d307ed 0xdb40db41e38512 0x21e043811a836f 0x1cec24b842504c9))) (q (q (w 0x32dc36f846d139e 0x1354572411b832a 0x2f6c56942098bfa 0x79c3e4420b8bfa) (w 0x4fc03d826389e6 0xe141ba84491b4e 0x1a5445c88a90fda 0xe1c40b866f0e22)) (q (w 0x41c2132c1990172 0x6c8384289821a 0xe1c3378711033a 0x31da00dc8b9030e) (w 0xb4e0f184b5066e 0x99414486950035 0xe1c40b81990172 0x19bc388401b8172))))) (q (q (q (q (w 0xf4c1424265823e 0x25a411342899d2e 0x39bc113c47505a2 0x6c0c3828885b3) (w 0x19bc38882d90cde 0x205c0cc801b04ca 0x23aa00dc0b9070e 0x1ec7774265a176)) (q (w 0x6b483840f181e2 0x1a5400d8213101e 0x16245ba84e28037 0x6e00d80b8835b) (w 0x13240cb839f0da9 0xb1415f8328832f 0x128c68a8d108513 0x23ac097856a857f))) (q (q (w 0x4be633891b1006 0xf84162c3210d3d 0x89c1f582d98ad6 0x4fc0cc801b025e) (w 0xb646d0412f8e22 0x184388811f025e 0x51434a813f030e 0x4fc16c8818825f)) (q (w 0x4bc16c880c8643 0xe1c09f81450642 0x1424159412f8d2a 0x109c7d48e8d194a) (w 0x244c475827b0966 0xf84162897e84f7 0x16423a816d0567 0x61c48d827b058b)))) (q (q (q (w 0xada13dc7110036 0x12ec47285030b86 0x116c5cf8b8d0972 0x9ec29e82271016) (w 0x9ee00d87110332 0x247c051804f11cd 0x273c3af827b122e 0x1b7c499894f13fe)) (q (w 0x1c4408f8bfd0dba 0x28e0cc801b00c2 0x2ff436e81b10fed 0x2414030871112fa) (w 0xb12051c1990146 0x3a1414841b1830e 0x228c38881b11126 0x2274424889700c2))) (q (q (w 0x1a540cc812f0146 0x2612051c01b070e 0x7dc12f412f8512 0x27fc3af845a8363) (w 0x1b74499891b11ca 0x1de20fbcced21be 0x23ac0d883570b86 0x2146e188e51e02)) (q (w 0x31cc0c381f70116 0xe840cc80610e22 0x5240a383a30856 0x319c6c341478d2a) (w 0x10ac0a388ff21be 0x61c09f83a10746 0x1a5421541478d2a 0x2394470812e8293)))))) (q (q (q (q (w 0x21403f8dc3073e 0x4be0cb83570116 0x4bc790845b1e01 0x1b744ff89d7030e) (w 0x24cc3af86df0dfe 0xc940cb412f8322 0x163448d8f210b5e 0x1c44097829d044e)) (q (w 0x1ddc0cc8111069e 0x6c2097c1910dba 0x16ac042807f060a 0x360449e819706ae) (w 0x4bc34a88ff1202 0x64436e89d70eee 0x4441c381470292 0x1fe0cc801b0146))) (q (q (w 0x2742b2830b0ad1 0x11d4168875f1262 0x114c4b5409d80b2 0x41743e3809d1126) (w 0x1842e187111432 0x227444b889f1146 0x44434a819900fe 0x1fe00d83870146)) (q (w 0xdda051c01b0d71 0x4be0d58f4d07c2 0x6e40de81870f7a 0x437c35f414780fe) (w 0x6c0c381470222 0x6140078103023e 0xe8403f8189070e 0x1a540a283210746)))) (q (q (q (w 0x61c0978eb0828f 0x3644064841e825f 0x65c240860300e2 0x351487c83e117b2) (w 0x40c08f801b030e 0x51c1c38185001e 0x6f434a812f0222 0x121c20f414980fe)) (q (w 0x6f623881898192 0x65c038808b0fe6 0x6e40a480a30442 0x6140078103023e) (w 0x4bc0888147070e 0x622051c07f0d2a 0x361c03c89e10986 0x28c6c0819700e2))) (w 0x1a540a3812f0222 0x3c0818185023e 0x6c0c3838700fe 0xff))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,14362878139),(5,98967590600839),(7,1761313),(8,1080966727188471920),(9,15839084658),(11,10551893411576533925905),(12,14362787926),(13,127006546542623),(15,118210385412143),(16,794794079396672052970484138013),(17,8782530966035846037480816169443342),(18,100067303481398),(19,337599989389496753383935312559630103093281),(21,14429347855),(22,102814673125422),(24,34155991682703462462791694),(25,1116995523670302840),(27,118211392782450),(30,1116998821198684317),(31,710640149700285549333606301718),(32,1116998271174115361),(33,13892198415),(34,62266579504085984605159439),(35,596758430023418982762189094944),(39,103367622153040725921095702),(41,134702389682331),(42,72844901912759059409608819),(43,58337533795944879548006559),(44,1695883),(45,15101255840),(46,74961887160650264221007992),(47,136352328269855),(48,1761394),(49,12886425631),(50,68623768606604394096035633998932336674),(51,2028369718219765427300904573444102),(52,136355616858326),(53,950373332574011551),(54,1117005962520502327),(55,126456790638765),(57,1117025214175772871),(58,15168258187),(59,9150593972439249518625),(63,8855446067812470579231),(64,131953945895024),(67,10551893424771143294983),(70,123149664657432),(71,18943588268311194510422012579209822240),(72,1040434330005020807),(74,123707340480647),(78,34397547278160163027255096321803739168),(79,1035927981598695563),(80,114363102126219),(86,1085481872291905680),(89,869297544567799922),(90,14161666199),(91,14430101646),(92,1892466),(93,123707608793247),(94,463015871227637802397853810719),(96,16175079584),(97,12618469229269472436249),(100,13893181582),(101,20106906153538239719257918478580187158),(103,105563720646689),(104,97318121644078),(105,7600882812768327278739),(106,58035339139938382456430656),(107,2398324453952106733582),(108,57128275416953138807308302),(109,708186330525489717430808944659),(110,849263441162063704976221536281),(114,56831271426894235268499945912483307554),(115,132503030833198),(116,1017916332405285031),(117,963880281756033139),(118,954876934013198478),(119,1292589724481404966),(120,614080524478321931181707485199),(121,102816283836462),(124,16107331696),(125,12550824083),(126,20106906153539448682002546451022028822),(127,15101263905),(128,11437373171306787553299),(129,14362001441),(130,932344090925940851),(131,10552469903117176274975),(133,1072086299564922611997035716622),(135,7484508759695528735564744922619938),(136,1425454),(141,10323003938156291548650091702973554926165768126474),(145,86445095576572960602062879),(150,14351922699557398528015),(152,1117019163707097185),(153,19647110820264355939172366),(154,1040434328931033134),(155,123707273224246),(158,247603725516224686323537100806),(165,123709555220625),(166,1117009269444927603),(167,11437526309087280939033),(169,1085460979356147758),(170,102816485187731),(171,93696215596118192817561625),(172,864793393640661025),(173,1085497267669631090),(175,16175079625),(177,11806461178467179749408),(178,247613398103517339262421909510),(182,909829389914701962),(183,119309226369078),(184,34155991763765507513384977),(186,132502493732978),(187,123708548309149),(188,1612415116274950179),(189,132503030603822),(190,123698749366295),(191,837756952268292154),(192,2039922),(193,36572404367797585294180384),(194,12214255649),(197,1679474),(198,132505379938449),(199,1049437680969285774),(204,2039994),(206,9150593984536695742522),(207,299608088273422509768731525142),(214,8855450578560132317328),(215,247723820377620494),(216,513464784553852934),(217,1042382087327481035551121268758),(218,7600882780329646809134),(219,11806425149669825126432),(221,100067571810419),(222,113809185423474),(223,8892366574258851537069),(224,124258371461166),(225,15100797085),(226,166029410197518),(227,1085464828519260295),(228,15101272279),(229,2454456322406842629050850762940448),(230,16174653554),(231,1974445),(233,1085497266796888209),(235,8301904116418535981072),(240,103371643899028217363316815),(241,8855364999164914704442),(242,8265006138415385100321),(245,1008911876157349921),(246,594245071694810069430083829791),(248,11142914320168420458531),(250,8486344547101800710190),(252,299607786041985620508739362830),(253,94018043199622),(254,98416089710726),(255,124804368777350),(256,14905419600110310195234),(257,92918531571846),(258,95117554827398),(259,99515601338502),(260,136905372336273),(261,8892348580202917789840),(262,1695927),(264,8855365002463449587776),(265,12483534963),(266,23757471843),(268,869298094323687600),(269,8855473085561743728755),(271,16443531378),(273,9150666050926625734753),(275,62566375714019892261019670),(276,91277921235013572783104045),(277,10847144912192706764806),(278,19647258430245742634549270),(279,2040001),(280,11142189240628413808657),(281,96768768483467),(284,824254950284402785),(286,1035927981531660455),(287,467997858884264306003884032134),(288,569514684466311547505743290383),(291,12618117929805699014681),(292,34155954825249060334985233),(293,2271889873847502041422045460684834),(294,1787947744971800582),(295,950359589014364275),(296,1823976541990764550),(297,1499250),(298,13892698193),(299,132503299137650),(300,1417387),(301,8301962680807892189299),(302,15503728827),(305,8301904130162297356304),(306,1117005963258945614),(307,100063209373750),(308,1342104577746755594),(309,1085497266796880017),(311,1445740148687560726),(312,102816485367922),(313,9150598470542459920441),(315,111230030877595703769014329),(316,255044967790932804960025493521),(320,26296202859673312393682958),(321,1824012830304206920),(322,1013423729303568542),(323,1099002567986659442),(326,463043376060961994285355622414),(327,8892123343587237093408),(330,73753367372077136566665388),(331,1695878),(332,1747451636638908488),(334,124258706997422),(335,1040445325859733618),(336,12013748338),(341,1085492316041617522),(342,102816283877533),(344,557109591853892533395273482272),(345,113812406771826),(346,7600770207383070752783),(349,3772827802529504502886054693888032),(350,614090803521236674385374011439),(351,69520872489714885332385934),(352,122105197422654854925770786),(353,15235440754),(355,202317723639856),(358,15235178610),(359,119311374565491),(360,12987440139541353783328),(361,571990564692262603114743980090),(365,103370241671758487270981687),(366,1080963973643952151),(367,411077715827796721407849408258558233034758),(371,72844237645295676903841824),(372,1117025210551451763),(378,819754100241612915),(380,118210050777247),(381,826974172819597133426425659462),(387,16443416690),(388,11437499269896189689875),(389,14295916658),(390,11289920815357093109778),(391,963886882650996851),(393,14161174642),(395,14942074387581001416719),(396,102816350888050),(397,837769598330101906),(398,1117019165787865203),(399,131953878524016),(403,1022573837773095336522956595222),(406,1103499570611110003),(407,9150670554526857511068),(408,8486515701484189335710),(409,15436898419),(412,1482931),(414,1974479),(416,3772827801924672631166321362944032),(417,716157013214765191),(418,842273745968128114),(419,490943492311810092),(421,15839436914),(422,124258707005615),(423,1761339),(428,30225322453892447301099559),(429,9150449853955188408377),(430,13624639659),(431,968361341395017863),(432,1117025213839908978),(434,63472774930821286742712334),(439,15052993577442286829597),(443,123155906789409),(445,111063224967282),(446,123709286490257),(448,34456525915544701768908806),(449,126456320385126),(450,4464630027627306311705),(451,1581239),(452,1085490668451905569),(453,911198830801286066893874798640),(455,136355281313907),(456,10537295986),(457,102815075917981),(459,1012721392360838498943123038222),(462,8892258487317636169842),(466,1080899647985541144),(468,132502963568754),(470,56826413437437135541125235),(477,1679475),(482,1544801199621603384),(483,864753805920100416),(484,13758849199),(485,36573843362474465589395478),(487,3772827801924672631165771137343520),(494,6899902026121064046707),(495,15053052125886106181711),(497,1657386792058101839),(498,14508844000472858901004305),(502,61053963939289811418079258),(503,6936818044912748806259),(508,16712081601),(510,9150598476591183331485),(511,12483182678),(512,11437274089914821189654),(515,837756398619541537),(518,8782530970267713599941270992846879),(519,2292159902540046377447467346436130),(520,131950657454192),(521,100611824230464),(522,31133418915283602346598425),(523,123158188490785),(526,4178475993997742888096318022344736),(527,14228750536),(529,123155772473377),(533,837732206544936983),(535,9150593984536695955545),(537,1067469673812541582),(538,594279228830492691171216851059),(539,8560329705973458714759),(540,851280397144834163),(542,842273747041992818),(543,1103481976277581939),(544,846823530906807067739085791287),(545,16442933362),(546,36574286084320138245832736),(547,6899902032168378056819),(549,1085497266796634158),(550,61146921975065661993044060364001869858),(551,53499136950526345413591072),(553,100063208792087),(554,12953493618),(556,14564319436),(558,11142342353119804121105),(562,134706013749362),(565,837736058795597913),(572,124258706907275),(576,14295728242),(577,105562713768000),(578,6899870498173819601010),(580,130568453148416927244681254),(581,26297162157928485549760526),(583,1080969473349263407),(589,132503567720617),(592,68311761801783068609339406),(597,136355616858227),(599,968370137890807943),(600,864769752597151808),(610,129754990026866),(611,16712081486),(612,16624574865262352122691598),(618,1121528814205804689),(619,554660311501097625746096128143),(623,13892771987),(631,11806758416042317692960),(633,15100805274),(635,123709286916303),(637,123709622509772),(638,118211661627592),(643,136904298930380),(645,136905037021384),(646,16175014092),(647,132506252402848),(651,132506722246868),(652,98968060395688),(654,1085466478256726191),(662,34155991763778151360233489),(664,109413622014098),(674,132506252411092),(675,1121502422503882887),(677,810744701695393960),(679,869293696008708238),(680,842273747646120104),(681,98967590625448),(684,810744151738220686),(685,112163609108627),(687,98967926169768),(690,116562259992721),(696,72844680538322124993282214),(699,123707608793245),(701,1657388991886721104),(704,123709555376335),(709,7139841507257020954385614962425886),(714,92919940833326),(719,9150670557827942711496),(720,1974333),(721,11807001641209125330976),(742,8486434621845811880075),(747,1116979573369020446),(749,1121528814205796521),(750,8892393607402762928297),(751,103916399476769),(754,1117020816129196200),(770,931005871429888218022766116918),(774,129754922918058),(792,57124143269719434202447886),(808,36574175471421784959868953),(840,132506654875817),(852,8486466158039661658246),(854,14315123789751604543522),(859,31435871731116696058249230),(865,3481873),(866,132506319282351),(867,58034195383254618657267743),(869,8301976199303757439023),(870,1085495067438227601),(871,3449113),(873,3547417),(875,3416349),(876,824246703410593939),(880,932350687727312960),(881,3547423),(882,1008911879312097313),(883,26576044090),(886,11142342363015744405542),(888,3186983),(891,711654509541597217),(892,3186987),(893,102815478431790),(894,871584749544235018415329902624),(895,3481903),(898,3186995),(904,14362820694),(906,3547447),(907,13872496542762075086873),(917,1116971876250738704),(922,3252579),(923,4543559366863436102777115330863136),(928,1008911880251736097),(931,3514703),(933,1040445325121503367),(934,4317051569790614134802),(936,819754099772031030),(937,299615645498780756036223762457),(939,3514711),(941,16175087821),(942,711649014735487006),(946,34156139369260889183739936),(947,1035908187906162790),(950,1080944184179867760),(964,1116972981198831736),(974,222109201236019),(975,117659959279639),(980,58336611359628461123166238),(983,12323911273100780077126),(984,11806208973589243494429),(985,34156139261156903793066016),(986,8855365002462174257199),(987,1035945575999725773),(989,279805884528870633537433624608),(994,34156139369260888915304480),(1029,12987052816778589241376),(1035,102266796138550),(1037,1080969475833340048),(1053,1121528809910419486),(1061,819735405792378934),(1065,864771402066083904),(1072,1008886590141939808),(1078,279798327561762288056119066655),(1090,1103488024195801248),(1091,36574286156395326617550880),(1093,16175087789),(1098,1085494515534741673),(1112,1080987069696835665),(1156,13893156879),(1170,102815679758382),(1171,279803768576604373966018437152),(1176,3383655),(1177,3383583),(1180,14508844018487257410486286),(1181,31435871654537908059422734),(1182,9150621011627119288416),(1183,1117019166458298457),(1184,8486047271590759768153),(1185,4464580488031405129753),(1186,1117024664016519257),(1188,3547457),(1191,3449209),(1194,16174940329),(1198,3383599),(1201,36574286124865180886564896),(1203,113643491678320666228826199),(1205,279803768576604364068803043350),(1209,36573843430029008950460454),(1210,8855473062466563088465),(1212,102816283967647),(1214,123159664599129),(1215,1720527),(1218,11142297321521979711530),(1219,56221507693169416856551482),(1221,3023151),(1222,932325396946477086),(1223,11806425149669892284448),(1224,14206428078128464511811598),(1226,8855301932278463569979),(1227,12987016787981636935697),(1228,1008911880251637793),(1230,1013423728900579470),(1231,1013406134097330321),(1232,132506319274158),(1233,11437526296992653131814),(1236,129754184671371),(1237,14508844018487257410519054),(1240,708159734120668307826235670559),(1242,16175136976),(1245,16175087818),(1246,19647258394216945615552526),(1247,129757540212911),(1248,102816283861146),(1249,932341340871843987),(1251,1072087206259336866963938205728),(1253,3514721),(1255,3481935),(1256,100949475365906288218857486),(1257,132506252288160),(1258,2744623),(1259,3449143),(1264,13960339598),(1267,34154552733070276633559054),(1269,8301989711202151415872),(1270,3383607),(1272,2629943),(1273,19647073926779507122053142),(1274,2810167),(1275,195611453197918226425913270294),(1279,3449175),(1281,26599578080260235488083990),(1282,3383639),(1284,36572035410387666330664985),(1287,3547439),(1289,604148894904734397926891446304),(1292,9150593984536427307062),(1293,13577312604387119996975),(1294,3514655),(1295,9150593972441799458873),(1299,106115422896282),(1300,1116979574979878942),(1307,129755929600175),(1308,932341340804694166),(1310,19647258394225192422604814),(1311,118208238706835),(1312,100616052662419),(1313,3383631),(1317,2744607),(1318,1062955627549466784),(1320,132504104575136),(1322,12618009843414642122777),(1324,8486340029205837258813),(1326,13208413754460270542886),(1327,19647110820264355939139598),(1332,39881505303169422041218592422609936416),(1333,8486340030308973068315),(1334,7084207325725359808569),(1336,3481969),(1338,34156139337730741036646417),(1349,968387732895285383),(1353,103371053621237204633706521),(1357,62264144290641435446140966),(1360,13872496542762679066649),(1361,1117015859333111863),(1362,8053899350),(1367,19647258394225192691040270),(1371,8486322025257252348046),(1372,136343804387383),(1373,14094393503),(1378,13208332681418425950255),(1380,932333094467453063),(1381,1998957),(1382,15167873163),(1384,13893157006),(1386,15167774859),(1387,851283145722814619),(1388,13872496541113814548536),(1389,16175087786),(1390,958573),(1391,932356185352691847),(1393,1999089),(1394,16174940336),(1395,9150449851754554531870),(1396,16710811702),(1397,6862972516324592582815),(1398,2040035),(1407,1933493),(1413,34156139261164601313984526),(1419,11142743207571903340558),(1421,1540205),(1423,1085497268072161425),(1429,720663361620656174),(1430,14094557338),(1431,16376144059),(1432,16711852220),(1435,1080943079768596527),(1437,136352327213111),(1438,8855473096552094556231),(1441,936862535503962271),(1442,87421241942158),(1453,31435871654542306642878486),(1454,96218408804491),(1455,932356186829086879),(1457,106115020226720),(1463,1117016417008984224),(1466,15101141152),(1467,15839469781),(1468,463043376061025054576750100511),(1469,1035858154019414040),(1472,87971601817742),(1473,1679514),(1474,13960339654),(1476,6715263390866586460175),(1479,6973675491067398676618),(1483,36574286084320138514333728),(1484,279794095989347741577211330592),(1487,12987052816778924843040),(1488,29319698144468883111936022),(1491,106114751733806),(1498,15168299213),(1499,15168037003),(1501,29319698112943136233275424),(1505,13577312604388730871887),(1515,1085468127255675049),(1516,15839273117),(1518,15101263953),(1520,1116992769119412278),(1521,31133049944360135990435854),(1522,123708816728209),(1524,299615645646426784365235789894),(1526,100949475365906288218857546),(1529,106115422896298),(1530,1049444827861950624),(1532,34156139369260888311283782),(1534,10551929453568162258970),(1545,16711639221),(1548,842273747377578119),(1550,36573843362462369485094944),(1552,8486430102296889712670),(1554,299615645461891771489036132384),(1557,96718234826095207838384153),(1558,596758433233301074223644999712),(1559,299616552525281456820524163089),(1561,34155069322960886986653713),(1565,34155991687204313848217632),(1569,123158188392481),(1582,792729753094414482),(1585,12655011418502538395680),(1587,1695898),(1589,127243907144476693860114454),(1596,1098983874678390940),(1601,1950143852950315030),(1607,680011),(1608,1974453),(1610,12618036865563303231567),(1613,1035928528602734689),(1624,124807254859944),(1625,1974460),(1627,279803768244540444497489870862),(1628,1302667),(1629,1532043),(1630,9150666047630171045977),(1631,106115422830746),(1635,1504313881341321230),(1638,16174817467),(1639,1860102650487038022),(1642,869290946491195534),(1646,15906521259),(1649,16443416783),(1650,8892195431967533416464),(1651,13577713458841031147568),(1654,10551929453568162258958),(1655,14429937811),(1659,115462278439071),(1661,102816485294234),(1663,136355885244596),(1664,12550750365),(1667,117659958239255),(1673,123154966519841),(1679,1116994966531817529),(1680,927767363842146319),(1683,1117027412326662344),(1684,927828394523099279),(1685,29319698112943136232964110),(1686,6752296548333794738314),(1687,819708464468508697),(1694,1040428282691272873),(1697,13245271208861257801798),(1700,9150666030035837517881),(1701,1035883995226955799),(1706,98416425255046),(1708,5030631862445970944704149973303328),(1709,100949106403997718168330257),(1710,788210208669253766),(1711,614090803521236674389535227934),(1716,87971601719435),(1717,15168299178),(1718,8855274904080005603375),(1721,96768432914478),(1723,34154552751084675411476494),(1724,116009148244110),(1725,13557293213),(1726,34154552728566677006180377),(1727,8855148803290908991518),(1728,8486511180284925698087),(1733,15168282794),(1734,34155069304946488477171729),(1735,711647911263723535),(1736,927828394320977935),(1737,12322888959833724805134),(1740,5030631862445306370962464950312992),(1742,1117025214175502509),(1743,7600896314770914394139),(1745,864726316518465559),(1747,26296202859679909463449614),(1748,12322934001327489499150),(1750,864791188308484119),(1751,279805884750272098667825020966),(1752,7600923336362504347663),(1759,788217906391597191),(1761,8855364983772758269967),(1762,299615645461932311582196629529),(1763,810742502202261534),(1764,864790096045736000),(1768,57128054056024804384047118),(1769,111063292403859),(1773,101716571013289),(1776,837756402579759239),(1778,15168037037),(1781,6862891410292029530137),(1783,36574175471427282584936465),(1785,16175136944),(1788,1085462078800461854),(1789,788217355763310608),(1792,968383331963191431),(1797,864778550032515136),(1800,435806883542358030672054009992),(1801,8486322015906839584791),(1808,788223404620783751),(1811,96768768532615),(1812,8892141388779454971934),(1815,837769590141607959),(1816,12987016787981905813536),(1817,13577348635934797389872),(1818,111225640025577860217970735),(1819,8892141388778314014750),(1820,106115422945456),(1822,711604479078096926),(1824,136905036882101),(1825,16376537276),(1829,8855328947281171587153),(1836,72543260834744847966658703),(1838,9150242661980829327447),(1839,136354474958935),(1843,91819892498566),(1844,136354475982937),(1847,136351925076083),(1853,127004197142558),(1858,8855364996965891448886),(1861,7600878300365559554063),(1862,12987016787981637378080),(1867,123157785501792),(1869,108202698242195238399959087),(1871,132501956862095),(1884,1116991675178483832),(1891,124806650757288),(1895,1117010367546597430),(1896,13872496542763753201720),(1898,13557522589),(1900,963872581348958266),(1907,8855148803289835233310),(1908,13208413754460270772262),(1910,842269899086971035),(1914,102816485359770),(1916,846779546028318867),(1918,927840490828922958),(1920,8486430115490425069607),(1924,98967590600851),(1925,134156257861819),(1930,9150512907648506642489),(1935,24181431311148993462222862),(1936,9150620988537844391975),(1938,279803768724178316658479456278),(1940,100949106358957323512569887),(1948,8855473083357954695207),(1950,11806425149670160719904),(1951,123158188507169),(1955,23878056036510077672480790),(1957,2398328957001978265617),(1958,869298093920878737),(1959,279794095952431733781381193750),(1978,299615645461932311582263738393),(1979,788217906391629969),(1982,1695891),(1983,96768164479022),(1987,13960339591),(1995,108202661326189092844003375),(1999,1035951623716331725),(2002,842269348726972551),(2004,3579060206902842753046),(2007,132506654736553),(2012,26296534923593984359268377),(2019,10551893420373096783894),(2020,86441406191725022686732313),(2024,136351992602781),(2027,7600923328665922953231),(2028,132506654679185),(2034,11843201539279130247199),(2035,6936818045460759527558),(2041,113643491624268673533354039),(2043,9150512902143969075257),(2044,614090803521236687582734696504),(2049,8486466157489234174016),(2050,105565599457344),(2055,124807523311784),(2057,7600896314764337471503),(2058,1080963428250927248),(2062,111611772813446),(2066,12322861933837510909966),(2067,1855545175863590960),(2072,824246703410520199),(2074,614090803336724210853124243600),(2075,1116994968679555130),(2079,106114483216529),(2080,8486367031562886520896),(2084,106394622792125094088638496),(2089,1085491767493902508),(2090,842273747645841542),(2091,824252750724522122),(2094,34155991763778151293124625),(2096,102265185525790),(2098,93469629595694),(2100,5756041752418271895585),(2104,12483190808),(2105,1117010367815032890),(2112,1035945570160394329),(2115,8855473062466562695215),(2124,113262180851790),(2128,7637740263871517638790),(2131,13577312604388730609711),(2132,1720459),(2138,85771571175457),(2139,864791189852258327),(2142,837755296960430113),(2145,1080980472493310064),(2148,1017901487387525259),(2149,932332544376094855),(2150,968387730009702535),(2151,127007485706375),(2152,136352328237113),(2155,105563720744993),(2156,279805883864684250897179738129),(2158,12618117929806504124441),(2165,16926990787607296603275286),(2166,16174882992),(2167,8855364983771751915550),(2170,11807033199941621514272),(2172,8486322008206566809616),(2175,1008911882129981473),(2179,72544035498842526474166311),(2181,34155991682700714220716049),(2183,195611453197918226425913270297),(2188,123709554942097),(2191,255039526444008785631066185750),(2199,123709554942109),(2208,7747992842361058353166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2539143 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc72051c3e11965 0x114a097c38707f2 0x37840574147870e 0x26a40c7826b0752) (w 0x28c6f983db0696 0xb940c385fd1966 0x28e0cc801b1b3a 0x52603f8695067a)) (q (w 0xbac80784c51d8d 0x17f44d0839d05e2 0xcf403f81490d2a 0x87c105407f80fe) (w 0xd2c172826b15c6 0xe1c71741498bfa 0xe020cbc07f0313 0x2141ab83550646))) (q (q (w 0x5b2024c0490442 0xccc109847908ea 0x47c388806102db 0xe1c446801b030e) (w 0x61c0b641b980fe 0x5b411383fe82db 0x66445c88ad0372 0x22a20b6c01b00fe)) (q (w 0x22e445a816d079e 0x22b400d88b30332 0x6e61c3807f111a 0x1df20fbc3330539) (w 0x1c442d580371906 0xde14e82270b1a 0x1c540c880490329 0x7dc01b40498dc6)))) (q (q (q (w 0x8840cc88b9115a 0x46a01bc8b30222 0x32dc284847d00a2 0x404c792896b1322) (w 0x65c01b88a903c6 0x170c45688af030e 0x8840cc88b9116a 0xe1c44681b90222)) (q (w 0x101c00d807f1166 0x14603f8187115a 0x1fc1c3842b1119 0x46e00d816d03ee) (w 0x12941aa86790b05 0xae436e862313ae 0x1f2403c83e5032a 0x1242e087690d9a))) (q (q (w 0x7dc110811b006e 0x6c459816d0222 0x22e44568387111a 0xde028807f0332) (w 0x11a457284a51a55 0x26ec81b82e50056 0x22b419989a1025e 0x28c024c8a90332)) (q (w 0x6c03f8051006e 0x9a4001830c80f3 0x275c37c870506ae 0xdac1b986dd0d5a) (w 0x27dc7e3899104fa 0x44411090131e8e 0x22a40cb804900f2 0x21344578187006e))))) (q (q (q (q (w 0xe1c446801b1166 0x14403f81991172 0x1fc4568187080e 0xde1dd82848007) (w 0xdc024c0610661 0xde0c380030036 0x64400b813f04c5 0x41c41ba8c6b0dba)) (q (w 0x22e41c3888d0006 0x91a00bc1890332 0x1e61ba8051878a 0x1c4445c87ed20e6) (w 0x184388807f884e 0xe1c446801b1166 0xdc45480170332 0x22d40cc88b90b86))) (q (q (w 0x12200bc01b1166 0xc00b86950036 0xd3c00b4037830e 0xe1c22a83fc8147) (w 0x5b600181990237 0x2f8c279807b03ad 0x4fc0a28d9f14d6 0x5b40c380030036)) (q (w 0x17a4143407b8d2a 0x42a42b48b8f0313 0x158434f869b0616 0x13cc2c38b751a4e) (w 0x1b41328ad8832f 0x6e647388e511d6 0x1f6486e8c8f1865 0x75e48b891b0ffa)))) (q (q (q (w 0x109c5f180f11405 0x61c0cb81e703ae 0x1b744a781b913fe 0x1c440b6807b0322) (w 0x51c0cc801b0146 0xdc00180170d2a 0x14d40a587c680f7 0x5142138a031b1a)) (q (w 0x224c030880d0e22 0x1ec44e889f026e 0xc00d8387006e 0x5e00b8695028e) (w 0x129484c802b2281 0x1614142812f09fa 0x61c1dd815f0956 0x66400b80030036))) (q (q (w 0x17f4034815a806f 0x5c001806100f7 0x116200bc0370332 0x28e2c380379f3e) (w 0x6640c3811b032d 0x6ac00780a304b6 0xe00d8003002e 0x5e23a806b0ad1)) (q (w 0x2cac4e1853116bd 0x68a00dc4910222 0x2b42035c16109be 0x7fc56480a70a62) (w 0x6c14d829d00d6 0x6e02c838708ea 0x1ae4e1809f2141 0x1c4441f809d1abd)))))) (q (q (q (q (q (w 0x39ec030883d067a 0xc1c3884320c2 0xc00d88390332 0x2d8c24d854a8147) (w 0x3c64d082e50812 0x1ac1728e27034d 0x4182035c3870156 0xf8c17d411b8006)) (q (w 0x14dc2598e31084e 0xaec737412f8a76 0x66484c8383063e 0x3c20a2ce970146) (w 0xccc0a280f1839e 0x15c1078aea828b 0x51e56690c880af 0x5fa0adc09919a9))) (q (q (w 0x41c20afc1a31b7e 0x424291862b0e2e 0x57e34a815f02db 0x12546b6846919cd) (w 0x69c0bf80710126 0x44402b816d0346 0x2814538894f02be 0x1d7c3b187611486)) (q (w 0x39bc21782d31d1a 0x46c84c8695063e 0x51433787110cc6 0x390a02bce970146) (w 0x3c48078ec7110a 0x51402b81cf0d22 0x261c257817e80af 0x14f404740f1947e)))) (q (q (q (w 0x51603087111842 0x20f441a8dc50fc5 0x57e001883f1cf6 0x20e40af81991085) (w 0x57e00180570146 0x87c178900f1c85 0x7340a49053073a 0x15c051815f0293)) (q (w 0x109c12387f682bf 0x3fe410b815a82db 0x170c3f9806d1286 0x5fe47388eb11ca) (w 0x5fc0888f011535 0x23ac2e180610e22 0x5fe1c388e511ce 0x19629e806512cd))) (q (q (w 0x4ec1a980df0e99 0x1c5c1ba80df8a0a 0x1943fe81e10226 0x2814498894f02f2) (w 0x1d7c3b086d30e2a 0x14f41c38e8d0ed2 0x9e40ad87da80cb 0x1db40898dbf006a)) (q (w 0x19407c89170ffe 0xd629e8387013e 0x4ee3ac871502ad 0x19448b84410ffe) (w 0x18438880350222 0x28c02b815f02fe 0x109c734808e806b 0x247c25980610e22))))) (q (q (q (q (w 0x5fc01a891b10de 0xd6051805702be 0x109c3fb897d00f1 0x241449e80610e22) (w 0xd448088ff11be 0x2e40cc80570146 0x28c02b814900ae 0x20d44138144806b)) (q (w 0xc8778e7b107a 0x1961c3802480af 0x1e601a8387102d 0x109c04781811431) (w 0x225c42480610e22 0x1e405c8387113a 0x28c44988971d0a 0x1d4203cc387006a))) (q (q (w 0x268402a900f149a 0x29442fe814900ca 0x1e41c38003105a 0x40da01ac0350146) (w 0x2a4a02aced90cca 0x19fc1c1862b0cde 0xdd4502894f1bde 0x664737875f0ec2)) (q (w 0x1fb43e48055132e 0x2ac05b4055916a 0x1e6199831d053a 0x2ac5a180c909c9) (w 0x76c34a80548147 0x28a02ac0350236 0x15474b40a388ea 0x44c1938aa080ab)))) (q (q (q (w 0x1c42036c7f300da 0x20f46af8061013a 0xe1c41f8e7b1086 0x15ec44340b78006) (w 0x1d8c53888030b86 0x66c56841458b06 0x11d452a856d0842 0x57c0a287fc82bf)) (q (w 0x5162c1875f140a 0x28140a2815f0ffd 0x2e401a85830ebe 0x2dc0308e690e22) (w 0x2d6c088414580aa 0x28c2e181130842 0x1f7c39587bd170a 0x1db2051c4a5097a))) (q (q (w 0x1edc05180f91f0e 0x51425289750142 0x76c05c80610e22 0x60402a8035016e) (w 0x15c42140a180aa 0x15e02a80a10006 0x2a82051c427011d 0x246c1ba811301be)) (q (w 0x5e405181e10ffa 0x2814498894f0372 0x1d7c3b086d30e2a 0x1c4473485830ed2) (w 0x22c41c380b780c2 0x28401a805703b6 0x15405c819900aa 0x286273897e80af))))))) (q (q (q (q (q (q (w 0x1c4473481130796 0x24f448287f700c2 0x109c02840df9202 0x3fe403087111cd2) (w 0x24140ed87f701be 0x23fc00188391546 0x66405c8901127a 0x15602a803500ae)) (q (w 0x20bc34a833d0291 0x39ea02bc0550006 0x1d6c26b40dfa0c2 0x2b948768df3031e) (w 0x268465982e507b6 0xccc10f8ae2828b 0x76c02a81cf028a 0x3b1a0afc03500ae))) (q (q (w 0x73c34881451922 0x1540af803503b6 0x18401b405580ae 0x150c6108050806f) (w 0x418402480610e22 0x20f42e187e306ea 0x1260018843107e 0x15e02481df00b5)) (q (w 0x6a02dc387063a 0x6242b4401b83be 0x107c6938b770a26 0x13cc0b0818b0636) (w 0xe1c22a858716ea 0x12402b814583be 0x15e0cc805500b6 0x55e0ab85c30ffd)))) (q (q (q (w 0x4420afc5c30881 0x1a541b0417985c6 0x20bc0e78c911b8e 0x13442cf417f8006) (w 0x61e2c389d30a1a 0x5fe2fe817f03be 0x15e0cc805700aa 0x2e40ef801b04b5)) (q (w 0x63e14d823c8037 0x4420cbc26d0221 0x8dc088419b84ea 0x2a605481108373) (w 0x4420e6c23b0221 0xa6c05840a5814a 0x75e15781108163 0x4420efc2e10221))) (q (q (w 0xa6c17b41e785ca 0x26604c8110841f 0x442055c0ab0221 0xb5c08842378552) (w 0x8f655b81108477 0x44212dcb5d0221 0x3574088425f946e 0x9ae69e811084c7)) (q (w 0x442136cd9d0221 0x388408842759c52 0x9ee62e811084f3 0x44213ecddb0221) (w 0x37ec08842858a96 0xa262a78110850f 0x442148ca390221 0x389c08842a99a5a))))) (q (q (q (q (w 0xade56f8110855f 0x442162c99f0221 0x3bb408842d39df2 0xb6672c811085af) (w 0x4052170cfa50221 0xa6c4d042e38536 0xa7614d829c85cb 0x8fa175cbd70221)) (q (w 0x2edc088423f8536 0x8ce119811085ef 0x44217dcf4d0221 0x1564088430d9eee) (w 0xc866f281108637 0x442012c0250221 0x26fc08840118022 0xc9636281108647))) (q (q (w 0x442194c8950221 0xf2408843378e96 0xd3e60c81108677 0x4421b5cad70221) (w 0x1b84088436d8ae2 0xdd628e811086e7 0x442056c29b0159 0x1734088437f890a)) (q (w 0x24604881108703 0x44202ec05d0221 0x8e408840338066 0xa5614d82948473) (w 0x4420dfc1bf0221 0xbe4088409f813e 0xe362c5811085f3 0x4421a6c34d0221)))) (q (q (q (w 0x86c08840e981d2 0x34e14d80d28437 0x4421cdcdbf0221 0x1bc0884095812a) (w 0x5e00b811080df 0xe72032c0650221 0xa6c14f439d8536 0x7de14d81f6853f)) (q (w 0x44214dc2e70221 0xafc088415b82b6 0x1ae0358110857f 0x40a078c0f10221) (w 0xacc1bb4103801e 0xdda088c0550236 0x43c5e185f917b2 0x40c4138111106a))) (q (q (w 0x20f4421883f0b86 0x15400188390236 0x43c1c48054821f 0xf6c142410f8332) (w 0xbec0bc8e670b2a 0x108a088c30d02b6 0x44408dc1ab007a 0x43c02a806f0356)) (q (w 0xc4c0b0856a80df 0xbbc22a800a8223 0x24c0d380291c22 0x35a401e811120d2) (w 0x41c2014d03f0356 0x1a54109803d9bd6 0x40c1c382bd0052 0x15408d810f00aa)))))) (q (q (q (q (q (w 0x2fd2014c06f021e 0x390c14a900f05e2 0x52403582e5043e 0x6ac1c381cf063a) (w 0xa40878055001e 0xf474b40298332 0x2e402a86950426 0x205c13340298052)) (q (w 0x2bb482e88a30b86 0xcf414e889f1a5e 0x1fac0ed87c7112e 0x20b40328185006a) (w 0xf601483870006 0x11a41658b1714e9 0x1da4507807d1a56 0x61425a854d0b06))) (q (q (w 0x227c34a814880ab 0x1943f5888d00aa 0x76c3e3803d1126 0xc4168185006a) (w 0xd61c38029112e 0xe1c01a81991145 0xc2c2c040298052 0xa40bf8048806b)) (q (w 0xf60cc800301be 0xf4014805b0289 0xa40bf8057001e 0x664014803d0036) (w 0x20b403081448037 0xa41c380030036 0x6c1c3888d0d2a 0x26340de40038332)))) (q (q (q (w 0xb4437b89990722 0x647f987ab1396 0x20c441c834900c2 0x418441e85c30006) (w 0xc02f8843107e 0x3942818c948037 0x272c746857d0206 0x1e8c3d58a43140a)) (q (w 0x20da014c5c30d02 0x43bc014853d00c2 0x20fc830801b106a 0x20f44218839104e) (w 0xd24001805f15ce 0xc02f90608037 0x95c13a828e8053 0x95c71b81d2807b))) (q (q (w 0x20c441c86f71332 0xe3400c40498bfa 0x272c41c829b00c2 0xd2c02485a30e4a) (w 0xd2400d80290bfa 0xc02f88431062 0x16347cb801880ab 0x24c402a82e500c2)) (q (w 0xd2c02485a30e3a 0x20d42fe88310692 0x20f400d8029067a 0x6e001805f1086) (w 0x75472589450b05 0xabc7bf81a70072 0x1c743af83f70572 0x85c15c8f7e8093))))) (q (q (q (q (w 0x6c1a4807880ab 0x16e001900480af 0x22a410981e50575 0xc45688b3116a) (w 0x19673780570d2a 0x1f24521802b2049 0x22a42d1829b0e3a 0x26ec23488ad1172)) (q (w 0xccc172831d001e 0x19402b805b0692 0x27400c40578d2a 0x5c43e4806580c2) (w 0xd6c45288ad00ae 0x22e42e180030692 0x1ae00190ff1166 0x229461280610339))) (q (q (w 0x22e4001834906b6 0x1ae03588b480df 0x417203cc00306e5 0x19445f87cb0a7a) (w 0x1962e1800300c2 0x40c04ec9430fdd 0x170c03c822100ca 0x231c46688c11192)) (q (w 0x6c02b83490006 0x15a42108cce80cb 0x11d41688ad10ebe 0x18400c80798a7a) (w 0x6c055834900ae 0x129422782b681bf 0x18423a89e10d52 0x15c06f8901127a)))) (q (q (q (w 0x6c055806506e2 0x37c0d5801681bf 0xb4400c40df8036 0x263c39289cb00c2) (w 0x1e2072c3710692 0x16400c876d014e 0xd2407280f900c2 0x37c032801b00ae)) (q (w 0x279c0218c3a814f 0x24046c0893d0592 0x1941b88349014e 0x744046404381be) (w 0x1df44a483f0811b 0x163440c85ab077e 0xb2423a829d1af6 0x23fc4808d81127a))) (q (q (w 0xdc406f8043011a 0x194035801b0692 0x11941f386a48087 0x3dfc2b284331036) (w 0x15a40cb80390616 0x2b446bd82bf0d52 0xc030847513c2 0x15c1a480a78156)) (q (w 0x242451e40df8036 0x20942d783bf0842 0xa743be8d7b0b1a 0x247c16489c708ea) (w 0x246c06f8f21011a 0x1ac0328043120a 0x1fba021c01b0692 0x230446488bd1b8a)))))))) (q (q (q (q (q (q (q (w 0xd02032c003118e 0xfda035c8b303c6 0x252438a89a300aa 0x3fcc60e87ad0732) (w 0xd2403080190a7a 0x444143405586e2 0xdc42e1817100aa 0xd2402b80b681bf)) (q (w 0x37c02188e50966 0x10c02b806500d6 0x39a4028406b8036 0x14621388ed0fee) (w 0x237c49e806111da 0x1941b8806b11fe 0x2082035c0570086 0x28144a480490f62))) (q (q (w 0x18400c815f0eb2 0x245c3b680a500aa 0x1ac45a890101f2 0x10c02b806506e2) (w 0x12600d8349013e 0xc2418b81082d 0x24f402840558356 0x23447f890111be)) (q (w 0x3c081805506e2 0x6c02180570092 0x23ac25980b68093 0x15c021891f120a) (w 0x62028c0490692 0x14202ac061025e 0x1244668905011a 0x14f405140498006)))) (q (q (q (w 0x22f403088bf00a3 0x214446388c10422 0xe7c5cc40658006 0xb24110806f130a) (w 0x1ae4c7871d12ba 0x239425980610df9 0x263c39289cb00d6 0x1be024804300ae)) (q (w 0x245c0ab89f50881 0x18400c842712e6 0x3ce448b837108d6 0xdc403788e70692) (w 0x124021805700ca 0x23fc035890080df 0x15c032837100de 0x1cea032c0490086))) (q (q (w 0x1d1c3d78101049a 0x1df43bd8d430e2a 0x1adc52e804d0112 0x400c2e182211b5e) (w 0x23044648211117a 0xc4528851118e 0x1ae1cc89a2809b 0x3c081808d0099)) (q (w 0x1be021804900ca 0x350c29c854102c9 0x25cc08c81210106 0x109c5ad893b1d36) (w 0x360446f893d0592 0x217c47d88ff1202 0x40c026837100de 0x10c1a48065001e))))) (q (q (q (q (w 0x154746404d8092 0x271c3a487690f2a 0x246c47588b90692 0xc466891f0592) (w 0x1344668905011a 0x15c00180430092 0x2b92024c33d0087 0x23c25284b519ca)) (q (w 0x230445e90030a7a 0x1360018851118e 0x11e29e80471015 0x11c47f816d11bd) (w 0x1c743928a051396 0x12402683710b46 0x10c03080190bfa 0x1b92026c34900ae))) (q (q (w 0x15c241834b0896 0xc02185fd009a 0xd2c2258d1280ab 0x10c2fe804d00aa) (w 0x397c051404d80ae 0xd2c22587df096a 0x246c046833d11d6 0x134466890510de)) (q (w 0xd2400180610032 0x13602185fd00ae 0x2e7c09685030531 0x12b41528101192a) (w 0x1c543ab89cb094e 0x1df43bd80a3141e 0x7c00c8f970a7a 0xcf445e839d0572)))) (q (q (q (w 0x231c46688c10442 0xc45288511186 0xb942c680570692 0x18202ac043009a) (w 0x3e5c46f406580ae 0x19400c804711fe 0x1c9449889cb0092 0xd242d183710e3a)) (q (w 0x134172858d0bfa 0x3e5a032c0550086 0xae400c89c70efa 0xcf4475839d00c2) (w 0x15403288b91236 0xb942c680570692 0xea02ac043009a 0x167c0c78e0b08ce))) (q (q (w 0xbcc0d089b500e6 0x120c1a5839d031a 0x356c02787cb0212 0x3e5c3bd87470eae) (w 0x2334460833d117a 0x6c1a48003118e 0xb942c685fd00ae 0x40c0d58043009a)) (q (w 0x1ac1f8401b80aa 0x1df415c89490e2a 0x360446f8f97073a 0x12404688ad11fe) (w 0x163402b834906e2 0x40c021804d05ca 0x3ae200dc01b00aa 0x1dc020825702ea)))))) (q (q (q (q (q (w 0x10c0e780550036 0x436200dc00300ae 0xc1c1be87c11afe 0xee41df869f100a) (w 0xee41f85c30562 0x20d401d803d065d 0x6c83080610662 0x2b9c418883d105e)) (q (w 0xf61a4800300be 0x2dd4013818b09c5 0x56406085890662 0xf4013c1ab001e) (w 0x17c418883d0036 0xaac197403d8006 0x20d401d82e506c2 0x6c83080610662))) (q (q (w 0xd245738831105e 0xc02f883d007a 0x17c41e8831004e 0x1a2013c01b0006) (w 0xf689781d90a1e 0x1492020d00305b5 0x14d408490d1078a 0xf12021c587034e)) (q (w 0x9cc3f782470a86 0x120c00c90030086 0x40142e1806106e6 0xd2400188c71192) (w 0x30ea021c0270036 0x170c024c2d504aa 0x13645988b50f92 0x25fc158830b2185)))) (q (q (q (w 0x1efa027cf9f0192 0x26541df85c30092 0x12634a8003009e 0x42045688c630185) (w 0x18400c80490ffa 0x5c0ee804d0d2a 0x9c0e183490156 0x12602183710036)) (q (w 0x62026c0f10639 0x170c026806100fe 0xd2445988b51152 0x1a7c1dc82b0809b) (w 0x14d46318d270882 0x641b88b750b0e 0x13434a80610692 0x9c00d80430092))) (q (q (w 0x8f466e869a809f 0x2941cd8d2709ce 0x14d4502876703c2 0x13cc2c3871d02c2) (w 0x239452c816316ea 0x1a540308019009e 0x70c1a4809f009a 0x124021801b004e)) (q (w 0x1f242e1910a809b 0x13e45988b51152 0x192c2fc8543185d 0x1a7c35087e10f7e) (w 0x15615883b9077e 0x1ffc220854318c5 0xdc4027837100aa 0x192c56587b280ab))))) (q (q (q (q (w 0x1f645cb82d5096e 0x245c4728a592102 0x1a54030801900aa 0x12402681dd009e) (w 0xd240e1804306e2 0x62021c01b004e 0x8842e18061013a 0xc46388c9200a)) (q (w 0x7dc01b40498692 0x22d40d88ee8806f 0xe7c00e804b01c6 0x26140c182a506aa) (w 0x24c44f6895d0442 0x761b883f70e3a 0x7dc01b803512fd 0x263c4a48488806b))) (q (q (w 0x6201bc31f0b86 0x18429a8c630882 0x741648b372232 0xdc41a48221006e) (w 0x286a00ec0350092 0x14d42528b9715ba 0x1c8c53885870b12 0xd641184037931e)) (q (w 0x1ff43ec814f1f72 0x25744f6803703ba 0x70c38e801914b2 0xe0c472898f00c2) (w 0x744598907122e 0x10c0248371006a 0x7600d80270692 0x7401ac03d065d)))) (q (q (q (w 0x76013801b0006 0x145a01bc0610031 0xd844e9834b0bca 0x337411e403d8bfa) (w 0xb6434d82c50a26 0x2dbc69390350ac2 0x3c2c4858716ea 0x9c00e81ab002e)) (q (w 0xc7401e83490036 0x7400781ab0692 0x84c85e40178036 0x622021c695007b) (w 0x1a7c63c8569066a 0x107c69385130696 0x70c2c38b750316 0x3c0d5804b8006))) (q (q (w 0x7400b80490086 0x61a00bc01b004e 0x6ac00d80170bfa 0x4e405f4017803a) (w 0x5cc21384b70a4a 0x874053806711d6 0x1b5c3618985044a 0xe844f9895d140a)) (q (w 0x1c8c1cf83050602 0x3ee416a871d0e3e 0x1f7c1df87b10226 0x77413988251006) (w 0x12c0e180190356 0xd2448f8e6f00c2 0x210c46688b90036 0x244c437800300be))))))) (q (q (q (q (q (q (w 0x210c01a80171236 0xc02f801b002e 0x33c5f290d6802f 0x5a00dc0ff0a0e) (w 0x26c62140178332 0x9e3378016803b 0x41cc1c28113033d 0x22e4452835b20e2)) (q (w 0xd2401380190006 0xf445240278d2a 0x9e34a80270006 0x372201ac1130365) (w 0x73c4aa803d9922 0x9c05c80168093 0x9c3318016804f 0x9e0b08290802f))) (q (q (w 0x40d2026c5f90899 0x3c0d590b502ee 0x15e12387e280ab 0xa400b820d0049) (w 0x5c129882c80cb 0x194033c00300be 0x1a4129802480d3 0x205a032c065002e)) (q (w 0x6640324069802e 0xaa4013826280cb 0x20b2013c0ab00b2 0x1d4c3f5405980c6) (w 0x170c03480610e22 0x61444f88a3113a 0x1940018017111e 0x39745344063841a)))) (q (q (q (w 0x23fc734873680d7 0xcf4031406f9202 0x194034829e80c7 0x18e0cc820d00c6) (w 0xa4032c66700b1 0x19c014c0170006 0x19600b800300ca 0x16600b800300b1)) (q (w 0x42640e586711165 0x18c7378695085e 0xc7c03486730e22 0x92033ce970332) (w 0x1ce0328025802e 0x18203bc06704a6 0x144466407f80ce 0x214445e8211118e))) (q (q (w 0x21ba028c0630006 0x39a405187bb0b86 0x9dc79e40838966 0x1d8c493894914e2) (w 0x246c37e853d0ed2 0x1446cc84b30106 0x1c44031807700ce 0x19c05c819900fe)) (q (w 0x5c129889e80a3 0x225a028c05100ce 0x19c00b805104a6 0x19e10d806880a3) (w 0x18c45c8d1f009d 0x94c02c404f8d2a 0x94c012407780ce 0xac2012c07700ce))))) (q (q (q (q (w 0x66402588a304e6 0x227434a805900c2 0x223409b880d077e 0x5c44f8003111e) (w 0x175c01d404b80a2 0x20f44178831106a 0x144001805f1086 0xa60cc802900c6)) (q (w 0x29046b4903110a5 0x184801403b83ba 0x1f2c7eb80310d2a 0x23342e1803b091e) (w 0x229446488bd118e 0x1c42018c0630006 0x19cc818878900d6 0xc0ee8a411ad2))) (q (q (w 0x144012804b0052 0x12c0148031009e 0x12c1298051004a 0x205c05c40258332) (w 0x943388025002e 0x940018158804b 0xee12981848053 0xa60128029002e)) (q (w 0x40c41118e9704a5 0x940c280290356 0xc621404b802e 0x96a025c04b004a) (w 0x26416282a906c6 0x940c280290096 0xc40c2404f802e 0x92018c025002e)))) (q (q (q (w 0xa402580310086 0x940c28253009e 0x15402d4031802e 0xa4018804b00c6) (w 0x5c0c28253004a 0x940c28671004a 0x7ea012c199002e 0x54c1199057168a)) (q (w 0x2647bf80690372 0xa6012817b00ca 0x8dc0ef8aff0635 0x9b42fe8adb0416) (w 0x2182018c02500c6 0xccc01840439936 0xb9401240298052 0xb02014c0290666))) (q (q (w 0x19c403440318506 0x70c03240298052 0x12c338832e8097 0xa401280690006) (w 0x2bfc76340298332 0x17f4172817505da 0x23c25a87c7073a 0x1843888a19084e)) (q (w 0x18c4498849004a 0xa400b889700e6 0x4dc19780248097 0x5c001889d0096) (w 0xc01482528007 0xc01480b88007 0x66401480170076 0x6ea00bc3950007)))))) (q (q (q (q (q (w 0xc65f8bf301ee 0x1b8c0158396804b 0x15243ca900306de 0x1f145e18bf90eca) (w 0x410445e88c310a2 0x230444787411022 0x944648831119a 0x17e4680846908ea)) (q (w 0x66c19983230bee 0x18400240298006 0x844813403b8006 0xae42d58ad11262) (w 0x7d410a82170072 0x1cd42e190651ae6 0x233446088c70906 0x66c01d86e71192))) (q (q (w 0xa601480170006 0x1f2c15c84130a59 0x8e417081d71332 0x230446385c30446) (w 0xa41c38011119a 0x103a014c0030336 0xe2c307864f0c9a 0x1c8c4a78a711da2)) (q (w 0x237c27785c30e42 0x239c475885711c2 0xccc19185f91fee 0xac6d440398006) (w 0x1e2c2138a430032 0x12e2e18bc317f2 0x6415c802b0265 0x111c05e813f05ae)))) (q (q (q (w 0x227c040883f1a92 0x13e00183e90336 0x1254768864d07bd 0x24cc521894f072e) (w 0x6438e87210056 0x206450f80bd09de 0x225c41c88fb10be 0xc1f487410096)) (q (w 0x23e437181228097 0xd94309802b0f2a 0xb5c2b384b30572 0x228c02e8843120a) (w 0x11d402780390096 0xc8c2fc85f708d2 0x66c1998d010e82 0xe6001802907d2))) (q (q (w 0x207c1b8802109dd 0x241c47288ff0043 0x13c01c889d1236 0x17dc68084750e82) (w 0xa41f4819b0666 0x2a40ff40398006 0x11d415f837b0382 0x12e001819b0702)) (q (w 0x20d405e806111b9 0x12c1f48f151126 0x109c01b404f8006 0x2f447a403797d2) (w 0x227c030883f1a92 0x2eea028c00307d2 0x18400c853d084e 0x12cc2fc825f08d2))))) (q (q (q (q (w 0x6201bc003006e 0x20e450f8061017a 0x15600183e9112e 0x6421380ef0245) (w 0xcc8328061042e 0x66c01b88a31086 0x8201bc00300a2 0xdc44e891b120e)) (q (w 0x854027805100aa 0x340437387410e6a 0xe401483e90336 0x42010c0170006) (w 0x2c2a014c003036a 0xa447f88e50966 0x11a423a80710572 0x17dc2fc86fb03ae))) (q (q (w 0x66c199832301d2 0x94c00180210022 0x94c02540218042 0xc23a81c10666) (w 0x48c5258bec8053 0x232441888c1118e 0xde00188bd111e 0xc44981231069)) (q (w 0xc07d81ba8073 0x11413c831a8097 0x124c24c88b100e2 0x642022c0030336) (w 0x1142138c211c26 0x1c744998a430072 0x4fc0b482b907ea 0xedc1dc83d106d6)))) (q (q (q (w 0x6401b804b075e 0x11a401287410cca 0xbdc2fb83211a02 0xa4010819b0666) (w 0x199c01081810006 0x3f4400140218042 0xe61888002806f 0xa022c2710005)) (q (w 0x66c001404f87a2 0x1660b5800280ab 0xa02dc1690005 0x59c001405d82ba) (w 0x18e0a8800280bf 0xa032c3af0005 0xed400140678766 0x1ae1d8800280d3))) (q (q (w 0xa039c3d70005 0x5c1344077876e 0x2061e6800280ff 0xa041c3190005) (w 0xe9c0014089862a 0x23e1ea8002811b 0xa04cc3ab0005 0x32ec001409b868a)) (q (w 0x28e6098002813b 0xa053ccbf0005 0xeb400140a99c72 0x2de37d80028157) (w 0xa05ece410005 0x154400140bf9a02 0x30e66680028183 0xa064cdd30005))))))))) (q (q (q (q (q (q (q (q (w 0x3bd400140df9e16 0x396169800281c7 0xa077cbf30005 0x8fc00140f185ae) (w 0x3ee7f3800281ef 0xa07fc43d0005 0x3cc001410187de 0x40e597800281e7)) (q (w 0xa087cabb0005 0x2ec00141118c1a 0x4600880028177 0xa08cc3230005) (w 0x2494001411b864a 0x48e1ee80028243 0xa096c33b0005 0x33dc001412f99de))) (q (q (w 0x4e66588002826f 0xa0a2c34f0005 0xdb4001414986d6 0x5462238002829f) (w 0xa0a9c2ad0005 0xa3400141578382 0x5e00b80dc82b3 0xa06ecb790005)) (q (w 0x177c001415b8aee 0x2ce059800282bb 0xa0afca270005 0x14001416186fe) (w 0x2460488002800b 0xa0b2ccfb0005 0xe4c00140338066 0x5a64bc800282cf)))) (q (q (q (w 0xa0b5c1bf0005 0x4d4001416d85f2 0x35606a8002826b 0xa0b8c25d0005) (w 0x3a40014173869a 0x5d682a800281d3 0xa0aac1550005 0xb400141779daa)) (q (w 0xe4e08002805b 0x1ce039835d02ed 0x5de01083330235 0x20c209cc13915b5) (w 0x1b8c1fa888f17fa 0x77c09c417f9292 0x52603280770292 0x407485482c300e9))) (q (q (w 0x75c13d859502c2 0x11404183750a32 0x840b581770292 0xccc074404580aa) (w 0x15407980ff029e 0x30409c806480eb 0xbac03a80f101ce 0x114010807580aa)) (q (w 0x10e02187888043 0xb2022c0511191 0x6440ca813f00e2 0x3c2404780e480a3) (w 0x840b6831c8107 0x584052802c811f 0x8402f809f813e 0x5c123408f811e))))) (q (q (q (q (w 0x3960b38416814b 0x23fc0da809b02c1 0x9c03a80110446 0x23c010814500be) (w 0x594127856a8023 0x17c02a809f01e6 0x2fa010c021004f 0x415c0d4407580e6)) (q (w 0x443338020811f 0x8619981728023 0x1540a884f90ad5 0x5342b6409b863a) (w 0x42a416182f6813f 0x4e615080f281d3 0x86417a409b8136 0xbc29941458872))) (q (q (w 0xbf422b8121203a 0x16142c380cd09c6 0x46c012831d0392 0x362c2fb80290022) (w 0x159c19981190526 0x16c19985f701e2 0x22f208dc0550136 0x43441168a03078e)) (q (w 0x12942c285350f3e 0x640bf87950c26 0x194029869e8243 0x20f4719884280a7) (w 0xee40bf81210f2a 0x6400985f900a6 0x4401d8061008a 0xae4014811b027e)))) (q (q (q (w 0x4e04d805501e2 0x1c7405b90f50961 0x1448758933042e 0x1622022d0d102fa) (w 0x17408c861903d2 0x154078817b03ce 0x114116888e80a3 0x308402b4045a1a2)) (q (w 0x1e7c022882d1086 0x1941dc817f0eb2 0x79c02882cd03fe 0x16402d80f10572) (w 0x154014809b027e 0x4400980610032 0x2c05740138236 0x2e9c11d80b30512))) (q (q (w 0x17407890d702f2 0xa418e813901d2 0x2e02a8013001e 0x2a009c05d21ad) (w 0x12c0794045845e 0xbf413e86928097 0x1a6406684e308be 0xa4c02985850b0e)) (q (w 0x362c08c827b0a0e 0x44010805b00aa 0x12c19980450016 0xccc008804b00a2) (w 0x227a005c00b0302 0x10446640218c0a 0x2e013800a8083 0x3fc0ba833315a9)))))) (q (q (q (q (q (w 0x4404a802d01e6 0x4ca013c0550016 0x1b1c3338eb914da 0x81c10188530572) (w 0x3c43ae82b5040a 0xe1c02e805b00b2 0x1540058011012a 0x2e013813f0052)) (q (w 0x19a008c15b21ad 0x17c01340298772 0x21c09e400b8016 0xe00190d6804f) (w 0x227c4648163123d 0x3440828d28808b 0xb4005808304d6 0x3cc02a815102ca))) (q (q (w 0xfca016c00b0172 0xdc4140404b9fca 0x1640ff815680a3 0xcdc016847500b6) (w 0x214a029c0550016 0x5c41dc801903f2 0x1d740fe80650cde 0x2c3c482b51096)) (q (w 0xb402c805b00aa 0x20e40fc88c080af 0x196458880b112e 0x1da403281e90359) (w 0x19bc1dc801902fe 0x5c4096881b0202 0x3c415c805d027e 0xcc0388091005a)))) (q (q (q (w 0x2c02a81cd20ca 0x3b1a019c05300ae 0x39c56d85fd0222 0xcc194802d01e2) (w 0x2a019c00b00aa 0xcc016801302e2 0x2c338800b0172 0x2c09a800b0cc6)) (q (w 0x322005c00b0172 0x204009c6a10bda 0xb6053815f05ea 0xc7400f802b1aed) (w 0xee404680030016 0xac153403384c2 0x1c74025895d0032 0x3ce402288c91a92))) (q (q (w 0xc019883f113e 0x98400583b9011a 0x1ac00982f48007 0x223a001c02d0006) (w 0x36c480188310916 0x261412040138032 0xce16486ed0546 0x1fba022cda31321)) (q (w 0x2c4478221221e 0xdc45bd89e68097 0x14e00582c901ae 0x1da02ac1ed11cd) (w 0xe001856b049e 0x9846338db10089 0x223c46382211062 0x4a022c00b005a))))) (q (q (q (q (w 0x275c1ab86350cca 0x22f46d68fc70dba 0x223c11080451ad6 0xccc0058831118e) (w 0x1fca022c003005a 0x64676808b18ce 0x35f43808a1d0cca 0x2c1648221130a)) (q (w 0x19606b87fc80af 0xf0c0a08143004d 0x287455789ab06d2 0x1c04045886d103e) (w 0x319c01988e500e6 0x90c02b8863120e 0xc13082590aa6 0x9e00580450592))) (q (q (w 0x348400580291479 0xa600582c91afa 0x3c04110808b00c9 0xccc0138d6b0052) (w 0x9e00580450592 0x80400c811d04a1 0x50c07083c30cca 0x26ac49c880d0656)) (q (w 0x3a2c039886d155e 0x1d441218c671126 0xb24001826104b2 0x2264424800b008a) (w 0x2f7444b4029804e 0x1d2457489d11b26 0x35ac4498e8b081a 0x226444e816f0052)))) (q (q (q (w 0xc19980271092 0x9e00580450592 0x257438e8c2b0fc5 0x1141648261130a) (w 0x2c013882d107a 0x15e71e89e68053 0x2b12032c82d0016 0x2e6438e86331262)) (q (w 0x308471e8221131e 0x194033c02b0032 0x20b411080291ad6 0xccc0228027107a) (w 0x319c02a40278016 0x232479c889f107e 0x9e013800b005a 0xa6181836906a1))) (q (q (w 0x9c00dc01b1e7d 0x7a001c02d0006 0x984350831d01b2 0x2c56d85fd05d2) (w 0xac18e401f8666 0xae478f4027803e 0x176c23490ed094a 0x26ec28582610aa6)) (q (w 0x2c56d85fd098e 0x131a016c75b1116 0x30c013802d0116 0x9a016c3330016) (w 0x222c01680c31076 0xc72013c3330006 0x9c00780c30036 0x45418440038006))))))) (q (q (q (q (q (q (w 0x9e59d804a8037 0x28c4518b1b1c69 0x42c3ca889f009e 0x17b4034402d9132) (w 0x15b4027833915fe 0x2a2c0fd40038006 0x2b3402d84751ad6 0x2a419f8cfe808b)) (q (w 0xbc29982b90206 0xac022843b1356 0x98409f80050cca 0x16402d8d6b03f6) (w 0x2cc411086fc8097 0x25c07682a7008a 0x123c36586ff0ebe 0x64c4d586df1266))) (q (q (w 0x98423a89bb027e 0x7ec7c384a50132 0x2c02c805b1ad6 0x6421083ec80ab) (w 0x154038802b15a2 0x2ed423a84590096 0x15609f83330016 0x1c5c29a814b127d)) (q (w 0x1963fe8a090c5a 0x12dc61984690941 0x2a9403290870fb2 0x2c48b88e5103e) (w 0x1b744a7851f0666 0x14332802b0326 0x9840a280ee80cb 0x1a615282a70572)))) (q (q (q (w 0x30c034822100c9 0xac0c986df0dfe 0x17409f800b000a 0x1a82032c05500b6) (w 0x1ce56d85fd0132 0xda41e1804d0be5 0x3cf4164826100a6 0x231c40f8033131e)) (q (w 0x1bfc538800b122e 0xce499871d0dbe 0x4c29382c91679 0x88426482a50c6a) (w 0x17400581af0066 0xccc039806500aa 0x1bfc36e89ff023e 0x4fc00c8bfd0dbe))) (q (q (w 0x6c16f40138006 0x3cf416481b70052 0x36c478088e110ae 0x4c04580851b86) (w 0x24cc4eb86ff0e3a 0x645fe86dd0dbe 0x19402a813f0016 0x4e199800300e6)) (q (w 0x6e00581ed1191 0x1ed400d82c9004d 0xcc11082a50cca 0x64c36f86ff038a) (w 0x4fc00580130056 0x1cc032805500ba 0x1282009c3330006 0x3e1c4c684a51dce))))) (q (q (q (q (w 0x16c3ae8475008a 0x185200dc83f00b2 0x2a420282b90f52 0x2042e1848906ce) (w 0x9c3328842804f 0x283c3c5801b106a 0x1cc034883f12ba 0xccc002802b00b6)) (q (w 0x4c41e82210006 0x262c309401b8016 0x98425285f9130a 0x11d46b58f870be2) (w 0x20c41108056804f 0xb2401380670016 0x164039875d107e 0x20f400d883100b6))) (q (q (w 0xc199800b0026 0x6e19980728027 0x1fac44b8f751145 0x2a40a583670a8e) (w 0xa8c22e82b90f8e 0x1bfc012826104b2 0xac44981930dbe 0x5bc09f80050096)) (q (w 0x16402d884b0016 0xb417a8158804b 0x2c44f82c9113a 0x225c03c88a2804f) (w 0x159426680991662 0x2e244f080191ad6 0x9c038802b1d16 0x227c02d8025111e)))) (q (q (q (w 0x4c44e882d0036 0xe00183330016 0x4e0f981f110a1 0x14542528cc70ad1) (w 0x20e42a28ae30b0a 0x12ac3378837008e 0x290c41d85fd106a 0x168c39289cb0e3a)) (q (w 0x5c441881cf1bf2 0x132c5148c2c8037 0x19bc41b80471072 0x962fe81711062) (w 0x32446e38e371f5d 0x9441a801b1b1e 0x2b9c2d187251396 0x2c0e7883b1bf2))) (q (q (w 0x6e00181711062 0x1f8c3cf83851e9d 0x20fc421866f106e 0xc0b888310036) (w 0x6e00186630016 0x3ae2012d0cf052d 0x9e7d78cb3009e 0x402014c5a107e5)) (q (w 0x26f413083b90222 0x168c01382b90546 0x1b7c49986ff0e3a 0x19bc00c811f19da) (w 0x9e2fe81cf0016 0xb60b88faf0079 0x11a424a84a50091 0xae415182610bea)))))) (q (q (q (q (q (w 0x1b7c37f89cf005a 0x22f4337801919da 0xc0b8800b004e 0x9e2fe81cf0036) (w 0x32cc0278fd91df9 0x2c013808b1b22 0x198c0e7801b0006 0x19bc00140278006)) (q (w 0x19f42a0824a805b 0x18b4181891f0cfe 0x47c6d38a5f131e 0x24cc38e86dd129e) (w 0x2c6c226403399da 0x3cf449c83b904fe 0x35241b883690592 0x24cc538871d0066))) (q (q (w 0x47c67681af0dbe 0x5c42d2802d0032 0x2c013801b0006 0x369c1c287ee807b) (w 0x233401680191676 0x6c0018171007a 0x47c13281b2807b 0xac1fb80190e42)) (q (w 0x36c43da88eb1e2a 0xc0b8803d0116 0x9e00580270036 0x9c015c6630005) (w 0xf66718aca804f 0x129424789eb0c26 0x89c7c380971182 0x1b7c5388297004a)))) (q (q (q (w 0x232408f849119da 0x1c4012404582e2 0x23340058045004b 0x9c001833d02e2) (w 0x6c01680190056 0x169455c8032808b 0x1bfc00980450056 0x6400d8ced0dbe)) (q (w 0x2c0018171005a 0xcf40138003004a 0x403f401b804e 0x1ab437886f90456) (w 0x24e4122837904fe 0x67a38a5f137a 0x227c164866f1a0e 0x223c44c88490b4a))) (q (q (w 0x2c44988a302e2 0x37cc2d88072804f 0x2c00082b905d2 0x9c3378d070b4a) (w 0x20b400588931d16 0x5c444788991092 0x6c01588a30006 0x13dc01e8a1a804f)) (q (w 0xb447c38897094a 0x8c3b48795052e 0x2124416800b0592 0x228c0b8888f1132) (w 0x9c33780190056 0x227a011c01b0006 0x6c0138023067a 0xe0018027004a))))) (q (q (q (q (w 0xa00dc037017d 0x19cc00140238ce2 0x9e6cc88de804b 0x72a015c6670005) (w 0x233446088bf0a7a 0xb646388c9117a 0x284a019c06f1209 0x39a40198365065a)) (q (w 0x2c06e80890116 0xe1c016800b004e 0x3ca46478c94804f 0xfca019c7490eb2) (w 0x103201bc3790782 0x50c12880370582 0x1b8c7e38193022e 0x104400a80331292))) (q (q (w 0x23d465e89171042 0x219c6e188e7123e 0x27401680271216 0xc1c3800b0036) (w 0x5601580250046 0x11a425282cf0b09 0x26c2013cf291b26 0x22fc01387490dc6)) (q (w 0x2c46388bd1b62 0x1612016c003070e 0x18542fc84a5071e 0x170c0858795214e) (w 0xb2447c88f311de 0x246c6a580008067 0x22c1648863120e 0x1e2c16340018016)))) (q (q (q (w 0x9c3a48a430216 0xd2404580330002 0x1072000c00b0592 0x239447588dd0b86) (w 0x8c005802d0002 0x54001802b004a 0x42c7e483a48003 0x245c01387490dc6)) (q (w 0x370c47388c911ea 0xc1c380011216 0x5401280230016 0x20dc3a987e28003) (w 0x199c42186730b86 0x20c441f8023107a 0x40058003070e 0x3ca44ea82a28003))) (q (q (w 0x98417488bf0572 0x2b6c039867308d2 0xe1c45e800b1376 0x36c41c388c70666) (w 0x2c0008003070e 0x1aa00ac02b0046 0x12941dc89550182 0x98415c8f1f155e)) (q (w 0x2b6c03982e908d2 0x96445800b1376 0x9e00583330116 0x3bf4016c0c101c5) (w 0x1a846c886308067 0x98415c803305e6 0x2b6c03985fd05d2 0x4001888b004e)))))))) (q (q (q (q (q (w 0x2c01183330056 0xb471b4015802a 0x941748d9105e6 0xc1c3883100e6) (w 0xac0058015106a 0x401183331116 0xe1c09888c08003 0xc1068000802b)) (q (w 0x6ac00280108003 0x479f8001001e 0x4617986248007 0x400780050005) (w 0xe0fd81508003 0x8e33386650031 0x6940d1802f0161 0x6a2013c1ef004b))) (q (q (w 0xae00580b11aaa 0x42dc108853f1741 0x147c46090030fde 0xce07a810e805b) (w 0xf60b48dd100d5 0xb2401e824f021d 0x6a4038803d0072 0x3e401682c90066)) (q (w 0x198c011800b0006 0x43a016c0010246 0x17b42858419061e 0xb400481510ada) (w 0x8c28f80011706 0x7ba011c00100be 0x4012802b02a6 0x1d40f7402b8016)))) (q (q (q (w 0x8e3338022805b 0x2c400181270351 0xce00081230016 0xe00081230005) (w 0x11601180399efa 0x11486580b51659 0x402f80230002 0x392011c023041a)) (q (w 0x8c022c0010356 0x11e03184168047 0x42dc868832712c5 0x2334405853d0ebe) (w 0x8c460888f0422 0x224c4a7806c8093 0x249c38e872111d6 0xb2472f90d121ea))) (q (q (w 0x225c01a87f68097 0x43d40258721120a 0x8c02482c91cbe 0x6201ac00b01f2) (w 0xd60018035025e 0x6473490d10195 0x3540d481090256 0x23044478211119a)) (q (w 0x7ba024c0091192 0xd7c026c1a30036 0x122027c0010256 0x397c0d9404b8096) (w 0xa8c03881a90212 0x263c38e872112ba 0x12c4828a1f112e 0x2c164804f0032))))) (q (q (q (q (w 0x54413080230092 0x12e00080350012 0x13e011804f0069 0x15cc87a80370061) (w 0x3ea407e826f0aea 0x219c48582dd0ffe 0x32f400d8821123e 0x24046a4804f0032)) (q (w 0x124005804b11ce 0x319c0008023006a 0x5200dc00100be 0x5600d80230ce2) (w 0xf40b48071011d 0x40058cb902ea 0x3e404e876c8063 0x6c00580310592))) (q (q (w 0xd0c0264015802a 0x8c00080150252 0x19c402140158036 0x402f80148037) (w 0x10043f94015808a 0xbcc2af40239e02 0x35540b4820901c6 0x822018c00d0002)) (q (w 0xc40d481a3018a 0x54006802b0002 0x2f44aa855e8063 0x8242fe8adb09aa) (w 0xc60188002806b 0x28fc0d48e9f0161 0x156a01bc00d024e 0xac2fe8b83163e)))) (q (q (q (w 0xc00680150002 0xc400a8037063a 0x3600580010006 0x2c03a8035004d) (w 0x3400a800715da 0x19bc00f40078002 0x4ac00081a900e2 0x8d421b401f8002)) (q (w 0x2b4107861b09c2 0x2c174831d038e 0x17bc2398259002a 0x7c00481510ada) (w 0x1e0038015001a 0x7bc2a980c712a9 0x5a407b828b0352 0x3ec36c812501a6))) (q (w 0x199c005801b02ea 0x401681a2801b 0x32e400681290686 0x1e00380150002) (w 0x540008cb90019 0x17c6338006801b 0x78002 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1294451),(1,819739804375761011),(2,1753281),(3,123158188154912),(5,46),(6,67707446821769346223751283),(7,1761313),(8,8892393620597372166289),(9,1360219041746509859),(10,131956429291635),(11,103669853657478479409840153),(12,14362787926),(14,8265073695708532564001),(16,931005871798895174687811633206),(17,6288116491816483782662843024138262),(18,62265583384414002365939759),(20,1441284376272240672),(25,64987363682584490717266035),(28,932345188759683187),(29,1581170),(30,440754714468814994443537219598),(31,710640149700285549333606301718),(32,6937198172229487595758117332713527),(35,1008911880318836769),(40,299607786041963093164753674254),(47,1302683),(48,1761394),(59,11946770586),(61,1117025213840277618),(64,1581245),(79,1117009267297304691),(80,1695827),(82,36574212292842992492085273),(85,6936809037711749038195),(88,7600707155339020124207),(92,1892466),(93,15100805279),(103,105563720646689),(109,708186330525489717430808944659),(111,16376496321),(117,963880281756033139),(131,10552469903117176274975),(155,14094516383),(157,103669853607938883508887577),(163,124255552659595),(168,819748601005752435),(170,12147990675),(174,12684869665),(175,12953469082),(180,11946770591),(186,100617327558790),(192,2039922),(194,12214255649),(198,132505379938449),(245,1008911876157349921),(253,94018043199622),(262,1695927),(275,62566375714019892261019670),(276,91277921235013572783104045),(292,34155954825249060334985233),(297,1499250),(300,1417387),(306,1117005963258945614),(320,26296202859673312393682958),(350,614090803521236674385374011439),(366,1080963973643952151),(369,1080963428250681391),(378,819754100241612915),(395,14942074387581001416719),(406,1103499570611110003),(409,15436898419),(414,1974479),(419,490943492311810092),(421,15839436914),(431,968361341395017863),(446,123709286490257),(451,1581239),(453,911198830801286066893874798640),(522,31133418915283602346598425),(523,123158188490785),(538,594279228830492691171216851059),(543,1103481976277581939),(545,16442933362),(546,36574286084320138245832736),(576,14295728242),(577,105562713768000),(583,1080969473349263407),(637,123709622509772),(681,98967590625448),(750,8892393607402762928297),(808,36574175471421784959868953),(871,3449113),(974,222109201236019),(975,117659959279639),(1093,16175087789),(1171,279803768576604373966018437152),(1177,3383583),(1183,1117019166458298457),(1184,8486047271590759768153),(1191,3449209),(1198,3383599),(1223,11806425149669892284448),(1230,1013423728900579470),(1253,3514721),(1270,3383607),(1272,2629943),(1275,195611453197918226425913270294),(1282,3383639),(1300,1116979574979878942),(1311,118208238706835),(1322,12618009843414642122777),(1327,19647110820264355939139598),(1336,3481969),(1393,1999089),(1438,8855473096552094556231),(1473,1679514),(1520,1116992769119412278),(1552,8486430102296889712670),(1554,299615645461891771489036132384),(1558,596758433233301074223644999712),(1565,34155991687204313848217632),(1587,1695898),(1628,1302667),(1706,98416425255046),(1708,5030631862445970944704149973303328),(1724,116009148244110),(1740,5030631862445306370962464950312992),(1761,8855364983772758269967),(1792,968383331963191431),(1844,136354475982937),(1861,7600878300365559554063),(1895,1117010367546597430),(1936,9150620988537844391975),(1948,8855473083357954695207),(1951,123158188507169),(1957,2398328957001978265617),(2019,10551893420373096783894),(2084,106394622792125094088638496),(2091,824252750724522122),(2112,1035945570160394329),(2149,932332544376094855),(2150,968387730009702535),(2152,136352328237113),(2155,105563720744993),(2170,11807033199941621514272),(2172,8486322008206566809616),(2179,72544035498842526474166311),(2191,255039526444008785631066185750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2539143 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (q (w 0x136c2e980110aa5 0x9642f680eb02aa 0x3d40b48417026e 0x32e400180251aaa) (w 0x3c00a800b001a 0x6ac0d181a5005e 0x1772006c001000e 0x4dc07585ed09b6)) (q (w 0x105c0aa855305e6 0x355403b81fb01ea 0xccc4458147004a 0x3c00a800b001a) (w 0x6ac0d181a5005e 0x40238001000e 0x740d2400d800e 0x1c00680470356))) (q (q (w 0x76c51f40078002 0xe1c00180010066 0xbd2006c007000a 0x57c055840305c6) (w 0x241af83870102 0x1c000800d0016 0x57c21f80de801f 0x1c00783870bfa)) (q (w 0x692006c00d0012 0x34002400f8126 0x36000805f000e 0x433400383870071) (w 0x402f8001001a 0x68a002c007000a 0x3d4003c0b103ba 0x2c001856b1af2)))) (q (q (q (w 0xe0008cb9000a 0x1dc82b80070351 0x2c65c800302ea 0xe4001c0050002) (w 0x27a001c003041a 0x2e0c27d853309e2 0x199400481511c02 0xc00280010256)) (q (w 0x360ee800e800f 0x15aa007c4350ad5 0x3c2fe869b065a 0x340048007001f) (w 0x319c00080050006 0x24339800e800f 0x1c09490cb001a 0x17c00080050006))) (q (q (w 0xe0c080018002 0x182002c00104a5 0x405c40078002 0x227c79c82808013) (w 0x3664493883f1b86 0x3cfc8688d59057a 0x1c00c8e690172 0x3600180010016)) (q (w 0x22f43f78415118d 0xa2007c8311182 0x467e389330e3a 0x3084421801714a9) (w 0x563f18839105a 0x23ac1a5818d1859 0x547a580110f9e 0x1e7c7348009001e))))) (q (q (q (q (w 0x342fe80070032 0x4344000800b1e7e 0x43488f400d8006 0x20c444788bd118e) (w 0x441c52f400f8fde 0x9945f0808b13ee 0x22c01140119452 0x1c7452f89ed1d16)) (q (w 0x14200ac98f0592 0x370c48f889f1e72 0x30944214015802a 0x4400a883f107a) (w 0xdf2007d0d1001e 0x435c067815d0902 0x1ec00740118002 0x1c00c879f0022))) (q (q (w 0x4005800d0012 0x3600082530006 0x1fbc463813b0081 0x6400188cd0172) (w 0x223c0058001000e 0x8a4451400f800a 0x14242288941068e 0x249c1c58c3b127e)) (q (w 0x257416490490966 0x272c3918a710e3a 0x247a00ac98f0e4a 0x227c3ff8b3d014a) (w 0xaf40008d99002a 0x2e415e81eb0016 0xc86880070032 0x56005800f0002)))) (q (q (q (w 0x54000844315c5 0xf200ac00d00be 0xd5417f90f900fa 0x17c00583530046) (w 0x1ff412487bc802f 0x6e16e81130fe6 0x6c87a89f1002d 0x34868800f091e)) (q (w 0x77405d40178016 0x40308019002e 0x3400a80030012 0x54000806100f6) (w 0x6ac05d40178006 0x3600a800d002e 0x3b3c612807b113d 0x228c0c2800b00c2))) (q (q (w 0x3400080b9113a 0x54007800321a2 0xfc0834005800a 0x223c460853f0906) (w 0x1e7c00c88310fde 0x36000800504a6 0x1c7450280a10a45 0x89c48f400f8032)) (q (w 0xaf4007898f107e 0x4344734879f0032 0x94c005800d0006 0x1c00280090002) (w 0x231c32888cc801b 0x3e3f7888f1192 0x297c06d83170f39 0x20f43fe85230a0a)))))) (q (q (q (w 0x3c841109081088a 0x4c010835306aa 0x27b4502894f0d9e 0x1c74390893312ba) (w 0x3c3cf82c9131e 0x2672009c01921a2 0x1443ed842100e2 0x247c79c8f4b014a)) (q (w 0x4c41f889f0ffe 0x3400190d1001e 0x2c00380190f3e 0x14004800104a6) (w 0x3cfa001c005067a 0x319a001c0030022 0xe002800300be 0x180010075))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h61 h76 h95 h97 h109 h110 h117 h123 h126 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539143 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3937 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 (R Z900 u2 2) 18),(R Z1653 u95 95),(R u117 Z2783 117)⟩,⟨⟨Z315,Z4026,Z315,Z315⟩,(R u18 Z1083 18),(R u34 Z1916 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R Z484 u2 2),Z4137,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1236,(R u34 Z2119 34),Z3542⟩,⟨(R Z721 u110 110),Z1414,(R (R Z2459 u47 47) u64 64),Z3794⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3957,(R u1 Z101 1),(R u1 Z101 1)⟩,Z935,Z1746,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z341,Z4047,Z341,Z341⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2009 u111 111) u119 119),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z532,Z4165,Z532,Z532⟩,Z1288,(R (R Z2191 u47 47) u59 59),Z3616⟩,⟨(R Z772 u111 111),(R u61 Z1466 61),(R u98 (R u82 Z2586 82) 98),Z3854⟩⟩,⟨⟨⟨Z159,Z3978,Z159,Z159⟩,Z967,(R Z1795 u97 97),Z2948⟩,⟨⟨Z382,Z4070,Z382,Z382⟩,Z1187,Z2040,Z3363⟩,⟨Z619,(R u82 Z1331 82),Z2231,Z3680⟩,⟨Z788,Z1512,Z2647,Z3897⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4000,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1023,(R u98 Z1838 98),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R u1 Z417 1),Z4106,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1215,Z2059,Z3465⟩,⟨(R u109 Z657 109),(R u123 Z1383 123),(R Z2273 u76 76),Z3760⟩,⟨Z817,(R u126 Z1542 126),Z2694,(R Z3918 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3942,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z906 82),(R (R Z1657 u95 95) u128 128),(R u126 Z2794 126)⟩,⟨⟨Z319,Z4031,Z319,Z319⟩,(R u82 Z1103 82),(R u98 Z1937 98),(R u123 Z3107 123)⟩,⟨⟨Z512,Z4142,Z512,Z512⟩,Z1251,(R u34 Z2128 34),Z3560⟩,⟨Z726,Z1433,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3962,(R u65 Z116 65),(R u65 Z116 65)⟩,Z940,Z1764,(R u61 Z2917 61)⟩,⟨⟨Z345,Z4053,Z345,Z345⟩,Z1158,Z2014,Z3318⟩,⟨Z555,(R u18 Z1297 18),(R u123 Z2199 123),Z3620⟩,⟨(R (R Z776 u95 95) u111 111),Z1479,(R (R Z2615 u55 55) u59 59),Z3862⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3983,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z981 18),(R u34 Z1801 34),(R Z2963 u125 125)⟩,⟨⟨Z395,Z4075,Z395,Z395⟩,Z1191,Z2044,Z3412⟩,⟨Z632,Z1341,Z2240,Z3688⟩,⟨Z792,Z1528,Z2664,Z3902⟩⟩,⟨⟨⟨Z262,Z4010,Z262,Z262⟩,(R Z1048 u53 53),Z1852,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u1 Z426 1),Z4111,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1222,Z2067,Z3491⟩,⟨(R u109 Z663 109),Z1395,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3764⟩,⟨(R Z824 u76 76),Z1606,(R u117 Z2732 117),(R Z3922 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3946,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z912 82),(R u34 (R u1 Z1669 1) 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z330,Z4036,Z330,Z330⟩,(R u82 Z1114 82),Z1958,Z3117⟩,⟨⟨Z521,Z4148,Z521,Z521⟩,Z1267,(R u34 Z2137 34),Z3577⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1445 u76 76),(R u117 Z2525 117),Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3966,(R u65 Z126 65),(R u65 Z126 65)⟩,Z950,Z1777,(R u61 Z2929 61)⟩,⟨⟨Z349,Z4058,Z349,Z349⟩,(R Z1178 u119 119),Z2018,Z3325⟩,⟨(R Z561 u76 76),(R u18 Z1306 18),(R u123 Z2216 123),Z3639⟩,⟨Z780,(R (R Z1496 u95 95) u125 125),(R u123 Z2622 123),Z3866⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3987,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z997 82),(R u34 Z1813 34),(R Z2990 u62 62)⟩,⟨⟨Z401,Z4081,Z401,Z401⟩,Z1199,Z2051,Z3437⟩,⟨Z647,(R (R Z1363 u31 31) u59 59),Z2252,Z3716⟩,⟨Z796,(R u126 Z1533 126),Z2673,Z3907⟩⟩,⟨⟨⟨Z300,Z4014,Z300,Z300⟩,(R u117 Z1058 117),(R u117 Z1881 117),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u65 Z443 65),Z4117,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1226,(R u109 Z2091 109),Z3498⟩,⟨Z677,Z1401,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3773⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1628 u31 31) u64 64),(R (R (R u117 Z2747 117) u119 119) u125 125),(R Z3926 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3952,(R u1 Z90 1),(R u1 Z90 1)⟩,Z922,(R u98 Z1736 98),Z2901⟩,⟨⟨Z334,Z4042,Z334,Z334⟩,(R u82 Z1121 82),(R (R Z1984 u47 47) u55 55),(R u126 Z3221 126)⟩,⟨⟨Z528,Z4155,Z528,Z528⟩,Z1280,(R u98 Z2157 98),Z3602⟩,⟨Z751,(R u61 Z1454 61),(R u34 (R u18 Z2560 18) 34),Z3842⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3972,(R u65 Z130 65),(R u65 Z130 65)⟩,Z961,Z1789,(R u123 Z2940 123)⟩,⟨⟨Z353,Z4063,Z353,Z353⟩,Z1182,Z2025,Z3335⟩,⟨Z580,(R u82 Z1323 82),Z2226,Z3661⟩,⟨Z784,Z1500,(R u123 Z2634 123),Z3875⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3994,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1009 82),(R u98 Z1827 98),(R u126 Z3003 126)⟩,⟨⟨Z406,Z4097,Z406,Z406⟩,Z1211,Z2055,Z3460⟩,⟨Z652,Z1370,Z2261,Z3724⟩,⟨Z807,Z1538,Z2690,Z3912⟩⟩,⟨⟨⟨Z308,Z4020,Z308,Z308⟩,(R u117 Z1069 117),(R u117 Z1894 117),Z3091⟩,⟨⟨(R u65 Z450 65),Z4122,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1230,(R u109 Z2103 109),Z3517⟩,⟨Z705,Z1407,Z2435,Z3789⟩,⟨(R u82 (R u65 Z859 65) 82),Z1643,Z2753,(R Z3932 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3938 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z901 82),(R (R Z1654 u95 95) u128 128),(R u126 (R u117 Z2787 117) 126)⟩,⟨⟨Z316,Z4027,Z316,Z316⟩,(R u18 Z1089 18),(R u34 Z1917 34),(R u123 Z3099 123)⟩,⟨⟨Z491,Z4138,Z491,Z491⟩,Z1239,(R u34 Z2122 34),Z3543⟩,⟨(R Z722 u110 110),Z1421,(R (R Z2460 u47 47) u64 64),Z3800⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3958,(R u1 Z102 1),(R u1 Z102 1)⟩,Z936,Z1751,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z342,Z4048,Z342,Z342⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2010 u111 111) u119 119),(R u126 (R (R Z3228 u110 110) u125 125) 126)⟩,⟨Z534,(R u18 Z1290 18),(R (R Z2193 u47 47) u59 59),Z3617⟩,⟨(R (R Z773 u95 95) u111 111),(R u61 Z1467 61),(R u98 (R u82 Z2587 82) 98),Z3858⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3979,(R Z165 u2 2),(R Z165 u2 2)⟩,Z970,(R Z1796 u97 97),(R u123 Z2952 123)⟩,⟨⟨Z383,Z4071,Z383,Z383⟩,Z1188,Z2041,Z3395⟩,⟨Z620,(R u82 Z1332 82),Z2233,Z3683⟩,⟨Z789,Z1514,Z2652,Z3899⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4005,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1025,(R u98 Z1839 98),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R u1 Z420 1),Z4107,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1216,Z2060,Z3467⟩,⟨Z658,(R u123 Z1387 123),(R Z2274 u76 76),Z3761⟩,⟨Z818,(R u126 Z1545 126),Z2696,(R Z3919 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3943,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z907 82),(R u34 (R u1 Z1663 1) 34),Z2859⟩,⟨⟨Z320,Z4032,Z320,Z320⟩,(R u82 Z1107 82),(R u98 Z1943 98),Z3111⟩,⟨⟨Z513,Z4145,Z513,Z513⟩,Z1259,(R u34 Z2131 34),Z3561⟩,⟨Z735,Z1438,(R (R Z2486 u111 111) u128 128),Z3826⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3963,(R u65 Z117 65),(R u65 Z117 65)⟩,Z941,Z1765,(R u61 Z2918 61)⟩,⟨⟨Z346,Z4054,Z346,Z346⟩,Z1161,Z2015,Z3321⟩,⟨Z556,(R u18 Z1299 18),(R u123 Z2204 123),Z3632⟩,⟨Z777,Z1481,(R (R Z2616 u55 55) u59 59),Z3863⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3984,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z983 18),(R u34 Z1802 34),Z2965⟩,⟨⟨Z396,Z4076,Z396,Z396⟩,Z1192,Z2045,Z3417⟩,⟨(R Z643 u45 45),Z1343,Z2241,Z3699⟩,⟨Z793,Z1529,Z2665,Z3903⟩⟩,⟨⟨⟨Z275,Z4011,Z275,Z275⟩,Z1051,Z1856,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u65 Z434 65),Z4112,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1223,Z2068,Z3493⟩,⟨(R u109 Z664 109),Z1398,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3765⟩,⟨(R Z825 u76 76),Z1617,(R u117 Z2733 117),(R Z3923 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3947,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z914 82),(R u34 Z1723 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z331,Z4038,Z331,Z331⟩,(R u82 Z1115 82),(R (R Z1979 u47 47) u55 55),(R Z3123 u128 128)⟩,⟨⟨Z522,Z4149,Z522,Z522⟩,Z1268,(R u98 Z2145 98),Z3578⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1446 u76 76),(R Z2538 u97 97),Z3831⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3967,(R u65 Z127 65),(R u65 Z127 65)⟩,Z951,Z1779,(R u61 Z2930 61)⟩,⟨⟨Z350,Z4059,Z350,Z350⟩,(R (R Z1179 u95 95) u119 119),Z2019,Z3327⟩,⟨(R Z562 u76 76),(R u82 Z1316 82),(R Z2218 u111 111),Z3641⟩,⟨Z781,(R (R Z1497 u95 95) u125 125),Z2624,Z3868⟩⟩,⟨⟨⟨Z218,Z3988,Z218,Z218⟩,(R u82 Z998 82),(R u34 Z1814 34),(R u126 Z2992 126)⟩,⟨⟨Z402,Z4085,Z402,Z402⟩,Z1200,Z2052,Z3439⟩,⟨(R u109 Z648 109),(R (R Z1364 u31 31) u59 59),Z2254,Z3719⟩,⟨Z797,Z1534,Z2679,Z3909⟩⟩,⟨⟨⟨Z302,Z4017,Z302,Z302⟩,Z1063,(R u117 (R u109 Z1886 109) 117),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R u65 Z446 65),Z4118,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1227,(R u109 Z2096 109),Z3500⟩,⟨Z692,Z1403,Z2342,Z3774⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1629 u31 31) u64 64),(R (R (R u117 Z2748 117) u119 119) u125 125),(R Z3928 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3953,(R u1 Z92 1),(R u1 Z92 1)⟩,Z924,(R u98 Z1739 98),Z2904⟩,⟨⟨Z335,Z4043,Z335,Z335⟩,Z1129,Z1988,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z529,Z4156,Z529,Z529⟩,Z1282,(R u98 Z2158 98),Z3613⟩,⟨Z752,(R u61 Z1456 61),(R u34 (R u18 Z2561 18) 34),Z3847⟩⟩,⟨⟨⟨Z139,Z3974,Z139,Z139⟩,Z962,Z1790,(R u123 Z2941 123)⟩,⟨⟨Z377,Z4065,Z377,Z377⟩,Z1184,Z2028,Z3337⟩,⟨Z588,(R u82 Z1325 82),Z2228,Z3665⟩,⟨Z785,Z1501,(R u123 Z2635 123),Z3881⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3995,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1010 82),(R u98 Z1828 98),(R u126 Z3004 126)⟩,⟨⟨(R u1 Z411 1),Z4099,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1212,Z2056,Z3462⟩,⟨(R u109 Z653 109),(R u123 Z1371 123),Z2266,Z3745⟩,⟨Z811,(R u126 Z1539 126),Z2691,Z3914⟩⟩,⟨⟨⟨Z309,Z4022,Z309,Z309⟩,Z1070,(R u117 (R u109 Z1898 109) 117),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4133,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1231,(R u109 Z2109 109),Z3536⟩,⟨Z718,Z1411,Z2446,Z3791⟩,⟨(R u82 (R u65 Z862 65) 82),Z1644,(R (R Z2778 u53 53) u62 62),(R Z3933 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3940,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z902 82),(R (R Z1655 u95 95) u128 128),(R u126 (R u117 Z2788 117) 126)⟩,⟨⟨Z317,Z4028,Z317,Z317⟩,(R u18 Z1094 18),(R u34 Z1922 34),(R u123 Z3100 123)⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4139,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,Z1247,(R u34 Z2125 34),Z3553⟩,⟨(R Z723 u110 110),Z1425,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3813⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3959,(R u1 Z103 1),(R u1 Z103 1)⟩,Z937,Z1752,(R Z2911 u128 128)⟩,⟨⟨Z343,Z4050,Z343,Z343⟩,(R (R Z1154 u31 31) u55 55),Z2011,(R (R u126 (R Z3229 u110 110) 126) u128 128)⟩,⟨Z550,(R u18 Z1293 18),(R (R Z2195 u47 47) u59 59),Z3618⟩,⟨(R (R Z774 u95 95) u111 111),(R Z1468 u31 31),Z2594,Z3860⟩⟩,⟨⟨⟨Z173,Z3981,Z173,Z173⟩,(R u18 Z972 18),Z1799,(R u123 Z2953 123)⟩,⟨⟨Z387,Z4072,Z387,Z387⟩,Z1189,Z2042,Z3397⟩,⟨Z621,(R u82 Z1334 82),Z2235,Z3684⟩,⟨Z790,(R Z1525 u62 62),Z2654,Z3900⟩⟩,⟨⟨⟨Z249,Z4006,Z249,Z249⟩,Z1026,(R u98 Z1840 98),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R u1 Z421 1),Z4108,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1217,Z2063,Z3488⟩,⟨(R u109 Z659 109),(R Z1388 u95 95),(R Z2275 u76 76),Z3762⟩,⟨Z819,(R u126 Z1546 126),Z2697,(R Z3920 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3944,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z909 82),(R u34 (R u1 Z1666 1) 34),Z2878⟩,⟨⟨Z328,Z4034,Z328,Z328⟩,(R u82 Z1109 82),(R u98 Z1944 98),Z3112⟩,⟨⟨Z518,Z4146,Z518,Z518⟩,Z1260,(R u34 Z2134 34),Z3572⟩,⟨(R Z745 u31 31),(R Z1443 u76 76),Z2488,Z3828⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3964,(R u65 Z118 65),(R u65 Z118 65)⟩,Z948,Z1769,(R u61 Z2919 61)⟩,⟨⟨Z347,Z4056,Z347,Z347⟩,(R Z1176 u95 95),Z2016,Z3323⟩,⟨Z557,(R u18 Z1303 18),(R u123 Z2210 123),Z3633⟩,⟨Z778,Z1490,(R (R Z2619 u55 55) u59 59),Z3864⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3985,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z985 18),(R u34 Z1811 34),Z2968⟩,⟨⟨Z399,Z4077,Z399,Z399⟩,Z1196,Z2046,Z3422⟩,⟨Z645,Z1349,Z2242,Z3704⟩,⟨Z794,(R u126 Z1530 126),Z2670,Z3904⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4012,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u117 Z1053 117),(R (R Z1877 u45 45) u53 53),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u65 Z440 65),Z4115,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1224,Z2080,Z3495⟩,⟨Z665,Z1399,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3769⟩,⟨(R Z826 u76 76),Z1623,(R u117 Z2736 117),(R Z3924 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3949,Z88,Z88⟩,(R u82 (R Z916 u66 66) 82),(R u34 (R Z1729 u2 2) 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z332,Z4039,Z332,Z332⟩,(R u82 Z1119 82),(R (R Z1982 u47 47) u55 55),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z524,Z4150,Z524,Z524⟩,Z1273,(R u98 Z2151 98),Z3579⟩,⟨(R (R Z749 u31 31) u47 47),Z1447,(R u34 (R u18 Z2551 18) 34),Z3832⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3969,(R u65 Z128 65),(R u65 Z128 65)⟩,Z953,Z1781,(R u61 Z2931 61)⟩,⟨⟨Z351,Z4061,Z351,Z351⟩,(R (R Z1180 u95 95) u119 119),Z2020,Z3328⟩,⟨(R Z563 u76 76),(R u82 Z1319 82),Z2223,Z3642⟩,⟨Z782,(R Z1498 u125 125),(R u123 Z2628 123),Z3869⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3991,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1000 82),(R u34 Z1815 34),(R u126 Z2997 126)⟩,⟨⟨Z403,Z4091,Z403,Z403⟩,Z1202,Z2053,Z3445⟩,⟨Z650,(R (R Z1366 u31 31) u59 59),Z2255,Z3721⟩,⟨Z805,(R u126 Z1535 126),Z2680,Z3910⟩⟩,⟨⟨⟨Z303,Z4018,Z303,Z303⟩,(R u117 Z1064 117),(R u117 (R u109 Z1892 109) 117),(R u123 Z3068 123)⟩,⟨⟨(R u65 Z447 65),Z4120,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1228,(R u109 Z2097 109),Z3505⟩,⟨Z700,Z1404,Z2344,Z3784⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1630 u31 31) u64 64),(R (R (R u117 Z2750 117) u119 119) u125 125),(R Z3929 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3954,(R u1 Z99 1),(R u1 Z99 1)⟩,Z926,(R u98 Z1740 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z336,Z4044,Z336,Z336⟩,Z1130,(R (R Z2005 u111 111) u119 119),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z530,Z4162,Z530,Z530⟩,Z1285,(R Z2166 u110 110),Z3614⟩,⟨Z755,(R u61 Z1457 61),(R u98 (R u82 Z2577 82) 98),Z3848⟩⟩,⟨⟨⟨Z146,Z3975,Z146,Z146⟩,Z965,Z1791,(R u123 Z2942 123)⟩,⟨⟨Z378,Z4067,Z378,Z378⟩,Z1185,Z2031,Z3339⟩,⟨Z590,(R u82 Z1328 82),Z2229,Z3668⟩,⟨Z786,Z1502,(R u123 Z2640 123),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3996,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1011 82),(R u98 Z1836 98),(R u126 Z3010 126)⟩,⟨⟨(R u1 Z414 1),Z4103,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1213,Z2057,Z3463⟩,⟨(R u109 Z654 109),Z1381,Z2270,Z3756⟩,⟨Z812,Z1540,Z2692,Z3915⟩⟩,⟨⟨⟨Z310,Z4023,Z310,Z310⟩,(R u18 Z1077 18),(R u34 Z1910 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z471,Z4134,Z471,Z471⟩,Z1234,(R Z2114 u97 97),Z3539⟩,⟨(R Z719 u110 110),Z1412,(R (R Z2456 u47 47) u64 64),Z3792⟩,⟨(R u82 (R u65 Z864 65) 82),Z1646,(R u126 (R u117 Z2781 117) 126),(R Z3934 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3941,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z903 82),(R (R Z1656 u95 95) u128 128),(R u126 Z2793 126)⟩,⟨⟨Z318,Z4030,Z318,Z318⟩,(R u18 Z1095 18),(R u98 Z1932 98),(R u123 Z3101 123)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4141,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1248,(R u34 Z2126 34),Z3559⟩,⟨Z724,Z1427,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3817⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3961,(R u1 Z104 1),(R u1 Z104 1)⟩,Z938,Z1763,Z2912⟩,⟨⟨Z344,Z4051,Z344,Z344⟩,(R (R Z1155 u31 31) u55 55),Z2013,Z3317⟩,⟨Z551,(R u18 Z1296 18),(R (R Z2196 u47 47) u59 59),Z3619⟩,⟨(R (R Z775 u95 95) u111 111),Z1478,Z2604,Z3861⟩⟩,⟨⟨⟨Z174,Z3982,Z174,Z174⟩,(R u18 Z973 18),(R u34 Z1800 34),(R u123 Z2954 123)⟩,⟨⟨Z388,Z4073,Z388,Z388⟩,Z1190,Z2043,Z3399⟩,⟨Z630,Z1337,Z2236,Z3686⟩,⟨Z791,Z1527,Z2656,Z3901⟩⟩,⟨⟨⟨Z261,Z4009,Z261,Z261⟩,Z1037,(R u98 Z1841 98),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R u1 Z423 1),Z4110,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1218,Z2064,Z3489⟩,⟨(R u109 Z660 109),Z1394,(R u109 Z2320 109),Z3763⟩,⟨Z823,Z1547,Z2699,(R Z3921 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3945,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z910 82),(R u34 (R u1 Z1668 1) 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z329,Z4035,Z329,Z329⟩,(R u82 Z1113 82),(R u98 Z1950 98),Z3113⟩,⟨⟨Z519,Z4147,Z519,Z519⟩,Z1262,(R u34 Z2135 34),Z3575⟩,⟨(R Z746 u47 47),(R Z1444 u76 76),(R Z2513 u53 53),Z3829⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3965,(R u65 Z125 65),(R u65 Z125 65)⟩,Z949,Z1770,Z2922⟩,⟨⟨Z348,Z4057,Z348,Z348⟩,(R (R Z1177 u95 95) u119 119),Z2017,Z3324⟩,⟨Z558,(R u18 Z1305 18),(R u123 Z2212 123),Z3635⟩,⟨Z779,(R (R Z1495 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3865⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3986,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z986 18),(R u34 Z1812 34),Z2969⟩,⟨⟨Z400,Z4079,Z400,Z400⟩,Z1197,Z2047,Z3434⟩,⟨Z646,Z1355,Z2250,Z3706⟩,⟨Z795,Z1532,Z2671,Z3906⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4013,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1057,(R u109 Z1880 109),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R u65 Z441 65),Z4116,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1225,(R Z2089 u45 45),Z3496⟩,⟨Z671,Z1400,(R (R (R u109 Z2327 109) u110 110) u125 125),Z3771⟩,⟨(R Z829 u76 76),(R Z1627 u31 31),(R u117 Z2745 117),(R Z3925 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3950,(R u1 Z89 1),(R u1 Z89 1)⟩,Z917,(R u98 Z1735 98),Z2897⟩,⟨⟨Z333,Z4041,Z333,Z333⟩,(R u82 Z1120 82),(R (R Z1983 u47 47) u55 55),(R (R u61 (R (R Z3149 u45 45) u53 53) 61) u62 62)⟩,⟨⟨Z525,Z4154,Z525,Z525⟩,Z1274,(R u98 Z2152 98),Z3596⟩,⟨(R (R Z750 u31 31) u47 47),Z1453,(R u34 (R u18 Z2557 18) 34),Z3833⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3970,(R u65 Z129 65),(R u65 Z129 65)⟩,Z960,Z1782,(R Z2936 u59 59)⟩,⟨⟨Z352,Z4062,Z352,Z352⟩,(R (R Z1181 u95 95) u119 119),Z2021,Z3333⟩,⟨Z574,(R u82 Z1322 82),Z2224,Z3651⟩,⟨Z783,(R (R Z1499 u95 95) u125 125),(R u123 Z2629 123),Z3872⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3993,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1007 82),(R u98 Z1826 98),(R u126 Z2998 126)⟩,⟨⟨Z404,Z4095,Z404,Z404⟩,Z1210,Z2054,Z3452⟩,⟨(R u109 Z651 109),(R (R Z1367 u31 31) u59 59),Z2257,Z3722⟩,⟨Z806,(R u126 Z1536 126),Z2681,Z3911⟩⟩,⟨⟨⟨Z305,Z4019,Z305,Z305⟩,(R u117 Z1065 117),(R u109 Z1893 109),Z3071⟩,⟨⟨(R u65 Z449 65),Z4121,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1229,(R u109 Z2102 109),Z3506⟩,⟨Z703,Z1406,(R (R Z2354 u45 45) u62 62),Z3787⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1631 u31 31) u64 64),(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z3931 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3955,(R u1 Z100 1),(R u1 Z100 1)⟩,Z934,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z340,Z4046,Z340,Z340⟩,Z1135,(R (R Z2008 u111 111) u119 119),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z531,Z4163,Z531,Z531⟩,Z1286,Z2170,Z3615⟩,⟨Z761,(R u61 Z1465 61),(R u98 (R u82 Z2583 82) 98),Z3849⟩⟩,⟨⟨⟨Z158,Z3977,Z158,Z158⟩,Z966,(R Z1794 u97 97),Z2946⟩,⟨⟨Z379,Z4068,Z379,Z379⟩,Z1186,Z2039,Z3359⟩,⟨Z618,(R u82 Z1329 82),Z2230,Z3670⟩,⟨Z787,Z1503,(R Z2643 u119 119),Z3896⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3999,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1021,(R u98 Z1837 98),Z3015⟩,⟨⟨(R u1 Z415 1),Z4105,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1214,Z2058,Z3464⟩,⟨Z656,(R u123 Z1382 123),(R Z2272 u76 76),Z3758⟩,⟨Z813,(R u126 Z1541 126),Z2693,Z3916⟩⟩,⟨⟨⟨Z314,Z4025,Z314,Z314⟩,(R u18 Z1081 18),(R u34 Z1911 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z472,Z4135,Z472,Z472⟩,Z1235,Z2117,Z3540⟩,⟨(R Z720 u110 110),Z1413,(R (R Z2458 u47 47) u64 64),Z3793⟩,⟨(R u82 (R u65 Z866 65) 82),Z1649,(R u117 Z2782 117),(R Z3936 u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
