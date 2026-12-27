import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2577467 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15704342592) (lf 90119) (lf 90119)) (lf 1035927981531652258) (lf 7315628109) (lf 3490079)) (node (node (lf 113811198697611) (lf 16241279088) (lf 113811198697611) (lf 113811198697611)) (lf 1450033) (lf 9003002018649834406036) (lf 3342691)) (node (lf 119309428072601) (lf 101167352135830) (lf 860261) (lf 10201096216)) (node (lf 87971601760398) (lf 1630403) (lf 134156727894194) (lf 14631067738))) (node (node (node (lf 4764917767) (lf 15705071722) (lf 4764917767) (lf 4764917767)) (lf 15637749897) (lf 113813078204559) (lf 3457327)) (node (lf 1543675923) (lf 97318457376912) (lf 66526963769369) (lf 3457393)) (node (lf 50031738740763) (lf 101717107974297) (lf 1044962122311188646) (lf 100066027552796)) (node (lf 53330676293661) (lf 12027628456416746422278) (lf 942171) (lf 11677466670))) (node (node (node (lf 10403045515) (lf 14630518874) (lf 10403045515) (lf 10403045515)) (lf 8633859947400709554314) (lf 62128917192721) (lf 3408193)) (node (lf 10182981059645553156114) (lf 6863008549520194945170) (lf 120960977551514) (lf 3187075)) (node (lf 120409073868947) (lf 103916399583387) (lf 7315742819) (lf 10940039198)) (node (lf 811043) (lf 14027399367) (lf 134156258083004) (lf 13087719478))) (node (node (node (lf 43433863553039) (lf 15436914790) (lf 43433863553039) (lf 43433863553039)) (lf 15906349229) (lf 6241853525) (lf 3440975)) (node (lf 100615582834835) (lf 12685090997) (lf 14832738461) (lf 113259361976336)) (node (lf 6936696433977169445004) (lf 103916399599773) (lf 15906480301) (lf 10604183582)) (node (lf 1026919682631073954) (lf 113813212455051) (lf 3457297) (lf 12483035194)))) (node (node (node (node (lf 9518817198302440800262) (lf 13825065027) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 2751782921) (lf 15906480331) (lf 3227941)) (node (lf 927837190414786698) (lf 62125695688745) (lf 14161600663) (lf 3506535)) (node (lf 7969822186296669536392) (lf 1515577) (lf 1908965) (lf 10201333784)) (node (lf 18144022470673) (lf 696397) (lf 66528306159701) (lf 1876131))) (node (node (node (lf 110511187435657) (lf 16241942642) (lf 110511187435657) (lf 110511187435657)) (lf 90068884532266470469812234) (lf 114363102445710) (lf 3277107)) (node (lf 3422740499) (lf 63225878470707) (lf 119311240331416) (lf 3359091)) (node (lf 102815008792731) (lf 101717040758936) (lf 66528037642343) (lf 13087506460)) (node (lf 53330676293649) (lf 15503794375) (lf 745531) (lf 119858445107246))) (node (node (node (lf 13624369291) (lf 128657491050586) (lf 13624369291) (lf 13624369291)) (lf 7315234859) (lf 114912791167120) (lf 3522881)) (node (lf 117108525703317) (lf 3825639475) (lf 53332555817045) (lf 3416479)) (node (lf 1286173) (lf 103366643761306) (lf 130307900334283) (lf 10603724830)) (node (lf 1859747) (lf 15638077641) (lf 3219847) (lf 12214640694))) (node (node (node (lf 25840603750407) (lf 1876080) (lf 25840603750407) (lf 25840603750407)) (lf 1360113478899417126) (lf 6241820693) (lf 3211609)) (node (lf 12282175639) (lf 1499191) (lf 53332287299617) (lf 128652524994576)) (node (lf 8117414155484147122316) (lf 12684992669) (lf 1657386792527921200) (lf 12215148598)) (node (lf 30239724199943) (lf 129207314800843) (lf 3326229) (lf 128655343566906)))) (node (node (node (node (lf 1335443) (lf 786499) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 15906611405) (lf 3162407)) (node (lf 82209907429036952849072136) (lf 62126769446957) (lf 118761350283414) (lf 3342697)) (node (lf 17044376608779) (lf 35737953558553) (lf 1612345848116297798) (lf 128653061865496)) (node (lf 53328528793625) (lf 1745091) (lf 16443662517) (lf 917539))) (node (node (node (lf 2885787659) (lf 13825212494) (lf 2885787659) (lf 2885787659)) (lf 102815948431499) (lf 62127843434573) (lf 3473719)) (node (lf 12013723795) (lf 133602945179827) (lf 6241869851) (lf 3342709)) (node (lf 102814874558603) (lf 4094124075) (lf 66528037642281) (lf 10469810204)) (node (lf 88521223381137) (lf 5973286983) (lf 2007229) (lf 126455514972206))) (node (node (node (lf 86321394720907) (lf 827488) (lf 86321394720907) (lf 86321394720907)) (lf 7315365933) (lf 14295916691) (lf 3227973)) (node (lf 1237015) (lf 3825639445) (lf 53332555702301) (lf 86871082516496)) (node (lf 51131384569877) (lf 35738222026805) (lf 129758144512202) (lf 119857371365406)) (node (lf 1417379) (lf 8560262142083443769480) (lf 3326211) (lf 12214730806))) (node (node (node (lf 87420906365067) (lf 1876088) (lf 87420906365067) (lf 87420906365067)) (lf 97318524510351) (lf 16443416787) (lf 3440993)) (node (lf 12282224791) (lf 1396146674501730326) (lf 1585320401054597152) (lf 85772107743256)) (node (lf 1288047087694561294) (lf 1441187618913452064) (lf 7852679267) (lf 1335360)) (node (lf 88859811120682653817520134) (lf 8043708269824413548682) (lf 3490073) (lf 548928)))) (node (node (node (node (lf 2617319431) (lf 1876163) (lf 2617319431) (lf 2617319431)) (lf 12416589993) (lf 1504246261309063182) (lf 3244331)) (node (lf 7674638247921714299016) (lf 97318524526737) (lf 66526963769429) (lf 3342701)) (node (lf 32437673615379) (lf 66524816023605) (lf 128108608643271) (lf 86871887822876)) (node (lf 35736342732825) (lf 1876181) (lf 1693419988130267192) (lf 983075))) (node (node (node (lf 5033517067) (lf 128656685744206) (lf 5033517067) (lf 5033517067)) (lf 129205167055019) (lf 53331750412305) (lf 3359035)) (node (lf 14161436819) (lf 102816619585683) (lf 121510733373595) (lf 3449251)) (node (lf 120407194820755) (lf 3959775259) (lf 128108608430249) (lf 10469900316)) (node (lf 1335331) (lf 7047094345) (lf 16443613405) (lf 11677925422))) (node (node (node (lf 918828891648401546) (lf 917600) (lf 918828891648401546) (lf 918828891648401546)) (lf 11611234445) (lf 16309182611) (lf 3211591)) (node (lf 30238650327059) (lf 12416622771) (lf 14832853197) (lf 102264245534736)) (node (lf 103914654638229) (lf 35738221912093) (lf 1941613) (lf 126454441230366)) (node (lf 1876137) (lf 58829979639883) (lf 3514795) (lf 12482797626))) (node (node (node (lf 113810124972175) (lf 15436021862) (lf 113810124972175) (lf 113810124972175)) (lf 792729753094504590) (lf 14564368533) (lf 3539297)) (node (lf 84628054252200188107210772) (lf 101717107859607) (lf 8634112179769926238370) (lf 95667712540696)) (node (lf 720663361889681550) (lf 581699) (lf 134706483716275) (lf 1597603)) (node (lf 127005875364007) (lf 6241755211) (lf 3359007) (lf 786496))))) (node (node (node (node (node (lf 155655) (lf 917568) (lf 155655) (lf 155655)) (lf 1384489) (lf 6241755149) (lf 3522847)) (node (node (lf 113811198828687) (lf 983152) (lf 113811198828687) (lf 113811198828687)) (lf 35737416622125) (lf 14564352199) (lf 3359079)) (node (lf 6789122479188201341064) (lf 828762948696850582) (lf 893029) (lf 13087473688)) (node (lf 87421510402190) (lf 1663171) (lf 134156727763122) (lf 786467))) (node (node (node (lf 4765048839) (lf 917571) (lf 4765048839) (lf 4765048839)) (lf 1400875) (lf 114363102478534) (lf 3506479)) (node (lf 1812111379) (lf 97318323159184) (lf 12691900403601361141784) (lf 3482023)) (node (lf 85232590957988797898440714) (lf 101717107875993) (lf 127558852591782) (lf 102265050841116)) (node (lf 35736342700049) (lf 12027736542807803314182) (lf 942139) (lf 11677491246))) (node (node (node (lf 11476787339) (lf 14630559834) (lf 11476787339) (lf 11476787339)) (lf 8633913990596238000266) (lf 114912858316945) (lf 3440961)) (node (lf 86321931657363) (lf 8929043885775664726162) (lf 990912328639266970) (lf 3219847)) (node (lf 120409073868939) (lf 102816351084699) (lf 7315742795) (lf 95668115193886)) (node (lf 1368227) (lf 14564270279) (lf 3162371) (lf 113261912113206))) (node (node (node (lf 25840603750411) (lf 15704342629) (lf 25840603750411) (lf 25840603750411)) (lf 8707709976289488486540) (lf 7852466261) (lf 3457359)) (node (lf 10268893331) (lf 16443187381) (lf 995415378645057692) (lf 119856431841296)) (node (lf 8117288054694580748428) (lf 12685107373) (lf 1067481769849749676) (lf 11677319203)) (node (lf 1368103) (lf 129207314784459) (lf 3490065) (lf 12483076154)))) (node (node (node (node (lf 1204363) (lf 13826023502) (lf 1204363) (lf 1204363)) (lf 3825606697) (lf 13758980237) (lf 3260709)) (node (lf 927837191354310794) (lf 35737416622097) (lf 14497235142) (lf 3539303)) (node (lf 7969822190145161576584) (lf 35737953558581) (lf 1941733) (lf 10201374744)) (node (lf 35736342749213) (lf 11953940565911115726914) (lf 66528306159669) (lf 15436374118))) (node (node (node (lf 110512261177481) (lf 983107) (lf 110512261177481) (lf 110512261177481)) (lf 102816082665643) (lf 113813011087502) (lf 3309875)) (node (lf 3422773267) (lf 63225610002451) (lf 1794139) (lf 3178869)) (node (lf 120407194837147) (lf 101716906541208) (lf 62129454243913) (lf 113260167282716)) (node (lf 88521357631641) (lf 15503843527) (lf 1702423338423107642) (lf 11677728814))) (node (node (node (lf 13624500363) (lf 14630649946) (lf 13624500363) (lf 13624500363)) (lf 4094042157) (lf 114912656949392) (lf 3547567)) (node (lf 954862087250813074) (lf 4094074931) (lf 53332555817037) (lf 3383707)) (node (lf 33537051025429) (lf 846779546229620890) (lf 130307900334251) (lf 10603749406)) (node (lf 434221) (lf 14027399305) (lf 3227907) (lf 15369420854))) (node (node (node (lf 43432789794823) (lf 16241279077) (lf 43432789794823) (lf 43432789794823)) (lf 1360113478899417102) (lf 7852433429) (lf 3244381)) (node (lf 100615985488019) (lf 31339772698647) (lf 1585320401323098192) (lf 9664593936)) (node (lf 1302559) (lf 851282596235411612) (lf 1657386792527724592) (lf 12482723875)) (node (lf 56628540203047) (lf 120410416439435) (lf 3211543) (lf 12483166266)))) (node (node (node (node (lf 1597587) (lf 1597536) (lf 1597587) (lf 1597587)) (lf 12416524455) (lf 8707854109071898132620) (lf 3211559)) (node (lf 88520417992841) (lf 35737416572945) (lf 14497136790) (lf 3178861)) (node (lf 32437673631771) (lf 66524816023607) (lf 1612345848116297766) (lf 10201464856)) (node (lf 35736342749201) (lf 1679561) (lf 1103514964915290292) (lf 1335408))) (node (node (node (lf 1812062219) (lf 13825253454) (lf 1812062219) (lf 1812062219)) (lf 129205167038635) (lf 53331750412361) (lf 3506487)) (node (lf 14161207443) (lf 102816485367955) (lf 6107521051) (lf 3252619)) (node (lf 120407060603019) (lf 4094124059) (lf 108807456308923179341512744) (lf 15369207836)) (node (lf 88521290514584) (lf 7047028807) (lf 1941725) (lf 128654538260526))) (node (node (node (lf 95118293082253) (lf 1876064) (lf 95118293082253) (lf 95118293082253)) (lf 7315234829) (lf 133605361361107) (lf 3293509)) (node (lf 17044108140563) (lf 7852204085) (lf 12839352759550854397980) (lf 10939924496)) (node (lf 85835946946058649289785356) (lf 35738222026797) (lf 129758144512170) (lf 10603986974)) (node (lf 1482915) (lf 1663051) (lf 3350935) (lf 133053121708086))) (node (node (node (lf 96216999387275) (lf 128658296356966) (lf 96216999387275) (lf 96216999387275)) (lf 97318524477583) (lf 14295916693) (lf 3473761)) (node (lf 819742003801809042) (lf 1396146124410372118) (lf 1859683) (lf 86871619387416)) (node (lf 1288046537603203086) (lf 1441187618913386528) (lf 7852679219) (lf 548899)) (node (lf 100617059377319) (lf 8634004080183119200394) (lf 3522841) (lf 1597504)))) (node (node (node (node (lf 2617368583) (lf 15435874371) (lf 2617368583) (lf 2617368583)) (lf 15637815465) (lf 1504246261309030414) (lf 3309867)) (node (lf 7674638256168252850312) (lf 97318524493969) (lf 53332287332377) (lf 3285391)) (node (lf 50029859659795) (lf 66524816023593) (lf 127008828350631) (lf 10469269532)) (node (lf 53328528777241) (lf 1026937276964864194) (lf 1693419988130136120) (lf 1335416))) (node (node (node (lf 10403029131) (lf 13825343566) (lf 10403029131) (lf 10403029131)) (lf 129204361715851) (lf 62127843434513) (lf 3277117)) (node (lf 7748434236364146507923) (lf 133603213631667) (lf 120410684874907) (lf 3473785)) (node (lf 102815008776331) (lf 11584825526706189451290) (lf 128108541542568) (lf 133051376877596)) (node (lf 319523) (lf 5436416009) (lf 16443613373) (lf 102266795671606))) (node (node (node (lf 1171471) (lf 16241279072) (lf 1171471) (lf 1171471)) (lf 15906218155) (lf 133605361344659) (lf 3342663)) (node (lf 30238650327047) (lf 12685058227) (lf 121510733389981) (lf 9664200720)) (node (lf 121508719763613) (lf 11658617006051033448476) (lf 13429720636300764741676) (lf 128653464518686)) (node (lf 1482925) (lf 99740291233316286277107722) (lf 3547567) (lf 13087752250))) (node (node (node (lf 113811198713999) (lf 15704391786) (lf 113811198713999) (lf 113811198713999)) (lf 96768768688270) (lf 16443482325) (lf 3162467)) (node (lf 84628054252200188107210760) (lf 100617327796375) (lf 8929260084949279064226) (lf 100065759117336)) (node (lf 720663361889681550) (lf 614467) (lf 134706483585203) (lf 13825064995)) (node (lf 819750800968704162) (lf 6241787981) (lf 3408159) (lf 827456))))) (node (node (node (node (node (lf 548875) (lf 16241279040) (lf 548875) (lf 548875)) (lf 3288670247) (lf 14027432139) (lf 3178789)) (node (node (lf 783713206245908618) (lf 16241328242) (lf 783713206245908618) (lf 783713206245908618)) (lf 62125695688749) (lf 14564352151) (lf 3424615)) (node (lf 7969714099905612644488) (lf 101167352037526) (lf 958565) (lf 113259898847256)) (node (lf 1318945) (lf 1728707) (lf 133605831098546) (lf 1335392))) (node (node (node (lf 9740205152083657170950) (lf 1597552) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 32438747504683) (lf 936862535504150670) (lf 3522863)) (node (lf 3422724115) (lf 1466419) (lf 14564368537) (lf 3506545)) (node (lf 87421711769747) (lf 101717040857256) (lf 127008761233574) (lf 10469507100)) (node (lf 53328528744465) (lf 13893181639) (lf 876635) (lf 13087653934))) (node (node (node (lf 13624270987) (lf 15369715802) (lf 13624270987) (lf 13624270987)) (lf 8633913991695749628042) (lf 114912858284177) (lf 3473729)) (node (lf 117108257235091) (lf 8929061900174174208146) (lf 120410617757850) (lf 3244411)) (node (lf 6862900449933387776138) (lf 103366643826858) (lf 7315742763) (lf 100066161770526)) (node (lf 1400995) (lf 15638012103) (lf 3187075) (lf 119858981978166))) (node (node (node (lf 43432789794827) (lf 15705350250) (lf 43432789794827) (lf 43432789794827)) (lf 1433647) (lf 5973385237) (lf 3490127)) (node (lf 100615985504407) (lf 12685058197) (lf 53332555800657) (lf 9664462864)) (node (lf 8117414157133615939732) (lf 12685107357) (lf 62129454063665) (lf 11678277678)) (node (lf 30239724216359) (lf 120410282221707) (lf 3522833) (lf 15369453626)))) (node (node (node (node (lf 1335435) (lf 14630469699) (lf 1335435) (lf 1335435)) (lf 7046832169) (lf 14832771277) (lf 3309861)) (node (lf 44532435656719) (lf 62126769446959) (lf 118761350283414) (lf 3211625)) (node (lf 1269787) (lf 66524279136309) (lf 2007269) (lf 15369175064)) (node (lf 53328528793629) (lf 1646787) (lf 13724904574675183108148) (lf 15704342563))) (node (node (node (lf 110512261243017) (lf 1597560) (lf 110512261243017) (lf 110512261243017)) (lf 96218878664843) (lf 1712209) (lf 3359031)) (node (lf 12013707411) (lf 92487031319405306755432466) (lf 6241869899) (lf 3277173)) (node (lf 102814874558611) (lf 1531963) (lf 66527500755017) (lf 119857237147676)) (node (lf 88521357631633) (lf 1035941177416278210) (lf 2007277) (lf 11677769774))) (node (node (node (lf 24740957888523) (lf 133055537627226) (lf 24740957888523) (lf 24740957888523)) (lf 3288702989) (lf 14698586323) (lf 3178821)) (node (lf 954862087519248530) (lf 7852171315) (lf 53332555816989) (lf 83572547584016)) (node (lf 51129237069837) (lf 102816283967642) (lf 130307900137643) (lf 13087522846)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 3285391) (lf 126456051843126))) (node (node (node (lf 43433863536647) (lf 16242221170) (lf 43433863536647) (lf 43433863536647)) (lf 1360113478899384334) (lf 14564368595) (lf 3318163)) (node (lf 10671546515) (lf 1396146674501828646) (lf 1585320401323098144) (lf 133050571571216)) (node (lf 1288047087694594070) (lf 35738222010417) (lf 1657386792259289136) (lf 12483584058)) (node (lf 56628003266567) (lf 129206509461643) (lf 3375385) (lf 133053390143546)))) (node (node (node (node (lf 106663500726410) (lf 827459) (lf 106663500726410) (lf 106663500726410)) (lf 11342766217) (lf 1695823) (lf 3309863)) (node (lf 6493974569610265067656) (lf 62126769446953) (lf 14094483606) (lf 3244397)) (node (lf 50029859676187) (lf 66524279136297) (lf 1612345848116068390) (lf 133051108442136)) (node (lf 53328528793617) (lf 1745097) (lf 66527500640313) (lf 16241279011))) (node (node (node (lf 5033287691) (lf 15369617486) (lf 5033287691) (lf 5033287691)) (lf 129204227498123) (lf 62127843434569) (lf 3522871)) (node (lf 12013756563) (lf 133603213615283) (lf 121510733439179) (lf 3375481)) (node (lf 120409073885339) (lf 3959840811) (lf 108807751456828358694338600) (lf 126454307012636)) (node (lf 88521290514576) (lf 4899528713) (lf 1941693) (lf 11677859886))) (node (node (node (lf 112710479126669) (lf 15435874400) (lf 112710479126669) (lf 112710479126669)) (lf 11879686315) (lf 16309248211) (lf 3342661)) (node (lf 17044108140551) (lf 7852236853) (lf 14832853205) (lf 95667175669776)) (node (lf 85837127663781805736280084) (lf 35738222026781) (lf 129758144315562) (lf 10604027934)) (node (lf 1417385) (lf 50033081294923) (lf 3449251) (lf 12214796342))) (node (node (node (lf 113809185431691) (lf 15435956326) (lf 113809185431691) (lf 113809185431691)) (lf 792729753094504590) (lf 14832836821) (lf 3490145)) (node (lf 1253401) (lf 101717107957927) (lf 106994141370980030466244642) (lf 10200834072)) (node (lf 88521357615255) (lf 1441187618644951072) (lf 13651113095330339110962) (lf 1597475)) (node (lf 127005338443943) (lf 8634058123378647646346) (lf 3244315) (lf 13825065024)))) (node (node (node (node (lf 4764852231) (lf 15436636262) (lf 4764852231) (lf 4764852231)) (lf 12416524425) (lf 1504245711217672206) (lf 3359023)) (node (lf 7674638256168252833928) (lf 97318457409704) (lf 66526963769417) (lf 3375473)) (node (lf 32437673615371) (lf 66524816023577) (lf 127558852821190) (lf 10940022812)) (node (lf 35736342732817) (lf 1630279) (lf 1693419987324829752) (lf 100067235512366))) (node (node (node (lf 11476770955) (lf 133054732320846) (lf 11476770955) (lf 11476770955)) (lf 129205167022219) (lf 62128917192781) (lf 3350935)) (node (lf 1220629) (lf 133602945163411) (lf 120960977617098) (lf 3506553)) (node (lf 120407194820747) (lf 103916399648939) (lf 128108407095464) (lf 10469965852)) (node (lf 352291) (lf 7047159881) (lf 16443482301) (lf 12214337590))) (node (node (node (lf 25840603766799) (lf 983136) (lf 25840603766799) (lf 25840603766799)) (lf 12685025453) (lf 8929206032956583854226) (lf 3162443)) (node (lf 10256632912558071889926) (lf 12148170901) (lf 14832853149) (lf 9664225296)) (node (lf 121506572181645) (lf 103916399665309) (lf 15906726093) (lf 10604118046)) (node (lf 1876141) (lf 120410416455883) (lf 3383707) (lf 113262180548666))) (node (node (node (lf 96217938911371) (lf 133056611369066) (lf 96217938911371) (lf 96217938911371)) (lf 96768768655502) (lf 14832803989) (lf 3228003)) (node (lf 119307280507029) (lf 828762948696850582) (lf 8929278099347788546210) (lf 102264782405656)) (node (lf 87971601793174) (lf 680003) (lf 133605898215603) (lf 13825761358)) (node (lf 1035923583082487970) (lf 7315529805) (lf 3440927) (lf 1876032))))) (node (node (node (node (node (lf 548883) (lf 983104) (lf 548883) (lf 548883)) (lf 3825541159) (lf 14832738507) (lf 3195173)) (node (lf 927828394321764490) (lf 35737416622121) (lf 14564253847) (lf 3457383)) (node (lf 7969822190145161576596) (lf 100617260679318) (lf 1876195) (lf 119856968712216)) (node (lf 18144022470681) (lf 1859779) (lf 2007157) (lf 1335397))) (node (node (node (lf 92919001391241) (lf 16241279043) (lf 92919001391241) (lf 92919001391241)) (lf 58827831894059) (lf 114363102478478) (lf 3162419)) (node (lf 1812127763) (lf 63225610018867) (lf 14564270233) (lf 3539313)) (node (lf 87421711769739) (lf 101717040857240) (lf 1908841) (lf 10469531676)) (node (lf 53330676293657) (lf 127007486189767) (lf 876603) (lf 113261375242286))) (node (node (node (lf 11476885643) (lf 126458467762266) (lf 11476885643) (lf 11476885643)) (lf 4094009387) (lf 114912791199888) (lf 3506497)) (node (lf 99516339658901) (lf 1482805) (lf 1810525) (lf 3342715)) (node (lf 8043492070650799079562) (lf 103366643826842) (lf 7181262891) (lf 102265185058846)) (node (lf 1466531) (lf 14564335817) (lf 3195139) (lf 12214599734))) (node (node (node (lf 43433863536651) (lf 917605) (lf 43433863536651) (lf 43433863536651)) (lf 26941189316623) (lf 7852499029) (lf 3539279)) (node (lf 10671562903) (lf 16443220149) (lf 53332555800609) (lf 126453501706256)) (node (lf 8117414157133615939724) (lf 12685058205) (lf 1657386792527921232) (lf 12214255651)) (node (lf 56628003282983) (lf 129206375243915) (lf 3293461) (lf 126456320278586)))) (node (node (node (node (lf 1597579) (lf 14631329882) (lf 1597579) (lf 1597579)) (lf 7046897705) (lf 15906513101) (lf 3326245)) (node (lf 82209907429036952849072140) (lf 62125695688721) (lf 14497235094) (lf 3228009)) (node (lf 17044376608787) (lf 35737953558569) (lf 1892455) (lf 126454038577176)) (node (lf 35736342749209) (lf 1679555) (lf 16443662549) (lf 15704809578))) (node (node (node (lf 1138699) (lf 119860592590926) (lf 1138699) (lf 1138699)) (lf 129204361732267) (lf 53331750412365) (lf 3424567)) (node (lf 10403111059) (lf 102816619602099) (lf 51133398212635) (lf 3309941)) (node (lf 120407060603027) (lf 4094124083) (lf 66528037642313) (lf 10469769244)) (node (lf 88521357598865) (lf 1646665) (lf 2007261) (lf 15369355310))) (node (node (node (lf 42333143965709) (lf 14630715482) (lf 42333143965709) (lf 42333143965709)) (lf 7315267629) (lf 16309199059) (lf 3195205)) (node (lf 954862087519273109) (lf 4094107701) (lf 53332555767837) (lf 85771570872336)) (node (lf 51131384569883) (lf 1548349) (lf 129207851638955) (lf 113260301500446)) (node (lf 1384611) (lf 15638012041) (lf 3293443) (lf 128655075131446))) (node (node (node (lf 43433863667727) (lf 983141) (lf 43433863667727) (lf 43433863667727)) (lf 1360112928808026126) (lf 14832804051) (lf 3375457)) (node (lf 12282159251) (lf 1396146674501828630) (lf 1585320401323032608) (lf 9664659472)) (node (lf 1288047087694594062) (lf 1441187618913452080) (lf 1990771) (lf 524323)) (node (lf 88859811084653856798556166) (lf 129207314768011) (lf 3424537) (lf 12483231802)))) (node (node (node (node (lf 1006706695) (lf 1597541) (lf 1006706695) (lf 1006706695)) (lf 15637749927) (lf 1504246261309063238) (lf 3162411)) (node (lf 7674566190327676371080) (lf 62126769446929) (lf 1777753) (lf 3309933)) (node (lf 50031738724379) (lf 66524279136281) (lf 1612345298024710182) (lf 10201530392)) (node (lf 53330676293663) (lf 1745101) (lf 1693419988130267224) (lf 16241680498))) (node (node (node (lf 2885902347) (lf 126457662455886) (lf 2885902347) (lf 2885902347)) (lf 102816082649227) (lf 62128917192783) (lf 3211577)) (node (lf 14161240211) (lf 133602810945683) (lf 121510733439131) (lf 3424633)) (node (lf 102815008776339) (lf 3959840795) (lf 108807751488355205353373736) (lf 128653330300956)) (node (lf 88521156264080) (lf 5973352521) (lf 1810621) (lf 133052584837166))) (node (node (node (lf 112711552868493) (lf 15704342624) (lf 112711552868493) (lf 112711552868493)) (lf 12684992683) (lf 14698569875) (lf 3162439)) (node (lf 30238650343447) (lf 7852171285) (lf 121510733455517) (lf 100065222246416)) (node (lf 85837127663781805736280076) (lf 35738221977629) (lf 129207784521898) (lf 15369224222)) (node (lf 1482921) (lf 43435877294091) (lf 3482023) (lf 12482773050))) (node (node (node (lf 96217938927759) (lf 133056342933606) (lf 96217938927759) (lf 96217938927759)) (lf 96768768688294) (lf 16443449557) (lf 3514795)) (node (lf 48930482233367) (lf 101717107957911) (lf 133606435250403) (lf 10939990040)) (node (lf 88521357582479) (lf 1597507) (lf 134706483716307) (lf 1335363)) (node (lf 127005875314855) (lf 1679437) (lf 3391773) (lf 14630469696)))) (node (node (node (node (lf 2617434119) (lf 15704342595) (lf 2617434119) (lf 2617434119)) (lf 15637881001) (lf 114912858300559) (lf 3440943)) (node (lf 1204243) (lf 97318457409680) (lf 53332287234073) (lf 3441009)) (node (lf 50029859659787) (lf 94298575369917379513745432) (lf 127558852821158) (lf 95667980976156)) (node (lf 53328528777233) (lf 56630151012359) (lf 942187) (lf 102266258800686))) (node (node (node (lf 13624254603) (lf 13825409102) (lf 13624254603) (lf 13624254603)) (lf 6862972516324592599178) (lf 62128917192777) (lf 3375425)) (node (lf 10182981059645284720658) (lf 133603213598867) (lf 120960977617050) (lf 3539321)) (node (lf 120409073901723) (lf 103916399648923) (lf 1925227) (lf 10603487262)) (node (lf 417827) (lf 5973286921) (lf 15906611389) (lf 12214362166))) (node (node (node (lf 43432789811215) (lf 15435874405) (lf 43432789811215) (lf 43432789811215)) (lf 15906250925) (lf 1744981) (lf 3359055)) (node (lf 87421443301523) (lf 16443154611) (lf 14832803997) (lf 13087408144)) (node (lf 121508719730837) (lf 12685107381) (lf 15906726061) (lf 133051511095326)) (node (lf 1876149) (lf 129206509478091) (lf 3326217) (lf 119859250413626))) (node (node (node (lf 113810124955787) (lf 15704457322) (lf 113810124955787) (lf 113810124955787)) (lf 96218677297294) (lf 16443416725) (lf 3309923)) (node (lf 119307817394325) (lf 101167352135846) (lf 827491) (lf 10201071640)) (node (lf 87971601793166) (lf 811075) (lf 134156727894226) (lf 14630469667)) (node (lf 1035927981128999074) (lf 5436448781) (lf 3473695) (lf 15435874368))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eaa443c4550915 0x156a444c6e5051e 0xa5c3d0488b8a06 0xa3436d488d851e) (w 0x156a447c88d0daa 0x22462b3856d049e 0x2242449c437082d 0x123a448c5670a06)) (q (w 0x1f4407483010af6 0xc7418984970e26 0x200c2cc85970612 0x144a44ac5871106) (w 0xe6a44bc1bb0382 0x10a41ef8899878e 0xf04213489b8856 0x116400a489d8856))) (q (q (w 0xe6c1d2848b113f 0x15b2450c3ed07be 0x144443a88a3911e 0x21e2452c6a10d0e) (w 0x17413548a78a22 0x1d643d886e71153 0x177430e86830a22 0x22ae447856d0d3a)) (q (w 0x22942eb86bb112a 0x22963658682912b 0xdd428b88ad8c7e 0x16540cb81eb0516) (w 0x1f443ae87b50dd6 0x22be441887510b2 0x18fc458c6cb0bf1 0xdd445ac16d1167)))) (q (q (q (w 0x1d643f381970242 0x22de2ca8529108e 0x1a1445cc6b90c3d 0x1ee40f5851704d2) (w 0x215245dc8790faa 0x223c45d8529116e 0x110c44a88af915e 0x8ec11e8427085a)) (q (w 0x38c07380150086 0x88c1d5839d01d2 0x16bc25e84f30aaa 0x15442bb848f01a2) (w 0x163c1d2839b07be 0x225624b85ad0a1a 0x5fc0b48443036d 0xf407980cb084e))) (q (q (w 0x22de0058043008e 0x9642098443115d 0x3b40578347047e 0x34411188b7002a) (w 0x2154294885c84b3 0x22f6250870e915f 0x1b2c31f48bf8a52 0x5b445983729183)) (q (w 0x65c09083551187 0x213c3b087ef0e7a 0x231644788af117e 0x220c42c84a10e25) (w 0x5a422188c4918f 0x11c11e803d084e 0x3c406580150086 0x13cc2aa825901de))))) (q (q (q (q (w 0x231c06883df0aa2 0x65c090816c84b3 0x231642787610fde 0x22aa464c0430109) (w 0x88c4648427085a 0x22dc00a48ab918e 0xd1a45bc0f101da 0x5411f88cb815e)) (q (w 0x109c209804300ae 0x13cc12c88ab0886 0xf7c2aa88b70aa2 0x966221842680af) (w 0x175c35d441380f6 0xc4c455c6870b32 0x215442e87c70a22 0x19262ed8648919b))) (q (q (w 0xa5c34588cf86ea 0x1b3428881970626 0x128438786f30df6 0x1a1435c85fc91a3) (w 0x233446888a7118a 0x21e445e8854914f 0xdd42ec8646917b 0xc4414b88cd8c02)) (q (w 0x1c5c37788c5032e 0x22bc29487d50ec2 0x3bc20988bd114e 0x15c11d8239002a) (w 0x34444a88c7116e 0x15dc2bc848f097a 0xf7c2aa855109e6 0xe741d583a50736)))) (q (q (q (w 0x16bc2d685870a1a 0x125c2c8858f0b62 0x2256086834680af 0x190c453c6b90d6d) (w 0x1a7a469c59911a3 0x5246ac6b70d72 0x15dc2a888d787da 0x125c02b848b08b2)) (q (w 0x4843f040578b5a 0xd1c0c7816d11b3 0x5407680af0ea6 0x3441f683e91082) (w 0x122c1e384a891b7 0x16b42a884230aee 0x176c35f48dd8b1e 0x2c446d86030b36))) (q (q (w 0xfb418e8587002a 0x237e27b851c91b7 0x16c446d889f0929 0xfb442e80570e12) (w 0x10c2aa48db91ba 0x38c1cd801507be 0x122c24a84a71136 0x238e253839a91c3)) (q (w 0x15dc2a883df1142 0x163c2d6850d11c2 0x2396365861c91c3 0x166c0b888b10d69) (w 0x1adc35c867091cf 0x166c475c4f111d3 0x23be0cb84f091db 0x1b4429482970ad9)))))) (q (q (q (q (q (w 0x19c434f88ef0eb2 0x23ce294859691e3 0x238446e83ed113d 0x16140588014913f) (w 0x23741f6889f092a 0x22c4337489f91c2 0x23bc47bc17111eb 0x1c3c3ac81a711f3)) (q (w 0x1ec146874291f7 0x1a7c47888ef0ada 0x23cc35b85d50ce2 0x16a43f748f18a52) (w 0x23fe47988fd909e 0x220c3e883130b35 0x17e42ee86b511fe 0x1d1a2fcc19702e2))) (q (q (w 0x17e447fc7510b52 0x240636586b48bf3 0x1d640d3831d11cd 0x3bc2fc88790e1e) (w 0x34402d801501da 0x122c24a83451136 0x13dc2bb85790a9e 0x236c1f683e9113e)) (q (w 0x161c28688e111ba 0x17e602b858f0b62 0x23ba44dc6cb0cdd 0x1d84462889f91ea) (w 0x236e45286b4918b 0x237629488f30a22 0x1faa31cc6cb0c71 0x23f2470c84b0b52)))) (q (q (q (w 0x16a43f348e791ba 0x23844738903908e 0x21d422086e691cf 0x1d7422086d0920b) (w 0xeac1ce88e6920f 0x194c336860c91cf 0x242e1c58909839a 0x1544279858711cd)) (q (w 0xf7c2d784bd0b5a 0x239e28683a50736 0x65c2cd88d106e9 0x1ec43ac8313051a) (w 0x243643a88790f9a 0x145c487c5d70d0d 0x1ed42cd81eb0d76 0x22ea35dc8dd0626))) (q (q (w 0x22ee44187b9051a 0x22ec46e86bb0fa1 0x8f400a8137121a 0x161c47383470472) (w 0x88c1d5839d0b62 0xf7c2a884f30aaa 0x16b428683a50736 0x22ee10983008d77)) (q (w 0x5407788e7860e 0x2436119823d03c2 0x84c0f0822f03f9 0x5b2488c3070602) (w 0x1d740d38121113e 0x227e42587130fd6 0x1d6447d805d0dcd 0x231444f88dd0f62))))) (q (q (q (q (w 0x8ec213842d0886 0x22dc07780150086 0x243448880d101d2 0xe742d885870d76) (w 0x154427985550756 0xf7c2d784bd0b5a 0x1aee28683a50736 0x216442e88dd10a9)) (q (w 0x13cc2bb85790d76 0xe941cd83df0aa2 0x15c2fc839d0756 0x163c2d685870a1a) (w 0x7242a940578b22 0x230430e45f9838a 0x227e480862c8d77 0x144a45bc3e90979))) (q (q (w 0x17e402b48ab9156 0xe1c2a840578b5a 0x16b402b85f98706 0x2306184830080af) (w 0xf24462c2170a79 0xeac292851d0846 0xd1c023801491f7 0x11642d487e9068a)) (q (w 0x20843c785b10b0a 0x10b4478490180ae 0x125c1e384a901ce 0x122c24a842b0846) (w 0x1c4407487ce91e3 0x125c2508313091e 0x243629488f30b32 0x13243ad819709d9)))) (q (q (q (w 0x1ba41c580790932 0x10b4220843f084e 0x171432686931122 0x1a7c28884f50cf6) (w 0x17742ea86830ce2 0xfdc48686b50d6e 0x23c41ce83a50736 0x15bc2c389010af6)) (q (w 0x208440f878d0b1e 0x21fc294885710c6 0x21ec28688fb10e6 0x115425e489180ae) (w 0x16bc448884911e3 0x2d400a489180ae 0x240625f83eb11f7 0x2262486c0450029))) (q (q (w 0x244e2148911880a 0x122c24a80b1121a 0x245e2d487e8922b 0xe6c1f08015057e) (w 0x24044248915074a 0x163c2d7850d0b0a 0x224402b88210f1e 0x1e3c1f080149203)) (q (w 0x1b2c34e43e19042 0x1241a38916922b 0x15ec42483e107ea 0x2244480845508b2) (w 0xf8602b88210b62 0x12a425f839307e9 0x11448680e3015e 0x125424589110852))))))) (q (q (q (q (q (q (w 0x1d6c0d488f89123 0x12a422180e70dd2 0x16c21683c70736 0x344448842b0846) (w 0xeac2458495092e 0x215c1f084f90aee 0x143402b878f1042 0xe6a02bc58f0b5e)) (q (w 0xc021f0c443088a 0x23e60708891857a 0xaf42c2851b060d 0x243605a85849203) (w 0x1a52301c5db0c05 0x156c30486958d66 0x156c34a8650922f 0x19dc2f146958716))) (q (q (w 0x9fa48cc6a50bc7 0x7ac134491b8472 0x247e15d8300923b 0x248625e85770aa1) (w 0x248e2d785ad07d2 0xd12492c8e50d39 0xa341ba49278576 0x212c26687389253)) (q (w 0x188435185fe9257 0x24be1aa8738925b 0x24c60c080af02fd 0x24ce15f8137068d) (w 0xafc49ac5a90fad 0x11040d284f0926f 0x116449b85849273 0x16b42a883ed002a)))) (q (q (q (w 0x248c3fb87710fe6 0x24d249bc0571002 0x108a49dc54f068a 0x24ee3f9893b07c2) (w 0x22343a4808304f9 0x13c42b681950502 0x78c49d86db0882 0x1a0c338869f0a26)) (q (w 0x1adc1ce85dd0baa 0x143447988dd0d6a 0x24ee29484f30b0e 0x155400a823d1269) (w 0x1bfc24788a101c6 0x1ffc49d84970942 0x24dc27b85770af2 0x201c3b889230fee))) (q (q (w 0x1fcc3fc88011006 0x16c42d6850d00ae 0x169c3ef40578b1e 0x4e425f48a18b4a) (w 0x24d6090816e9247 0x228a489c9130855 0x64c37248a38a52 0x16542b64937832e)) (q (w 0x1a741ba84f10b2b 0x5249dc63f0cde 0x211a49ec1c7057e 0x1b04313493f8756) (w 0x250607881828c4f 0x15a24a1c31305d9 0x124a4a2c2890a62 0x1a0a4a3c3c1078e))))) (q (q (q (q (w 0x15524a4c567122a 0x5ba4a5c27b008a 0xd3c44a494d925a 0x18fc2ff837102de) (w 0x187431085dd0bae 0x64406b81708c3b 0x254630f826c929f 0x1cb439583e90e6d)) (q (w 0x175c310826c92a7 0x255e0b885ff12ab 0x5c24acc1f90a3d 0x128a4adc3731166) (w 0xd1a251c5c90cd2 0x39c0be45c986ca 0x257607381808cd3 0x5fa4afc6690e85))) (q (q (w 0x20c3e149618106 0x1f400a49638f3a 0x25963ce87c10ed2 0x191c4b3c6770ce9) (w 0x198a4b5c4ef12d3 0x19dc33246638d46 0x18ba4b6c6230ccb 0x23d427745d58baa)) (q (w 0x4bc099801492df 0x25c63ed876d0fbe 0x1e0640787810029 0x25c409a812d0262) (w 0x25ce0d5866892e3 0x524b5c96b06e5 0x523b8c7f30ee2 0x523c2c7851026)))) (q (q (q (w 0x108a3b6c7db0eda 0xf7426049758756 0x1294471497789b2 0x1ea4041882e91c7) (w 0x1e0403f882e92f3 0x18862eb862092f7 0x5124aac9550c89 0x524bec00f0026)) (q (w 0xe1425e47898f12 0x1b2c316497f8706 0x260e44f82f09303 0x18fa4c2c8d10b35) (w 0x262617889879302 0xbc44c5c5d90c65 0x17542fe498d8c02 0x15b42ed86a6931f))) (q (q (w 0x18044c582f29323 0x1f043b480149317 0x176e2ed86248ed3 0xe6a4c9c1f9060d) (w 0x1764300499589b2 0x1fe4189885c8bb3 0x20c0c149978f8e 0x266e03f817e9333)) (q (w 0x182c15685cd0c51 0x18a6326838a8b9b 0x174e0e685d30c1d 0xb461c582d11211) (w 0xbd400a804104fd 0x8ac1a48345016a 0x242603e817e8c1f 0x4dc4cec0df02f9)))))) (q (q (q (q (q (w 0x26862868580933f 0x122421549a38a0e 0xd1c0238344934b 0x26a6021834c934f) (w 0x26ae13688e50cdd 0x60a4d6c96906e5 0x8dc3c249af827e 0x115c24749b18f56)) (q (w 0x26d603f87709367 0x26de0e181c7060d 0x4fc09d81370f01 0x26ee11c82769373) (w 0x26f609d807d0305 0x12524dac9b50fe9 0x106a4dfc381070a 0x15524e0c5dd0cbe))) (q (q (w 0x270433749c38472 0x245e48b81cc9383 0xdca4e2c4f70aa5 0x4e40be49c792aa) (w 0x272e09c80149393 0x19bc4e6c6cb0cbd 0x27461d28428939f 0x18ba4e9c6630bfd)) (q (w 0x128c327462f9172 0x57c06644a38716 0x2120afc2e508fa 0x22e62148423008a) (w 0x22843f485a91091 0x275e35c866093ab 0x148a4ecc3eb0979 0x7e413f49db83f2)))) (q (q (q (w 0x1f9c1aa873493bb 0x1cec1aa87ec93bf 0x278e11b827e93c3 0x27961c083870a49) (w 0x5c228ac5290a29 0x1e9400a49e7919a 0x26dc00a49e98eca 0x1df400a49b7937e)) (q (w 0xb74066477d9016 0x141c286857e93d7 0x27be11b827a93db 0x114424749f18102) (w 0x70c0fe49f3894a 0x38415c830083fb 0x27de2eb86a093eb 0x3c024855509f9))) (q (q (w 0x95c130855493f3 0x159c46a859c93f7 0xca40eb832693fb 0xca61458374864f) (w 0xf601e80430129 0xc92354c6cb0d51 0x211a4ffc1d503b6 0xe6a500c7c503d6)) (q (w 0xa941a24a03889a 0x5f2503c223140b 0x3b400a4a09824a 0xb6417083469417) (w 0x283e317826e941b 0x1814508c6c10b85 0x166a509c1cd0012 0x12842cd4a158b12))))) (q (q (q (q (w 0x286631f8372942f 0x286e13586bb06e5 0x170e2e285c30011 0x17162ee862d05dd) (w 0x16722eec1390f09 0x90a50ec2f1113e 0xd3c1b8424384aa 0xc441898716943f)) (q (w 0x1e7418987a09443 0x289609f84be9447 0x285a513c3e90aa1 0x3440c14a17862e) (w 0x28ae0f585169453 0x13ee0e4850709f5 0x155a516c5d70c61 0x154a517c0470092))) (q (q (w 0x10aa518c2230ab2 0x1142ab4a3387d2 0xc4c1ba4a358086 0x1104147856c946f) (w 0x28ee294859c9473 0x191248ac9150cbd 0x8e413d45d78bae 0x175e2eb86a0947b)) (q (w 0xc4c3a446a186ea 0x265626a8994947f 0x115c2624a41897a 0x11dc2c94a438282) (w 0x291e4c382ee948b 0x50425f4a4986e2 0x29361d289949497 0x293e12b825d04f5)))) (q (q (q (w 0x1a1a528c21104f5 0x24941354687945a 0xe0c1c284c4924b 0x1976360865c945b) (w 0x272e427882d1395 0x1672529c08313d1 0xa2c3754a558a4e 0x9941468a578f6a)) (q (w 0x295e4478a5694b3 0x124a52dc317100d 0x11542624a5d874a 0x298635c868494bf) (w 0x10aa45dc8bb03f9 0x1042134a638756 0x260e4c1859894cb 0x123c533c4750735))) (q (q (w 0x123a534c40d128e 0x101c25f4a6b8786 0x29be09c818294db 0x9a2538c1db0545) (w 0x754195462f8c5e 0x15642aa880094e7 0xa840ea829e94eb 0xa8603f89a4853f)) (q (w 0x16624d2c9810d39 0x8ec13f4a778b0e 0x29ee1f784c494f3 0x10aa492c9250ad5) (w 0x26443124a7d8106 0x264610981fc8c4b 0x5253fc8bb060d 0x15b237bc7030dee)))))))) (q (q (q (q (q (q (q (w 0x28443264a818d3e 0x52508c38b0012 0x1c40bf41cf839e 0x2a1627985809507) (w 0xd32543c2bb060d 0x141c27c4a898576 0x764015839a89f3 0x26b64d684ec8057)) (q (w 0x1a92545c44109e1 0x11542474a8d8cee 0x13641f184c0951f 0x2a4e23d857e9523) (w 0x1ea254ac453097e 0x167c2d087b314f6 0x2a5e1f4842294f7 0xdd2535ca6b0929))) (q (q (w 0x2a661778987930e 0x1e7454dc05d0dad 0x17362e681cc953b 0x212a54fc2cd0ae6) (w 0x168c2d4888108aa 0x5b447a84ec9543 0x12f408684c71547 0x1312552c45514be)) (q (w 0xaec2c24a6d94da 0xf241e08522954f 0x12f402483f29553 0x263c0b84aab897e) (w 0x15ec2c94aad85de 0x26141b84aaf85be 0x2ac609f8346930b 0x2ace16f82e70689)))) (q (q (q (w 0x5bc55ac8f509e1 0x2ae6089816c956f 0x14a425088eb0b39 0x2aee0d6893091d7) (w 0x160a55ec3ab0929 0x294413f4abf80ae 0x29960248a6494a3 0xf7c560c55d0aa1)) (q (w 0x2b160d781809587 0x2a3433a4ac780f2 0x2a3615d85808ceb 0x160a564c0e7158d) (w 0x6bc0bc4acb854a 0x273c20b417980e2 0x133438f4acd89e2 0xbbc2c38aca959f))) (q (q (w 0xd1c3cf4acb8b36 0x2b4e1a7834895a3 0x159a56acab502d9 0x49c38f4ad7886e) (w 0x2b660c8819b0e86 0x2b6e28885290f69 0x8f45444add8d12 0x2b8621984f095bf)) (q (w 0x1be2571c21103f9 0x16a43cf4ae58322 0x2ba61b2871e95cf 0xc12575c3091309) (w 0x19d42b34aed8646 0x195632a838a95df 0x2bc627b858f0afd 0x2b9a579c0e90df1))))) (q (q (q (q (w 0x163c2c18af58576 0x144446d859c95ef 0x236e3d887b50a52 0x236a316c89b0c59) (w 0x226e18b8495073a 0x54079807f0855 0x1be444d80b1090e 0x1e943b28497094a)) (q (w 0x15fc27985830f3a 0x288c46d489b8b1e 0x5c246dc48b073a 0x10b4274842700b6) (w 0x1804365869d0ace 0x2b7428886770d06 0x1ec42ac87b50a52 0x128437c80e70e86))) (q (q (w 0x123c1ce80d111b6 0x15fc279889b0916 0x1ea457b87b90b1e 0x226e4a485108c03) (w 0x27f2300c6010f55 0xc5c3da8529086e 0x2bd437c85590f3a 0x12943d585830f72)) (q (w 0x1ec4245849708ee 0x25260c2817c91b7 0x226e29484371135 0x236a4fec23d1279) (w 0x1ea430087a7075a 0x135425e46018f4a 0x2c446b46018c02 0x235e245848f075a)))) (q (q (q (w 0x1d942bf858508ee 0x152630085490f4a 0x14a447988d50acd 0x18d2300c7b10f6a) (w 0x10b421146358c96 0x1ed421b860091b7 0x159c33a84ea8c03 0x1526578854895bb)) (q (w 0xe6a578c3ad0915 0x1e942a48af58aba 0x10dc2b545498f5e 0x2be624b848e95ef) (w 0x1ebc2ae844f0735 0x19322a4c5490f4a 0x19361c5867b0d82 0x1634329866d0d5d))) (q (q (w 0x14a42884afb8716 0x2bfe10c830495fb 0xe2a580c1f70a3d 0x231429246518ca2) (w 0x8f457348c58a3a 0x2b943a14b038aaa 0x1d9400a8a0b01c6 0x3a42544a0b8f4a)) (q (w 0xe2a572c48b092a 0xf8c25e46538ca6 0x1e944fe8abe960b 0x2b9e2aa8ae70a7e) (w 0x1e941cd854907be 0x12b44494b078f5e 0x1ae4337866109d6 0x10dc34186850d96)))))) (q (q (q (q (q (w 0x2a061278a808d07 0x1a4c35b855b0d72 0x161c36085970c02 0x13cc27a857f0cf6) (w 0x15bc3d687630f46 0x10dc3d885290a7e 0x1a0c288455b8f6a 0x18063da87b10a52)) (q (w 0x1a0e33788ef0f41 0x2c0a349c23d0aa9 0x1254071801507ce 0x12a42ad8601073a) (w 0x2c1c3d38af1092e 0xfdc2a487650f56 0x1ee43d787a50736 0x18061f18a408ab7))) (q (q (w 0xe6c300855b0f51 0x1a522adc7af0f4a 0x127424c8601849e 0x1a7434185670ada) (w 0x1a0e29487ad0f46 0x1be235bc8e90b2d 0x125c250848f01c6 0x49c09280149607)) (q (w 0x6844af87430e3e 0x1e943b28185032e 0x2c264e784ee960f 0x2c3602f8b0b8832) (w 0x48408a8ae90f3d 0x2c3e256841895d3 0x13124e0c9c109e1 0xfa45784b118286)))) (q (q (q (w 0x3242404b13897a 0x154402583f08193 0x2b6c3d84b158aa6 0x288c18e8af295b7) (w 0x235c5734af38f42 0x15243d2876515e2 0x235e2ad858f0b06 0x2b9e2ce88d106e1)) (q (w 0x1be41a7831d034e 0x125c23a88e30b82 0x1eac3d0852911ae 0x1e943d7858f0f6a) (w 0x1ee42ad83970a92 0x275c34248d78f62 0x1ed456d88930d0b 0x12fc1f788fa93af))) (q (q (w 0x1d945788475097a 0x1e942ad88d70f52 0x135445b4b178b06 0x235c3d4855b162e) (w 0x11dc23d8b12962f 0x1e9446b87a9162e 0x95c11f455b8ab6 0x23ec54a48d7867a)) (q (w 0xfc42c287a50eca 0x23ee1cb804b0f4a 0x23ec54ac3ab0915 0x15442bf89c508ee) (w 0x23ee2ad854909ee 0x2b42758169159d 0x19bc00a8b03016a 0xe74449865f0d96))))) (q (q (q (q (w 0x1ebc3b287b9118a 0x1e9c3da84370f4a 0x1ea43b2858511ae 0xf8c20383df0816) (w 0x1ebc3d588fb0736 0x154402583d30f4a 0x15242ad89c509ee 0x197e1ce841a8ab7)) (q (w 0xfc2365c31106e9 0x1d962aa834d0092 0x27aa27dc38709f5 0x72427c48fb815a) (w 0xb160e382c489f3 0x8020fdc1c303f5 0x14342c942018386 0x13f60e484fc8b27))) (q (q (w 0x1172161c1c70585 0x71411f445d870a 0x9060e28240847f 0x7fa1f8c38307e1) (w 0xe041d641ff8386 0xb060e382c0875b 0xfd2122c1c50489 0x142c2b143f58706)) (q (w 0xfce1c183f28ac7 0x14ea488c3831221 0x142429e453b8a12 0x27ae03f8a528a7b) (w 0x90a522c50d1489 0x14345574243838a 0x235e0e388d694a7 0x1632299c5010a65)))) (q (q (q (w 0xde41d1458d8a0a 0xf6e1bd83da8747 0x14d2114c1bd0451 0x140429b45358a02) (w 0xab60df82ac8a6f 0x7ba0f8c1bb03e1 0xde41d041ef8376 0x7060e084f48743)) (q (w 0x29e227ac0e313e5 0x1e6c4e549f380fa 0x29a64df8a689397 0x27e253cc505153d) (w 0x74430749f98392 0x173e2e780088c1f 0x222e8c5d10011 0x172c00445c78b8e))) (q (q (w 0x172e30281cc8013 0x732302c6070399 0x182c0e646078c12 0x73630681cc8c13) (w 0x16aa1c5c64f0715 0x1b1c2d5460b8d8a 0x17de36485f68b57 0x17822f7c6b90bdd)) (q (w 0x19dc2f845e18d46 0x179632585e48be3 0x19ea2f9c64b0be5 0x1b0432b460d8d82) (w 0x184636086108c97 0x171a30bc6c10c2d 0x1b0c30245c78d86 0xe2e361838a8c0b))))))) (q (q (q (q (q (q (w 0x1a3a327c6b30cf9 0x1acc00446578d66 0x181e35986068013 0x1822328c6b30ca1) (w 0x19b42f346098d36 0x173e33685ce8bcf 0x177a329c66d0ca5 0x18f42f445df8c7a)) (q (w 0x174631e85d08bd3 0x520e1c1c30029 0x72400a41d383a6 0x6e60dc80148393) (w 0x520e2c1c50029 0x74400a41c7838e 0x18f63bb801483a3 0x52336c7870029))) (q (q (w 0x1e2c00a46778e82 0x19f63cb80148cf7 0x52347c7930029 0x1e6c00a469b8e3a) (w 0x1ace3c780148d47 0x78200ac6d30029 0x440f0400d801a 0x7863bc81e08023)) (q (w 0x70627f837f0381 0x13e235cc8190f11 0x141c27e46c1870e 0x1b0e2388a5289fb) (w 0x6e20e4c3870391 0xddc31e41b98eea 0x19b640b866c8c7b 0x19da0f0c81903c1)))) (q (q (q (w 0x207433d46778e9a 0x19f6414867c8cf7 0x1a6a347c8250d1d 0x20b4351469b8e52) (w 0x1ace41086b28d47 0x29e200ac6df0029 0x11c4fc46c5837e 0x32e16e80ca8d8f)) (q (w 0x71a364c5a50f51 0xd541b846d3801a 0x1c7602382408dbf 0x51a3a0c0b314fd) (w 0x9023bac347008e 0x1dde1a6834704ae 0x15aa3bcc00b016e 0x1e261b987878bae))) (q (q (w 0x18aa3c5c0d1091d 0x78c182462b8b9e 0x1e4e2378a928f1f 0x1e5e2c084710b09) (w 0x10743cdc9d302dd 0x27e60b78742902f 0x10a4211804507e9 0x29e6094834694a7)) (q (w 0x10ec549c9f70ad5 0x2abe2d287b2953f 0x1672567c0430481 0x27a2468c37511a2) (w 0x148a589c00d0022 0x1e6c20c4b1783c6 0x2c6602f843b0f37 0xc02542c2a51509))))) (q (q (q (q (w 0x27a258dc2bd01d6 0x16843d44b1d81de 0x2c860788742963f 0x24562b38915082d) (w 0x124a591c16d0e85 0x1a342994b2581a2 0x1144f445338c0a 0x2c9e05789e88d1b)) (q (w 0x12f425f8049091e 0x27a2595c44d1653 0x4342604b2d94ca 0xdd42eb856c965f) (w 0x1d0605c87408baf 0x26b2589c7af1625 0x8f44f44b318342 0x11642a489c51667))) (q (q (w 0x741d14b358ab6 0x2ce6073848e966f 0x2cee26f84e10735 0x32259ec6490ccd) (w 0xdc2064c58f089e 0x2c1c37c4b3f834e 0x2cc22e4b07834e 0x27a25a0c4930916)) (q (w 0x2cdc20b4b439606 0x2c1c3d04b378832 0x2d1627b8550960f 0x16325a3c3a90925) (w 0x15fa5a4c59d05a6 0x2d3623b8b4b889e 0x165a5a5c58f1695 0x16442c04b499692)))) (q (q (q (w 0xfca5a8c2b1169f 0x6843d04b538812 0x194433584d296ab 0x105c01a83da89a7) (w 0x39c59140358836 0x1004300465181a2 0x180629485670ada 0x1e8c3d6853f0f6a)) (q (w 0x1154594466b8f72 0x1a462e986909653 0x2d5e1b8896909d9 0xea446f83cd0915) (w 0xea44ca4b598ab6 0x2d760998a5e96b7 0x29ea5afc0e9151d 0x29ee2d1879f0286))) (q (q (w 0x15cc2938b171285 0x1e74511859b0b3a 0x2d861f784c0962f 0x2c5c3d04b638286) (w 0x2d9616f8592962f 0x147a5b3c8fb0211 0x15fa5b4c525078a 0x2db627b8b6b8b5e)) (q (w 0x2cc25b7c135068d 0x101c58a4b3186aa 0x12525b8c4f7168a 0x2dd61ce8b7381a2) (w 0x1d0c0c68acd15aa 0x4d409f83d30e3e 0x2dde25f84bd021a 0x27a25bcc45713d1)))))) (q (q (q (q (q (w 0x2dee5b184bf0282 0xd245bec2db0585 0x2dea5c0c34d16ff 0x1e7c3d98b6316f2) (w 0x2de63db85a30b3e 0x156c1e18b270929 0x1ed2593c5a70f66 0x2ca424b8b77086e)) (q (w 0x124593879f08aa 0x115459484bf097a 0xe245a44b2796f2 0x174c34c86b11116) (w 0x1674127820b05a6 0x27dc453856d11e6 0x13ac56e86730ce2 0x25bc0b6424f8a52))) (q (q (w 0x1d0c089818d0713 0x123c37c80d101ce 0x10dc12784970942 0x13743d8871f0f6a) (w 0x1edc3d9845516da 0x1d8c3d685a30b4e 0x15cc1774699898e 0x2b545908b1696db)) (q (w 0x3e4475814b0f62 0x34457986f906e2 0x122c24a87a1094e 0x2c5e3da8437160e) (w 0x2b6c3d8857111e5 0x229c58b839d0752 0x19242f98635114a 0x13ac33c866f0ce2)))) (q (q (q (w 0x29ec5a187b5086e 0x16cc599855494f7 0x12d43db859f0f66 0x137438f8a7b08ae) (w 0x1ebc3d287b7132a 0x2c9c34c879f098e 0xc5c1774a7b8f72 0x2c5e15282bb0f3a)) (q (w 0x2c5c590c5af0b05 0x13ac37c86790c6a 0x125424b84a701a2 0x2c5e21b84c70916) (w 0x2b742a1854113ad 0x10dc3b187ad049e 0x2b763da87b10a52 0x275c48a85410f65))) (q (q (w 0x50c52f83d307de 0x14a456e8b0313d2 0x2c5c1ce83a90f62 0x11543da8437132a) (w 0x1a643cf8a7b0ade 0x1ebc3d28b27098e 0x229c5a445418f72 0x1804329869f0d5e)) (q (w 0x14a412784cb0992 0x7041ea864c8d33 0x10dc294889b122a 0x13cc1e989d687ab) (w 0xf542ac8b150aaa 0x122c4f4839d047a 0x1a6424b84991606 0xebc3d887b5086e))))) (q (q (q (q (w 0x1e942ad8b590726 0x10543b187a30f5a 0x19363db87b30f52 0xf9e4f483e70d25) (w 0x2b6c4458a611501 0x15241f3839a8d27 0x116422787af0f4a 0x16943d987b90c9a)) (q (w 0x16a43cf85a10f6e 0x16021f3c5410f52 0x2c4c2a4c591056a 0x237c58a85390abe) (w 0xe4c3d284f70752 0x12c427386508a73 0x1441b2816689cf 0x65438f86d50262))) (q (q (w 0x139c277818516aa 0x1a9c352860312ce 0x16a43cf85590ace 0x2c52273c0e70e86) (w 0x139c3b2c7650afa 0x1e9424989e9047a 0x16943d985a90f3e 0x1ea42d087b708b2)) (q (w 0x139e25086f9092e 0x27a42ac823d0ec9 0x1264273839d07aa 0x14e43d885290d32) (w 0x10dc1f38393075e 0x1e9432684590f6a 0x10543b187a30f5a 0x1edc2d4879f0f72)))) (q (q (q (w 0x1ea42d287b30b42 0x22c432843e78a82 0x1d0c3418115031a 0x1c7c24986f901ce) (w 0xfdc27084970942 0x113c3d8839b049e 0x1ebc3d2855b166a 0x1ecc3dc87630f5a)) (q (w 0x139e3da84c70f6e 0x8f4326c1310691 0x122c22c89e90d07 0x1ec41b2824f092e) (w 0xe4c1ca853909c6 0x1ee43b187ad09ce 0x1ecc3da84c70f52 0x70434944e78f6e))) (q (q (w 0xf54329867f0d2e 0x14a424e849907ee 0x113c3d88add0736 0x1ebc3d2855b166a) (w 0x1e7c3dc87a30f5a 0x1edc2d287b30b52 0xf563da84370b42 0x2c0a349c3650d05)) (q (w 0x2b7434989e908b2 0xe4c1ca853909c6 0x10dc273839d07aa 0x1e7c3dc84150f6a) (w 0x1edc2d287b30b52 0x131c2a087a90b42 0x2d418043d587ce 0x139e05c877887cf))))))))) (q (q (q (q (q (q (q (q (w 0x14e61ca83a91681 0x13022a0c2bb134d 0xaec17f469787a6 0xf561ea87aa8d33) (w 0x135e26d84d70735 0x1be403881a50da9 0x5f44af817f1416 0x18a226dc1850e86)) (q (w 0x136a01ac0350cba 0x147a3b2c71f0256 0xb64162477983f6 0xdd2445c307060a) (w 0x16c32f49158612 0xd224afc1830926 0x11b448849d78b7e 0x11d420688989223))) (q (q (w 0x29ee09784be9133 0x7ba540c3e31581 0x2d41614ac18c26 0xc1a56ec3450692) (w 0x2c4e0778b038572 0x2c8a58ac0270215 0xc0258bc0d101e2 0x8cc1a24b23855e)) (q (w 0x116c2c24b278576 0x2cd633a84ee9667 0x12f25a0c0d702d9 0xe6a5a1c4110812) (w 0x131c5974b55881a 0x2dde15d8346965f 0x2de603c81ad02fd 0x6440cd87650e85)))) (q (q (q (w 0x2dee1d5851c8ecb 0x2b6403c8a0b0301 0x6943a184db0daa 0x22da26dc1850322) (w 0x27ac4fc446d88da 0xf7c1cd49f980b6 0x2e0e12d823e95b3 0x23225c2c07513d1)) (q (w 0x11c445b49eb93d6 0x1a342144b8788f6 0xd1a346c3ab12ea 0x4344fc4b8985ce) (w 0x2e2e33a856a93f3 0x124a5c6c4d70981 0x2a541d5868d0166 0x282e50584928d1b))) (q (q (w 0xfb42ab8043084d 0x11b623a846c971f 0x1eda5c8cb8f13d1 0x115c4fc4b1f963e) (w 0x2e4e1f488b70982 0x2a542aa80b313d5 0x22642d98947088a 0x19e43018b93132a)) (q (w 0x1ebc3d28b0709de 0xfa44ba842d14c6 0x2c7c3d583d50f4e 0x8fc52189e893d7) (w 0x15442ab825b171e 0x2c1c59a4b9387d2 0x1ec43da85290ace 0x15445c9842d0ab2))))) (q (q (q (q (w 0x2c7c1f489eb09f6 0xf543d387b90f56 0x130405b8b2c93d7 0x2af2596c3e9116e) (w 0x27a40fd844d01de 0xf341ee83eb0736 0x1ebc3d2868d12ea 0x31405d468d842e)) (q (w 0x23a647484ec818b 0xf741f588e31415 0x1be43d787a50846 0xe2c32c47658eca) (w 0x2e4e2cf87b29417 0x138a4f5c7b713d6 0xa542e94b95872a 0x4340b74b978522))) (q (q (w 0xe942ad4b998e86 0x2e6e1ce85108ab7 0x2a925cec40714cd 0x1be41f5874309b6) (w 0x1e9c0748b1d01e2 0x13aa552c0d107aa 0x2e4258ec765085a 0x237c46284590792)) (q (w 0xeac3d784f716b2 0x2e4658384ec96b3 0x18d44538a231595 0x2b2e3ce86790ce2) (w 0x2a945658b1d09d9 0x1ea422a8abd01a2 0xeac5ac87b30b4a 0x1e9c4f587b90f56)))) (q (q (q (w 0x137453d4aa587aa 0x116c3a1818d0e3e 0x247a565cb8500f2 0x1e7c1848a2315e6) (w 0x19c445385a90b3a 0x1ec42948b91123f 0x236c1274a238f6a 0x2b6c29f83e9073a)) (q (w 0x161c2bf84f309f2 0x19c445288a711e6 0x1d8c3d687a50cde 0x93e3d887b50ade) (w 0x109c59483dd11c5 0x1b541d28acb132a 0x10b422086f90eca 0x93c27684eb09b6))) (q (q (w 0x11543da87af0f4a 0xf543d38a230f52 0x27ac3d587b9154a 0x136e1f68426849f) (w 0x123a3b1cb8513d2 0x1b523b2c45901de 0x288e21684410ec6 0x22ee15d88bb150d)) (q (w 0x1d8a2adc55b0915 0x5042624763888a 0x2d645574aa588b6 0xeac44387a9155f) (w 0x2b2e1ea87a7092e 0xe6c12cc3df04b1 0x1ebc3d28763170a 0x228c0d48b348ec7)))))) (q (q (q (q (q (w 0x288c3d087630daa 0x1e9c2ad844f08b2 0x8c1d0455b87aa 0x293459447638a26) (w 0x1b243d787a5110e 0x2b2c3d8855b0f66 0x1ed412784970f72 0x27ac3d583d50f4e)) (q (w 0x156e1ef8422849f 0x19e2364c459091d 0x1240bf47b3919e 0xe9452949eb8856) (w 0x293615f834c9447 0x2b42565c6530d5d 0x2b460868ae90242 0x159c56dc67509e1))) (q (q (w 0x29ee22d8a7a95e7 0x1e7c3ce82b915a1 0x1e7e0b78935129e 0xeac24980b31529) (w 0x2dc0578abc926b 0x30c0d8816495a3 0x1e7c0b786f915d2 0x1d0e02d80790e86)) (q (w 0x1e7e272849d0c01 0x2ba628e83cd1189 0x1d0a35bc6b709e1 0x16c5c280791732) (w 0x10ac02089e88e87 0xfa422b84c1163b 0xeac12784c7116e 0x7ea594c3d50f4e)))) (q (q (q (w 0x12fc55e810d162e 0x25dc4fc842a962f 0x113422b839b07ba 0xeac3d787a5162e) (w 0xf7458e897693f3 0x125c59589350736 0x27e4458866f09e2 0x1a3410b842d0792)) (q (w 0x2ca427e8b7b0a4a 0x1eac3d787a50756 0x1e9c58f824f098e 0x1564577468d87aa) (w 0xfa4216855109e2 0x1ed42948b93165a 0x1eac1ea87a70f72 0x13ec58f824f098e))) (q (q (w 0x27e63db868d0f62 0x1942577c40f0735 0x1a9c08689470c06 0x2a0433584c10736) (w 0x1ebc3d28b2d07d2 0x2e4c1ea87a7098e 0x12742508b2b0df2 0x2c7c3db84c70f72)) (q (w 0x125c34684fb0f62 0x27e423087ab09ca 0x1d8c28844e5849e 0x70434e88a50ca3) (w 0x19ae294849d0f3e 0x13941ea8aaf0f4d 0x7045cd468d8f52 0x22943a185a50852))))) (q (q (q (q (w 0x2d2435f86b50c06 0x18a4329860d0d5e 0x2a2c216843f0daa 0x1e8c3d6891f09e2) (w 0x15bc26383d50f4e 0x1c7c26484cb09ca 0x1eac12787a9099a 0x1ed434687b10a52)) (q (w 0x169433546d58f72 0x1274314860d0c96 0x1ec436a84c90996 0x1ea43dc87b50d1a) (w 0x1eac1ea87a30f5a 0x19ae272856f049e 0x27a2346cad113d1 0x1a3427c8585016a))) (q (q (w 0x11544ec84bf116e 0x139412784c70f4a 0x93e1ea87a70cd6 0x2a2c1eac6750ad9) (w 0x2c1c3d544e58882 0x1164245424f849e 0x24f41a344f9874a 0x1a3607181048cd7)) (q (w 0x221a36ac0eb02f9 0x35c55646f9874a 0x11045c58a8a8e87 0x1e7e07281808ec7) (w 0x70a3d3c0790301 0x49c3b447ad8166 0x1da23d7cabb02fe 0x1ebc06f87b180e2)))) (q (q (q (w 0x1b5c39087450df6 0x6a40d08197034e 0x16a43e2491f830a 0x4ec09e89e98f76) (w 0x2abe21b87d093f3 0x12c55dc5b70691 0x1eec22a8a5f097e 0x2c1e2cf85a70fa6)) (q (w 0x1eec2db823d0691 0x130422a87d30b46 0x2c1c3e783ef098a 0x1c82583c76913f2) (w 0x9ea58bc4cd06ca 0xa04146879d12ca 0xd3c58b89ac963b 0x1eec11e8b1d0692))) (q (q (w 0x1f442d285a90f9e 0x1da44fc8b070f8a 0x2c5e11d8554960f 0x1da258ec2370691) (w 0x119416849f993f2 0x554105824d07fe 0x247c504420b82ae 0x1d143d780710ed2)) (q (w 0x6840cb86d70e42 0x1f42126c1850352 0x116c26242d1851e 0x49439047af87d2) (w 0x247e0c2819f02fa 0x115c24a84210989 0x2c7e18e87d49413 0x94418d82cf0399))))))) (q (q (q (q (q (q (w 0xdcc1ba856b0b9e 0x19244fb80390046 0x9ac136841b0832 0x23944e686790ce6) (w 0x1f0c21b893b09e2 0xa343e487670f7e 0xc400c8a128047 0x23c048831b059e)) (q (w 0x1794124837306ea 0x19e4135826d0c92 0x24ec3b18a8b11ca 0x1e436b8441051a) (w 0x1f443de824d0046 0x1f243b387bf0faa 0x1f12011c09f00b6 0x11643e984570b42))) (q (q (w 0x3b424b848f0063 0x1bea011c7c70046 0x12844af8b2981ce 0x24ec58389cd092e) (w 0x10412687d50fa2 0x1fc3e1843905a2 0x1da403886d70f8e 0x2702011c7bd0046)) (q (w 0x123c24a8497073a 0xb4611c834c849b 0x10e448f80310499 0x1dc36b896300b6) (w 0x8c3ce896501da 0x4dc4f440238f8e 0x128459440318272 0x13dc2ab491f8faa)))) (q (q (q (w 0x259655787c292c7 0xd32018c03113f1 0x16943e249f9847a 0x3b45834aaf8f9e) (w 0x5fc0c28183123e 0x1f1c3de80230062 0x128418e8b568047 0x247e35d826a8063)) (q (w 0x2c1e08c811d0ba1 0x2ca608d811f0b9d 0x2cae14182870399 0x1312209c3df0825) (w 0xb6c1a64b2d827e 0x1da25acc349166b 0x2e2e3e58011001a 0xd225c8c1350691))) (q (q (w 0x8e41a44b9386ca 0x2e6e27d85569733 0x60a5a6c4f71699 0x10aa5cfc13901be) (w 0x7fc13f4ba18102 0x2e9611d8ba394a2 0x90e13e824304fd 0x2e9e26080b70979)) (q (w 0x1d125d4c1f50a3d 0x131c2764bab8046 0xfd620283f4975b 0x155c2a9840907e1) (w 0x22b64568512975f 0x2d225d8c9cf0831 0xafc1a34acb9596 0xa3429488d09693))))) (q (q (q (q (w 0x1da449e8b3291a3 0x7d413b4bb38f82 0xd2405a8344976b 0x2bc5328768976f) (w 0x2eee08a816e9773 0x1abe16686af0b19 0x12fa5dec19f0e31 0x11d425f4bbf932a)) (q (w 0x1eb42494bc18736 0x78c50e4bc38916 0x287628e85250a4e 0x145a5e2c0b1038d) (w 0x189413646878d0e 0x2f065368bc08c4b 0xdd2537c0ed14dd 0x11bc5aa49899312))) (q (q (w 0xf045aac4c50982 0x15fc16f82c0978f 0x11644864bc98b0a 0x10a25e5c1c3121b) (w 0x244424943f587ea 0x3b44e449118852 0x123c1e183ac9393 0x11542c24bcd892a)) (q (w 0x15fc16f8584979f 0x91c50942df88aa 0xb7c160858497a3 0x8dc5c042df88aa) (w 0x2f560fc830497a7 0x2f5e0e281c304fd 0x29f61c0838314f9 0x27aa4c4c3111311)))) (q (q (q (w 0x3b43c049eb80fe 0x149410b81fa97b3 0x69c38341fb8a3a 0xd540ce837297b7) (w 0x2f7e146885897bb 0x15422eec13d0bb9 0x5f25c1c5571706 0xf342914be181da)) (q (w 0x2f9607686f697c7 0x109a5f3c3ab0a49 0x5fa5e3c42b178e 0xe0c2154be9827a) (w 0xea41cd4beb8702 0x2fbe1d581fa97db 0x1acc5f8c3e90aad 0x84c162830097e7))) (q (q (w 0x2fd644581fd03ae 0x79e0f681e71425 0x172a509c5590aa9 0x282c1d04bf78c2e) (w 0xa344c44a0b86f2 0xe94206844a97f3 0x21825fdc42b084e 0x2ff6283850916f6)) (q (w 0x2af2365c28d0d95 0x24461d58a631222 0x148a35dc6bb04d1 0x26041764bff8756) (w 0x2aec2604c018c7e 0x2f02601c0450086 0x26fc24a848f0752 0xe4c4a38a229783)))))) (q (q (q (q (q (w 0x4ac26e84c09447 0x284e1118a12980b 0x160a603c1eb10a9 0x16c0c14c098166) (w 0x303606f87809817 0x303e2a984090aad 0x2bca608c43b0ad9 0x301c3e34af3886e)) (q (w 0x10dc5d884f0980f 0x1d240ca86da9763 0x11542bf4c138ff2 0x1d740898738982b) (w 0x35c4f34c178fd6 0x306e21b84189833 0x1d2260ec28d0fe9 0x19f260fc7f500de))) (q (q (w 0x1db2610c86d001a 0xd32611c7e5001a 0x4e44ce4c25827e 0x9dc02081c2933b) (w 0x446114c2784f6 0x30a609d83489847 0x30ae1a48bb7184d 0x1172307c25d0c1d)) (q (w 0x19da616c4b708de 0x1d5c0088757001a 0x340088770985f 0x4dc0c14c318ffa) (w 0x1f43b84c3381be 0x30de474859a986b 0x1dc2080c1011671 0xc9261cc1370276)))) (q (q (q (w 0xbd610982d905ea 0xc9618380b50da9 0x147a61dc4f70a49 0xb841a24c3d89ee) (w 0x310605b8582987f 0x310e10c821304ed 0x2b72622c8a50a25 0x20c1f94c4786c6)) (q (w 0x154a624c4c514da 0x31361178c4b8abe 0x313e1158a4f0691 0x30fa628c457097d) (w 0x84c13a4c3f85b2 0x110441d4c538432 0x4dc3c24c558872 0x71262bc7e10276))) (q (q (w 0x3944df8047026e 0x1cf425086f098b3 0x213c250870698b7 0x1f84266872298bb) (w 0x31860928be098bf 0x2f82631c4591799 0x1f400a4be1826e 0x29b41f94c6580ee)) (q (w 0x312453743f3898a 0x4fc51681c508ae 0x26da624c239046e 0x1c44db4c6781e2) (w 0x4fc1a44c6981e2 0x31b6021834898d7 0xd32637c13b02fe 0x2f141a34c718586))))) (q (q (q (q (w 0x11452f4c6f98de 0x31d61af834498e7 0x155a5d7c239175d 0x15644e14c778472) (w 0x131405c834698f3 0x31045a44c7b8282 0x12840d287629883 0x31fe079848e98fb)) (q (w 0x1302640cc0106dd 0x1542641c3ef0266 0x92642c5530096 0x112200cc3bf0032) (w 0x13ba012c4470726 0x14a42b44447886e 0x412643c28d0893 0xd945c84c898052))) (q (q (w 0x1d7c2d087509723 0x323602481449917 0x14f2647c135097d 0x237a648c21f079a) (w 0x1de2649c3cd0786 0x32560ea822f0a7a 0x1d5c2d48bc10ea1 0x2e405a80b10e8e)) (q (w 0x1d3449e804b0cee 0x116433b4c978096 0x13dc0258c970b0a 0x116c1f78676992f) (w 0xea45a5839a9933 0x1d5c3a68c97181e 0x13dc5a54c9789ee 0x2d143ab874d15ea)))) (q (q (q (w 0x30ba64bc3a9192e 0x8ec11a81fb16a2 0x237c27b8525042e 0x2e433b4235992e) (w 0x13dc2c8857f0b02 0xaf40fd4c9b846a 0x11642c24c9d8cee 0x8d41178c9d193f)) (q (w 0x149410b8c9b185e 0x19dc64b88df09ee 0x9940fd4235846a 0x32642d487509937) (w 0x15fc2c082b50e8e 0x85c2af8c2f0b22 0x155c64b88df0a4a 0x8d627b82350aa6))) (q (q (w 0x14f2292c3e9084d 0x128437943c98792 0xc960758324985f 0x325e09c813d0385) (w 0x2bc264cc0b7091d 0x9da64ec48b078a 0x2c41624ca18086 0x252a162c30505fe)) (q (w 0x328413e494b8476 0x8d611a875e9943 0x328e10d821704f9 0x4ec652c137136d) (w 0x2d02653c0f11282 0x1f44f74b41830e 0xd2411b8bc49953 0x6a43a94cab868e)))))))) (q (q (q (q (q (q (q (w 0x1f0a49bc9370da2 0x1e740378a9d0886 0x32b603787c2953b 0x25ae1aa81a112d5) (w 0x1eb227ec38709f9 0x2dc61647ad870a 0x2e1603d8b84985b 0x2e7249bc9371825)) (q (w 0x82400c4b9d8706 0x82600886d28033 0x1b1a357c5730d5d 0x129406446c78a0e) (w 0x1b4e4bf8aaa8193 0x79a555ca2d16a9 0x12c1f841e78376 0x8225aac5510aa6))) (q (q (w 0x137c064420983c2 0x304e15f8c408193 0xc25e9c00b17a5 0x1f946114031834e) (w 0x31060578c989847 0x2f1a514c05b1451 0x10e43954c9987d2 0x4c3b84caf8d9e)) (q (w 0x142c5aa4cb1801e 0x32d609286d49967 0x30d407582bd060d 0x30c411681d0996f) (w 0x8b665882b1057a 0x309a658c19b0e49 0x2da429e4cb9808e 0x3bc0e24cbb8a3e)))) (q (q (q (w 0x32fe0598584997b 0x330607583e70da9 0x5f2661c57d09f5 0x12c11f4cc581ca) (w 0x14d2663c5530aa2 0x10ec41845358d22 0x14a444246918dca 0x445eb4cc990ee)) (q (w 0x3400886a29997 0x3ac1f34ccd90e2 0x13f42be84c487cf 0x334607889be999f) (w 0x1672669c07d1281 0x11c42474cd591d2 0x3366057814699af 0xc0266dc041010d))) (q (q (w 0x24640484cdd81d2 0x3400881c89233 0xabc1044cdf8a0e 0x3400881c299c3) (w 0x182431d4ce383c2 0xd2402481468c77 0x14a42cc4ce5976e 0x33a611c8c2a99cf)) (q (w 0x33ae088810f0ba1 0x2c42676c1350981 0x277427d4cef87de 0x33ce077830099e3) (w 0x299a67acb970ca9 0x123c24a89bf0786 0x33de02089dc94cf 0xd141a68041149d))))) (q (q (q (q (w 0x33ce15c8cf299f3 0x1b4267dca351235 0xbec5e64cfd851e 0x3406057867699ff) (w 0x109a681c1f905fd 0x3382682c0430096 0x341e180830503ee 0xbba684c141184d)) (q (w 0x310c66f42a98552 0xd7c1a34d0b987e 0x2e265c48a8c9a1b 0x343e023804b14bd) (w 0x1aca688c0eb0ded 0x344e4328011001a 0x71268ac22b176d 0x343be4d178022))) (q (q (w 0x1f0a68cc8350022 0x1cb268dc83703d6 0x122a68ec1210226 0x20f268fc3850702) (w 0x167c3f44d2180c2 0x13343c047e98b46 0x1e12691c69b0f0a 0x1c62692c00d0022)) (q (w 0x1c3a08bc1170242 0x34a60f58d2781ae 0x13aa695c0f10301 0x214c6924d2d8942) (w 0x34008867a9a4b 0x446104d2f90c2 0x9ac4b684189843 0x34c6078830092db)))) (q (q (q (w 0x34ce3ea81eb10f1 0x11545368a67097d 0xf141e688869a6b 0xf041e38886878b) (w 0x71c1f58c9c8783 0x221c2c185190162 0xe6c5ce847b0f26 0x28b469a8a5f078a)) (q (w 0xf1622a84bf14da 0x1466223806f11ed 0x2f3c05a80470f09 0x327605787848f27) (w 0x217446e839d092a 0x12fc1f7858710b2 0x16bc49084f308aa 0x21042d388570b5a))) (q (q (w 0x34de2d1885b0b52 0x154a64ecc9d091d 0x327424b8d370f26 0x24841f78455097e) (w 0x168c42d85ad0b5e 0x169c42b85a91082 0x248605a87848f27 0x214c4908bc51a69)) (q (w 0x210422a85831026 0x1e4c2d1885b0b52 0x15542d984bc8f27 0x248622a8d0f07de) (w 0x21042d1885b0f26 0x1e4e2d388570b52 0x1042aa85b30981 0xd3264ec3ef0086)))))) (q (q (q (q (q (w 0x50c11e85571986 0x18bc1764cc39622 0x88c4d881eb051a 0xd243e38997054a) (w 0x2a343fc88590b02 0x167c42d85af0b6e 0x130466188570d82 0x1e4c3f0850f0286)) (q (w 0x1a84643462f8016 0x29443d546a1851a 0x34943a9818b0d42 0x4ec020872f132e) (w 0xd243418927056a 0x15642da855f068a 0x8f43fc88590aaa 0x168442e885710b6))) (q (q (w 0x1f8431788410b4a 0x844692462f8f26 0xb6c13d827f189e 0x32024d8c34d0692) (w 0x1fe43e3899703d6 0x167c64288569903 0x320269bc85b09f6 0x34dc15d8859051a)) (q (w 0x26c43d585b50ff2 0xd241a6834f054a 0x18bc02480450096 0x18be3c987e10a1e) (w 0x1f8431788131279 0x2dc3c249b18f26 0x22b41b74c8185a2 0x32043d5828d03d6)))) (q (q (q (w 0x16042c184f30d82 0x1fe4317850f1362 0x1f1c42e88590a52 0x1f842d8834f132e) (w 0x1aec1b748ad8f26 0x8e43d5828d03d6 0x167c42b85530446 0x16d4456885b09f6)) (q (w 0x1e4c3f0850f069e 0x265c3e388590ff2 0x16642b88512915b 0x32064538a611363) (w 0x1a7c1348a310ad1 0x167c42b8c810c3e 0x14a4287885b09f6 0x21643fc828d10ba))) (q (q (w 0x13cc2a988569463 0x15a428985590a8a 0xbb431889f7121e 0x1f841118345054a) (w 0x265c42e85290f26 0x21643fc828d115a 0x2a12640c7c703d6 0x16644a185130b0e)) (q (w 0x2a1645385d514c2 0x28c464082690c3e 0x14a43fc828d03d6 0x265c3e3885d10b2) (w 0x8e45db87849463 0x1e140a08b489903 0x16942cf884110b6 0x28c43d58c8110ae))))) (q (q (q (q (w 0x18bc3c987e1115a 0x216c22d8aa68f57 0x16942cf86c11082 0x84c69248ad8a7e) (w 0xd7c1b183070602 0x8e41688bb7015e 0x1e1415c88ad10ae 0x28c61198c4a915b)) (q (w 0x1eac3178cf30f09 0x2c4a625c7930fc2 0x22b43c28c4b1322 0x1e4c3f0850f0f56) (w 0x11542c1462f8c5e 0x1eae14683728f27 0xdc2456c3e30aa9 0xc02625c311031e))) (q (q (w 0x3022640c2bd1812 0x38c0e24c09978a 0x34de03788309a4b 0x279a69cc06f12ad) (w 0x200a69dc28b00ba 0xa7269eca59111e 0xaec2c1429d8432 0xc4452386ca9a7f)) (q (w 0x29ce0ed8a72948f 0x2e4259fc31d167d 0x31bc0be4d418472 0x350e5cb86b098df) (w 0xfbc2ab4d458b1a 0x2b8624e8ae09a8f 0x9a4135801b03e1 0xc5418685d29a93)))) (q (q (q (w 0xc5611b8cf8861b 0x2f5467ccbc505fd 0x86c10f8d4b9942 0x25664ac81f91976) (w 0x35226a6c12d068d 0x23ba6a4c5cb0c22 0x10dc5054d4f892e 0x354622d8a4a9417)) (q (w 0x7ba6a9c07702fd 0x1a52308c5cb0c22 0x8ec13d46958802 0x27ba6abca351aab) (w 0x20413d49ef80e6 0x2e9a6adc23b1ab3 0x196c1d14d5d87d2 0x357e1e98c1a8cb7))) (q (q (w 0x2a0a661c3ef1985 0xfac3d64d61824e 0x47608e85c29ac7 0x111a6b2c3df0aa9) (w 0x170a6b3c8b10cde 0x10f467a4d6981b6 0x22c419b816c99eb 0x145c1d985369ad7)) (q (w 0x46408e43b38a26 0x47606c8d688233 0x173a29bc49d09d5 0x9aa6b4c06900c6) (w 0x11c5e34d6d925a 0x15526b7c557146a 0x352a6b8c25504be 0x87c5804d4b83f2))))))) (q (q (q (q (q (q (w 0x35ce27b8b509603 0x16642ce84630b19 0xb6c17082fe9aeb 0x2cce15e8b329aef) (w 0xc126bcc1f30589 0x35f60f18d7b81a2 0x1c826bfc0451ae1 0x18ac1564d818626)) (q (w 0x28de1458a368c57 0x193247bc8f709e1 0xe74291464d846e 0x242fa81229b07) (w 0x5c4496826e8247 0x24b613e824e8beb 0xa0402d81e304ce 0x6fc055862a9b0b))) (q (q (w 0xa4e14983748157 0x29421adc63b06b5 0x1744ad462b8102 0x361e01381088c77) (w 0x18ea6c4c1e31235 0x10dc375463b8516 0x2a8a62acc550dc2 0x18b41774aa3822a)) (q (w 0x32b665687449b17 0x2c7e5108b1f0df5 0x296e5108a5b0dfd 0x5c26c6c1e31b05) (w 0x3468b4d8f80de 0x15746b24d1783c2 0x4400681469acb 0x16842d2887c9b23)))) (q (q (q (w 0x15441c18ad89b27 0x364c341867c95b3 0x31143374d958b42 0xc641ac81cc988b) (w 0xa3449483730636 0x2a8e2668aa29b2f 0x215a6ccc9ed10d9 0x18741374d9b8b4a)) (q (w 0x20e42cf883c9b3b 0x30864368c209b3f 0x368641785a51071 0x368e14580611435) (w 0x2d4a6d2ca930bfd 0x369e0258b538a9a 0x155257bc28d15ed 0x70c17f4da987de))) (q (q (w 0x36b62cf88649b57 0x36be442859f10fd 0x19d6223867515ad 0x111a6d8c28d183d) (w 0x5a26d9c43707aa 0x1040a34db5898e 0x1ce408a884a9b6f 0x36ee4b489289b73)) (q (w 0x345c1a64dbd888e 0x194c5954dbf8412 0x37063338b0e9657 0x19526e1c5591b49) (w 0x207a6e2c4d1099e 0x174a6e3c80d0b4a 0x37261b8865506ae 0xb126e5c5d11b89))))) (q (q (q (q (w 0x10b447742c583ee 0x141428085969b9b 0x374618483049b9f 0x374e136837503c6) (w 0x21326eac42d0711 0x375e6c988490b3e 0x34326ecc05302cd 0x1df26edc00d19c2)) (q (w 0x1eea6eec1430282 0x1540b14ddf8242 0x37661b48dd89bc3 0x378e063836702c9) (w 0xc126d5c1c71b55 0xc8c58a4de5842a 0x3762f580dc962b 0x35322f5c9671759))) (q (q (w 0x15742aa4bad8572 0x283e50782f29a9b 0x1f4204bc051012d 0x167c3af4de7888e) (w 0x6840d486ce9bd3 0x37b607086769bd7 0x250a29bc4330a6d 0x16944254a07940e)) (q (w 0x25a42234def90f6 0x360439e4df186e6 0x37ce189884e9b03 0x37d63e18313107d) (w 0x37de5c583131999 0x37e600680110d35 0x1a3a0bcc12702f1 0x242a6fdc00d0022)))) (q (q (q (w 0x37f6421877f101a 0x1e4443388231215 0x37fe10a81fc9217 0x42a6f2cde50215) (w 0x157456c4e01842a 0xa941794ad98736 0x38160c687249c07 0x1f5a703c4cd0e49)) (q (w 0x4c43b84e098b46 0x383612a8d169c17 0x383e61185a71a25 0x1fa43f685a710f9) (w 0x1f742d388389c23 0x21ec673887e9c27 0x339c3f74e1590e6 0x2eea70bc7e70fd6))) (q (q (w 0x21fa4b7c4cd12de 0x1d1a70cc7ef0b4e 0x1b3a70dc75b0b4e 0x213a70ec18d032a) (w 0x211a70fc87f0b4a 0x388e4398e218b4a 0x1f3a67eccfd0eb9 0x3372712c7bb0b4e)) (q (w 0x1b425b3c0e916ce 0x1d1a368ce1d177a 0x1d7a5dec7dd00de 0x10dc4b74e1d8b46) (w 0x38a60c68ab89c4f 0x249611185591249 0x73a0c4c1890e5d 0x200a715c38307de)))))) (q (q (q (q (q (w 0x1fb2716c713034e 0x1bfa717c5a10b52 0x2132718c1970322 0x38ce71787df0b46) (w 0x38d60cb81a70de5 0x38de38385a90df9 0x38e638385a10e29 0x1e021b3c3671861)) (q (w 0x37ea71dc011001a 0x128441f4dfb90d2 0x1bc7134e3d8e0a 0x37a66f4875a9c4f) (w 0x1fba71dc8451c75 0x16942694e3f8942 0x390e29487fe9c83 0x39164b1825b1689))) (q (q (w 0x231a71fce3f0df9 0x13b42778e3d086e 0x20bc03086e29c8f 0x3924147826c9c93) (w 0x2002724c84b0dc6 0xf661e983d91c8a 0x391643d85a70fd5 0x392e3f385a710e5)) (q (w 0x131c0b688f51c8d 0x23d626284bd021a 0x393671d85a91845 0x124a727c51b0929) (w 0x2ff42be8e5195d2 0x394e2878abd0756 0x72272ac3970951 0x10b44ba4e5781de)))) (q (q (q (w 0x396e0378bb09cb3 0x39461d58bfd1ca1 0x2a5429c8d6312e9 0x2dec57488c50792) (w 0x32ec28783ab17fa 0x14e62878e508793 0xb125fac74117e9 0x10dc47b42c583ae)) (q (w 0x1476284851c91ef 0x155a5fec3ab0925 0x2a8c4234d63847a 0x16a44174e518e6a) (w 0x389c39e4e5d8fba 0x389e41f8883109e 0x12a272fcaa10fd5 0x398624784950786))) (q (q (w 0x298c489c3831225 0x317c3ef4e638756 0x39961e8839a98bf 0x29165228cd70b25) (w 0x1f7a489c9130855 0x14a451c4cd7822a 0x2d761f78b5c9473 0x1392733c3e91705)) (q (w 0x16844254e69851e 0xd1a736c8811cd7 0x86c28f4e6f92e2 0x7142ab4e7183ee) (w 0x25364a6826a9ce7 0x36aa6fcc7331bf1 0x36aa73ac38307da 0x317273bc38307d6))))) (q (q (q (q (w 0x1fc26d4e798b52 0x2fa60388be89cf7 0x34d2695cc691a55 0x27b622a813d13da) (w 0x20fa695ccb51a55 0x1bb273ec6ef00c2 0x99469e4d219a42 0x2f960738be49a7b)) (q (w 0xf12688c0e51a21 0x6b46b043c58a12 0x232e05888ca9ac3 0x14d25c4c2af1711) (w 0x140c34a45358a02 0x36566ca8e2e8d2b 0x34ea31dc1930c75 0x28b45c64d3b8326))) (q (q (w 0x2b2e6e78aca971b 0x302273fc4f70afd 0x6345514c098026 0x25be0c6896e9547) (w 0x712740c4390831 0x96c68b4e8381d6 0xa3c29484e49d0b 0x1fac3f387ef0db2)) (q (w 0x3a1e73b84c089cb 0x1b8a744c39d152d 0x1b62745c6ed0b42 0x3a3e3768e8d8b46) (w 0x1c54748c5a30df9 0x1c442d386fc9d27 0x1b642d486e29d2b 0x3a661c2857e9d2f)))) (q (q (q (w 0x2ae274dcd610f09 0x8446714e9d830e 0x26ee0f989ba9d3f 0x32ea750c2b9038d) (w 0x27946a54ea383f2 0x2e9c33e4ea583f2 0x1b940c487529d4f 0x33543f041898da2)) (q (w 0xe4457246d18fde 0xe745924ae58702 0x128422086cc964b 0x35e60eb8d7899ab) (w 0x2f9c29c82170791 0x38743a3421796f6 0x308c2d18c208793 0x1f842d1885a8a73))) (q (q (w 0x308e02d8a3296f7 0x1fba70ec5a30fd5 0x3aae4428ea98b46 0x3ab63f085a710ad) (w 0x2b2a757cd35109d 0x2bc0e24acb914e 0x2152758c347134e 0xe7457e4eb38c5e)) (q (w 0x3ade2d387e09d6b 0x2b9275cc22b1a2d 0x23d2572c38d070a 0x297a47ac45507de) (w 0x15644a54ebb87de 0x9ec6138c729297 0x1cc6aa4ebd9a1e 0x160c23b8e609aab)))))))))) (q (q (q (q (q (w 0x11643b282bd01de 0x3b0607789b29d7f 0x1bdc761c31d11a1 0x3b1633d87710d1e) (w 0x3b1e3b8831d0ded 0x3b267188e350e91 0x9ba0d2c1a50db5 0x1b526d8c2691b62)) (q (w 0x390c2ce4ecb826e 0x19c432488a71252 0x3192766c4f10cf2 0x1bda767cc350352) (w 0x4ec61c8ed1834e 0x3b240c28ecf02fe 0x3b2e0c28ec91d96 0x3b4e3eb81a70df9))) (q (q (w 0xc9666089910649 0x3b5615c80ef14fd 0x6140728ecf0301 0x27d44c88b029d9f) (w 0x6bc4cf4ed781c2 0x1d740948cc49db3 0x3b6e0d081970e72 0x26da4cfc99f1d9d)) (q (w 0x6144cf4edd81d2 0x3b7e03b8ac4933f 0x222a770ccb51d9d 0x1a3a771c3070172) (w 0xd8c6ed4ee59ac2 0x2eb43b84ee78692 0x2f5a5d6c3650c9a 0x267c7654ee994fa)))) (q (q (q (w 0x7cc62986989dd7 0xd8c0a180411b22 0x8dc493834d06be 0x167c4004c538576) (w 0x1092777c23d1ddb 0x13042448995088a 0x2d8a212c3eb098a 0x167c28c8801098e)) (q (w 0x3bc63a4824f0fea 0x3bc4212c0750849 0x3bc606887f30ffa 0x3bc4779c5a10fed) (w 0x93c2948e690db6 0x343c2d287f69de3 0x2b7c1a688011deb 0x3bc677888050576))) (q (q (w 0x50c3928aa30fed 0x12843b88ef10262 0x3bc3a480d10dfe 0x1552778c7ff01e2) (w 0x2d8c1f789d793ae 0x1fdc4008eef1def 0x22ec40285a10b3e 0x3bca77ccef10ee2)) (q (w 0x1dc477c8efb8286 0x3b5477888bb100a 0x30e41b28c6e9de3 0x6140cd8ec90e4a) (w 0x3bc63f986ff1de2 0x273476b895f1369 0x28e4734869d092e 0x60c0d786db0882))))) (q (q (q (q (w 0x14a461c80e5198a 0x57c0844ef98ffe 0xfac4bb84c111c6 0x167c1e98a7482bf) (w 0x57c3fa8e5b15e6 0xd247738323004e 0x1dc42d087f71dde 0x1b6c07487f30ffa)) (q (w 0x20143ff85291cd2 0x1d2407488bb1daa 0x3bca53ac24f1df2 0x29d477d87710282) (w 0x29d607488bb100a 0x13bc201814d09a5 0x259c0b7808f0b42 0x1a9c35286030bca))) (q (q (w 0x1b6c02e84411472 0x1fec3f8824f111e 0x1a9677988048807 0x376a6c3c3231b0d) (w 0x2d9a6edcee70462 0xc8c0138b150362 0x100c352844d1bb6 0x1dc445d88051df6)) (q (w 0x127476b80e9091e 0x1d2453a84970932 0x1ffc3fe824f1df2 0x20143418eec8807) (w 0xd1c15c82bb038e 0x1d240c6872506ca 0x29d60c287f3198a 0x634392812d1c15)))) (q (w 0x29d458acc390e92 0x1b32201cef10806 0x14a44688e69063a 0x241418e8ecc94eb) (w 0x60c0388a750e1e 0x382e201824f01e2 0x1b9c3ac831d1a75 0x773ca750e1e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14647012050793696149510),(6,1026919682631073931),(8,1026919682631073939),(10,80274013634576),(12,1188999232510689289),(17,12215115830),(18,14027440272),(21,7822338328240803946633),(24,4464548965583463874585),(26,454634856505781752285016908601761049657410),(30,6494024117452704669832),(43,134706483552362),(75,62870046285209169762017416),(85,282270278373146871828672757766),(98,64383048328715367900954771),(100,133604958249113),(101,954861537494999186),(110,14462490561363849658374),(128,945857637379203225),(139,711654509138894875),(140,117570471193471488694116358),(142,117570471175457090184601610),(145,1825580289944514897476308764278790),(175,2542583074383623426623823554548601664744546440),(188,5866771764703841624203),(196,86871888756769),(210,648571676950536217),(220,9799024675),(224,194621209395299),(225,106663836270730),(226,106664104706186),(227,106664641577098),(228,15234908298),(230,14905419600110310195234),(231,106663970488458),(232,106664238923914),(233,106664775794826),(240,107214464712872),(243,2089335797133173826439968242941962),(247,10847144907794660253702),(248,10847144912192706764806),(253,1040455772025569454),(254,126455515512999),(255,126456052383911),(256,126456052433063),(260,1026919683100868776),(261,212523165492200682788326650029407069528578917757329434),(267,133056410960079),(276,10994736881380184383498),(278,73448995856160252103032896),(282,1058472916629209118),(287,837765199746654346),(288,1053937981860438154),(289,8633913992245169733770),(290,1053944579064422538),(294,63474139989883294159470606),(295,1425454),(300,1058459725644046478),(329,11806208971938969419793),(334,101716705263788),(335,11879694480),(336,7785458355289642426507),(340,11437499272096421175318),(342,11289920815357093109778),(352,837769598330101906),(353,1089971177462849682),(354,8929264565456276480169),(360,1058448728716075162),(367,8966135553747634798738),(378,12416606375),(390,123617129618052973334986786),(394,842270998598623371),(402,8486326528306452881555),(403,12416630936),(404,11806208971939372072977),(429,247606446115881701997610811420),(435,851274898848587840),(452,29319845686869884500394006),(453,14499591248083033849922),(464,1468216364308684806),(465,1468229558448218118),(470,126457663258823),(473,891425031574052344718489354278),(480,133605361328329),(482,133606300934298),(484,133053390503966),(490,1589832797848731696),(492,73450766716523544792621120),(493,12175328519691929477130),(496,8412670175645416308881),(499,828762947421692051),(504,981897982156300426),(505,8634062630277010899082),(506,70730204160228680669446282),(513,569508942105633934208410591296),(521,1058459725644292241),(530,564566854240583135817310019723),(547,12987016787981905813536),(548,13577348635934797389872),(558,1089990970819895442),(566,1058466323519676623),(593,297135835857880420980431011864),(617,247616118703174372530829410332),(619,8412710713539151020189),(621,1058460275534053515),(626,569508638434986197484831105056),(627,1053958323832209555),(634,14295441555),(636,1094493470600011923),(637,16242229475),(638,16242262243),(650,13208413754460270542886),(652,279803768724178316658479456278),(654,127008962789574),(658,1058466322915647630),(665,2271889873848535090615370251567138),(666,297137347494716228791800496162),(667,12987052816778924777545),(668,1089973376486047912),(669,15638249640),(670,15638003880),(672,1094478076094898315),(676,133605830910133),(685,1058460275534569670),(689,130307833036972),(710,1675403390463148084),(713,134706416484532),(714,111225640025567413313937456),(725,1837531327244222522),(737,14351864145614343323654),(738,1860017436120989718),(739,14499438098204019736582),(740,102816283861146),(741,14315123789751604543522),(742,2312442300355490579888528234397714),(743,14942159955973048975366),(744,15089733908562725388294),(745,15089887040847405711394),(746,3449143),(747,34155991687204313848217632),(748,3514655),(749,3547439),(750,120407194820704),(751,3350793),(752,3481873),(753,3514641),(754,3547409),(755,3318037),(756,3350805),(757,1932165742687092768),(759,3449113),(760,3514649),(761,3547417),(762,14206428078128464511811598),(763,3416349),(764,15839617219),(768,500915750973232424705161973518060919259202),(769,3547423),(770,14499591230488700059682),(771,14647165183078376472610),(772,14794739135668052885538),(773,1783488131715776570),(774,3187043),(775,58639802166859630602739885),(776,2069053383298060412922936460328966),(779,3186987),(782,750248187656341085507639566350),(784,3481903),(786,34155991687194967395319822),(787,3186995),(788,14315123807345938333762),(789,932341341543014539),(790,2892087),(791,843872),(794,3547447),(796,3383611),(797,2398346971400487747601),(798,9799024707),(804,3547457),(805,3187015),(806,846779546028187787),(807,3252579),(808,108210888601076362436526152),(809,14942313105852063088706),(810,15052993570294320398402),(811,3252585),(813,1837524727892598790),(814,3187019),(815,1504311682318065678),(817,3481935),(818,3514703),(820,87971601793177),(821,8965991421517195591818),(822,9799024741),(826,34156139369260889183739936),(827,86871217618974),(829,126453636218982),(830,133050705985650),(833,1058449279075721355),(834,2941263),(835,1400676115538296870),(838,7969714099905478418568),(839,9799024752),(840,927820695659610193),(841,129205166907531),(842,32947139713123221101887532),(843,120960977158219),(844,1094477526137757862),(845,85771705991196),(848,299615645646426766220542205984),(849,9799024760),(850,16242131008),(852,3383667),(855,222109201236019),(857,128652659474538),(859,36574286156395326617550880),(860,15369126026),(861,1445681871819456550),(864,15705358563),(865,16443400371),(866,4316799350066922192914),(867,1090000867430719627),(868,133605159518355),(869,96718234826095207838384153),(872,56218887949227136333053984),(873,8634067138824709456076),(874,824246703410593939),(879,11806208973589243494429),(891,83572682735640),(892,1094495120471482569),(910,1053937981860438171),(928,1035943925054292115),(929,16926990841650492131713038),(945,34156139337730741036646417),(946,133605159788691),(948,100065357152310),(950,102264380407866),(952,9799024704),(954,539798683541831705747122258066),(955,8633918497494601515146),(956,8560329705972183711912),(958,113259496685646),(960,119856566452314),(962,9799024736),(963,1445717610041311280),(964,34156139261156903793066016),(965,14497234967),(967,101167351906343),(969,134156727836850),(971,133605831123122),(973,24181431311140196295327758),(975,824246703410585742),(979,932333094467453073),(981,11806425149670160719904),(982,116009685147786),(983,8966176086145690189971),(984,6715330995445109481526),(985,1589806406348177440),(1012,15704998003),(1035,23879015370781403396653070),(1091,133605361385670),(1092,783705507583754289),(1093,8929061901822569136274),(1094,95665095319569),(1095,95667176218673),(1096,1094475876802936979),(1097,12322934001327489499206),(1098,103366643826715),(1099,196819561537571),(1100,1026942225639678146),(1101,299615645646426784365235789894),(1102,113813011112078),(1103,3088695),(1104,14631256171),(1105,111227595520068409375907920),(1106,3383655),(1107,3449209),(1108,11142049619144025038865),(1109,36574286156398625823326246),(1110,1062978719374221482),(1111,126451421356128),(1112,3383583),(1113,2629919),(1114,1445673074652561430),(1115,1058466873409683663),(1116,7674777888649368551568),(1117,8966153550553756844182),(1118,126454038577241),(1119,69518842983037269615321177),(1120,100617260548153),(1121,19647258394216945615585302),(1122,1040456873416392902),(1123,10201464921),(1124,783720354011021455),(1125,103366643605651),(1126,1292568830941724704),(1127,1950094376537817120),(1128,299615645461891771489036132384),(1129,1445722008624889912),(1130,3088753),(1131,851278747542053002),(1132,837722313356206107),(1133,113813011087441),(1134,36574286196931022469922886),(1135,1094503917638443206),(1136,14631256176),(1137,1026940025743884441),(1138,3383599),(1139,100617260703894),(1140,1697910392007360544),(1141,299615645461932312132019552281),(1142,36574286124865180886564896),(1143,12986944725439260139551),(1144,133605428519114),(1145,13872496542763753201752),(1146,40380067280503680277145732952751333398),(1147,279803768576604355822398652430),(1148,1094475876802961555),(1149,116560246309013),(1150,14631256184),(1151,119859250970654),(1152,73450766883216111613165715),(1153,126458468450406),(1154,1035907085978312785),(1155,711647912471961630),(1156,788217906391629963),(1157,33853022344527157685223464),(1158,133605830647955),(1159,3481959),(1160,1040456872140914830),(1161,8412692695292820635790),(1162,1441253589946597408),(1163,269902968788123804504984715298),(1164,111526358554691710335696904),(1165,1058448728514674830),(1166,11142297321521979711530),(1167,1445681871819456526),(1168,133606435152011),(1169,990912328638914707),(1170,71635164107590728847581198),(1171,1094478076094898346),(1172,11806425149669892284448),(1173,981870488190722141),(1174,96768164479022),(1175,702623118883528763),(1176,87971601735822),(1177,1094478076094701715),(1178,127008090218643),(1179,10604380193),(1180,12987016787981636935697),(1181,1020099166546597742856454406176),(1182,1094481374629748874),(1183,981898531575742554),(1184,100615985512590),(1185,11437526296992653131814),(1186,13577348635934796931113),(1187,14027399318),(1188,87421510402081),(1189,1058442681200500845),(1190,14508844018487257410519054),(1191,10551974489564368805902),(1192,1891538234929102862),(1193,7490080713748104462364),(1194,1445681871819423758),(1195,14508844000472858901004302),(1196,1040455771757142191),(1197,19647258394216945615552526),(1198,87971601784974),(1199,100953275647418391828496463),(1200,932341340871843994),(1201,1094503917571096746),(1202,927841585306673206),(1203,3514721),(1204,2892097),(1205,29319845686888028321480733),(1206,24181431311148993462222862),(1207,3579078221848289452046),(1208,86322065391674),(1209,87421711761561),(1210,127007553347786),(1211,120410416455834),(1212,8043496567099238236206),(1213,8043496568752062545998),(1214,878304192523108507),(1215,14765744323),(1216,3383607),(1217,36574286156372784414244886),(1218,36574286084320138514333728),(1219,1400655221998616608),(1220,19647073926779507122053142),(1221,1292563332980850710),(1222,1292563883072208918),(1223,2547999),(1224,126456253759655),(1225,1040432131183337622),(1226,1026942225773822146),(1227,12214599737),(1228,932341340804694166),(1229,932333094467485835),(1230,986376289995923603),(1231,56524034363532247846101025),(1232,133606032556210),(1233,16309330098),(1234,3023159),(1235,103366643826827),(1236,842270997189091467),(1237,1589797059895279630),(1238,29319845722916825407553568),(1239,986391133402873998),(1240,931039112868091513011654033446),(1241,120411019985043),(1242,716152614697943104),(1243,100615381467274),(1244,102815008776282),(1245,8670811988390934077609),(1246,842269348257251467),(1247,1597590),(1248,29319698112943135964528654),(1249,1062978718233223343),(1250,1094504467595583658),(1251,19647258394225192422604814),(1252,120407261962387),(1253,716157562165067866),(1254,3383631),(1255,2892111),(1256,114363102470286),(1257,2744607),(1258,15705260218),(1259,8670965121224363294874),(1260,990912328639307915),(1261,1044962120432017583),(1262,1040432130981970062),(1263,8486340029205837258813),(1264,8929061886975671803965),(1265,842269348726947979),(1266,15503745190),(1267,19647110820264355939139598),(1268,119859251167286),(1269,932353985255563403),(1270,1094495116645810315),(1271,842269899086766219),(1272,932347939015483531),(1273,1058442130840871051),(1274,842274297670213779),(1275,3481969),(1276,1058448728715903115),(1277,129206173802669),(1278,8966176072400452870315),(1279,12416630957),(1280,8486484158686758821927),(1281,8412701701942118252738),(1282,103366643761203),(1283,767579650770084912868771586086),(1284,8080606234080112173199),(1285,2292159902540046377453516002746374),(1286,102816753819802),(1287,16624574905800796888285198),(1288,2028448957264014187361744988487686),(1289,129206173147179),(1290,13872496542212319518776),(1291,13872496542762679066649),(1292,1855518784631472160),(1293,19647258394225192691040270),(1294,571996609764109550677930729494),(1295,1441255788969918496),(1296,83567246254135),(1297,1053962173465305238),(1298,990912328639144095),(1299,1062978719844098255),(1300,87421509361679),(1301,13208332681418425950255),(1302,14698438810),(1303,129207784136843),(1304,129207784399021),(1305,1058466322848465038),(1306,129207784038539),(1307,96718529974000387191210001),(1308,111225640025575111036100625),(1309,13872496541113814548536),(1310,1058448728581857422),(1311,711635265403674654),(1312,8412701701392228221122),(1313,120410080764051),(1314,134706416222358),(1315,279794095952431733781381193750),(1316,19647258430258388293386262),(1317,990912328639144083),(1318,1094477525197996179),(1319,103915594293390),(1320,96218677321870),(1321,8634058125577939419334),(1322,1693481561116835896),(1323,95667175825457),(1324,79169199677487),(1325,10201014327),(1326,118761148981398),(1327,133605361270938),(1328,3449191),(1329,127007486197902),(1330,114363102093451),(1331,1026942225169875094),(1332,1026942225169916054),(1333,14094508182),(1334,120410617782426),(1335,120407194755214),(1336,99517681959056),(1337,12416557208),(1338,25258252886511972887645699080181899296),(1339,1693488158186733624),(1340,846779546229530781),(1341,1094495670428213395),(1342,113812541137055),(1343,1035928531555958934),(1344,129207784661197),(1345,720663361889640587),(1346,8539496118570289373311757392994342),(1347,1094477526070509718),(1348,1094477526070542490),(1349,12987016787981636993041),(1350,1099011914909311159),(1351,133605361385622),(1352,129207314784410),(1353,1914091971287842864),(1354,127008090243279),(1355,1058466322915647686),(1356,19647110851799450076315670),(1357,6715263390866586460175),(1358,63173938059685388611739663),(1359,15680241428789941633041),(1360,14160887867),(1361,3579078226246335963158),(1362,1094495119531794579),(1363,1094498968359362743),(1364,127007620407462),(1365,8412701700842472407194),(1366,16926990841650492131688462),(1367,128657491673142),(1368,986391685037965471),(1369,134702725243050),(1370,1292586425275514912),(1371,29319698112917294823981070),(1372,10551803340134145040406),(1373,121508585619610),(1374,127007687565462),(1375,1094490172064940138),(1376,14462706746241732370438),(1377,129207784562893),(1378,716156463458951310),(1379,932332544308986001),(1380,113810125037713),(1381,8539194059085083488655533243170882),(1382,29319698112943136233275424),(1383,1053937981860438159),(1384,127007485812883),(1385,102815746965565),(1386,29319698112917294823981078),(1387,13577312604388730871887),(1388,71032804635587153480974530),(1389,1661881594719895584),(1390,8929070911221921120426),(1391,8966176068551893532811),(1392,12987052816778052313120),(1393,126455716888743),(1394,1597623),(1395,36573843362462369485094944),(1396,1040456873416532166),(1397,55917283791708376690819104),(1398,824251651682672790),(1399,8744783628215627874498),(1400,8486475166888452751554),(1401,34156139369260888915304480),(1402,8744815162209313816770),(1403,111225344855148633803726895),(1404,14094090329),(1405,289712427268365160154757873716),(1406,13208413754460270772294),(1407,824256049930616982),(1408,1040455771153162409),(1409,842273746773524627),(1410,1058466873409683661),(1411,123615100291544634567647238),(1412,1508759207657734176),(1413,29319845686895725909377038),(1414,240188175867049786649616834577),(1415,12322843926036474355726),(1416,986403780672577675),(1417,102816619479187),(1418,842258348979519521),(1419,1062978718233125003),(1420,34155069322960886986653713),(1421,1094475876803010707),(1422,846779546028163211),(1423,100065759207481),(1424,133605495554226),(1425,842274297670443158),(1426,14496096279),(1427,8966176069101918019757),(1428,122407096840658888262115334),(1429,16617053857906804223007045228454862882),(1430,986403780672577695),(1431,120410079993883),(1432,29319845722916825340444701),(1433,1094498968963309715),(1434,851283146058317978),(1435,100957333674368742474727496),(1436,118761349963929),(1437,1026942224498704541),(1438,2744641),(1439,11806461196059701379097),(1440,10551785325185745502233),(1441,130306826453197),(1442,1094504467595583690),(1443,127008090169494),(1444,1094478076094660755),(1445,16309305557),(1446,1094503917571219669),(1447,133605830860978),(1448,133605830877365),(1449,1067466375008968842),(1450,8707921672962785788108),(1451,29319845722916825407619104),(1452,102816485294234),(1453,8523422704279586660546),(1454,1094503916765421707),(1455,1094495120471285913),(1456,1058466873409224843),(1457,1058466873409495179),(1458,134706416484531),(1459,65289816507440175504367752),(1460,127008761258150),(1461,133605831188690),(1462,11437508310082001494038),(1463,986391685037965469),(1464,601710194387062244390360170690),(1465,14094483479),(1466,14093443095),(1467,1094478076094898330),(1468,932332544577454225),(1469,16241868896),(1470,1089975025887764626),(1471,73146911988722182323912850),(1472,8929066404872709161106),(1473,8670987639222433071242),(1474,932325396946477102),(1475,1103511116020621519),(1476,8966135536155247419546),(1477,819754099772031030),(1478,8412701696994047139994),(1479,1058470171206344843),(1480,120409073991837),(1481,102815746990234),(1482,995415378108162204),(1483,123616834470152191827386402),(1484,1058449279075868826),(1485,1090000317876617386),(1486,1026942225639629000),(1487,986375739837407374),(1488,932356186829086859),(1489,1035927981598785678),(1490,8671005642625087815819),(1491,120960977551507),(1492,1044962122311000233),(1493,12214255646),(1494,842273747377561664),(1495,71032730812578761746538634),(1496,34155733468823776722681870),(1497,73450582456301174027010102),(1498,1040428282691272873),(1499,103366643761299),(1500,7674777879852000403510),(1501,10551947455322220896270),(1502,7600896314764337471503),(1503,8412701701392093954202),(1504,8523422703179470684310),(1505,972886384183664778),(1506,106664641618058),(1507,68916852324294334302339214),(1508,8966135548799832473746),(1509,8966135540002464161930),(1510,126457931743382),(1511,133605831172274),(1512,16616688737389691836617105506075492358),(1513,8929066404873044705419),(1514,1040432681274695830),(1515,873794544776364170),(1516,981872140075745370),(1517,8043465016613079097377),(1518,11806208973588706598929),(1519,52780920610863),(1520,102815075917971),(1521,1040450824424702118),(1522,87421308977176),(1523,127008761307302),(1524,986376289995858059),(1525,13893132430),(1526,8523422699330777702594),(1527,1040455772629549230),(1528,1058470171944542378),(1529,68312389414469424307585130),(1530,73148498539320759702372502),(1531,11031603344631304355874),(1532,279794095952418218034696757270),(1533,995409330659524750),(1534,127008090218646),(1535,127558852665510),(1536,1445686270402904102),(1537,986391133067272331),(1538,120410080534685),(1539,1035927976296177703),(1540,1099011909875818634),(1541,87421510402063),(1542,8043496572600890507354),(1543,129207784546474),(1544,13577312602188029493265),(1545,1099011912359174291),(1546,134156727894235),(1547,837756402579406875),(1548,160949132097932079029763121166),(1549,12322934001327489499150),(1550,927803650880184367),(1551,927828388952268815),(1552,1089970077414260850),(1553,1058466322848464911),(1554,986391134678106271),(1555,7158129430352400441490),(1556,846779545692659851),(1557,7158183480145401471146),(1558,133055739748507),(1559,5829855740962542395422),(1560,98967590600768),(1561,842260551761551502),(1562,788217355763310656),(1563,36574286124867380446691360),(1564,102815008776256),(1565,1094503917571063974),(1566,1094503917638443174),(1567,102816753819818),(1568,14496784531),(1569,101716571013289),(1570,1589827849979445286),(1571,8929066404873380405418),(1572,986391134476787871),(1573,11806208974138932191257),(1574,129207784300717),(1575,842269349196808334),(1576,120960977158291),(1577,601707774764319385980985639051),(1578,113259362132049),(1579,87421577068602),(1580,6899906536318096859289),(1581,702645111263797276),(1582,981868288160776281),(1583,981886983817895994),(1584,87971601817747),(1585,1094501167113879699),(1586,788217355763310608),(1587,100615985447050),(1588,824246152782291087),(1589,986391685037899935),(1590,846779544618786955),(1591,7158183480144327598234),(1592,73146911988722732079726738),(1593,1094495116310208651),(1594,102816485359786),(1595,1058470170803527855),(1596,1058456975657263213),(1597,986399381686542483),(1598,36574175493945280184918033),(1599,7969939295830436675730),(1600,1099011912090706067),(1601,1058466873409249419),(1602,129758144512139),(1603,111225640025577860217970735),(1604,65289410570967669760229521),(1605,133055537987614),(1606,7490215850328657715346),(1607,990912328639144093),(1608,15638143161),(1609,1094503917571219657),(1610,71032915316044996990574763),(1611,986394982230515867),(1612,71032804604059206437519502),(1613,1040455772025569327),(1614,129207314276491),(1615,133605830836371),(1616,96768768655499),(1617,128104850071694),(1618,6899906529720758616202),(1619,102816619421838),(1620,842269899086880907),(1621,7158183480145334190231),(1622,7600878300365559554063),(1623,7600761199081552486428),(1624,702614872478982169),(1625,8671001163217602461900),(1626,824246703410618515),(1627,73448995838140904985714752),(1628,7158129430351393734795),(1629,127008760987814),(1630,873798944500670602),(1631,1094498966211584147),(1632,828762947488833683),(1633,1058472370967634059),(1634,824246703410593945),(1635,8707921672960638042284),(1636,1089997561312190569),(1637,564559297458000805908477755530),(1638,98967590600824),(1639,8634098664021563957402),(1640,13087727775),(1641,824254949747802251),(1642,45944494352646820818788433),(1643,8043618117555973234715),(1644,8043492070650799120522),(1645,927828395059970191),(1646,101167352135833),(1647,124806650757288),(1648,8412557571359201657000),(1649,1026919682631073959),(1650,65893947393870761792094364),(1651,13872496542763753201720),(1652,8670843516337842946223),(1653,123615100178952994481725446),(1654,990912328102273181),(1655,1058466323049701515),(1656,8929246549407895470222),(1657,102816686727315),(1658,153824247165813226898073070772647151149090),(1659,8523220017004298854539),(1660,7158165463547197448330),(1661,8670987630975357599883),(1662,711647909250457630),(1663,8486448143090121597095),(1664,711653963410259998),(1665,1040432681274720431),(1666,114363102224523),(1667,69823878640316744065187990),(1668,66195846802871445708161179),(1669,8375664084311025746090),(1670,102816485359770),(1671,133605361016971),(1672,824246153117777944),(1673,1053941280395296874),(1674,846779546028318867),(1675,1026919682631098536),(1676,927840490828922958),(1677,8486430115490425069607),(1678,981870484633411611),(1679,1769667),(1680,8929151952371149299727),(1681,981870490472759389),(1682,873792346222944394),(1683,8486186877128538316823),(1684,69518842685763405895426071),(1685,824246703410618513),(1686,12987052816778924785689),(1687,1035926881885814886),(1688,101167352135839),(1689,1035927977906790439),(1690,1094500068474699926),(1691,927794302950825999),(1692,23878056036510077672480790),(1693,2398328957001978265617),(1694,9664077871),(1695,1099011913835569335),(1696,1058466321506099357),(1697,112736502093620529255030818),(1698,2373324208112046637570627813646370),(1699,1058470171944239243),(1700,411078048925814595148352666896638757109794),(1701,8523269561548874842287),(1702,129206375235754),(1703,12987485162342346924063),(1704,1094495670428459155),(1705,788217906391629969),(1706,1058442681200550027),(1707,1058470169058599051),(1708,932341891634380939),(1709,1058459723698135179),(1710,1058466873409659027),(1711,12323339334091253866510),(1712,87421711687819),(1713,1058470170803527819),(1714,129206509478058),(1715,10588940058399664103456),(1716,122406174417886809864421391),(1717,15237276345301798739990),(1718,1292559484488859662),(1719,581900735574761486513669161099),(1720,129206173704365),(1721,1094503917570941109),(1722,113652751966364216383176756),(1723,103916131229862),(1724,8929061902373466005673),(1725,101167352037399),(1726,101167350997015),(1727,1058443230822129803),(1728,819740898450939932),(1729,127558852329543),(1730,3288653839),(1731,65288746528713412862705809),(1732,1058448728514478119),(1733,1589801458478759958),(1734,127558851551271),(1735,10551893420373096783894),(1736,564566551012904980684949651611),(1737,16242262107),(1738,1089974474453958747),(1739,67132504457827065467285634022837059613),(1740,15369650290),(1741,15704260699),(1742,31074314831330990329219108196030078990),(1743,133056612122702),(1744,128657491869774),(1745,23878683284360327426474001),(1746,1292595222710714416),(1747,130305953980587),(1748,1062978719373934731),(1749,873799495061749898),(1750,15705350259),(1751,16242262136),(1752,91281500151093737711550502),(1753,34155991763780352463994912),(1754,6936682921528617173085),(1755,8043492070650799079567),(1756,981870488190181403),(1757,13023910258534722691104),(1758,279803768724178326555694850080),(1759,8412557569709464420506),(1760,15938405764483546472462),(1761,1292663392767180848),(1762,123314123386407213708361757),(1763,15705260099),(1764,29231147898225489307122973059942490050185186770973),(1765,16617317571321613030285861654378921990),(1766,12987449133545864831007),(1767,206716307021912),(1768,100616455241785),(1769,6491118844266153468700924303376398),(1770,63169953157563434016129046),(1771,16242262234),(1772,8117346603139205382289),(1773,8412557571358463312011),(1774,986401580642426958),(1775,6863008500583537827867),(1776,66498483964537087903039633),(1777,8117382631936224346265),(1778,65288783485260751829147798),(1779,106392187177829944342790176),(1780,133056611729438),(1781,702640713217089569),(1782,6752219983841594523678),(1783,15705260144),(1784,279803768724178326555963293728),(1785,981834201152561207),(1786,927841584031473721),(1787,6715425585332478287929),(1788,810742502202245148),(1789,98967590600816),(1790,539769061058762446553242501160),(1791,126455515504777),(1792,65288783422209257534333078),(1793,1396214294466838550),(1794,702614872478982175),(1795,702614874425614400),(1796,12483190848),(1797,21011171405423398582761438692406311211335875756064),(1798,1026919682966642856),(1799,1053944579467083944),(1800,16242262202),(1801,128656686399566),(1802,13873005512194010202168),(1803,13872987473606244515896),(1804,15704998008),(1805,128655343992862),(1806,12483190896),(1807,15705260152),(1808,126458467803238),(1809,128658297274470),(1810,128655344189494),(1811,539804122564060589540648419359),(1812,10551974491763392094230),(1813,1058466322579792018),(1814,83570400698401),(1815,16241868891),(1816,83569393541151),(1817,16242131130),(1818,711652310518341665),(1819,119859250921496),(1820,133055537938456),(1821,981883686357368922),(1822,927825092632322126),(1823,837753100084912186),(1824,264949394984034486422730194972),(1825,1035894442332856384),(1826,15704998000),(1827,12987435652984156684320),(1828,91281943089141334170525734),(1829,128658297012326),(1830,981886985429156008),(1831,1040456322586566806),(1832,4665493997848883160966842890313750),(1833,1094501716937040022),(1834,119310770569368),(1835,124806851911818),(1836,127007486197841),(1837,279803768576604378913216659487),(1838,119860593377358),(1839,14161494128),(1840,116562326651030),(1841,8523422702080093708430),(1842,4706083593994918287299230551261320),(1843,71032730817082911062605962),(1844,34155991763778151293124625),(1845,14630674544),(1846,16242131056),(1847,6936818042712181391418),(1848,1040455771018895529),(1849,8670987639222969712778),(1850,8670902071379134701714),(1851,8080606261020429050002),(1852,981868288160768059),(1853,1058460275534192779),(1854,927820696128970767),(1855,1099011915513651410),(1856,12322861933837510909966),(1857,7158160953350030549130),(1858,1067478468093370536),(1859,66499000685055179610079378),(1860,1058466322915647559),(1861,133055537872912),(1862,102264246001680),(1863,133053390389264),(1864,102264782872600),(1865,133053390454808),(1866,128655343943704),(1867,119859250855952),(1868,134156727894211),(1869,716158662213771360),(1870,10551803339584254976022),(1871,1026919682966651047),(1872,873801144329461898),(1873,1040455771018879144),(1874,1040432681274704047),(1875,8929215044003524853874),(1876,12483231859),(1877,16241868920),(1878,15704997984),(1879,8966144525210345209946),(1880,7158183480145535656087),(1881,1884256),(1882,13208765039629923311714),(1883,12483125344),(1884,8412557569709665771688),(1885,1094503916765397131),(1886,73450324089288103625375883),(1887,133602944942227),(1888,120411020255379),(1889,299615645461891771488432029721),(1890,569498362639491115160361623584),(1891,684627416971157561),(1892,86871619936289),(1893,6899906538516649877537),(1894,4665253824485124728358718654504992),(1895,55314813323951546275995681),(1896,5608467799826112192545),(1897,837753100084658209),(1898,1035930730914758803),(1899,8486344547653704163475),(1900,842260551761551505),(1901,463044888952626808006220718113),(1902,100615582793866),(1903,788217356233130129),(1904,453138950786731582889212518433),(1905,8929174493463661822102),(1906,716158662213771376),(1907,2564800781545168580897489120350683604126531606),(1908,7637740263871517671562),(1909,6899906538517119639585),(1910,15704416320),(1913,14630674496),(1914,1094468727024214080),(1915,8670956105777630363787)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577467,get4 s2577467 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577467 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c2212c00f0849 0x1bc49d8eef9162 0x1bc2778c28d086e 0x38e455182bb0b92) (w 0x3bc438284250e0e 0x234418e870d0de6 0x2f46da45c981a2 0x3e4276836500a2)) (q (w 0x10942f789671ca2 0x24a441b86430c8e 0x1c3c3ac831d1de2 0x34477385c910c2) (w 0x17262ac85c0817b 0x167c2638b630e21 0x1c426dac28d135a 0xd3c1a4823d0b3e))) (q (q (w 0xc7438a8e391b6a 0x2e3c4394db591a2 0x10b421b88370b3e 0x1c3c43b831d1d9a) (w 0x2f445d84fb1b6a 0x2f6201824f1c16 0x2f46daced51d89 0x2a8c38340bd849e)) (q (w 0x1d62705c6f30de2 0x382c18e88d11ca2 0x211c2d088769c17 0x38e418e88d11ca3) (w 0x50c70580d11176 0x36d4127813b0262 0x2f6201824f017a 0x38e456f85a50e21)))) (q (q (q (w 0x3bba6dac4a118ba 0x3354366893b00ba 0x36d266ac4a1051a 0x3bc471e870d084a) (w 0x128407886f319aa 0xd3c50c4db581a2 0x5b471c89271162 0x36d40868143008e)) (q (w 0xa3406880f10de6 0x2e4c0db4a198942 0x60c0be80710086 0xe944bb839a9727) (w 0x106c4e6893a92ef 0x382e21b806f1b6b 0x38e422689771c7a 0x1c0c1468b930de6))) (q (q (w 0xe7424784a10e1a 0x38e25c9c4970926 0x286445d8b930286 0x2f42508ed50dee) (w 0x31ba05ec403049e 0x2e4e1b28a198252 0x69c76486f10e06 0x100c05e81850342)) (q (w 0x88c1a78a1a817b 0x3bbe1a683470e07 0x375a77cc0e90179 0x321277dc349047a) (w 0x19144fb8c870ab2 0x3bec1a783731bae 0x13ec1278e51051a 0x13042f586229dfb))))) (q (q (q (q (w 0x17ae111804b04d2 0x13045b383e511c5 0x26b45e684c7089a 0xd245c8834f02be) (w 0x7f46ff81d90bd6 0x2344184830503c6 0x2c007824f051a 0x2f477c88bb1dfa)) (q (w 0x1e3c2f54eff8806 0x131c5b188728bd7 0xd241a789ad0b3e 0x21dc6ed83230bd6) (w 0x22ec77e8eff10c2 0x93c201828d1df2 0xae44db45eb817a 0x3b5c691478f868e))) (q (q (w 0x1e3c1a78365135a 0x1e3e074824f051a 0xd241a382b90389 0xc2476b8daa9df3) (w 0xfa441b4efd91a2 0x13c433d843709ce 0x259c25f84c11dfa 0xdcc4d68647098e)) (q (w 0x1e3c5168ef9069e 0x93c201828d0bd6 0x155c6eb45eb817a 0x11c27d80490286) (w 0x17ac05e80e91176 0x3b5e76b81468f1f 0x3b5c0968d9512e1 0x3b5e07488bb065a)))) (q (q (q (w 0xd940a380131df9 0x22ec6528e511dae 0x194a652c24f01d2 0x23cc6cb84ed08ce) (w 0x10fc453863f0cde 0x2b542fe88b1087a 0x3444db465382da 0x18f433b869b0ca6)) (q (w 0x4d433d866d0372 0x1e3c6528141027e 0x93c20185eb021a 0x168441741b9817a) (w 0x10dc5c785eb907a 0x14a44fb856d085a 0xdcc7288dd70c8a 0x22ec27d8efb069e))) (q (q (w 0x93c201828d01d2 0x300c0c1466d817a 0x2e3e6e889288f1f 0x2d9a601cdad10d9) (w 0x376c4ca8323005a 0x130422684dd1806 0x3c025823d1622 0x37946c381b4805b)) (q (w 0x36a46014ca58646 0x23ec6528ddb0a16 0xd345c8848f089a 0x3a445d878f005a) (w 0x6e424b80bd0cda 0x3a476a89b6805b 0xb605e802d0cdb 0x15640fe8dd10d41)))))) (q (q (q (q (q (w 0x1b0c23985c1194a 0x123c19f845d185a 0x3a445d8e5114fe 0x2c09d81310286) (w 0x125c016866d049e 0xb605e84030372 0x3be411e82bb1bd1 0x1d341b28349068e)) (q (w 0x61405e8cc50e32 0x100c01681970342 0x4ec0988718817b 0x7f60728dec8373) (w 0x117609b81290d35 0x117438c812d0ced 0x6840cb80bd0372 0x37ba016c403005a))) (q (q (w 0x2a8c39c83650d06 0x5441ad40bd9096 0x3e459f84ed05ae 0x17bc31f866f0b36) (w 0x17f44588283114e 0x20ec037817113ce 0x34ec37580bd084a 0x93c06880f10eba)) (q (w 0x80c4338791065a 0x2f618e88691bb6 0x8f4201c59f10f5 0x131c5b1887a8cdb) (w 0xd241a780310b3e 0x22ec4408e6b0cda 0x200c4638713017a 0x2a4420140bd805a)))) (q (q (q (w 0x2f342268b6711c6 0x19b41a48b9102be 0x37fc440800b001e 0x376c19188bb060a) (w 0x3a445d8e6d10d2 0xdca05ec02d017a 0x3b54347415f8d76 0x231a05ec02d017a)) (q (w 0x22ec0688aa301d2 0x1d7439c884b1cda 0x19b609d81310286 0x2bc0a088bb1cd9) (w 0xb405e866d0d1e 0x61476d8e2c817b 0xb60168803017a 0x2f6468831d1c6d))) (q (q (w 0x10943fa8c1f11ed 0x39a436d85a90fee 0x1bfc3a485290942 0x3443fe87ff0fae) (w 0x2f473c8e3e8cdb 0x3bc438246a19206 0xc7438686f3084a 0x1aee0688ee711a2)) (q (w 0x335477884251c79 0x344250870d0de6 0x109477888368f1f 0x3b9c35d88610eb2) (w 0x3c433686a10f1e 0x1096068802d049e 0x131c26e8b310d9d 0x1b6437083eb0982))))) (q (q (q (q (w 0x109607484248cdb 0x1f5c350c5a90fed 0x29d42508e368d77 0x218618e8dba8f1f) (w 0x1e3c45e870f09e2 0x1a9c3248b8e8f1f 0x25aa47bc24f1146 0x1f9c4238735099a)) (q (w 0x78c3c781ab11ee 0x1aec49d88e504da 0x1e3e447805b049e 0x228c3ff89df06e5) (w 0x19e4339864913ee 0x301426084c709de 0x1144478c550f1e 0x5f40c1807100fe))) (q (q (w 0x223e56d856c8f1f 0x397426dc07509b5 0x2754447842d086e 0x14a41468e691d2e) (w 0x110426d8e969147 0x2bd247bc9d5085a 0x2bf427985510a16 0xe9447b893b114a)) (q (w 0x27541ce800f07da 0x23ec7058e5c91f7 0xe7471988ff089e 0x228c24b848f0926) (w 0x1aec4818a75851a 0xb4212878f049e 0x168c69a88049547 0x168c4024adb8ffa)))) (q (q (q (w 0x2b6e56d87d695eb 0xfac26d8a5f1c21 0x1374598872a96cf 0x20e41f784c1098e) (w 0x19b45b387dd0b4e 0x39a4447842d086e 0x2fd2336c529051a 0x125c5b3c48f08aa)) (q (w 0x26b2336c24f0cda 0x2e3e26384dd13be 0xfac5face5b106d 0xa345c784c107a6) (w 0x11542d18876985b 0x1d646168497091e 0x2a8c56d866d0fce 0xb412784250f1e))) (q (q (w 0x331454186cc884b 0x65c0d388ff0cdb 0x1e3e0c286bb0352 0x2a0c0d2c1a50dfd) (w 0x2002551c185198a 0x13041f78adb8b4e 0x1d240c6872509ba 0x2a8e3c787d71546)) (q (w 0x137426083ef1c35 0x65c0d3866d0e32 0x1e3c55181a10352 0x10960168425030a) (w 0x2012336c0eb1411 0x23ac18485a31636 0x1fd40d784370dfe 0x16a43fb866d0112))))))) (q (q (q (q (q (q (w 0x1f5c36a80eb0306 0x3a44d940898ee2 0x19b624b84a10dfe 0x168c40087af1009) (w 0x116c402478f8b4e 0x2ec41e985a3098a 0x19b43c78c1f0fea 0x93c04485a90fee)) (q (w 0x592044c7710fae 0xa459d8dd906ce 0xd9e3f987fd004e 0x44029836902c1) (w 0xd9c08183210646 0x3840c687250186 0x1b5476489370e92 0x1ffc3b88089030a))) (q (q (w 0x226212802d0ffa 0x125c0788765136d 0x3a5c0d78cc486cf 0x38cc1b38e69017a) (w 0x2c6c74740bd8a52 0x6bc3824015802a 0x5f40c1801500f2 0xc2418e84371a22)) (q (w 0xa344688e69111e 0x115c59c43698a52 0xd9c07889b71d26 0x2f41b484970942) (w 0x1db42d48780817b 0x176c6b4826c86cf 0x26b41ac8679039a 0x1f8c62f872309da)))) (q (q (q (w 0x40a1b4c76b0fb2 0x37f2336c0c30362 0x2cc40af84cf044a 0xda42d4872d06aa) (w 0xc0c0f18dff0cda 0xd9c04f82bd01c2 0x23fc7198e971c6e 0x1ebc74a4225849e)) (q (w 0xda676387051d26 0xc0e0e381c30605 0x1e3e27d8e671c21 0x34d441e47af9122) (w 0x1ebc3ee88350b46 0x28b41b480e90606 0x10dc21e843f044a 0xc2418e831b0632))) (q (q (w 0xa344688e69111e 0x2f612780bd0a52 0xda6719876506cd 0x74c0748d350a71) (w 0x1bdc35c81cf03a2 0x128457283691d82 0x1d9205ec0bd092e 0x116c25f8b8f092e)) (q (w 0x16a42d1884710ee 0xb405e87e70cf6 0x93c044828d084a 0x23fc36a8366817b) (w 0x19dc0fe817c86d3 0x137453d41fd8dee 0xda636a83690792 0x69c0fe86d50e32))))) (q (q (q (q (w 0x2f40c281a1032e 0x22601684250112 0x10b421b84db0fe9 0x18dc069831e817b) (w 0x734302816f1ad2 0xb4c14482850c06 0x3b344478ad50cf2 0x1b6c05e84f10d6e)) (q (w 0x1dbc3fd87f11cd2 0x1bfa05ec7ff0a52 0x2f424b84a116be 0x2004402813d0e92) (w 0x16a42d385a30fee 0x1f5c086824f05d2 0xe7454b87f4817b 0x1adc46e842d086e))) (q (q (w 0x16142c184f30b0e 0x168c3fb8801100a 0x2dc57c85a90b4e 0x2f43b880b5015e) (w 0x2f63ff85290fae 0x1c94072819b0dfd 0x1040c281270302 0x1c9409986a0839b)) (q (w 0x1f5c0e68749031a 0x38143a442d3817a 0x1a8409c812f063f 0x1f5c05e82d30ee2) (w 0x31540308db4817b 0x23ec0d78e5d1d2e 0x124c0c0844f073a 0x38dc0748a75091e)))) (q (q (q (w 0x240c45184970942 0x1bc2169c28d1c66 0x1bd438086f30ca6 0x3a4468831d0e16) (w 0x1494374442581a2 0x139627286e10b4e 0xc145718dff0131 0x10b421b842509ca)) (q (w 0x2344734888f0612 0xec146810d0a52 0x1041698133027a 0x224127802d017a) (w 0x12f422a8876884b 0x10943f38b8f0b46 0x1041698049051a 0x224127802d017a))) (q (q (w 0x115437c8a40884b 0x1bcc7498e9511ea 0x3c06880e90e1a 0x125c2508b6709cb) (w 0x104169813d084a 0x22405e824f0092 0xf9c11242d3805a 0xc2418e831b0632)) (q (w 0x223c468843d087e 0x2dc2948af91cd2 0xa341b38903015e 0x3a437b4225849e) (w 0x2b1c3be43e7815e 0x5609c80150dee 0x1b042c38e8911b9 0x1e3c2c2858309e6)))))) (q (q (q (q (q (w 0x133c5658642884b 0x168c1aa8b3106e6 0x10943ee88090e56 0x14a40a280b5016e) (w 0x13744bf8302884b 0xf9c00a8425025e 0x10b421b843d087e 0x39a44478309063a)) (q (w 0x56146852911a2 0x22dc3ac83d317e9 0x2e3c05b8139174e 0xa3400a867b1c96) (w 0x4e46334015849e 0x1db42d1867c8607 0xf9c57c80b708aa 0xb4c11280150942))) (q (q (w 0x560168089017a 0x89609380e50de1 0x602169c1330e31 0x23fa112c041044a) (w 0xd9a112c22505a6 0x4e434d42d3864a 0x1c62169c2d30256 0xb4c47f8677025e)) (q (w 0x6840cb81a7044a 0x22405e8015030a 0x3aec4404015805a 0x169c2d1884b10f6) (w 0x5401687eb0b52 0x131c55084bc8113 0x2f62d4884b135a 0x14941e08e5f1481)))) (q (q (q (w 0x16a4425800f10d2 0x168c44085a710f6 0x133c59542d38fd6 0x2f447784ed085e) (w 0xd5443388230f22 0x1bc0b788b10cde 0xc9672f8bcc817b 0xc6405e849709ca)) (q (w 0x19bc1b88b3f15c2 0x1bc0b788b10c7e 0x1ce41aa82d31076 0x212c09e81330eba) (w 0x43402480410b52 0x1fac401824f0112 0x34d2044c02d002a 0xd54018871301c2))) (q (q (w 0x12fc26384dd0e72 0x168c425888108b6 0x1fac43488030b52 0x23044c240bd8d1e) (w 0x160c39c858706aa 0x168c4258881025e 0x2bc05b8af90b52 0x22434780bd016a)) (q (w 0x5401687eb1006 0x1d7465a8ee4805b 0x6a40cb87390dd6 0x200c01681850342) (w 0x33ec7764015802a 0x13ec618880503e6 0xb611b834d0576 0x154c0f9850b1bb5))))) (q (q (q (q (w 0x1b32044c23719f6 0x9d4039830501d2 0xdcc1848281052e 0xd241a78b3f06e2) (w 0x11413f40bd846e 0x111c26380e18982 0x367c05e864712ce 0x375c6ed81f30c56)) (q (w 0x13ec01680891806 0xd341af83630576 0x35d2016c2370692 0xdc41ba82d51a86) (w 0xc142b783090b32 0x2bf40f184ff1116 0x2f629488970a2a 0x130411d85b30aa9))) (q (q (w 0x1fdc400827587de 0xb4e3eb85a90b4e 0xf9e21b88f71cb9 0x15b42b382811295) (w 0x13c433989f7084b 0x2754481852907ce 0x13fe13a8e1a89cb 0x13041f783eb1c25)) (q (w 0x13c42768437098e 0x3a4c4908e948c6f 0x21b454888e28ca7 0x144c22a85711c22) (w 0xe740f18493092a 0x194c07480bd060a 0x23cc2ce8309063a 0x1924005800f0a52)))) (q (q (q (w 0x229c33788a50cf2 0x392a31bc6370ce2 0xb4c272863704ea 0x229445380bc8c6f) (w 0x1a9c34e869f0c92 0x3a4249839d084a 0x240c1f38e370a52 0x351a05ec00b13aa)) (q (w 0x13ec70883e78476 0x194c0748af908aa 0x18dc24b84a1017a 0xb600a802d05a6) (w 0x10b421b8a65106d 0x18de1408c26884b 0x375a329c44f0b05 0x4c40a18c531736))) (q (q (w 0x1a8602380490276 0x1fdc40089211009 0x1f5c2d485a70b46 0x364a35bc7fd0d42) (w 0x14344228557151a 0x1240a186a10a0e 0x128405e46a1808e 0x24ea05ec4e5092e)) (q (w 0xe742168515114a 0x104024842b14ca 0x115467f8bce89cb 0x13ea37ac6c11c22) (w 0x139437a85571242 0x309c13f828103c6 0x104024800b001e 0x1a8435b80bd008e)))))))) (q (q (q (q (q (q (q (w 0x1e2205ec02d002a 0x309c2ac89df0502 0x240c21285550266 0x1a8405e87ff1c96) (w 0x2c0168049008e 0x1bda016c015001e 0xae41a640bd9dba 0x154a272c239084b)) (q (w 0x71c0e285810b5a 0x168c51686b30cfa 0x7243b683670b4e 0x74c07a832a8d6f) (w 0x2b9405e8dab039e 0x2c0c0f98d16817b 0x2a9c54680b30a1a 0x20042cf88048deb))) (q (q (w 0x116c59084be8e17 0x1f5c2d18805057a 0x1b045998e108e1b 0x1ebe2d187dc8f1f) (w 0x7cc68b86f51805 0xd3468686c106c6 0xae42728ef91606 0x2f3237ac0ef0026)) (q (w 0x228415e8459157e 0x2f32448c0ef1c66 0x1e3c44bc4c507d2 0x3bc37a889108ae) (w 0xb400a80bd0f1f 0x228e70387f69123 0x440f98c4305f9 0x154c1af83630a16)))) (q (q (q (w 0x13ec6eb8239176e 0x8e42d88bb685fb 0xbf45538d3f0d82 0x2dc05780b50282) (w 0xc2427988aa85fb 0xc042c2858703c6 0x1542455c583060e 0x2f341f488b70b66)) (q (w 0x22ac27d8e331c22 0x161c57548c18a52 0x21dc4ef85830602 0x1f9c48185a3025e) (w 0xbf457c88c10ffe 0x2f405a80af016e 0xb600a802d1122 0xc7c0d081970e31))) (q (q (w 0x19340cb81fc863f 0x3d418f8365175a 0x7f60c28ecb133e 0x22463fa81970e9d) (w 0x3be2460c4dd097d 0x4c418f48f786ca 0x1bc247dcecb133e 0x73409381a1034e)) (q (w 0x19da0e6c00b1d9e 0x2c54096894b832e 0x252c3b8499f863e 0x1b5448486b69297) (w 0x1dc47678ed08d6f 0x240c29488aa8dab 0x2dc09c88ab9c66 0x73436a80b5015e))))) (q (q (q (q (w 0x7360c28eeb0d6e 0xb4c0cb84ff11fd 0x1aea0fec00b03fa 0x23dc1b481970e1a) (w 0x6140fe80bd0026 0x65c35d41fd863e 0x23ec099822505a7 0x22aa099c149030a)) (q (w 0x2d405780b7025e 0x7f4099899f1296 0x734764831f01ea 0x1a3a099c015005a) (w 0x16a442541cd8f1e 0x2204044840283fb 0x8dc1a682bb09f6 0x212c13a887a8113))) (q (q (w 0x2243f585a90b4e 0x2260998015039a 0x73635082fd0d1d 0x22042d489211095) (w 0x1fac2d3887b0b46 0xc241aa8984844b 0xc0457c87390b0e 0x2bc05b812f0b06)) (q (w 0x2204112868f016a 0x1fac2d485a31096 0x200c00a8089039a 0x3b843ae40898266) (w 0x38b40d081970e72 0x4cc4018089030a 0x13746284015802a 0x1fbc56f88848113)))) (q (q (q (w 0x213c70f85a90b42 0x167c661887e8267 0x7361f58a5f110a 0xd2415d823d1b5d) (w 0x167c4424225868e 0x2d8c25f887f08aa 0x1bbc4f787b884eb 0xdcc1408297051a)) (q (w 0x131c22386790c92 0x20fc112834f04ea 0x3aaa0e6c133039a 0x4cc0e68e191d76) (w 0x73637a8ed48267 0x1fbc75585a91d5d 0x4cc35180ef039a 0x54403888310e2))) (q (q (w 0x7362da85548267 0x89609b813b0d45 0x12402381cd0689 0x168444282bb1c3e) (w 0xbf476a4275909e 0x5409982750d46 0x5040a186a284eb 0x9d6099801504ea)) (q (w 0x149406880e911e9 0x12f41c983c114ce 0x4f43b084551482 0x20b443880490082) (w 0x238c26c88b685fb 0x2dc3b28ebf179a 0x213c17e86a3015e 0x1fbc70c8eab0b52)))))) (q (q (q (q (q (w 0x20b4438813304ea 0x35843514133802a 0x1cf43778761196a 0x6140d081a9032e) (w 0x5600a88070266 0x71a04cc0270131 0x8e41a685570706 0xc6c149413389ca)) (q (w 0xa4e58e8ef884eb 0x1c5217ec1c70eed 0x21ca1b4c7110b3e 0x39ca201c8770b3e) (w 0x4f418144ff92fe 0x1acc2d3876c8607 0x6a40d386cc8d43 0x4ec0d0845c8d6f))) (q (q (w 0x4c44cf46cd962a 0xb4c47f46d5863e 0x1bd60d0869a85a7 0x37ac392819f0db5) (w 0x1d5c0cb87fc8e1b 0x31ac02189408f1f 0x22ae0778d348f73 0x23d61f48aab152d)) (q (w 0x3ae247bc18f0e09 0x23ee13e827f0432 0x3ba2484c13f1281 0x8dc1a6499f8106) (w 0x194e2c786529367 0x1dda4efc2bd193d 0xf9425e4a758572 0xe041c184229543)))) (q (q (q (w 0xc1c072832a9547 0x73c0e181c71b56 0x50c2604ac783a6 0x29942604acb87ca) (w 0xa344aa4ae587d6 0x14745744aeb9252 0xe341c088c48a3b 0x1ae60e486b9158e)) (q (w 0x24d45e181c917cd 0x115c5254ae98756 0x2a8655086d29497 0x26a258ac28d0ad1) (w 0x26a665382bb0276 0x1b4c58dc3ef0979 0xb1658082c4963b 0x2c064ba83ed15d1))) (q (q (w 0x31ba590c1eb1285 0x31241a64b2b827e 0x2cfe0738ede9673 0x2c863e88b2110e9) (w 0x32ea5afc0ed0d91 0x2d9e0e481c3039e 0xfca5c7c45b1245 0x4f45b04b9b88ae)) (q (w 0x1ed659087b496c3 0x2eb64438d1f17d9 0x2ec609b813b0d1d 0xe6a5fac2371745) (w 0x2f22616c869104a 0x31261c383850026 0x1542628ca7d1705 0x1ef264fc5070a16))))) (q (q (q (q (w 0x16943ad4ca594b6 0xeb42494cb58ea2 0x20c267dc0f119ab 0x65c40048919122) (w 0x65c3fb4cff90ae 0x1b8c0d487f69a23 0x344668887509a87 0x1cb26a3ccff0eb5)) (q (w 0x1d226bac7510316 0x61e39286ff030e 0x1fda6c3c18f0de1 0x4943b64bdb97b6) (w 0x39c36c817d02f2 0x1f5c0c28ed30352 0x312c06b88b49b27 0x32ce2838cb29b2f))) (q (q (w 0x1adc38481a30dc9 0x36b668888408d6f 0x1d3c38281911c8d 0x62c6c34daf9062) (w 0x35844988bd69b0f 0x10dc4254db580ee 0x64c3704dbb905e 0x1de26e8c7f50e9e)) (q (w 0x142628381d90a12 0x1fe4397818b0ea5 0xcb44ea431f863e 0x37ae4c6816c9bcb) (w 0x2dc2346c0c30d19 0x2d2c2714ded8b66 0x37f65b884f70822 0x2e52702c5a91081)))) (q (q (q (w 0x111c4254b958726 0xc4c1b8864712ce 0x1fdc39687c506aa 0x33ec2d4882f109e) (w 0x37946fe8b95098e 0x34466a4e079c0a 0x347442584370712 0x381c2d4882f0ea2)) (q (w 0x37942638dfd172a 0xb042c04e079c0a 0x2cec0ef85070a1a 0xa7404e4cfb99f6) (w 0x576085815d13fe 0xa763fa84371005 0x1c1c74b81ab1b69 0x36f44758297049e))) (q (q (w 0x212c21b85291b66 0x39744f4884f0626 0x5448186bb0b52 0x379419684c71bda) (w 0x1d724ffce071c0a 0x172a705c74f086e 0xccc08c83710632 0xe7c24980d10712)) (q (w 0x2d542798afd073a 0xa5414885670ab2 0x36cc32488a513ee 0x14a433c866f0ce6) (w 0x1d444258437088e 0x20bc42787f7108e 0x16a440688430efe 0x27fc6f684e1098e))))))) (q (q (q (q (q (q (w 0x4666f28e051c0e 0xe7e3fb81a10e59 0x27fe70281190b52 0x1e3c5b88b5f19f5) (w 0xdba5afcb3b0a16 0x5740824cfb851a 0xa46da8015128e 0x2f6c6a18d1101ce)) (q (w 0x27fc5af8ded0b52 0x6146f2832d1c0a 0x6943fc41198232 0xea40fd415d8d6e) (w 0x169443241a589ee 0x24be4978802928f 0x1f140748bd50059 0x19241b883090626))) (q (q (w 0x13b41468679049e 0x212c0d083551662 0x213c3fb88410e5a 0x131c5ca84a90b52) (w 0x27fe08c8475092e 0x23ac4238c9313a9 0x10dc5ed8707063a 0x21044258b3b11c6)) (q (w 0x2114417884f0fee 0xcb44ff84e10b52 0x2c7c1ba41198232 0xe1c1c28b6a93ff) (w 0x1c6208cc1191663 0x61c6c386f30332 0x2d7e2be834c830f 0x1b5a5b5c2231299)))) (q (q (q (w 0x2c32373c6e703d6 0x19343354b0d8872 0x361e49e87768cd7 0x2ddc023812d0389) (w 0x364c3a34db5924e 0x364e3eb87e1032e 0x7226f2c12912e5 0x7141a24e07825a)) (q (w 0x1934335893d025a 0xd1c0988e068cd7 0x4c4096877c9c0f 0x39461468db29c97) (w 0x7120cac1951619 0x11d45784b0d846e 0xd3c6154af188de 0x270a72fc3710502))) (q (q (w 0x2a12208c411080e 0x11ec69f4a858626 0x56c465446f88de 0x4a40bf8183038a) (w 0x21d40f587d082b7 0x39a611d8e5688f7 0x126424e86491b91 0x1b4433c8291052a)) (q (w 0x1fac29484471b66 0x1f743b584c707ee 0x6843f787d90fc6 0x37f43f387e10e46) (w 0x2bc427146d18232 0x27545ca8dfd0da2 0x1fbc3dd87d70626 0xb541ad46d18232))))) (q (q (q (q (w 0x229c1b88dc99c2e 0x19c414882950c92 0x14a42238db30cf2 0x37b43f38d930fd6) (w 0x1f8c3ee876b098e 0x1f5c18987e113aa 0x52408c87ef0f76 0x251c42246d18da2)) (q (w 0x26364c68d8e928f 0x190a6c9c5a51001 0x36f442b4e178bde 0x39ae18985a510f6) (w 0xdd41408ca90d65 0x215c22386790c92 0x16dc49985a510f6 0xc4c2638e6b049e))) (q (q (w 0x39e60d088569cd7 0x39ac2d28e898e6e 0x32a46328bd69cd7 0x16dc4998281052e) (w 0x19e43d4864906ea 0x10dc0d084ef1b7a 0x39ac396884b1082 0x32a62638e1f0626)) (q (w 0x32a4735cd930fed 0x172a654c6d11b42 0xdc4148829506ae 0x194324811d06ea) (w 0x111c1c4896f0cf2 0x1d6c43d8115086e 0x16943c688630e6e 0x364c70f83131b36)))) (q (q (q (w 0x5ba6e3cdc7063e 0xab408689431b0a 0x189c0e2809f1692 0xd5c61585cb046e) (w 0xa041488295069e 0x180c31a837506e2 0x111c3d486790c92 0x212c42083131b7a)) (q (w 0x1cb442787f70ea2 0xc7c2b788430efe 0x131c6548da11b8e 0x1ea655786d10232) (w 0x19c05484991421 0xbc429684ed00da 0x2a144b3826d1286 0x190c32388e51302))) (q (q (w 0xc4c0f583750c7e 0x1cdc0d0880080cf 0x24a4542864280db 0x20dc29487c31a36) (w 0x32a62948a848a5b 0x34f421d80610c49 0x20ea6c2c8030db6 0x14b641f8df50a5a)) (q (w 0x14dc1ab84991215 0x190c338837109da 0x125c362859a8a6f 0xbc406880a919aa) (w 0x14dc45385d51642 0x7ac03382870506 0x1ce443a88590626 0x220c43387911046)))))) (q (q (q (q (q (w 0x19e29683f7098e 0x22bc32181eb1509 0xc4c6de892910aa 0x2b160738ac48a6f) (w 0x39f45628e270ec1 0x19e42ed826d00b6 0x34cc6de844714b6 0x19c146853710ba)) (q (w 0x14b45ca8119098e 0x1f442948e5080cf 0x1f546e3c7c70f9a 0xdd2033c52d00ce) (w 0x68442c4e279cbe 0x14a46d94e518e72 0x19e26380669cbf 0x61418f8be10389))) (q (q (w 0x8f4208824f00ce 0x2bc427184070aaa 0x1ea42d98dfd172a 0x2f9466a40678da2) (w 0x36c42758d2d092e 0x1a2c34485db12ce 0x7ac29484370a26 0x201c3de87f91006)) (q (w 0x13cc03387f50ffe 0x15441278223047a 0x138c20384110aaa 0x1b4426385b315e2) (w 0x19e5ca87a91bfa 0x37ba275cd9b1081 0x1c423d4c3131b7a 0x1c1a578c87311d6)))) (q (q (q (w 0x2bc42d2884711d6 0x387c2758def086e 0x14dc6f74af194b6 0x1a1c5904cd5898e) (w 0xd2c33f82a50382 0xbc11e81310b9e 0x129c249868f073a 0x364533871308b2)) (q (w 0x263406880d701b6 0x208c43a875d03d6 0x131c18985370f22 0x26aa29bc53f0ade) (w 0x1d84146844700de 0x19fe441885d1a66 0x14de33f85371b8d 0x1a1e27581971969))) (q (q (w 0x2c8642e81970ec1 0x34b63e381970e89 0xa340378ca912a1 0x215442c875303d6) (w 0x387c3d48da092a3 0x131c335824f09d6 0x2abc2d98b7106ca 0x16cc03386d116e2)) (q (w 0x93c66a867e8f53 0x36845788de50cd6 0x1b4403383650f52 0x2f3233fcaaf098e) (w 0x56c1a381770afa 0x14b429b81291432 0x2cec2aa89c3049e 0x1a0c6598b5507e2))))) (q (q (q (q (w 0x138426387a90cfe 0x16cc03386d106ca 0x16cc5b8868682b7 0x1b441b281851432) (w 0x252a0bbc06702b6 0x3b2425380290d1a 0x2cec4e1824f12a2 0x1a1c3418cb307e2)) (q (w 0x24dc5908d2d02ee 0x56c0c28a191122 0x1b441b284e10b66 0x19ac0d2415b80ce) (w 0x270a0bbc7f71b26 0x138432685b307e2 0x13cc62241a586ca 0x2d5422385290a5b))) (q (q (w 0x93c0f585b31006 0x5dc3ff8d93034a 0x1b441b284e1098e 0x1ef440387f50fee) (w 0x56c3fe8b3b0ff2 0x1a0c400417780ce 0xa434687710b4a 0x286449b8ec9094e)) (q (w 0x1fe459d8177030a 0xd940ad87fd0fee 0x1c1a033c0670da2 0x1d3a0adc7110b4a) (w 0x36ba0bbc7f513ce 0x20fc41d870510c2 0x11644db41a58fea 0x269c5468d3f1cae)))) (q (q (q (w 0x275415d85b70b5e 0x37b400a453780ce 0x46429b80670fc2 0x193645987aa8233) (w 0x256a33fc0f11175 0xa340378687869e 0x1fe442c87530a82 0x22ec0688015017a)) (q (w 0x19fc1278ebf034a 0x2f407488ba817b 0x138c208867f063e 0x14dc23784c71bfa) (w 0x36d205ec0670232 0x46405e81a586ca 0xc1a033cb3100ce 0x9ec12740bd997a))) (q (q (w 0x11be1c38e988233 0x36fa29bc97d1459 0x17c0b8467f9b22 0x1ea6592841a8da3) (w 0x19f2430c05102c5 0x6040be80b70082 0x126c24f86549123 0x127e26486948937)) (q (w 0x93a4a8c96909e1 0xdc418482811a96 0x106a4b4c3730f56 0x22cc0b7497d9b06) (w 0x2c8603a842895e3 0x1a7427784010ad5 0x106a598c43d0cde 0x274c60d4b7180de))))))))) (q (q (q (q (q (q (q (q (w 0x32a60258a62988b 0x5c2659c11302dd 0xd646a44cbd9ada 0x363c21b8ab499ab) (w 0x352e1038268956b 0x11a623480a31421 0x35b64948e1701f1 0xdc00f820717a1)) (q (w 0x5bc136826b014e 0xb3c30185db02e2 0x360e22b8abc97a3 0x17426c8c4c11099) (w 0x9ac053801f006e 0x23946c7816f04da 0x2f326c9c06f1162 0x83c29a47418e82))) (q (q (w 0x352e6a58d488a6b 0x19241ba8bd106e5 0x3e4051816c97a3 0x176c6e940a381a6) (w 0x49433e4d9b8c92 0x19f20bcc17902fa 0x5e43764daf80e2 0x1c540d0873b0352)) (q (w 0x6140cb875f034e 0x69c3af871501ce 0x37c33e4179832e 0x5e60bc88049b7f) (w 0x27608288990139 0x27e26d7cdaf0301 0x2c65c49f98276 0x5e60bc885a9973)))) (q (q (q (w 0x1626e3c12d0cf9 0x2d942e04059835a 0x374e11c8a5096cb 0x1640b24ded849e) (w 0x10dc4a8405982d2 0x320c3498e3282cb 0x1a4e09c867c82d3 0x10b42668a65109a)) (q (w 0x191c4b384f109da 0x1cec38a831d1252 0x60c0c081ad035e 0x2bea4a8c07902f2) (w 0x14bc23382d7087a 0x16742cd84f109da 0x190c32388a712ce 0xb5e18e89291ada))) (q (q (w 0x5fc5f4813b1c65 0xb5c38a81af1b7e 0x209c435895101a2 0xb5e3db807902f2) (w 0x6bc0728cc11b5d 0xc4c18e87d30e2a 0x19e432489290612 0xb5c41e843709e2)) (q (w 0xb5e3db888502f2 0x224402d865f0919 0x273407381af0302 0xa340bc84371276) (w 0x12343d3883c891b 0x128438a80e7035e 0x1edc44282d7092e 0x1134540839a85af))))) (q (q (q (q (w 0x21b44148995097a 0x197e21b885a891b 0x253408684b31b21 0x150c43e85550446) (w 0x150e2ac83d302f2 0x151c25983390b55 0x180c6c9826b02de 0x15ac353869d0bb6)) (q (w 0x5e43ca88270a86 0x10dc4e045438832 0x2bdc1a785c88a8f 0x19cc32489f706e6) (w 0x10dc14684f10cf2 0x1e9e02d89d08b93 0x133437681ad0e75 0x191c4b384ed1516))) (q (q (w 0x3bbc15c87d30d96 0x5e4440828d1c66 0x16c0be8805109a 0x38ca365c0ed0306) (w 0x123c14680b91dde 0x16c36584971102 0x20140bc80ed0306 0x224614688808d97)) (q (w 0x254624b88291601 0x27061e383c3152d 0x22a257dc49709d9 0xa3440248a9851e) (w 0xe94214805b04d6 0x176c45486ed088a 0x88c11c87b70cf2 0x330611e8dc69603)))) (q (q (q (w 0x35c38a81b10209 0x254443b81eb0bea 0xacc0568c210056 0x5e441483471196) (w 0x1bb43d387b706ca 0x3be421684410fa6 0x2bec27684ef038a 0x131c66088811602)) (q (w 0x216c26f84e10446 0xd94414886d1676 0x5e411c823d0466 0x7cc75082fe8057) (w 0x30846708c74820b 0x4fc26047a790da 0x31d604081c69603 0x330615c80af0699))) (q (q (w 0xfca1fac3f50855 0x9fa6b6c1410166 0xbec67082771afe 0x13946b64d7f846e) (w 0xae40e14d918282 0x326c9c3050602 0x36be11b8c4f14a2 0x5ba6dfc0ed0ee1)) (q (w 0x346654dc78c06 0x329658f8ca49997 0x31c26fec0af0ee1 0x2082638c00b0096) (w 0x4ec6ed4e178bf2 0x3a3e26384ee9cfb 0x3a4e06b818f1311 0x175a6cbc18f1b2d)))))) (q (q (q (q (q (w 0x8e47134e99851a 0x3abe6fa87f49d57 0xd64103804f122d 0x9b4047856b059e) (w 0x179434e892906e6 0x199c4e686490bb6 0x3aac127404f833a 0x3ae61f484c48bcb)) (q (w 0x13c2466c8cd02dd 0x19bc2ce83750aca 0x17f445888a70c7e 0x18fc4588d8e9d77) (w 0x33623e80cc9d7f 0x247a23ec233176d 0x3b1e146892900de 0x9fc10d805b12f9))) (q (q (w 0x9da765c1f5176a 0x2e41614ecd83fe 0x3b4622084ee9d9f 0x13c2165c2cb0b99) (w 0xf8c4e14ed7886e 0x259c7684edb8aba 0x14ce10685329dbb 0x33aa770c0790851)) (q (w 0x3b960b7817101b6 0xd122efc5df1b89 0x5ba38ec3470e3a 0x5c43a24ee780b6) (w 0x3bae57e87fe9dd3 0x3bb63ea8a3b0f99 0x10c621a84310ca9 0x10d622b84550585)))) (q (q (q (w 0x2e72778cbc505a1 0x2e7621384290786 0x323625e8c8d097d 0x216277dcbd50029) (w 0x3bfe0fc8efd802a 0x3c0609681310d1d 0x37ea781ceff0609 0xb8413b8c4304ba)) (q (w 0x3c0c11b8eff1e0b 0x9fc02082929e07 0x3bfc11b8f03104a 0x3c1e15c868e9e07) (w 0x3bfe77f83071e06 0x3ac3478bb11365 0x86465049b39dfe 0x209405e8c429763))) (q (q (w 0x3bfc17c82f71762 0x1cc1514f039bf6 0x8dc784cca104fe 0x2f461f4f0b83ae) (w 0xbe44128f031e16 0xdc2781ceff05ee 0x3c141a24f0b916a 0xbe417b8f030456)) (q (w 0x62c4614f039dfe 0x209461382811006 0x1ce4086875d069e 0x3444d9834d1e02) (w 0x256a461ceff1982 0x1bac401875d0326 0x16c039828100fa 0xbec13f82771d42))))) (q (q (q (q (w 0x344412834f1186 0x10475048c39dfe 0xd244d9c2fb04fe 0x3bfc41288c3068a) (w 0x309e679868e9187 0x7e43d686c1154d 0x3bfe11b82390d32 0x230c7818237184d)) (q (w 0x309e077868e9187 0x1f5a781cd750fed 0x1faa782c7ef0626 0x24a2786c84b0242) (w 0x1f4c40288850626 0x38c671887f89e1f 0x2dfe4fc823d16fd 0x112a788c28d04d1))) (q (q (w 0x332432843c7878e 0x21f40e0895110ee 0x1264314864b0c1a 0x10f41db886b104e) (w 0x10b44428437107a 0x38cc2928e108897 0x19461f18b8c8c1b 0x176c1b983311239)) (q (w 0x34448848778c92 0xccc50d495190da 0x2bc41b94b8d929a 0x1bc5c683310672) (w 0x11046d2816e8673 0xa3419c4da580ba 0x35be1f48d6e8673 0x2e340b783310c99)))) (q (q (q (w 0xec46e24b8d851a 0x139c1f94f138836 0x33b278ac00b0282 0x375c0258f1789ba) (w 0x4c41b286830692 0x384426e8c828d07 0x222341c6831c66 0x226719867d025e)) (q (w 0x25c2641c1b11911 0x322604485a31c5e 0x2304717c4570ed9 0x2242d18e331912) (w 0x32261f4889c8113 0x1840bf81ad1d15 0x1a9c2ed826b00b6 0x93c602828d15ee))) (q (q (w 0xd241118b990a9a 0x3a2e2ac812906ca 0x1c2c352854d1e2d 0x375c7458e6c8a9b) (w 0x153420a8b53180a 0x22409483650692 0x31bc0d58c5c96a7 0x212c4078d430ec6)) (q (w 0x153452b85590dc6 0xd946eb8b990692 0x1b2c33e454d8252 0x20a463781ab0e2a) (w 0x17ac5bc854d0b42 0xd946eb8b99049e 0x15365a980890252 0x1640d584730195))))))) (q (q (q (q (q (q (w 0x28b420480b918de 0x153426e8ced191e 0x4a41a3834904b6 0x1702065c08906ca) (w 0x13746478b6508e2 0x11fc02c447386ca 0x1665b285c1072e 0x15360098d95101d)) (q (w 0x71446580b91cc1 0x137c2a68c6f0356 0x11cc6eb823300b2 0x4a41a483470196) (w 0x38ea02cc08906ca 0x13ba065cc210b42 0x88c4b644df961e 0x111c5e886788a9b))) (q (q (w 0x306a365c06f051a 0x180c4e6816f0966 0x220422386790cde 0x25b62f5806f0b42) (w 0x31e252bc3111831 0x150a587c56b07a6 0x1e540378bd10cce 0x150e0bc886b104e)) (q (w 0x2ed427d85b50aa5 0x33a41b283630cfe 0x375c11c882910da 0x2b725a9c16b1c66) (w 0x1cec1b28683020a 0x2204376844112de 0x20a46108c430536 0x375c11c885b109a)))) (q (q (q (w 0x1b1c0e34b799c66 0x345412f8349068a 0x2d4c5bc8363189a 0x38cc6eb82391052) (w 0xa0418988cc8d8f 0x33a444287d3021a 0x76c1af87a70692 0x8e441486c703ae)) (q (w 0x216c0cb8e331bae 0xc4c4c389428d8f 0x22143e982a5130f 0x76c1af87a7068a) (w 0xa046e9885b032e 0x246c0f1823904f6 0x38cc6eb86c700b6 0x31346788c4696a7))) (q (q (w 0x16c6e98b531996 0x8e4414886d0d8e 0x1ae2363ce331bae 0x311c68a84fb1cfa) (w 0x21b40ea8363189a 0x13346f846b98472 0x2ed439d88810502 0x2edc27d834f06ca)) (q (w 0x73c2f58baf0352 0x1dc03e80830dda 0x216c42688291ba6 0x2d4e7198dd70472) (w 0x375c71986b90195 0x2edc09d867c8d73 0x2d4c35c835f0692 0x38cc11c86c70ebe))))) (q (q (q (q (w 0x3b7432346b99bae 0xb5c49484cd0dda 0x4a4189873b02f2 0x21343d383490fa6) (w 0x75c35c824f10b6 0x2214440835f03b6 0x28e466a46c79c66 0x27dc1b98a3704ea)) (q (w 0x3b4433c86730c92 0x239402c873b099a 0x1bb40d484411276 0x1663af886b0f2a) (w 0x1b1c111823d05ae 0x38cc1638881110a 0x224442d884d1bae 0x1b1e3af86b9049e))) (q (q (w 0x1e9e35c82d710b5 0x259c2b5849f09dd 0x1914323852f13ee 0x72c18c89290bae) (w 0x1bb402c81a90882 0x209c29f88850f4e 0x93c448885b109a 0x8f4111875f0d72)) (q (w 0x1664408dd71c66 0x1bb20e5c8291b55 0x72a24fc4410f4e 0x2b741a48bb70276) (w 0xdcc1ba834f0612 0x93c44886790c92 0x164719875f0d72 0x127c42d41cb8d8e)))) (q (q (q (w 0xd2224fc8810ebe 0x13ba094c3650252 0x13340d081cb093e 0x1d7c02c81290e76) (w 0x16642d884d1c66 0x15542ac856b1101 0xd3c6eb8e3319ca 0x19cc32489f706e6)) (q (w 0x5ac44884ef0cf2 0x1ae412784cd0292 0x216c02c8197109a 0x11940508a108397) (w 0x554031806907fe 0x17dc5dd816d02ae 0x18fc32083b71162 0x13340cb8373135a))) (q (q (w 0x299433e40a1822a 0x2841a78349176e 0x13344b681cb085a 0x21ac41387951c66) (w 0x1ae41278891109a 0x28642d8059032e 0x38cc1b28bb70cf9 0x286050873b0d06)) (q (w 0x7120aac44b1101 0x1a40abc5d1013e 0x13244a6865500c6 0x21ac41387950962) (w 0x93c448884d1052 0x88c02c81970d72 0x375c71980a1047a 0x216c440843f087a)))))) (q (q (q (q (q (w 0x78c67c83048397 0xdd478782690612 0xffe41486490bb6 0x1a2c0aa81cb09d9) (w 0x65c6eb853f0cf2 0x22441ff885b00b2 0x1640cb86b9049e 0x28411e822310b6)) (q (w 0x5564408dd71c66 0x15b424b8ae91991 0xffc33c86a709e2 0x224441485430bd6) (w 0x1640cb86b9049e 0x28411e822310b6 0x5544408dd71c66 0x2ed427d40598d4a))) (q (q (w 0xd8c2df8c210aa6 0x20a411c8ce906be 0x93c44886a48143 0x375c71982810142) (w 0x55c32a415580b2 0x1a412c839b08be 0x4544a6805b00c6 0x322c015873b172a)) (q (w 0x10dc37685eb05ae 0x1e5421e8441087e 0x20a4436886b104e 0x93c0aa885b109a) (w 0x8f411180590142 0xae4408dd71c66 0xac27783ff0cf1 0x554263885b1102)))) (q (q (q (w 0x88c02c80a1049e 0x1a946eb8e33047a 0x259c22584ec8057 0x28631f8647114a) (w 0x55e2aa80490cf9 0x16dc2d98349176e 0xac7198dd700b2 0x2844b384ee8057)) (q (w 0x8e40ab40a18c8e 0x39d42aa41579732 0xffe11e81c48397 0xb5c645896d0396) (w 0x27d40ab824f053e 0xc4c18e87d30e2a 0x221405083750612 0x16dc2d988810d4a))) (q (q (w 0x14fc71981550056 0x216c42688291bae 0xae0bc8059098e 0x6743a881290e59) (w 0x26e46a940598326 0x168402c86e31b5a 0x38cc6eb82390056 0x2eba050c6a5030a)) (q (w 0x1ec0398bb509f6 0x5566e982390536 0x55e21d8b0f0831 0x2edc0e5c0410f01) (w 0xf4c4e185b51732 0x10dc49d89cd1836 0x375c05086a50472 0x213c420884b1c66))))) (q (q (q (q (w 0xa7e02d802b0b42 0x154c27d88e31269 0x2043c08bb70b6a 0x211414f85eb1aca) (w 0xac2d08239101e 0x32a14fce331bae 0xb5e719835f06c6 0x261c3e289b31df5)) (q (w 0x2e641a282a505ea 0x374c48d81e305ae 0x1a9411c880f053e 0x21047198dd70142) (w 0x28601585a1109e 0x33a4371815505ad 0x212c0508281052e 0x16844078e330d4a))) (q (q (w 0x212a050cdd70056 0x1a940aa86e3052e 0x203c1408ce905ae 0x38cc6eb802b0b42) (w 0x18fc4e68156853f 0x1f120abc64513ee 0x5bc52b810d09ca 0x25e40408c8b0f02)) (q (w 0x16c14f82650bd6 0x55437181a31ba6 0xac2d08e331bae 0x55c45880a11c72) (w 0x374c02d829f0c7e 0x38cc6eb81550dc6 0x55e01585a11096 0x2b7411c8c430209)))) (q (q (q (w 0xdcc1a78b990082 0x55437181a302ae 0x168440781d71ba6 0x38cc6eb82390056) (w 0x41614f80a11c72 0x2e6401585a10395 0x8e408282d7176e 0x31320aace331bae)) (q (w 0x55e67081f909f6 0x18fc396819906e9 0xbb43a889810252 0x55c3e283111d26) (w 0xa940aa891b03c6 0x211408282d7068a 0x375c11c802b0b42 0xa7c0508e391c66))) (q (q (w 0x2d46db40a18d4a 0x5560c78742820b 0x2bac0f58abd108d 0x22c6d681578f8a) (w 0x1a9402d80a1049e 0xc9a0d1c02b0b42 0x212c0d1817d0202 0x2c05a80b90162)) (q (w 0xc2401585a10586 0x1a9c2b5410185b2 0x15546cd843b0ab2 0x1c402289490dc6) (w 0x2b1c4bd89b9047a 0x93c4078dd7051a 0x38cc352805b0142 0x1684425802b0b42)))))))) (q (q (q (q (q (w 0xbdc71982b90056 0x924643429f8202 0x185430d81f10452 0x5bc13580370b9e) (w 0x35406988b111ca 0x366c4f3863f0d4e 0x212c146892915d6 0x203429f8203109e)) (q (w 0x63c17483090efe 0xcb46eb8e390656 0x284127802b0b42 0x38cc16c86a500b6) (w 0xa7c645810105ee 0x3444578892881a7 0xd24425810d1082 0xc8c16b80cb0466))) (q (q (w 0x40414f8c8b01a6 0x375c719830905b2 0x284127802b0b42 0x271a065c6a500b6) (w 0x212c146895b1afa 0xd241a783651aea 0x93c01585a10396 0xae4352805b0142)) (q (w 0x34e64580cb1c66 0x35615c880f07fd 0x375c01585a101a6 0x2a7c32240d39c66) (w 0xa2c2ac83731096 0x1b8c2aa834f00b2 0x26e403880450692 0x375c719878112f6)))) (q (q (q (w 0x284127802b0b42 0xae406a80d30d4a 0xac2d08dd71c66 0x256c17589c680b3) (w 0x1f14146815701a7 0x63c0818e3881ab 0xc440aa4101830a 0x2df40e5834882ab)) (q (w 0x16401585a11c66 0x424049810682af 0x213c18981a28127 0x2c05c80b11096) (w 0x1643e286a502ae 0x2102084c02b0b42 0x125c2f5884b0b92 0x29142478abd0b6e))) (q (q (w 0x260417681eb108e 0x213c18983710c7e 0x1f1415286a5049e 0x252405c82b300b2) (w 0x168405080b50162 0x4245db834f0056 0x26e41a441579c66 0x38cc084815716fa)) (q (w 0x42601585a100b2 0xac2d0880f0389 0x38cc0848dd7047a 0x18fc6f9892882af) (w 0x93c146826b11ca 0x1643e286a500b6 0x55c05889490446 0x28471981090686))))) (q (q (q (q (w 0x1684425802b0b42 0x53c27641578056 0x3545e8894d0cf2 0x1cb4420884b051a) (w 0x9c24b81010cda 0x44464808b0126 0xacc05c80b1015a 0x1dfc4068843108a)) (q (w 0x88c06580a1049e 0x38cc0848233047a 0x322c0aa8e391bae 0x168402c87c502ae) (w 0x16c35282a50056 0x38cc084823d038a 0xac2d0880f1bae 0xac2d08dac80b3))) (q (q (w 0xd140868b6a8127 0x16c71980cb9dde 0x1a941468c8b00b2 0x35604980a1049e) (w 0x22c40b7810d1ddd 0x3541a787ab0c7e 0x93c719828d0126 0x164352805b0142)) (q (w 0xac2d0884b1916 0x35609681608127 0x4341a7864d02dd 0x32e1468eef0196) (w 0x2524371828b1ddd 0x40612781371db2 0x13c41da85df0031 0x9b420d809109de)))) (q (q (q (w 0x23944e685e112ce 0x10e431f86450c8e 0x303408087808033 0x16c050802b0b42) (w 0x24c02c89f90d4a 0x2102048ce331bae 0xd9453c410197b6 0xa344dc8eee8213)) (q (w 0x24c04881011096 0x38cc02d86a500b2 0x284127802b0b42 0x15642b5884a80b3) (w 0x375c20c83d30aaa 0x26e2048c02b0b42 0x24e719802b0b42 0x24c2d08bd90305))) (q (q (w 0x1640158dd713f2 0x25045be40939c66 0xcfc02c81830162 0x30a2049ce330126) (w 0xc8471d4101847a 0x10dc47541578646 0xac2d087808347 0x38cc6eb80930202)) (q (w 0x4dc46581828397 0x24c71980590396 0x199c35380908127 0x210c037843717a2) (w 0xac2d0877f101a 0x24c64580a1049e 0x1bc20e40918d4a 0xa7e49f85ea8397))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14647012050793696149510),(6,1026919682631073931),(8,1026919682631073939),(10,15436537953),(12,3579405733429425312275255603168833065829146638),(17,12215115830),(18,14027440272),(21,16242131058),(22,8486326499166240120864),(24,4464548965583463874585),(26,454634856505781752285016908601761049657410),(30,6494024117452704669832),(39,3735528645998027023593271840337698645522653198),(43,134706483552362),(44,16242131087),(51,133605495619790),(54,1053928081825996833),(68,133053390495882),(72,599228871743694995491953967136),(73,16242131103),(75,62870046285209169762017416),(76,62870636635067122243977356),(78,310374242490502703344517289643383903584392),(80,16242131119),(81,708186330525489717430808944659),(85,282270278373146871828672757766),(94,7158160957199126675594),(98,64383048328715367900954771),(100,133604958249113),(101,463043376060961994285355622414),(102,995394484165582994),(105,1318505194271295110744755803512846),(106,56826413324833400558870668),(110,14462490561363849658374),(112,66499000540932293811978379),(128,1058449279075737739),(130,8043586647342552670351),(132,102816283877533),(139,711654509138894875),(140,96768432914478),(142,117570471175457090184601610),(145,1825580289944514897476308764278790),(148,102815747006621),(153,71032730672954528108855434),(170,2398324455051618361358),(171,8043613682685285965914),(173,128657491427352),(174,10201727009),(175,19647258394225192691089440),(178,11843318655411645177888),(180,1090000317205160075),(187,510079051633395754579089604622),(188,16241279009),(195,86871888822305),(196,86871888756769),(202,3579082724901046706193),(209,299615645461932311582263738393),(210,1094481374629781661),(220,842258351797813276),(224,194621209395299),(225,106663836270730),(226,106664104706186),(227,106664641577098),(228,15234908298),(229,12322780866295170981919),(230,129206173802666),(231,106663970488458),(232,106664238923914),(233,106664775794826),(240,107214464712872),(243,2089335797133173826439968242941962),(247,10847144907794660253702),(248,10847144912192706764806),(253,1040455772025569454),(254,14630649915),(255,126456052383911),(256,126456052433063),(260,1026919683100868776),(261,212523165492200682788326650029407069528578917757329434),(267,133056410960079),(274,102815008776312),(276,10994736881380184383498),(278,73448995856160252103032896),(282,1058472916629209118),(287,837765199746654346),(288,1053937981860438154),(289,8633913992245169733770),(290,1053944579064422538),(294,63474139989883294159470606),(295,1425454),(300,1058459725644046478),(314,11806461178465904492561),(329,7158183480145871233178),(334,113256207884352),(335,8929206025802442555470),(336,7785458355289642426507),(340,11437499272096421175318),(342,11289920815357093109778),(352,837769598330101906),(353,1089971177462849682),(354,8929264587446643253417),(357,2312442301262406305528384630046738),(360,1058448728716075162),(361,981886983952146465),(363,133055538241704),(367,8966135553747634798738),(382,70729318626425204192198794),(385,120408805466267),(390,123617129618052973334986786),(394,842270998598623371),(399,10604478497),(402,1035941176476352624),(404,11806208971939372072977),(412,34155069282443334821085215),(429,247606446115881701997610811420),(435,119859250872458),(436,133056611680280),(452,29319845686869884500394006),(453,14499591248083033849922),(463,981870487184031777),(464,1468216364308684806),(465,1468229558448218118),(470,126457663258823),(473,891425031574052344718489354278),(480,133605361328329),(482,133606300934298),(483,119311039037584),(484,133053390503966),(490,1589832797848731696),(492,73450766716523544792621120),(493,12175328519691929477130),(496,8412670175645416308881),(499,1058470171944280203),(504,981897982156300426),(505,8634062630277010899082),(506,8634058125027579117706),(511,1058452577610719378),(513,133056612319334),(520,1058467422225785007),(521,1058459725644292241),(530,842273747041992851),(536,123314603015258981840576578),(538,986404329086156979),(547,12987016787981905813536),(548,13577348635934797389872),(558,842260551895695388),(564,16617236399593237087901235419493253126),(566,1058466323519676623),(567,16376553667),(569,8929287101596556484765),(573,1035927977369919527),(574,1058449279075852435),(582,73148683074333634425585778),(589,123314123386405014953541657),(593,297135835857880420980431011864),(617,247616118703174372530829410332),(619,8412710713539151020189),(621,1058460275534078091),(623,871610736541923756916582121486),(626,8670811988390866796691),(627,1053958323832209555),(629,15705260128),(634,14295441555),(636,1094493470600011923),(637,16242229475),(638,16242262243),(639,71032730821593108833255562),(644,127008962429102),(650,13208413754460270542886),(652,279803768724178316658479456278),(654,127008761389254),(658,1058466322915647630),(662,1589895470011703334),(665,2271889873848535090615370587144226),(666,297137347494716231541116469282),(667,986395533261389980),(668,1089973376486047912),(669,15638249640),(670,15638003880),(672,1094478076094898315),(673,40213609284890992586139119821389160479),(675,34155733468823776454246414),(676,133605830910133),(678,51684530623402246461054990),(685,1058460275534569670),(689,130307833036972),(710,1675403390463148084),(713,134706416484532),(714,111225640025567413313937456),(725,1837531327244222522),(737,14351864145614343323654),(738,1860017436120989718),(739,14499438098204019736582),(740,4949452671064026619587861047271456),(741,14315123789751604543522),(742,2312442300355490579888528234397714),(744,15089733908562725388294),(745,15089887040847405711394),(746,3449143),(747,34155991687204313848217632),(748,3514655),(749,3547439),(750,120407194820704),(753,3514641),(754,792352656692724644866964176928),(755,3318037),(756,3350805),(757,133055538380878),(759,3449113),(760,3514649),(761,3547417),(762,14206428078128464511811598),(763,3416349),(764,15839617219),(768,500915750973232424705161973518060919259202),(769,3547423),(770,14499591230488700059682),(771,14647165183078376472610),(772,14794739135668052885538),(773,1783488131715776570),(774,1089985472926007438),(775,58639802166859630602739885),(776,2069053383298060412922936460328966),(779,3186987),(782,750248187656341085507639566350),(784,3481903),(786,34155991687194967395319822),(787,3186995),(788,14315123807345938333762),(789,932341341543014539),(790,2892087),(791,843872),(794,3547447),(795,7158124924002987294769),(796,3383611),(797,2398346971400487747601),(798,9799024707),(804,3547457),(805,3187015),(807,3252579),(808,71032804604058107328569498),(809,16309199026),(810,15052993570294320398402),(811,3252585),(813,1837524727892598790),(814,3187019),(815,1089933789570408527),(817,3481935),(818,3514703),(820,87971601793177),(821,8965991421517195763869),(822,55616380669045303061651592),(826,34156139369260889183739936),(827,86871217618974),(829,126453636218982),(830,133050705985650),(831,564566551271195428713596698780),(834,2941263),(835,57124143269711187126960142),(838,7969714102104837218440),(839,9799024752),(840,927820695659610193),(841,8929210507415394533490),(842,32947139713123221101887532),(843,120960977158219),(844,1094477526137757862),(845,85771705991196),(848,128655343894666),(849,9799024760),(850,16242131008),(852,3383667),(855,222109201236019),(857,128652659474538),(859,83572547919905),(861,14631256128),(864,15705358563),(865,16443400371),(866,4316799350066922192914),(868,133605159518355),(869,153824247165833033334017361607349995044895),(870,842260551895359521),(872,10551893412126692392977),(873,8634067138824709456076),(874,842260002139545633),(879,11806208973589243494429),(883,8486322008206566809616),(890,5756041752415788605473),(891,83572682735640),(892,1094495120471482569),(897,57128054056024804384047118),(901,16242262080),(902,85771571437601),(910,8633923006042299809964),(928,8486430116046624178323),(929,16926990841650492131713038),(945,34156139337730741036646417),(946,133605159788691),(948,100065357152310),(950,102264380407866),(952,9799024704),(954,539798683541831705747122258066),(955,8633918497494601515146),(956,8560329705972183711912),(958,113259496685646),(960,119856566452314),(962,9799024736),(963,1445717610041311280),(964,34156139261156903793066016),(965,14497234967),(967,125904685375521),(969,134156727836850),(971,133605831123122),(973,24181431311140196295327758),(975,824246703410585742),(980,12323397862743259406350),(981,11806425149670160719904),(982,116009685147786),(983,113262180851790),(984,6715330995445109481526),(985,1589806406348177440),(986,767592344306962147308412084274),(988,66195625441946408410366091),(1012,15704998003),(1035,23879015370781403396653070),(1072,66496823744058005491163275),(1083,1072087206259336866963938205728),(1091,133605361385670),(1092,783705507583754289),(1093,8929061901822569136274),(1094,95665095319569),(1095,34155991763778153507848224),(1097,12322934001327489499206),(1098,103366643826715),(1099,8671005662968401838230),(1100,1026942225639678146),(1101,299615645646426784365235789894),(1102,113813011112078),(1103,3088695),(1104,14631256171),(1105,981870487184056384),(1106,3383655),(1107,3449209),(1108,11142342353119804121105),(1109,8966144560946687983763),(1110,1062978719374221482),(1111,126451421356128),(1112,3383583),(1113,2629919),(1114,1445673074652561430),(1115,1058466873409683663),(1116,7674777888649368551568),(1117,8966153550553756844182),(1118,126454038577241),(1119,69518842983037269615321177),(1120,120410617389210),(1121,102816619552880),(1122,1040456873416392902),(1123,10201464921),(1124,783720354011021455),(1125,103366643605651),(1126,19647110820264355939172366),(1127,1950094376537817120),(1128,299615645461891771489036132384),(1129,1445722008624889912),(1130,3088753),(1131,851278747542053002),(1132,837722313356206107),(1133,113813011087441),(1134,36574286196931022469922886),(1135,1094503917638443206),(1136,14631256176),(1137,1026940025743884441),(1138,3383599),(1139,100617260703894),(1140,1697910392007360544),(1141,299615645461932312132019552281),(1142,36574286124865180886564896),(1143,12986944725439260139551),(1144,133605428519114),(1145,13872496542763753201752),(1146,71032804604059206840533146),(1147,7600743148397011410975),(1148,1094475876802961555),(1149,68915671633582329186009230),(1150,14631256184),(1151,119859250970654),(1152,73450766883216111613165715),(1153,126458468450406),(1154,1035907085978312785),(1155,711647912471961630),(1156,986391135013560462),(1157,33853022344527157685223464),(1158,133605830647955),(1159,3481959),(1160,1040456872140914830),(1161,8412692695292820635790),(1162,1441253589946597408),(1163,269902968788123804504984715298),(1164,111526358554691710335696904),(1165,1058448728514674830),(1166,11142297321521979711530),(1167,1445681871819456526),(1168,133606435152011),(1169,990912328638914707),(1170,71635164107590728847581198),(1171,1094478076094898346),(1172,11806425149669892284448),(1173,981870488190722141),(1174,96768164479022),(1175,85769423659067),(1176,87971601735822),(1177,1094478076094701715),(1179,10604380193),(1180,12987016787981636935697),(1181,1020099166546597742856454406176),(1182,1094481374629748874),(1183,981898531575742554),(1184,100615985512590),(1185,11437526296992653131814),(1186,13577348635934796931113),(1187,15705350362),(1188,87421510402081),(1189,711649014735183905),(1190,14508844018487257410519054),(1191,10551974489564368805902),(1192,8929264576998329434135),(1193,7490080713748104462364),(1194,1445681871819423758),(1195,14508844000472858901004302),(1196,1040455771757142191),(1197,19647258394216945615552526),(1198,87971601784974),(1199,100953275647418391828496463),(1200,932341340871843994),(1201,1094503917571096746),(1202,927841585306673206),(1203,3514721),(1204,792351447766887042228163149856),(1205,29319845686888028321480733),(1207,3579078221848289452046),(1208,86322065391674),(1209,87421711761561),(1210,127007553347786),(1211,68916852346815081554133146),(1214,100953866267494516076961806),(1215,14765744323),(1216,3383607),(1217,36574286156372784414244886),(1218,36574286084320138514333728),(1219,36572404367797585294180384),(1220,19647073926779507122053142),(1221,1292563332980850710),(1222,195611453197918226425913270294),(1223,2547999),(1224,126456253759655),(1225,1040432131183337622),(1226,1026942225773822146),(1227,12214599737),(1228,932341340804694166),(1229,932333094467485835),(1230,986376289995923603),(1231,932341340804628618),(1232,133606032556210),(1233,16309330098),(1234,3023159),(1235,103366643826827),(1236,1094477526070452363),(1237,1589797059895279630),(1239,986391133402873998),(1240,931039112868091513011654033446),(1241,480377259277109102104450130071),(1242,716152614697943104),(1243,100615381467274),(1244,102815008776282),(1245,8670811988390934077609),(1246,842269348257251467),(1247,1597590),(1248,1058466323519627465),(1249,1062978718233223343),(1250,1094504467595583658),(1251,19647258394225192422604814),(1252,120407261962387),(1253,716157562165067866),(1254,3383631),(1255,2892111),(1256,114363102470286),(1257,2744607),(1258,15705260218),(1259,8670965121224363294874),(1260,990912328639307915),(1261,1044962120432017583),(1262,1040432130981970062),(1263,133605830877331),(1264,8929061886975671803965),(1265,842269348726947979),(1266,15503745190),(1267,19647110820264355939139598),(1268,119859251167286),(1269,932353985255563403),(1270,1094495116645810315),(1271,842269899086766219),(1272,932347939015483531),(1273,1058442130840871051),(1274,842274297670213779),(1275,3481969),(1276,1058448728715944075),(1277,129206173802669),(1278,8966176072400452870315),(1279,11806735945873540644896),(1280,8486484158686758821927),(1281,8412701701942118252738),(1282,103366643761203),(1283,767579650770084912868771586086),(1284,8080606234080112173199),(1285,2292159902540046377453516002746374),(1286,102816753819802),(1287,16624574905800796888285198),(1289,129206173147179),(1290,13872496542212319518776),(1291,13872496542762679066649),(1292,7158183480144327598237),(1293,19647258394225192691040270),(1294,571996609764109550677930729494),(1295,1441255788969918496),(1296,83567246254135),(1297,1053962173465305238),(1298,990912328639144095),(1299,1062978719844098255),(1300,87421509361679),(1301,13208332681418425950255),(1302,14698438810),(1303,129207784136843),(1304,129207784399021),(1305,1058466322848465038),(1306,129207784038539),(1308,111225640025575111036100625),(1309,13872496541113814548536),(1310,1058448728581857422),(1311,711635265403674654),(1312,8412701701392228221122),(1313,120410080764051),(1314,134706416222358),(1315,279794095952431733781381193750),(1316,19647258430258388293386262),(1317,120960977428627),(1318,1094477525197996179),(1319,103915594293390),(1320,96218677321870),(1321,8634058125577939419334),(1322,1693481561116835896),(1323,19647073926776208520060942),(1324,79169199677487),(1325,10201014327),(1326,118761148981398),(1327,133605361270938),(1328,3449191),(1329,127007486197902),(1330,114363102093451),(1331,1026942225169875094),(1332,1026942225169916054),(1333,14094508182),(1334,120410617782426),(1335,120407194755214),(1336,99517681959056),(1337,12416557208),(1338,70729060353993773749002378),(1339,1693488158186733624),(1341,1094495670428213395),(1342,113812541137055),(1343,1035928531555958934),(1344,129207784661197),(1345,720663361889640587),(1346,1042418959786412277015595376678),(1347,1094477526070509718),(1348,1094477526070542490),(1349,12987016787981636993041),(1350,1099011914909311159),(1351,133605361385622),(1352,129207314784410),(1353,1914091971287842864),(1354,127008090243279),(1355,1058466322915647686),(1356,19647110851799450076315670),(1357,6715263390866586460175),(1358,63173938059685388611739663),(1360,8634067138824709456011),(1361,13960339651),(1362,1094495119531794579),(1363,1094498968359362743),(1364,127007620407462),(1365,8412701700842472407194),(1366,16926990841650492131688462),(1367,128657491673142),(1368,986391685037965471),(1369,134702725243050),(1370,279803768576604364068803043350),(1371,29319698112917294823981070),(1372,10551803340134145040406),(1373,121508585619610),(1374,127007687565462),(1375,1094490172064940138),(1376,14462706746241732370438),(1377,129207784562893),(1378,87421443252366),(1379,873798943695323274),(1380,113810125037713),(1381,990912328303599755),(1382,29319698112943136233275424),(1383,1053937981860438159),(1384,127007485812883),(1385,102815746965565),(1386,29319698112917294823981078),(1387,13577312604388730871887),(1388,71032804635587153480974530),(1389,15703998523),(1390,8929070911221921120426),(1391,8966176068551893532811),(1392,12987052816778052313120),(1393,126455716888743),(1394,990912328505090187),(1395,36573843362462369485094944),(1396,1040450275071508618),(1397,34154552733070276633559054),(1398,824251651682672790),(1399,8744783628215627874498),(1401,34156139369260888915304480),(1402,16240869435),(1403,111225344855148633803726895),(1404,14094090329),(1405,1585386372356341792),(1406,13208413754460270772294),(1407,824256049930616982),(1408,990912328102273183),(1409,842273746773524627),(1410,1058466873409683661),(1411,123615100291544634567647238),(1412,1508759207657734176),(1413,29319845686895725909377038),(1414,873801143792525458),(1416,986403780672577675),(1417,102816619479187),(1418,13577312604388730609711),(1419,1062978718233125003),(1420,34155069322960886986653713),(1421,1058466873409683595),(1422,8117553796213143863435),(1423,100065759207481),(1424,936862535235281035),(1425,842274297670443158),(1426,14496096279),(1427,8966176069101918019757),(1428,122407096840658888262115334),(1429,8080547705979137163423),(1430,986403780672577695),(1431,120410079993883),(1432,15200626076826045120544),(1433,1094498968963309715),(1434,851283146058317978),(1435,100957333674368742474727496),(1436,8080516175283382116506),(1437,1026942224498704541),(1438,2744641),(1439,96217938993297),(1440,10551785325185745502233),(1441,130306826453197),(1442,1094504467595583690),(1443,127008090169494),(1444,1094478076094660755),(1445,16309305557),(1446,1094503917571219669),(1447,133605830860978),(1448,133605830877365),(1450,8707921672962785788108),(1451,29319845722916825407619104),(1452,102816485294234),(1453,8523422704279586660546),(1454,1094503916765421707),(1455,8966140052949282668698),(1456,1058466873409265803),(1457,1058466873409495179),(1458,8929287102147990094003),(1459,127006613323914),(1460,127008761258150),(1462,11437508310082001494038),(1463,986391685037965469),(1464,12322785372643577421855),(1465,14094483479),(1466,14093443095),(1467,1094478076094898330),(1469,16241868896),(1471,599234010305928438636254216331),(1472,8929066404872709161106),(1473,8670987639222433071242),(1474,932325396946477102),(1475,1103511116020621519),(1476,8966135536155247419546),(1477,819754099772031030),(1478,279794096099992167325771186190),(1479,1094495670428229779),(1480,120409073991837),(1481,873801142785794205),(1483,123616834470152191827386402),(1484,1058449279075868826),(1485,8634062628074497925258),(1486,8412710712440176369806),(1487,986375739837407374),(1488,932356186829086859),(1489,1035927981598785678),(1490,8671005642625087815819),(1491,120960977551507),(1492,1044962122311000233),(1493,12214255646),(1494,73450766964291902237212876),(1495,71032730812578761746538634),(1496,833262149673730187),(1497,73450582456301174027010102),(1498,1040428282691272873),(1499,103366643761299),(1500,7674777879852000403510),(1501,10551947455322220896270),(1502,7600896314764337471503),(1503,8412701701392093954202),(1504,8523422703179470684310),(1505,972886384183664778),(1506,106664641618058),(1507,68916852324294334302339214),(1508,8966135548799832473746),(1509,8966135540002464161930),(1510,126457931743382),(1511,133605831172274),(1512,71946493676246668789299004826024402958),(1513,8929066404873044705419),(1514,1040432681274695830),(1515,873794544776364170),(1516,981872140075745370),(1518,11806208973588706598929),(1519,52780920610863),(1520,102815075917971),(1521,1040450824424702118),(1522,87421308977176),(1523,127008761307302),(1524,986376289995858059),(1525,13893132430),(1526,8523422699330777702594),(1527,1040455772629549230),(1528,1058470171944542378),(1529,68312389414469424307585130),(1530,8486344547104015368331),(1531,11031603344631304355874),(1532,279794095952418218034696757270),(1533,995409330659524750),(1534,127008090218646),(1535,127558852665510),(1536,1445686270402904102),(1537,16242262245),(1538,120410080534685),(1539,1035927976296177703),(1540,1099011909875818634),(1541,87421510402063),(1542,8043496572600890507354),(1543,129207784546474),(1544,13577312602188029493265),(1545,1099011912359174291),(1546,134156727894235),(1547,837756402579406875),(1549,12322934001327489499150),(1550,927803650880184367),(1551,927828388952268815),(1552,1089970077414260850),(1553,1058466322848464911),(1554,986391134678106271),(1555,100615448510576),(1557,7158183480145401471146),(1558,116561924391024),(1559,5829855740962542395422),(1560,98967590600768),(1561,842260551761551502),(1562,788217355763310656),(1563,36574286124867380446691360),(1564,102815008776256),(1565,1094503917571063974),(1566,1094503917638443174),(1567,102816753819818),(1568,14496784531),(1569,101716571013289),(1570,10588940058398791647246),(1571,8929066404873380405418),(1572,133603750527158),(1573,11806208974138932191257),(1575,842269349196808334),(1576,581900130410798836606309752970),(1577,601707774764319385980985639051),(1578,113259362132049),(1579,87421577068602),(1580,6899906536318096859289),(1581,702645111263797276),(1582,981868288160776281),(1583,981886983817895994),(1584,87971601817747),(1585,1094501167113879699),(1586,788217355763310608),(1587,100615985447050),(1588,824246152782291087),(1589,986391685037899935),(1590,846779544618786955),(1591,7158183480144327598234),(1592,73147502307052189104947339),(1593,1094495116310208651),(1594,7637825843261500178575),(1595,1058470170803527855),(1597,986399381686542483),(1598,36574175493945280184918033),(1599,7969939295830436675730),(1600,1099011912090706067),(1601,65289410557456870878118033),(1602,129758144512139),(1603,111225640025577860217970735),(1604,1058466322848489614),(1605,133055537987614),(1606,66499000698567076326113426),(1608,15638143161),(1609,1094503917571219657),(1610,71032915316044996990574763),(1611,986394982230515867),(1612,71032804604059206437519502),(1613,1040455772025569327),(1614,129207314276491),(1615,15772459210),(1616,96768768655499),(1617,128104850071694),(1618,12215058489),(1619,102816619421838),(1620,1040445324852838539),(1621,7158183480145334190231),(1622,7600878300365559554063),(1623,7600761199081552486428),(1624,702614872478982169),(1625,10551803340134145040398),(1626,128657491476510),(1627,73448995838140904985714752),(1628,873795096478441611),(1629,127008760987814),(1630,14508844018487257410486286),(1631,1094498966211584147),(1632,842273747041968275),(1633,1058472370967634059),(1634,824246703410593945),(1635,8707921672960638042284),(1636,1089997561312190569),(1637,68915929865478614002499726),(1638,98967590600824),(1639,8634098664021563957402),(1640,13087727775),(1641,824254949747802251),(1643,8043618117555973234715),(1644,8043492070650799120522),(1645,927828395059970191),(1646,101167352135833),(1647,124806650757288),(1648,8412557571359201657000),(1649,1026919682631073959),(1651,13872496542763753201720),(1652,8670843516337842946223),(1653,123615100178952994481725446),(1655,1058466323049701515),(1657,102816686727315),(1658,153824247165813226898073070772647151149090),(1659,8523220017004298854539),(1661,11806425149670160793647),(1662,711647909250457630),(1663,128649974259743),(1664,711653963410259998),(1665,1040432681274720431),(1666,114363102224523),(1667,69823878640316744065187990),(1668,66195846802871445708161179),(1669,8375664084311025746090),(1670,102816485359770),(1671,133605361016971),(1672,981871586695659553),(1673,1053941280395296874),(1674,846779546028318867),(1675,1026919682631098536),(1676,927840490828922958),(1677,8486430115490425069607),(1678,981870484633411611),(1679,1769667),(1680,8929151952371149299727),(1681,981870490472759389),(1682,873792346222944394),(1683,8486186877128538316823),(1684,69518842685763405895426071),(1685,824246703410618513),(1686,819741997962543137),(1687,1035926881885814886),(1688,101167352135839),(1689,1035927977906790439),(1690,1094500068474699926),(1691,927794302950825999),(1692,23878056036510077672480790),(1693,2398328957001978265617),(1694,9664077871),(1695,1099011913835569335),(1696,1058466321506099357),(1698,2373324208112046637570627813646370),(1699,128653464518689),(1700,411078048925814595148352666896638757109794),(1701,411078048925822023393198867443441444667426),(1702,129206375235754),(1703,12987485162342346924063),(1704,1094495670428459155),(1705,788217906391629969),(1706,1058442681200550027),(1707,1058470169058599051),(1708,932341891634380939),(1709,1058459723698135179),(1710,1058466873409659027),(1711,12323339334091253866510),(1712,87421711687819),(1713,1058470170803527819),(1714,129206509478058),(1715,10588940058399664103456),(1716,122406174417886809864421391),(1717,15237276345301798739990),(1718,70730241049204429214081162),(1719,71032804635591001771622539),(1720,129206173704365),(1721,1094503917570941109),(1723,103916131229862),(1724,8929061902373466005673),(1725,101167352037399),(1727,4766930814040091064588401508540555),(1728,819740898450939932),(1729,1040451924338589843),(1730,5313130711024602046502),(1731,73450877491616362158833802),(1732,1058448728514478119),(1733,1589801458478759958),(1734,127558851551271),(1735,10551893420373096783894),(1736,542280003786613252324896956554),(1737,7158178974896976216202),(1739,2398346975798534291481),(1740,15369650290),(1741,1072111387911702669827462397966),(1742,31074314831330990329219108196030078990),(1743,133056612122702),(1744,128657491869774),(1745,23878683284360327426474001),(1746,2292179709579346624818027962777617),(1747,130305953980587),(1748,1062978719373934731),(1749,873799495061749898),(1750,119857371365409),(1751,68915671611061580860604555),(1752,91281500151093737711550502),(1753,34155991763780352463994912),(1754,8965991421517195829405),(1756,981870488190181403),(1757,981897974974726225),(1758,279803768724178326555694850080),(1759,87421308977216),(1760,15938405764483546472462),(1761,1292663392767180848),(1762,123314123386407213708361757),(1763,1950076232918056974),(1764,511822898926746058105587992600947309428764),(1765,16617317571321613030285861654378921990),(1766,12987449133545864831007),(1767,206716307021912),(1768,927828394321231905),(1769,1058448728514699406),(1770,63169953157563434016129046),(1771,16242262234),(1772,8117346603139205382289),(1773,8412557571358463312011),(1774,986401580642426958),(1775,6863008500583537827867),(1776,66498483964537087903039633),(1777,8117382631936224346265),(1778,102815008792729),(1779,106392187177829944342790176),(1780,133056611729438),(1781,16926990787607296603275286),(1782,1058448728111824942),(1783,15705260144),(1786,927841584031473721),(1787,6715425585332478287929),(1788,810742502202245148),(1789,98967590600816),(1790,85222285721664),(1791,126455515504777),(1792,65288783422209257534333078),(1793,1396214294466838550),(1794,14630518843),(1795,1022420482056929437),(1796,12483190848),(1797,927828391167139870),(1798,1026919682966642856),(1799,1053944579467083944),(1800,16242262202),(1801,128656686399566),(1802,13873005512194010202168),(1803,15839289450),(1804,15704998008),(1805,128655343992862),(1806,12483190896),(1807,15705260152),(1808,126458467803238),(1809,128658297274470),(1810,128655344189494),(1811,792340264944765192415425789984),(1812,10551974491763392094230),(1813,1058466322579792018),(1814,83570400698401),(1815,986404329354248250),(1816,83567178948639),(1817,16242131130),(1818,711652310518341665),(1819,119859250921496),(1820,133055537938456),(1821,981883686357368922),(1822,927825092632322126),(1823,837753100084912186),(1824,264949394984034486422730194972),(1825,1035894442332856384),(1826,15704998000),(1827,12987435652984156684320),(1828,91281943089141334170525734),(1829,927844338112880718),(1830,981886985429156008),(1831,1040456322586566806),(1832,85769423691809),(1833,1094501716937040022),(1834,119310770569368),(1835,124806851911818),(1836,127007486197841),(1837,279803768576604378913216659487),(1838,119860593377358),(1839,299615645461932318730632953888),(1840,116562326651030),(1841,8523422702080093708430),(1842,4706083593994918287299230551261320),(1843,71032730817082911062605962),(1844,8670992132375961755799),(1845,15705260096),(1847,6936818042712181391418),(1848,1040455771018895529),(1849,8670987639222969712778),(1851,8080606261020429050002),(1852,1053900591283314717),(1853,1058460275534192779),(1855,1099011915513651410),(1856,12322861933837510909966),(1857,7158160953350030549130),(1858,1067478468093370536),(1859,66499000685055179610079378),(1860,1053928081825734689),(1862,102264246001680),(1863,1585388571379499040),(1864,102264782872600),(1865,2398324453952576544793),(1866,128655343943704),(1867,119859250855952),(1868,34155991687204313848209440),(1869,716158662213771360),(1870,10551803339584254976022),(1871,1026919682966651047),(1872,873801144329461898),(1873,1040455771018879144),(1874,1040432681274704047),(1875,8929215044003524853874),(1876,12483231859),(1877,792352656692724705340707766304),(1878,15704997984),(1879,113261912113209),(1880,7158183480145535656087),(1881,1884256),(1882,13208765039629923311714),(1883,12483125344),(1884,1058466323049865370),(1885,710614156725252678529719926816),(1886,73450324089288103625375883),(1887,11843165505532765397014),(1888,120411020255379),(1889,299615645461891771488432029721),(1890,569498362639491115160361623584),(1891,279798327561762288056119066655),(1892,86871619936289),(1893,100953829121806994521063503),(1894,8486322025807343861928),(1895,1089987120515678387),(1896,12987016787981905428497),(1897,837753100084658209),(1898,1035930730914758803),(1899,12987016787981637378080),(1900,842260551761551505),(1901,1058466322714157231),(1903,788217356233130129),(1904,936862535235395729),(1905,8929174493463661822102),(1906,8296213649545309759541139105619982),(1907,1288108110657085466),(1908,86444911428887246354432014),(1909,108207346902780901425987648),(1910,113647513365766309310562358),(1911,463043377573595008880301309966),(1912,71031550081329411241730186),(1913,14630674496),(1914,1094468727024214080),(1915,8670956105777630363787),(1916,7158183480145871061130),(1917,828762948495392865),(1918,15436537968),(1919,73449143452635238231269527),(1920,102814874558576),(1921,981871590655082529),(1922,102258474164279),(1923,842273747645841520),(1924,6457135138404014801035),(1925,19647258430245742634549270),(1926,981886980864598043),(1927,96722994613019821327376416),(1928,11142342363015744405542),(1929,555396320112276741453518686258121924648974),(1930,8634062628076712738963),(1931,120410080764061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577467 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc2175c05d12ad 0x24a442542f58622 0x168435280a1049e 0x260431f8dad0056) (w 0x93c0f5809305e2 0x1f1435283130142 0xca2193c02b0b42 0xca6145805d12aa)) (q (w 0x23421dac5291095 0x36b4249884b092e 0x213c189832701a2 0x1a9404980a1049e) (w 0xc9e01585a10f8a 0x10b421b84290bd5 0xac2d0884100b2 0x148c0f18f108897))) (q (q (w 0x127434a85270492 0x23bc2b5856d08c2 0x27dc4b3844b09de 0x18fc322864711ca) (w 0x213c68883131252 0x1684406853f1082 0x375c0498c8b0056 0x28412786a5051a)) (q (w 0x168419388470f8a 0xac2d0884b0056 0x1a2c6d688ce864f 0xc9c1ce83130a2a) (w 0x28412781eb051a 0x1f14352884b0126 0x211c427802b0b42 0x2dc222fc02b0b42)))) (q (q (q (w 0x273449f85eb086e 0x344418983750c7e 0x24c6458841109e 0xa34193839d0f8a) (w 0x1a9401585a11096 0x117c28780a1049e 0x117e353856c864f 0xa34037843717a2)) (q (w 0x7dc581878088cb 0xb5c23e8156893f 0x375c3c0849f13ea 0x38cc193802b0b42) (w 0x157c0ab8d0685af 0xb5c11e83ed0aaa 0xc9c4228dd71c66 0x1bc2f5802b0b42))) (q (q (w 0x24c64580a1049e 0x16844208327002a 0xa7c22541578056 0x191c4b388ef086e) (w 0xc742508ec306ea 0x212c146884f1916 0x3444050824f0d4a 0xac2d080931082)) (q (w 0xb5e488802c853f 0x1564263833d0b81 0x17ac57b86cb0122 0xabc3538a4505ae) (w 0x3a40ab80cb17a2 0xa34688829f1c72 0xc9c4258841109e 0x1640498c8b0d4a))))) (q (q (q (q (w 0x20343bf80a1049e 0xac2d088451086 0xf4c597402b9c66 0x22c460d844702de) (w 0x366c49d86670cf2 0x166146806f086e 0x238c24983a90059 0x3a44df84d9132a)) (q (w 0x2d8c52589b6805b 0x367c2d187dd0123 0xb40748059107a 0x30ac70840938056) (w 0x17042af825f1d0a 0xc845228ccb149e 0x3a44df8efb0646 0x115c5b187708143))) (q (q (w 0x10dc2d1824d0fae 0x1c2c3fa8805183e 0x28412780e90056 0x37a404883c882af) (w 0x28412781570126 0x246074802b005a 0x164049c239049d 0x20d43ab85530a72)) (q (w 0x7742858c030ffa 0xac0ef850703b2 0x3a464e89b68143 0x256400a41579496) (w 0x367c02c824f053f 0x26fc0ab84fd0e16 0xb5e015802d01d2 0x37a2193c3211645)))) (q (q (q (w 0xac01682d702ae 0x55e07480a10122 0x26da16bcefb0115 0x27ec1f188e31d82) (w 0x291429c855f0b82 0x384407489bf0056 0x327416b83230642 0xb404881571c22)) (q (w 0xb601580e90142 0x246140828d1259 0x28634586bf1361 0x38c20abcb2d0055) (w 0x1c243a982d7831e 0xa343a4444b9d92 0x3a40c3447d8eba 0x173e60e883a893f))) (q (q (w 0x177e6c789d30395 0xc7c49b813110c1 0x1bc3ac45e1830a 0x19363c788528bd7) (w 0x1a0e62a869110b1 0x3a1a348c10d15a5 0x8e42a946b98286 0x1e0670287e08d8f)) (q (w 0x1d723c7caa31015 0x1924301892902da 0x264c18a8cd88f4f 0x224621d841a90c3) (w 0x345a29ac3b90a69 0x602467c213141a 0x6060418961015e 0x101621584050851)))))) (q (q (q (q (q (w 0x216444489570ea5 0x116407784949113 0x29941a6492d8756 0x233c18349359a0a) (w 0x95c15d8c091902 0x34fc05b8b771512 0x29cc47d871c927f 0xaec2c085910b62)) (q (w 0x255600a883091f7 0x1504170836319c5 0x34fc27b84e70efa 0x264c1098835151a) (w 0x15024b0c2f90576 0x240424a496d8b62 0xaec4c984e71203 0x9844e249798efa))) (q (q (w 0x25b44bc8233164e 0x25544b082e319c6 0x255641a82f90426 0x258666082571195) (w 0xc044b0896d0ef9 0x2aca4b6c2bb12aa 0x25b468c82e71d62 0xaec4aa83011016)) (q (w 0xd7c68c42e783ee 0x34fc3d6854106c6 0x255418082e703ee 0x18dc12742e78576) (w 0x22c431f87ab06e6 0x1cac3a7818b02da 0x1df40868e4b0276 0x202c15d8cc1069a)))) (q (q (q (w 0x374231bc0d10fea 0x614021803d02fe 0x23e447b874e807b 0x57c01e877d1d06) (w 0x93c6ff8ae3051a 0x18dc11183411dfe 0x1fd441d880b069e 0xaec4aa830103c6)) (q (w 0x232c3be42e785ce 0xc0417388f7934e 0x1df2173c2bb12aa 0x2ca441748f981de) (w 0x20243a7816d1a1e 0x185407880d10ef6 0x6c28788b103e2 0x57c360863f1436))) (q (q (w 0x93c47d87ab051a 0x2ec411e8043007a 0xc8c10c821d11f2 0xd0412b8d190406) (w 0xd3c17086370446 0xb9c543869911ee 0xba441a883b0fea 0x298c360403d8576)) (q (w 0x57e19581d911f6 0x7c634c85411aee 0x10c02580e902bd 0x15046bb8699047a) (w 0x1fe4266838882bf 0x8763a487f70e4a 0x15642aa80e903e1 0x1a9c024828d0ad6))))) (q (q (q (q (w 0x4c40a1821d0f4e 0x93c09d80d1021a 0xaec1a6804104fe 0x1d720f8c6990612) (w 0x8740f88371116a 0x4c409d8143093e 0xc240af834d021a 0x10b42a0834f0d32)) (q (w 0x57e06882bb126a 0x2f7c3d5892b09dd 0xdcc1408cb9049e 0x19bc31f842d001e) (w 0xb9e66e818683e3 0x259c3a984cd09dd 0x32e4127449f8c8e 0x127c1b987ab0502))) (q (q (w 0x5b43ae81b90ea2 0xaec17381f11162 0x10b42a0834f001e 0x50c09d8131021a) (w 0x6e418f821c8373 0x434098813b0286 0x34415d8935085a 0x2a9a0dcc15f05f2)) (q (w 0x7c621586c10912 0x16045c4850d19c5 0x10ac0f881f70a36 0x2b7c12b80430096) (w 0xaec0af81b91512 0x337c4d0415f8a82 0x2a2412b88cf0373 0x7c617082130576)))) (q (q (q (w 0xaec10ec5b10b01 0x337c18a899085cf 0x10421582e70a36 0x84c17081f10092) (w 0x15040af83070602 0x16c449f415f8576 0xbe6283815f0392 0x5bc3ae8aeb0e91)) (q (w 0x9bc31185d9063e 0x146c1fa830900b6 0x504111824f1176 0x34544998b27021a) (w 0xbe45bb89271b6a 0x72449f82e319be 0x78c0af83870a0e 0xaec18383010426))) (q (q (w 0xe145e58b7685f3 0xc1c17c8aa705ce 0x2a9a17cc15f0576 0xfd60e281c9070a) (w 0xb9a24fc9271196 0x57c17c849f1cae 0x2dda01ec03d02bf 0xaec180830703e2)) (q (w 0xb9e2a0849e83e3 0x180c3d3816d0e91 0x1d6c662871085f3 0x18560c2818b0332) (w 0x2ce231bc8d31251 0x76c62347a7827e 0x234e0a1867c916b 0x32a47bc5bb0689))))))) (q (q (q (q (q (q (w 0x151413448f980de 0x147c4fb81e30ad6 0x223c27885270ce6 0x24d609d895e91f7) (w 0x2ff44db8d9f005a 0x128438a80e91d82 0x23944e688fb092e 0x21f46eb84fd1276)) (q (w 0x3844440828d02f2 0x23ee0a08a74805b 0x85c20180150c5d 0x10dc016462f89fa) (w 0x367c4428881002a 0x234a016c85b0c5e 0x300449448d38282 0x7ac65d8402927f))) (q (q (w 0xb0c4c381d703c6 0x100a4aac4fd054a 0x151448e496d923a 0x280a2a2c28d190e) (w 0xea44ca8bbf1596 0x234c4148c0312f3 0x13f40fd8dd71c22 0x27dc2a2840304ca)) (q (w 0x3c3c31f88e50c8a 0xb43e9888502f2 0x2efa4bdc87d1102 0x7ec78a84e7074e) (w 0x1514201897b0cfa 0x18fc32288e513ee 0xb43e988851e1e 0x21f44148c0309fa)))) (q (q (q (w 0x384446981791102 0xb640282651bae 0x234c41485b70525 0x8dc6ed81f301c2) (w 0x375c4698c0317a6 0x1516708802d049e 0x19f47088a4b1bad 0x2e4533487d8a8a)) (q (w 0x234c2db8cab068e 0x19f4708802d049e 0x375c60184d90a8a 0x2f42016c87d1052) (w 0x2c47d454580de 0x149c2328de890fb 0x7dc43d852301e2 0x300c00a89791a0e))) (q (q (w 0x208440f878d10c6 0x18541af83631a26 0xb42cf83650e6e 0x38443858dd70286) (w 0xb42cf8d9f10ae 0x16dc35c4465849e 0x375c708887d08ca 0xd8c6898821039e)) (q (w 0x21f4016859f06be 0x2efa232cdd71c22 0x215a30ac395089a 0x215a018c4c70062) (w 0x72c1ce8521002a 0xfac6538d9f1bd2 0x13f426083d3008a 0x2734109821f049e))))) (q (q (q (q (w 0x1cdc0cc83710c7e 0xda4018830906ca 0xd8c68984650646 0xd3c385887f06be) (w 0x38440a1802d0b3e 0x375c43e81cf1bae 0xd7c1b18d131042 0xda6016859f1c22)) (q (w 0x1acc11b814301c1 0x21fc385834f0062 0xd8c68981f31626 0xda46eb8e1106be) (w 0x2bb2070c02d0b3e 0x7cc070871101d2 0x167c1b18d1306d2 0x386708835f005a))) (q (q (w 0x29242b98a1710ad 0xb0c3d38de901ae 0x375c43f80311496 0xdc432188a706be) (w 0x66407087cf0622 0xb42cf83650e6e 0xc6708870b069e 0xb42cf84a110ad)) (q (w 0xda6016859f10fe 0x7ac232c51f0805 0x15cc293894303c6 0xda443f89850b3a) (w 0x26044538031049e 0x6641b8863f0c86 0x1c2c1a784fd0622 0x1f3c70883650e6e)))) (q (q (q (w 0xc6016859f01c2 0x2c042738c7105f9 0x119217ec13f144a 0x16740f181eb0a4e) (w 0x190c4c088a71286 0x26141b885730c7e 0x1cdc1a784fd0316 0x3843e7831306ca)) (q (w 0x3844385802d0b3e 0x215c0d08b5686d3 0x1cdc385834f098e 0xb42cf8e1106ca) (w 0xda417e8de888cb 0xd7c4108dd7049e 0x3843e7831308ca 0x3844385802d0b3e))) (q (q (w 0x367c740885686d3 0x3b7c4cc805b0dd2 0x29244e680d10306 0x26141b885730c7e) (w 0xda40188711069e 0x375c58083d3027e 0x3843e7831308ca 0x3844385802d0b3e)) (q (w 0x2fc026815286d3 0x17a42e98ceb0ba2 0x23bc27683b91b8a 0x36c06c859d10ae) (w 0x29242fb88a712ce 0x190432186471bd2 0xda42b9858b0b12 0xc4c73c898506e2)))))) (q (q (q (q (q (w 0x207c3c6886310fe 0xd9439b870b069e 0xd7c1b18d130406 0xc407087cf1c22) (w 0x21ea026c02d0b3e 0x371432a84ef087a 0x191c45889671dca 0x127424c83710c7e)) (q (w 0x218c42b887f0626 0x1c2c1a7881f0f1a 0x3843e783650e6e 0x3844016859f009a) (w 0x14445928a4886d3 0x385429485710ae6 0x22944538ba90806 0xc4c1b8863f0c86))) (q (q (w 0x13f4651887b10fe 0xd8c689870b069e 0x167c07087cf06be 0x38440268497005a) (w 0x73a026c36900b6 0x2e6c35943699866 0x4fc5e983690106 0x20846eb804d1bd2)) (q (w 0x3841af83631a26 0xb42cf80310e22 0x50c35940319c22 0x38446eb804d8282) (w 0x1dda1b4c02d0b3e 0xda416184c118e2 0x3a2401885b71496 0xd7c1b2870b01c2)))) (q (q (q (w 0xb42cf8e111bae 0x239410b896c8063 0x24a4763863f1072 0xc4c1118de919fe) (w 0x13f43e78add05fa 0xc44108e111bae 0x1c2c127828d10fe 0x386016859f10f6)) (q (w 0x16602c80d11b1d 0x10dc02c88b11275 0x18bc41c4059851a 0x21fc6eb8cff00b2) (w 0x167c43d870b10ae 0x96c2e04059805a 0xd1c02586c30482 0x4fc6358a251602))) (q (q (w 0x93c07080591bd2 0x3860188e111bae 0x1b0c2e084090ac5 0xd1c25f84c10456) (w 0x375c070804d0692 0xb42cf80311c22 0x232c22b8a66809b 0x20847088c03039e)) (q (w 0x375c02684d90062 0x8ac689802d0b3e 0x167c7088add046e 0x13f414f8031005a) (w 0xb42cf88571042 0x4fc3dc8ef881c3 0x208470880591bd2 0x375c018802d0b3e))))) (q (q (q (q (w 0x100a02cc0e1049e 0x9a448e81e316d2 0x88c494863f11ca 0x1643e78add0626) (w 0x684070824f051a 0x1344ca84dd0e6e 0x38446018dd709fa 0x21ec38580311042)) (q (w 0xb42cf885710fe 0x65c5958de8809b 0x20847088dd7030a 0x167c42b870b0062) (w 0xacc4aa4059805a 0x3844132828d0e3a 0x76c43f887b0062 0x386016859f0f9e))) (q (q (w 0xff428883b71415 0x15c42c485d70b3a 0x100c70a85290892 0xbbc0f1801f1976) (w 0x21ec43184fd130e 0x229c31f88a51302 0xdd432289f70c86 0xb42cf887f0626)) (q (w 0xa7e0a081d284b7 0xa9417ec347134e 0x20847088dd704b6 0x1f3c0eb88570062) (w 0x96e385802d0b3e 0x30ac11b829f1bad 0x2084018825b0502 0x93c708802d0b3e)))) (q (q (q (w 0x1c2c026805901c2 0xd1c15981c6853f 0xa046158237053e 0x3844070824f04b6) (w 0x167c38580311042 0x16602c804d005a 0x13402c82af05f9 0x167c4108e111bae)) (q (w 0x722016c031005a 0x15041718a8d1826 0x3bfc1804031805a 0xb4493871d0062) (w 0x5b2018c35f03b6 0x329c424875b022a 0xdc431f88b11a1e 0x1c441b287370332))) (q (q (w 0x7dc34c83090646 0x34412b8d13069e 0x2004016834103e2 0x166360821c809b) (w 0x2b3c018804d005a 0x1361a0877704ae 0x5b43ad813b0d65 0x33041b8863f1162)) (q (w 0x1c44543819901a2 0x43418483230426 0x162070c02d1512 0x1cdc070869903ee) (w 0xd8c1b288011a26 0xd3c018802d009a 0x7cc1b18d12809b 0x134018802d0d32)))))))) (q (q (q (q (q (q (q (w 0x4ec0988c5281c3 0x2184685421d805a 0x243409681370d82 0x874359802d0282) (w 0x134432834101c2 0x3bfc46780bc81c3 0x7c4544822b046e 0x2194016804d01c2)) (q (w 0x7cc05e404d9042 0xc4410822b1a26 0xb402689270a82 0x876173802c81c3) (w 0x1bc1378cff0c39 0xc241118801007a 0x249c10e8a8703c6 0xb402680e1049e))) (q (q (w 0x1d6c62c832a843b 0x7545bb8031043a 0x13449380e10e3a 0x127c1804031805a) (w 0xb402685410062 0x33044b082408063 0x2a9c36081c903f2 0x17d2026c02d0f5a)) (q (w 0x376a070c18b00de 0xb417383410a0e 0x345a10ec1f7009a 0x8742c08b890a1a) (w 0x95c1a0869903ee 0x876016830105ce 0x1fdc3a880e10079 0xd942de84c10e5a)))) (q (q (q (w 0x87436085811282 0x8dc021804b049e 0xc42d282230682 0x13417380d103c6) (w 0x38601686990602 0x1b8c04a80e90365 0x93c10882150c76 0xd8c629800d0fee)) (q (w 0xec3a8884506be 0x26e44b881430082 0xd3c02680e11512 0x1a6418080d105ce) (w 0xc42d2832d005a 0x1fdc7818f0a8077 0x3c2a026c34f0ea2 0x19dc34d87710316))) (q (q (w 0x26e44b8804d0286 0x3304086834f065a 0x169401689271512 0x34401d83090062) (w 0x8dc07783f4809b 0xf475f8370812b 0x1ddc68787510fee 0xc2401885a5049e)) (q (w 0xd041a780d10076 0x254026802d05ce 0xb9c1b2804d030e 0x6e468b4095805a) (w 0xc8c078809481c3 0xb9c170825701c2 0x13601d802d009a 0x367204ac5490655))))) (q (q (q (q (w 0x7245e741b380de 0x7c40dcc1430282 0x38ea10ec02d009a 0x9064938c3f06c6) (w 0xc2412781b30079 0x904111875103c6 0x13401d8a870426 0xc42d287f7005a)) (q (w 0x1b045a741b3843a 0x84c11581f901c2 0xec016804d150e 0x6cc0cb884081c3) (w 0x90407087510fee 0x1345438213043a 0xb401885a50076 0x72462c809481c3))) (q (q (w 0x4fc09d81370482 0x2a1c0f8821301c2 0xc42d2803b009a 0x2b6c3eb4031805a) (w 0x1c460281b68077 0x325c0c1817d008a 0x11bc2c1845b0392 0x84c1958591169e)) (q (w 0xb401889d5060e 0x13607a80f11a62 0x2f3c22a8e4f0d81 0x3a540728307012b) (w 0xc401689d5009a 0x1dac3ec8122809b 0xbc19980170296 0x5b40b880fb01f2)))) (q (q (q (w 0x28c18380d11cae 0x261435f86030be6 0xcac70c82130b36 0x11542c1858705c6) (w 0xb401d818f179e 0x13470d89d50956 0x38618480311d2a 0xeac1d489951541)) (q (w 0x347c28386c10392 0x2f3c22a8765110e 0x6ce01889d5005a 0x386070821d892e) (w 0x3a9412789291c89 0x1afc32483750502 0x160c24b85870b36 0x2f3c22a81b30d82))) (q (q (w 0x386401d818f063a 0x13470d89d5005a 0x38607080311d2a 0x6ce2c784530b05) (w 0xc7a120cb211171 0x3374070425b9182 0x33fc0cb8eb6853f 0x169c37442e18076)) (q (w 0x161c3c942e38db2 0xe9c773842885fb 0x115425f86d3021a 0x1b0428383870736) (w 0x23b42168c37098e 0x166c35f86031d5a 0x6cc18482e1043a 0xa7c4ea8e19005a)))))) (q (q (q (q (q (w 0x6ce018804d1c36 0x98c06889930489 0x4341f2840b02da 0x17042bb8bbf1482) (w 0xa040d983930ac2 0xd3c324860306ea 0x166c4c284c70d7e 0x1b042838387186e)) (q (w 0xc847078ead05c2 0xa7c184803b0646 0x386c0708e19005a 0x87401889d5009a) (w 0xc44ea802d05fa 0xc45e789d4809b 0x1a82018c02d009a 0xb8c5c7804d97d2))) (q (q (w 0xec17081a91c36 0x61475689d5005a 0x1c8c2d3873681c3 0x27544ce804c8367) (w 0x67c171819b1d2a 0x1360c2818d1c36 0x1340d984dd01c1 0x2dba026cead13aa)) (q (w 0x35440e240e186ca 0x28b40bf85b70086 0xc7c09f8347069a 0x134016818501c2) (w 0xe7c2d2806c82ff 0x34442d28d4680db 0x134275806d0212 0x2c604404d82fe)))) (q (q (q (w 0x66e09d845c82ff 0x32e210ec0f505ad 0x347c5e14263801e 0xb5e4ec8aa0853f) (w 0x35b2170c9d91639 0x63c52b42e38016 0xca60c983288643 0x25da1b4c3990c29)) (q (w 0x78466543998702 0xe7e0058d9083c3 0x26ca201c5010a65 0x3c75e44098686) (w 0x114e09d87b88817 0x2dfa22ec13b1b5d 0x65c36544658016 0x139e1478da4893f))) (q (q (w 0x35ba00cc0610031 0x2c2054511801e 0x148607787408817 0x6222ec07d08b9) (w 0x16f425f4019833e 0x1bc1274533868e 0xd3402587768ac3 0x26e42d286b28ac7)) (q (w 0x169c3f14571826e 0x169c3ec461590c6 0x208231dc81f0c5f 0x337a35cc80f0b4a) (w 0x70a361c36306be 0x1b0429182d71aa2 0xf0c1e6802d0b0a 0xf364168e1f0b5e))))) (q (q (q (q (w 0x1d12365cc4502e1 0xa0c20146e9947e 0x1c462db83468e17 0x13aa38eced70ea5) (w 0x11542c6846709da 0x161c2e985830d62 0x1ad42ce859b041a 0xdd4016856f0cde)) (q (w 0x1dd41a24467809a 0x16144ea84590ba7 0x7bc28786c1179e 0x173430982ed04ce) (w 0x99e016856f0c0a 0x1b044398bcf1c41 0x25413e46b1805a 0xa54143824f1bde))) (q (q (w 0x36406d805b04ce 0x26040b6816f01a2 0xd6414084671162 0xdc41ba834f06ae) (w 0x5ac0a4802d009a 0x13344068dca84cf 0x19427584ed15c2 0x115436089111b42)) (q (w 0x16c2c385830b02 0x166c06880d901b6 0x229c4b3816d02de 0x18fc32186471162) (w 0xb44d1804d04ce 0x50c0a081c884cf 0x119e0b680d11a6a 0x1afc4218603179e)))) (q (q (q (w 0x218c3f18dcf0b4a 0xb44d1804d04ce 0x275417e898484cf 0xb4026832d06aa) (w 0x1afc301846685fb 0x2f3c2c185870b36 0x99c3dd8aaf08aa 0xc44d1804d05fa)) (q (w 0x2bc0e44267805a 0x2eb45df8a4107ca 0x347c24786c10752 0x194c22a8bcf110e) (w 0x7ba1f2c02d1346 0x173430989290006 0xd5c1ac86050806 0xdd428083bd041a))) (q (q (w 0x18fc2cc82ef06e2 0x17f445888a70baa 0x1e2c3a0c16d1bd6 0x16142c386c10a1e) (w 0xb4026856f0b06 0x27541968031155e 0x1d6e133849707ca 0x124c5eb851b13c5)) (q (w 0x2ea228dc459070a 0x2f5c18a867f1946 0x1bc127851b169e 0x34402d89111b42) (w 0x268c026816d02de 0xe141f289d502d6 0xbb218ac02d08b2 0x173430289291582))))))) (q (q (q (q (q (q (w 0x14041de820d0806 0x1d042cc80d901b6 0xdc41ac835706ea 0x250c06c82ac8807) (w 0x189c30482051bd6 0x118c2c686ab0d5a 0xd5c1ac84030a0a 0x175431f837106ea)) (q (w 0xc542fe88b1114e 0x134016856f0a1e 0xcb40188aaf0292 0x99c24b83e513aa) (w 0x14a46f742ad8eb6 0xd3c2e943158b32 0x100e4ea816b0292 0xdc432188a70629))) (q (q (w 0x161c358804d0806 0xf9401686c10b02 0x1d6c22c8267092e 0x34d2133c02d055a) (w 0x3443bf876b0372 0x1e346f585a50b4e 0x13413381bb0ece 0x6e601680311346)) (q (w 0x26545658a4b0391 0x2f3c1f284a711c6 0xc4c71287c1155e 0xb401889a3194a) (w 0x34d40a1867684cf 0x184c17c81ee855b 0x8142e686050006 0x1cfc31a82f105de)))) (q (q (q (w 0x50415640038eaa 0x1d1400180d11a6a 0xe287856f1562 0x27b469a81390391) (w 0x3e405285cc83df 0xbc41778e95040a 0x1dac0f780d101ce 0xc71286151c36)) (q (w 0x19242f9863506ea 0x1afc1a7835706b2 0x161c17e859b130a 0xf942c186c1092e) (w 0x1342b78455179e 0x6e401680311346 0x16c42c1400384ce 0x269c49981c8855b))) (q (q (w 0xbf62c185b105f3 0xbe601682f913a9 0x36840ad84a10b91 0x2b3c0c1842b01ce) (w 0x11741a68563049e 0x13ac6f781c90276 0x268c17e857708b2 0xc5601689d5009a)) (q (w 0x36840e484371269 0xc5424483ab0906 0x16dc1b8863f139a 0xbe41a7836306be) (w 0x37bc27582fd08b2 0x99c016804d0d82 0x269c0e242f993aa 0x16044ea85b1068a))))) (q (q (q (q (w 0xb42c28459070a 0x6e40018cb505f2 0x1694396400384ce 0x275408481b98e6e) (w 0x4f446081b28213 0x3b41a781c91562 0x125c2c381ef130a 0x11545e783e50b06)) (q (w 0xb44d1804d0212 0xb5c0e4410984ce 0x11540d984dd14f6 0x1c6217ec02d179e) (w 0x180c17e80e108ce 0x125c2c3859b0d7e 0x11545e783e50b06 0x99c01689a3009a))) (q (q (w 0x1612070c0030212 0x275401683651c0e 0x1acc09883468213 0xd94016810908b2) (w 0x3840dc85a513aa 0x6e41b28e6f0006 0xc07089d5065a 0x1dc2070ce6b0007)) (q (w 0x3841a381430282 0x11542c185b10006 0xc01d80e1005a 0xb5c52586a28007) (w 0xf944d183cd132a 0x38645e783870b06 0x387c070c02d08aa 0x2bbc21340038006)))) (q (q (q (w 0x22540014109913a 0xbe465a42fd93aa 0x37bc70f858111f2 0x39ac016804d0b62) (w 0x93c6d089d505fa 0xbe4531805885f3 0xd8c0168acf0096 0x4341a689d505fa)) (q (w 0x4343bb89d50006 0x111a02cc9d50006 0x273421b8ed71e26 0xbe632389670c7e) (w 0x160c2c084590391 0x99c24b89850b0e 0x4341a682371c3e 0xd3c01680590006))) (q (q (w 0x1344ea82fd1cd6 0x71422c82ac84cf 0xd3411b82671a3e 0xb44ea82fd00b2) (w 0xdc202cc003021a 0x17cc07c87f90296 0x1afc39787090c92 0x384026859b186e)) (q (w 0x34d406884971182 0x28b447184bf098e 0xc0868a6d1346 0x11542c1858707ca) (w 0x3a52026c02d00b2 0x1342998e25062e 0x29b4516858311c6 0x16422a83e501c2)))))) (q (q (q (q (q (w 0xc44d18003021a 0xaec4ea4003805a 0x347466b40318062 0x1040228aaa809b) (w 0x38676987e080b3 0x52e5d78a351ba5 0x99e38380d70f89 0x2ed217ec3650cd5)) (q (w 0x3b3218acba90436 0x273c223422f845e 0xafc2c243cd9836 0x84457f43e588b2) (w 0x119e00580868807 0x1eea241c6e90ec1 0xc4c441451b9e0a 0x23aa299c7d11006))) (q (q (w 0x68c4014563863a 0x1fd43ff88070dfe 0x38c336458d8ff2 0x17360d8868c8b93) (w 0x1a622e9c8e30d19 0x7ce0f989bb0432 0x3b0a302cd370ea5 0x20ec382883f1c7a)) (q (w 0x1bc41d4609906e 0xc5c0d146138eba 0x189e07180ba8c2b 0x78c0f58be71c45) (w 0x1b41898a488cd7 0xa941a783651cd6 0xac00182bb155e 0x286465a466d93aa)))) (q (q (q (w 0x2dc40c2806d0cff 0x1a7432489cd06ea 0x17042ac8af70d4e 0x39ac14686b913aa) (w 0x257c3a8468d886e 0x36f44e684cd16e2 0xdbc03681b90c7e 0x1a341a7833f06ca)) (q (w 0x123c249857b073a 0xc15d8aaf0626 0xa3470f89d50056 0x37bc27584371cd6) (w 0x1b40cb867e8af7 0x260449d867f830a 0x15ec068866d05de 0x13ac15286b9086e))) (q (q (w 0xc15d8aaf0626 0xa3470f89d50056 0x27522bdcdef1cd6 0x19b673586b90cfe) (w 0x19fe360857d1529 0x275403683650cd9 0x368433f866a80db 0x37bc152857b127e)) (q (w 0xaec5578e6b0626 0xc275806d1c3e 0x9fa2bdc02b13aa 0x8dc49e466d98ea) (w 0xafc35c866d0d1b 0x1aae01589d50006 0x1ab61ba85590f0d 0x14044068ee505f1))))) (q (q (q (q (w 0x18fc2eb896f1162 0x389c65a828100b6 0x117465081b904fe 0x10dc0e382fd046e) (w 0x78c0dd86ab1b42 0x37bc4a382bf0d72 0xaec5578e6b0626 0xad4275806d1c3e)) (q (w 0x93c01589d50006 0x1a3471342f98af6 0xbe44a189810c7e 0xc4c036857b049e) (w 0xa9435c8e6b1c3e 0xac00182bb155e 0x24f217cc4eb13aa 0x387c4c3828113e2))) (q (q (w 0xa9435c8e6b00da 0x275400182bb155e 0x15ee015806709d6 0x10b4179862d09dd) (w 0xe945118a5301a2 0x2abc15286b90736 0x2d2c26389470576 0x1b417c80670cfe)) (q (w 0xac4ea800309d6 0x2eec14586e28c5b 0x18cc31085d904da 0xc24083468d8c62) (w 0x1a3417982ed01a2 0x32d40da815502b6 0x33402d807f00ea 0x101c27084270372)))) (q (q (q (w 0x1b40e3862d081a 0xafc15286b91cd6 0xc15d8aaf056a 0xac03384eb13aa) (w 0x33617c857b049e 0x78c33586ab049d 0xbe4033867f019a 0xac00182bb155e)) (q (w 0x3442e240cd93aa 0x15f44948abd0c7e 0x387c33583130d82 0xa94355824f1bde) (w 0x39ac0f182bb155e 0x275400184eb00da 0x14a430841078056 0x81414882d5003e))) (q (q (w 0xdd41b882ef0b3a 0x18d445385051252 0x19e433888ed0c92 0x387c21b8ed70626) (w 0x1b40838da11bde 0xaec55782a51cd6 0x13ac4ea802b0006 0x7e0dd80cd092e)) (q (w 0x1ad427885650b39 0xc4c319898112ce 0x37bc70f8943130e 0x125c00f8e6b00da) (w 0xaec55784eb019a 0xc4ea802b054a 0x5c46e18554803f 0x24dc5d08043111a))))))))) (q (q (q (q (q (q (q (q (w 0xf843b887490db6 0x108c02d89b5085a 0x200c3fe87f30856 0x3442458459089e) (w 0x1fe2036c7f50926 0x1a1428a40cd802a 0x4e43b841078836 0x168c3e9415b827a)) (q (w 0x77429c41b58f76 0x222102c1df03b2 0xb401584dd02d2 0x1f6c2d188288113) (w 0xbe657a87d682d3 0x101e42285a90fc9 0x1cbc3fc819d0dc9 0x270437c419d8e1a))) (q (q (w 0x138621b87ea881b 0x2f1405781c90b09 0x11541f7848f097e 0x381407044eb91e2) (w 0x38635d8e37034e 0x10dc41b8449107d 0x8ec78445058ad6 0x15ee542869e8a73)) (q (w 0x1716006801106cd 0x1846379831d0ec1 0xc241808cdd01e2 0x82e1db820a8c5b) (w 0x61a1dbcd01091d 0xad4015418786ca 0x35606180d48cd7 0x116449686c10b09)))) (q (q (q (w 0x4141a2467f857a 0x45c39141058692 0x45e68e87df022a 0x2dc2342c2a50005) (w 0x1f12346c523073a 0x159c61646ab9bbe 0x103e2ac842d081e 0x2ba2358c28d0ad5)) (q (w 0x1b8e4ba8429008a 0x13b2383c31d0e49 0xdcc1b884ef0416 0x22c42fb863f0cde) (w 0x19a105c3550bf6 0x1c1c37845fb94be 0xe1c1c185568e0f 0x3aac39bc2390e1b))) (q (q (w 0xb415a80028e7f 0x1d461de86948e83 0xef41df89190ad9 0x3b440a6808e877f) (w 0x23e22085e312ce 0x123a0a6c4f71219 0x2da22f1c44f094a 0x13dc1d48c93053e)) (q (w 0x1c240d086fe853f 0x664397475b8de2 0x11b44e0839a8333 0x16c6c487d688db) (w 0x18d44a782f10552 0x2e12154c0d70c06 0xfa429286db174e 0x131c401829d1272))))) (q (q (q (q (w 0x19e427884ed085a 0x9942d087f70552 0x32943de88070942 0x1d0a154c6ff043a) (w 0x1fdc2b9852500b6 0x1afc50b829d0b42 0x11a23bac42d043a 0x6c03187878776)) (q (w 0x5b407d80f905e2 0x180c2f98635129e 0x13c427683fb0eea 0x12843b787f10ff6) (w 0x1aba3bac0d7043a 0xbbc50b8a151ad2 0x18d4453894f0146 0x19e433886030be6))) (q (q (w 0x35c154824f0eea 0x12843b787f1043a 0x32943de88070dfe 0x87607187708147) (w 0xb2154c233119d 0x114a3bac0f103e2 0x25040228b010b6e 0x1554022877088a7)) (q (w 0x3384119834904c2 0x156423942618ffa 0x34f43fc8c7d036e 0xc8c40386ff1006) (w 0xc1c0f8817d04c2 0x1b6c61a824f060a 0x25040788b0318d2 0x3c40f888051de6)))) (q (q (q (w 0x3c40f886a4836f 0xaa41a6426188a6 0x1dc467982b90553 0x1dd43fe81b704c2) (w 0x11452f8e6a836f 0x36fc69a42618082 0x56e0ad8c730ffa 0xb42229c4411005)) (q (w 0x53469a4473927a 0x28d45e787710162 0x22da352c7fd09ee 0x2a3c5e689c1132a) (w 0x1ff40208771015e 0x1a9635284550fe6 0x1fe42508ec9186d 0x160c2c38807194a))) (q (q (w 0x8745e288ab0dfe 0x12fc02284c70ee2 0x11543528d3514be 0x56e3f987fd02b6) (w 0x32944c185291005 0x11cc12781eb100e 0x1ef40ad87f30d76 0x2f1407785830b0e)) (q (w 0x1ffc3f980d1043a 0x1aea352c77108b2 0x88c6a6477582b6 0xe6c34585db04de) (w 0x13cc0f5847f0a2e 0x1ef412780bb0b06 0xf4239893d07ca 0xe9421084150eea)))))) (q (q (q (q (q (w 0x1a9424a8bcd073a 0x1ff402d877108b2 0x34f2210c7ff0fe6 0x5cc3a4447f80ea) (w 0x2f3469e80d100e2 0x1fd420e84b316be 0x180c332826d08fe 0x145c34586890bb6)) (q (w 0x56c3fb805b09e6 0x28d43ff84210086 0x1ffc3de842103d6 0x11fe2da8b9882e7) (w 0x1140b9824f1386 0x10423f41738842 0x1aec02280430aaa 0x114c55b447f82b6))) (q (q (w 0x1d2424b87f9126e 0x123c041807b0db6 0x2dc057810d18c6 0x16c23f87710842) (w 0xf41ce817288a7 0x48424b87d700da 0x200c69e84e70ec6 0x114c127815b0fee)) (q (w 0x15643fc89370db6 0x232402280410aaa 0x10543a48453010a 0x48629f8abe80db) (w 0x10843b880b7016a 0x155a036c06d00ea 0x2e820b9c551124a 0x2ba41d5842187da)))) (q (q (q (w 0x2d34649839a88a7 0x139e15e80bc88ff 0x1dc40928dbf02f9 0x15c2e046a59ac2) (w 0xa2c02e8bd08ec7 0x1bac02e875c8eeb 0xc6018802a8f17 0x1d8a3c6cc150059)) (q (w 0x383a3b1c53f0abe 0x93a3c9c1d903ba 0xa3444747a794a2 0x8f40a18aba8f5b) (w 0x50421247b996c6 0x712212c5570392 0x28b426287cf88ae 0xac1f487b9084a))) (q (q (w 0x1a3a3f2c15f005a 0x2fac0c5805b0196 0x1dc40e286770e52 0x5044dc89710686) (w 0x109411c824f0fca 0xac25583e90f72 0x57e196815f005a 0x2dec4e08ae90029)) (q (w 0xfa40e28ba7132a 0xb4015820502d2 0x484001442582be 0x48621282bd08b6) (w 0x264c3f2c0150f01 0x1d8a410c15f057a 0x29fc27b85810b5e 0x208411f82570006))))) (q (q (q (q (w 0x10940af82bd0242 0x169c2dc8e168243 0x7143b6846f12fe 0x57c212812106ce) (w 0x1db42d38bf28243 0x155211fc3670392 0xfa445b85830b72 0x8fc15e800308b6)) (q (w 0x1f9212bc15f0242 0xc27b876382be 0x95c090823f057a 0x239c008425782be) (w 0x95c2a98b510abe 0x8fc15e89a30006 0x2e9a12bc15f0242 0xac1f485550b66))) (q (q (w 0x48411f8257005a 0x27045fe412182be 0x1304020891084af 0x144427d8257132a) (w 0x3c0af802d040a 0x23c212bc12107d6 0x394c00a482187d6 0x95c0af80031d5a)) (q (w 0x21160208d349073 0x326421384b714d1 0x3c4108839108a 0x95e12b812107d6) (w 0x77428585511c1d 0x95c0ef850703b2 0x95e090815f07d6 0x28d42a88b4b0211)))) (q (q (q (w 0xac0af8407001e 0x48412b803107da 0x48427b87e48243 0x57c12b80310056) (w 0x95e1f68b168243 0x35cc2e281f717cd 0x157c015840709ee 0x57c3f2815f0062)) (q (w 0xd9c5e28cbe83ef 0x1d8c27b8b4507da 0xac01881f70bf2 0x3ae20fbc12102be) (w 0x11ba25bc0b3015e 0x8fc21281c500ae 0x7dc25b853f02be 0x10344ca44258242))) (q (q (w 0x20841f48c9f001e 0x298a206c42503ee 0x103427d83e9193a 0xfa464f84250a22) (w 0x2aa4211440d83ee 0x26547568015074e 0x39dc17d815f1042 0xaf40fb812105ee)) (q (w 0x3c206802d0006 0xaf415887930d42 0x57c206802d0006 0x57e0408bf48243) (w 0xc7c0d386690eb5 0x16a439641f7830a 0x1d6c038895c857b 0x61418f81a7033a))))))) (q (q (q (q (q (q (w 0xa04146811885ef 0x10360bf86c88233 0x1172212c1d714e1 0x171611b819b16b2) (w 0xd244d381430cd5 0x35c40dc466b86be 0x98c13f82111bf2 0x8dc02481430082)) (q (w 0x15540228dd284c7 0x78c4c346c9846e 0x1c8408c876384fe 0xb426082bb008a) (w 0xd34152873d0372 0x16dc6fc86c9046e 0x98c1a483630b6a 0x8dc2e2831f0cd6))) (q (q (w 0x157c74f42638e66 0x32742aa827f04f6 0x16a40d9872d07de 0x157e13187230e66) (w 0x157c335c23b0365 0x98c335455f84c6 0x258c00a81fe8cd7 0x1cec396853907de)) (q (w 0x19ac2d185a90366 0x1c8c2af81d703b6 0x1cb2131c72f04c6 0x168c2d4873b1242) (w 0x15ea29cc7230366 0x1c84015856d03d6 0x1cd400a8cc30a52 0xd222afc28d0e7a)))) (q (q (q (w 0x27144b185b50092 0xac0a18ef68af7 0x157e397855f0af6 0xd242db845505ad) (w 0x157c0dc802d0286 0x93c39784370a72 0x1c43cf455f84c6 0xc7c0d3819d0de2)) (q (w 0x6bc62d466b830a 0x259c38c84f11506 0x368c323806f0d9e 0xa340fb87ab1436) (w 0x93c2af80470446 0x7de397843704c6 0x100424c8e410d29 0x259c57b84f104a2))) (q (q (w 0x14bc322864713ee 0xa346de8e9906ea 0x1cf4393873105ee 0x98e3978d8103ee) (w 0x1b3a17bc66b0e5d 0x18438c879f035e 0xe7420d8b7100b6 0x125c62d80e90926)) (q (w 0xd6c1988d488abf 0xdd457b831904a2 0x19e4339864913ee 0x157c3d68ed70a62) (w 0xbdc49d88e5139a 0xba439780150a1e 0x1cf438d873104c6 0x1cba131c28d03ee))))) (q (q (q (q (w 0x1d8a131c263086e 0xd2418f82a50082 0x1ccc11b85c5134e 0x1c841a785390e7a) (w 0xbde0fb82630e3e 0x1b3c4f78d550365 0x1c7c17b8281052e 0x33dc14942f784c6)) (q (w 0x1cbc00a8539046e 0x1c7c0fb834f0e52 0x7de39282f704c6 0x98e1f583ed0371) (w 0xc7c15281eb127d 0x57c08089a7049e 0x15542bd85b50e6a 0xac2d48723047a))) (q (q (w 0x3604390872d0372 0x1cac13181210e4a 0xc7c35641b983ee 0x4f421685550232) (w 0x32745e38427008e 0x1c946c087290e66 0x7dc39582630242 0x16dc63641198372)) (q (w 0x6cc0a184c1178e 0x1ccc13181b90232 0x1ce40fb872b0e52 0x15fc2d784be8233) (w 0x1c8a0dcc90d08b6 0x11642c282bf0b52 0x175a0dcc1b90e5a 0x87c65d41f7852e)))) (q (q (q (w 0x6e434d42638a3e 0x88429e41b98232 0xafc0014293879e 0x232c63141b38366) (w 0xafc2c18abf0b62 0x185437842f788b2 0x318c07680e3063e 0xf3e39a873d0e56)) (q (w 0x5fc05a8d350579 0x1c8c1e78057157e 0x116400a872105ee 0x1b0429f87390e66) (w 0x1cbc08c869b0372 0x6cc34d42f78a1e 0x46417b873509ee 0x24c434d41b38372))) (q (q (w 0xbde22c89008373 0xaa1e7c0e30d35 0x4640d9869b08ae 0x46462d83cf15f2) (w 0x168c39143cf8e5e 0x14c60d9873b0a3f 0xd32075c0eb0d35 0x66c15c8b03119e)) (q (w 0x14e66c98a730d36 0x37e415c822b0699 0x364c191869b0336 0x46407583270e52) (w 0x2c0c15487768337 0x1a6c09b82b913ea 0x66c08c873301d6 0x5960b289288337)))))) (q (q (q (q (q (w 0x1ca4399819b0a71 0x1cec28f811901d6 0x10f426940eb8366 0x167427884ed0772) (w 0x191c4538967142a 0xa341ba85a10c86 0x26742d0872c8337 0x6140d3869b0de2)) (q (w 0x1cc439787390336 0x1cec08c873d0e4e 0x3ac6c083cf0366 0x1dc0dc422b8e4a) (w 0x1c7c08c8185033a 0xa5c39c41b98456 0x13c433c864906ea 0x1dc04186cf195e))) (q (q (w 0x3bc40c142a9879e 0xb42d18723027e 0x1cec08c87290056 0x1cbc0dc82a90366) (w 0x1c7c39280eb1b02 0x149439540eb8456 0x259c2788ed7085a 0xb475586470e5e)) (q (w 0x6cc39485310056 0x6e63928739079e 0x464115c9f50d35 0xc243838d810a3e) (w 0x6cc39d873d0372 0x8ac29841b98e4a 0x8ae18487071b02 0xaa6392873d0232)))) (q (q (q (w 0x1c9c398819b0e71 0xf3c0d9873b0e7a 0x1c7c154819b8e5e 0x13020dcc7250372) (w 0x259c2db8ed712a6 0x3aac08686471732 0xb42d0859f02de 0x1ce42988ebb0056)) (q (w 0x1ca40cd871f0e5e 0xf3c39e81b30e76 0x16c07587190e4a 0x46439e822b0372) (w 0x3ae075831f0e4a 0x7bc09c813f05bd 0x16f41a441199a6a 0x115425f8bc9182a))) (q (q (w 0x49c038817a8337 0x7ec2448bc882f7 0x117411b8b348367 0x3b455e41b99956) (w 0x398c03f81c908b2 0x4f40e4407f8a0e 0x115408c8a6d01da 0x6b40bd41198a0e)) (q (w 0x13944f981c682f7 0x9cc4be422b85a2 0xf54277427380b6 0xb475c802a8553) (w 0x253404786228647 0xc9e02e828f1152 0xf3e14789ab1da1 0x399a1eac99d0cf9))))) (q (q (q (q (w 0x4f44cd443d8a22 0x19f228fc99d0cfa 0x38c27e8a3300ea 0x125c10b83ab17fa) (w 0x14e61f48ea68a63 0x10b429ec83d15ca 0x13b42788ed7098e 0x24a4323802d12ce)) (q (w 0x201418e81a70f6e 0x157e38a88810942 0x22122d7c0d71b1d 0x157e42d802b0abe) (w 0x10dc24f84c70a85 0x216c43588270f2a 0x150e3db8805051a 0xb40158b630a71))) (q (q (w 0x19f422b83228a73 0x254471445c591a6 0xc4c298805b1d76 0x44c44284fb171a) (w 0x1edc43687ed087a 0x20140bc885b0abe 0x4843e9802b005a 0x3262298c543107a)) (q (w 0xac414886d11a6 0x14c42a1883d005a 0x19ac03a85c48cd7 0xac2a1883d0a62) (w 0xac26e85388a63 0x1a5c60d45398112 0x151424f8667098e 0x4d429c883d00de)))) (q (q (q (w 0xac298873b0112 0x216c43588270f2a 0x1edc402828d02f2 0xf4c2638b0a8a63) (w 0x12f229cc4c5097e 0x22c41e9866f1d1e 0x14e4086816f0f36 0x14c62988880897b)) (q (w 0x1a542698249064d 0x1ac41df84610802 0xa2c2208a8b1da2 0x19e4353888100ba) (w 0x21ac41387950eea 0x20140bc885b0f6e 0x12ac29f85310dda 0xaa02ec02b005a))) (q (q (w 0x2fa41ea43278956 0x1743af855f035e 0x1cec00c8bdc877f 0x19a409f812b0fda) (w 0x21ac413851f107a 0x1d7c2af885b01ea 0xefc376828b00ba 0x1edc4028327109a)) (q (w 0x21341df802487ab 0x31ec33e4025864e 0x20141a789e10202 0x147e1f4805d0ebe) (w 0x130402d81751221 0x13ec11184c71436 0x259c2a8855509de 0x1eac3c486470ab2)))))))) (q (q (q (q (w 0xb41f488810a3e 0x5e442d886d004a 0xefc376828b085a 0x1edc4028327109a) (w 0x1743af83d50356 0x6429e40258abe 0x131c23083bd09a6 0x3b442b68a8b0802)) (q (w 0xb444084410f12 0x191432389f712ce 0xefc376828b06e6 0x21ac413802b0956) (w 0x216c2af80f50f6e 0x66012880502f2 0x15b423082510ea1 0x1a9c7688a8b0d62))) (q (q (w 0x96220828b0cf2 0x366a0bac08913c1 0x3c3c07281211a42 0x1743af81790abe) (w 0x1edc40286ed0516 0x14fc44080250c92 0x640bc885b104e 0x1edc40283bf0dda)) (q (w 0x221200cc02b005a 0x2e643f640259276 0xa2e4698b9880bb 0x20141a7802b02ea) (w 0xff448b41758032 0x20c0b7875e864f 0x5b21dfc01900b6 0x18321eac3bf12a2)))) (q (q (q (w 0x10b421b883d077e 0x216c39d820b12d6 0x209c3ca84c709ba 0x2014440832d10d6) (w 0x1ec30643bf8056 0x54c05280be87fb 0x371425082530bd2 0x259c5708ed70d2a)) (q (w 0x133c32086470bee 0x25ac1b987890676 0x18e4044873b13c2 0x220443588271276) (w 0x221429f82c7100a 0x197c05fc85b065a 0x220400c83fd107a 0x113445b4153865a))) (q (q (w 0x10b405f883d07c2 0x21b401583bf02a6 0xa8c610802d1052 0x248c33e40bf8502) (w 0x164c58c84710ebe 0xfa41f785c1107a 0x15541e9802b077e 0xa6412f86ed005a)) (w 0x2fc0ed825504ba 0x2fe14088810032 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1917106),(4,14647012050793696149510),(6,1026919682631073931),(8,1026919682631073939),(10,15436537953),(12,16241770610),(15,1917146),(17,12215115830),(18,8356951954142057598790057226272800),(21,1982682),(22,1982698),(24,15705260215),(26,454634856505781752285016908601761049657410),(29,15704997952),(30,133603213631566),(38,8043618171432042995739),(39,3735528645998027023593271840337698645522653198),(43,134706483552362),(44,8412701700842337722507),(46,73148682903172656107765818),(51,133605495619790),(54,73450914547245090205720640),(63,73450766959787202829738143),(68,16241868957),(71,8701433523733667265032464413892622),(72,747675611052908593),(73,129205167022126),(74,8966171582544116768918),(75,62870046285209169762017416),(76,62870636635067122243977356),(78,310374242490502703344517289643383903584392),(80,130568453148416927244681254),(81,71031107201812666079772703),(85,282270278373146871828672757766),(94,7158160957199126675594),(95,599216480180261451954498306074),(98,64383048328715367900954771),(100,133604958249113),(101,463043376060961994285355622414),(102,15436537920),(105,1318505194271295110744755803512846),(106,56826413324833400894414988),(110,14462490561363849658374),(112,119859250921505),(117,1277980),(128,1058449279075737739),(130,65893393987035604224016527),(131,299615645461855750389538013198),(132,71637267482341324170477710),(139,8043618172539943247899),(140,8966140057348537237663),(142,117570471175457090184601610),(144,1695927),(145,1825580289944514897476308764278790),(148,102815747006621),(153,71032730672954528108855434),(165,71032730812578761746538665),(166,1094503917570711699),(170,2398324455051618361358),(171,1089986572102099103),(173,1094503916765306944),(174,10201727009),(175,8486434621845811880075),(178,279803768576604373966018437152),(180,16241942714),(185,581900130225930512271197724686),(186,133056678477885),(187,510079051633395754579089604622),(188,16241279009),(189,716158662482206859),(191,134156727279763),(192,932341340871843987),(195,851283144514666529),(196,86871888756769),(202,3579082724901046706193),(204,702614322790277145),(205,73450582456298424442765458),(206,10470162465),(209,299615645461932311582263738393),(210,1094481374629781661),(217,601708682897543649350458204306),(218,133053390700598),(219,842273746303795264),(220,564559297716255215792646447243),(224,194621209395299),(225,106663836270730),(226,106664104706186),(227,106664641577098),(228,15234908298),(229,12322780866295170981919),(230,129206173802666),(231,106663970488458),(232,106664238923914),(233,106664775794826),(240,8412526041763293757582),(243,2089335797133173826439968242941962),(247,8966144565347150454934),(248,1094477526070411414),(249,8966176068551893704873),(251,34155991687204313848086545),(253,1040455772025569454),(254,14630649915),(255,126456052383911),(256,126456052433063),(258,16242221242),(260,1026919683100868776),(261,390660774542806199975480254115423709274138),(267,133056410960079),(270,84122774093888),(274,102815008776312),(276,10994736881380184383498),(277,581890458266286577235151544474),(278,73448995856160252103032896),(279,71032878224385271357874344),(282,1058472916629209118),(287,932347388856778890),(288,7674777888649368551563),(289,8633913992245169733770),(290,1053944579064422538),(294,63474139989883294159470606),(295,1425454),(299,1062978718568669323),(300,1058459725644046478),(301,986403777719517217),(304,1094503361909186624),(305,127008761127078),(307,8043600154838469697559),(313,827014072463364667529470017615),(314,11806461178465904492561),(325,73148683042791393596924018),(329,1908873),(334,113256207884352),(335,1094503917571088522),(336,7785458355289642426507),(340,34155991763780352531103776),(342,133604757184690),(350,119857236893724),(352,837769598330101906),(353,1089971177462849682),(354,8929264587446643253417),(357,2312442301262406305528384630046738),(360,1058448728716075162),(361,981886983952146465),(363,1053963273782313099),(367,8966135553747634798738),(368,990912328639283339),(369,8634062628076712550547),(371,1094478076094898327),(373,14508844000472858901004305),(378,11437274089914821189654),(379,1094501715326189715),(380,16241868864),(382,1094481374629716125),(385,120408805466267),(390,123617129618052973334986786),(394,1040455770481967273),(399,10604478497),(400,2398324453952106733582),(401,133055001518234),(402,1035941176476352624),(403,269902968788146322503121567778),(404,2398328957002448101393),(412,34155069282443334821085215),(429,247606446115881701997610811420),(435,119859250872458),(436,120410819018906),(452,29319845686869884500394006),(453,14499591248083033849922),(460,8412701702492075384986),(463,66196289524733063027941523),(464,1468216364308684806),(465,1468229558448218118),(470,126457663258823),(473,891425031574052344718489354278),(474,981851246267523162),(475,7969939282636095701022),(479,73148166061008441026281498),(480,133605361328329),(482,133606300934298),(483,119311039037584),(484,133053390503966),(486,34155733486838175232163854),(487,279803768724034196522601160718),(490,708174851006652272158357839898),(492,73450766716523544792621120),(493,12175328519691929477130),(496,8412670175645416308881),(498,133605830910099),(499,1058470171944280203),(504,981897982156300426),(505,8634062630277010899082),(506,8965959893569951121546),(511,1058452577610719378),(513,100617193595030),(514,113813212414094),(515,15369715898),(516,58639802157850232190361751),(517,1094495117786865803),(518,134156727812243),(519,13577871107924176732264),(520,1058467422225785007),(521,1058459725644292241),(528,1058459725174530187),(530,12148154512),(536,123314603015258981840576578),(538,986404329086156979),(542,71032804635591001771557038),(547,12987016787981905813536),(548,13577348635934797389872),(549,10604445729),(553,8671010164918560768175),(558,8412557569709665673355),(559,1945617168411000880),(562,73148682898672905106964619),(563,927828394523099279),(564,16617236399593237087901235419493253126),(566,71032804604064704868483266),(567,16376553667),(569,73450914385104509645045898),(573,1035927977369919527),(574,86864707313694),(575,73450914551760238665105602),(577,100066161795102),(582,73148683074333634425585778),(589,123314123386405014953541657),(591,18777373921610477701906416211834716191),(593,297135835857880420980431011864),(603,1058466322848080019),(606,542281209391555010140188172302),(619,8412710713539151020189),(621,1058460275534078091),(623,871610736541923756916582121486),(624,837722862441324602),(626,8670811988390866796691),(627,73449401702542072863678602),(629,8966176086696251818178),(634,14295441555),(636,1094493470600011923),(637,16242229475),(638,16242262243),(639,71032730821593108833255562),(642,111229661834623443360555056),(644,127008962429102),(648,8670996659618042208395),(650,13208413754460270542886),(652,279803768724178316658479456278),(653,102266795671609),(654,127008761389254),(656,1035941176275222675),(658,1058466322915647630),(662,1589895470011703334),(665,12214730809),(666,297137347494756763937762803746),(667,986395533261389980),(668,542281211494560396289652293646),(669,15638249640),(672,1094478076094898315),(674,71946493708433412669367604883407241247),(675,34155733468823776454246414),(676,133605830910133),(678,51684530623402246461054990),(685,1058460275534569670),(688,95662813470735),(689,299615645461932312132623532057),(696,1053945127813472394),(701,8966176092741417910411),(710,8486430098996811202592),(713,134706416484532),(714,111225640025567413313937456),(725,1837531327244222522),(727,86441110935733452277014553),(737,14351864145614343323654),(739,14499438098204019736582),(740,6789108968389117878408),(741,14315123789751604543522),(742,7969700589106529181832),(743,113254932553775),(744,15089733908562725388294),(745,564562320288991114303527608456),(746,3449143),(747,34155991687204313848217632),(748,3514655),(749,3547439),(750,120407194820704),(751,23879015370789649801011222),(752,8117409652433872838689),(753,133604958216342),(754,792352656692724644866964176928),(755,3318037),(757,8486213898727913283599),(759,3449113),(760,3514649),(761,3547417),(762,14206428078128464511811598),(764,15839617219),(765,1094496219311980698),(768,500915750973232424705161973518060919259202),(769,3547423),(770,927828391099752463),(771,14647165183078376472610),(772,569514683359232170312969084960),(773,1783488131715776570),(775,58639802166859630602739885),(776,711652308370792478),(777,927828392173494287),(778,299615645461932311582196629529),(779,3186987),(782,750248187656341085507639566350),(784,3481903),(786,34155991687194967395319822),(787,7748434236364347834515),(788,14315123807345938333762),(789,932341341543014539),(790,824256592706215966),(791,12483125315),(794,3547447),(795,299616552525263421529146122272),(797,15704997955),(798,9799024707),(804,3547457),(805,3187015),(806,15369224225),(807,3252579),(808,71032804604058107328569498),(809,16309199026),(810,15052993570294320398402),(811,3252585),(813,1837524727892598790),(814,3187019),(817,3481935),(818,3514703),(822,62569069307998211073687698),(826,34156139369260889183739936),(827,86871217618974),(829,126453636218982),(830,133050705985650),(831,1094503366204514451),(833,13825605713),(834,1916979),(835,57124143269711187126960142),(838,827014072463315075702471385119),(839,9799024752),(840,102815746203675),(841,8929210507415394533490),(842,32947139713123221101887532),(844,1094477526137757862),(845,85771705991196),(848,128655343894666),(849,9799024760),(850,720663362090967104),(852,3383667),(853,8043618185727237677083),(855,222109201236019),(856,13577312604387119996975),(857,128652659474538),(859,83572547919905),(860,15705260227),(861,14631256128),(864,15705358563),(865,124807254859944),(866,4316799350066922192914),(867,1062978719843836079),(869,279803768244540444497489870862),(870,842260551895359521),(872,10551893412126692392977),(873,8634067138824709456076),(874,842260002139545633),(879,11806208973589243494429),(881,8523368653936427319490),(883,8486322008206566809616),(884,819742001720664094),(890,5756041752415788605473),(891,83572682735640),(892,1094495120471482569),(897,57128054056024804384047118),(901,2271889873847502041422045460684834),(902,15772180650),(904,121508585685146),(910,106391301806169801298804766),(923,129205704024239),(927,96722736381154319414001696),(928,15705006261),(929,16926990841650492131713038),(941,85772107784216),(946,133605159788691),(948,100065357152310),(950,102264380407866),(952,9799024704),(955,8633918497494601515146),(956,8560329705972183711912),(958,113259496685646),(960,14631256160),(962,9799024736),(963,136128400686889749762659555718424179056646),(964,34156139261156903793066016),(965,711647913478316047),(966,134156123914459),(967,13960241230),(971,133605831123122),(973,24181431311140196295327758),(979,93469830922286),(980,12323397862743259406350),(981,11806425149670160719904),(982,279805884528870633537433624608),(983,113262180851790),(984,6715330995445109481526),(985,1589806406348177440),(986,767592344306962147308412084274),(988,129207314636939),(999,986404329891389578),(1012,15704998003),(1035,23879015370781403396653070),(1083,1072087206259336866963938205728),(1091,133605361385670),(1092,3529530503612676326612567725359118),(1093,8929061901822569136274),(1095,34155991763778153507848224),(1096,12322933991431280402446),(1097,12322934001327489499206),(1099,8671005662968401838230),(1100,1026942225639678146),(1101,299615645646426784365235789894),(1103,3088695),(1104,14631256171),(1105,981870487184056384),(1106,3383655),(1107,3449209),(1108,11142342353119804121105),(1109,8966144560946687983763),(1110,1062978719374221482),(1111,126451421356128),(1112,3383583),(1113,2629919),(1114,1089973926376087722),(1115,1058466873409683663),(1116,7674777888649368551568),(1117,8966153550553756844182),(1118,126454038577241),(1119,69518842983037269615321177),(1120,120410617389210),(1121,102816619552880),(1122,1040456873416392902),(1123,10201464921),(1124,783720354011021455),(1125,103366643605651),(1126,19647110820264355939172366),(1128,299615645461891771489036132384),(1129,1089991518897528946),(1130,3088753),(1131,851278747542053002),(1132,837722313356206107),(1133,113813011087441),(1134,36574286196931022469922886),(1135,1094503917638443206),(1136,14631256176),(1137,1026940025743884441),(1138,3383599),(1140,1697910392007360544),(1141,299615645461932312132019552281),(1144,133605428519114),(1145,13872496542763753201752),(1146,71032804604059206840533146),(1147,1103512213384478890),(1148,463043376061025054576750100511),(1150,14631256184),(1151,119859250970654),(1153,126458468450406),(1154,1035907085978312785),(1155,711647912471961630),(1156,986391135013560462),(1157,33853022344527157685223464),(1158,133605830647955),(1159,3481959),(1160,1040456872140914830),(1161,8412692695292820635790),(1162,1441253589946597408),(1165,1058448728514674830),(1166,11142297321521979711530),(1167,1445681871819456526),(1171,1094478076094898346),(1172,11806425149669892284448),(1173,981870488190722141),(1175,85769423659067),(1177,1094478076094701715),(1179,10604380193),(1181,1020099166546597742856454406176),(1182,1094481374629748874),(1183,279794095989347741577211330592),(1184,100615985512590),(1185,11437526296992653131814),(1186,13577348635934796931113),(1187,15705350362),(1188,87421510402081),(1189,711649014735183905),(1190,14508844018487257410519054),(1191,10551974489564368805902),(1195,14508844000472858901004302),(1196,1040455771757142191),(1197,19647258394216945615552526),(1199,100953275647418391828496463),(1201,1094503917571096746),(1202,927841585306673206),(1203,3514721),(1204,792351447766887042228163149856),(1207,3579078221848289452046),(1208,86322065391674),(1209,87421711761561),(1210,127007553347786),(1215,14765744323),(1216,3383607),(1218,36574286084320138514333728),(1219,36572404367797585294180384),(1220,19647073926779507122053142),(1221,1292563332980850710),(1222,195611453197918226425913270294),(1223,2547999),(1225,1040432131183337622),(1226,1026942225773822146),(1227,12214599737),(1228,932341340804694166),(1231,932341340804628618),(1233,16309330098),(1234,3023159),(1235,103366643826827),(1236,1094477526070452363),(1239,986391133402873998),(1242,716152614697943104),(1243,100615381467274),(1244,102815008776282),(1246,842269348257251467),(1247,1597590),(1248,1058466323519627465),(1249,1062978718233223343),(1250,1094504467595583658),(1251,19647258394225192422604814),(1252,120407261962387),(1253,716157562165067866),(1254,3383631),(1256,114363102470286),(1257,2744607),(1258,15705260218),(1259,8670965121224363294874),(1261,1044962120432017583),(1262,1040432130981970062),(1263,133605830877331),(1266,15503745190),(1267,19647110820264355939139598),(1268,119859251167286),(1269,932353985255563403),(1270,1094495116645810315),(1271,842269899086766219),(1273,1058442130840871051),(1275,3481969),(1276,1058448728715944075),(1278,8966176072400452870315),(1279,11806735945873540644896),(1280,8486484158686758821927),(1282,103366643761203),(1283,767579650770084912868771586086),(1284,8080606234080112173199),(1287,16624574905800796888285198),(1289,129206173147179),(1290,13872496542212319518776),(1291,13872496542762679066649),(1293,19647258394225192691040270),(1294,571996609764109550677930729494),(1295,1441255788969918496),(1296,83567246254135),(1298,990912328639144095),(1299,1062978719844098255),(1300,87421509361679),(1301,13208332681418425950255),(1302,14698438810),(1303,129207784136843),(1304,129207784399021),(1305,1058466322848465038),(1306,129207784038539),(1308,111225640025575111036100625),(1309,13872496541113814548536),(1310,1058448728581857422),(1312,8412701701392228221122),(1313,120410080764051),(1315,279794095952431733781381193750),(1316,19647258430258388293386262),(1317,120960977428627),(1318,1094477525197996179),(1321,8634058125577939419334),(1322,1693481561116835896),(1324,79169199677487),(1325,10201014327),(1326,118761148981398),(1327,133605361270938),(1328,3449191),(1329,127007486197902),(1330,114363102093451),(1331,1026942225169875094),(1332,1026942225169916054),(1333,14094508182),(1334,120410617782426),(1335,120407194755214),(1339,1693488158186733624),(1341,1094495670428213395),(1342,113812541137055),(1343,1035928531555958934),(1344,129207784661197),(1345,720663361889640587),(1346,1042418959786412277015595376678),(1347,1094477526070509718),(1348,1094477526070542490),(1350,1099011914909311159),(1351,133605361385622),(1352,129207314784410),(1353,1914091971287842864),(1354,127008090243279),(1355,1058466322915647686),(1356,19647110851799450076315670),(1357,6715263390866586460175),(1358,63173938059685388611739663),(1362,1094495119531794579),(1363,1094498968359362743),(1364,127007620407462),(1366,16926990841650492131688462),(1367,128657491673142),(1368,986391685037965471),(1370,279803768576604364068803043350),(1371,29319698112917294823981070),(1372,10551803340134145040406),(1374,127007687565462),(1375,1094490172064940138),(1377,129207784562893),(1378,87421443252366),(1379,873798943695323274),(1380,113810125037713),(1381,990912328303599755),(1382,29319698112943136233275424),(1384,127007485812883),(1385,102815746965565),(1386,29319698112917294823981078),(1387,13577312604388730871887),(1388,71032804635587153480974530),(1390,8929070911221921120426),(1392,12987052816778052313120),(1395,36573843362462369485094944),(1396,1040450275071508618),(1397,34154552733070276633559054),(1399,8744783628215627874498),(1401,34156139369260888915304480),(1403,111225344855148633803726895),(1404,14094090329),(1405,1585386372356341792),(1406,13208413754460270772294),(1408,990912328102273183),(1410,1058466873409683661),(1411,123615100291544634567647238),(1412,1508759207657734176),(1414,873801143792525458),(1416,986403780672577675),(1418,13577312604388730609711),(1421,1058466873409683595),(1423,100065759207481),(1424,936862535235281035),(1429,8080547705979137163423),(1430,986403780672577695),(1432,15200626076826045120544),(1433,1094498968963309715),(1435,100957333674368742474727496),(1437,1026942224498704541),(1438,2744641),(1439,96217938993297),(1440,10551785325185745502233),(1441,130306826453197),(1442,1094504467595583690),(1443,127008090169494),(1444,1094478076094660755),(1445,16309305557),(1447,133605830860978),(1448,133605830877365),(1450,8707921672962785788108),(1452,102816485294234),(1453,8523422704279586660546),(1454,1094503916765421707),(1456,1058466873409265803),(1457,1058466873409495179),(1458,8929287102147990094003),(1459,127006613323914),(1460,127008761258150),(1462,11437508310082001494038),(1465,14094483479),(1466,14093443095),(1469,16241868896),(1472,8929066404872709161106),(1473,8670987639222433071242),(1475,1103511116020621519),(1477,819754099772031030),(1480,120409073991837),(1481,873801142785794205),(1483,123616834470152191827386402),(1484,1058449279075868826),(1485,8634062628074497925258),(1486,8412710712440176369806),(1487,986375739837407374),(1488,932356186829086859),(1489,1035927981598785678),(1490,8671005642625087815819),(1491,120960977551507),(1492,1044962122311000233),(1493,12214255646),(1494,73450766964291902237212876),(1495,71032730812578761746538634),(1497,73450582456301174027010102),(1498,1040428282691272873),(1499,103366643761299),(1500,7674777879852000403510),(1501,10551947455322220896270),(1502,7600896314764337471503),(1503,8412701701392093954202),(1504,8523422703179470684310),(1506,106664641618058),(1507,68916852324294334302339214),(1508,8966135548799832473746),(1510,126457931743382),(1511,133605831172274),(1512,71946493676246668789299004826024402958),(1513,8929066404873044705419),(1514,1040432681274695830),(1515,873794544776364170),(1516,981872140075745370),(1519,52780920610863),(1520,102815075917971),(1521,1040450824424702118),(1522,87421308977176),(1523,127008761307302),(1525,13893132430),(1526,8523422699330777702594),(1527,1040455772629549230),(1528,1058470171944542378),(1531,11031603344631304355874),(1532,279794095952418218034696757270),(1533,995409330659524750),(1534,127008090218646),(1535,127558852665510),(1538,120410080534685),(1539,1035927976296177703),(1541,87421510402063),(1542,8043496572600890507354),(1543,129207784546474),(1544,13577312602188029493265),(1546,134156727894235),(1547,837756402579406875),(1549,12322934001327489499150),(1551,927828388952268815),(1552,1089970077414260850),(1553,1058466322848464911),(1554,986391134678106271),(1555,100615448510576),(1558,116561924391024),(1559,5829855740962542395422),(1560,98967590600768),(1562,788217355763310656),(1563,36574286124867380446691360),(1564,102815008776256),(1565,1094503917571063974),(1566,1094503917638443174),(1568,14496784531),(1569,101716571013289),(1572,133603750527158),(1573,11806208974138932191257),(1575,842269349196808334),(1576,581900130410798836606309752970),(1577,601707774764319385980985639051),(1579,87421577068602),(1582,981868288160776281),(1583,981886983817895994),(1584,87971601817747),(1585,1094501167113879699),(1586,788217355763310608),(1587,100615985447050),(1588,824246152782291087),(1589,986391685037899935),(1591,7158183480144327598234),(1595,1058470170803527855),(1599,7969939295830436675730),(1601,65289410557456870878118033),(1602,129758144512139),(1604,1058466322848489614),(1606,66499000698567076326113426),(1608,15638143161),(1610,71032915316044996990574763),(1612,71032804604059206437519502),(1613,1040455772025569327),(1616,96768768655499),(1618,12215058489),(1620,1040445324852838539),(1622,7600878300365559554063),(1624,702614872478982169),(1625,10551803340134145040398),(1627,73448995838140904985714752),(1629,127008760987814),(1630,14508844018487257410486286),(1633,1058472370967634059),(1635,8707921672960638042284),(1636,1089997561312190569),(1638,98967590600824),(1639,8634098664021563957402),(1640,13087727775),(1641,824254949747802251),(1645,927828395059970191),(1647,124806650757288),(1648,8412557571359201657000),(1649,1026919682631073959),(1651,13872496542763753201720),(1652,8670843516337842946223),(1653,123615100178952994481725446),(1655,1058466323049701515),(1657,102816686727315),(1658,153824247165813226898073070772647151149090),(1661,11806425149670160793647),(1662,711647909250457630),(1665,1040432681274720431),(1668,66195846802871445708161179),(1669,8375664084311025746090),(1670,102816485359770),(1671,133605361016971),(1674,846779546028318867),(1675,1026919682631098536),(1677,8486430115490425069607),(1679,1769667),(1681,981870490472759389),(1682,873792346222944394),(1683,8486186877128538316823),(1684,69518842685763405895426071),(1685,824246703410618513),(1686,819741997962543137),(1687,1035926881885814886),(1689,1035927977906790439),(1690,1094500068474699926),(1692,23878056036510077672480790),(1693,2398328957001978265617),(1694,9664077871),(1696,1058466321506099357),(1698,2373324208112046637570627813646370),(1699,128653464518689),(1701,411078048925822023393198867443441444667426),(1703,12987485162342346924063),(1704,1094495670428459155),(1705,788217906391629969),(1706,1058442681200550027),(1707,1058470169058599051),(1708,932341891634380939),(1709,1058459723698135179),(1710,1058466873409659027),(1711,12323339334091253866510),(1712,87421711687819),(1713,1058470170803527819),(1714,129206509478058),(1715,10588940058399664103456),(1716,122406174417886809864421391),(1717,15237276345301798739990),(1720,129206173704365),(1724,8929061902373466005673),(1725,101167352037399),(1727,4766930814040091064588401508540555),(1728,819740898450939932),(1729,1040451924338589843),(1730,5313130711024602046502),(1731,73450877491616362158833802),(1733,1589801458478759958),(1734,127558851551271),(1735,10551893420373096783894),(1739,2398346975798534291481),(1740,15369650290),(1741,1072111387911702669827462397966),(1747,130305953980587),(1748,1062978719373934731),(1749,873799495061749898),(1752,91281500151093737711550502),(1753,34155991763780352463994912),(1756,981870488190181403),(1757,981897974974726225),(1758,279803768724178326555694850080),(1759,87421308977216),(1760,15938405764483546472462),(1762,123314123386407213708361757),(1763,1950076232918056974),(1764,511822898926746058105587992600947309428764),(1766,12987449133545864831007),(1769,1058448728514699406),(1770,63169953157563434016129046),(1772,8117346603139205382289),(1774,986401580642426958),(1776,66498483964537087903039633),(1777,8117382631936224346265),(1778,102815008792729),(1779,106392187177829944342790176),(1781,16926990787607296603275286),(1782,1058448728111824942),(1783,15705260144),(1786,927841584031473721),(1787,6715425585332478287929),(1789,98967590600816),(1790,85222285721664),(1792,65288783422209257534333078),(1793,1396214294466838550),(1796,12483190848),(1797,927828391167139870),(1798,1026919682966642856),(1801,128656686399566),(1804,15704998008),(1805,128655343992862),(1806,12483190896),(1807,15705260152),(1811,792340264944765192415425789984),(1813,1058466322579792018),(1814,83570400698401),(1815,986404329354248250),(1818,711652310518341665),(1819,119859250921496),(1823,837753100084912186),(1825,1035894442332856384),(1826,15704998000),(1827,12987435652984156684320),(1828,91281943089141334170525734),(1830,981886985429156008),(1832,85769423691809),(1833,1094501716937040022),(1834,119310770569368),(1835,124806851911818),(1836,127007486197841),(1837,279803768576604378913216659487),(1838,119860593377358),(1839,299615645461932318730632953888),(1840,116562326651030),(1841,8523422702080093708430),(1842,4706083593994918287299230551261320),(1844,8670992132375961755799),(1848,1040455771018895529),(1849,8670987639222969712778),(1853,1058460275534192779),(1855,1099011915513651410),(1862,102264246001680),(1864,102264782872600),(1865,2398324453952576544793),(1867,119859250855952),(1868,34155991687204313848209440),(1869,716158662213771360),(1870,10551803339584254976022),(1872,873801144329461898),(1873,1040455771018879144),(1874,1040432681274704047),(1876,12483231859),(1877,792352656692724705340707766304),(1878,15704997984),(1879,113261912113209),(1881,1884256),(1882,13208765039629923311714),(1884,1058466323049865370),(1888,120411020255379),(1889,299615645461891771488432029721),(1890,569498362639491115160361623584),(1891,279798327561762288056119066655),(1893,100953829121806994521063503),(1894,8486322025807343861928),(1895,1089987120515678387),(1896,12987016787981905428497),(1898,1035930730914758803),(1899,12987016787981637378080),(1900,842260551761551505),(1901,1058466322714157231),(1903,788217356233130129),(1904,936862535235395729),(1905,8929174493463661822102),(1906,8296213649545309759541139105619982),(1908,86444911428887246354432014),(1909,108207346902780901425987648),(1910,113647513365766309310562358),(1911,463043377573595008880301309966),(1914,1094468727024214080),(1916,7158183480145871061130),(1918,15436537968),(1920,102814874558576),(1923,842273747645841520),(1925,19647258430245742634549270),(1926,981886980864598043),(1928,11142342363015744405542),(1931,120410080764061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577467 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20f41708d251d95 0x11c46648af90e2a 0x261450b8397170e 0x229c2c385930bae) (w 0x190c2ac85c10626 0xdcc3c4836b0fa6 0x20a40ba80891af2 0xac0ea81d70032)) (q (w 0x201442d893b139a 0x216c2208881110a 0x1bb410c82811102 0xefc19680190536) (w 0x2fe01680bf0502 0x64016833300b9 0x308202ec34f021a 0x54e00c82990536))) (q (q (w 0x22120bac2d91325 0x520edc7150942 0x41ed42539d4a 0x192c32e83a3166e) (w 0x13443008629006a 0x13c42778ae10932 0x191c4e689f712ce 0x621b863f0c8a)) (q (w 0xc2418982530fa5 0xd60bc80190dbe 0x2972129cd830cf9 0x13ec540848d08da) (w 0xfa4414886d04a6 0x640168d5b0056 0x94c25b867c84a7 0x64016802b1ab6)))) (q (q (q (w 0x221401a8001107a 0x209c3f680890e76 0xb429f817910d6 0xd6402802b0956) (w 0xb40908ecf1d71 0x7e466142538056 0x14e405c8ecf0cfa 0xb6c129883d086e)) (q (w 0x342402d827705a2 0xd46748a3d0472 0xb401581791052 0x220201ac8810032) (w 0xd7c0a942d9886e 0x75c1514153806a 0x357c4e142e184ba 0x1e240128559139a))) (q (q (w 0x30846e9880500b6 0xb40bc801905c2 0x54c12e834f0502 0x96440803505b2) (w 0x234c16882db04a5 0xb40158025107a 0xb400c828b0032 0xdcc40240258056)) (q (w 0xd4140817902a7 0x76c073895e8517 0x27344b384f1092e 0x174145863f0c8e) (w 0x17616c8179021a 0x21ac41380011101 0x12ac016853f02f2 0x2214044873b0056))))) (q (q (q (q (w 0xcc405f41db804a 0xd40bc805d0516 0x1760ed80250fda 0x44c05f833102a5) (w 0x5e40ed805d0ebe 0x1cec3f680350502 0x54a02ec0250112 0x13ec1ea88b10c7e)) (q (w 0x2fc11183310aae 0xd414081790226 0x94044873b0fda 0x20f4015802d07d2) (w 0x4f4349402580ba 0x943af80831932 0xb4015805d107a 0x216c00c882910da))) (q (q (w 0x9612e8d0a8033 0xd1201acc39036d 0x7e413b8d03004a 0x8643078ce0804b) (w 0x7e43f982770ffa 0x274c765405d8472 0x1b6c0c4843b0da2 0x2e640398d7f06ca)) (q (w 0x2f5406884091b56 0x30d43fa874900ba 0x1ff43f982b90cda 0x8e440181f91236) (w 0x2bc517877080bb 0x1744c982d1004a 0x1046fe405d8472 0x9dc6b882a2817f)))) (q (q (q (w 0x1cc6818c4303f2 0x9ca0a9c9dd008a 0x1dc20bccc110a4e 0x54e4c980ef02a6) (w 0x1fcc0a9823b0179 0x87c116415383f2 0x6de0fc8ea504ee 0x3834618825f1389)) (q (w 0x30f415881b70436 0xbe40a981f90ffa 0xb402ec7a100ba 0x20433f877082a7) (w 0x6de0a9805d0f42 0x1e840fc8ca10ee1 0x974493803a83b7 0x17413882190546))) (q (q (w 0x119c0ed87a102a6 0x1e840fc8153196e 0x24dc36841db836e 0x1d2476586670c06) (w 0x34440187f50876 0x76c752827117aa 0x6dc0fc8153196e 0x1fda10fc7a10db6)) (q (w 0x24dc36583d914be 0x11410f8c310ff2 0x36ac15880d1017e 0x200c0ed8d0317aa) (w 0x1fd465b874908ce 0x1e840fc87f3036e 0x3bd45e240bf82a6 0xa8c20182191a06)))))) (q (q (q (q (q (w 0x54c02e88010fe6 0x2fc13e89dd04aa 0x1fd205fc7a103f2 0x276c3a483ab00be) (w 0x9f4201821b01e2 0x1d220dbc1f900b6 0x32a407887f500be 0x30c41588993017a)) (q (w 0x277413e8255036e 0x1fcc36d80bf00b6 0x2fe0a987a103f2 0x395c0398ef513b9) (w 0x98c4c9805d1002 0x54c1588d0303f2 0x1e8414c829b1862 0x139c3b8405d817e))) (q (q (w 0x54c02e82771942 0x1763f987a103f2 0x380a05fc3ab0dc5 0x9b430f834d0baa) (w 0xfac1f6801e82a7 0x76e61d8018836f 0x87e26484cb0c51 0x8b66b08c610ded)) (q (w 0xf841cd83a51dc1 0x38d4116875a84ab 0x8b60c286b70e12 0x1f0a12fcbcf0031) (w 0x62138c6d700be 0x9945f742738b0a 0xa8e1e080188517 0x15442a983d30a99)))) (q (q (q (w 0xb662c080188563 0xeac35180491741 0x169455f42db95a2 0x2d405b884f0056) (w 0x31dc43f42e18282 0xf400c84fb0b3e 0x1a8c20a804902be 0x94c1a642db85b6)) (q (w 0x1a8c1708a4d03ae 0x2af476642f98c56 0x2f1405c8ccd04ba 0x2edc1a68b590572) (w 0xbe4416800b05c2 0x9746ac81d085c3 0x20b45ac8349199a 0xb6a17cc2e105f2))) (q (q (w 0x333216dc2f905c2 0x20b42018bd50c1e 0x27dc331817885c3 0xb8406881710bfe) (w 0x16c15788830876 0x1cc37781930502 0x99402e807d0ec2 0x270c52f8e1e82f3)) (q (w 0x64c21d87890ab2 0xa0437788071106 0x9fc13b8073008a 0xd241a782db107e) (w 0x21c45ac845d0ec2 0x15f40a58e1e855f 0x52e16d80d1179a 0x52a170c98b0da1))))) (q (q (q (q (w 0x20fc0c982e114be 0x11743b0834d054a 0x78c3ea887116b2 0x27bc377827b008a) (w 0xabc54481ff0422 0x33320a5c80705b6 0x52c49e419386c6 0x2f320a5c82d069a)) (q (w 0x2e44168bc505b6 0x52c015427b8d46 0xabc1f3802c855f 0xd340a584fb04f6) (w 0x2d640c983488297 0x374c6278ccc8327 0x64a13dc23916b2 0x14e442e41938472))) (q (q (w 0x2f1476789490056 0xd3441680870456 0x30f413d805b16b2 0x220c21d81f50436) (w 0x52c5da829b0dde 0x8e416d883f0326 0x8ac0bc8bd28457 0x2ed40fa821b187a)) (q (w 0x52c1a6827b0326 0x5e611c82db107e 0x5e402080b50d45 0x504156802a8327) (w 0xd1402086a3016e 0x5e60bc82390326 0xa0c9cb490059 0x5e41128193067a)))) (q (q (q (w 0x30920c9c07d0d46 0x64c70f83f30172 0x1a8c0bc8083044a 0x24f4016419380fa) (w 0x2e6a0fac00b0006 0x8ae0bc800b0282 0x2c4213dc0730d45 0xb422a8087008a)) (q (w 0x64c115827b02f2 0x21c0bc8e1e810f 0x64e5268018810f 0x1a8a115cc630031) (w 0x5e4043808103ea 0x8b437f4087905a 0x6fc0dd8a0e82f3 0x3bac40141bf837a))) (q (q (w 0x9ee4e28018845b 0xab63a6806f1015 0x62157cc2f0ec1 0xad400c42db88aa) (w 0xade15b8018856b 0x62170c5910031 0x160c00c42f98afe 0xcee27b80188663)) (q (w 0x13f21b5c93d0031 0x15e400c43a38ade 0xf062be8018877f 0xb0a1eac5770031) (w 0x163c00c42c38ade 0x15e02b801887b3 0x621edc44f0031 0x116400c43fd88b6))))))) (q (q (q (q (q (q (w 0xaee15d8018889f 0x6215fc2bf0031 0x297c00c44559266 0x116e2b784fa88b3) (w 0x62238caa70031 0x2a1c00c448d93fa 0x134e55f801889a3 0x62273cb4b0031)) (q (w 0x32400c44f791be 0x13ee3cb80188193 0x6227ecb450031 0x1d9400c451f910e) (w 0x14f655280188a63 0x6227cc4f90031 0x29ec00c45438df2 0xb7e16f80188a9b))) (q (q (w 0x2f4a2afc56f1115 0x2ecc00c45778ade 0x15f65a480188af3 0x622bfcc150031) (w 0x249c00c4581951a 0x161634c80188b07 0x622c7cb4f0031 0x343c00c45919792)) (q (w 0x171654780188b27 0x621e2c3c50031 0x152400c45e99a6a 0x5fe0bf80188a93) (w 0x622fbcb510031 0x354400c460d92c6 0x85e2b782168c1f 0x62315ce530031)))) (q (q (q (w 0x27b400c46399cfe 0x192e2b78b7a8c83 0x6232ec9df0031 0x194c00c465f9666) (w 0x19a62b78ee28ca7 0x621e4c56f0791 0x102c00c466b98a6 0x19f645580188817)) (q (w 0x62162c56f0589 0x243400c46939352 0x19e03380188d2f 0x6234cc8f10031) (w 0x2eb400c45418a82 0x1ade54280188d5b 0x62364cc490031 0x2a2400c46d79b0e))) (q (q (w 0x1b8e2b78adc8dbf 0x2d92237c46f0031 0x30f400c46ed8ade 0x11962b784648de3) (w 0x55a01ec03d0031 0xfd400c41578ade 0x7c60f8801887eb 0x2e02173c2e70031)) (q (w 0x25400c46f78ade 0xae2b7802a812b 0x62016c56f0059 0x268c00c41ef83de) (w 0x1c1e2b788b48df3 0x6217ec2fd0031 0x17ec00c44eb89d6 0x6d62b781b48bf7))))) (q (q (q (q (w 0x62044c56f0111 0x19fc00c471596ba 0xf961f280188cff 0x81238dc8bb0031) (w 0x15bc0b442058ade 0x6960d2801882d3 0x620f9c1f30031 0xa7c00c457b8af6)) (q (w 0x5360a68018853f 0x6217bc2f70031 0x1fc00c447f88fe 0x56e0ad801880ff) (w 0x62130c2610031 0x103400c41b38366 0x11ce2398018881b 0x3b3a2f1c5e30031))) (q (q (w 0x15bc191471f8ade 0x46608c80188647 0x620cdc19b0031 0x15bc129401980da) (w 0x27a418988fc80db 0x15be124891c84a7 0xd22394c92f0fd5 0x15c2396c57d161a)) (q (w 0x72409f899f175e 0xfca2b8c1370276 0x1bdc23943f385b6 0x292a398c2390e6e) (w 0xb9406747338b6e 0x2ec07f847902b2 0xafc2be844f091e 0x1da205dc0ed17c2)))) (q (q (q (w 0x139401140cf98ce 0x15c4067801303ea 0x2e64399802a819f 0x15c400981f508e6) (w 0x7c01683f281ff 0xba407f899f0e62 0x6e2067c571019e 0x26f400782db1b32)) (q (w 0x15c40678cd30aee 0x7c2bd8ba281ff 0x1f411b857701fe 0x33e2b880cf19a6) (w 0x3fe14d82990019 0x56609c84571781 0x15aa03ec07d1749 0x6e63ae8753120e))) (q (q (w 0xb962b585350ad1 0x2b3221fc43f19e9 0x36f42f24479886e 0x1f0c3e087bd194a) (w 0x265425389c10fa2 0x19e4015802d0c92 0x1f1c24b84c709da 0x2eaa272c7c10f96)) (q (w 0x1f1c2728535831a 0x3b6c01644e58e42 0x1f043e588e30056 0x11b400087c28ae3) (w 0x3b6c75587d10f8e 0xac01685a10b3e 0x1f043e587bf0f92 0x33c3a2818b0faa)))))) (q (q (q (q (q (w 0x1ef42b88b1f0e42 0x15de2ae88ac8ae3 0x27fc6a588e30446 0xa34494835706b2) (w 0x176c3e887bd0f56 0x19e4015802d0c92 0x1f2c3b387c909da 0x93c39084970f82)) (q (w 0x1da22bec50f0ae2 0x1f14525802d16c6 0x1394390857d099a 0x13963e387210a6a) (w 0x238c37d8ec30fa1 0x1f5424b87c10f96 0x2b6401645358f7a 0x14a444784370f86))) (q (q (w 0xe4c1cb87d1051a 0x1f1c3de81a10a6a 0x1f5427287cd08b6 0x1f043e58571049e) (w 0xe5e0da8721092e 0x1a52272c3931ca9 0x15b42b583590a5e 0x34b43de452f86e6)) (q (w 0x2d419845358046 0x6a474b4571816e 0x1f822bec6bb0f02 0x17963eb87230342) (w 0x1cc6007894b1025 0x1a6a2e9c0130ba5 0x7ea0c6c785031a 0x2f8a34dc00f17da)))) (q (q (q (w 0x137401547338786 0x6660d381988e77 0x5e40cc8cb10ff1 0x98239dc73b0333) (w 0x10c02286f70c1a 0x1d463b880351872 0x2f341e0817304c1 0x54c068834d0dee)) (q (w 0x1ef43a887ff03d6 0x1b6c69e843b006a 0x30e403880450086 0x26d43d084150ee2) (w 0x1fe20a9c05b186a 0x15fa130c4c7079a 0x2bf447984f30b0e 0x147c356839d0f9a))) (q (q (w 0x329477643cd8f96 0x1f441e6847f11c6 0x1f043e584d509b2 0x19c4453866f114a) (w 0x1f5429a84c709da 0x1a5c05885e8879b 0x15e216fc2df04be 0x10ee3e582df0286)) (q (w 0xafc3b485930335 0x10ec3e582df04be 0x32b4121879c8337 0x1f0c04a881700b6) (w 0x11dc1cd83dd07c6 0x1714198839d0786 0x2bc05a8745092a 0x1243b4860f0272))))) (q (q (q (q (w 0x1a6425f83d3021a 0xb6c3e587c10a6a 0x1f043e58995012b 0xb8c01180f28787) (w 0x129c24b87c7079a 0x2541e1839314ce 0x1c821e6c7cb05b6 0x3a745d543dd89ba)) (q (w 0x19e430184dd0e42 0x125c3e187c71dae 0x34425386fb0a6a 0x2541e1839314ce) (w 0xf343dd87cb05b6 0x3b477443c38fa2 0xfac2f481c901a2 0x19e4301819b0972))) (q (q (w 0x14d43e587c709da 0xf0c04a84c7092e 0x4e43a243cd80b6 0x434532816f0392) (w 0x2e7402d83cd08b2 0x19e430188990336 0x1f043e587c709da 0x25426384970a6a)) (q (w 0xe243a243c38786 0x1da45dc813d085a 0x1f1c75c84b7021a 0xb6c29a8a950d82) (w 0x34404a84c70336 0x1f1a1e6c3c30b8a 0x2ae4458866f1bce 0x1c543dd87450e42)))) (q (q (q (w 0x2bc3b48cef027a 0x34404a84c70a6a 0xf0c1e687c30b8a 0x174424d443b85b6) (w 0x13b4217806b00ca 0x198c3378417083a 0xf72217c5ff1162 0x1e7423987bb1572)) (q (w 0x1d9c3e4842f1b1e 0x25426385350f7e 0x147c3e180d1073a 0x1bec04f83d3079a) (w 0x724076874501c6 0x10ec22c83ef0336 0x1f1c1e185c50f82 0x66c5ad86c0813f))) (q (q (w 0x2543e583c30a3e 0xaa04ac09f0f82 0xd6a04fc02d08da 0x1eb4128820f059e) (w 0x10dc57b89290f56 0x19cc4fb86790c92 0x1f443ce87bd1dae 0xac04f87c31a82)) (q (w 0x125c0da85a3005a 0x1f0429a87670f92 0x1f1c1cb81490f96 0xac09a86508337) (w 0xe5c3e581b5005a 0x1dc20cdc19b0726 0x24545ea420f8dea 0x1fd41308802859f)))))))) (q (q (q (q (q (q (q (w 0xd6e189837084c3 0xe5e09c813d0ed9 0x16021e1c0cf049d 0x101c283850d0056) (w 0xf761248228879b 0x10be2858507144d 0x10ee283850d0afd 0x16c03789090ead)) (q (w 0x1b1c127828d0562 0x764618850b0a0e 0x20d421b81dd03be 0x282158c853085e) (w 0x10be294891d0bb6 0x154c4388df70446 0x1f2c2848d2f03d6 0x93c146843b0562))) (q (q (w 0x30c428585070d8e 0x21a40ee81df03b2 0xac4102857e8563 0x1932102c50d0a0e) (w 0xcf41a1818518de 0x7ac4388553130e 0xa941278d2f051a 0x1be436387cb0a12)) (q (w 0x8140158407079a 0x30c440c850b0a0e 0x21a40ee81df03b2 0x7643c6894683b3) (w 0x1e120ecc50d0a0e 0x24dc03a81dd9296 0xa429d83d083bf 0x156c07981cf0736)))) (q (q (q (w 0xe141f080bf1642 0x122424281210166 0x399205fc1d907b6 0x155c607853b083e) (w 0x7640e281cf0392 0x17fc549847a840b 0x16c0ef817112ae 0x7ac294862483bf)) (q (w 0x1d143ac875d0ec2 0x156469e805b03be 0x108c2aa824f085a 0x8141f680810086) (w 0x7ea0efc3db070a 0x15520fdc4530676 0x23241f683cb15de 0x8160ec80851172))) (q (q (w 0x2f142a985ad05b1 0xe1404081c50392 0x8140ef42b18166 0xf6c05980d10562) (w 0x121424481fb017e 0xb6205fc3850242 0xfb40e48bc500ae 0x2cc1c280bf0856)) (q (w 0x2fe015853f0912 0x27dc0b88cfd0371 0x13bc33c86730c06 0x78c26e81891112) (w 0x155455484c70ab2 0x16422d824f0982 0x144421080410086 0x10b4519805b07d2))))) (q (q (q (q (w 0x155a021c1d9152e 0x10c02cc1c50392 0x11341f48a9707c2 0xe1406880bf05b6) (w 0x10e0ec84890166 0x7c021802d05b5 0x16c21540438086 0x62624489ea817f)) (q (w 0x2fe20dcc0f10085 0x1da433d824f03d6 0x36fc5748be5133e 0x2cc1c280d10d1e) (w 0x6e624280430372 0x6e402182a1036e 0x1e14366834c836f 0xe140e28bc5047e))) (q (q (w 0x2ce02180b3036e 0x2cc0db81850311 0x129448940438086 0x122a059c1d9090e) (w 0x7641cd41898086 0x6e60ec88e2836f 0x26520efc1d914d1 0x76446241fb83b2)) (q (w 0x460ec8010840b 0x2262006c1d90019 0x76426b423f83b2 0xac60ec8b3a8543) (w 0x2f1a1cdc1d91221 0x76410443cb83b2 0xf360ec8a408413 0x2f021e8c1d9177d)))) (q (q (q (w 0x764670440783b2 0x10860ec8a66883f 0x345a21dc1d90bd1 0x764731447783b2) (w 0x126e0ec867c890f 0xe62252c1d911e9 0x764356439983b2 0x2760ec809c896f)) (q (w 0x11720f0c1d903c1 0x764706445d83b2 0xf860ec83e08973 0x2b6226bc1d90a21) (w 0x764671450783b2 0x7be0ec81ee8a13 0x3262084c1d90211 0x76423f450b83b2))) (q (q (w 0x10f60ec843c88ff 0x19aa236c1d908d9 0x76407f450d83b2 0x5660ec815881ff) (w 0x1a6a288c1d90ba5 0x76412a453583b2 0xb7e0ec82de84ab 0x3ea04fc1d9013d)) (q (w 0x7661fd80f90f0e 0x10e54a804317f9 0x16f419843fb892e 0x15e62d4880c8a77) (w 0x3441c4458185be 0x149c53b41df83be 0x17460cb88108b5b 0x6141a78b2b0e96)))))) (q (q (q (q (q (w 0xa341bb892906de 0x20222e9c8230fe2 0xdec1bc88930c56 0xbbc06888111046) (w 0x17a61528981139a 0xc4c2f4863f0ba5 0xc016882b0fe2 0x18d44a1882a8ba7)) (q (w 0x206c0f585170d16 0x1fc41bf83790ba6 0x203429f8003054a 0xde451545d38b4a) (w 0x28144a1462586fe 0x193602188088c57 0x224c02d850b1011 0x18fc47289cd04d6))) (q (q (w 0x4fc111818506ea 0xdec1bc8c6b1656 0x3732328c28d06ee 0xfa40218975092e) (w 0x72c31288091036 0x191c4e688a512ce 0x1d2c2e883750c7e 0xde401588110ca2)) (q (w 0xc4c411828d06f6 0x72c32646519056 0x206c4e6837b06f2 0x712326c8a50c4a) (w 0x88c135805b14de 0x19343a58c2513f2 0x15d42cd82a5092e 0xa341be837f06ee)))) (q (q (q (w 0x1aa447283131046 0x3bbc036880886fb 0x5f402d8185083a 0xdec1bc813f0306) (w 0x29545ff406d8056 0x72c3268809092e 0x78c068806d0e96 0xdf42b9894305de)) (q (w 0x229445386251036 0x18fc3218981139a 0xd3c1af836f0056 0xde441583130ca2) (w 0x1fc4411828d06f6 0x1b63d185d3103e 0x281a1afc0d10875 0x18d467d891d069e))) (q (q (w 0x2bf434586490bb6 0xa341bf837903d6 0x16621bec3131046 0x149c16a856911aa) (w 0x78c0f286f10b96 0x7964118773102a 0x1de410882150135 0x23429386dd0de2)) (q (w 0x27dc2b58569085a 0x18ac136863100b6 0xcec411828d05d2 0x206c13d8559030a) (w 0xb2a108c7a306fa 0x175434e82ed128a 0x794108861f11ca 0x9ec11485590c2e))))) (q (q (q (q (w 0x1dcc40a8223048e 0xa341968007000a 0xdf440d83131046 0x161a787a3103e) (w 0x1de438082131c01 0x149c24b80f70de2 0xb642c385990b36 0xbc417680d1054a)) (q (w 0x229c0c2833b05d2 0x13a440840078baa 0x1bc4293856d0b3a 0x229c34e800703c6) (w 0x796411861f11ca 0x42c17780f70e01 0x18e416c8489054a 0x16642ce8587092e))) (q (q (w 0x61419d88a70baa 0x23404d86dc81ef 0x3dc34f856d085a 0x98c29382930436) (w 0x16c0ed86f11976 0x794134826b03c6 0xc4c411828d000a 0x20ac1be881b0676)) (q (w 0x160c2881f0f46 0x98c293829301ed 0x1c0f181db0de2 0xa34002836f0c86) (w 0x206c19d83131046 0x207c3d1882b06fa 0x161c2f482d8800b 0x1e19d882b0b32)))) (q (q (q (w 0xa9413d88f705b1 0x78c78882ed0446 0x229c00385270de2 0x18fc32188e51302) (w 0x206c19d800506ea 0xa34415831306fa 0x174c40f88230fe2 0x2042002c06d0f46)) (q (w 0x1e34486651126 0xb7c19d881b0c4a 0xba41bd83790af2 0x207c3ec88230f46) (w 0x1f642d180050c5e 0x168c3ec406d800a 0x2fba04dc005011b 0x27042a140f78676))) (q (q (w 0x42e16d83e9079a 0x26c40f85a9101a 0x1f6403688090c5e 0xf32002c377000a) (w 0xddc16d83e90a86 0x18f2036c7d90af2 0x1b40af84731882 0x1b600282e906ee)) (q (w 0xba40af83e50c79 0x26e31d86c1000a 0x2dc269406d80da 0x11cc31e836b03b7) (w 0x14174837702be 0x237441541e58a7e 0xde405a83310b0e 0x125c411881b06fe))))))) (q (q (q (q (q (q (w 0x113c75c844f00da 0x7943ec85a9101a 0x95c31e42118136 0x11b410882db1686) (w 0x7943ec85a9101a 0x141bb806d0136 0xac1f48c7680db 0x116c0468005005a)) (q (w 0x1c57e406d80da 0xdec1bc882b000f 0x2024411881b06fe 0x684584406d80da) (w 0x20443938893086e 0xdec1bc84c709ba 0x224c59e873e811b 0x174441588110626))) (q (q (w 0xde4067874b0fe2 0x1f64016882306f6 0x114a04dc0050b46 0x3b6c04d8809013e) (w 0x168c016802b0fb2 0x26e036800506ee 0x28c418a85091975 0x27e19d82390a92)) (q (w 0xcec04f85810fb1 0xf2a0f2c00505d2 0xdac040814307d6 0x389c59e88928103) (w 0x1fc418f88110626 0xdac17e8b0d08ba 0x208c1bb837b06f2 0x204404882b000a)))) (q (q (q (w 0x16944068377000a 0x18ec001874103ea 0xddc04d81e5103e 0x161c0bf400580da) (w 0xcec04f82de80db 0x26e0a1863a8103 0x18f43a58d4f0a61 0x23425f82d70606)) (q (w 0x273433784370fe2 0xde41bd88111126 0xb6c00287bf1046 0x164c1f7860c811b) (w 0x23419d865f0c7a 0x29844158afd1036 0xdec1bc88930cc2 0x204400287bf06fe))) (q (q (w 0x10b40ef408d9046 0x19bc276417f898e 0x5bc29888b1092e 0x1494532805b0c7a) (w 0xc0c3a5819702fe 0x22dc75c84c7021a 0x204400287bf0fe2 0x77e046880905b6)) (q (w 0x18f41f5809b08b1 0x23440481df0cfe 0x1e8a046c0050f7e 0xd940c3850d0bbe) (w 0x3c4173863d0e96 0xdec1bc80e901de 0x26e06880050f7e 0x26c002803d0f7d))))) (q (q (q (q (w 0x150417b81c88137 0xaec18082130d86 0xd8c2a0418789a2 0xf942fb863d0a12) (w 0xaec1808213030e 0x143df809b09a2 0x26c003881a8137 0x20ac1bf837b06f2)) (q (w 0x143df803d1046 0x1c2d487d8800f 0x18f2003c08d101a 0x2b32046c127024a) (w 0xde441584390942 0x6144b9870106f6 0x2340be81ad0dba 0x23600287bf01e2))) (q (q (w 0x1efc04681211011 0x1b72046c811000a 0x29644498437009e 0x1e8c411805b18d2) (w 0x4fc15c80cf1282 0x167c01588090fb2 0xdec1bc81210b46 0x1c3f88773102a)) (q (w 0x23439380050f7e 0xd8c23b404f9022 0x4fc5588c251a1a 0x1c2d1802b0fb2) (w 0x13c18083070426 0x13e00287bf01e2 0x1e8c1f3839f0c79 0xac40487d90bbe)))) (q (q (q (w 0x34409085a3005a 0x1d2c0cb837b06f2 0x143df87f1009e 0x236003845b1022) (w 0x1564411889b1055 0xb41bf83790d8e 0x143df81211012 0x26e00385a30fb2)) (q (w 0x4966cd828d1045 0x1e8c03781cb0cce 0xde409088090136 0x13c3a5819706f6) (w 0x204400287bf0fe2 0x234003881b08b6 0x10c11f8974811b 0xde444988228137))) (q (q (w 0x1a441b9412786f6 0x16c1408649102e 0x49c48d82770cce 0xdec1bc81f90472) (w 0x1fc4027874b032e 0xb409088091022 0x1c2d187d9011a 0x492003c0050f7e)) (q (w 0x177c037866701a2 0x202400387a30396 0x13c3a581970242 0x1fc41bd83791022) (w 0x70a002c0050f7e 0xf9c39b81330282 0xf9c6ee8132800f 0x2361d481b6809f)))))) (q (q (q (q (q (w 0x5ba092c3df036d 0x61e0328127823e 0x2b4a0efc8c30fd5 0xbfc18283730812) (w 0x233445883090c7e 0x9dc02d828102de 0x99402e82391236 0x1e120f2c1f913ca)) (q (w 0x4cc0ef81411836 0x5bc2ff8663009e 0x246c63b805b07a6 0xf9c09085a3000e) (w 0x192a003c02b005a 0x1e22d8007002a 0x3443248091059d 0x2adc56a867900b6))) (q (q (w 0x7e4132805d1dae 0x3a42af404f886e 0x13c24b8e3f1d82 0x7943d781df0c96) (w 0xb4015800703f2 0x14ba003c1210b46 0x127c21b828d099e 0x2243258e1d0e46)) (q (w 0x1f8c3b58ea90b3e 0x27dc31f80050b46 0x2ef40b785ff1162 0x168c0b58e090f5e) (w 0x1e003824f0242 0x229c2ea8b6d0b31 0x63c188898c809f 0x115c077840680bb)))) (q (q (q (w 0x108452540918a42 0x4ce37b80b10e3e 0x63c2d788b31895 0x13b42b98d8a83bf) (w 0x35c0c881e5986e 0xe5c6054211862e 0x16c2d1802b135e 0x13045d38144842b)) (q (w 0x13647178420828b 0x2242d1802b028a 0x8fe25a84208437 0x125457c839d08f1) (w 0x168c70e87af1c5e 0xf4c044831f0c96 0xfa401582150436 0x854016802b0436))) (q (q (w 0x10f4531845a8437 0xac1278bbd07d2 0x95e02d85a3005a 0x1df433b8bd70ac1) (w 0x374c0ff426980b6 0x17ac68d41ff9236 0x8fc52582688527 0xac1c183e307d2)) (q (w 0x9a610d8215005a 0x39ca165c73717ad 0x19dc037877d17d6 0x290c165824f0392) (w 0xac10a821b04d2 0x16210dc05b005a 0x246c2b040599486 0x16c33b81c30efa))))) (q (q (q (q (w 0x292c2db88ca84d3 0xac02c83e904d2 0x1df2134c21b005a 0x1cdc5f587a500de) (w 0xb413480130e9a 0x71437b426980b6 0x3c407689b9145a 0x86c2d0802b04d2)) (q (w 0x192c250821084d3 0x6d43a38e91098e 0x3bc07680e3097e 0x3aa43b68457015e) (w 0x86c13485a30056 0xb42bb802a8423 0x78c0878dea8437 0x172c13c811d0b86))) (q (q (w 0x92c1ab8281052a 0x192c000835b06ea 0x6d43d7818b00d6 0x298c70e8e090a36) (w 0x8ec1f3845b13ba 0x167c2d0874704ae 0x8441f7802f00b6 0x1dac754802d0056)) (q (w 0x168c04487230fc6 0x38fc0f2424b800a 0x1cec0da83170c96 0x25040688e91098e) (w 0x4f410a80e716c2 0xb40158ea90496 0x796108805b0b46 0x8f40a189d716c5)))) (q (q (q (w 0xac10883ef03ca 0x369c02c41e5805a 0xd3c77c8df480b3 0x794111823d1436) (w 0x8460158a2d005a 0x256c0f18d7b0f85 0xd241a789c701a6 0xc240f2828d0422)) (q (w 0x2d640f040d38fea 0x84611c8dd3189e 0x34e3a780d31075 0xac0168a910265) (w 0x1552099cb59069a 0x4cc67985b51c56 0x824184802d0056 0xd241b1834d16b2))) (q (q (w 0x10dc3e785388267 0x8f40158a2d03ca 0x34e01680d30266 0x34c2998cf31b55) (w 0xc240168133047a 0x34e127802b145a 0x34a099ccf307fd 0x8440158a2d0a16)) (q (w 0x10dc61640d3805a 0x1d34519877d097a 0xe141c08391071e 0x32c1274215871a) (w 0x70c6fd891b0ee2 0x71c0e7867703a6 0x50c10a81cf83a2 0xb40f280d30282))))))))) (q (q (q (q (q (q (q (q (w 0x247c1ba40d38056 0x5c4068823e83a3 0x18742ec88d70dda 0x8e411e81e50c46) (w 0xb45488a2d06d2 0x5423d41d38056 0x74c13781e316d2 0x6dc2a7828d0eba)) (q (w 0xac51683691522 0x8e412781e50446 0x73a0e9c0d3005a 0x28b428582611496) (w 0x74c0e8421587a6 0x93c015823d042a 0x79406982230472 0x290c0e740d3805a))) (q (q (w 0xb411e81e501a6 0xac28580590056 0x166412802d047a 0x15742a584e7036d) (w 0x34411581c481a7 0x20943e8853305e2 0x184c137861f0baa 0x73e23d802b0446)) (q (w 0x73c1d283e10845 0x209401584fd1a7a 0x113c0e241cf872a 0x349410ac48f03a7) (w 0x8aa125c3930372 0x95e2278495074a 0x3b43ae81cf1d25 0x1f4423d880304ae)))) (q (q (q (w 0xf9476a854f0a96 0x1c4c14f8239049e 0x8f401588250496 0x92e02e8802839f) (w 0x73e0e7882507fd 0xdc43e883090265 0x2eec458863f06b6 0x93c3ae8613063e)) (q (w 0x1ce440188250472 0x4cc05d81c48267 0x8f41a783650682 0x11540e24269904a) (w 0x212c4418269047a 0x30da13cc8250056 0x10cc485836d0932 0x25bc1ab8359129a))) (q (q (w 0x1ce449581331b72 0xfdc2c3883b0446 0x11dc10183d9036e 0x184c11985c105c2) (w 0x1d740cb8239049e 0x220c134885904f2 0x34c03388031096 0x4ce41281cf0056)) (q (w 0x231c01385cd0389 0x1afa14fc825092e 0x30dc2cd84b11b8e 0x88c0e88d3d053e) (w 0x200c42c81971106 0x7440d2853283a3 0x9e43ae86130266 0x17042c382e108ee))))) (q (q (q (q (w 0x8f4033888304d2 0x212c11c824f0466 0x20940e7802b01a6 0x69602b85c08267) (w 0x123a0e8c3650562 0x125c46383d51a4a 0x161c1ec8c370a0e 0x21644418825047a)) (q (w 0x125c20681c48467 0x2a43624269904a 0x1ed4178820d0506 0x192431a86b706ea) (w 0x30dc27686790ce2 0x2164728823304d2 0x220c29981a5098e 0x21d43e8823d065a))) (q (q (w 0x8e412780f708f6 0x34c0e888030242 0x134a054c53f104a 0x4cc054833d03a6) (w 0xac29f8825039e 0xfa422c40a9847a 0x31622880c481a7 0x8ba099c1ad1a55)) (q (w 0x4c39841a583aa 0x6a43d98ed0839f 0x7460778d828353 0xcec37885ad05b1) (w 0xbc415281e30006 0x74e2ea88a705de 0x2d40e380490799 0xc16d843b14d6)))) (q (q (q (w 0x11fa0eac9bf003e 0xcec4df85c51502 0x6dc23f8b46841b 0x26fc10a422f937e) (w 0x8846488102842b 0x331c10481851752 0xe744708c9508f2 0x1e0472e82b7015a)) (q (w 0xf9432e8273092a 0x125c1e98393089e 0x303c025821509ca 0x8342ae84fd07be) (w 0x75419d84e7045e 0x303c27e804b038a 0x26fc273822f0aba 0xb7a025c1d50676))) (q (q (w 0xe7428a40ad8d82 0x5b20eac4930207 0x3c2a106c2ef131e 0x1c5418e8729182e) (w 0x1d740c788e11106 0x1ee470e418f9006 0x15ec77e42158056 0x34410a818f047a)) (q (w 0x3a43898c2701e2 0xc15d8e4481d3 0x230c53f418f805a 0x63c074804b0576) (w 0x3a4090804b064a 0x8547834221831e 0x8be1108e1d031e 0xc1c0e181410121)))))) (q (q (q (q (q (w 0x387410a88c3045e 0x63c07482210056 0x292a048c8250242 0x3a601581410e22) (w 0x80411c85b10689 0xf94227833b0662 0x24441281c301d2 0x18340ff820081d3)) (q (w 0x1040a180490056 0x244074823d069a 0xd3c02c834a81d3 0x22c389826103be) (w 0x3b4071875d063e 0x8fc12788591076 0xb44460832307a6 0x5045218a4b1522))) (q (q (w 0x2443e88cef0d1e 0x155202cc1e50056 0x2d8c1f7834b0b7e 0x115c347823d0286) (w 0x136a02cc02b00b2 0xd5c1ad408b87c2 0x195c30381c10766 0xa0c11486190c9e)) (q (w 0x18fc136826f050e 0x17fc4588a610c42 0x1e2a0c7cbbb0bfa 0x11ec0c786130116) (w 0x246c306824f10ea 0x1040248739063e 0x1d74401834d1e02 0x212c054802f13f2)))) (q (q (q (w 0x113c1ed82db0d1e 0x1f4441288670f22 0x77e196853f0122 0x63c375808b0c25) (w 0x246c127847b0652 0x3c040208739063e 0x194c1a685331006 0x8f4677875d1096)) (q (w 0x219c3c8802f13f2 0x14fc04887d1104a 0x63e43a81df065a 0x1640ef853f09a5) (w 0x11ec125420181d2 0x1d741688713049e 0x34407680af01c6 0x1a3c100883b0456))) (q (q (w 0x77c139833b031e 0x3a404887d100b2 0x17606b805c80b3 0x108c2458075078d) (w 0x14cc17640758856 0xe7428b868b0c6a 0xf04127847b00ea 0x21d46b2815f09e6)) (q (w 0x71c1f6860d1ac6 0x209402c82a5057e 0x2a404887d10056 0xc7c39f40759bde) (w 0x1d72074c0cf05fa 0x16ec1e981010396 0x13cc17c8b551ac6 0x3a4127847b0a2e))))) (q (q (q (q (w 0x2604331890f0c7e 0x2f3406882ef0c62 0xa9441d80910fa2 0x16415f8825038e) (w 0x21d46f7802b00ea 0x60c30940e99006 0x1ed43188663083a 0x358c0ff83d3049e)) (q (w 0xf042448a35145e 0x244401853301d2 0x20940e382a51076 0xe746f78059057e) (w 0x1d41d688830726 0x394450f40e98056 0x14d2080c1290202 0x9ec19d855d09ce))) (q (q (w 0x10b404c418f813e 0x106437582810e26 0x184c194826d02aa 0x18fc080883b0eba) (w 0x18c44c086210cc6 0x14cc1e9803f0f6a 0x28d46b1800d1106 0x11ec40187d11462)) (q (w 0x36048818f049e 0x3cc55680fd0bc1 0x200c080875d0c26 0x34417989810c7e) (w 0x14cc0c7847b0fa2 0x341e08bcd0916 0x63c15a82a5049e 0x16415f8825038e)))) (q (q (q (w 0x734082400d8122 0x33c0ff82fd008a 0x63c0748067001a 0x16415f8825038e) (w 0x37bc01580a900ea 0xeac28e400d8122 0x5040a1868e807f 0x2660a08e1c80eb)) (q (w 0xf32054c14d0005 0xc115825707d2 0x2dc05a80af0026 0x387405a80a90132) (w 0x2a624d80998282 0x220c42c88c7186d 0x1c4c4418317098e 0x1d740c88858815f))) (q (q (w 0x1c4c1988587015e 0x10ec07680e30162 0x1f441fe8099097e 0x108425f40a98152) (w 0x2c0098bc514da 0x2162005c0b90132 0x7d204cc75d032e 0x2e005801300b2)) (q (w 0x387202cc0e30841 0x12a054c0a90016 0x2a40fe40af81da 0x2de334824c816b) (w 0x3205cc58f0655 0x2d605a87eb0152 0x123a006c00d11c1 0x113c31340cf81c6))))))) (q (q (q (q (q (q (w 0x26002800881d3 0x18a207ec0050c01 0x1432a4101800a 0x556002838a820b) (w 0x171a0c7c0050b85 0x1458341cd800a 0x79e00281e683bf 0x35a20fac00519d5)) (q (w 0x1408e41fd800a 0x8060028694823b 0x48a10ac0051b89 0x140554123800a) (w 0x8860028bd08157 0x3b92117c00508d1 0x1424f4233800a 0x8fe00284a28473))) (q (q (w 0x1512125c0050861 0x1421f424d800a 0x82e002820a84af 0x87a000c0050001) (w 0x140ec421f800a 0x76603a843a800b 0x19bc07c815109d9 0x2d042fe88b10bde)) (q (w 0x65c18880d71b2e 0xd3c1888a4882a3 0x31ac3898e2d054a 0x216440180e7184a) (w 0x1b7c3e881d901a2 0x1d4054868f0b26 0x2d6407f840a84c3 0x122c1ce85df049e)))) (q (q (q (w 0x3cc0ca81b90dd6 0x20ec130875d0132 0xf4c1f584c70dbe 0x12fc53680d10b26) (w 0x1d40ec868f098a 0xb6c401882510b2 0x13203ac00d0152 0x5ac08b404d8292)) (q (w 0x3be07782f68133 0x15ea07fc6cd0da9 0x67c0474117847a 0x116c26b802c811f) (w 0x1164260800f0136 0x135434c414987d6 0x135c2aa845b0212 0x10402383eb001e))) (q (q (w 0x1fa416f40478292 0x1b040a481430242 0x5240208a63008e 0x357427f404187d6) (w 0x2e9c02081c90082 0x52616d84be808f 0x2854155818f0201 0xb9c180410185de)) (q (w 0x132c11741958576 0x13b427883bb002e 0x17c44b380fb01f2 0xbbc10680330c66) (w 0x67e06b81910e86 0x13c400b811f0009 0x3ec0b6894f09da 0x6442f885d912ce))))) (q (q (q (q (w 0x179c357400581ae 0x3e4052846b0182 0x2aa00bc2cd0322 0x6c26583b90202) (w 0x253c27684f1023e 0x17cc458867902da 0xbc416680170bda 0x1af43198a170b3a)) (q (w 0x64406b819f000a 0x63c2e540058942 0x1dc04186e0802f 0xe341c082048037) (w 0x29659f824e8107 0x1d1a060c33b0b21 0x165a07cc7d7032e 0x34424b82f3113e))) (q (q (w 0x91207dc9bf1a3e 0x72410241019706 0x6460e2838d0702 0x1bc0cbc4370979) (w 0x76606882f2833f 0xe0c1c281570559 0x2bdc3f94205849e 0x9bc472869d0f0a)) (q (w 0x93c0f5877d040a 0x72434785510ab2 0xc7c0b742058706 0x4344b885d90cee) (w 0x16841918623165a 0x7ac196826f0056 0x1da40168205017e 0x19ec1c083850446)))) (q (q (q (w 0xe0c080824f0322 0x1e12102c1c9038a 0x644102822f802a 0x1ae41a18458840b) (w 0x7141c181010006 0x1a3a122c2050392 0x2b5a130c40f0a52 0x1a74416868f0a52)) (q (w 0x3c443f9426991ca 0x15643c282690d1e 0x7ac11182450aa2 0xe0c08083f50ed2) (w 0x19ec10281c9038a 0x20b2134c24f0322 0x1a741c8838d04c2 0x9bc12288e50aa2))) (q (q (w 0x88c3c78beb00b6 0x4041fa876903d6 0x19ec10281c90706 0x9a4405824f0322) (w 0x137429b4101838a 0x16a4407819192fe 0x1db408081c514fa 0x1ae41a184c4848b)) (q (w 0xe1412287370006 0x4040e2880b0706 0xd9c39b86b8848b 0x17e42dc857e84c3) (w 0x25fc0e481690d42 0x7141c18385165a 0x130a0b4c1c50322 0x167c00183430bf6)))))) (q (q (q (q (q (w 0xe140b487370d66 0x105408081c50706 0x4041308169848a 0x8ec6d44269838a) (w 0xe1c272846c8477 0x56213cc2170086 0x16cc11d415981da 0x4c134423b96c2)) (q (w 0x5d45ea40bd817a 0x9ee068868682eb 0x87a14fcea5049d 0x106400e83b1031e) (w 0x61c08d84af082e 0x3760e680dc803b 0x3a6a0c3c0e30f09 0x2a0c3c2421f98c2))) (q (q (w 0xaae1968be118ae 0x196215bca2d1789 0x7ec64641cd839a 0x147c2e283a901c6) (w 0x2cc02142cb85b6 0x280472440b38736 0x3e607c87e0859b 0x9f413f82190971)) (q (w 0x9fe169878084fb 0xc7c22b812f04b5 0x4ac10785dc825f 0x96e1f08426841f) (w 0x62e391818b0e8d 0x8aa167c3db0915 0x13740a4422b81c6 0x664095808905a7)))) (q (q (q (w 0x83a070c44b01c2 0x6144e4843b0c82 0x1e412c82548257 0x5ec15e85e480f3) (w 0x15f403c822b06ce 0x7c35d87810342 0x178c02589bf0256 0x179203cc0e101ce)) (q (w 0x1e603c80890b46 0x2242d1818b1c11 0x351c38a81dc81c3 0x3e413f85a7025e) (w 0x1e603c80e1063e 0xa41518045012d 0x29b402c82a103ba 0x4d416d814908b2))) (q (q (w 0x24dc18f844b030a 0x59a014c079039e 0x4c4045805100ce 0x3a202cc079030a) (w 0x7741b5812d0186 0x73c18f844b00f2 0x73c1b28058812f 0xc7c04b89370052)) (q (w 0xc7c22580c900f2 0x582014c029003e 0xd2202cc0c706ba 0x3540ee81310462) (w 0x1e40c2805306c2 0x14e49b831f0896 0x1e204bc34900f1 0x4c404b831f06ca))))) (q (q (q (q (w 0xb204bc079063e 0xa403c8097047a 0x172410c809c8053 0x1640b18011004e) (w 0x77409680e30186 0x112c03c81850052 0x14c0e78937063e 0x4415980c48053)) (q (w 0x30c6418027036e 0x6e4288812d01c6 0xa4028805503ba 0xc7c49b81cf00a6) (w 0xa603c81850896 0x39c15580ff02f9 0xa40c28199033a 0x69c352405180f2))) (q (q (w 0x37940bc815d043e 0x61403c802900a2 0x14615b8c248053 0x6b45f082690251) (w 0xb7c1b340539ac2 0x358402ac1c90112 0x14c09981ad18c2 0x16607e844680a7)) (q (w 0x12a03cc2df003d 0x313c127409781a2 0x1fe40518748813b 0x18d46b582ee8147) (w 0x93a062c6bf0d6a 0x27c12740c78422 0x35639f824e813f 0x2102070cc77049d)))) (q (q (q (w 0xb1475140e391b2 0x6f40dd826e81d3 0x3f6301817081f3 0x69207fc27d17a9) (w 0x5d407f41298532 0x126408240ff83f2 0x4b60e18be68257 0x3fe07f8e6913b9)) (q (w 0x16c0398e57016d 0x7e44f2895901fe 0x2de08e85ca80e7 0x3fe14b84411275) (w 0x2cc24b805b156d 0xcec4ac412f8086 0x4ce256879a8263 0x93c5de82390962))) (q (q (w 0x1f8421b89d50262 0x5ac3ed87e30ed6 0x4c4127415d8b52 0x5760ae8e5c8263) (w 0x1f7c4ea83390261 0x4c60ae880f105e 0x5b4223801d1dad 0x74c2fe86710cc2)) (q (w 0x146c3f08437012e 0x1f8c3b587ef0f76 0x238409885a90056 0x5b200ece5d0056) (w 0x190c2fe835b0666 0x1f14189809703a6 0x4c400e87df109e 0x10a00ec8e10056)))))))) (q (q (q (q (q (q (w 0x74015833b007e 0x7601486bb13aa 0x5a01fc073049d 0x9d4010835906ae) (w 0x191c368889112d2 0x3fc04788b1139a 0x43c088805f052e 0x53c11c803e802f)) (q (w 0x1c8c00b86d9086e 0x1fbc3f580070112 0x1e3ed87e30ed6 0x1c8c003800112d1) (w 0x1f6c29f84ab0112 0x1f743f087ef0fc6 0x1ac07e40078fd6 0x111c08e818f0cf2))) (q (q (w 0x5e0a78111021e 0xe2456a849d0429 0xf5c24e812a807f 0x474032879b156e) (w 0x2e5c2e58017007e 0xdd41ac8357052a 0x1c8c000801786b6 0x1c3dd851b0112)) (q (w 0x1f8c29f801d0956 0x1f8421b87ef0ed6 0x93a003c7eb0fba 0x168c003403f81d2) (w 0x11fc27384b6800f 0x5ac0c8805f9502 0x1e003801d0676 0x2f143788a2f0789)))) (q (q (q (w 0xcec025825f05f6 0xe1c04d4073803a 0x512047c3e9042e 0xfa40b5808f0112) (w 0x23e00e80070082 0x9141fe814d1d71 0xfa4020808f0c1a 0x1e00e8007082a)) (q (w 0x1fcc039408f9c12 0xcec16f808f000e 0x4ba003c01d011e 0x129c252842d021a) (w 0xfa402183ab12ea 0xd6c0e9864280e7 0xe9c2228422811f 0x1e01480068137))) (q (q (w 0x3a6280850315ad 0x70a07fc0070059 0x4ae0208be703a2 0x2af2097c0071c31) (w 0x10416d812b1cae 0x27742c982428257 0x16c5de824f03f2 0x1f740b582db097a)) (q (w 0x1f743f087eb086e 0x4c600e80ff000e 0x7ec26a8733096d 0x3bc0e482d709b2) (w 0x3be0fc895905b6 0x82a0a6c16b0322 0x305c6468cb3098e 0x1e4443380a90e72))))) (q (q (q (q (w 0x5ac03784bd086e 0x71c0e4825e829f 0xb6c26e854d05ae 0x5740a78e1282bb) (w 0x93c0b5819105b6 0x3fc003801d029a 0x204c077414d8262 0x344086843a81df)) (q (w 0x89c1468cbd129a 0x93a0a7c16b0c0a 0x215c42c814f01de 0x1c00e8131029a) (w 0xb2a077c02901fe 0x4c624b8e3f02ba 0x12c33880d103a5 0x1b24098814d9dae))) (q (q (w 0x1f743f5851b0f76 0x3fc003801d02d6 0x23a098c0ef025e 0xa94068820d0666) (w 0x25418980030096 0x4bc07f801d0262 0x1c756800701de 0x3c443c8408f8052)) (q (w 0x64409540ef8376 0x7407f808f02d6 0x120416e82c08257 0x53e56881c88263) (w 0x6e461b806d01e5 0x53c0a48a6d098e 0x10c16d8497157a 0xc4c020816b05be)))) (q (q (q (w 0x23c0b58191012a 0x7407f812f0256 0x7601480071d5a 0x7600e80070075) (w 0x543dd851b002d 0x10dc04487230002 0x3aa4255853f0fba 0x1fac3b587e30056)) (q (w 0xa5c0d44017803a 0x42403d86d900db 0x51428d84c709aa 0xfa42a880890242) (w 0x1fac00b843d0082 0xac0b5819108b6 0xb432585a3003a 0x15b41288326802f))) (q (q (w 0xc6418d836d0892 0x5c704408f8a52 0xb6c460872e802f 0x129c27c805481ff) (w 0x275403382b10116 0x37241ad40558192 0x19c41488649114e 0x1f8c2238db30cf2)) (q (w 0x378428840678ed6 0x1f74045876d0186 0x3934101802700ce 0x6c402a8de31bb2) (w 0x1b437e8e970192 0x543dd851b000a 0x1344ea810d002e 0x14a43b587e30fb6)))))) (q (q (q (w 0x2643ef84b11e1a 0x1f8400e890311fa 0x7400a80e2804f 0x70475a8492809b) (w 0x77c2ce8681092e 0x34406d88a5114e 0xd6c524863f0c86 0x14a402686ab04a6)) (q (w 0x23f445080171096 0xccc19b801d1206 0x9e01385a90efe 0x1fac004806b0d95) (w 0x14fc069860b0fba 0x43c00a82df0d82 0xf4c3f087230222 0x10ec22c88c101a2))) (q (q (w 0x1dac08684ab05b6 0x260138017003a 0x44c086801501fd 0x240138017003a) (w 0x1c841af8a48809b 0xccc02682d31b02 0x9c0048113066e 0x8e2004c017021a)) (q (w 0x1f8c0b58bbd0266 0x9e3ee84370ed6 0x1db2026c0151d65 0x259c02c40679aaa) (w 0x191c24c849d13ee 0x14a41ad8ae70c8a 0x59886e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53337727782238280354887999100576595997),(1,1917106),(2,164713282907300581937537245383196120678425),(3,129208119935007),(4,837705266966552603),(5,120409073803376),(6,1785968),(8,98967590600851),(10,15436537953),(11,102262299164703),(12,71032878336965364289519680),(13,788217355561451536),(14,15503671327),(15,1917146),(17,12215115830),(18,69823841746828046554751146),(19,280423577185907766273586545914313374425114),(20,33),(21,1785971),(22,1917043),(24,15705260215),(26,102816619421760),(29,15704997952),(30,102816619053134),(31,8523413677836461826094),(32,14698537099),(33,15503917263),(35,1058466873409659082),(37,15503376498),(38,1884343),(39,127243907144476693860114454),(40,66195588471883872850862218),(41,10671595665),(42,4482952322903912849338587591876722),(43,134704066871402),(44,1349348909755311244205035061926935494247505952),(46,23878683261842329021177881),(47,8671010170416924213362),(51,71031254883884635450908730),(57,581901642010817707564226314271),(58,12550291568),(60,1053966570102374514),(62,8671005642625087955083),(63,69823841881951980240494706),(64,8671010166566150332530),(65,15503999171),(67,102816082419832),(68,12483534963),(70,1040448075846967490),(71,61146942257474661218891827075759939618),(72,1499248),(73,129205167022126),(74,120408737988662),(75,15503081495),(77,1040445326933696657),(78,842268248410013742),(79,1058472918575366190),(80,130568453148416927244681254),(81,8670789456647290773568),(82,87421443252270),(84,14698045552),(85,34456525915544701768908806),(86,8634112174819372351602),(87,127004264521842),(89,127007485796494),(90,1204336),(91,2028377149487147582856308617043978),(92,8338761585115591278706),(93,842260551828660338),(94,824256599820648586),(95,113813011087375),(96,71032915243979706371031154),(98,113943435466711315293397014),(99,1058448727105191982),(100,117108525703282),(101,463043376060961994285355622414),(102,15436537920),(103,118761349914771),(106,96722736381093845670412320),(110,16321753051493542756696070),(112,1058470170803527726),(116,1657386792058101839),(117,1277980),(119,1360122824748253219),(123,8671010159969080557682),(124,166029410197518),(125,58939598340753745049436198),(126,1950076232918024206),(128,95668988428426),(129,13208765039629923311654),(130,1837523629186318408),(131,299615645461855750389538013198),(133,1058466322848432242),(139,1058472918575571058),(140,8375808210494687535218),(142,14351814606019314769930),(144,1695927),(145,222846737750257574251306500102),(146,8670924591577570017474),(147,10551947455322220773387),(148,8671005642625088069777),(150,8523413689382072369290),(152,4949452702198146668787649176035474),(164,120960977158258),(165,8486344543255389225080),(166,38383912832135972372754252935515791392),(167,1040456322385141898),(168,240186966387719739778397323289),(169,6899798436182070534208),(170,1769969634775760968),(171,945866984972869747),(172,127008291152019),(173,1058466318552809536),(175,8486434621845811880075),(178,279803768576604373966018437152),(180,120408000053386),(185,581900130225930512271197724686),(187,510079051633395754579089604622),(191,66800900107524870496313370),(192,932341340871843987),(195,84122774093920),(196,118761148956823),(198,702641815479918623),(200,120409610993822),(201,842266599142613106),(202,846779546632380530),(203,542281209981927381692559122446),(205,119309226369078),(207,542281209981927381693565763615),(209,299615645461932311582263738393),(217,571996609321662459771547172978),(218,102266796138550),(219,116561924391106),(220,119310703411353),(223,247723820377620494),(224,194621209395299),(226,106664104706186),(227,106664641577098),(228,15234908298),(229,12322780866295170981919),(230,1472695771055865862),(233,127247965455200005283831830),(234,108206830524555625805701158),(236,1396198901304148006),(237,7637753772471443406954),(240,810744151738220686),(242,942095),(243,255045873156951779398740230154),(247,1022437522607882354),(248,842273745968218226),(249,8670811988390866919538),(250,15089589791726120427526),(251,34155991687204313848086545),(253,121510733349058),(254,14942074387581001416719),(255,8671005645374336917646),(256,4021867640762111950892),(258,783720353205665907),(260,98968060395688),(262,16926990841650492131721238),(266,15052993577442286829597),(269,13758709875),(270,84122774093888),(272,8782530966035846037480816169443342),(274,102815008776312),(276,10994736881380184383498),(277,1035941174261735538),(278,13208904651217364893760),(279,126456119312522),(281,1012721392360838498943123038222),(282,1058472916629209118),(284,2292159902540341516345447108853791),(285,1058466320700661899),(287,36271464338120168576712728),(288,7674777888649368551563),(290,94018043199566),(293,15053052125886106181711),(294,8782530970267713599941270992846879),(295,1425454),(297,981886985562497081),(299,2292159902540046377447467346436130),(300,1058459725644046478),(301,7822351843439410290830),(303,124259512238194),(304,981891932895723658),(305,127008761127078),(307,8043600154838469697559),(308,11476811914),(312,7600878292668978028559),(313,124258908258418),(316,8671010166567827865715),(317,57127316186261854995341326),(325,1040455772629549103),(329,569514684466311547505743290383),(334,113256207884352),(335,1040432681274703918),(340,34155991763780352531103776),(341,842261101920002144),(342,927848736225615887),(343,711652310518538270),(346,102816485367922),(349,102816619585650),(351,102816350888050),(353,819754100241612915),(358,747785305006705784942442004527),(359,118761551609970),(360,1058448728716075162),(361,120407060594802),(363,1053963273782313099),(364,134155586650226),(365,14698569842),(367,1017933924792713330),(369,8634062628076712550547),(370,61146921975065661993044060364001869858),(373,14508844000472858901004305),(378,11437274089914821189654),(390,123617129618052973334986786),(394,1040455770481967273),(399,10604478497),(400,2398324453952106733582),(413,129208120270962),(429,11806461178467179749408),(436,120410819018906),(437,873801144060690546),(452,29319845686869884500394006),(459,986390583647100986),(460,986404880519848090),(464,1468216364308684806),(465,15705333875),(474,981851246267523162),(475,7969939282636095701022),(479,134705409581170),(480,124808731189362),(481,12550660142),(484,102265185525790),(486,986403780672684226),(487,279803768724034196522601160718),(488,986403780538417306),(492,16443416690),(493,14295916658),(494,10994750418568285085706),(496,954878033860771985),(498,124257364500594),(504,981897982156300426),(505,8634062628074497851506),(509,15503843417),(510,120410684416114),(513,100617193595030),(514,113813212414094),(520,1058467422225785007),(521,1058459725644292241),(527,842273747646120104),(530,12148154512),(535,20106906193156853304402915175497547814),(538,986404329086156979),(541,120406859235442),(542,8670987648569691291822),(547,12987016787981905813536),(549,10604445729),(551,14161174642),(556,120410080493682),(557,15436898419),(559,1945617168411000880),(562,71031291804385585078034547),(563,927828394523099279),(567,16376160370),(568,1017928977057505394),(573,1035927977369919527),(574,86864707313694),(577,100066161795102),(579,1040450825162973326),(582,8670843515787550220402),(616,842273746773524594),(617,945869733147590762),(619,1058470171944542347),(621,1058460275534078091),(623,871610736541923756916582121486),(624,837722862441324602),(626,14564303000),(627,15168348274),(629,8670960626972531114098),(634,14295441555),(635,1058473471284658290),(637,124259109585010),(642,111229661834623443360555056),(643,8670987644721400709314),(645,8670956116774357254286),(652,279803768724178316658479456278),(653,102266795671609),(655,120411020378226),(656,1035941176275222675),(658,1058466322915647630),(662,1589895470011703334),(665,12214730809),(668,542281211494560396289652293646),(669,995410979054829682),(670,986399381619105906),(675,34155733468823776454246414),(685,1058460275534569670),(689,299615645461932312132623532057),(695,91277921235013572783104045),(696,134150821666930),(703,134155586986098),(705,846779546565165170),(706,842274297670320242),(710,8486430098996811202592),(713,120407999996018),(714,111225640025567413313937456),(725,1837531327244222522),(727,86441110935733452277014553),(738,120411019985010),(741,14315123789751604543522),(743,113254932553775),(746,3449143),(747,34155991687204313848217632),(748,3514655),(749,3547439),(753,117108257243250),(754,102265050841121),(762,14206428078128464511811598),(769,3547423),(771,14647165183078376472610),(772,569514683359232170312969084960),(773,1783488131715776570),(775,990912327095312498),(776,711652308370792478),(777,927828392173494287),(778,299615645461932311582196629529),(779,3186987),(784,3481903),(790,824256592706215966),(794,3547447),(795,299616552525263421529146122272),(804,3547457),(805,12483190880),(807,3252579),(809,14295646322),(813,1837524727892598790),(817,3481935),(822,62569069307998211073687698),(826,34156139369260889183739936),(827,86871217618974),(829,126453636218982),(833,13825605713),(834,1916979),(838,827014072463315075702471385119),(839,9799024752),(841,842273746303672434),(844,120960977551474),(849,9799024760),(856,13577312604387119996975),(859,1042382087290659613793833115686),(860,15705260227),(861,14631256128),(864,15705358563),(865,124807254859944),(867,1062978719843836079),(868,107214867447922),(869,279803768244540444497489870862),(873,8634067138824709456076),(875,70729318626425204192133234),(879,842273747041992818),(881,6936818044912748806259),(883,8486322008206566809616),(884,819742001720664094),(891,6899902032168378056819),(897,57128054056024804384047118),(899,842273197487636595),(901,2271889873847502041422045460684834),(902,15772180650),(909,8486344547653704138866),(910,106391301806169801298804766),(911,950359589014364275),(918,7158183480145334190194),(928,15705006261),(952,9799024704),(955,8633918497494601515146),(958,113259496685646),(973,24181431311140196295327758),(979,93469830922286),(980,12323397862743259406350),(981,11806425149670160719904),(983,113262180851790),(984,6715330995445109481526),(1012,15704998003),(1083,1072087206259336866963938205728),(1099,8671005662968401838230),(1101,299615645646426784365235789894),(1104,14631256171),(1105,981870487184056384),(1106,3383655),(1107,3449209),(1108,11142342353119804121105),(1111,126451421356128),(1112,3383583),(1118,126454038577241),(1119,69518842983037269615321177),(1123,10201464921),(1124,783720354011021455),(1126,19647110820264355939172366),(1128,299615645461891771489036132384),(1133,113813011087441),(1136,14631256176),(1138,3383599),(1140,1697910392007360544),(1141,299615645461932312132019552281),(1148,463043376061025054576750100511),(1150,14631256184),(1151,119859250970654),(1153,126458468450406),(1154,1035907085978312785),(1165,1058448728514674830),(1166,11142297321521979711530),(1172,11806425149669892284448),(1181,1020099166546597742856454406176),(1183,279794095989347741577211330592),(1190,14508844018487257410519054),(1195,14508844000472858901004302),(1197,19647258394216945615552526),(1202,927841585306673206),(1203,3514721),(1215,14765744323),(1216,3383607),(1220,19647073926779507122053142),(1222,195611453197918226425913270294),(1227,12214599737),(1228,932341340804694166),(1231,932341340804628618),(1234,3023159),(1235,103366643826827),(1243,100615381467274),(1249,1062978718233223343),(1251,19647258394225192422604814),(1253,716157562165067866),(1254,3383631),(1256,114363102470286),(1258,15705260218),(1267,19647110820264355939139598),(1268,119859251167286),(1273,1058442130840871051),(1275,3481969),(1276,1058448728715944075),(1279,11806735945873540644896),(1280,8486484158686758821927),(1284,8080606234080112173199),(1289,129206173147179),(1293,19647258394225192691040270),(1294,571996609764109550677930729494),(1296,83567246254135),(1298,990912328639144095),(1300,87421509361679),(1301,13208332681418425950255),(1303,129207784136843),(1308,111225640025575111036100625),(1309,13872496541113814548536),(1310,1058448728581857422),(1315,279794095952431733781381193750),(1316,19647258430258388293386262),(1321,8634058125577939419334),(1325,10201014327),(1326,118761148981398),(1328,3449191),(1333,14094508182),(1335,120407194755214),(1344,129207784661197),(1352,129207314784410),(1355,1058466322915647686),(1356,19647110851799450076315670),(1357,6715263390866586460175),(1358,63173938059685388611739663),(1366,16926990841650492131688462),(1367,128657491673142),(1370,279803768576604364068803043350),(1371,29319698112917294823981070),(1374,127007687565462),(1377,129207784562893),(1378,87421443252366),(1379,873798943695323274),(1380,113810125037713),(1381,990912328303599755),(1387,13577312604388730871887),(1392,12987052816778052313120),(1397,34154552733070276633559054),(1401,34156139369260888915304480),(1403,111225344855148633803726895),(1405,1585386372356341792),(1408,990912328102273183),(1410,1058466873409683661),(1418,13577312604388730609711),(1421,1058466873409683595),(1423,100065759207481),(1430,986403780672577695),(1432,15200626076826045120544),(1435,100957333674368742474727496),(1452,102816485294234),(1457,1058466873409495179),(1459,127006613323914),(1465,14094483479),(1466,14093443095),(1475,1103511116020621519),(1477,819754099772031030),(1480,120409073991837),(1481,873801142785794205),(1487,986375739837407374),(1495,71032730812578761746538634),(1498,1040428282691272873),(1506,106664641618058),(1510,126457931743382),(1515,873794544776364170),(1516,981872140075745370),(1519,52780920610863),(1528,1058470171944542378),(1531,11031603344631304355874),(1533,995409330659524750),(1538,120410080534685),(1539,1035927976296177703),(1542,8043496572600890507354),(1543,129207784546474),(1549,12322934001327489499150),(1551,927828388952268815),(1553,1058466322848464911),(1554,986391134678106271),(1564,102815008776256),(1576,581900130410798836606309752970),(1582,981868288160776281),(1583,981886983817895994),(1586,788217355763310608),(1589,986391685037899935),(1599,7969939295830436675730),(1602,129758144512139),(1604,1058466322848489614),(1613,1040455772025569327),(1618,12215058489),(1622,7600878300365559554063),(1630,14508844018487257410486286),(1639,8634098664021563957402),(1640,13087727775),(1645,927828395059970191),(1647,124806650757288),(1651,13872496542763753201720),(1652,8670843516337842946223),(1655,1058466323049701515),(1668,66195846802871445708161179),(1674,846779546028318867),(1677,8486430115490425069607),(1681,981870490472759389),(1683,8486186877128538316823),(1684,69518842685763405895426071),(1689,1035927977906790439),(1692,23878056036510077672480790),(1693,2398328957001978265617),(1694,9664077871),(1698,2373324208112046637570627813646370),(1705,788217906391629969),(1707,1058470169058599051),(1713,1058470170803527819),(1714,129206509478058),(1715,10588940058399664103456),(1730,5313130711024602046502),(1734,127558851551271),(1735,10551893420373096783894),(1741,1072111387911702669827462397966),(1752,91281500151093737711550502),(1757,981897974974726225),(1758,279803768724178326555694850080),(1760,15938405764483546472462),(1770,63169953157563434016129046),(1778,102815008792729),(1781,16926990787607296603275286),(1782,1058448728111824942),(1786,927841584031473721),(1796,12483190848),(1797,927828391167139870),(1804,15704998008),(1805,128655343992862),(1806,12483190896),(1819,119859250921496),(1823,837753100084912186),(1825,1035894442332856384),(1827,12987435652984156684320),(1836,127007486197841),(1837,279803768576604378913216659487),(1838,119860593377358),(1839,299615645461932318730632953888),(1840,116562326651030),(1848,1040455771018895529),(1853,1058460275534192779),(1862,102264246001680),(1864,102264782872600),(1865,2398324453952576544793),(1867,119859250855952),(1868,34155991687204313848209440),(1872,873801144329461898),(1873,1040455771018879144),(1876,12483231859),(1878,15704997984),(1879,113261912113209),(1881,1884256),(1890,569498362639491115160361623584),(1891,279798327561762288056119066655),(1898,1035930730914758803),(1899,12987016787981637378080),(1900,842260551761551505),(1903,788217356233130129),(1910,113647513365766309310562358),(1918,15436537968),(1925,19647258430245742634549270),(1928,11142342363015744405542),(1931,120410080764061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577467 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5c74b822b00cd 0x1bf42eb824f0502 0x1f7c30a8437004e 0x14a402687bb13aa) (w 0x1f743f387ef0fd6 0x54400240279d66 0x1dac3f186fd1c7e 0x11040fb40058fde)) (q (w 0x5fc26d81c880cf 0x138c27383db09ea 0x6da02ac9d500aa 0x4c2035c3e113a2) (w 0xf6c1ec865309ea 0x1ec0dc805500d6 0x190a02ac9d50826 0x1b6494806b8d6e))) (q (q (w 0x3a5c02a824f03d6 0x1402ac52900ce 0x1eec3ef87ef0fb6 0x146c3f580271d66) (w 0x5c00487e7009a 0x35144704005803a 0xd6c2cc846306a2 0x229c31f83b50b3a)) (q (w 0x5bc46685fd1162 0x16a4421877f11fa 0xa5405b820c804f 0x175c197835106a6) (w 0x210c3bf8dbb00b2 0x238475985290b52 0x23f44508e5d00ca 0x1344f48253004e)))) (q (q (q (w 0x24002801d1206 0x3142ce4027802e 0x203c02a826718ba 0x14a412989e90b52) (w 0xcbc106405591fa 0x15475940659e16 0x9c470804d1206 0x2400b801d000a)) (q (w 0x9e1f183cc800b 0x217202ac01d0099 0x2f3203dc883032e 0x131c275408b85b6) (w 0x26676b8447092e 0x1c5c013c0270371 0x34406b85c514d6 0x26433c860302da))) (q (q (w 0x2de16d888310ba 0x1943f080990fd5 0x1054337808b01a2 0x254189816b0322) (w 0x5b40688bcc8117 0x25405b808b1162 0x10540b5819105b6 0x1402a8009003a)) (q (w 0x42c41f408b802e 0x1c12061c16b0322 0x35c2e28a6b004e 0xc4c3ee806501a2) (w 0x64416d80950216 0x2404580c302d6 0x2b400b800500aa 0x5c00e800500aa))))) (q (q (q (q (w 0x261d28124800b 0x9e0dc8a5d036d 0x1c9202ac0050d75 0x1f5c086811305a6) (w 0x13cc1ce822c80cb 0x13406882df092a 0x19bc30188a502da 0x1fcc16d80990cf2)) (q (w 0x200c00b805500ca 0x14403801d0fea 0x1dc200ec0050ff2 0x142c0208b870ae2) (w 0x1a62032c15b0fe6 0x149403283e117f6 0x740ad87f307d2 0xec02a8005002e))) (q (q (w 0x882002c029000a 0x1f7200bc5db01f2 0x1ea40b8401d89c2 0x19bc4e686790c06) (w 0x124c226808c80ab 0x7240964065891e 0x19e402d80fc8117 0x131c23a84ed090e)) (q (w 0x125c020814f0292 0xb6c55e80d10086 0x2b60dc8064811b 0x27a2041c3870105) (w 0x7341d040c3812a 0x2aa062c0db01b2 0x1a417982f10592 0x9a019c03303d6)))) (q (q (q (w 0x6dc1d281b90312 0x1a656184e7004f 0x18d40b6803302e1 0xc5c2ce40338c06) (w 0x60403e899e8157 0x33e22b80ce81a7 0x36e04c852d05bd 0x39c36984c71c8d)) (q (w 0xb7c16d81ef0232 0x3c134870c81c7 0x7ac13640fd8026 0x1b3c39a8061051e) (w 0x1fba07fc72b0e72 0x3142055c6fd0156 0x4261c3800f0706 0x2322042c2650109))) (q (q (w 0x9dc127410f84ca 0x46611b824e8227 0x93a092c1f9049d 0xa6c127407780ee) (w 0x4b614c824e8257 0x93a097c9f3049d 0x2f5c12741319386 0x5165da824e8267)) (q (w 0x93a0a4cbaf049d 0x3194127414f9236 0x5764cc824e82a3 0x93a0b0c2651539) (w 0x342412741639a2a 0x5ae6ab824e82cf 0x3b520b6cea3049d 0x99421e417584ca)))))) (q (q (q (q (q (w 0x5ee208824e82f3 0x1b5a0bfc2650eed 0x354c127418184ca 0x62e13285208313) (w 0x93a0c7c1e1049d 0x1b1c127419185a2 0x676674824e8333 0x9020d0ca3d049d)) (q (w 0x3b7c12741a584ca 0x6a6336824e834f 0x93a0d8c2650e35 0x7cc12741bb862a) (w 0x6ce13281b28387 0x93a0afc15f049d 0x52c1274025804a 0x21e043824e8297))) (q (q (w 0x93a0e6c72d049d 0x267c127407d80fa 0x3de13280f6839f 0x93a040c081049d) (w 0x8ec12741d183fe 0x406132810083bb 0x93a0efc2650409 0x984127401b8036)) (q (w 0x34e069824e83c3 0x42a094c129049d 0x141e488ff0e9a 0x259c0148ed683df) (w 0x7ce294859d0d7a 0x13ac1aa84dd0e31 0x7cc24b802900b2 0xf240f7874f11fe)))) (q (q (q (w 0x1d543a3853f0eba 0x1d643b087530e9a 0xba400284830e92 0x15442d9804683df) (w 0x7ce015845b07d2 0x3a340d783970311 0x185449480671d22 0x168439185e50002)) (q (w 0x1f74294802b0112 0x1f8c3f087e70fd6 0x14fc2d18e090626 0x62675481f303de) (w 0x317c71f88e90155 0x42c3f08053014a 0x4240c480670db2 0xba428d87d70fc2))) (q (q (w 0x7bc3f387ef0a52 0x14c0c280d280a7 0x1f5a029c1ef05d2 0x14a4174851b00da) (w 0xa4036c1eb0fde 0x6243f387eb00a6 0x62408586ba80a7 0x572052c1ef0212)) (q (w 0x2f6402b81cf0ae2 0x6242d4853f0216 0xba403e80530212 0x14a435b40ab83de) (w 0x42c500890301a7 0xc4c494864305d2 0x57408588e082bb 0x7bc08481890b52))))) (q (q (q (q (w 0xa405580a500a6 0xe7461189c68213 0x13cc39e851706aa 0xfa40bc868b180a) (w 0x220c14688fd10ee 0x21e40558d330052 0xba402980a50212 0x2e7c3b8405383de)) (q (w 0x185437f86bb02b6 0x1ffc3fc88030fea 0x69c06f8132814b 0x19c37e86d900ee) (w 0x1f9c00e85290ac6 0x37e53781328157 0x42609c83fd0a71 0x1dc0a8801b0d06))) (q (q (w 0x14a403380df00b6 0x3f406f401b8626 0x7bc174807d00ef 0x16c084867a81bf) (w 0x6c41b843701be 0x1f407e8189014a 0x6e0f7805305d2 0x19c60681a71d2d)) (q (w 0x240c0d185291c6e 0x2ac2d4801b1cba 0x1f407e80a50626 0x7bc0c4805305d2) (w 0x1a0c0fb86e48037 0x6e00d8eb280cf 0x6c052c0b50d1d 0xa40f782e900fa)))) (q (q (q (w 0x14e402d80768037 0x10dc4e586a307fa 0x23f4441885d107e 0x624029807d0b52) (w 0x6c3f782e903de 0x36c35d401b8052 0x200c3fa852903d6 0xba43f987ff0ff2)) (q (w 0x247419a893e80ef 0x239414681eb00da 0x240a036c9290c7e 0x1b440e88370132) (w 0x624494864712ce 0x116203ec01b00a6 0x2384052813d07de 0x1dc18981ef00fa))) (q (q (w 0x1f600d80530312 0x1f442a806d10b1 0x14c0c480770626 0x262036c0290036) (w 0x1fbc47e88770cf2 0xa3443c883f105a 0x217401488071106 0x624029801b00da)) (q (w 0x14e2f180268037 0x22941788b751455 0x282036c1eb1302 0x1de29489290c92) (w 0x1f60ac81dd16cd 0x26600d80070791 0x26403ec07d0055 0x13c204cc01b0106))))))) (q (q (q (q (q (q (w 0x1f741fd83e91cb2 0x1f8c29f87e10002 0x1c8c32389670fde 0x24a401580890b42) (w 0xba43eb851b0fd6 0xa42d1801b0132 0xbc44d285688133 0xa042ac8527118e)) (q (w 0x321427b8a1d03c6 0x3294244812f02d6 0x34407380c116ce 0xba4364804b015e) (w 0x1c04c82350676 0x6c04088fd0036 0x6ca040c09905d2 0x20419d804b015e))) (q (q (w 0xba400d8007046a 0x156417240078132 0x20600387e88037 0x74c020867101c5) (w 0xba402580d1178a 0x1c70c80030102 0x1fe03f80428133 0x1c17486c100f1)) (q (w 0xa404c40798102 0x3ab44ea8e1b0626 0x1e4364803b1c32 0x20400382e9000a) (w 0xee00283c8800f 0x6d201fc3a3007d 0x1c0618079800e 0x21204cc1210103)))) (q (q (q (w 0x11c0fd8c890136 0x11e07e804107d2 0x11bc0e481c705b1 0x26e2168e7a810b) (w 0x143a282350099 0x106a01dc03b000e 0x386a050c26d1b1a 0xfa002c03b000a)) (q (w 0x1e400a8cd100fa 0x3b5a01dc64b000a 0x19e435389290b2a 0x743918d9b0002) (w 0x167c3d781e50fc6 0x3aa42d180890b42 0x26401d8e09051a 0x3874040800501e2))) (q (q (w 0x1c061401d8c96 0xfe00e80150077 0xec03cc0f10095 0xee01f801d000a) (w 0xec3e380791d66 0xa40038005003a 0x8ca003c32d000b 0x1a9c10a860303ca)) (q (w 0x2bcc56b8675093a 0x390c3fa87fb0ede 0x1fe43de831f0e4a 0xfa44018749100e) (w 0x6642ab85591722 0x76002809308b6 0x74002815b03a1 0x162412b401d819a))))) (q (q (q (q (w 0x339c28285670b16 0x190c32288a713ee 0x20cc41880d50a52 0x37d441d883f0ef6) (w 0x1422d81990ab2 0x27340f28c1a8077 0xfe2948ad70d3a 0x59c14081e51199)) (q (w 0x1d7429986f7021a 0x2e00280930016 0x106467385890495 0x22c44e688a70466) (w 0x35431f864303ca 0x21443c1872f132e 0xc7c01f87c70ea6 0x7940cb403f800a))) (q (q (w 0x52c3b0885d0976 0xfa4005803b007e 0x6642ac855707a6 0x24c22d8b91063e) (w 0x35201dc005003a 0x1cd4189803f8002 0x217c41b885500f3 0x2c01d87cd10f2)) (q (w 0x155c5c883e9063e 0x24c29f84ab08b6 0x382005c005003a 0x57c1f4853d0392) (w 0x16c0e8403b800a 0x35431f88b10466 0x1f0c3a7877b0e56 0xee002803b1d5e)))) (q (q (q (w 0x2bcc1ce84970a3d 0x1203ec5291136 0xfc075407580ea 0x14fc25580950626) (w 0xfe03e8503000a 0x52c3b0810d016d 0x24c5c8803f0faa 0x1e201fc00500ea)) (q (w 0xfc3e6887910be 0x70401d80751d66 0x182c2d5831f0c9e 0x24c29f84ab1722) (w 0x1c002800b003a 0x76016800b809a 0x1201dc2b50009 0x24c002403f847a))) (q (q (w 0x1e61b58004809b 0x1203ec1430009 0x4d400240818282 0x24e09f80048113) (w 0x1204cc13b0009 0xcfc00240a58686 0x2de09b80048157 0x12060c3450009)) (q (w 0xd2c00240c38692 0x36e1a3800481ab 0x1206fc3650009 0x1c11440e1869a) (w 0x42615d800481c7 0x1208cc1190009 0xae4002412f857e 0x4d61b180048267)))))) (q (q (q (q (q (w 0x1209bc4710009 0x12340024139934e 0x4f626880048277 0x1209fcb630009) (w 0x64c00241318262 0x50e63580048283 0x120a5cc390009 0x53c00241498292)) (q (w 0x27604e8004829f 0x120a8c41f0009 0x160c002415d99de 0x5ae2c2800482cf) (w 0x120b1c1630009 0x1c09141798c1e 0x5d60ba80048247 0x120c2ced90009))) (q (q (w 0x89400241899596 0x5ee0bd80048327 0x120cccde50009 0x604002417f82fe) (w 0x68e6b180048303 0x120d3c6df0009 0x27e400241b38dc6 0x6460c88004836b)) (q (w 0x120e0ca250009 0x2c0400241cf85c6 0x6760ce800483bb 0x120f7cded0009) (w 0x2cb400241f388ca 0xf601e800483ef 0x120fcc6c30009 0x55c00241a18342)))) (q (q (q (w 0x7c60f8800482af 0x120ffc6f70009 0x23e400240cb8196 0x81638380048407) (w 0x12105c7410009 0x6c4002420d87ca 0x70e0e180048363 0x1208bc1170009)) (q (w 0x1a4c002415f82be 0xd601a8004841f 0x12012c0250009 0x21c002421196b2) (w 0x8565c98004810f 0xf7210bcc250009 0x7340024219800e 0x2ee05d8004839b))) (q (q (w 0x1210fc3c30009 0x27c002415382a6 0x8967508004813f 0x120e8c1d10009) (w 0x31c00242279e2e 0x6560ca8004818f 0x12028c0510009 0x1c01940058556)) (q (w 0x2743d3818e800f 0xb5c2de81cc8067 0xb6c2bf807900fa 0x2c001801d0d82) (w 0xb408480028017 0x276026802c803b 0x7a0c7c00b0055 0x71a0e6c00b009a))))) (q (q (q (q (w 0x31c2da8131008a 0x2c0708141003e 0x71e0c781cd0186 0x742074c0e91065) (w 0x3020e8c16f00b6 0x76c0a3422980f2 0x57c03c80c101be 0x71c01581cd0a7e)) (q (w 0x2ac00141478016 0x2c01581470452 0x2ae0e6815f038e 0x1fd20a3ca2f0291) (w 0x37c1ad88a3088e 0x5ec1f840df869e 0x156409885c10092 0x30414083bf0a0a))) (q (q (w 0x18fc33780df033a 0x7442ff88b113ee 0x1260a3804d021a 0x7e45c5803b0181) (w 0x16c13881ef0252 0x12b46b340df809a 0x1f0c06f879b02de 0x43402489650f8a)) (q (w 0xa040ce4049828e 0x14a402c85d7069e 0x1d6470584830e92 0x1243a287550e9e) (w 0x8fa024c0750a7e 0x13bc27883bd0992 0x2cc4530866f0a26 0xa042fe88b11d26)))) (q (q (q (w 0x6840e8843703c6 0x201c41f884f029e 0x1d8404388790faa 0x43403a804910de) (w 0x71c005814709e6 0x2c00f818f0156 0x51a024ceb30052 0x70c0b3841503f2)) (q (w 0x1340c7803d034e 0x2c01880490016 0x4d40b1400b8092 0x87c00540118022) (w 0xc610880328017 0xce095812d02a1 0x220a024c1910005 0x1663e8880306b6))) (q (q (w 0x12408c809d00f1 0x4ac55e8466810f 0x31c0058011028a 0x7fc05882110e3e) (w 0x822008c049010e 0xb204ec2050422 0x4d406140118022 0x333c00f40ab810e)) (q (w 0x5041df8085008a 0x8240dd809f0062 0x44024803b0156 0x382008c0870016) (w 0x14ec0bc4031813a 0x2d9c005403b87fa 0x44024c07d0102 0x12400f40878056)))))))) (q (q (q (q (q (q (q (w 0x21c005809f0022 0x98c738829e8023 0x4c2024c12502da 0x100c5e280450b6a) (w 0x1094061825d19be 0x13401281130066 0x49402483a3029e 0x6a466d800b0022)) (q (w 0x44c01280330266 0x4941d1804d029e 0xce00580110092 0x42401281190179) (w 0x4409280490066 0x77a005c21f0016 0x16dc25f801188ae 0x225a012c00b007e))) (q (q (w 0x36c161871f0162 0x96016802b004a 0x3c44135891d0525 0x6e40ea4033851a) (w 0x35c30f86ff14c2 0x7ac2fa8db101a2 0x1ffc40387bd183e 0x1ea022c00b0e92)) (q (w 0xc4c06a806f0e3e 0x1eac494834f1d5e 0x2fc401988e50c7e 0x23a024c45b0056) (w 0x3b1c50d804d8d4e 0x1f543e18cad049a 0x1243b387c90f9a 0x116c0158bf10a7e)))) (q (q (q (w 0x7ac2174049851a 0x1d643a287610dd2 0x86c022828d0092 0x94005802b17e2) (w 0x18fc02c404988b6 0x9bc06188e5069e 0x2fc4024847b0c26 0x116c012800b0056)) (q (w 0xe401b879a8093 0x65c38f80e08073 0x1d2460f87f50ff2 0x94005802b17e2) (w 0x442a405988b6 0x36401b812310be 0x233468d81eb03d2 0xc4c4948aeb13ce))) (q (q (w 0x6005828d037a 0x34cc4e3834f0365 0x116c5f8853f0002 0x16840f2800b051a) (w 0x16402480250056 0x15b44b28eb2806f 0x32b411085290d4e 0xdc3e487cd0faa)) (q (w 0x116c012802b17e2 0x1641468049037a 0x7ac03b40378016 0x1d643a287610dd2) (w 0xde0058059006e 0xac01b80a903fd 0x96014802d004a 0xde1248bf70431))))) (q (q (q (q (w 0x1f243b3808f0fa9 0x88c5f880008093 0x24a431f88e504d6 0x2c43c87ff0626) (w 0x142c41b405990ea 0x164005805b00de 0xa343ff40598eb2 0x166005805910ea)) (q (w 0x6e42498103100d 0x5ca03bc8030dfe 0x21e1f483a511b6 0x1ea018c1d70061) (w 0x37d4018803f0022 0xdd41898883010e 0x18fc1b481b700ee 0x239406880d714c2))) (q (q (w 0x2a4413689570c3e 0xb4015800b03d6 0x2baa008c45b03ca 0x2c0f587490906) (w 0x44018c1e50eba 0x1684016859f00b2 0x4622d80250056 0x13541f08399152d)) (q (w 0x1fe203bc3e90982 0x1140718039053a 0x181c30c80770fea 0x1dbc3fd8289050a) (w 0x34f454882c71006 0x135c0b440398016 0xbc347404597e2 0x11441d898d023a)))) (q (q (q (w 0x219c05485cb0a66 0xa3414382830f22 0x1640f582c70072 0x142c2e740398016) (w 0x167c01c805b00de 0x9401585a1005a 0x11f4008800b08b6 0x79a008c00b0022)) (q (w 0x1c84053811106b2 0x89c4a68a1b197a 0x1f245f883e90446 0x15b44b287c68073) (w 0x1163e887d50a52 0xe44e3804915d5 0xb1c00b86a7008a 0x32b200bc7d10f92))) (q (q (w 0xe6005805b0a16 0xac00580170f79 0x1ef2022c59f005a 0x1f4401c8045051a) (w 0xb400887cd0e8a 0x2c012845b0056 0x4045f840118052 0x116c005807d0102)) (q (w 0x6c2a940258056 0x88c000830b06b2 0xcc49487ab051a 0x2c43a87ff0e6a) (w 0x17fc31089f70a7e 0x124200dc8b10c7e 0x37ac38980d10372 0x2c401853300ba)))))) (q (q (q (q (q (w 0xe414687708073 0x12ec2e781cb073a 0x9bc111855707a6 0x3e400d81eb04da) (w 0x5bc2ff86210cc6 0x4340058a8103ca 0x1f404080890b42 0x116c008802b004a)) (q (w 0x6c01887588037 0x5c16180ca8037 0xac3e6853f08b6 0x79400587d1051a) (w 0x1d1401580810f7a 0x1dba008c0110036 0xb200bc1bd01de 0x125c38e40118022))) (q (q (w 0xf4458d83b68037 0x148c1d4848903f6 0x194068804f0a4e 0x259c321802b0036) (w 0x2c3a489290c8e 0x239413582230436 0x24a4575863f03c6 0x1d7414684830ec2)) (q (w 0x2c008802d0e92 0x2734050401b8e9e 0x3a6431f852711ca 0x1ac2012c28d1252) (w 0x23944fb826b1426 0xc6146863f0c8a 0x2c01580470035 0x6e0f28011005a)))) (q (q (q (w 0xfbc01cc03f0aa9 0x11e54880ac808b 0x2b426c81890d1d 0x12601587130152) (w 0x1c2402cc21b0159 0x9476384370446 0x2c06880d70092 0xef438540498056)) (q (w 0xa9c453804f0b36 0x2ab42fe828d0ae6 0x1240b881bf13ce 0x162024c00b0a1e) (w 0x279c111871701a2 0x220c1468ec70642 0x126015800b0092 0x2a4410d80a50405))) (q (q (w 0xdc17240598056 0x32f44ad802f048e 0x2b406780d116ce 0x88435380590372) (w 0x2884146879910de 0x14cc189830f0616 0x2c29f850f0092 0x34402340378056)) (q (w 0x23340bb8705021a 0xdc2e78eaf0642 0xb400d802b0016 0x1f45b340378022) (w 0x35c37f80470102 0x1594346404981a2 0x263402781e30a4e 0x12641fc810480bb))))) (q (q (q (q (w 0x146455a86cb15c2 0xa1402e830d0ff2 0x200c3fd876f0016 0x17fc33185fd100e) (w 0x1760b888b10cde 0x149c05084370ff1 0x198c31085fd009e 0x6c00581710bfe)) (q (w 0x111c3fc404f8022 0x2b410e813f098e 0x88c10d804f14b6 0x22c4337805d197a) (w 0x6c015804902e2 0x201c40187f50016 0x794008802d006e 0x156c221810e806f))) (q (q (w 0x28c05981b91aca 0x10c1d5802d0016 0xdd2024c0370022 0x21644cb8bdf0062) (w 0x9e454b8073085a 0x79401583ab07d2 0x44016800b0092 0x38a00dc0370036)) (q (w 0x172c5b38617005e 0x2c7c18c8247019e 0x279c4ad8cbd040e 0x16403280d11a72) (w 0x2c015828d0a7e 0x1f243b3819b0fa2 0x32b43e187d50f7a 0x4401687450016)))) (q (q (q (w 0x6c0cd80430036 0x186c07140118022 0x111c263813e8037 0x115c21b805516ce) (w 0xebc32d402f832e 0x5c07584a903ea 0x4342ed8227008e 0x2adc33c802107a6)) (q (w 0x2ad476b85471cb6 0x11340178497090a 0x143c0058437032e 0x4fc2d980448043) (w 0x1fd401087f8805f 0x2440f282250196 0xac008802f0016 0x94112862c8043))) (q (q (w 0x382c01581e5005e 0x1d243a7800b0ea6 0x86010875d0022 0x5d4015802f045d) (w 0xb4008800b0042 0x140c58a88668043 0x48401040258a02 0xfb40d140118022)) (q (w 0xc62a780d48043 0x7fa008c0290021 0x6b410a4037838a 0x85c38180da808b) (w 0x126049802a808f 0xb2027c1531005 0x156008803703e6 0x3b40ac84571799))))))) (q (q (q (q (q (q (w 0x15602a802b0022 0xdc0768a0914dd 0x15401580110082 0x4201bc0110092) (w 0x11a02ac037006a 0x2c0f2802f044a 0x1a3a023c02d0022 0x11c14680b5005e)) (q (w 0xdc02a800b005a 0xa400880490056 0x346c17a87048023 0x83401d80308057) (w 0x10ec0ae80f3178a 0xbe00882db08b2 0x2c19d83a91935 0x83407940318022))) (q (q (w 0x137a01bc33b0096 0x5941578c5d00de 0x259c7598609086e 0x24a431f8647139a) (w 0x2c01780370b1a 0x4403a844b194a 0xabc03788cc805f 0xa34759860902ca)) (q (w 0x329400580370b1a 0x43400880750896 0x1bc015402f805e 0x18fc4f38981195a) (w 0x2d9a015c929051a 0x4419d8117041a 0x1d4c1578164806f 0x88c08681a68077)))) (q (q (q (w 0xec0378ec7119a 0x2c1468011007a 0x654037827a808f 0x11c18486110362) (w 0x4401e800b051a 0x4422580cd00ea 0x34408681f0808f 0xf40058d8f02de)) (q (w 0xf4005806f0022 0xdc02340498022 0xc443e1402f805e 0x74c3e840478e0a) (w 0x279c2fe828d1106 0x44005806f1b1e 0xa9465282ee80ab 0x175406b802f0006))) (q (q (w 0x1ef43a485af0bfa 0x112c00586ff0fea 0x4404b805480b3 0x1a145234055994a) (w 0x1f0c06b883b00bb 0xbc00580550e0a 0x3ca02ac0590896 0x2baa032c43b039e)) (q (w 0x15403a802b1a52 0x3294005806f0022 0x7a015c44b00b2 0xbc008802b012a) (w 0x434032801e8057 0x346c02380d71bd6 0x4401587050f86 0x164225800b005e))))) (q (q (q (q (w 0xec03a402b80aa 0x1d3c22580110016 0x1bcc02c87450622 0xae017801d0056) (w 0x9b418481e302d5 0x44005828d1252 0x17fc45886210c7e 0xf4005804900de)) (q (w 0xa940ec402f8022 0xee049825f0876 0x11e057811716cd 0x1fd403a814d0b19) (w 0x1fe440384a10052 0x1ef40088ca50dfe 0x15401a802a80ab 0x5740b48050806b))) (q (q (w 0x24c16d80bb0876 0x38402d870280a3 0x156005818301b6 0x1f52023c011008d) (w 0xef445f82010ade 0x14142eb88bd08c2 0xa34723843702ca 0x19144fb863f11ca)) (q (w 0x166494864712ce 0x215442e88af0d6d 0x4400587c7180e 0x19402c860880cb) (w 0x24a4321853f008e 0x2c00880750052 0x11e65280350056 0x2cdc1e981dd003d)))) (q (q (q (w 0x11841de81550cb2 0x3b5c2eb84c70802 0xa3421b8dbd15ee 0x191c4b3863f139a) (w 0x24a432289f7004a 0x25c02e40258052 0x4438487c700b3 0x1f0a02ec00b0052)) (q (w 0x174012870500b2 0x2c01a802b0a1e 0x1d40148ca5008e 0x7ac01240598022) (w 0x7c30480230076 0x260402c86c100ca 0x1d4494863f0c86 0xd401580110052))) (q (q (w 0x9665280470016 0x29242c9834f0285 0x12c1528bc501a2 0xa40088003003e) (w 0x50c2c983f2806b 0x16f40e0403b8126 0x7c21a857f0076 0x26da01dc0030416)) (q (w 0x6d400580f10316 0xac01b80110212 0x84c05c4047804a 0x4f418080b70392) (w 0x2c10780f102fe 0x4401281090056 0x128451d4025808e 0x1c35f8ca5100e)))))) (q (q (q (q (q (w 0x1ef43ff87f901ae 0xf407b87490dfe 0x940058011082a 0x30409c82448057) (w 0xfb401c4047882a 0x113c02385b5010a 0x4429f805709a6 0xbbc69387588073)) (q (w 0x31fc24b8eed00da 0x260400584f30782 0x11e008812f054a 0x11c010c02100f1) (w 0x18fc32188a70072 0x1d4015828d13fe 0xf4652800b01ee 0xae0088025082a))) (q (q (w 0x2621380090851 0x13ec28383a71935 0x105401e800b0676 0x4419d80210022) (w 0x1fe4046801e8043 0x5e404540398e92 0x10b42638a53034a 0x191c4b384f109da)) (q (w 0x139401c892900ba 0xeac005828b00ea 0xf46528043092e 0xac0088025082a) (w 0x128435f859c8073 0x201c06b80070a52 0x1bfc3de87f90ffe 0xf4652800b0e92)))) (q (q (q (w 0x10e0088025082a 0x260473080d105dd 0x18fc152809505b6 0x10c4948003003e) (w 0x105401e8ca50016 0x1b042738011004a 0x4401580750072 0x56c285402b8896)) (q (w 0x52c1b4801e8073 0xf4005828b00fe 0x84008802b082a 0x32940108035004a) (w 0x105401e802b0046 0xe2010c011004a 0x60201ac0110126 0xe600580930082))) (q (q (w 0x23ac05d809b1d89 0x200c3fc814b0942 0xf4652802b0016 0x201c37f8011082a) (w 0x10e01280210ffe 0xe60088039003d 0x10c023c0250056 0x2bac51489888087)) (q (w 0x15e1468d330326 0x211c26680450e69 0x13c446884ed120a 0x191c4b380570942) (w 0x34a02bc00b1252 0x15c38b870f03d6 0x344948eb30c86 0x84015800b00a2))))) (q (q (q (q (w 0x4420a803d194a 0xac01180250086 0x440128415007a 0x2ada006c029008e) (w 0xf3a010ce5b0966 0xcec02f402380c2 0x14643be40258022 0x3440c384c70cee)) (q (w 0x3400585c509d6 0xae00882db02ba 0x2c12021c0110215 0x8ac01581b909b2) (w 0x3400882db00ea 0x1b2a012c043004a 0x303a015c519095a 0xc45b381b7007e))) (q (q (w 0x4419d820d09ce 0x124c24b80208063 0x41c1ce802b01a2 0x8660f87f5053a) (w 0x28e402982590db5 0x2294003869d01a2 0x6427985130d16 0x14a4006802100d2)) (q (w 0x2c00887ff03d6 0x1ef43fc88070fee 0x20fa00cc031004a 0xbc2010cd331a72) (w 0x18fc03789811a36 0x84189892913ce 0xb3c0134021851a 0x145c12c839d0372)))) (q (q (q (w 0x255c34586ef00b6 0x21e4699800705d6 0x1e008800d0016 0xa9412c8653004d) (w 0x260417882ef0dce 0x34ec4f3863f00b6 0x13cc00383131252 0xa34006802100d2)) (q (w 0x8e2003c0110016 0x1bc21b824d1b82 0x1e6442e884f107e 0x2010c28d10de) (w 0x6005882f00de 0x233468d84b10471 0x27dc074828d15d6 0x6a015c9290c8a))) (q (q (w 0x4015806303fa 0x5c01985050492 0x1914472806513ee 0xc4c494863f0c86) (w 0x6005828d0042 0x1014062805b024d 0x145c289839d0a56 0x187c3118a610bb2)) (q (w 0x1e64699884f123a 0x1b9a00bc41510f2 0x9ac454805b04b6 0x24a431f88e51e22) (w 0xf7c11180170626 0x1a402984f31aca 0x34406c85e30002 0x14fc0068011000e))))))))) (q (q (q (q (q (q (w 0x641468031004a 0x93422f40018016 0x1d9c14687c312ca 0x1344ad40078f92) (w 0x5e146822113ce 0x136c08a84cd1ba9 0x32427a80850e42 0x34008802707b2)) (q (w 0x5c02d8a9b04b2 0x1f243b3800b0a7e 0x37200bc7d50f8e 0x47c08d851303da) (w 0x2c110894d0d16 0x2200dc00d01ea 0x88c00d805b02c2 0x178c02984f31aca))) (q (q (w 0x34008800b00d2 0x3443e687c90ece 0x1f542948007002e 0x43e387c50f9a) (w 0x2c0128019051a 0x14a403540018062 0x1d643b0892903d6 0x43a487450906)) (q (w 0x600580310022 0x6000801100e9 0x1fe43fb829d09bd 0x2c0378415005e) (w 0x17fc3318011007a 0x1e02488b10cde 0x3bf400380150ea5 0x60008025006e)))) (q (q (q (w 0x1e40185291b09 0x2a000c0290001 0x1043fa4009833e 0x12c16d821d0012) (w 0x1fe4401800d0022 0x1e40208eae802b 0xa3406880091532 0x2c03a804b05b6)) (q (w 0x5e00182a50022 0x265c14680971531 0xc152801710b2 0x5600a80110016) (w 0x5400bc001003d 0x4404a40158002 0x400a8aaf002a 0x661468a98802b))) (q (q (w 0x4416d80091005 0x1fd402087708037 0x24fa00dc7f90036 0x2c0048eaf1a36) (w 0x21744cb86368013 0xb6c03a8009115e 0x6c152857f0b0e 0x1b04008820d04be)) (q (w 0x2600a80010016 0x97c004804100f1 0x400a86c10022 0x2600b8011012a) (w 0x12c3ae80d10031 0xa943a280110016 0x7ac49f875c802b 0xc15280150eb2))))) (q (q (q (q (w 0x1d2400087450016 0x72001c0090906 0x601480030002 0x3400880e70095) (w 0x348c6de40038002 0x1ec40c983130efa 0x2b140be804f00e2 0x39c0288075000a)) (q (w 0x6140d780110016 0x4022800d0002 0x1fd40f58006800b 0x1e3de87ff100e) (w 0x264cb88af00cd 0x213c37784cd0045 0x56699883f0e7a 0x13344b38447106d))) (q (q (w 0x175c07f86470a52 0x24ec47283131252 0x1f342668e5e802f 0xb3400b87c30e42) (w 0x2400a893b11ca 0x440cc805100ea 0x1a0c69e8001001a 0x1e0058003000e)) (q (w 0x2600681ab0429 0x32002c005000d 0xaa2003c0011592 0xd429484411146) (w 0x1ffc40388030db6 0x2c69e80010ff2 0x72405b8054802b 0x14c6b2803f0276)))) (q (q (q (w 0x3400880e700d2 0x140038d3d002a 0x400480030016 0x4008803a800b) (w 0xe400280030d82 0xe0148001000a 0x7c404c80b7158d 0x44000800301ca)) (q (w 0xe1c38001801a 0x2002c3850001 0x3c00040078702 0x2e00980008013) (w 0x9a2006c3830001 0x65a007c0090016 0x13140448813031a 0x4004800b000a))) (q (q (w 0x20c0004011801a 0x5607e80008027 0xa94416852901f5 0x11bc13981eb0b0e) (w 0x168400bc1370f82 0x203c009881d0d1e 0x2400280030002 0x1a3c40580110016)) (q (w 0xab400580090002 0xe22008c0010e9a 0x434263818d16e6 0x784262897f044e) (w 0x400380051026 0x10dc00680090016 0x1d34347880b1026 0x2c00480010022)))))) (q (q (w 0x1a3c0ab80168023 0x40088013103a 0x3400480050006 0x46008821f0016) (w 0xb43378afb0a3d 0x6340b740139162 0x2c262810d0112 0x26002800d0012)) (q (w 0x245f884c70025 0x1c409802912fe 0x4008800f0006 0x2600a86b88007) (w 0x43a680010006 0x340038011017e 0x7dc00480008007 0x2800d0006)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h55 h59 h61 h67 h95 h107 h123 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577467 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4074 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z969 u67 67),(R u34 Z1922 34),Z3465⟩,⟨⟨Z342,(R Z4162 u120 120),Z342,Z342⟩,Z1182,Z2166,Z3774⟩,⟨Z610,(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3926⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 (R u65 Z1689 65) 98),(R (R Z2960 u123 123) u125 125),Z3998⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4094,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1012 82),Z1997,Z3540⟩,⟨(R u1 Z408 1),(R (R Z1233 u96 96) u120 120),Z2242,Z3829⟩,⟨Z634,Z1423,(R Z2644 u123 123),Z3944⟩,⟨Z793,(R Z1768 u43 43),(R u63 (R u61 Z3136 61) 63),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4124 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1072,Z2031,Z3615⟩,⟨(R Z484 u2 2),Z1282,(R (R Z2326 u111 111) u125 125),Z3866⟩,⟨Z663,Z1481,(R u61 Z2705 61),Z3962⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1826 98),(R u126 (R Z3228 u125 125) 126),Z4037⟩⟩,⟨⟨⟨Z310,Z4142,Z310,Z310⟩,(R u82 Z1120 82),(R u34 Z2128 34),Z3683⟩,⟨Z541,(R u82 Z1325 82),(R u126 Z2375 126),Z3906⟩,⟨Z718,Z1534,(R u126 Z2799 126),(R Z3979 u124 124)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1882,Z3395,(R Z4056 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4079,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z973 18),(R u98 Z1937 98),Z3491⟩,⟨(R Z349 u67 67),Z1189,(R u107 Z2211 107),Z3791⟩,⟨Z615,Z1394,(R u98 (R u82 Z2583 82) 98),(R Z3931 u112 112)⟩,⟨Z779,(R u34 Z1723 34),Z2968,Z4004⟩⟩,⟨⟨⟨Z185,Z4098,Z185,Z185⟩,Z1048,(R (R Z2009 u111 111) u119 119),Z3559⟩,⟨(R u1 Z420 1),Z1248,(R (R Z2275 u112 112) u124 124),Z3833⟩,⟨Z647,(R (R Z1445 u96 96) u124 124),Z2652,Z3948⟩,⟨Z797,(R u107 Z1780 107),(R u63 (R u61 Z3140 61) 63),Z4024⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4128,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1083 18),(R (R Z2062 u112 112) u120 120),Z3619⟩,⟨Z498,(R u18 Z1290 18),Z2330,Z3875⟩,⟨Z671,(R (R Z1497 u95 95) u125 125),Z2732,(R Z3966 u96 96)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1837 98),Z3320,Z4042⟩⟩,⟨⟨⟨Z317,(R Z4146 u120 120),Z317,Z317⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2135 34),Z3726⟩,⟨(R u107 Z548 107),Z1341,Z2453,Z3913⟩,⟨Z722,(R u126 Z1546 126),(R (R Z2881 u55 55) u64 64),Z3984⟩,⟨Z934,Z1892,Z3420,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4085 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z997 82),(R u98 Z1948 98),Z3498⟩,⟨Z378,Z1197,(R (R u107 Z2220 107) u123 123),Z3800⟩,⟨Z620,Z1400,(R (R Z2615 u55 55) u59 59),Z3935⟩,⟨Z784,(R u98 Z1732 98),(R u126 Z2998 126),(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4105 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1057,Z2014,Z3577⟩,⟨(R u65 Z446 65),Z1265,(R u61 Z2286 61),Z3849⟩,⟨Z652,(R u61 Z1456 61),Z2665,Z3953⟩,⟨Z814,(R u34 Z1801 34),(R u128 (R u126 Z3216 126) 128),Z4028⟩⟩,⟨⟨⟨Z275,(R Z4133 u112 112),Z275,Z275⟩,(R u18 Z1094 18),(R u107 Z2094 107),Z3635⟩,⟨Z512,(R u18 Z1302 18),Z2344,Z3897⟩,⟨Z690,Z1501,(R (R Z2747 u119 119) u125 125),Z3971⟩,⟨(R u82 Z902 82),Z1850,Z3327,(R Z4046 u120 120)⟩⟩,⟨⟨⟨Z328,(R Z4150 u124 124),Z328,Z328⟩,Z1158,(R u98 Z2151 98),Z3760⟩,⟨(R u107 Z557 107),(R (R Z1366 u31 31) u59 59),(R (R Z2460 u47 47) u64 64),Z3918⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R u61 Z2917 61),(R Z3988 u96 96)⟩,⟨Z941,Z1900,Z3437,(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4090,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1007 82),(R (R Z1982 u47 47) u55 55),Z3521⟩,⟨Z402,Z1211,Z2235,Z3817⟩,⟨Z630,Z1407,Z2623,Z3940⟩,⟨Z789,(R u98 Z1742 98),(R (R Z3093 u59 59) u64 64),(R Z4013 u124 124)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4109,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1064,Z2020,Z3589⟩,⟨(R u65 Z452 65),Z1273,Z2311,Z3861⟩,⟨Z657,(R u61 Z1467 61),Z2683,(R Z3957 u120 120)⟩,⟨Z830,(R u34 Z1811 34),(R u126 Z3220 126),(R Z4032 u124 124)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4137 u112 112) u120 120),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1108 82),(R u107 Z2106 107),Z3644⟩,⟨Z524,(R u82 Z1316 82),(R u126 Z2363 126),Z3902⟩,⟨Z709,Z1514,Z2753,Z3975⟩,⟨(R u82 Z909 82),Z1866,Z3337,Z4051⟩⟩,⟨⟨⟨Z335,(R Z4156 u124 124),Z335,Z335⟩,(R Z1178 u119 119),(R u98 Z2158 98),Z3764⟩,⟨Z588,Z1375,Z2537,Z3922⟩,⟨(R Z771 u95 95),(R u34 (R u1 Z1663 1) 34),Z2947,Z3992⟩,⟨Z961,(R u34 Z1910 34),Z3460,(R (R Z4070 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4075 u96 96) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,Z970,(R u34 Z1923 34),Z3467⟩,⟨⟨Z346,(R (R Z4163 u120 120) u124 124),Z346,Z346⟩,Z1184,(R u107 Z2198 107),Z3784⟩,⟨Z612,(R Z1391 u123 123),(R u34 (R u18 Z2560 18) 34),Z3927⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R u65 Z1692 65) 98),(R (R Z2961 u123 123) u125 125),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4095 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1023,(R (R Z2005 u111 111) u119 119),Z3542⟩,⟨(R u1 Z411 1),(R (R Z1234 u96 96) u120 120),(R Z2247 u43 43),Z3830⟩,⟨Z643,Z1428,(R (R Z2645 u119 119) u123 123),Z3945⟩,⟨Z794,(R Z1770 u43 43),(R u63 (R u61 Z3137 61) 63),Z4020⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4125,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1074,Z2041,Z3616⟩,⟨Z486,Z1285,(R Z2327 u125 125),Z3868⟩,⟨Z664,Z1490,(R u61 Z2708 61),Z3963⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1827 98),Z3317,Z4038⟩⟩,⟨⟨⟨Z314,Z4143,Z314,Z314⟩,Z1126,(R u34 Z2131 34),Z3684⟩,⟨(R u107 Z542 107),(R u82 Z1329 82),(R Z2377 u112 112),Z3908⟩,⟨Z719,(R u126 Z1535 126),(R Z2802 u120 120),Z3981⟩,⟨Z917,Z1886,Z3397,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4080,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z981 18),(R u98 Z1938 98),Z3493⟩,⟨(R Z352 u67 67),Z1190,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3792⟩,⟨Z616,Z1395,(R u98 (R u82 Z2586 82) 98),Z3932⟩,⟨Z780,(R u34 (R Z1729 u2 2) 34),Z2969,Z4006⟩⟩,⟨⟨⟨Z186,(R Z4099 u124 124),Z186,Z186⟩,Z1051,(R (R Z2010 u111 111) u119 119),Z3560⟩,⟨(R u1 Z423 1),Z1251,Z2276,Z3842⟩,⟨Z648,(R (R Z1446 u96 96) u124 124),Z2653,Z3949⟩,⟨Z804,(R u107 Z1789 107),(R (R u61 Z3149 61) u62 62),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4129 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1087 18),(R (R Z2063 u112 112) u120 120),Z3620⟩,⟨(R Z509 u66 66),(R u18 Z1293 18),Z2331,Z3881⟩,⟨Z677,(R Z1498 u125 125),Z2733,Z3967⟩,⟨(R u18 Z894 18),(R u98 Z1838 98),Z3321,Z4043⟩⟩,⟨⟨⟨Z318,Z4147,Z318,Z318⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2137 34),Z3745⟩,⟨Z550,Z1349,(R (R Z2456 u47 47) u64 64),(R Z3914 u120 120)⟩,⟨Z724,(R Z1547 u96 96),(R (R Z2883 u55 55) u64 64),Z3985⟩,⟨Z935,Z1893,Z3424,(R Z4061 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4086 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z998 82),Z1955,Z3500⟩,⟨Z384,Z1199,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3810⟩,⟨Z621,Z1401,(R (R Z2616 u55 55) u59 59),(R Z3936 u120 120)⟩,⟨Z785,(R u98 Z1735 98),(R Z3015 u124 124),(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4106,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1058,Z2016,Z3578⟩,⟨(R u65 Z447 65),Z1267,(R u61 Z2296 61),Z3854⟩,⟨Z653,(R u61 Z1457 61),Z2670,Z3954⟩,⟨(R (R Z826 u96 96) u112 112),(R u34 Z1802 34),(R u128 (R u126 Z3217 126) 128),Z4029⟩⟩,⟨⟨⟨Z287,(R Z4134 u112 112),Z287,Z287⟩,(R u18 Z1095 18),Z2096,Z3639⟩,⟨Z513,(R u18 Z1303 18),(R Z2354 u62 62),Z3899⟩,⟨Z692,Z1502,(R (R Z2748 u119 119) u125 125),(R Z3972 u112 112)⟩,⟨(R u82 Z903 82),Z1852,Z3328,Z4047⟩⟩,⟨⟨⟨Z329,Z4153,Z329,Z329⟩,Z1161,(R u98 Z2152 98),Z3761⟩,⟨(R Z559 u67 67),(R (R Z1367 u31 31) u59 59),Z2488,Z3919⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),(R u61 Z2919 61),Z3989⟩,⟨Z948,Z1901,Z3439,(R Z4066 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4091,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1009 82),(R (R Z1983 u47 47) u55 55),Z3524⟩,⟨Z404,Z1214,Z2236,Z3823⟩,⟨Z631,Z1412,Z2636,Z3941⟩,⟨Z790,(R u98 (R Z1745 u66 66) 98),(R (R Z3094 u59 59) u64 64),(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4110 u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1065,Z2021,Z3602⟩,⟨Z455,Z1274,Z2320,Z3862⟩,⟨Z658,(R Z1468 u31 31),(R (R Z2695 u120 120) u124 124),Z3958⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1812 34),(R u126 Z3221 126),Z4034⟩⟩,⟨⟨⟨Z300,(R Z4138 u112 112),Z300,Z300⟩,(R u82 Z1109 82),Z2109,Z3651⟩,⟨Z529,(R u82 Z1319 82),Z2364,(R Z3903 u96 96)⟩,⟨Z713,(R Z1525 u62 62),(R Z2778 u62 62),Z3976⟩,⟨(R u82 Z910 82),Z1877,Z3339,Z4052⟩⟩,⟨⟨⟨Z336,(R Z4158 u120 120),Z336,Z336⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2160 98),Z3765⟩,⟨Z590,Z1381,Z2538,Z3923⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1666 1) 34),Z2948,Z3993⟩,⟨(R Z964 u67 67),(R u34 Z1916 34),Z3462,(R Z4071 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4076 u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z971 18),(R u98 Z1932 98),Z3488⟩,⟨⟨(R Z347 u67 67),(R Z4165 u124 124),(R Z347 u67 67),(R Z347 u67 67)⟩,Z1186,(R u107 Z2200 107),Z3787⟩,⟨Z613,(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3928⟩,⟨Z777,(R u98 (R u65 Z1694 65) 98),(R (R Z2964 u123 123) u125 125),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4096 u120 120),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1025,(R Z2006 u111 111),Z3543⟩,⟨(R u1 Z414 1),Z1235,(R u107 Z2253 107),Z3831⟩,⟨Z645,(R (R Z1442 u96 96) u124 124),(R (R Z2646 u119 119) u123 123),(R Z3946 u96 96)⟩,⟨Z795,(R u107 Z1777 107),(R u63 (R u61 Z3138 61) 63),Z4021⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4126,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1075,Z2044,Z3617⟩,⟨Z489,Z1286,(R (R Z2328 u111 111) u125 125),Z3869⟩,⟨Z665,(R (R Z1495 u95 95) u125 125),(R u61 Z2709 61),Z3964⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1828 98),Z3318,Z4040⟩⟩,⟨⟨⟨Z315,Z4144,Z315,Z315⟩,Z1129,(R u34 Z2132 34),Z3686⟩,⟨Z544,(R u82 Z1331 82),Z2446,(R Z3909 u112 112)⟩,⟨Z720,(R u126 Z1536 126),Z2878,Z3982⟩,⟨Z922,Z1887,Z3399,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4083,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z983 18),(R u98 Z1942 98),Z3495⟩,⟨Z362,Z1191,(R (R u107 Z2218 107) u111 111),Z3794⟩,⟨Z618,Z1398,(R u98 (R u82 Z2587 82) 98),Z3933⟩,⟨Z781,(R u98 Z1730 98),(R Z2990 u62 62),Z4007⟩⟩,⟨⟨⟨Z187,(R Z4100 u124 124),Z187,Z187⟩,Z1052,Z2011,Z3572⟩,⟨(R u65 Z440 65),Z1260,(R u61 Z2284 61),Z3847⟩,⟨Z650,Z1447,Z2655,Z3951⟩,⟨Z805,(R Z1795 u67 67),(R u128 (R u126 Z3214 126) 128),Z4026⟩⟩,⟨⟨⟨Z255,Z4130,Z255,Z255⟩,(R u18 Z1088 18),(R u107 Z2091 107),Z3632⟩,⟨(R Z510 u66 66),(R u18 Z1297 18),Z2333,Z3895⟩,⟨Z680,(R (R Z1499 u95 95) u125 125),Z2736,Z3968⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),Z3324,Z4044⟩⟩,⟨⟨⟨Z319,Z4148,Z319,Z319⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2145 98),Z3756⟩,⟨(R u107 Z551 107),(R (R Z1363 u31 31) u59 59),(R (R Z2458 u47 47) u64 64),Z3915⟩,⟨(R (R Z747 u31 31) u47 47),Z1617,(R (R Z2884 u55 55) u64 64),Z3986⟩,⟨Z936,Z1894,Z3432,Z4062⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4087,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,(R u82 Z999 82),Z1958,Z3505⟩,⟨Z400,Z1200,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3813⟩,⟨Z622,Z1403,(R (R Z2619 u55 55) u59 59),Z3937⟩,⟨Z786,(R u98 Z1736 98),Z3091,Z4011⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4107,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1059,Z2017,Z3579⟩,⟨(R u65 Z449 65),Z1268,Z2307,Z3858⟩,⟨Z654,(R u61 Z1465 61),Z2671,Z3955⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 Z1803 34),(R u128 (R u126 Z3218 126) 128),(R Z4030 u120 120)⟩⟩,⟨⟨⟨Z288,(R Z4135 u112 112),Z288,Z288⟩,(R u82 Z1103 82),(R u107 Z2102 107),Z3641⟩,⟨Z517,(R u18 Z1306 18),(R u126 Z2361 126),Z3900⟩,⟨Z694,Z1503,(R (R Z2750 u119 119) u125 125),Z3973⟩,⟨(R u82 Z906 82),Z1854,Z3333,(R Z4048 u124 124)⟩⟩,⟨⟨⟨Z330,(R Z4154 u120 120),Z330,Z330⟩,(R Z1176 u95 95),(R u98 Z2154 98),Z3762⟩,⟨Z565,Z1369,Z2513,Z3920⟩,⟨Z751,(R (R Z1631 u31 31) u64 64),(R Z2936 u59 59),Z3990⟩,⟨Z950,Z1903,Z3445,(R Z4067 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4092,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1010 82),(R (R Z1984 u47 47) u55 55),Z3536⟩,⟨Z405,(R (R Z1230 u96 96) u120 120),Z2240,Z3826⟩,⟨Z632,Z1413,(R (R Z2641 u119 119) u123 123),Z3942⟩,⟨Z791,Z1746,(R (R Z3096 u59 59) u64 64),Z4017⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4111,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1069,Z2025,Z3613⟩,⟨Z459,Z1277,(R (R Z2323 u111 111) u125 125),Z3863⟩,⟨Z659,Z1478,(R (R Z2699 u120 120) u124 124),(R Z3959 u124 124)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1813 34),(R u126 Z3222 126),(R Z4035 u96 96)⟩⟩,⟨⟨⟨Z308,(R (R Z4139 u112 112) u124 124),Z308,Z308⟩,(R u82 Z1113 82),Z2115,Z3661⟩,⟨(R Z536 u43 43),(R u82 Z1322 82),(R u126 Z2365 126),Z3904⟩,⟨Z715,Z1532,(R u126 Z2787 126),(R Z3977 u120 120)⟩,⟨(R u82 Z912 82),Z1880,Z3341,Z4053⟩⟩,⟨⟨⟨Z340,Z4159,Z340,Z340⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2161 98),Z3769⟩,⟨Z595,(R Z1388 u95 95),Z2539,Z3924⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),Z2958,Z3994⟩,⟨(R Z966 u67 67),(R u34 Z1917 34),Z3463,(R Z4072 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4077 u96 96) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u18 Z972 18),(R u98 Z1936 98),Z3489⟩,⟨(R Z348 u67 67),Z1187,(R u107 Z2205 107),Z3789⟩,⟨Z614,(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3930⟩,⟨Z778,(R u98 (R u65 Z1695 65) 98),Z2965,Z4003⟩⟩,⟨⟨⟨Z184,Z4097,Z184,Z184⟩,Z1038,(R (R Z2008 u111 111) u119 119),Z3553⟩,⟨(R u1 Z417 1),Z1239,(R u107 Z2258 107),Z3832⟩,⟨Z646,(R (R Z1443 u96 96) u124 124),Z2647,Z3947⟩,⟨Z796,Z1778,(R u63 (R u61 Z3139 61) 63),Z4022⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4127,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1081 18),(R (R Z2061 u112 112) u120 120),Z3618⟩,⟨Z497,Z1288,Z2329,Z3872⟩,⟨Z666,(R (R Z1496 u95 95) u125 125),(R u61 Z2720 61),Z3965⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1836 98),Z3319,(R Z4041 u112 112)⟩⟩,⟨⟨⟨Z316,(R Z4145 u120 120),Z316,Z316⟩,Z1135,(R u34 Z2134 34),Z3688⟩,⟨(R u107 Z545 107),(R u82 Z1332 82),Z2448,Z3912⟩,⟨Z721,(R u126 Z1545 126),(R (R Z2880 u55 55) u64 64),Z3983⟩,⟨Z924,Z1888,Z3418,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4084,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z985 18),(R u98 Z1943 98),Z3496⟩,⟨Z377,Z1192,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3795⟩,⟨Z619,Z1399,Z2594,Z3934⟩,⟨Z783,(R u98 Z1731 98),(R u126 Z2997 126),Z4008⟩⟩,⟨⟨⟨Z194,Z4104,Z194,Z194⟩,Z1053,Z2013,Z3575⟩,⟨(R u65 Z443 65),Z1262,Z2285,Z3848⟩,⟨Z651,(R u61 Z1454 61),Z2664,(R Z3952 u112 112)⟩,⟨Z808,Z1799,(R u128 (R u126 Z3215 126) 128),Z4027⟩⟩,⟨⟨⟨Z262,(R Z4131 u124 124),Z262,Z262⟩,(R u18 Z1089 18),(R u107 Z2093 107),Z3633⟩,⟨(R Z511 u66 66),(R u18 Z1299 18),Z2342,Z3896⟩,⟨Z681,Z1500,Z2745,Z3969⟩,⟨(R u82 Z901 82),(R u98 Z1841 98),Z3325,Z4045⟩⟩,⟨⟨⟨Z320,(R Z4149 u124 124),Z320,Z320⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2148 98),Z3758⟩,⟨(R u107 Z554 107),(R (R Z1364 u31 31) u59 59),(R (R Z2459 u47 47) u64 64),(R Z3916 u124 124)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),Z2912,(R Z3987 u96 96)⟩,⟨Z940,Z1898,Z3434,(R Z4063 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4089,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1000 82),(R (R Z1979 u47 47) u55 55),Z3517⟩,⟨Z401,Z1202,Z2223,Z3816⟩,⟨Z628,Z1404,(R (R Z2620 u55 55) u59 59),(R Z3938 u124 124)⟩,⟨Z787,(R u98 Z1739 98),(R (R Z3092 u59 59) u64 64),Z4012⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4108,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1063,Z2019,Z3582⟩,⟨(R u65 Z450 65),Z1271,Z2309,Z3860⟩,⟨Z656,(R u61 Z1466 61),Z2673,Z3956⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1810 34),(R u128 (R u126 Z3219 126) 128),Z4031⟩⟩,⟨⟨⟨Z289,(R Z4136 u112 112),Z289,Z289⟩,(R u82 Z1107 82),(R u107 Z2103 107),Z3642⟩,⟨Z518,(R u18 Z1308 18),Z2362,Z3901⟩,⟨Z695,Z1512,(R (R Z2752 u119 119) u125 125),Z3974⟩,⟨(R u82 Z907 82),Z1856,Z3335,(R Z4050 u96 96)⟩⟩,⟨⟨⟨Z334,Z4155,Z334,Z334⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2157 98),Z3763⟩,⟨Z572,Z1370,Z2525,Z3921⟩,⟨Z755,Z1659,Z2946,Z3991⟩,⟨Z952,Z1905,Z3452,(R Z4069 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4093,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1011 82),Z1988,Z3539⟩,⟨Z406,(R (R Z1232 u96 96) u120 120),Z2241,Z3828⟩,⟨Z633,Z1415,(R (R Z2642 u119 119) u123 123),Z3943⟩,⟨Z792,Z1765,(R u63 (R u61 Z3135 61) 63),Z4018⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4112 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1070,Z2028,Z3614⟩,⟨(R Z483 u2 2),Z1280,(R (R Z2325 u111 111) u125 125),Z3864⟩,⟨Z660,Z1479,Z2700,Z3961⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1814 34),(R u126 Z3223 126),Z4036⟩⟩,⟨⟨⟨Z309,Z4141,Z309,Z309⟩,(R u82 Z1115 82),Z2117,Z3680⟩,⟨Z539,(R u82 Z1323 82),(R u126 Z2374 126),Z3905⟩,⟨Z716,(R u126 Z1533 126),(R u126 Z2788 126),Z3978⟩,⟨(R u82 Z914 82),Z1881,Z3359,Z4055⟩⟩,⟨⟨⟨Z341,(R Z4160 u124 124),Z341,Z341⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2163 98),Z3773⟩,⟨Z604,(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),(R Z3925 u96 96)⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),(R (R Z2959 u123 123) u125 125),Z3997⟩,⟨(R Z967 u67 67),(R u34 Z1918 34),Z3464,(R Z4073 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
