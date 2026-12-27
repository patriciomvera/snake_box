import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2401082 : Store4 := (node (node (node (node (node (lf 155659) (lf 12416622771) (lf 15638012073) (lf 128657893703776)) (node (lf 14027202705) (lf 1679561) (lf 8255332443) (lf 14027202705)) (node (lf 15100797081) (lf 53331750412305) (lf 131951059927056) (lf 15100797081)) (node (lf 129204227498123) (lf 4501428942383386017818) (lf 11677491246) (lf 129204227498123))) (node (node (lf 7305658333200028598407) (lf 12416622745) (lf 132507057873069) (lf 7305658333200028598407)) (node (lf 46731190542357) (lf 1646665) (lf 1056863) (lf 46731190542357)) (node (lf 1368227) (lf 132505178546321) (lf 131951596797976) (lf 1368227)) (node (lf 8707709976289488486540) (lf 14832853205) (lf 15033172022) (lf 8707709976289488486540))) (node (node (lf 918820095555379338) (lf 103366643826842) (lf 7449731119) (lf 918820095555379338)) (node (lf 50029859676187) (lf 120410416455883) (lf 3260709) (lf 50029859676187)) (node (lf 56628540153895) (lf 6241853525) (lf 10940039198) (lf 56628540153895)) (node (lf 62125695688721) (lf 6376054863) (lf 131953878499386) (lf 62125695688721))) (node (node (lf 113811198713999) (lf 12684992669) (lf 549502933931933746) (lf 113811198713999)) (node (lf 8043618172539944263826) (lf 14832771277) (lf 3342709) (lf 8043618172539944263826)) (node (lf 15637815465) (lf 53332287348821) (lf 12482723875) (lf 15637815465)) (node (lf 32439284441139) (lf 827491) (lf 15033172054) (lf 32439284441139)))) (node (node (node (lf 1335431) (lf 12685090997) (lf 4501501009324950700106) (lf 15704342629)) (node (lf 10134659219) (lf 1876173) (lf 8255135803) (lf 10134659219)) (node (lf 1286297) (lf 62128917192721) (lf 10200834072) (lf 1286297)) (node (lf 129205167022219) (lf 120960977617050) (lf 123156980039726) (lf 129205167022219))) (node (node (lf 900812294115631238) (lf 1515689) (lf 16175177901) (lf 900812294115631238)) (node (lf 17044108140563) (lf 15638012103) (lf 1007679) (lf 17044108140563)) (node (lf 10773348927599370633250) (lf 8855446076609772716176) (lf 95667980976156) (lf 10773348927599370633250)) (node (lf 4058562945784431820814) (lf 15101305037) (lf 15704342582) (lf 4058562945784431820814))) (node (node (lf 43431850270727) (lf 33539064504349) (lf 4722875450107926216784) (lf 43431850270727)) (node (lf 50031738740763) (lf 120410416439435) (lf 3277107) (lf 50031738740763)) (node (lf 56628540137479) (lf 14832836821) (lf 113260301500446) (lf 56628540137479)) (node (lf 132503030849709) (lf 436900847076180048) (lf 15704342595) (lf 132503030849709))) (node (node (lf 96217938911367) (lf 4228309039) (lf 1675403389523623988) (lf 96217938911367)) (node (lf 414347110381682700) (lf 44535523139655) (lf 83572547584016) (lf 414347110381682700)) (node (lf 32438747504683) (lf 48934106505241) (lf 1335382) (lf 32438747504683)) (node (lf 63225878470707) (lf 1941733) (lf 15704342614) (lf 63225878470707)))) (node (node (node (lf 89070240874630) (lf 9002857885867424759956) (lf 130307900137643) (lf 1876082)) (node (lf 10403111059) (lf 47834058006599) (lf 16443482301) (lf 10403111059)) (node (lf 15100747921) (lf 123709085573321) (lf 10201096216) (lf 15100747921)) (node (lf 8633913990596238000266) (lf 1810525) (lf 128654538260526) (lf 8633913990596238000266))) (node (node (lf 10403045515) (lf 4501284810151336230954) (lf 7584211047) (lf 10403045515)) (node (lf 47832447049751) (lf 1663051) (lf 576527829895462974) (lf 47832447049751)) (node (lf 1876137) (lf 63228026216531) (lf 10469687324) (lf 1876137)) (node (lf 96218744414351) (lf 8265136760400524181660) (lf 113262180548666) (lf 96218744414351))) (node (node (lf 25840603750411) (lf 12685107357) (lf 132507057856689) (lf 25840603750411)) (node (lf 120407194820755) (lf 981897982156300426) (lf 3342661) (lf 120407194820755)) (node (lf 95668720124038) (lf 14832803989) (lf 15369224222) (lf 95668720124038)) (node (lf 16174686383) (lf 15101305049) (lf 119860592590926) (lf 16174686383))) (node (node (lf 6420178585566483398790) (lf 1548473) (lf 2007273) (lf 6420178585566483398790)) (node (lf 8117414155484147122316) (lf 4058707078016750108686) (lf 9664118800) (lf 8117414155484147122316)) (node (lf 58827831861259) (lf 15101272217) (lf 1876131) (lf 58827831861259)) (node (lf 102266662445218) (lf 56631493189671) (lf 14630559834) (lf 102266662445218)))) (node (node (node (lf 13355835527) (lf 279253416822489110) (lf 129207784521898) (lf 131957099724906)) (node (lf 14161240211) (lf 56630687883271) (lf 16376365244) (lf 14161240211)) (node (lf 319523) (lf 132505178595473) (lf 123155503644696) (lf 319523)) (node (lf 15906218155) (lf 53332555767837) (lf 548918) (lf 15906218155))) (node (node (lf 13624369291) (lf 103916399648939) (lf 7449960527) (lf 13624369291)) (node (lf 86871553228934) (lf 50033081278475) (lf 3285391) (lf 86871553228934)) (node (lf 1026919682631073954) (lf 14631469267) (lf 10469818396) (lf 1026919682631073954)) (node (lf 96218677297294) (lf 6510338079) (lf 12483076154) (lf 96218677297294))) (node (node (lf 96216999387271) (lf 12685107357) (lf 132506990739632) (lf 96216999387271)) (node (lf 120409073868947) (lf 6241755211) (lf 3285391) (lf 120409073868947)) (node (lf 12416524455) (lf 423386749323591702) (lf 10604134430) (lf 12416524455)) (node (lf 16174686377) (lf 1859683) (lf 128656685744206) (lf 16174686377))) (node (node (lf 9731956877) (lf 614467) (lf 1908921) (lf 9731956877)) (node (lf 87421510402190) (lf 114363102445710) (lf 119856431841296) (lf 87421510402190)) (node (lf 96218878664843) (lf 67626206978131) (lf 933923) (lf 96218878664843)) (node (lf 3825639475) (lf 1908841) (lf 131956025983066) (lf 3825639475))))) (node (node (node (node (lf 9518817198302440800262) (lf 12685058227) (lf 1080992018976014504) (lf 131956428636256)) (node (lf 7674638247921714299016) (lf 1745097) (lf 8255332411) (lf 7674638247921714299016)) (node (lf 1302673) (lf 62127843434513) (lf 9664610320) (lf 1302673)) (node (lf 102816082649227) (lf 121510733373595) (lf 113261375242286) (lf 102816082649227))) (node (node (lf 13745036271623) (lf 1515701) (lf 15906726093) (lf 13745036271623)) (node (lf 954848893111279762) (lf 5973286983) (lf 1056831) (lf 954848893111279762)) (node (lf 1400995) (lf 8855446076609906966728) (lf 10201481240) (lf 1400995)) (node (lf 1433647) (lf 14832853197) (lf 827446) (lf 1433647))) (node (node (lf 918828891648401546) (lf 103366643761306) (lf 1974385) (lf 918828891648401546)) (node (lf 32437539397651) (lf 129206509478091) (lf 3326245) (lf 32437539397651)) (node (lf 30239724199943) (lf 14564368595) (lf 95668115193886) (lf 30239724199943)) (node (lf 62125695672337) (lf 6376054815) (lf 12483182650) (lf 62125695672337))) (node (node (lf 96217938911371) (lf 4228341815) (lf 549502933931802674) (lf 96217938911371)) (node (lf 8043618172539944263818) (lf 15906513101) (lf 3252619) (lf 8043618172539944263818)) (node (lf 15637881001) (lf 48934106603545) (lf 12483584058) (lf 15637881001)) (node (lf 63225610018867) (lf 958565) (lf 827478) (lf 63225610018867)))) (node (node (node (lf 1204363) (lf 16443187381) (lf 4501501009324950700074) (lf 15705350250)) (node (lf 10403094675) (lf 1876181) (lf 13946292525157864652858) (lf 10403094675)) (node (lf 1286289) (lf 123709085573325) (lf 95667712540696) (lf 1286289)) (node (lf 6862972516324592599178) (lf 120960977551514) (lf 11677769774) (lf 6862972516324592599178))) (node (node (lf 2885787659) (lf 1515673) (lf 15906480301) (lf 2885787659)) (node (lf 30238650343447) (lf 14564335817) (lf 909407) (lf 30238650343447)) (node (lf 1384611) (lf 1728595) (lf 10469425180) (lf 1384611)) (node (lf 4058562945234340462606) (lf 15101304989) (lf 16107044918) (lf 4058562945234340462606))) (node (node (lf 25840603766799) (lf 33539064438813) (lf 4169459615997977296944) (lf 25840603766799)) (node (lf 102815008792731) (lf 129206509461643) (lf 3178821) (lf 102815008792731)) (node (lf 96218610196615) (lf 16443449557) (lf 10603905054) (lf 96218610196615)) (node (lf 11879702697) (lf 576514084926357592) (lf 16107044931) (lf 11879702697))) (node (node (lf 113810124955783) (lf 4228309023) (lf 2007253) (lf 113810124955783)) (node (lf 12684861595) (lf 4058707078566841499718) (lf 85771570872336) (lf 12684861595)) (node (lf 58827831877675) (lf 15101272277) (lf 14630469667) (lf 58827831877675)) (node (lf 63225878437907) (lf 2007269) (lf 16107044950) (lf 63225878437907)))) (node (node (node (lf 2582715319200744800263) (lf 279253966913945638) (lf 129758144512202) (lf 15704342630)) (node (lf 12013723795) (lf 56630687899719) (lf 15906611389) (lf 12013723795)) (node (lf 1843353) (lf 132505178595529) (lf 113259898847256) (lf 1843353)) (node (lf 4094009387) (lf 53332555816989) (lf 131953073193006) (lf 4094009387))) (node (node (lf 11476787339) (lf 4501284810151336230938) (lf 7584211023) (lf 11476787339)) (node (lf 86871620378770) (lf 50033081294923) (lf 8657969249) (lf 86871620378770)) (node (lf 1482925) (lf 50033618214931) (lf 119857237147676) (lf 1482925)) (node (lf 96768768688294) (lf 6510338139) (lf 12482953274) (lf 96768768688294))) (node (node (lf 25840603750407) (lf 1548475) (lf 132507057660081) (lf 25840603750407)) (node (lf 102815008776331) (lf 1053955576194228362) (lf 3162443) (lf 102815008776331)) (node (lf 1384489) (lf 9003002018649834406036) (lf 10604036126) (lf 1384489)) (node (lf 11879686289) (lf 15101305041) (lf 123159127523406) (lf 11879686289))) (node (node (lf 7600770206283894702214) (lf 1548465) (lf 2007257) (lf 7600770206283894702214)) (node (lf 1302559) (lf 114912858300559) (lf 102264245534736) (lf 1302559)) (node (lf 90068884478223274941366282) (lf 14564270233) (lf 1335398) (lf 90068884478223274941366282)) (node (lf 98968060313746) (lf 495453140528414790) (lf 15369715802) (lf 98968060313746)))) (node (node (node (lf 11208417415) (lf 1515577) (lf 1941613) (lf 15704408170)) (node (lf 14161436819) (lf 113812943986823) (lf 15839494332) (lf 14161436819)) (node (lf 352291) (lf 132506252353741) (lf 10201374744) (lf 352291)) (node (lf 12685025453) (lf 123709890978005) (lf 13825065014) (lf 12685025453))) (node (node (lf 13624500363) (lf 103916399583387) (lf 7449960495) (lf 13624500363)) (node (lf 7969822186296669536392) (lf 58829174300683) (lf 3350935) (lf 7969822186296669536392)) (node (lf 1368103) (lf 14228807826) (lf 128653330300956) (lf 1368103)) (node (lf 1450033) (lf 6376087639) (lf 15369453626) (lf 1450033))) (node (node (lf 113809185431687) (lf 1548469) (lf 132506990543024) (lf 113809185431687)) (node (lf 120409073868939) (lf 14027432139) (lf 3178869) (lf 120409073868939)) (node (lf 15637749927) (lf 423386749323493398) (lf 11678277678) (lf 15637749927)) (node (lf 16174686353) (lf 63229100089443) (lf 131955220676686) (lf 16174686353))) (node (node (lf 11879456911) (lf 680003) (lf 16443580633) (lf 11879456911)) (node (lf 1302685) (lf 113813011087502) (lf 123154966773776) (lf 1302685)) (node (lf 129204361732267) (lf 4501428942933745877066) (lf 1335410) (lf 129204361732267)) (node (lf 7852171315) (lf 16175145161) (lf 14630666330) (lf 7852171315))))) (node (node (node (node (lf 1138823) (lf 12148170901) (lf 1925227) (lf 15033319520)) (node (lf 1204243) (lf 1876169) (lf 8255266907) (lf 1204243)) (node (lf 15100797073) (lf 62128917192781) (lf 85772107743256) (lf 15100797073)) (node (lf 129205167055019) (lf 120410684874907) (lf 11677646894) (lf 129205167055019))) (node (node (lf 92919001391241) (lf 12416622745) (lf 15906726061) (lf 92919001391241)) (node (lf 954862087519273109) (lf 14027399367) (lf 1007727) (lf 954862087519273109)) (node (lf 1466531) (lf 8265082710607389065360) (lf 86871887822876) (lf 1466531)) (node (lf 4058562945784431853606) (lf 14832853149) (lf 1876022) (lf 4058562945784431853606))) (node (node (lf 918828892453707914) (lf 102816283967642) (lf 70926084153425) (lf 918828892453707914)) (node (lf 32437539397643) (lf 129207314784459) (lf 3162411) (lf 32437539397643)) (node (lf 56628540203047) (lf 14832804051) (lf 10603642910) (lf 56628540203047)) (node (lf 11879702701) (lf 6375989279) (lf 14630469699) (lf 11879702701))) (node (node (lf 113810124955787) (lf 4228341807) (lf 549502383035138098) (lf 113810124955787)) (node (lf 8043618171440365453450) (lf 15906611405) (lf 3162491) (lf 8043618171440365453450)) (node (lf 8560118009301034123400) (lf 53332287348809) (lf 13825761358) (lf 8560118009301034123400)) (node (lf 63225878454323) (lf 1876195) (lf 1876054) (lf 63225878454323)))) (node (node (node (lf 1335435) (lf 12685058197) (lf 4501501009324950503466) (lf 16108003440)) (node (lf 12013707411) (lf 125358554317000) (lf 16443613405) (lf 12013707411)) (node (lf 1843357) (lf 132505178595533) (lf 10200989720) (lf 1843357)) (node (lf 8633913991695816810658) (lf 990912328639266970) (lf 15369355310) (lf 8633913991695816810658))) (node (node (lf 5033517067) (lf 12416524441) (lf 8855504637150434525356) (lf 5033517067)) (node (lf 47830836387863) (lf 15638077641) (lf 909375) (lf 47830836387863)) (node (lf 1417385) (lf 50033618231379) (lf 102265050841116) (lf 1417385)) (node (lf 97318524510375) (lf 14832803997) (lf 933942) (lf 97318524510375))) (node (node (lf 43432789811215) (lf 12685107381) (lf 4722875450107926020144) (lf 43432789811215)) (node (lf 120409073885339) (lf 129207314768011) (lf 3260741) (lf 120409073885339)) (node (lf 95668787273890) (lf 14564368533) (lf 119857371365406) (lf 95668787273890)) (node (lf 132503030849705) (lf 576514084926357584) (lf 933955) (lf 132503030849705))) (node (node (lf 113811198697607) (lf 4228243487) (lf 2007221) (lf 113811198697607)) (node (lf 14832345243) (lf 4058707078566841499662) (lf 86871082516496) (lf 14832345243)) (node (lf 32438747488267) (lf 14564368537) (lf 14631067738) (lf 32438747488267)) (node (lf 92487031319405306755432466) (lf 57731273252903) (lf 933974) (lf 92487031319405306755432466)))) (node (node (node (lf 10134610055) (lf 279253966913945622) (lf 129758144512170) (lf 16107044966)) (node (lf 14161207443) (lf 56630687948871) (lf 16376496348) (lf 14161207443)) (node (lf 1843345) (lf 114912858284177) (lf 10201251864) (lf 1843345)) (node (lf 11879686315) (lf 51133398294557) (lf 11677876270) (lf 11879686315))) (node (node (lf 13624270987) (lf 4501284810151336165402) (lf 7584210991) (lf 13624270987)) (node (lf 83573018345606) (lf 58829979623499) (lf 3162371) (lf 83573018345606)) (node (lf 1876141) (lf 63228026183699) (lf 123155772080156) (lf 1876141)) (node (lf 96768768688270) (lf 6510338135) (lf 119859250413626) (lf 96768768688270))) (node (node (lf 43433863667727) (lf 12685107381) (lf 132506789224625) (lf 43433863667727)) (node (lf 120407194820747) (lf 1053962173263995018) (lf 3318163) (lf 120407194820747)) (node (lf 3825541159) (lf 52232641470487) (lf 128653464518686) (lf 3825541159)) (node (lf 16174686381) (lf 15101272273) (lf 15369617486) (lf 16174686381))) (node (node (lf 7600842263877932630150) (lf 1515697) (lf 2007225) (lf 7600842263877932630150)) (node (lf 10671579287) (lf 114363102478534) (lf 113259361976336) (lf 10671579287)) (node (lf 90068884532266470469812234) (lf 1008925627771322520) (lf 15704809578) (lf 90068884532266470469812234)) (node (lf 102266595197074) (lf 495453140528414758) (lf 14630568026) (lf 102266595197074)))) (node (node (node (lf 13355901063) (lf 31339772813337) (lf 16175177963) (lf 16107061360)) (node (lf 7748434236364146507923) (lf 13826064583) (lf 1056891) (lf 7748434236364146507923)) (node (lf 417827) (lf 132506252353737) (lf 10201382936) (lf 417827)) (node (lf 15906250925) (lf 123709890977997) (lf 704566) (lf 15906250925))) (node (node (lf 15944059559947) (lf 102816351084699) (lf 7449927759) (lf 15944059559947)) (node (lf 1269787) (lf 58829979607051) (lf 3178789) (lf 1269787)) (node (lf 30239724216359) (lf 1744981) (lf 131951865233436) (lf 30239724216359)) (node (lf 62125695688749) (lf 6376087631) (lf 12483084346) (lf 62125695688749))) (node (node (lf 96217938927759) (lf 1548461) (lf 132506722107568) (lf 96217938927759)) (node (lf 6862900449933387776138) (lf 14832738507) (lf 3277173) (lf 6862900449933387776138)) (node (lf 12416589993) (lf 423386199232135190) (lf 442403) (lf 12416589993)) (node (lf 8855234388183685070992) (lf 106993846205060452603936802) (lf 13825359950) (lf 8855234388183685070992))) (node (node (lf 14026940559) (lf 811075) (lf 134155989614776) (lf 14026940559)) (node (lf 10671562897) (lf 1712209) (lf 9664512016) (lf 10671562897)) (node (lf 102815948431499) (lf 4501428942933745877018) (lf 11677384750) (lf 102815948431499)) (node (lf 4094107701) (lf 16175145129) (lf 15369764960) (lf 4094107701))))) (node (node (node (node (lf 1204359) (lf 16443154611) (lf 58830516477995) (lf 1876070)) (node (lf 3025491222364862709779) (lf 1745101) (lf 8255266875) (lf 3025491222364862709779)) (node (lf 1843359) (lf 62127843418129) (lf 86871619387416) (lf 1843359)) (node (lf 129204361715851) (lf 120960977617098) (lf 119858445107246) (lf 129204361715851))) (node (node (lf 900803498022609030) (lf 12416524441) (lf 16175177933) (lf 900803498022609030)) (node (lf 1237015) (lf 14564270279) (lf 1007711) (lf 1237015)) (node (lf 1859747) (lf 8855378520966094717072) (lf 10940022812) (lf 1859747)) (node (lf 4058562945784431853582) (lf 15101305045) (lf 835638) (lf 4058562945784431853582))) (node (node (lf 1171471) (lf 1548349) (lf 70926084153393) (lf 1171471)) (node (lf 50031738724379) (lf 129207314800843) (lf 3244331) (lf 50031738724379)) (node (lf 56628003266567) (lf 16443416787) (lf 102265185058846) (lf 56628003266567)) (node (lf 97318524526737) (lf 1843297) (lf 15033172035) (lf 97318524526737))) (node (node (lf 113811198697611) (lf 4228341791) (lf 2007157) (lf 113811198697611)) (node (lf 1286173) (lf 1695823) (lf 3187075) (lf 1286173)) (node (lf 1400875) (lf 53332287348761) (lf 704547) (lf 1400875)) (node (lf 32439284424723) (lf 1908965) (lf 835670) (lf 32439284424723)))) (node (node (node (lf 1335443) (lf 16443220149) (lf 4501501008774590709802) (lf 933989)) (node (lf 14161191059) (lf 1630279) (lf 16443613373) (lf 14161191059)) (node (lf 1253521) (lf 114912858316945) (lf 102264782405656) (lf 1253521)) (node (lf 8633859947400709554314) (lf 120410617757850) (lf 11677777966) (lf 8633859947400709554314))) (node (node (lf 2730307288387953983499) (lf 1531963) (lf 7584211051) (lf 2730307288387953983499)) (node (lf 47832447000599) (lf 15638143177) (lf 778303) (lf 47832447000599)) (node (lf 1482921) (lf 63228026200147) (lf 113260167282716) (lf 1482921)) (node (lf 97318524510351) (lf 14832738461) (lf 12482797626) (lf 97318524510351))) (node (node (lf 43433863553039) (lf 12685107373) (lf 132507057856721) (lf 43433863553039)) (node (lf 102815008776339) (lf 1053962173398221003) (lf 3293509) (lf 102815008776339)) (node (lf 92370185240710) (lf 16443482325) (lf 123155906297886) (lf 92370185240710)) (node (lf 11879702673) (lf 576514084926324816) (lf 13825130574) (lf 11879702673))) (node (node (lf 113811198828687) (lf 12685090993) (lf 16443416757) (lf 113811198828687)) (node (lf 14832345229) (lf 4058707078566841466894) (lf 95667175669776) (lf 14832345229)) (node (lf 58827831894059) (lf 15101272265) (lf 15033720928) (lf 58827831894059)) (node (lf 102816485367955) (lf 61029808365639) (lf 123159932829786) (lf 102816485367955)))) (node (node (node (lf 11208351879) (lf 279253966913847318) (lf 129758144315562) (lf 933990)) (node (lf 12013756563) (lf 56630151012359) (lf 16376496316) (lf 12013756563)) (node (lf 1008893188419813520) (lf 132506252353743) (lf 119856968712216) (lf 1008893188419813520)) (node (lf 12684992683) (lf 51133398229021) (lf 12482723894) (lf 12684992683))) (node (node (lf 11476885643) (lf 4501284809600976371738) (lf 7449960551) (lf 11476885643)) (node (lf 86871620378758) (lf 58829979639883) (lf 3187075) (lf 86871620378758)) (node (lf 1876149) (lf 120410819158163) (lf 15369207836) (lf 1876149)) (node (lf 96768768655502) (lf 6510338127) (lf 123157785346106) (lf 96768768655502))) (node (node (lf 96216999387275) (lf 12685107373) (lf 132506990739664) (lf 96216999387275)) (node (lf 120409073901723) (lf 1679437) (lf 3162467) (lf 120409073901723)) (node (lf 11879653543) (lf 423386749323591750) (lf 131951999451166) (lf 11879653543)) (node (lf 11879653521) (lf 123709823844560) (lf 13825261646) (lf 11879653521))) (node (node (lf 360314359609671692) (lf 12617973936) (lf 1908953) (lf 360314359609671692)) (node (lf 10671579279) (lf 114363102478478) (lf 9664380944) (lf 10671579279)) (node (lf 102816082665643) (lf 1794139) (lf 16107462768) (lf 102816082665643)) (node (lf 1482805) (lf 495452590436827174) (lf 128657491050586) (lf 1482805)))) (node (node (node (lf 13356032135) (lf 31339772715033) (lf 132507057873101) (lf 13356032135)) (node (lf 15944596496403) (lf 13423403142) (lf 1056879) (lf 15944596496403)) (node (lf 811043) (lf 123709085524113) (lf 128653061865496) (lf 811043)) (node (lf 15906349229) (lf 15101305051) (lf 14630469686) (lf 15906349229))) (node (node (lf 24740957921293) (lf 103366643826858) (lf 7449927727) (lf 24740957921293)) (node (lf 32437673631771) (lf 99740291179273090748661770) (lf 3227941) (lf 32437673631771)) (node (lf 56628003282983) (lf 7852433491) (lf 10469916700) (lf 56628003282983)) (node (lf 62125695688745) (lf 6376087583) (lf 128655343566906) (lf 62125695688745))) (node (node (lf 113810124972175) (lf 1548445) (lf 549502933931933778) (lf 113810124972175)) (node (lf 8043492070650799079562) (lf 15906480331) (lf 3309941) (lf 8043492070650799079562)) (node (lf 11879653513) (lf 1777753) (lf 1335350) (lf 11879653513)) (node (lf 1466419) (lf 15302680738) (lf 14630469718) (lf 1466419))) (node (node (lf 11879456905) (lf 11953940565911115726914) (lf 8255332459) (lf 11879456905)) (node (lf 1302681) (lf 62128917192783) (lf 128652524994576) (lf 1302681)) (node (lf 129205167038635) (lf 4501428942933745811482) (lf 102266258800686) (lf 129205167038635)) (node (lf 7852204085) (lf 132506789159081) (lf 15033221216) (lf 7852204085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x187e27d81c10b11 0xbfc21983b705d5 0x10c421985d68c43 0x1896155828c8c47) (w 0x189e17d82a505ed 0x18a630a84350b1d 0x18a4218843f0b25 0x18ae02581a68c53)) (q (w 0xbda316c03300e1 0x3242de462f861e 0xc2427e46318bea 0x12c27e46338c2a) (w 0x18de16383868c6b 0xc3e18783150519 0x69218ac1850371 0xc241e74639828a))) (q (q (w 0x10bc21b86148c77 0xecc1da85de8c7b 0x17841dd85ee8c7f 0x5bc0d3463f8c7e) (w 0x6d401a84168c83 0x65c0cc84968c87 0x191e20e84568c8b 0x14cc29782c70a75)) (q (w 0x192e20e84128c93 0x42326c2210271 0x1bc2cd464f8ad2 0xee41e646518afa) (w 0x19561dd854c8ca7 0x4232bc2630a8d 0x15bc008456d8ada 0x158e2b180108cb3)))) (q (q (q (w 0x130c13f84bb09a1 0x196e1d3828c89a3 0x89c326465d8752 0x197e0f485448c9b) (w 0x198632c80650ba5 0x15a42e780650021 0x1782330c661076a 0x1984331c3b70782)) (q (w 0x174c03785888cc3 0x199e10d82168ccb 0xed42e7806f0b09 0x2c07046658cca) (w 0xc2c14640e181c6 0x15241e185ce81c7 0xf141e0854a8cd3 0x15c400846698cd2))) (q (q (w 0xfa41f584948ae3 0x19b60f482188cd7 0xa322afc55f0021 0x1bc07c466f8746) (w 0x9340e581388ce3 0x16cc2f285690b0a 0x1bc0da46738336 0x7b425c84c88ceb)) (q (w 0x15a409c41ed8982 0x132c13f44b98bca 0x48c092823e8983 0xfa41f584968993) (w 0x1326264864d0cef 0x19362ab84330a91 0x12ee09484bb0985 0x153a261c0950711))))) (q (q (q (q (w 0x8fa33cc3c3076a 0x19ee1278277032a 0x3e233ec2530481 0xed42d9467f81ae) (w 0x18c07c46818b6e 0x61420b468381a6 0x1a1e0e882768d0b 0x160a344c33106f9)) (q (w 0xf0c2c2468b85de 0xf0c2f2468d8a86 0xf142a1468f8aa2 0x19542a546918b06) (w 0xf0c1df85de8cab 0xb241c346558caa 0x185c19885f48d27 0x156e2ad80108d2b))) (q (q (w 0x152a2b2c5650021 0x1a5e33c85e10772 0x1a662ac83db0aa9 0x1a6e03381830369) (w 0x117234ec26d0351 0x10c430c469f82b6 0x2fc29c46a1886e 0x1172351c5bd0aa6)) (q (w 0x164a352c2ab055e 0x1642353c6190876 0x10be3538435085e 0x1a9e2c4843b0c01) (w 0x1aa60cb819f082d 0x1aae14182870651 0x8ca356c16f0469 0xb7416946af83d2)))) (q (q (q (w 0x17d2358c389071e 0x1182359c59f028a 0x69a35ac4a703d2 0x70422646b78376) (w 0x80410482408d73 0x9140cb818e8d77 0x35c03286bd8482 0xf0433c863f0ba6)) (q (w 0x139c25a46798ade 0x4a400184bd0d7f 0x7a433c85b68d83 0x19940d185e103be) (w 0x18142d086970cc6 0x129c1aa84648cf3 0x12d400143558432 0xa9414f44b5896e))) (q (q (w 0x1400580b4896f 0x93c0ca82768d87 0x8640f485ec8d8b 0x1b2636180f88d8f) (w 0x3e2365c01d05f1 0x1b22261c0d10986 0x12dc17b46c981aa 0x6540c844b785f6)) (q (w 0x1612366c1b9036e 0x6e2367c5e7028a 0x1b3636681210246 0x532207c3db081d) (w 0xf6c35a414d8242 0x1b46189828c8d6b 0xf7a369c1450355 0x106236ac12707ca)))))) (q (q (q (q (q (w 0xbea36bc0370072 0xd420c46d9858e 0xed42e746db8066 0x18fc16386dd8ba6) (w 0x107420a46df8cc6 0x7a433e85b48dc3 0x7c0db46e383be 0x1b9e0c281b48dcb)) (q (w 0x1ba623382470931 0x1132375c41d0929 0x1b5420c46ed8836 0x69a378c6df0ddf) (w 0x9040c546f38382 0x1b5420984250926 0x1984007809b0de2 0x1ac037838f0716))) (q (q (w 0x18fc36f80f700ca 0x44372818a8cc3 0xe2c26186c901ae 0xca41d080fd0102) (w 0x109420e8423051a 0x1064209812307d2 0x3f617d82f7054a 0x3f2337c3a10cdd)) (q (w 0x18fc36f86610daa 0x198633186dc81fb 0x12ac36940fd81fa 0x3f434b46c9895e) (w 0x193c1da865881fb 0x5140d446dd803a 0x1b9612982428dbf 0x852378c0ab0429)))) (q (q (q (w 0x81c24c46f583d2 0x126c10784948def 0x6640ce81b48df3 0x65c0cd81b48df7) (w 0x6d237dc6fb0936 0xdc0dc46fd82ae 0x96c24c46ff8d9a 0x1c0e0b7840c8e03)) (q (w 0x1612382c32b08c9 0x7c12386ff0d5a 0xd1c32786810932 0xcec05e80d501ae) (w 0x19bc1c384c30716 0x12bc25385e90bca 0xa9431f869701fa 0x1c1e33082fb05ee))) (q (q (w 0x91c37f86ad0b11 0x443408499003e 0x2f406a80d7068e 0xe1c261838b0676) (w 0x15bc2fe86010cde 0xbdc1528707076a 0x3f425784a705f6 0x1ab6330863f0d2e)) (q (w 0xac425584a7081d 0x16240b785ff0d5a 0x1a0407e86010dfe 0x18fc34b80f901ae) (w 0x4436e801f0c0a 0xb242b786970986 0x103e356863f0cc2 0xd1c383c2530931))))) (q (q (q (q (w 0x130c06b83890676 0x6d438185888987 0x67c0c8842d08a6 0x129c24c84950836) (w 0xb2416082b10956 0x17f42b7863f0d5a 0x103c17c80fd0c02 0xcea207c6810cc2)) (q (w 0x1ad42ff4703868e 0x1a0420784670b42 0x18fc34b86050986 0x103e07e83b50c02) (w 0x4ec0a286cd0b11 0x17fc30281e90432 0x29c07e82c9095e 0x103c1c180f90b42))) (q (q (w 0x198431f86970d5a 0xbe2261c681076a 0x66436e842d0626 0x124c12082430126) (w 0x198416482c101fa 0x3e41da85fd0cde 0x18fc356840f0706 0x125a35ac4c30d2e)) (q (w 0x1ad4261870984a6 0x24c10381f28d6b 0x130c35a84910482 0x15bc207838301f2) (w 0x1ab431f8697076a 0x130e229842c881f 0x81c0c78497036e 0x6c17c81f30266)))) (q (q (q (w 0x90c04980110dba 0xb2416080fd0482 0x15a406b80f90bca 0x198431f86970d5a) (w 0x1b3a2b7c253081e 0x12bc363813b0d9a 0x29c2b7868101fa 0x18fc33082c90b3a)) (q (w 0x126a35ac40f0d5a 0x8d420682470836 0x12ae25784ab094e 0xbe409c84c30df1) (w 0x1bec0da801f0296 0x59c0b785850dfe 0x12ac2b485e50bd2 0x2f406883830022))) (q (q (w 0x15bc34086b501f2 0xb2420785e90ad2 0x198435682b10582 0x52e34b80fd0c7e) (w 0x59c0b786e50b65 0x3f42f486630cca 0x15a4035801101a2 0x18fc0a5866100ca)) (q (w 0x1b242ce440f8d2e 0x52c3318665008e 0x103e20785e70d2e 0x19e430283db06a9) (w 0x52c33284af028a 0xed430086970782 0xed42d080fd081e 0x139c26940fd881e))))))) (q (q (q (q (q (q (w 0xd5605782148297 0x103c1da80fd0bfd 0x103e18b83d681fb 0x1af2255c2c7071d) (w 0x1262269c2450246 0xe222b4c25308d6 0x6c07c456f873e 0xe74146463f80d6)) (q (w 0x198e1ce83868cc3 0xbda332c3490519 0x19741eb467980de 0x1a5e1b7828c8d03) (w 0x118a330c39b0cc1 0xc4407146ad83d2 0x1ad603782fa81c7 0x132a35ec31705e9))) (q (q (w 0xe13f80030d7e 0x7860f081e70d81 0xa32095c12b0021 0x7040d444cb863a) (w 0x134409446bf89ee 0xd2e1a5849489a3 0xe2a364c16103b9 0xbd2367c3a3058a)) (q (w 0xd9c1e546dd858e 0x126237cc4a7093a 0x12c27846fb873e 0x7b409446ff8afa) (w 0x129e253835883db 0x1a22385c3910795 0xae400146898912 0x2fc11a42b38566)))) (q (q (q (w 0xe1c01c82d28573 0x35c120470d8712 0x9b42cb85450e1f 0x76422c471184ca) (w 0x1c56064837e8e27 0xe199832d0005 0x132a196c36b0d2d 0x3041bf431b8636)) (q (w 0x8fa199c485056e 0xd6a265c207041e 0x6e234bc0ad06ce 0xc417b46fd8dfa) (w 0x18a425847178072 0x1c6e21184128e33 0xd6a38ec2ff0891 0x2c41ad471f815e))) (q (q (w 0x163c21e84b08e43 0xe4c12c85288e47 0x1c9e135857c8e4b 0xf32378c26b0de1) (w 0x134345472985fa 0x40417e84ef0a86 0x4062c183d70222 0xbd2088c29505d5)) (q (w 0xc5c395c2f70032 0x1cbe0ec82768e5b 0x1cc617a872b053d 0x1c72399c0c906f9) (w 0xa541ab471d8966 0x9ac083854286af 0x1cde15884188e6b 0xa3407182c30e61))))) (q (q (q (q (w 0x198e16286628e73 0xbb2267c4cf04fd 0x134177473b809a 0x1cfe06d838e8e7b) (w 0x1c52310c2950c41 0xa541f947158912 0x1224063837e87e7 0x104c01d82d08e83)) (q (w 0x1c9c2a14743882a 0x1d161d384948e4f 0x18da3a3c24704ed 0x3041be47498736) (w 0x54609081508e97 0x62a0f9c12503e5 0x48c0c6418b8246 0x6460918190831b))) (q (q (w 0x53a0c7c123031d 0x4940fa414f8242 0x7c609281f083eb 0x100a216c3e90859) (w 0x49c1ef440387ce 0x5ce08d817287bf 0x5d215fc279057d 0xf8c23441758236)) (q (w 0x47e08f83dc88d3 0x18ea1eec3e90985 0x94c26444c38966 0x18ee13186c68993) (w 0x852363c2630431 0xed41ad474d84d6 0xace13c82b28e9f 0x1a5a15cc2670571)))) (q (q (q (w 0x9ec00143b98772 0x9ee1d9837c8007 0x1c7a34bc3c50e79 0x1a44345471f86ce) (w 0x12f625e81288d17 0x9fa094c4bf0251 0x1394245427f899a 0x12fe27384d68917)) (q (w 0x122a262c4e70989 0x138c094448b89ce 0x9fe26c827e8253 0x42266c4d5099d) (w 0x49c00841218242 0x48e0918010824f 0x42092c1250021 0x15cc00844cf8a82))) (q (q (w 0x135e2bd801089ab 0x4226cc5770021 0x15d400844e38a4e 0x2600481388023) (w 0x4e2006c00d0271 0x9f408f400f801e 0xb8c1ee411f87c2 0x9f613487108273)) (q (w 0x1c821eec3bf0e29 0xeec34444e58786 0x149e057835c89cf 0x4422a0c7350af9) (w 0x4922b9c437056e 0x12c22bac00d0012 0xadc1bd4577886e 0x1a2601b818e8af7)))))) (q (q (q (q (q (w 0x1a46005809909a5 0x196a388c2c10e61 0x2c43a6465b8b1a 0x1c8621c84b08e2b) (w 0xbe417a803505a9 0x12640cf842c8e6b 0x1cee181873a8e7b 0x3400780090ab5)) (q (w 0x1d46129849a8e9b 0x12c23a3c21b0e8d 0x117a3a9c0ad094e 0xa5c177475587b6) (w 0x150a024c43d0092 0x8a43a642978e96 0xa5a3a5c58d0446 0x31c1be4297820e))) (q (q (w 0x112620d84488eaf 0x41c2a180ad06b1 0x1d6e00b81208eb3 0xd5a3aec4810961) (w 0xf6c20443578662 0x1c5c395855a8813 0x11fc3904385870a 0x41c34647218b22)) (q (w 0xcc4293850a8d1b 0x161421e82950202 0x196c2c1858f0afa 0x161c2c6828d06d6) (w 0x1cf424a41018b2a 0x103c38c452788d6 0x16542c384810202 0x1634146836b0cb6)))) (q (q (q (w 0x11ac24a41018a82 0x120c2b4857e8e33 0x163c2c1843d0962 0x1b5c11d818a8e7b) (w 0x10b4163838b0832 0x11ac24c8495033e 0x4041ef873d081e 0xdac32d85950a82)) (q (w 0x406346858d051a 0xdea0cfc20f0935 0xb74209420f8902 0x1a362c6874c8cb7) (w 0x126a39ec3010791 0x1022392c3910e4a 0x106c20e8591056e 0xeb41d7828c8e9b))) (q (q (w 0x1d36240874c875f 0xd2a1ecc3d908c9 0xa9422b434b8692 0xab422c475f8552) (w 0x76c22e476188b6 0x1d9620e875e8ec7 0xb3606d82cd0715 0x90c101c20303e5)) (q (w 0x191a3b4c2450ecf 0xf323b5c2ab055e 0x26419d476d85fe 0xb14331876f8716) (w 0x1a42331c287073a 0x5fc12146918136 0xcac2314771849e 0x1dce169838a88c7))))) (q (q (q (q (w 0x1c3419d800b0132 0x4a426381728eeb 0x1a341fd87128253 0x11b41628197051a) (w 0x126c209841508d6 0x5ce2c6841d0dd6 0xbfc2c983fb0c8d 0xd1c37544c785fa)) (q (w 0xbfc2638593051a 0x4442c247778b1a 0xe241c582b10eee 0x4462c780d70d9e) (w 0xe4433784c70799 0x15fc2c88111098f 0x1c8c252848308fe 0x161c2ca858d0a86))) (q (q (w 0xdb414641118b12 0x1892367c37306db 0xe1a312c34905c2 0x1aa424d476f8ede) (w 0xb1438d46a9884a 0x109412b849a8e37 0x11b412a84988eef 0x142c38f857c8ef3)) (q (w 0x114041422d845a 0x58424c832304b2 0x1882022c4710802 0x11ac3b780838562) (w 0x142c012804508fa 0x11c026836709de 0x15f4058868b0e9e 0x3cc17382cd0e36)))) (q (q (q (w 0x5cc2c982ff045a 0x16142c782950daa 0x16443bb87790d1a 0x7ca012c57f0b12) (w 0x11611f8243012e 0x120c23f84a50049 0x161c2c684c70b2a 0x11fc2c881110b12)) (q (w 0x1d3a012c5950e46 0x1c6c1b64173815a 0xa540b9850b06e6 0x16342c2858f0daa) (w 0x11fc2c8802506be 0x16542c481110e46 0xac43b740258b0e 0xa5408082eb0506))) (q (q (w 0x12942c785850cc6 0xf5c17e847f0b22 0x161c2ca8723073e 0x198c3904111804a) (w 0x161c0128111065a 0x1c8a012c5950b1a 0x962ca80250902 0x44621282610935)) (q (w 0x4020b9c46d0d19 0x1612080c283050e 0x444294422d852a 0xa32088c3910726) (w 0x93c13b425985c2 0xbd4153873084c3 0xdb61a18636859b 0xa32263c2c10edd)))))))) (q (q (q (q (q (q (q (w 0x6640c546638586 0x13040a582be8e43 0x11940fd84688297 0x11ac14641fb88be) (w 0xd3c1a38636857f 0x149e293828c868f 0xa32391c287098d 0x1d7238cc66f0e32)) (q (w 0x954346477b8c52 0xb2c32284970316 0x104c20a847107fa 0x160c3bd841d0c8e) (w 0x1ca42c683df004a 0x164421b875c8efb 0x9023bec58f0efa 0x3641c7809b0926))) (q (q (w 0xcc2ad876f0316 0x1cc417b872b0506 0xb1c20c84130332 0x1dfe3a5847c8ab7) (w 0x942c187290ab5 0x1df42c3858d07be 0x163a2adc5890b2a 0x164423f87298aee)) (q (w 0x156e2ad85950efb 0xe121b6c34906d9 0xb1c31b838b0132 0x97412d868c870b) (w 0x1e0e14183b08f03 0x12623c2c253047d 0xb7433247878f02 0x1e2615482f48ccb)))) (q (q (q (w 0x1642317c2c30c5d 0xc34368478b8aee 0x1dac1a5828c8da3 0x77c232434b883a) (w 0x1054165818a8ed7 0x107408887250826 0x163c36a877b0f16 0x16242c385950902)) (q (w 0x44601285830ab6 0x15da392c7290b21 0x12622bbc59108fe 0x2640c5823b0e06) (w 0x1aa41c584190dae 0x160c1c88637058e 0x156c36a8111004a 0x156e171828c8223))) (q (q (w 0x16542c781110aed 0x15de19883588223 0xe742634637815a 0x131e1538734873b) (w 0x4041b787390e49 0x942c181110b1a 0x1aa62c385950902 0x161414bc331052d)) (q (w 0xe442c385950902 0x1aa41eb83ab0a52 0x4442c6810101c6 0x131a354c0250b06) (w 0x1df2263c2810696 0x1aa41cf8595070a 0x160c2c6810101c6 0x125a012c111004a))))) (q (q (q (q (w 0x10741fe847b0f02 0x11ec3c341018c8e 0x11b424c411187fa 0x10a40ec868d0f02) (w 0x446088845708ba 0xa343c082e5092d 0x163415783fd08f6 0xd5c2c743858692)) (q (w 0xafa23dc35f0b0a 0x1e0424d8499084e 0xafe2c683fb07fa 0x1d2c346846d08f9) (w 0x115c22e842903b2 0x125c0ea81728d53 0x9da0b9c78108b6 0x5cc21484510e96))) (q (q (w 0x5ce35483fd0f02 0x5cc23dc47b0b29 0x1e02354c4b30b26 0xa32392c49b0e26) (w 0x1e041708497069e 0xab422783fd057e 0x11b424b42bf8b1a 0x1c4c0ea87810d1a)) (q (w 0x123c13b472988b2 0x114c214874b08fa 0x1aa423d82bf0e52 0x162425985930b06) (w 0x1aa61c9837e88a7 0x139a229c4530b0d 0x8b42c7477b818e 0x150c27783030d2e)))) (q (q (q (w 0x160c24f8107022a 0x1dfa116c02508a6 0x8b42c9477d891a 0x1614198837a845b) (w 0x191c2c882b70b2a 0xf5c1c8865d07f6 0x161c24e858d08f6 0x8b401284530b06)) (q (w 0x11ee227849486f7 0x11ac2c7874d0929 0xe9c2c18025093e 0xdec2ca858d0636) (w 0x942298587045a 0x83e198820e845b 0xe1414682e508ad 0x4441a4858d098e))) (q (q (w 0xf221bdc4b30b26 0x97c29484538726 0x1894146846b0932 0xdec17e830d0626) (w 0x164c2c3858d06be 0x8a43c0437b8966 0x1d3615f849908fa 0x1ca423e84290e95)) (q (w 0xc4c146846b057e 0x164c1bd8173061a 0x8b4012858d0966 0x9424e829686f7) (w 0x161414bc10d0a52 0x165419887588eff 0x161c1b885850a16 0xdc61af837b0b12)))))) (q (q (q (q (q (w 0xe442c3877f0b29 0xdc41eb837b0b12 0x1b1a1b8c37b0b12 0x15f42bf83f103d2) (w 0x13740fd85690b1e 0x1d641b4835d04fe 0xa5c0568331072e 0x12742c0858b0b0a)) (q (w 0x38c2ca833d07a6 0x41c2a181130a16 0xdc408685290b0e 0x1624116858d004a) (w 0x1cf4277422d86f6 0x12cc2c9835f0ec6 0x164c0888391070a 0xd0c386427f8966))) (q (q (w 0x1ca4213841d051a 0x9fc1558625057e 0x942c684b30b26 0x164a13fc583045a) (w 0x4442a184ef0e76 0x9424f8107022a 0xe7c1b5876f0562 0x9fc2c4822d0b06)) (q (w 0xdac16d876e852f 0x16241cf8297065a 0x9fe116858d04fe 0xac42ca84090b1d) (w 0x115c17a841b052f 0x16443378385054e 0x12cc2c981010222 0x40624f849d0b1a)))) (q (q (q (w 0x1624196836b0739 0x8b4012858d0202 0xc2c196410184fe 0xd0c14b83868223) (w 0xd2c146841b0b22 0x12cc2c9830d0e32 0xaac31281110b12 0x127c24e858d0202)) (q (w 0x40613f822d004a 0x44625981730b25 0x5ce2c4839f07ad 0x40411680250222) (w 0x160c14a868a84ff 0xa5e02685850b1e 0x1c94213841d0ee9 0xdc615f874d08d6))) (q (q (w 0xdc439484290ef9 0x16242598593057e 0x8b413f8101004a 0x150c14b84ee857f) (w 0x160c24f8107022a 0xafc012827f05fa 0xa34235874c84ff 0x164c18683130cde)) (q (w 0x4462c684b30222 0x1b5c06e417382e6 0x94c19b838b07be 0x149c37d8749058e) (w 0xe6c2358107021a 0xc2c0718311062e 0x1634088858902e6 0x94116810104fe))))) (q (q (q (q (w 0x4060ce8496804b 0x1c9a088c4a30795 0x1c2c1c5417381fe 0x9fe0b381a6845b) (w 0x91214bc3930799 0xf3c2d042bf830a 0xd9c1da83ce86e3 0xe160c4824486f7)) (q (w 0x157a1cdc0d7071d 0xe762d2800f001a 0x6ca26ec30109e1 0x241ce454383a2) (w 0x15a621e859a873b 0x14aa2c0c1850485 0x53c0dc458b8572 0x2641c3458d8dfa))) (q (q (w 0x1bc17c40998716 0x1a2e16d82d48b1f 0xb42385c58f05f6 0x1c9620c841505be) (w 0x16721cec5a50739 0x1840db472986ce 0x66c0ce849a80c3 0x2d600e80b48e7b)) (q (w 0xe723a4c15b029d 0x8fa3a6c24f049a 0x16823acc243012e 0x13723bec4f10602) (w 0x1762be865100ba 0x102a26ec2b706fd 0x81c0f9440b82de 0x1dfe04981248ca3)))) (q (q (q (w 0xe3c1c5834504b1 0x4b40c842a5854a 0x1b36366858d029e 0xfda345c68b05f1) (w 0x4840dc478187b6 0x5bc30047878246 0x1c84209478b8b6e 0xc2427b47218832)) (q (w 0x1e3e0b786388f1b 0xa9617d82a505ed 0x1b023c8c2c70831 0xec209fc147027e) (w 0x51e24c849705ca 0x105a3c9c1c109e5 0xb8419447958836 0x7cc103849685c3))) (q (q (w 0x6960dd81a48f2f 0xe3a3ccc16f0461 0x25407c479b8676 0xd141c5479d81a2) (w 0xcea39fc73f0676 0x5142ff479f868a 0x1e8e08380fc8f43 0x1b023d2c2a9053d)) (q (w 0x118201ec03d007e 0xfec22b403f87b6 0x105416f84188d83 0x1ea618186968f4f) (w 0x1eae027805509d9 0x1eac2a4804b09e9 0x1eb614e80208f57 0x1ebe13682690a89))))))) (q (q (q (q (q (q (w 0x8623d0c7a10b41 0x2fc29747b1815e 0x1c723d9c5b10a92 0x12a4354471d8866) (w 0x73c28146a9895e 0x3400484d68f6b 0xe443a847b78c22 0x71400447b98836)) (q (w 0x7142ba47bb8396 0x242b147bd8396 0x15123dfc5bb001a 0x4840d946578cae) (w 0x1f0600680090246 0x340da80630aa1 0x3fc2a840638306 0x1f023e2c0090f87))) (q (q (w 0x9ac3e280630ae2 0x1f0c0074063873a 0x18e1ce826b00c6 0x5c0188759099d) (w 0x15c612181b50366 0x6d40d980310eb5 0x9ea3e1c1770eb7 0x1d643e1427b8662)) (q (w 0x1f0e0bb824302ee 0x89c1108063049e 0x3fc3d7817280c7 0x165a031c06302e7) (w 0x1efa3e2c26b04ce 0x3fc32b47bf801e 0x1aa2031c0630f8a 0x1ebc39346a9856e)))) (q (q (q (w 0x18e13a80628e4f 0x195a3e3c0d30485 0x1d643ad47c58f8a 0x1f0600787c08f93) (w 0x1f023e4c7c90485 0x133a3e1c5510f86 0x3c2a88009001a 0x7243ad47cb8aa2)) (q (w 0x117e198845e8f9b 0xe3a3e7c3010799 0x82411f47d18136 0x9ee254827a8fa7) (w 0x10523eac2570089 0x1f4a3ebc17b084a 0xc242ed47d38402 0x33c32c47d98602))) (q (q (w 0x9ea3edc5b701a6 0x12bc261427b8726 0x1f7e18d845c8fbb 0x1f862db83930a59) (w 0x223f1c41d08b1 0x90a3f2c2230452 0x7cc12047e781ae 0x1dfc03a80f88fd3)) (q (w 0x1aee35d87e880eb 0x1fa62c382690b3d 0x1fae2c482690b41 0x1fb62d582690b25) (w 0x1fbe2ce82690b09 0x142c1b384af0221 0x41c3f5806304d2 0x26c38141118fde))))) (q (q (q (q (w 0xe2424c82410e07 0xe441c987e901ae 0x3ec13485290222 0x1262088c1070fd6) (w 0x35c13e83890e06 0x15f41c883930fd2 0x1fc61ed85a68e07 0x3ec29587030795)) (q (w 0x44428683670946 0x1fbc25781070fd6 0x9a4278411180c6 0xb94216470389de) (w 0x157c13584ce8fe7 0x1f2c135839c8feb 0x1c960c287248fef 0x1d3a3fcc1850831))) (q (q (w 0x1fcc24c47fb815e 0x1ff610587f3892e 0x5600a801b036d 0x7260e681c90f95) (w 0x6420e6c34f04b1 0x9da12cc1b70066 0x12042a647ff84a6 0x11040d448018ab2)) (q (w 0x10740cf86ea9007 0x125c0e6849a833f 0x10a40ea8760839b 0x201e01c80dc900b) (w 0x1544402825d0399 0x12243ab48058852 0x11b412a84968eaf 0x844198876a9013)))) (q (q (q (w 0x11e42a585590d32 0xec41a8855308ba 0xf1c2aa8377090a 0x19742a7476b81ce) (w 0xebc2a685250ed6 0x154422e83fb0cde 0x1de4172825508da 0x11f23b5c809083a)) (q (w 0x113c312880b8446 0xd5c2a4444f8aa2 0x45c1d2854d098e 0xd24367828d0ec6) (w 0x154c111847d06be 0x11b42a8854b0ab2 0x202a263c3c701fa 0x131c2a7865d06de))) (q (q (w 0xb94227876b08a2 0x154423687791012 0x1d8e0ec845c889f 0x1dae1fe85510c4a) (w 0x1234405c22908f9 0xff43b581d908b2 0x203611487fe8ed7 0xd5c2a6480f83b2)) (q (w 0x204e34c84609023 0x113e227880f0f95 0x62a407c8130ab1 0x104c3f1803b0392) (w 0x7a4407841d082a 0x15441ef85450aa6 0x120c23383fd025e 0x202c22785470ab2)))))) (q (q (q (q (q (w 0x2bc37a41c987fa 0x195c2a585590a0e 0x11f410d82250a8a 0xd4a1efc46d0a8e) (w 0x107424b43538e0a 0x149419887568e0b 0xe4433783af0a9a 0xa32405c5590aa2)) (q (w 0x1a64106842706a6 0x202c3758499092a 0x15642418551076a 0x197423d83d6841b) (w 0x15640f4820d0a9e 0xf7c1fd85450a96 0x7243e5846d0aa6 0x72622785470aa2))) (q (q (w 0x124c22b420d88ee 0x131c196854e86a7 0xd4c2368497084e 0x1f2a1a9c5510c4a) (w 0x8340e483530ed6 0x1524386881086a7 0x154c2ac81170632 0x11ac1a1849904be)) (q (w 0xcb4146854b01fa 0x11643f184270d9e 0xaac1af855103b2 0x8340e487cb0ec6) (w 0x11b438041c986a6 0x7261a981c9041b 0xbda1a9c80508b5 0x128422943df858e)))) (q (q (q (w 0x41c2d0444f86ce 0x14343e2872908a7 0x1d5a23bc263045e 0xd9c30244a18726) (w 0x97413b44c78a46 0xcc0d94551838a 0x11de07f84768d33 0x8bc23b82670cad)) (q (w 0x61e0c3864284cf 0x1f2a23bc699036d 0x6da321c2290446 0x189a32bc16102b6) (w 0xbd234cc28105aa 0x1cd2332c6250cca 0x6a2375c281074a 0x12cc1e543ed87da))) (q (q (w 0x1c0630080fd0c32 0x51413480af0cd9 0x16a430d85bf0cdb 0x63c2c886e50c26) (w 0x1c0422e81d503a2 0xabc1af851f0722 0xa0439a83830592 0x182c31282f50cca)) (q (w 0x186a157c3d10bd2 0x16461af861306ae 0x90412181830efd 0x1c0621d84b08ccb) (w 0xdd2320c43b0c81 0x1b0c16a8281050e 0x4e60ce81388ec7 0x1b022bac00f0ae9))))) (q (q (q (q (w 0xeec2bb46c18626 0xcce1de83328ed7 0xd5a2b9c3bd0ae5 0x12cc3b64357877a) (w 0x102e243840a8edb 0x52a1dac3b50e3d 0xa04388414b84f2 0xf161e2873a84f3)) (q (w 0x18da388c3bb0701 0x46409f43bf877e 0x18de21b8780827f 0x2da38fc3c30ea5) (w 0x1db2059c0b3000e 0x10ec20540b7876e 0xf1621983c4876f 0x83a205c06f0e15))) (q (q (w 0x664216420f8776 0x40c08780b28777 0xe41c182d48e17 0x1d4e2dd87be8e77) (w 0xdc23b6c39f0131 0x99c25784a3020e 0x99e11787c504c6 0x114a1b8c2c70549)) (q (w 0x74427885ab0612 0x15f40db84af839e 0x98c11787c504ca 0x41c3be478184ce) (w 0x98c11787c50206 0x7c3a4477d84ce 0x13c418485a08f7f 0x11742d58103020e)))) (q (q (q (w 0x99c17e82f90f7e 0x1f14131877d0b36 0x1f142578781045e 0x98c132857d045e) (w 0x17422944af84ce 0x8bc3e28267095e 0x64202ec26304ca 0x98e0d984770332)) (q (w 0x1d0a132c41d08b5 0x99e1f2828907d2 0x114e1f383e908b1 0xa7e2058699053d) (w 0x1d6a205c03b096d 0xec0c54477806e 0x125a257c4150826 0xc0c2e9426f84de))) (q (q (w 0xcc4388469989f6 0x1b2e03686ca8e23 0xca43bec2c70c4d 0x3400787868f03) (w 0x1eee0e281cb0f76 0x201600282cb096d 0x1ffa405c6d50db5 0x1742a3880f83a2)) (q (w 0x15c60c285709023 0x1c0bb87cd0485 0x190c21483528f9b 0x1aa21a9c81103a2) (w 0x18c3ff48118182 0x1f12031c7c503a2 0x1f94343481384a6 0x744229812d1026))))))))) (q (q (q (q (q (q (q (q (w 0x2044337859e9027 0x114c22e83210932 0x1f9240ac26b0b52 0x204c3a686870f9a) (w 0xd4c13581d108a6 0xc5c08b47cd8f8a 0x88c34347e58632 0x114c3a68813801e)) (q (w 0x5dc1a9826b03a2 0x1f343e281830fea 0x9441148686902f 0x58c40748198f8a) (w 0x205c40c87e508ba 0x205e3e2806303a2 0x203c0b18223001d 0x1fd43e281d108a6))) (q (q (w 0xcdc1c6480f8f9a 0x167c246828d01b2 0x45c40888150642 0x14ac2d484530b42) (w 0x116422e82e304d6 0x5640a743218f8a 0xc8408a8073036e 0xb8c3ff825305a6)) (q (w 0x744407845908ba 0x60c3fa817700c6 0x205c2cd87cd0f8a 0x204a0acc35304d6) (w 0x1fd40ac82511032 0x744229818302ee 0x90a0acc7cd0f8a 0x1fd20c1c7c50062)))) (q (q (q (w 0x1f1412881830eb2 0x60e0e881b50f9a 0x1f94171c74908b9 0xc4372432183a2) (w 0x7440ac81b50f8a 0x1cc03e82e2871b 0x6d40c18321071a 0x18c0e881590366)) (q (w 0x56c3a641598f9a 0x1f43fa845d0eb2 0x1f341a9826b00ae 0x5640c281b50366) (w 0x6d202bc1d10f8a 0x5640c281d11016 0x1a7c3a6407d8f8a 0x1fd403987590fca))) (q (q (w 0x6d40c1805700fa 0x1f340ac81850366 0x9ac0e887c500c6 0x244120405786a6) (w 0x1ce344824080c7 0x1d4203ec0570e4d 0x3c0934091883a 0x5661f28009001a)) (q (w 0x60e28183030bb9 0xb8e11481cb04ed 0x11f41eb82ad0805 0x90c01c80de8643) (w 0xab43c443538eb2 0x1f44120438d8806 0x6143e4468981b2 0x16602c81b88d3f))))) (q (q (q (q (w 0x1f0a3a6c1330ff9 0x9c42b8874d101a 0x151c393805704ea 0xe0c1a9457180ba) (w 0x126407686ef0e9b 0x15c26587f30486 0x72c2a887f704a6 0x15c402e85470ffe)) (q (w 0x11b43f981850e4e 0x1ffc2a881cb0fee 0x151c393805704a6 0x13b202bc57100ba) (w 0xec17b45718382 0x1f9422e40338066 0x1e2614a85488ddf 0x1f0e24883d108f9))) (q (q (w 0x423e6c39f01f9 0x182c007800d0012 0x3c00481228fa3 0x3400485648fcb) (w 0xc922eac5d5001e 0xc9622c845d084e 0x184a11ac05d0469 0x15fa3fac43f0876)) (q (w 0x14ca3fbc02500ba 0x10ec3c747fd817e 0x1d4c3e8839d09aa 0x9f4108800d0012) (w 0x10220fac1f50146 0x10262e185bd08fe 0xac4023843b0c82 0x1ac41c780f9055e)))) (q (q (q (w 0x9f4108808f0112 0x1022044c0d10016 0x174320408f8876 0x11c158808f04fb) (w 0x1d407c838f055e 0x34404480930136 0x7d4003800b001e 0x1e6a044c3490fee)) (q (w 0x35c0c7800b0076 0xec408b80890fce 0xd2414682a701fa 0x7d621d81a68113) (w 0x17dc2ec85910bd1 0xefc28742af81fa 0x90c2e185b50b66 0xabc0fa816702de))) (q (q (w 0x1f40e480250f56 0x3ec1d280ed0dd6 0xd2414682a70112 0x1b3c196849901fa) (w 0x4e4228847d06be 0xfa420d841d084e 0x6ec3978687092e 0x22613b81d503b6)) (q (w 0xe7426a81e9007d 0x1f4423f823f0ac6 0x243db81230dc2 0x5642ba800f001a) (w 0x22423383eb08da 0xfe13b81d50e5e 0x1f442a187990d19 0x91c09081230dc2)))))) (q (q (q (q (q (w 0x7a4241805d02b2 0x96c129825d0ea6 0x566025869c8113 0x240fac27308a5) (w 0xabe01f825d04b6 0x1edc04481f50019 0xfc12e825b073a 0x7d400742af855e)) (q (w 0xfc12d825d055e 0x54403786cc83eb 0xc9408b802702ca 0x9e00580070fc6) (w 0x1c2c38680e10139 0xd0c01383190206 0xf54367828d069a 0x109c249847d0d4a))) (q (q (w 0x116422e81f1091e 0x4c412d825f04a6 0x76401f83fd0fc6 0xdcc192402783ea) (w 0x123c389415188fa 0xff408b815102cb 0xfc12f81f503b2 0x123c367847c82a3)) (q (w 0x54422e830d08b2 0xfc098825f022e 0x5460fa83fd03b2 0x1ac07c80b505f5) (w 0x12da072c12b01ca 0x196072800500ca 0xe4179876301f1 0x1032032c06505aa)))) (q (q (q (w 0x396243816f0876 0x17a42d4866d0a3d 0x396072861b0c26 0x1fdc072808f0b7d) (w 0xe2415881910eb6 0xd0c03283870d26 0x123c249847d06ea 0xc3418984590836)) (q (w 0x97c12e825308ba 0x3fc07e80270fc6 0x76401f83fd02a2 0x1a94192402783ea) (w 0x120c357406588fa 0x9c0b28064811f 0x7d41fe81d9007e 0xff40b2803e804f))) (q (q (w 0xa541dc406583ea 0x184c37785e90bb2 0x1f8c12f86010a3e 0x9c08181c9021e) (w 0x9740fa81d907fa 0xe4c1ee40e5807e 0xee40a8c5df056e 0x148c1ab851482cb)) (q (w 0x59429842af8a2e 0xd5c2f741658772 0x14c2189c6050bc2 0xc4c0b2829502a2) (w 0x113c1e74151855e 0x174429785cf0a26 0x54607e81510ba6 0x17d421c844f0e3d))))) (q (q (q (q (w 0x17fc2eb86950a3a 0x5460a885390bce 0x16c20b2c0c90ff9 0x16f42da85b306ae) (w 0xd0c38681510b86 0x109c24982fd06ea 0x116422e86a50dde 0x97c129847d06be)) (q (w 0x72403e810f0fc6 0x7641fe80270206 0x39401f825d03ea 0xf5423e402780ca) (w 0x9c22c845d091e 0xfc0fa81d907fa 0x1d2c1db8752804f 0x2242a183db047e))) (q (q (w 0x1edc09084d50246 0x3c00487d1073a 0x1074214800d0aea 0x8a411183e90836) (w 0x9bc22c403f804e 0x9c23c8475007e 0x2bc1b3876a804f 0x19602785dc807f)) (q (w 0x226241847f0b7d 0x39605880ab0a29 0x5462cb816f0b51 0x3400780090cb1) (w 0x5c0c881b48393 0x32429241f5800a 0x2b42d9426f818e 0x1672157c50f0a8e)))) (q (q (q (w 0xc4e072850d015a 0x72218cc05d034d 0x2426a41c98bfa 0xc96303800d001e) (w 0x1a721a1c00f0f6d 0xd5e025834d828a 0xdd627985bd0a8e 0x2a40f58335010d)) (q (w 0x12c18c4087813e 0x156404fc43b02de 0xa5402a82f08153 0x2c410c41eb887e) (w 0x8ce02e823285e3 0xbba18cc3310d59 0x1bd21dbc295087a 0xee602e859d0626))) (q (q (w 0xf721eac04b0a95 0xb1c04c43fd8562 0x1036163872a8813 0x12c2214c2c70e59) (w 0xb0c20b444f80ba 0xb1c32a4451883e 0xf403b44598cd2 0x2fc086853080ef)) (q (w 0x9e6185827888f3 0x1d22289c32d08f9 0x38c1eb452f802e 0xcfe19f84688a87) (w 0x1952234c4310bcd 0x1f7a2c8c0fd073e 0x17404745fd87f6 0x189c17082f6811f))))))) (q (q (q (q (q (q (w 0xee61dc85ec85c3 0x17b232cc78d0799 0x83425c466d8906 0x17b2346c1cb038a) (w 0x2fc123859d011e 0x152c2d9825f0a62 0x86c11583b88d27 0x152c349c69304ee)) (q (w 0x17aa346c5b30d1a 0x113a234c02708d2 0x17ac25984690cda 0x11a607e85e1004e) (w 0x41c34646a58b66 0x73c32c468d8d4a 0x17ac25985910722 0x16cc34985e1004e))) (q (q (w 0x11f232cc68d0a96 0x124425c82290802 0x19741b7825b04ba 0xacc2e744918bca) (w 0xcbc19a838d0292 0x11f42f685e70c76 0x159c2f1846d0446 0x19741b782a1004e)) (q (w 0xac41cf85df0bca 0x154410d83b88567 0xf743ab82b30972 0x124417181130626) (w 0xeac1cf85310bbe 0x16cc2a585910cb2 0xace34683910b3a 0x16cc159810708d1)))) (q (q (q (w 0x8c602e82308567 0x4f40f0432f83d2 0x50e0b4816d0286 0x119219ac05d0e01) (w 0x47c19fc461067e 0x12f425d84bf09c2 0xee6189854a823f 0x152c025811509ed)) (q (w 0xc5c22e4469820e 0x11e4047859c8923 0x190408f44798a96 0x14c402581c10496) (w 0x178c08a810d09ee 0x87c0a2805d0ace 0xc4c37a821903fa 0x152c23c81130a2a))) (q (q (w 0x7a401385eb00ba 0x91c04744798b3a 0x17b40838478897f 0x1a9415985850b66) (w 0x11e602586f28567 0xace2d9866d0565 0x106436d80370549 0x6540ce8416854b)) (q (w 0xf761c883dc8a2b 0x184a2b3c46d0fe5 0x6da2c8c63d0d42 0xde4253463b80da) (w 0x19c37e43798796 0x1660c28058894f 0xa4614883650e9d 0x140231ec06d0371))))) (q (q (q (q (w 0x19063ec84f505fe 0x1966220843f0bad 0x1a3618980af0a0d 0x37a349c00d0fc9) (w 0x186a350c00f001a 0x104a352c481090a 0x2c43b546638cc6 0x1abe21f86de8d5b)) (q (w 0x1b36280841d09fd 0x1a9c21a841d0c05 0x176423f85dc8d4f 0x1ce039823e8dbf) (w 0x176a1a1c6110685 0x1172370c441086a 0x11fc30543ff87fe 0x1bae01880de8c17))) (q (q (w 0x1bbe29e80c10bf1 0x91634986a10489 0x17ea350c0551005 0x1a9635285f708fe) (w 0x1c06002800701bd 0x1772122c5750489 0x11fc2ac470b8906 0x2400784e28e1b)) (q (w 0x3c26c44e3801a 0x1342389c00d0012 0x15ae2f8856b0b8a 0x171614684230cc5) (w 0x1a4a331c49d08c9 0x186a38fc161032a 0x22604485c3090e 0x17a62f6847f0bd1)))) (q (q (q (w 0x1fca397c0270c31 0x155a3a4c13304b6 0x5bc30c45718ae2 0x4cc0ee474b8b82) (w 0x1e4c2e04757825e 0x176c0e084f48eb7 0x1d8e241855889eb 0x198a3c6c3e9095d)) (q (w 0x170a3c7c33107b6 0x17ea3c9c4810912 0x1e4e3c985b50906 0x1e6628b84810a45) (w 0x2b4258836706f1 0x34004856c815b 0x18343894379801e 0x1c4e14a86148adb))) (q (q (w 0x1372386c70d0aa9 0x17cc1bc4485890a 0x1376349878486f3 0x1e6e2e8804f09f1) (w 0x2012390c2c70e41 0x2041ef47b78db6 0x177418085028fb3 0x1bde12d86f68fbf)) (q (w 0x16d2080c1010fe5 0x6740ee47e18fc2 0x1ff606085b48fcb 0x1062336c66d0b65) (w 0x14dc27148038246 0x14841b385ea89c7 0x143c1b385b28a6f 0x14141b38530900b)))))) (q (q (q (q (q (w 0x19603285028a63 0x8da39dc2dd0e75 0xf041db423780ba 0x12861d984a0876f) (w 0x18a353c6a70b11 0xf040f540638126 0xc66240831883d7 0x17f219ac4870669)) (q (w 0x4740a143c18506 0x121e13486ae8287 0x782088c1110e4d 0xecc2bb411d823a) (w 0x15de134821883c3 0x90a14bc3b3052d 0x17437a43b38e9a 0xef61de84848bfb))) (q (q (w 0xcec1a282870ee5 0x66434943458d62 0x13762ba84dc890b 0x154a357c195031d) (w 0x6ec3ff46b18f12 0x148c241850e8deb 0x13e02783b68e9b 0x1dce02581c10d39)) (q (w 0x5bc3a581c109fd 0xc0e18183b68f13 0x188c30a843d0bb5 0x186c21b86168c47) (w 0x16fc21b85bc9017 0x105c0d782f6901f 0x204e12382349023 0x16f240ac4390bad)))) (q (q (q (w 0x17fa40bc5c10862 0x8c240cc6030862 0x9640d9423182ce 0x1d8e3b1854684b3) (w 0x206e3a984830685 0x207630b84830b79 0x207e2db84830c09 0x1874410c4830b81)) (q (w 0x9bc0b2854c9047 0x177424085d0904b 0x182e3058610904f 0x194a385c70b0b61) (w 0xa542ee482985fe 0x1dae3b5835b0c2e 0x16fa1ffc6d107fd 0x10f42d847558eaa))) (q (q (w 0x2054309482b8b7a 0x185c23f8612902b 0x10dc21e85d88c27 0xc425b4437902a) (w 0xc441eb40318072 0xb06160832c8073 0x3ae1a380eb0df5 0xb1c20c823b0df5)) (q (w 0xf9409a878c868f 0x2c06d873e8f1b 0xa1c16f876e8e7f 0xf9c1f48456902b) (w 0xb2438b838a87cf 0x16cc1e18546905b 0x15141e1859c8b67 0x9e4347832c905f))))) (q (q (q (q (w 0x3f41eb80fd0cd2 0xf0c04785589063 0x2f441782b30b66 0xf0c36a83468787) (w 0x116424c838b048e 0x1a3c071852708d6 0x20c418b83110616 0x3f632a80fd0cd2)) (q (w 0x3f21a3c68d0771 0x75434940fd8f9a 0xf0e1a984188773 0x3f63d180fd0ca9) (w 0x17f222cc60d0519 0x10743a14527815e 0x12c607e84b08b67 0x116a167c2dd059d))) (q (q (w 0x3f4399460d84c6 0x15ee07e857a8cab 0xef21e6c0fd0799 0x3f43a043bd817a) (w 0xf2e07e83ca8cd3 0x113a346c0fd0f9d 0x3f41be444f81fa 0x1a3e20e876086fb)) (q (w 0x1952399c2810f05 0x9bc11946558912 0x51427844898912 0xef4121474189fa) (w 0xb9416e8684877b 0x18540a285aa8d0b 0xee60ec83b88f07 0x130a1e7c0fd079d)))) (q (q (q (w 0x3f41bf44c381fa 0xf2607e83c886ff 0xd721adc0fd06b5 0x3f41ac435d81fa) (w 0xe0607e838086b3 0xbba176c0fd05d9 0x3f417542ef81fa 0x1d7607e875c85d7)) (q (w 0x92024c0fd0091 0x3f43fb402581fa 0xcd607e83348f47 0x1daa056c0fd0159) (w 0x3f4116476b81fa 0x8b6060837e81fb 0x1512340c6110d01 0xb02189c313068e))) (q (q (w 0xb0618b82cd07ce 0x114c1a3c1d10049 0x1f361ba859688a7 0x15da18dc3e50635) (w 0x145422d47cf828a 0x5c0a744218842 0xb04330840e802f 0xae429c414f8782)) (q (w 0x1f02160c5bd0aa6 0x6d21e0c2290446 0x167a28ac1b30a5e 0xcc41ae452f8de2) (w 0x16741a685e68fef 0xf5427b434d8a96 0x6d400b81b287ab 0x20be1118044802f)))))))) (q (q (q (q (q (q (q (w 0x20ce3ff883184a6 0x1ffc12986770781 0xeda41ac83302ee 0x177430b8183009a) (w 0x156428185ed0c3a 0x88c0bb84b8906f 0x20ce3ff880d1066 0x9121e1c1850785)) (q (w 0xf0c33b87f308da 0x1a4c02242458daa 0x91433b86fb08da 0x9cc013810d020e) (w 0x91641a81cb038a 0x12c241cc4350961 0x8841a1483b8966 0x50c0d44221844e))) (q (q (w 0x34e0698384844f 0x17b21c2c00b08ed 0x122c260447786c2 0x20f636a84148917) (w 0x1a943c9817f084a 0xaac15386dc907f 0x10d43d780ac8557 0x10d423c48418966)) (q (w 0x140a23cc0f30f5e 0xbf418482f900b6 0xa6c30284b3079a 0x11c21f81a69087) (w 0x1d7c0dd82f90c2e 0x184420e87610da2 0x185a368c0f30f5e 0x10d407987af0da6)))) (q (q (q (w 0x1d862ca86d10c3a 0x14c25a84770981 0x2142d6876100a2 0xf2c1e68123060a) (w 0x1b4430e84b31086 0xe442bc85cd0c1e 0xeac30283ad02ce 0x62430883af0542)) (q (w 0x1872028c1850b2a 0xc162598053804e 0xe2a1d6c2fd05d5 0x13418143af81ae) (w 0x18f4033812488ef 0x130634582fa824b 0x27619c80a50139 0x92052c1e90e29))) (q (q (w 0x127c3d441eb83d6 0x1a2e1af835a8673 0x1b461c081710005 0x1a5a3b0c2dd05a1) (w 0x1c5c06f4697893e 0x19c20540df8eb2 0x6460c68191000a 0xe021c6c38d08f9)) (q (w 0xec39f440b8182 0xe7c3ba4717831e 0x11b410486fa8e7f 0x210e235847c8f53) (w 0x1d12422c6d50825 0x1c5c0c6474588d6 0x1c5e14a8696831b 0x11f21c0c0c90701))))) (q (q (q (q (w 0xf5c24c820908f6 0x18d42a9420988da 0x18d6337849888f7 0x1d0a423c41d0399) (w 0x90a424c41305b6 0xc241e6425184a2 0x93c0e287c89097 0x1ee4226424f82ee)) (q (w 0x7043dcc309079a 0x12cc21a810309ee 0x17b2426c5850566 0x10d43f784b10902) (w 0x1ffa427c5850966 0x10d425885e90fb2 0x177c02a85cf008e 0x21342a583d5109e))) (q (q (w 0x16143f782b30966 0x178423485848b9f 0x1bd41a644698b9e 0x161421a82b30206) (w 0x51423486bf08d2 0x161421a87ef0b3a 0x26c0f944698bce 0x1afe41d85e08b9f)) (q (w 0x3cc1ea84350699 0xd362c284f70382 0x5fc08a85e90d7d 0xd3411482230d26) (w 0x161421a87ef0bca 0xacc1298469105e 0x12c40bf85e8869b 0x12e41598253105e)))) (q (q (q (w 0x178425982290446 0x1fbc1a6854b020e 0xd362348585086a 0x38a1eac4310961) (w 0x11a61eb849908d6 0x19cc0e285670971 0x68c221822f0396 0x12e6159834d1066)) (q (w 0x1ccc00f83290b1d 0x1d8408380f70372 0x106432783830766 0x3b434286d50dae) (w 0x1f2402281cf0dee 0x94c2c0823f0eb2 0xd3422184b9030a 0xb8c34942b38566))) (q (q (w 0xd360bb87f3040e 0x159a25cc2410486 0x132c24b44f78266 0x9c2f5425584aa) (w 0x11bc38442b38566 0x152e21d84b088df 0x18e22b3c43f0961 0x41c1894585887e)) (q (w 0x17963af865c8bc3 0xc5415f801b0efd 0x130c01385aa8bd3 0x168407f850d0e52) (w 0x18e608184f1020e 0x732327c81304ed 0x1bc2c646738272 0x1a1621e84b08b1b)))))) (q (q (q (q (q (w 0xbb235fc2db0ee9 0x12d221cc2b70872 0x1bbc1bf46f58532 0x1d7e1c8839f0bf2) (w 0x1dfe1c388070711 0x4e01181490025 0x8e2ac84e50b59 0x139606981890ecd)) (q (w 0x1cec16a82df0ea1 0x199e33387fe85ab 0x85c0a286f90bcd 0x143a3b3c4a90156) (w 0x1e4a3ecc5b706f6 0x2c41ae4807873e 0x20ce13580569027 0x20b400c80990255))) (q (q (w 0x6636e83df058e 0xa92095c6ed0825 0x7641a142a5858e 0xb143b741d583aa) (w 0x5843234287850e 0x12041bc42c584ca 0x194438446ed8686 0x11e408a8502905b)) (q (w 0x69a426c41702ce 0x2132427c4a50952 0x12c0d3816706a6 0x1a9425284a91002) (w 0x1e4c3a883ab04a6 0x41c08a85030382 0x59c06f86e486a7 0x94c25284a9034e)))) (q (q (q (w 0x12c08680df8f26 0x140c0e081071002 0x2136013861d022a 0x70442681830899) (w 0x127420d81150a06 0xd4c013861d094a 0x1d421a9c0270c3a 0x21361a9879307a6)) (q (w 0x106c08a86b90a05 0x18741a982fd109a 0xd4e252849d004e 0x41c1e1c6d50785) (w 0xd4c2ca8253021a 0x17b21a9c6a50f26 0x43c4008799015a 0x113418485030206))) (q (q (w 0x17ec25284a9093a 0x1d4420d83530c0a 0x1e4c35280910c3a 0x82c40683428123) (w 0x1ddc04881bb04ee 0x1a943c982530e0e 0x1e643b385ac8123 0x86c1108801004a)) (q (w 0x94c13b81030d3e 0x2441c887930952 0x18741848503107e 0xd4c30282fd04ca) (w 0xf340dd80ad8d4a 0xe441a98605093a 0x2b41e642218122 0xe441a98605093a))))) (q (q (q (q (w 0x12741e640ad8122 0x2441c883530c0a 0x9943478846889b 0x1ec1d982f68d1f) (w 0xbfc28188270206 0x3b430e82fd0612 0x11412a841d089a 0x2441a986050d4a)) (q (w 0x1e4c3728253015a 0x75c425850284ab 0x18440ea86930c3a 0x5fc05680910722) (w 0x12743c986a504aa 0x1e4a3b3c3530c0a 0x200241fc7671012 0x11c02f80df00a2))) (q (q (w 0xbf417f882705ee 0x77441f8411089a 0x2441a986050886 0x940bf80ad0442) (w 0x1e4c3528255030a 0x14c3b3812f0952 0x2461a4847c80a3 0x51c056c7330806)) (q (w 0xf0c0768253020e 0x3b426587d30396 0x1ef40e886e50dee 0x1a7c3c285f30eb2) (w 0x1a943c9818504a6 0x1baa06fc0510902 0x1d5c0f94221812e 0x9212ac82d083a)))) (q (q (q (w 0x11c25480df109e 0x1e4c11086e502ce 0x9440b3884e86a7 0x1e4c25480df004a) (w 0xf0e418879284a3 0x25c07686510931 0x94c023835304a2 0x9fc37242518f26)) (q (w 0x37c01284a501ee 0x9443c980470952 0x17e40b187e284a3 0x13e43b881c10dda) (w 0x1204352810301ee 0x12a406f802500a2 0x1e4c12981bb04ee 0x1324297879882c7))) (q (q (w 0x86c02884810f26 0x1ddc076822084ff 0x58c400827f0ee2 0x9440dd82770402) (w 0x1e4c12986a503be 0x17cc114869282c7 0x1e4c0bf80510902 0x1e14110c2230d4a)) (q (w 0x1adc3ff42518f26 0x12943c2816704a2 0x11c25480df004a 0x1e4a0b1c1630f26) (w 0x6243e3425184a6 0x1ffc08181dc84ff 0x194409781330e0a 0x1a9411f8759008a))))))) (q (q (q (q (q (q (w 0xd4e128879301be 0x17d40a281a50ffd 0x12a406f8025094a 0x12041a981670b3e) (w 0xb820d2c79300a2 0x1c1424b84990822 0x41c417810308ea 0x9440b186a5104e)) (q (w 0x1bb21a9c793034a 0x11360d2820b0452 0x125c2fc841b0d71 0x13e4180844d0e0a) (w 0x127408381030bde 0x14424086a5094a 0x94425480df004a 0x1e4c352817f06a6))) (q (q (w 0x9441e181a484a3 0x126c23783b0834b 0x94c17b862f0822 0x454040882706f2) (w 0x13e402a810b03ae 0x1204252862b034e 0x12a406f802500a2 0x59c0d2880102c6)) (q (w 0x1ffc0dd86a502fe 0x1a920b1c7930442 0x1d6411f80df04aa 0x37e3c9825302c6) (w 0x177a0bfc1630785 0x11437b83910df2 0x45408785ef0f32 0x8fc0bf87ff01be)))) (q (q (q (w 0x12043c9825302c6 0xd240a3405180a2 0x155c259854e81bf 0x5fe02884b082c7) (w 0x180a0d2c5370c05 0x13f2110c6410d32 0x14a2128c5530c56 0x187c0ac427b84f6)) (q (w 0x1a720acc43509f6 0xed415943538f56 0x41c07f85ef0a2e 0xb821dac6b5051e) (w 0x7c0db810303a2 0x3442dd86610ac6 0xe3c1cd838701aa 0x1bc31386b500ba))) (q (q (w 0x143c40287fa81a3 0xacc08380ff0b6e 0x19c206ac28f00ba 0x35406b80ff016a) (w 0x1bc35a80d10f3a 0x1f841e685b6816b 0x128c02e80fb020e 0x15c05a867905fa)) (q (w 0x1d3c14b853081a3 0xa3c25180a70566 0x29e02b80ff01f6 0x74409c82e10935) (w 0x6e40db83150476 0x33c3c380d5803e 0x1bc05380f90d06 0xed433c82fd0d6a))))) (q (q (q (q (w 0x15c0838103016a 0x17406a87da814f 0x40c33c86b500de 0x17a414f40d5820e) (w 0x354338801d0d86 0x2d406880ff014e 0x7602b806f0d6a 0x6e40e8834d0481)) (q (w 0x1431f80150bd2 0x29e07a806f0cca 0x6dc34d80150241 0xa24194401580de) (w 0x199405386cb050a 0x40c00a81d104e6 0x18a00ac0f5020e 0xb5200ac01504a6))) (q (q (w 0x1ef2053c01f062a 0x1ccc0c2823f0dee 0x7441398329050a 0x130416d81850cea) (w 0x33c3c380a70b1e 0x5407c868301ae 0x1bc08180fb020e 0xc243ec82b2802b)) (q (w 0x128c08380ff0b6e 0x73c27981d10b82 0x20141e740a780ba 0x17043df845c816b) (w 0x2d417e830905f2 0x16dc08180ff09e6 0x5405381b7020e 0x128c02e806f003a)))) (q (q (q (w 0x1b54392401580ae 0x760c2827f0fce 0x71413984f70ba9 0x1742d888350396) (w 0x2d6129869e814f 0x72068c05d0b62 0x16c405380d104e6 0x15c00a802700ba)) (q (w 0x1fa416383ae802b 0x164c42583910726 0x40c27784a3004e 0x41c2c480fb0a52) (w 0x76134805d0afe 0x5cc28583670fdd 0x1b12053c1070b12 0x1fa43f3818d0222))) (q (q (w 0xacc057859503c2 0x162400e8253014e 0x160c0b9850b020e 0x17413480150afe) (w 0x32c13d401580ae 0x7602e857f017a 0x15a053c0150af9 0xc200ac0150c72)) (q (w 0x19c2af4031800a 0x1bdc07683b280af 0x32e12987850dca 0x6b4068c3c104ed) (w 0x10643f940d584a6 0x1ef410386d50196 0x3543c287590f92 0x356127825300fa)))))) (q (q (q (q (q (w 0x18f40dc875900ad 0x189c33982f680af 0x1d4416f83ba8223 0x81c12081110e76) (w 0x6143f981b70f76 0x3420d6c253049e 0x35402b81ad035e 0x93c12985a500fa)) (q (w 0x165c136857d01e6 0x9ac2cd826b00ba 0xd4c2a44015802a 0x15e2e984f5020e) (w 0x127419f82490911 0x356236874881a3 0x1cfa054c0a90c35 0xa341cf832d0072))) (q (q (w 0x1a740dd86668073 0x1c8a0f0c4a50952 0x4cc3ea427b8746 0xa2606d84d684ff) (w 0x184a14bc0b10565 0x22414b81e1028a 0xa5e18782f883c3 0x12c36f85030536)) (q (w 0x182c0f0804700aa 0x9fc21641e18506 0x1274414429f8776 0xbec39d867c85ab) (w 0xb5436f806d0536 0xe4302861d0722 0x7cc352860b0506 0x784012829f1012)))) (q (q (q (w 0x22401382810952 0x1bf41a14039800e 0xe2403682570476 0x202401c87750936) (w 0x784012829f0d4a 0x22401382810952 0x16b414180070676 0x63c09981f28073)) (q (w 0x786003800509a6 0x3e41a2801b0359 0x35c3b481e100d2 0x182c35280390ab2) (w 0x1c00280270112 0xe614f87508037 0x19bc04488150ea1 0xe4352860b0036))) (q (q (w 0x6c33780270112 0xa2200dc6a50c16 0x11d4322403981b2 0x63c357826100d3) (w 0x6c01c86e50346 0x20b20d6c6a50112 0x5f41c587f3091a 0x9040d6800b0076)) (q (w 0xe401382530dca 0xee35280890036 0x940bec2530971 0x12a400d80390076) (w 0x9c044860b0d4a 0xa0c23586348037 0x6b612980888077 0x16e14d805b052d))))) (q (q (w 0x786120829f0f2d 0x8ee12085cf0711 0x8ec06d82e3031d 0x1d440228199090a) (w 0x1a1c40a829e8333 0x4cc103820b00e6 0x1a943a887070332 0x66604481ad0c16)) (q (w 0x6bc0e781110c81 0x1e14039883503a2 0x182c3298383035a 0x22406b870d0722) (w 0x1a940cc839f0c02 0x44624e801b08fe 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2028466291749516060052333485178886),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(9,255036806323886042834280759303),(10,639039),(11,96768768688296),(12,8670960626971994349737),(13,15704481906),(14,3529532982818002102797270834995246),(17,711631419193614406),(18,11677450286),(19,241),(24,13892804747),(25,114363102224523),(28,986391133134307442),(29,125359024152764),(30,16616688715103144019930474951534026758),(31,4243188036150669795353),(34,103366643843242),(36,463914747386011655),(39,3800421136337515962385),(40,1785979),(41,934000),(43,594273483849850427323231625254),(44,8670811983992216232071),(45,8412670174545501626503),(46,516155),(48,932341891634348177),(49,103366643605651),(50,927820695726317583),(52,12416557227),(57,8633923006042299809964),(58,510085402036187522577743298694),(59,1115146161251131626764374315927113725758259206),(62,16174530623),(65,7489887057315329925199),(67,284753714274889124271362351123),(68,15704998011),(71,517946946456313882),(72,1099005867260027064),(76,120960977551507),(78,4422090234580950779851825938088083),(79,3947868970543292342289),(82,4243142982560129671199),(83,783669220344184862),(84,70727990132025895273488401),(86,4949502222217864907176723403309212),(89,10604445847),(90,129205167063215),(91,62128917282895),(101,914333540841504926),(104,61812306810992249411867769276568322077),(105,1058448728715944075),(106,16108044469),(111,73752740133252780516671644),(112,981886983952629915),(113,1026944424327389391),(114,83566574952471),(117,71032693923598063587532955),(126,8080583716080498516056),(128,1099010266178748593),(136,1053940180883562619),(142,2028404386284037923462673126735878),(143,20273059675298506630365632339019890722),(144,91819019944070),(145,94018043199622),(146,62568515887658852229988495),(147,124804368777350),(148,2150183021712667094620374800023562),(149,581900130225998084411711160368),(156,130307833077937),(159,2089335797133173826439968242941962),(161,247607957310063223079140941863),(163,9003020034147788226716),(165,262473514573395310948597170186),(166,11678318759),(167,8892357587952801013936),(168,1053944571010342955),(172,554649731186174852289863663647),(177,1080987066475487262),(178,981870484633411611),(185,11678195775),(186,10994736881380184383498),(190,8855491123050265829530),(191,119855358263358),(193,927820695726858321),(195,1062978716488294539),(197,837765199746654346),(198,1053962721006289067),(199,1053937981860438154),(200,1053956124741828779),(204,15705276539),(207,132506923532469),(210,1080987066072694873),(214,15705022587),(228,1008905284121591904),(230,1062974870412394684),(234,132503232192626),(240,72544183171941937179738258),(245,52592073574372156524445727),(246,2312442300355490579888528234397714),(248,12483723443),(249,12081062034),(250,70729023428980979902242951),(253,13724927093222941556818),(257,12685041810),(260,1085491220020134069),(262,1802421),(263,517964540790104138),(272,1080987069696835665),(275,149740858133952791611862970866698400653326),(278,4501419935183594053661),(280,770182610516664370),(281,549472143847866394),(282,549472143847800858),(283,549471593488007194),(290,15101026479),(295,12550791341),(296,391232577802429390984587894826),(298,71031291790884683142807696),(300,8633913992795529773222),(304,102816686669997),(305,8744810635517526139046),(306,132506923434160),(307,129207985979598),(311,711654509138894875),(316,123709756661965),(317,14698537165),(318,481917598943272974),(319,12550774954),(323,129207382008013),(328,436896997912944662),(335,1080994218401956027),(338,8670996659618042208395),(341,1058466323519627465),(343,837756402310529047),(345,86),(348,4501275802401184669725),(351,1058448728716075162),(352,56220880485836167766835242),(354,132506923434153),(358,119310971953354),(359,1053963823470985419),(369,12617900201),(373,495439944778072134),(374,495439944778072078),(375,495439944778039310),(376,3210012722242284470303),(385,4169428079254035374094),(386,8657977441),(391,1026937277300465809),(393,10604445719),(394,1058448728514674830),(396,4280162589091381600311),(397,1085492319867273425),(400,73753330447078637176291496),(402,98967590600806),(406,125359426838732),(407,4501523500931586908202),(409,3948017612972643049501),(410,70375925309487),(412,4759768921210364354577),(415,13724927093222941294642),(417,98967590600818),(419,132503029923886),(421,1085496718115152076),(422,594281949429992064916152246443),(426,3210012722792375926809),(427,33249260316405857410867217),(428,48384350765078),(429,48384350666774),(430,47834259308566),(438,1058466323519676623),(440,8670996655768945770638),(442,460561452497193961191765311535),(444,981883686357368922),(445,576514084456497177),(446,549489738181656602),(447,549489738181591066),(448,4501415426636164587551),(450,96768768565387),(454,73753330406539092764852392),(461,986403780672577695),(462,98967590600758),(470,941312800562167878),(475,463918595744325646),(476,1085492866602901675),(477,1080994218401956011),(478,56826413369841905283326031),(479,4243161012903637934105),(480,1026922431678636204),(482,508950193568473105),(484,53332488683600),(485,70375254491224),(486,70375254491216),(487,70375254458448),(490,576527830096863294),(492,1022384193340588082),(494,995345550394482719),(495,1058466322915647630),(499,16175112400),(502,272378546745897613339436376078),(505,4058752127208774099023),(510,914281307998478367),(511,72846193301955953277927593),(513,131957033337000),(516,1058466873409659027),(517,4501415426636164358173),(518,1058466322915647623),(519,1085491220020134095),(528,1085496716772851885),(532,8892389113150192607367),(534,1080994218401956012),(535,131957100232815),(539,15705161839),(540,481935193277063182),(548,8744333213820420685904),(551,70376932360251),(552,1085496716705767594),(553,132506519584814),(556,1080980472493310064),(559,4501528034770401583191),(561,950326599370039346),(564,8412728728488490164412),(571,4169428079254035488785),(572,508932599234945041),(573,711647912807227407),(578,1067478468093370536),(579,463901001410535438),(581,20439192892361412631107624969131540538),(584,1085495068646301872),(592,436899197137412125),(595,932341341543014539),(597,1058466323049865370),(599,8707921672960638042284),(600,70376932360254),(602,14351864145614343323654),(603,113813010628742),(605,15089887040847405711394),(606,14315123789751604543522),(607,851243555451494426),(609,62128917250065),(610,3186987),(611,1008889887065841751),(612,102816753746073),(614,14942313105852063088706),(615,711649014735487006),(616,2028448957264014187371642338213922),(618,80273610948710),(619,80273610948722),(620,1080944184179867760),(622,1026923531458674856),(625,810742502202245148),(626,8670811975195317911691),(627,4243165518152532975642),(635,131957100347573),(649,9003056068443237875896),(650,128104917229738),(659,4243142982560129671193),(664,702645111263797276),(667,1080947480969617497),(672,123706735583278),(673,8412728728488490205391),(677,576527829693874223),(680,12349464749),(685,1067478470241165512),(687,80273610948662),(689,837749804301860922),(690,927821796849270862),(691,576527829425438767),(692,113257147588662),(693,539769061058762446553242501160),(694,1080962878159519856),(695,123709756686490),(696,8855148803289835233310),(697,3948067152569081397327),(698,1026919683100868776),(699,247725470450499606),(701,4501487489728901693519),(704,1058449279075868826),(706,3800308532600855978026),(709,47152608240772939803607071),(710,932341341542932614),(711,936862535235526815),(712,16108044399),(729,8892389113699881304268),(738,8670996659617572446408),(743,14161445043),(752,15100739607),(754,8892393618399490187463),(766,517946396499173398),(773,15705350267),(774,72846414644858892733243558),(777,15704481894),(784,4169428084752130891850),(785,16107815023),(786,125359158403281),(787,113813011112078),(788,16107552879),(789,33247747651866065744683025),(790,6420237140058287759494),(791,1058459725644046478),(792,981886980193509403),(793,1080943082252017745),(794,1099003668102447292),(795,517972787932479526),(796,1302582),(797,932341891634348167),(800,1080977169931051089),(801,101716369588254),(802,16375980203),(803,132506923630800),(804,7490080713748104462364),(805,132506923581642),(806,1080977170870689822),(807,6789194519733701263386),(808,16443138194),(809,576514084792041503),(810,414381199000559647),(811,128104850071694),(812,13825335343),(813,1062978719844114637),(814,125359426871496),(815,711631967002976286),(816,1026944424931451080),(817,581027580426731570),(820,414381198463688733),(821,1876188),(822,12483256406),(823,125359158419656),(824,932341340804694166),(827,1876156),(828,936862535503962271),(829,102816686686381),(830,12550815898),(831,986391133402873998),(832,1013428677374443634),(834,576527829425578046),(835,132503769120943),(836,986399381686542483),(837,119302850658326),(838,576514084792033297),(839,1085496718114914480),(840,1053958323832209555),(842,119853613244499),(843,4759620302422661128209),(844,8265069165717538734161),(846,4058499894839288782862),(848,2914864813214439620639),(849,837756402579324955),(850,15705260155),(851,1067476268666970208),(852,32342344752912631104512026),(853,1080987070167130256),(854,4243161012903638130719),(855,1053939631262097546),(856,927828390495969310),(857,119852807610407),(861,846779546699251858),(862,1085491219147604166),(863,70730278001253119577145547),(864,132506990534857),(867,265742617940377622),(868,8855486591412219510928),(870,1067432284041068560),(871,125358889861273),(872,11145143210644324641226432585244332928704262127622),(873,33249260347934903093248014),(874,227),(875,129207784136843),(876,1058466322848465038),(877,129207784038539),(878,1058466322915647686),(879,128656685883470),(880,131955220668463),(881,8043474033707938406451),(882,12550750362),(883,1058448728581857422),(884,14764908605),(887,8855419025868774957083),(888,252231819058208793),(889,34156212967058508525740046),(890,963148483613934191257938182154),(891,14765433011),(892,553996086655246361),(893,134155519877308),(894,96218677321870),(895,783705503623798799),(896,981871590655615111),(897,95667175809040),(898,134156593750204),(899,16376365243),(900,16376496315),(901,113262180917326),(902,128653464657950),(903,986391685037965471),(904,4501523517975896342554),(905,1080925489059192903),(906,391843957598208031),(907,38991658103708128400105489),(908,1062974871083516104),(909,129207784661197),(910,508966138500882511),(911,1049464069583937707),(912,71032730817082911062605962),(915,11678236735),(916,53332287078425),(917,114363102478471),(918,1085491219147604103),(919,15704391786),(920,114363102478536),(921,1008927827197239452),(922,8634058125577939419334),(923,129207784259659),(924,8670996659067816632520),(926,14765400237),(928,79167991635984),(929,8707921672962785788108),(930,15839535317),(931,11811659833),(932,134156526633141),(933,8855491099955487432747),(934,102264782938136),(936,15839494331),(937,837768498281513018),(938,579412157937698083680151027770),(939,1080963428250927248),(940,103366643761299),(941,8855274904080005603375),(942,576523981604741182),(943,594279229088499364041874554911),(944,995415378242396298),(945,102265185591326),(946,132506923376839),(948,102815746965650),(949,927791556923678742),(950,123709756620947),(951,120960977633482),(953,4169459582458443063313),(956,14765482165),(957,4243165518152532975645),(958,1058466322848489614),(959,66499000698567076326113426),(960,4868360204402791544166196729479310),(961,131948911910951),(962,12550815914),(964,594281947880267333963476230187),(965,8634085135073625366571),(966,129207985717422),(967,38992100915650535166238770),(968,1058470171944542378),(970,129206173646957),(973,8043708236831480209423),(975,14832787602),(976,123151745146919),(977,12483674158),(978,15637995654),(979,129207784546474),(980,123709756481717),(981,927828394320977935),(982,62267059155462897364172935),(983,10603716655),(984,3210012722242284470297),(985,7600896314770914394139),(986,97318524043280),(987,129207784562827),(988,56522004942434021105074193),(991,15637995687),(992,8412526042313250930856),(993,1044958823440687288),(994,12483543103),(997,810742502202261534),(998,56220880431786372215734319),(999,463901001544753174),(1000,1053941280395296874),(1003,129207784300717),(1004,67706708771832171680366650),(1006,508960090112909329),(1007,927820695726727249),(1008,8265123232005697019962),(1010,8855504605810728960144),(1011,986391685037899935),(1013,123156980039743),(1014,131953073193023),(1016,63229100056630),(1017,1099010266178748588),(1018,15704383535),(1019,517963990765715478),(1020,1058470170803527855),(1022,8043618117555973234715),(1023,12550865072),(1025,8670987639219748421766),(1026,837753100084912186),(1027,123709890707579),(1029,15704408175),(1030,12550799529),(1031,128655343607866),(1032,71335294263840300300902575),(1033,391858252256043039),(1034,130306893635789),(1035,131953878491194),(1036,131956428628064),(1037,837768498281513083),(1038,12483256422),(1039,123157785567328),(1040,1080966173405634672),(1041,131953878589552),(1042,981871590654828571),(1045,113262180819002),(1049,10603716663),(1050,12550799535),(1051,1080977170870960242),(1052,576527830096527407),(1053,549501284328939582),(1054,15839617194),(1056,391223208147662505839962611737),(1057,127557846081720),(1058,15839617226),(1060,8707921672962785812686),(1061,576522881220706321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2401082,get4 s2401082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2401082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fc39583010dbd 0x8043a487ff03b6 0x194c17e81110ca2 0x36c1c1870d0022) (w 0x22424e80d901ae 0x6641cf86010722 0x4cc00d847f0d4a 0x7bc01381e083b7)) (q (w 0x2240d681db0482 0x76e35281990746 0xa7c24283b907fd 0x98410d821283c3) (w 0x940c786af028a 0x784360817d0c26 0x7cc005868905a6 0x16a4254824103be))) (q (q (w 0x6641d0866f0746 0x76c30580450d4a 0x22400d847f035a 0x45c02d85d882fb) (w 0x194c30c822b05fe 0x4408880270cf6 0x35c06d823d0e1a 0x76c022817d01b2)) (q (w 0xe841cf83a50c02 0x12740cc83910cde 0x11fc044860b0d4a 0x1212008c1ad0036) (w 0x29c012401b87d2 0x2262a0802480b7 0x212a053c2690b09 0xa2c01d40db8966)))) (q (q (q (w 0x44635480148077 0x1e220bec2e51029 0x19dc0e64199845e 0x73613681a6835b) (w 0x1b4a0d5c26d0355 0x9ac10b41db887e 0x82e136862a83c3 0x2102094c11b0251)) (q (w 0x2c272421381e6 0x9463d782508477 0xd3202bc6e100ad 0x9a40ed4257830a) (w 0x986129870e83b7 0x9ae313855b05ed 0x1332136c3310ca9 0x1372141c397072a))) (q (q (w 0x1ff2144c2530cee 0x59c39b429782ca 0xb4e02e86a0853f 0x115a16ac6f70ae9) (w 0x107c424845b0e3e 0x2ac2cf42db8f4e 0x43c01442df8a2e 0x70410540298176)) (q (w 0x51402a81aa8177 0x157c26a8565099e 0xb6e16d85b285c3 0xe3a092c1250371) (w 0x10620dcc38b0f3e 0x48200dc4130036 0x7e18a80cf003e 0x1d32172c7130bb5))))) (q (q (q (q (w 0xd7c367835b015e 0x165c24185ac85f7 0xbee38d82fa85ff 0x1c2c14a82ff0daa) (w 0xacc0288011058e 0x4d440d4345903a 0x1421a6c1370262 0x1b541a682ff05f6)) (q (w 0x207415982950022 0xb34312876e85f7 0xd14008805106da 0xbec38542cd869a) (w 0xe8c14342cd859a 0xbee0088051050f 0xaa405b86dd0e15 0x2de0088051055a))) (q (q (w 0x11f411286f90e99 0x1c141c88823016e 0x4402884990c6a 0x19b4166846d069a) (w 0x82419040b784b6 0x2dc40f88070f52 0xb34028812f08da 0xab42248718816f)) (q (w 0x127440383d705fa 0xb341a68051094a 0x8261fc882305f6 0xca43db80610e41) (w 0x1c7438540618646 0x58436a80610032 0x106c212881b02b6 0x44028866f0e32)))) (q (q (q (w 0x208c05b82fb069a 0x66104881f07f2 0x109423886450829 0x6420086d51036) (w 0x6a00cc0b70022 0x1b5440e866d0106 0xe7c40f88230e16 0x206c21281970936)) (q (w 0x1860288011016e 0x5ec03086d50e41 0x4405b881b0302 0x201c1eb406180a2) (w 0x1884175881f05fa 0x1c2c14a82b1094a 0x20e0288011058e 0x206c21280611079))) (q (q (w 0x18611480b70022 0x4424680830825 0x2dc041876e816f 0x1b54235881d0cda) (w 0x208c00c806108fa 0x6601382cd00a2 0x139a030c0110961 0xfb4177408384de)) (q (w 0x10c430340b78f56 0xe9c32e84590303 0x8b429c41978752 0x82625285530bea) (w 0x824218875f0aad 0x12941d5875e844b 0xb3c3b2829c845b 0x191c3fa8346859b)))))) (q (q (q (q (q (w 0x197415482cf8922 0xe7c166831707ce 0x6142e042cd895a 0xa6c1bf858d018e) (w 0x14f42fc822d0aae 0x16443118629032e 0xe7c1d58391059a 0x822116c2b1094a)) (q (w 0xac41168431020e 0x8b61cf83ab0722 0x1bbc1be83310c39 0xe442fc85eb0aae) (w 0x1bc252839f0756 0x188c314822d0c4e 0x1a541be429b832e 0x14e42f385530182))) (q (q (w 0x1bc14d84310bea 0x188c31481970c4e 0x12941cf83ab0722 0x1e94167429b845a) (w 0x8b425683170e5a 0x99c2f2422d8536 0xa6c1168437083a 0x744132422d873e)) (q (w 0x10dc01285b30636 0xe7c1d483a70cb2 0x10fc1a34267895a 0x99415881070412) (w 0x99c18b87350d7a 0xe7c1d483ab0722 0x892104c22d095a 0x12941cf83ab0722)))) (q (q (q (w 0xbd415886290b1e 0x188c11681970622 0x115420141978412 0x543ae4209855a) (w 0x195432f8662844b 0x714044827f0f9a 0x6ec1128107022a 0x175a112c331032a)) (q (w 0xe4411283db0e6a 0x1cf40cb839f0752 0xaa410480510af6 0x4b41c8839f0cba) (w 0x89619881350e7a 0x2f406382430b7d 0xcc4112853b06fa 0x66c02883ab032a))) (q (q (w 0x89639e8391073e 0x167c27c83570049 0x15340dd81d3038a 0x8942fa8197020e) (w 0x52116c73d073e 0x17d41ed822d07e6 0xfe41cf82250bee 0x170a112c73d032e)) (q (w 0x8b602e8015077a 0x4140e381eb0ab1 0xb9c15b85730306 0x1cf41cf85fb0c3a) (w 0x41439a85dc820b 0x186c39e839f0752 0x17ec30d822d0c2e 0xfec1048195044a))))) (q (q (q (q (w 0xe7c0cd865d0552 0x4d439e812d0722 0xc642cd41058566 0x4120e3c5d10b62) (w 0x4160ce8195107a 0x14fc063805106fd 0x105c05440c78bf6 0x31c28182b1020e)) (q (w 0x6ec0e2859503a6 0xeac1cf8391032a 0x112054c19d0e7a 0x65405485c30266) (w 0xc0c27c40a98336 0x1dec2fc85f50f36 0x11d424b40c785ce 0x17da099c19b033a))) (q (q (w 0x1dec2fa86b30c6e 0x31c0e38735051e 0x27c29240c7845e 0x41c06384eb0a76) (w 0x11f4233883d07a6 0x74c0e287a30266 0xe440ca81bb004e 0x2a408283a90756)) (q (w 0x8bc39e839f033a 0x31e0ca827e813f 0x31c41e87550b79 0x119c1cf80510662) (w 0x65439e819d092e 0x9fc2da40c78336 0x654054809f018e 0x27e159873d073e)))) (q (q (q (w 0x14b201ac0350ec1 0x16d4054c0c104de 0x1d1c04740c782ca 0x1ba418c41058bfa) (w 0x1ac43fb4133811e 0x20ca0cec54d0ab2 0x5241fb41c7820e 0x1ce20e9c49f0532)) (q (w 0x16a20f5c36b06de 0xe4406d42098fe2 0xdb4155828c844b 0x13140008174845b) (w 0x16ca000c4bd03da 0x130a0bac41d0cb6 0x4ac2ab41ed86ce 0x183c22f85e28257))) (q (q (w 0x1441f183e10be2 0x9962b386168487 0xce1658033082d 0x8da133c28f1025) (w 0x20440c5426f82ce 0xb0c20f842108b6 0x170a0c5c30d08a2 0x165214dc05d0cfa)) (q (w 0x8e42d6825704d2 0x1742e184430c22 0x1742e186e50536 0x17ec1c980da84af) (w 0x35c302853f0a06 0x20cc0e380fb0206 0x95c02e85c30b5a 0x1b9c088861a84af))))))) (q (q (q (q (q (q (w 0x2f406b80f70bf6 0x1742e181c70c0a 0x74403e80fb0a7e 0x18742d682690b2a) (w 0x170c33e807d84ae 0xf04343411180ba 0x744308823902ee 0x187402e85c30222)) (q (w 0x1742e186e504ae 0x9a42d6407d80fa 0x1b9203ec07d0b2a 0x17b2088c1f3019e) (w 0x181418283cb098e 0x41c07f86050726 0x3ec3f3853f0bf6 0x12c2088c111049a))) (q (q (w 0x12ac028417780fa 0xd542f341c78022 0x24c07c804703b6 0x165403e821b0d76) (w 0x8f40b381df0b5a 0x44411c80ff0a46 0x10ec12a861a8127 0x7540f781030b2a)) (q (w 0x44411c809304ee 0x5dc12a801083b7 0x9dc0ea81ef03b6 0x181418281030126) (w 0x24e0888239020e 0x1f428180650de5 0x1654049861d086a 0x1c0b387688223)))) (q (q (q (w 0x35c11d80750222 0x446081801100a2 0xdc404d806b09ad 0x35c11d8111038e) (w 0x1ae308801100a2 0x41c30283050961 0x24c30e843500d6 0x82a035c59500fa)) (q (w 0x70421a86e502ce 0x140c04b85590b2a 0x185a049c05300d6 0x75610c8111828a) (w 0x16b403e81db8156 0x43c0ed85228473 0x16b42ca807d0126 0x24e035855903be))) (q (q (w 0x16b42ca807d03a9 0x1c1430e41d58156 0x12c421d84350c36 0x80c2ca830500fa) (w 0x148a0edc0930ca2 0x76c302811303aa 0x1ac2ac81df0b5a 0x148c087825483ab)) (q (w 0x15640ef85950472 0x754008809300d6 0x80c0f9820104ee 0x121c2d6406b8126) (w 0x6ec2ac804b0c2e 0x140c07f825304ee 0x24e1158595021e 0x6f40df81f90001))))) (q (q (q (q (w 0x1a740d58219042e 0x1f421a860f0af2 0x12c400884050222 0x8bc2d6807d0156) (w 0x142000c4350a46 0x1ac03e883904c2 0x165404980010ab2 0x2ec28140018c3a)) (q (w 0x59c08381150ab2 0x418286050f0a 0x165430e843500d6 0xdc408180648003) (w 0x1844008805101ae 0x10d41828177008e 0x194083860480cb 0x19600085950c3a))) (q (q (w 0x18bc3be803b0519 0x184412984b10022 0xc140bf830500fa 0x140c2ee81150c0a) (w 0x1942ac804b00aa 0x187421a8001008e 0x1812000c59500fa 0x1f41324055822a)) (q (w 0x2032c59500a2 0x152c30d4001804e 0x1562035c07d0022 0x45408385030ee6) (w 0x24e2d68617028a 0x140c2ac81c105a5 0x165206bc115020e 0x9c30e849f0126)))) (q (q (q (w 0x19603283050c0a 0x1f418280190961 0x24e2ca84410002 0x35c23c81430471) (w 0x140c2d6860f0b9a 0x35e08a81070ab2 0x14a088c2270c55 0x1814089852301ae)) (q (w 0x42e185950126 0x18140a7861c80a7 0x9f418284790376 0x184430d806b02de) (w 0xa9439040938096 0x24c0a7c6d501af 0x42e185950c22 0x24e03280530bba))) (q (q (w 0x17740008611029d 0x5da0d5c06500a6 0x10ec30281bd860a 0x6ac08380110c36) (w 0x24e2ca80930ab2 0x1aa02ac30500a9 0x24c2818055029e 0x19400085950c22)) (q (w 0x122a000c0530bba 0x101430785cd0732 0x14e02883770022 0x19630e84310c2d) (w 0x6143fc80cb0089 0x88c1c6883680d7 0xcb41a1811508da 0x1844182860505c6)))))) (q (q (q (q (q (w 0x1f5c03e84b10002 0x1b5400084130846 0x53e00881768127 0x9c400085510685) (w 0x4b40ad825882ef 0x71423683428357 0xd0c3a480010396 0x9c00081cb038a)) (q (w 0x7561068342837f 0x89400081cb038a 0x1ed4013861d0c0a 0x6422741db8002) (w 0x185c218822f03f3 0x41c41b42038c3a 0xac41ee85fa841b 0x156404986fb0932))) (q (q (w 0x96c24e810708da 0x7e430e86170862 0x6fc0ed86170862 0x40e281cb0686) (w 0x24e013861d045e 0x17ea0dfc0270405 0xbc15882bd0eda 0x47401e804709ae)) (q (w 0x50430d81b70c76 0x5ec0bc813b0292 0x86c1e08017042e 0x9240f3827705c6) (w 0x8d411b82470496 0x14fc2ac85230156 0x43408381130a06 0xc1402a86050b5a)))) (q (q (q (w 0x17342bc81bf093a 0x403e86110c1e 0x472017c6170126 0x85c30d82bb0282) (w 0x2ac3eb8049078a 0x140c0c185590496 0x41c29f85230686 0x44c10d8223022a)) (q (w 0x16b413b82e3021a 0x8d418282470c0a 0x1f430785cd0962 0x177430e84310002) (w 0x1b54049822f0032 0x8dc01780270c2e 0x5a017c22f0032 0xf621683bb025a))) (q (q (w 0x1260db87bf05f1 0x4400c80b50001 0x72c1a14055837a 0x1540cd8001049a) (w 0xa4416c805280ab 0x17743ef82ed0d1a 0x16409280470a06 0x2c410c813b062a)) (q (w 0x8bc182807d0b5a 0x8fc0ef80390eb2 0x14fc0c287e70ab2 0x4402a8581019a) (w 0x17b40de80510002 0x19201cc1bd0032 0x117201cc039004e 0x96c0bb40538092))))) (q (q (q (q (w 0x914000405584ee 0x6b202cc0390c0a 0x72c0e2834304b6 0x2032c0010272) (w 0xe1406e4093906a 0x17ec15880990716 0x4026843905da 0xf43a2404d8ab2)) (q (w 0x177407183170616 0xf4c2818093009a 0x18440868107022a 0x186c01c86050002) (w 0x1812026c06505fa 0x19602680390d02 0xac414982990da1 0xa5c3988023005e))) (q (q (w 0xb5c13d85c30bf6 0xcb42f68059106e 0x45408685590a7e 0x18443078579020e) (w 0x9c30d80110c2e 0x1814026806506be 0x4c00140238072 0x189c14780470bda)) (q (w 0xac415e82b505ea 0xdf4199837f0bba 0x156428180ab0182 0x183c2bc8107022a) (w 0xa8430b80390c0a 0x17b439a876a8007 0xe441eb835f054e 0x186c00883770006)))) (q (q (q (w 0x1564055810d0a7e 0xa040898523020e 0xf5a001c0390c0a 0xc2fd839f06de) (w 0x17b2001c0390c0a 0x185c08385590e2e 0x140c18885dd05fa 0x53c0118003063e)) (q (w 0x1812001c0390c0a 0x1aa009c039041a 0x4a011c10704a6 0x181418e8311063e) (w 0x8c00040138072 0xe430280030daa 0x10641fe85fa809b 0xf5c0b38391073e))) (q (q (w 0x14fc05f832d005e 0x170c083810d0ab2 0xe43028611009a 0x4c14080030daa) (w 0xf5c14a83ac8027 0x1e44158832d0bba 0x6143fc85ed0f4e 0x184402880190cc2)) (q (w 0x400186d50c2e 0x13601c86050026 0xf0202cc1cb03a9 0x184402a801702f6) (w 0x91c15c40558002 0x41c17181670ab2 0x1540d985c30a7e 0x18140008835021a)))))))) (q (q (q (q (q (q (q (w 0x85c09d80590072 0x17b40898523015e 0x1f430887d70cba 0x4c00186d50002) (w 0x195a02ac0390c0a 0x11f4193840305e6 0xa34196846b07ae 0x16632e87a70832)) (q (w 0x14fc08380bf0ab1 0xbc01c8605021a 0x1640b381850b86 0x154013821b022a) (w 0x18440018013009a 0x1b5401c86050002 0x67c16283428007 0x177418b81970fae))) (q (q (w 0x202c218843d0c3a 0xe430280010006 0x62d686d50c2e 0xe25980270a41) (w 0xbe2009c0db09d1 0x3dc0a386ab003e 0x1fe403583830ec2 0x160407686d70046)) (q (w 0x1fcc36a870704a6 0x11b40e881cf04a6 0x93c41a81cb0512 0x1e840ac854e803f) (w 0x8e39380250966 0x16ac017c7830aed 0x8e39380250046 0xe62d584b30b41)))) (q (q (q (w 0x17e2001c0030a31 0x1a413b403f807e 0x136129827f032a 0x15342fc80bb09f1) (w 0x77c011875c80ab 0x3b41d2867d00aa 0x1c9c0128001022e 0x83c02a40598c52)) (q (w 0x18a41588059073e 0x401382b30826 0x9418986d50722 0x59c246801f0e4e) (w 0x134144880d03ae 0x1662368253008a 0x1cc0c7800b03e5 0x94c236804500b2))) (q (q (w 0x5fa02cc04d003e 0x18a41e886890046 0x58420881d708fa 0x1140f9880d02ba) (w 0xc4c00f87270512 0x13402c87f30e12 0x8e0ef802704a6 0x1ccc14e802105c1)) (q (w 0x62411e81b905ee 0x8605981670822 0x53401080cb0831 0x20403d807f0c52) (w 0x1ffc3f281150216 0x8c097820103de 0x7c39380250daa 0x13402c87f30e12))))) (q (q (q (q (w 0x28a010c02704a6 0x842011c3510116 0xf4408b40658446 0x5740b081d708fa) (w 0x8c0328289101a 0x164010824101da 0x242010c04d04a6 0x51c406815d02c2)) (q (w 0x8c03281070512 0x94c07d82410e1e 0x11f41cd80de8047 0x5740b08411020e) (w 0xa2402285cf101a 0x94c3f9870901f6 0x40c3f24059804e 0x16409782010ffe))) (q (q (w 0x8e01387090046 0xec202cc4ab00e9 0x2c0c780590cb6 0x19442e7823d000e) (w 0x1eb40914059869e 0x3dc07a87330b8a 0x1cc38780d3019e 0x41c08180590482)) (q (w 0x114406815702be 0x11b4246834f0512 0x1b5401080fb0046 0x13400f82530cee) (w 0x17e425985ee8043 0x9400e85888047 0x1ca4286401d8b0e 0x1fb438182690fba)))) (q (q (q (w 0xe4c00940598fd6 0x6941b385310a2e 0x13a426185208027 0x20ec01f85aa80cb) (w 0xacc000801300ca 0x884027401380a2 0x1e842ff826b00ae 0x7402c801309f6)) (q (w 0x41c38780f70c52 0x401382b301f6 0x75c33b870708d6 0x10441208289101a) (w 0x1d4400f804d00e6 0x94c0108779008a 0x13ec105854e8027 0x7b42ab401d8d4e))) (q (q (w 0x13b201fc20b0a0e 0xfc27485010426 0x7340ce403f80aa 0x7423984690f56) (w 0x59c3a88707007e 0x94c3bc80450cee 0x9c3148727004a 0x104400983130ede)) (q (w 0x1d4400f82b300e6 0x94c022870708d6 0xa2440681d70376 0x4e02680210ef2) (w 0x17fc27d804f0ba5 0x16a00ec2210b12 0x11c1738015034e 0x3cc31480f900ea)))))) (q (q (q (q (q (w 0x7342a2403f822e 0xc4c12887ab0f9e 0x41c044832d0a86 0x10c0788629007e) (w 0x18c046818f0846 0x194411e80070016 0x6ec0eb801303be 0xa24022880d02ce)) (q (w 0x1c1c3a8877908d6 0x94c33b80270042 0x4aa009c04d003e 0x860b38411039a) (w 0x840e684b30aad 0x12dc11087ab003a 0xdc31686af0822 0xacc022862902ce))) (q (q (w 0x1d5c0dd8173004a 0x86246847c803b 0xcec3678411070e 0x11401d817d0d5e) (w 0x7740b087570cee 0x1ffc00f8253021e 0x1c0402680130992 0x42400e8005000e)) (q (w 0x3fc08781130ffe 0x7c129804d0992 0x194200ec0270026 0x1ccc1464037812e) (w 0x1cc209838305ba 0x1d4424b834f006e 0x44c0848677003a 0x4c00f8253009a)))) (q (q (q (w 0x1d0410c401d8daa 0x10d425987b8806f 0xfe27685570a9e 0x11e427880b1006d) (w 0x77c3728167004a 0x2c401740378cfa 0x77c01280370b56 0x6ec012803f0cfa)) (q (w 0x2e41a48028805f 0x63400283b10e66 0x1c2438284270d5e 0xb5410381ef040a) (w 0x19f401781d90772 0x43c07f801d0dca 0x42426487ff0226 0x7c026801302e6))) (q (q (w 0x1615982530cee 0x9c3a584b30f15 0x12c08a84fe8027 0x51408f8000803b) (w 0x46c0b4813d093a 0x5bc2e486090286 0x128c012822f02a2 0xa6259872e803f)) (q (w 0x1a74378821d003d 0x6642aa801d0222 0x454083851f09fe 0x68c251849f0226) (w 0x16fc2e486090b52 0x18043978443000a 0x1d6c1ba401d8052 0x5440098115020e))))) (q (q (q (q (w 0x740b7849f000a 0xa43004013804e 0x7e07f8002803b 0x2014c0bf046d) (w 0x1274197402f865e 0xfe1db82b2806f 0x16ac27881c10399 0x10e0138013093e)) (q (w 0x1162e084b30b6d 0x13629e84b30a69 0x87c10e836309a1 0x2bc149821706b2) (w 0x12cc0e4404f8946 0xcbc02240518ada 0x17fc259861480ab 0x174c25985da80b3))) (q (q (w 0x4c053805880b7 0x11ea031c0270376 0x6ec0098107014e 0x128c24f81a700c6) (w 0x18c08a81bb0026 0x154c2b880a680c7 0xa2032c0270026 0x7040534029893a)) (q (w 0xa429e853909d6 0x9c00981e900ca 0xa60868115020e 0x151c035c75b0415) (w 0x9c009849f09e6 0x408a81070052 0x3240824029800a 0x149c00040738156)))) (q (q (q (w 0x1402280758566 0x86c11580290006 0xa6013806304ee 0x10a031c06b09e5) (w 0x11e2021c1a30dfe 0x45427885ab0026 0x1ae01480270072 0x1ac03dc1070a89)) (q (w 0xa601380290072 0xe408a804300f5 0x41c0324043804e 0x4c01b40658086) (w 0xa40008043048e 0x4c24f806280d7 0x1ac0148253004e 0x1274000805500ca))) (q (q (w 0x94c12380270026 0x112031c0430052 0x9c009849d005e 0x10c0148253048e) (w 0x4c08a80628027 0xfa41cf84948027 0x7f408f402987d6 0x5a410a82330002)) (q (w 0x51428780bf0222 0x73434e8005027a 0x1484189804b0382 0x142427485050a0e) (w 0x127428685110a36 0x4c20284a3093e 0x9c083810d022a 0xf8c1f08460805f))))))) (q (q (q (q (q (q (w 0x1f32021c1e9093a 0x190a025c49f0eb6 0x154a031c21b0e2a 0x18542eb84fd078a) (w 0x11f4156832680cb 0x124c247832d07ae 0x97413884af0846 0x4c36a81a30f1a)) (q (w 0x1ae08a8027000a 0x15e0a283b700ad 0x15c128829f00c9 0x9dc1eb81bb05fa) (w 0x127c24c847508e6 0xf1c01386d50566 0x41c08a87ab0026 0x11f4364827680af))) (q (q (w 0x1d0c212848d00c6 0x15c1d4839f07a2 0x1b5415981a300d6 0x12c00081e90026) (w 0x4540838027000a 0x12bc0b0802080af 0x9d404f81dd08d2 0x1e34013811504e6)) (q (w 0x412010c0130346 0x7ac06b8021104a 0xc4c36a800100ae 0x4c08681a30f1a) (w 0x41c01380050096 0x1e542254021822a 0xce417480b70562 0x1b5406b859b078a)))) (q (q (q (w 0x59c2d280130346 0x13c425181c10c56 0x4e2d38545093e 0x8ca025c0bf010d) (w 0x167a02bc24903ca 0x166409f80130096 0x18ac0b681690b46 0x13c40e081a90b2e)) (q (w 0x128c2a281a30dfe 0x15c2d38001093e 0x142cb80bf0002 0x842d5852b0a8a) (w 0x41c0868115093a 0x4ca009c02f004e 0x86198837d0722 0x412009c1130025))) (q (q (w 0x1274010402f817e 0xbc40b140218192 0x40f482b30946 0x9c01c8005008a) (w 0x1ec4001404b8026 0xacc02580ff00c7 0x11400081e90946 0xe402c8145000a)) (q (w 0x179a009c013004e 0x3441ed84070e22 0x3cc02184bb09c2 0x46c047824b00ae) (w 0x55424e80c1046e 0x128c07382190bfa 0x9c27b404383d2 0x12c14487528097))))) (q (q (q (q (w 0x40e282e30086 0x4c012811301ca 0x43427140438946 0x4c01282e30096) (w 0x940e280430946 0xe72021c4a30026 0x9c0e282e309ee 0x1962518013004a)) (q (w 0x194021804b0fa1 0x4c01281c505c6 0x13dc02840438946 0x940e282e30097) (w 0x9c02184a30026 0x1cc41a80448087 0xe42518013004a 0x8ac0018001004e))) (q (q (w 0x6ca032c04304ee 0x41409d875300d2 0x86c17180e503c2 0x2a4000822b0446) (w 0x1940868277106a 0x128c00980250086 0x1a400b406581e6 0x9dc1118065073a)) (q (w 0x4c01282e30086 0x10ac01e40178946 0x11d424b87f30202 0x9c2518013004a) (w 0x16d40638104807b 0x10e079859f05be 0x42b781e908c5 0x3c1bc846701ba)))) (q (q (q (w 0xe743a987f3001a 0x43401e85510512 0xb8c24e867701aa 0x9400b80f3004e) (w 0x200bc4a30026 0x2ac00280450bfa 0x154410d822b0006 0x5c01c80d500a2)) (q (w 0x128c009802505c6 0x86c03a4017804e 0x9407f80030aa2 0x5c0b184a30026) (w 0x9c02280270072 0x4c01282e30096 0x12e00280270946 0x4c012803d0aa1))) (q (q (w 0x13dc3e5403d8946 0x9400b802705c6 0x41c01e84a30026 0x9d41e040178096) (w 0x19dc2518013004a 0x133c01082b2807b 0x241bc81070ea6 0xa241ce800d001e)) (q (w 0x433b82e300a2 0x9c2518013004a 0x151c063837c8013 0x3624e83310106) (w 0x15ac01580a101d1 0x112c0c983070252 0x29410f8237011e 0x145c29986e302ca)))))) (q (q (q (q (q (w 0x16d42f885f909f2 0x127c24e800d0a9a 0x40e781bb080a 0x128c009802504ee) (w 0x360708017004e 0x15142cf826d0b2d 0xfe420182a1001a 0xf44159800508fa)) (q (w 0xb8c0898107021a 0x128c00980250002 0xe4424b841b004e 0x2b41d8400d8932) (w 0xacc010816301f6 0x4c012800105c6 0x125c21184990946 0x9c0118039002e))) (q (q (w 0x11b40068005008a 0xf4013800903ee 0x127c22586028013 0x12cc29b83c8801b) (w 0x13ea006c00d0057 0x176a025c6cd0966 0xab415486970dba 0xdcc07f847d02c6)) (q (w 0x1b62015c4b30056 0xa3c1728791035e 0x1e440d783de80cb 0xac17e864100d3) (w 0x940e784b300ca 0x1b5415984a30026 0xbf403486988057 0xb1c0d7862680cb)))) (q (q (q (w 0x1a2c23e40698f22 0xc00680af07f2 0xa5434b816301fe 0x180c032806900b6) (w 0x1b5402c804b0056 0x106c1c8866f0566 0x1bec24b84990072 0x6ec33b840508da)) (q (w 0x4c0128277039e 0x5c013803d0946 0xcec3bf40038012 0x3c083810d073e) (w 0xec00180510512 0x9401382e30012 0xe33b84a30026 0x3bc03c82dd0081))) (q (q (w 0x6840c384170936 0x7140bd8425036a 0x4c01280170006 0xb7442240038946) (w 0x2112004c0030926 0x162006c0030926 0xb1c110805b007e 0x102a007c027073e)) (q (w 0x8c02681630662 0x2cc04e4017893a 0xacc00b8113074e 0x1bc03680e10246) (w 0x40f8800f006a 0x11c00682b1004e 0x61c129825b04be 0x4c01280030926))))) (q (q (q (q (w 0x1243e1400f8946 0x128c009802507a6 0x13200bc00304e2 0x5c01180450cd2) (w 0x94c12f82b105a2 0xc24981870722 0x242518013004a 0x15401c4009804e)) (q (w 0x34004839f0002 0x94c123849d004e 0x2600781670006 0x3600184931079) (w 0x11402682b902c5 0x2408a8103004e 0x91c24e800d02ce 0x26001825304be))) (q (q (w 0x74c223844500ed 0x6ca006c49f07ea 0x94123849d0462 0x7a400184a30026) (w 0x1b3c031400f8002 0x1e9c247847d065a 0x4ec0d8815b107a 0x96c3e081e9001e)) (q (w 0x974004866b0782 0x128c00980250006 0x3e00082b30daa 0x13c26f83f103f5) (w 0xda40e183970506 0xefc225837d06ba 0x10c06383f90662 0x104c04c847d0836)))) (q (q (q (w 0xbf4179833d08d6 0x7ac2b183d70a86 0x151c18185b100da 0x44c08382af0a1e) (w 0x15842d784f30b7a 0x3c02285c10b72 0x94c12f849f093a 0x2433583c1004e)) (q (w 0x4159800304ba 0x9436a86db008e 0x144a007c4a30026 0x20f43d3815b091e) (w 0x2fc32781670366 0x18e401c85450b2e 0x1f04129849d001e 0x19ac1e0802704b6))) (q (q (w 0x94001825d0012 0x3e36a84a30026 0x2f41c583030c91 0x149401081050a66) (w 0x14e408981070626 0x13429e84eb0a5a 0x94c12f800f0a56 0xc0048027080a)) (q (w 0x3e02380010566 0x1340b18313005d 0x40c0878039008a 0xc129825f022a) (w 0x7e00f8162802f 0x2bc00f81130bc1 0x150a010c2b30162 0x11dc2d881eb1086))))))))) (q (q (q (q (q (q (q (w 0x127408382c10a8e 0x170432b82b304be 0x6d40b3803709e6 0x5c1298247001e) (w 0x19ac3e083c10002 0x4c012825d0012 0x9c001825b0946 0x94c1238037008a)) (q (w 0x5c00781b502ce 0x9401380030002 0x165a004c4a30026 0x2431c85450b16) (w 0x5c00781b502ce 0x97c123849d0002 0x94001802704a6 0xc13984a30026))) (q (q (w 0x3e13980028013 0xacc1bc878f0649 0x1f0400487d10052 0x4001825b04ba) (w 0x7a42518013004a 0x1b1a00bc00f0002 0x9424a82630276 0xc12984a30026)) (q (w 0x40f4800f0012 0xc64021854c8047 0x3c001825304be 0x1dbc2a186be8053) (w 0x11ac23983d70052 0x84159802308ce 0x94c0d580010f86 0x4c401380090006)))) (q (q (q (w 0x5c08382290226 0x128c0098025001e 0x129c0fa8120801f 0x4c01281910366) (w 0xc129825d0946 0x12fc00040178012 0x136c19f40218006 0x127408c8149096a)) (q (w 0x7402c83db03d2 0x30c06280090002 0x97c013804d0042 0x7a410c800f0006) (w 0x7c05780010946 0x97c0268021017e 0x8e001800f004e 0xa62e584b30b8d))) (q (q (w 0x401181ff0bf9 0x2fc00f80af0052 0x9c12f804d0042 0x12742308003001e) (w 0x7402c83db03d2 0x2400780270002 0x9c01c400f8566 0x7e007859c803b)) (q (w 0x4ec25e86f507ed 0x6cc042820900ae 0x11dc2cd80170002 0x59c0b8816b0b4e) (w 0x151405f801f0572 0x16ac08a810709e2 0x54c0e5801d004e 0x168c2d4839d0a56))))) (q (q (q (q (w 0x1274007855d0b32 0x128c0098025093e 0x96c12f825d048e 0x32007c0090006) (w 0x4ec1ed821903c6 0x6cc04280470002 0x16c40c880170dfa 0x242df85bd08ee)) (q (w 0x15842dc825f0a5a 0x13cc2e081530b5e 0x41c2a380e5022a 0x4c01281cb0226) (w 0x96c12e87530946 0x3c2cb8027008a 0xe159800304a6 0xc1e740098962))) (q (q (w 0x3e00183cc801b 0x3f2009c0030669 0xc3ec40178006 0x7e001837a803b) (w 0x5fa010c0030d09 0xc1ea40238006 0xe00180608053 0xb0c22c81810519)) (q (w 0x6e2c886230036 0x3a015c6230011 0x1644004400f85fa 0xd62178008805f) (w 0x1a3a01bc0050f89 0x128429e403983a2 0xc0400e403b8b82 0x40c07f85b709e6)))) (q (q (q (w 0x17400a82b3020e 0x10fc2294015800a 0xa2c14283e50036 0x4dc0988135064a) (w 0x4c409b881b0012 0x4dc0988289026a 0x4d4144401b826a 0x1742dd8131026e)) (q (w 0x10c42fa401b8036 0x18a4004401d8bf2 0x16f401485c0807b 0xfe00d834a8053) (w 0xc3a020c01b0cc1 0x6c1b840438036 0x11e00d82da808b 0x35a024c01b0a85))) (q (q (w 0x6c116404b8036 0x6e00d8038809b 0xe61c5809901b9 0x67a00ac015006d) (w 0x54010403782ea 0x13e00a80088043 0xdc02340518032 0x8e00a8022806f)) (q (w 0x5e30181a5002d 0xb1c023c26f0831 0x208405e85910c46 0x16ac06c85c103d2) (w 0x36441080090daa 0xaa02ac001002a 0x4c2e04057802a 0x19c434840138c32)))))) (q (q (q (q (q (w 0xf643904059812a 0xcac00088210016 0x54009802480b7 0x4c02d84aa8027) (w 0x42e081e900aa 0x11941f786148027 0x17ac19580011026 0x25402a86710aae)) (q (w 0xba004c009094a 0x5402a82bf0022 0x20840f48008805f 0x542d580010b82) (w 0xd2004c09b005e 0x1c402280118022 0x2402a800b000e 0x41c00b4007802a))) (q (q (w 0x1c02c82c701fe 0x99c36e400780aa 0x541958011002f 0xbe02f867e8023) (w 0x10c01780110aad 0x242f58337012a 0x4a003c0070b56 0x1e2d580070012)) (q (w 0x12ac0e38591009d 0x20840158055000e 0x1e00a8001000a 0x92004c0150079) (w 0x540014011802a 0x4e00a80288007 0x31a00ac06709b1 0x2c0dc402581e6)))) (q (q (q (w 0x3c00b400b8592 0x2e018800a801f 0x49c00584091005 0x62a00bc0990016) (w 0xa6186841f0066 0x1eca015c82b009d 0x5a017c6a3087a 0x13a00bc40d058e)) (q (w 0x120c02740318c9a 0xc01385908067 0xf62b485a6806b 0x169a021c763009d) (w 0x5202ac5ab0862 0x3ac01c401580da 0xb1c1cf80490716 0x1f841bf40398016))) (q (q (w 0x8da024c5b5004a 0x207c0274059805a 0x1762c8800280b7 0x13a01cc04d0071) (w 0x9e401c404d901e 0x174c21986028073 0x96086802480bf 0xcac1c8800f0565)) (q (w 0x188c16384ab0716 0x17fc2d38631009e 0x112007c0bd006a 0x188c00e8007002a) (w 0x324007804f0862 0x11a003c035017a 0x416386d503d2 0x52a007c0550c46))))) (q (q (q (q (w 0x19541f082d900b2 0xd841b284650702 0x7a415986ad0662 0x188c1738055080a) (w 0x1c40c800f003a 0x64000804f006a 0x6a003c0190012 0x842cd400984be)) (q (w 0x56163864a801f 0x1a00dc6d5006d 0x860268007804e 0x122009c0070025) (w 0x1c004864b0562 0x5401080130daa 0x4c41580210daa 0x16f4027843f0022))) (q (q (w 0x142003c019000e 0x3cc01c4009902e 0x1540274013800e 0xd04151814a802b) (w 0x8dc12182d9005a 0xcc41c086551026 0x94027801d0d5a 0x101400381e90566)) (q (w 0x5400982e70012 0x2600c80570002 0xaa403881d10921 0x1b7400b8041022a) (w 0xc5c005842907be 0x3cc003802b0017 0x3c2d340138012 0xba007c11301ca)))) (q (q (q (w 0x560798007021a 0x74400a81050079 0x3c02786590022 0x1c004800b0026) (w 0x103a005c00101e6 0xa40278197007e 0x6a007c009000e 0x64004800f0016)) (q (w 0x1452005c05d0013 0x183424880530362 0x1c18b800903a2 0x3e21b8002800f) (w 0x443fa80090005 0x3c0058009000e 0x1e02180038012 0x2600187630061))) (q (q (w 0x154a005c05f00b5 0x155c00180070862 0x201400640038006 0x1e2e084f30612) (w 0x12c03787810cf1 0x3616386d5050e 0x40c07f8033000d 0xc081800c800f)) (q (w 0x1474319801e801b 0x3c218803a801f 0x8c00e82b30662 0x3407d810301fe) (w 0x206402d400d8006 0x24006c035001a 0x2c0068623000e 0x60138001001a))))))) (w 0x9c00081070005 0xa 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h80 h95 h96 h97 h123 h124 h125 h126 h128 h143
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u60 := (R u124 Z3071 124)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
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
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have u131 := (R Z3343 u209 209)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s2401082 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z1316 82),(R u124 Z2693 124),Z4136⟩,⟨(R u80 Z399 80),(R u98 Z1735 98),(R u63 Z3136 63),(R u80 Z399 80)⟩,⟨(R u80 Z810 80),Z2020,Z3914,(R u80 Z810 80)⟩,⟨Z1059,(R Z2302 u173 173),Z4020,Z1059⟩⟩,⟨⟨Z139,(R u96 Z1432 96),Z2783,Z139⟩,⟨Z472,Z1799,(R u63 Z3235 63),Z472⟩,⟨(R u82 (R u65 Z859 65) 82),Z2056,Z3936,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1126,(R u126 Z2361 126),(R Z4041 u91 91),Z1126⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1496 u95 95) u125 125),(R u63 Z2826 63),(R Z295 u66 66)⟩,⟨Z622,Z1880,Z3493,Z622⟩,⟨Z926,(R u34 Z2128 34),Z3962,Z926⟩,⟨Z1192,(R u63 Z2399 63),Z4061,Z1192⟩⟩,⟨⟨Z336,(R u126 Z1546 126),(R (R Z2934 u59 59) u185 185),Z336⟩,⟨Z667,(R u98 Z1942 98),Z3849,Z667⟩,⟨(R u82 Z1009 82),Z2224,Z3985,(R u82 Z1009 82)⟩,⟨Z1236,(R u34 (R u18 Z2551 18) 34),(R Z4115 u107 107),Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1325 82),(R Z2721 u181 181),Z4143⟩,⟨(R u65 Z434 65),(R u98 Z1740 98),(R u63 Z3140 63),(R u65 Z434 65)⟩,⟨(R u96 (R u80 Z815 80) 96),Z2031,Z3920,(R u96 (R u80 Z815 80) 96)⟩,⟨Z1069,(R (R Z2325 u111 111) u125 125),Z4025,Z1069⟩⟩,⟨⟨(R Z190 u66 66),(R u124 (R u96 Z1438 96) 124),(R u126 Z2794 126),(R Z190 u66 66)⟩,⟨Z513,(R u98 Z1828 98),(R u63 Z3240 63),Z513⟩,⟨(R u18 (R Z900 u2 2) 18),Z2063,Z3943,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1154 u151 151),(R u126 Z2369 126),(R Z4045 u91 91),(R Z1154 u151 151)⟩⟩,⟨⟨Z307,Z1506,(R Z2880 u184 184),Z307⟩,⟨Z634,Z1893,Z3559,Z634⟩,⟨Z937,(R u98 Z2154 98),Z3969,Z937⟩,⟨Z1212,(R (R Z2457 u16 16) u176 176),Z4093,Z1212⟩⟩,⟨⟨Z343,(R u63 Z1571 63),(R (R Z2991 u60 60) u62 62),Z343⟩,⟨(R (R Z693 u16 16) u142 142),Z1959,Z3895,(R (R Z693 u16 16) u142 142)⟩,⟨Z1025,Z2232,(R Z3996 u107 107),Z1025⟩,⟨Z1248,(R u98 (R u82 Z2586 82) 98),(R Z4119 u107 107),Z1248⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1337,Z2736,(R Z4148 u121 121)⟩,⟨(R u65 Z443 65),Z1751,(R u126 Z3222 126),(R u65 Z443 65)⟩,⟨(R u80 Z821 80),Z2042,Z3926,(R u80 Z821 80)⟩,⟨Z1074,Z2329,Z4029,Z1074⟩⟩,⟨⟨(R u65 Z231 65),(R Z1469 u157 157),(R u63 Z2811 63),(R u65 Z231 65)⟩,⟨Z531,Z1852,(R (R u63 (R Z3247 u59 59) 63) u191 191),Z531⟩,⟨(R u82 Z909 82),Z2076,(R Z3950 u107 107),(R u82 Z909 82)⟩,⟨Z1167,Z2377,Z4053,Z1167⟩⟩,⟨⟨Z314,(R u96 Z1529 96),Z2898,Z314⟩,⟨Z657,(R Z1900 u97 97),Z3641,Z657⟩,⟨(R (R Z969 u91 91) u115 115),(R u98 Z2161 98),Z3974,(R (R Z969 u91 91) u115 115)⟩,⟨(R u96 Z1217 96),(R u80 Z2474 80),Z4104,(R u96 Z1217 96)⟩⟩,⟨⟨Z347,(R u96 (R u80 Z1644 80) 96),(R u124 (R u123 Z3099 123) 124),Z347⟩,⟨Z722,(R Z1984 u167 167),(R Z3901 u91 91),Z722⟩,⟨Z1043,(R u124 Z2268 124),Z4004,Z1043⟩,⟨(R (R Z1283 u91 91) u121 121),Z2610,Z4125,(R (R Z1283 u91 91) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1367 u59 59) u155 155),(R (R Z2752 u119 119) u125 125),Z4158⟩,⟨(R u65 Z450 65),Z1766,(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u65 Z450 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2047,Z3931,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1109 82),Z2342,(R Z4036 u91 91),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1478,(R u63 Z2820 63),(R u65 Z238 65)⟩,⟨(R (R Z564 u91 91) u107 107),Z1867,Z3324,(R (R Z564 u91 91) u107 107)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R Z2111 u97 97) u107 107) u121 121),(R Z3955 u115 115),(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z2392 63),Z4057,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z332,(R u126 Z1536 126),(R (R Z2907 u119 119) u128 128),Z332⟩,⟨Z663,(R u34 Z1910 34),Z3823,Z663⟩,⟨(R u82 Z998 82),(R (R Z2193 u59 59) u171 171),(R Z3978 u121 121),(R u82 Z998 82)⟩,⟨(R u96 Z1226 96),Z2488,Z4109,(R u96 Z1226 96)⟩⟩,⟨⟨(R u80 Z381 80),(R u34 (R u1 Z1666 1) 34),(R u124 (R u123 Z3106 123) 124),(R u80 Z381 80)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2009 u111 111) u119 119),Z3908,(R (R Z776 u95 95) u111 111)⟩,⟨Z1052,Z2282,(R Z4011 u121 121),Z1052⟩,⟨(R u18 Z1290 18),Z2647,Z4129,(R u18 Z1290 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1319 82),(R Z2696 u115 115),Z4137⟩,⟨Z402,(R u98 Z1736 98),(R u63 Z3137 63),Z402⟩,⟨(R u96 (R u80 Z811 80) 96),Z2021,(R Z3915 u121 121),(R u96 (R u80 Z811 80) 96)⟩,⟨Z1063,Z2311,Z4022,Z1063⟩⟩,⟨⟨Z146,(R u124 (R u96 Z1433 96) 124),(R u126 Z2787 126),Z146⟩,⟨(R Z507 u66 66),(R u34 Z1801 34),(R u63 Z3236 63),(R Z507 u66 66)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2058,(R Z3937 u121 121),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1129,(R u126 Z2363 126),(R Z4042 u91 91),Z1129⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1497 u95 95) u125 125),Z2859,(R Z296 u66 66)⟩,⟨Z624,Z1881,Z3496,Z624⟩,⟨Z934,(R u98 Z2145 98),Z3963,Z934⟩,⟨Z1198,(R u63 Z2401 63),(R Z4062 u121 121),Z1198⟩⟩,⟨⟨Z340,(R u63 Z1566 63),(R (R Z2935 u59 59) u185 185),Z340⟩,⟨Z668,(R u98 Z1943 98),Z3854,Z668⟩,⟨(R u82 Z1011 82),Z2227,Z3986,(R u82 Z1011 82)⟩,⟨Z1239,(R u34 (R u18 Z2561 18) 34),(R Z4116 u107 107),Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1329 82),(R Z2722 u181 181),Z4144⟩,⟨(R u65 Z437 65),(R u98 Z1742 98),(R Z3149 u62 62),(R u65 Z437 65)⟩,⟨(R u96 (R u80 Z817 80) 96),Z2039,Z3922,(R u96 (R u80 Z817 80) 96)⟩,⟨Z1070,(R (R Z2326 u111 111) u125 125),Z4026,Z1070⟩⟩,⟨⟨(R u1 Z200 1),(R u124 (R u96 Z1439 96) 124),(R u126 Z2799 126),(R u1 Z200 1)⟩,⟨Z518,(R u98 Z1836 98),(R u63 Z3244 63),Z518⟩,⟨(R u82 Z901 82),Z2064,(R Z3944 u91 91),(R u82 Z901 82)⟩,⟨(R Z1155 u151 151),(R u126 Z2371 126),(R Z4046 u91 91),(R Z1155 u151 151)⟩⟩,⟨⟨Z308,Z1508,(R Z2882 u184 184),Z308⟩,⟨Z647,Z1894,Z3632,Z647⟩,⟨Z949,(R u98 Z2157 98),(R Z3970 u107 107),Z949⟩,⟨(R u96 Z1213 96),(R (R Z2458 u16 16) u176 176),Z4095,(R u96 Z1213 96)⟩⟩,⟨⟨Z344,(R u63 Z1572 63),(R u126 (R u124 Z3003 124) 126),Z344⟩,⟨(R u80 Z700 80),(R Z1979 u167 167),Z3896,(R u80 Z700 80)⟩,⟨Z1032,(R u124 Z2261 124),Z3997,Z1032⟩,⟨Z1254,(R u98 (R u82 Z2587 82) 98),(R Z4120 u107 107),Z1254⟩⟩⟩,⟨⟨⟨(R Z113 u131 131),(R (R Z1363 u59 59) u155 155),(R (R Z2747 u119 119) u125 125),(R Z4153 u115 115)⟩,⟨(R u65 Z446 65),Z1754,(R u126 Z3223 126),(R u65 Z446 65)⟩,⟨(R u96 (R u80 Z822 80) 96),Z2043,Z3928,(R u96 (R u80 Z822 80) 96)⟩,⟨(R u18 Z1081 18),Z2333,Z4030,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1470 u157 157),(R u63 Z2814 63),(R u65 Z232 65)⟩,⟨(R (R Z561 u91 91) u107 107),Z1854,(R u63 Z3272 63),(R (R Z561 u91 91) u107 107)⟩,⟨(R u82 Z910 82),Z2077,Z3951,(R u82 Z910 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 Z2385 63),(R Z4054 u107 107),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z317,(R u126 (R u96 Z1530 96) 126),Z2901,Z317⟩,⟨Z658,(R Z1901 u97 97),Z3661,Z658⟩,⟨Z970,Z2166,(R Z3975 u115 115),Z970⟩,⟨(R u96 Z1222 96),(R u80 Z2476 80),Z4105,(R u96 Z1222 96)⟩⟩,⟨⟨Z348,(R u96 (R u80 Z1646 80) 96),(R u124 (R u123 Z3100 123) 124),Z348⟩,⟨Z724,Z1988,Z3902,Z724⟩,⟨Z1046,(R u124 Z2269 124),(R Z4006 u115 115),Z1046⟩,⟨(R (R Z1285 u91 91) u121 121),(R (R Z2615 u59 59) u179 179),Z4126,(R (R Z1285 u91 91) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1394,Z2753,(R Z4159 u121 121)⟩,⟨(R u65 Z452 65),Z1779,(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u65 Z452 65)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2051,Z3932,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1113 82),Z2356,(R Z4038 u91 91),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1481,(R u63 Z2821 63),(R u65 Z239 65)⟩,⟨Z615,Z1868,Z3328,Z615⟩,⟨Z917,(R (R (R Z2114 u97 97) u107 107) u121 121),Z3956,Z917⟩,⟨Z1182,(R u63 Z2394 63),Z4058,Z1182⟩⟩,⟨⟨Z333,(R u126 (R u96 Z1539 96) 126),(R (R Z2909 u119 119) u128 128),Z333⟩,⟨Z664,(R u98 Z1932 98),Z3842,Z664⟩,⟨(R u82 Z1000 82),(R (R Z2195 u59 59) u171 171),Z3982,(R u82 Z1000 82)⟩,⟨(R u96 Z1228 96),Z2499,Z4110,(R u96 Z1228 96)⟩⟩,⟨⟨(R u80 Z387 80),(R u34 (R u1 Z1668 1) 34),(R u124 Z3111 124),(R u80 Z387 80)⟩,⟨(R u96 (R u80 Z806 80) 96),(R (R Z2010 u111 111) u119 119),Z3909,(R u96 (R u80 Z806 80) 96)⟩,⟨Z1053,(R Z2297 u173 173),(R Z4012 u121 121),Z1053⟩,⟨(R u18 Z1297 18),(R u124 Z2690 124),(R Z4130 u121 121),(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1322 82),Z2700,(R Z4138 u121 121)⟩,⟨Z406,(R u98 Z1737 98),(R u63 Z3138 63),Z406⟩,⟨(R u80 Z812 80),Z2025,Z3918,(R u80 Z812 80)⟩,⟨Z1064,Z2320,(R Z4023 u107 107),Z1064⟩⟩,⟨⟨Z184,(R u124 Z1436 124),(R u126 Z2788 126),Z184⟩,⟨(R Z511 u66 66),(R u98 Z1826 98),(R u63 Z3238 63),(R Z511 u66 66)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2059,Z3940,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1151 u151 151),(R u126 Z2365 126),(R Z4043 u91 91),(R Z1151 u151 151)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1499 u95 95) u125 125),Z2876,(R Z298 u66 66)⟩,⟨Z626,Z1886,Z3517,Z626⟩,⟨Z935,(R u98 Z2148 98),(R Z3964 u91 91),Z935⟩,⟨(R u96 Z1210 96),(R u63 Z2402 63),Z4083,(R u96 Z1210 96)⟩⟩,⟨⟨Z341,(R u63 Z1568 63),(R (R Z2938 u59 59) u185 185),Z341⟩,⟨Z669,(R u98 Z1948 98),Z3865,Z669⟩,⟨Z1021,Z2228,Z3994,Z1021⟩,⟨Z1242,(R u98 (R u82 Z2577 82) 98),(R Z4117 u107 107),Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1331 82),(R Z2724 u181 181),Z4146⟩,⟨(R u65 Z440 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u126 Z3220 126),(R u65 Z440 65)⟩,⟨(R u96 (R u80 Z819 80) 96),Z2040,(R Z3923 u91 91),(R u96 (R u80 Z819 80) 96)⟩,⟨Z1071,(R Z2327 u125 125),Z4027,Z1071⟩⟩,⟨⟨(R u1 Z213 1),(R u124 Z1440 124),Z2802,(R u1 Z213 1)⟩,⟨Z519,(R u98 Z1837 98),(R u63 Z3245 63),Z519⟩,⟨(R u82 Z906 82),Z2065,Z3945,(R u82 Z906 82)⟩,⟨Z1156,(R u126 Z2374 126),(R (R Z4047 u91 91) u121 121),Z1156⟩⟩,⟨⟨Z309,(R u96 Z1527 96),(R Z2883 u184 184),Z309⟩,⟨Z654,Z1898,Z3637,Z654⟩,⟨(R (R Z965 u91 91) u115 115),(R u98 Z2158 98),Z3971,(R (R Z965 u91 91) u115 115)⟩,⟨Z1215,(R (R Z2459 u16 16) u176 176),(R Z4097 u121 121),Z1215⟩⟩,⟨⟨Z345,(R u63 Z1573 63),(R u126 (R u124 Z3004 124) 126),Z345⟩,⟨(R u80 Z701 80),(R Z1982 u167 167),Z3897,(R u80 Z701 80)⟩,⟨Z1037,(R u124 Z2265 124),Z3998,Z1037⟩,⟨Z1260,Z2604,(R (R Z4121 u107 107) u121 121),Z1260⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1364 u59 59) u155 155),(R (R Z2748 u119 119) u125 125),(R Z4154 u115 115)⟩,⟨(R u65 Z447 65),Z1763,(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u65 Z447 65)⟩,⟨(R u96 (R u80 Z823 80) 96),Z2044,(R Z3929 u107 107),(R u96 (R u80 Z823 80) 96)⟩,⟨(R u82 Z1103 82),Z2336,(R Z4031 u121 121),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1471 u157 157),(R u63 Z2815 63),(R u65 Z233 65)⟩,⟨(R (R Z562 u91 91) u107 107),Z1860,Z3317,(R (R Z562 u91 91) u107 107)⟩,⟨(R u82 Z912 82),Z2083,Z3952,(R u82 Z912 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 Z2388 63),Z4055,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z320,(R u126 Z1533 126),Z2904,Z320⟩,⟨Z659,(R Z1903 u97 97),Z3756,Z659⟩,⟨(R u18 Z972 18),Z2183,Z3976,(R u18 Z972 18)⟩,⟨(R u96 Z1223 96),(R u80 Z2479 80),Z4107,(R u96 Z1223 96)⟩⟩,⟨⟨Z349,(R u96 (R u80 Z1649 80) 96),(R u124 (R u123 Z3101 123) 124),Z349⟩,⟨(R u80 Z751 80),(R (R Z2005 u111 111) u119 119),Z3906,(R u80 Z751 80)⟩,⟨Z1048,(R Z2271 u107 107),Z4008,Z1048⟩,⟨(R (R Z1287 u91 91) u121 121),(R (R Z2616 u59 59) u179 179),(R Z4127 u115 115),(R (R Z1287 u91 91) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1397,(R u126 Z2781 126),(R Z4162 u121 121)⟩,⟨Z455,(R (R (R Z1793 u97 97) u107 107) u115 115),(R u63 Z3232 63),Z455⟩,⟨(R u18 (R u1 Z838 1) 18),Z2054,(R Z3934 u115 115),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1115 82),Z2357,(R (R Z4039 u91 91) u107 107),(R u82 Z1115 82)⟩⟩,⟨⟨Z249,Z1490,(R u63 Z2823 63),Z249⟩,⟨Z618,Z1872,Z3488,Z618⟩,⟨Z922,Z2117,Z3957,Z922⟩,⟨Z1186,(R u63 Z2396 63),(R Z4059 u115 115),Z1186⟩⟩,⟨⟨Z334,(R u126 (R u96 Z1541 96) 126),(R (R Z2910 u119 119) u128 128),Z334⟩,⟨Z665,(R u98 Z1936 98),Z3847,Z665⟩,⟨(R u82 Z1007 82),(R (R Z2196 u59 59) u171 171),(R Z3983 u91 91),(R u82 Z1007 82)⟩,⟨Z1231,Z2511,(R Z4111 u121 121),Z1231⟩⟩,⟨⟨(R u80 Z388 80),(R u34 (R u1 Z1669 1) 34),(R (R u124 Z3123 124) u128 128),(R u80 Z388 80)⟩,⟨(R u80 Z808 80),Z2011,(R Z3912 u115 115),(R u80 Z808 80)⟩,⟨Z1057,(R Z2299 u173 173),(R Z4017 u91 91),Z1057⟩,⟨(R u18 Z1299 18),(R u124 Z2691 124),Z4134,(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1323 82),Z2719,(R Z4142 u115 115)⟩,⟨(R Z429 u137 137),(R u98 Z1739 98),(R u63 Z3139 63),(R Z429 u137 137)⟩,⟨(R u96 (R u80 Z813 80) 96),Z2027,Z3919,(R u96 (R u80 Z813 80) 96)⟩,⟨Z1065,(R (R Z2323 u111 111) u125 125),Z4024,Z1065⟩⟩,⟨⟨(R Z189 u66 66),(R u96 Z1437 96),(R u126 Z2793 126),(R Z189 u66 66)⟩,⟨Z512,(R u98 Z1827 98),(R u63 Z3239 63),Z512⟩,⟨(R u82 (R u65 Z866 65) 82),Z2060,Z3942,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1153 u151 151),(R u126 Z2367 126),(R (R Z4044 u91 91) u115 115),(R Z1153 u151 151)⟩⟩,⟨⟨Z300,Z1500,Z2877,Z300⟩,⟨Z628,Z1892,Z3521,Z628⟩,⟨Z936,(R u98 Z2151 98),Z3965,Z936⟩,⟨Z1211,Z2435,Z4085,Z1211⟩⟩,⟨⟨Z342,(R u63 Z1569 63),Z2965,Z342⟩,⟨Z671,Z1958,Z3866,Z671⟩,⟨Z1023,Z2230,(R Z3995 u107 107),Z1023⟩,⟨Z1247,(R u98 (R u82 Z2583 82) 98),(R (R Z4118 u107 107) u115 115),Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1332 82),(R Z2726 u181 181),(R Z4147 u121 121)⟩,⟨(R u65 Z441 65),Z1746,(R u126 Z3221 126),(R u65 Z441 65)⟩,⟨(R u96 (R u80 Z820 80) 96),Z2041,Z3924,(R u96 (R u80 Z820 80) 96)⟩,⟨Z1072,(R (R Z2328 u111 111) u125 125),(R Z4028 u115 115),Z1072⟩⟩,⟨⟨(R Z218 u133 133),Z1447,(R u63 Z2808 63),(R Z218 u133 133)⟩,⟨Z522,(R u98 Z1839 98),(R u63 Z3246 63),Z522⟩,⟨(R u82 Z907 82),Z2070,Z3949,(R u82 Z907 82)⟩,⟨Z1158,(R u126 Z2375 126),Z4051,Z1158⟩⟩,⟨⟨Z310,(R u96 Z1528 96),Z2897,Z310⟩,⟨Z656,(R Z1899 u97 97),Z3639,Z656⟩,⟨(R (R Z967 u91 91) u115 115),(R u98 Z2160 98),Z3972,(R (R Z967 u91 91) u115 115)⟩,⟨(R u96 Z1216 96),(R (R Z2460 u16 16) u176 176),(R Z4103 u107 107),(R u96 Z1216 96)⟩⟩,⟨⟨Z346,(R u96 Z1643 96),(R u126 Z3010 126),Z346⟩,⟨(R u80 Z712 80),(R Z1983 u167 167),Z3900,(R u80 Z712 80)⟩,⟨Z1038,(R u124 Z2266 124),Z4000,Z1038⟩,⟨Z1267,Z2606,Z4124,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1366 u59 59) u155 155),(R (R Z2750 u119 119) u125 125),(R (R Z4155 u115 115) u121 121)⟩,⟨(R u65 Z449 65),Z1765,(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u65 Z449 65)⟩,⟨(R u80 Z825 80),Z2045,Z3930,(R u80 Z825 80)⟩,⟨(R u82 Z1107 82),Z2338,(R Z4034 u91 91),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1473 u157 157),(R u63 Z2817 63),(R u65 Z237 65)⟩,⟨(R (R Z563 u91 91) u107 107),Z1866,Z3318,(R (R Z563 u91 91) u107 107)⟩,⟨(R u82 Z914 82),Z2097,Z3954,(R u82 Z914 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z2390 63),Z4056,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z329,(R u126 Z1535 126),(R (R Z2906 u119 119) u128 128),Z329⟩,⟨Z660,Z1905,Z3765,Z660⟩,⟨(R u82 Z997 82),(R (R Z2191 u59 59) u171 171),Z3977,(R u82 Z997 82)⟩,⟨(R u96 Z1225 96),(R (R Z2482 u111 111) u128 128),(R Z4108 u115 115),(R u96 Z1225 96)⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u124 (R u123 Z3105 123) 124),(R (R Z377 u16 16) u136 136)⟩,⟨(R u80 Z752 80),(R (R Z2008 u111 111) u119 119),(R Z3907 u107 107),(R u80 Z752 80)⟩,⟨Z1051,Z2276,Z4010,Z1051⟩,⟨Z1288,(R (R Z2620 u59 59) u179 179),Z4128,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1402,Z2782,(R u65 Z130 65)⟩,⟨Z460,(R (R (R Z1796 u97 97) u107 107) u115 115),(R u63 Z3234 63),Z460⟩,⟨(R u18 (R u1 Z840 1) 18),Z2055,Z3935,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1120 82),(R u126 Z2358 126),(R Z4040 u91 91),(R u82 Z1120 82)⟩⟩,⟨⟨Z261,(R (R Z1495 u95 95) u125 125),(R u63 Z2824 63),Z261⟩,⟨Z621,Z1875,Z3491,Z621⟩,⟨Z924,(R u34 Z2125 34),(R Z3958 u121 121),Z924⟩,⟨Z1189,(R u63 Z2398 63),Z4060,Z1189⟩⟩,⟨⟨Z335,(R u126 (R u96 Z1542 96) 126),(R (R Z2933 u59 59) u185 185),Z335⟩,⟨Z666,(R u98 Z1937 98),Z3848,Z666⟩,⟨(R u82 Z1008 82),Z2223,(R Z3984 u91 91),(R u82 Z1008 82)⟩,⟨Z1235,(R (R (R Z2538 u97 97) u115 115) u121 121),(R Z4114 u107 107),Z1235⟩⟩,⟨⟨(R u80 Z396 80),(R u34 (R Z1729 u2 2) 34),(R u63 Z3135 63),(R u80 Z396 80)⟩,⟨(R u96 (R u80 Z809 80) 96),Z2019,Z3913,(R u96 (R u80 Z809 80) 96)⟩,⟨Z1058,(R Z2300 u173 173),Z4018,Z1058⟩,⟨(R u18 Z1303 18),Z2692,(R Z4135 u115 115),(R u18 Z1303 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
