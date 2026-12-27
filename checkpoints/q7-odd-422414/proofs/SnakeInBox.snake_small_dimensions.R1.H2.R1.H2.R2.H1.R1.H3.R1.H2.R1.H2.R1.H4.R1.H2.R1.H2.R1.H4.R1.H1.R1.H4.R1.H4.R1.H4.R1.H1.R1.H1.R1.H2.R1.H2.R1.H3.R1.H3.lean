import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 16242221170) (lf 155659) (lf 155659)) (lf 128655344124075) (lf 6241820693) (lf 3309875)) (node (lf 1812111379) (lf 4094074931) (lf 120960977617050) (lf 3457383)) (node (lf 120409073901723) (lf 35738222026797) (lf 128108407095464) (lf 126454038577176)) (node (lf 88521357631633) (lf 7181393995) (lf 745531) (lf 119858981978166))) (node (node (lf 11342585993) (lf 8707709976289488486540) (lf 48934106587159) (lf 3473729)) (node (lf 1237015) (lf 1396146674501828646) (lf 14832803997) (lf 3178869)) (node (lf 121506572230805) (lf 1441187618913386528) (lf 1941613) (lf 128653330300956)) (node (lf 1876137) (lf 14027432139) (lf 3350935) (lf 128655343566906))) (node (node (lf 9887797121271134789642) (lf 3288719405) (lf 53332287348821) (lf 3391821)) (node (lf 12282224791) (lf 66524279136309) (lf 133056612303075) (lf 3342715)) (node (lf 1288046537603203086) (lf 5839069255) (lf 7852679219) (lf 133051511095326)) (node (lf 15503532199) (lf 663629) (lf 3375385) (lf 827459))) (node (node (lf 95668115996815) (lf 97318323159184) (lf 119311374549144) (lf 3244381)) (node (lf 7969822190145161560200) (lf 4094124059) (lf 128108608643239) (lf 128652524994576)) (node (lf 18144022437905) (lf 7047159881) (lf 13724918087124272316468) (lf 102266258800686)) (node (lf 12416589993) (lf 120410953392339) (lf 3326245) (lf 15369715802)))) (node (node (node (node (lf 1368201) (lf 133056342933606) (lf 1368201) (lf 1368201)) (lf 7315234859) (lf 14832804051) (lf 3473719)) (node (lf 5570224147) (lf 7852236853) (lf 53332555817045) (lf 3342697)) (node (lf 119859250970779) (lf 11658617006051033448476) (lf 7315742763) (lf 86871887822876)) (node (lf 88521290514576) (lf 129207314784459) (lf 2007229) (lf 126456051843126))) (node (node (lf 13490266249) (lf 1360113478899417102) (lf 1540279456911474710) (lf 3178821)) (node (lf 47830836387863) (lf 101717107957927) (lf 1585320401323098192) (lf 3252619)) (node (lf 8117288054694580748428) (lf 680003) (lf 15906726061) (lf 95668115193886)) (node (lf 125356406571176) (lf 14832771277) (lf 3547567) (lf 14362001472))) (node (node (lf 112161730035853) (lf 4362477615) (lf 53332287348761) (lf 3490127)) (node (lf 1253401) (lf 66524279136297) (lf 893029) (lf 85771570872336)) (node (lf 87421577519247) (lf 12027736550504451858498) (lf 63228563054643) (lf 12482723875)) (node (lf 15503646887) (lf 6510223377) (lf 3244315) (lf 16241279043))) (node (node (lf 82209907429036952849072136) (lf 63225878470707) (lf 6241869899) (lf 3440993)) (node (lf 32437673631771) (lf 11584825526706189451290) (lf 1044962122311188646) (lf 86871619387416)) (node (lf 53328528793617) (lf 15638012103) (lf 16443416757) (lf 119858445107246)) (node (lf 15637881001) (lf 1089990970954121427) (lf 3326247) (lf 14630715482)))) (node (node (node (node (lf 1630351) (lf 16241328242) (lf 1630351) (lf 1630351)) (lf 7315234829) (lf 16443449557) (lf 3440955)) (node (lf 82814444134824463330082835) (lf 12148170901) (lf 53332555767837) (lf 3342701)) (node (lf 51131384569883) (lf 12685107373) (lf 130307900334283) (lf 10469507100)) (node (lf 417827) (lf 6241755211) (lf 16443613405) (lf 12482773050))) (node (node (lf 1812062219) (lf 97318524477583) (lf 119311441748119) (lf 3342661)) (node (lf 47832446984211) (lf 828762948696850582) (lf 1859683) (lf 3473785)) (node (lf 8117414157133615890572) (lf 1679561) (lf 7047094321) (lf 10603749406)) (node (lf 10846928735012546469922) (lf 14832738445) (lf 3326217) (lf 1876032))) (node (node (lf 25840603750411) (lf 35737416572945) (lf 66526426865689) (lf 3391829)) (node (lf 84628054252200188107210760) (lf 66524816023577) (lf 1941733) (lf 102264245534736)) (node (lf 87971601793166) (lf 15503909063) (lf 133605898215603) (lf 14630469667)) (node (lf 2751782921) (lf 53331750363153) (lf 3473695) (lf 14362124374))) (node (node (lf 97316510998665) (lf 133602945179827) (lf 6107586587) (lf 3539297)) (node (lf 50029859659795) (lf 102816351084699) (lf 8121032807) (lf 102264782405656)) (node (lf 35736342732817) (lf 15638143177) (lf 1693419988130267192) (lf 126455514972206)) (node (lf 90068884532266470469812234) (lf 133055538446547) (lf 3326251) (lf 15704342624)))) (node (node (node (lf 891803995751956616) (lf 15906218155) (lf 16443416725) (lf 3350935)) (node (lf 99516339658901) (lf 16443187381) (lf 121510733455517) (lf 3457393)) (node (lf 103914654638235) (lf 851282596235411612) (lf 129758144512202) (lf 10469769244)) (node (lf 434221) (lf 7315529805) (lf 3227907) (lf 12483035194))) (node (node (lf 5033517067) (lf 96768768655502) (lf 118761685926038) (lf 3162443)) (node (lf 118208171548823) (lf 101167352037526) (lf 106994141370980030466244642) (lf 3187075)) (node (lf 17044242358287) (lf 1876173) (lf 202317119488048) (lf 10604027934)) (node (lf 11745435815) (lf 183623811121166) (lf 3522833) (lf 983104))) (node (node (lf 10671497359) (lf 97318524493969) (lf 119311441764505) (lf 3490135)) (node (lf 6789122479188201341064) (lf 101716906541208) (lf 1612345848116297798) (lf 119856431841296)) (node (lf 18144022470681) (lf 7047028807) (lf 133605831098546) (lf 15704342563)) (node (lf 7046766601) (lf 50033618231379) (lf 3195173) (lf 133055269191766))) (node (node (lf 7674638247921714299016) (lf 133053122248883) (lf 121510733439131) (lf 3309923)) (node (lf 85232590957988797898440714) (lf 846779546229620890) (lf 8121032745) (lf 119856968712216)) (node (lf 53328528744465) (lf 1663051) (lf 942171) (lf 102266795671606)) (node (lf 129205167055019) (lf 7852433491) (lf 3506479) (lf 15436914790))))) (node (node (node (node (node (lf 548875) (lf 983141) (lf 548875) (lf 548875)) (lf 1417261) (lf 7852433429) (lf 3326259)) (node (lf 3422724115) (lf 7852171315) (lf 120960977551514) (lf 3506535)) (node (lf 102265185861787) (lf 35738222026781) (lf 1925227) (lf 128653061865496)) (node (lf 88521357598865) (lf 6107521035) (lf 1702423338423107642) (lf 12214599734))) (node (node (lf 13490069641) (lf 1433647) (lf 48934106488855) (lf 3506497)) (node (lf 17044108140563) (lf 1396146674501828630) (lf 14832738461) (lf 3277173)) (node (lf 103914386186381) (lf 1441187618644951072) (lf 7315742797) (lf 133051376877596)) (node (lf 1482925) (lf 14832738507) (lf 3449251) (lf 133053390143546))) (node (node (lf 95118293082253) (lf 35737416622121) (lf 66526426882133) (lf 3359055)) (node (lf 14429708439) (lf 35737953558569) (lf 1876069) (lf 3416479)) (node (lf 88521357615255) (lf 6912811079) (lf 64329148424243) (lf 10604183582)) (node (lf 12282355879) (lf 6510223433) (lf 3424537) (lf 1876035))) (node (node (lf 1187857) (lf 1466419) (lf 119311240331416) (lf 3318163)) (node (lf 1269787) (lf 3959840811) (lf 127008828350631) (lf 133050571571216)) (node (lf 35736342749209) (lf 5973286921) (lf 13724904574675183108148) (lf 11677466670)) (node (lf 11879653513) (lf 133605092925651) (lf 3162407) (lf 126458467762266)))) (node (node (node (node (lf 1630345) (lf 15436021862) (lf 1630345) (lf 1630345)) (lf 4094042157) (lf 16443416787) (lf 3506487)) (node (lf 3422773267) (lf 7852171285) (lf 53332555817037) (lf 3178861)) (node (lf 1286173) (lf 103916399665309) (lf 7181459531) (lf 95667980976156)) (node (lf 88521156264080) (lf 14631403723) (lf 1941725) (lf 128655075131446))) (node (node (lf 92919001391241) (lf 1360113478899384334) (lf 1540279456911376406) (lf 3195205)) (node (lf 47832447000599) (lf 101717107957911) (lf 1585320401323098144) (lf 3375481)) (node (lf 8117414157133615939732) (lf 811075) (lf 15906480301) (lf 100066161770526)) (node (lf 1368103) (lf 15906513101) (lf 3383707) (lf 14630469696))) (node (node (lf 1171471) (lf 3288719377) (lf 66526426882121) (lf 3539279)) (node (lf 48930482233367) (lf 66524279136281) (lf 958565) (lf 86871082516496)) (node (lf 720663361889681550) (lf 127008023060679) (lf 134706483716307) (lf 524323)) (node (lf 1384489) (lf 663569) (lf 3391773) (lf 983107))) (node (node (lf 82209907429036952849055752) (lf 63225610002451) (lf 51133398212635) (lf 3473761)) (node (lf 50029859676187) (lf 103916399648939) (lf 127558852591782) (lf 10200834072)) (node (lf 53330676293663) (lf 13490512009) (lf 1103514964915290292) (lf 11677728814)) (node (lf 15637749897) (lf 119861130461395) (lf 3162411) (lf 827488)))) (node (node (node (lf 1368215) (lf 11879686315) (lf 14564368533) (lf 3473723)) (node (lf 46731190542357) (lf 16443154611) (lf 53332555702301) (lf 3285391)) (node (lf 51131384569877) (lf 12685107357) (lf 130307900334251) (lf 10469531676)) (node (lf 811043) (lf 7315497035) (lf 134156258083004) (lf 12482797626))) (node (node (lf 2885804043) (lf 792729753094504590) (lf 118211661586583) (lf 3162439)) (node (lf 47832447049751) (lf 101167352135846) (lf 63229100089443) (lf 3506553)) (node (lf 1302559) (lf 1745097) (lf 202317388120144) (lf 117658348077086)) (node (lf 10847144907794660253730) (lf 8707854109071898132620) (lf 3293453) (lf 15435874368))) (node (node (lf 2080497675) (lf 4362477609) (lf 66526963769417) (lf 3359063)) (node (lf 119309428007061) (lf 101717107974297) (lf 2007269) (lf 9664200720)) (node (lf 87971601760398) (lf 1646665) (lf 134156727894226) (lf 786467)) (node (lf 3825606697) (lf 6510223377) (lf 3490079) (lf 15369683030))) (node (node (lf 97317584773261) (lf 133603213615283) (lf 6107521051) (lf 3162467)) (node (lf 32437673615371) (lf 103366643826858) (lf 7047274569) (lf 10201071640)) (node (lf 53328528777233) (lf 14564270217) (lf 1693419988130136120) (lf 128654538260526)) (node (lf 102816082665643) (lf 1744981) (lf 3359023) (lf 16241279072)))) (node (node (node (lf 1188989886728896521) (lf 12685025453) (lf 9003002018649834406036) (lf 3375425)) (node (lf 117108525703317) (lf 16443220149) (lf 14832853197) (lf 3482023)) (node (lf 121506840682651) (lf 35738222010417) (lf 129758144512170) (lf 10469810204)) (node (lf 10773348927599370633250) (lf 7315628109) (lf 3285391) (lf 12483076154))) (node (node (lf 24740957888523) (lf 96218677297294) (lf 118761685827734) (lf 3244363)) (node (lf 12282175639) (lf 100617260679318) (lf 133606435250403) (lf 3219847)) (node (lf 1288047087694594070) (lf 1876181) (lf 1990771) (lf 15369224222)) (node (lf 127005338443943) (lf 183623408467982) (lf 3391763) (lf 14362001475))) (node (node (lf 11745239183) (lf 97318457409704) (lf 119311441666201) (lf 3539287)) (node (lf 7969714099905612644488) (lf 1531963) (lf 1612345848116297766) (lf 9664462864)) (node (lf 18144022470673) (lf 4899528713) (lf 2007157) (lf 16241279011)) (node (lf 11879653543) (lf 47834460741651) (lf 3227941) (lf 14362280022))) (node (node (lf 7674638256168252850316) (lf 133053390684339) (lf 121510733373595) (lf 3342691)) (node (lf 102815008792731) (lf 102816283967642) (lf 108807751456828358694338600) (lf 10201333784)) (node (lf 53330676293657) (lf 6107537483) (lf 942139) (lf 12214337590)) (node (lf 102266259734699) (lf 6241853525) (lf 3522863) (lf 15704342629))))) (node (node (node (node (node (lf 1161964990027153418) (lf 1876088) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 3288703019) (lf 102762974726248130400632852) (lf 3359031)) (node (lf 5570207763) (lf 4094107701) (lf 120410617757850) (lf 3539303)) (node (lf 119857371906203) (lf 35738221977629) (lf 7315742819) (lf 133051108442136)) (node (lf 88521223381137) (lf 7181262859) (lf 2007277) (lf 12214640694))) (node (node (lf 11342651529) (lf 26941189316623) (lf 47834326425623) (lf 3522881)) (node (lf 47830433718291) (lf 1396146674501730326) (lf 995415378645057692) (lf 3309941)) (node (lf 121506572230797) (lf 581699) (lf 13429720636300764741676) (lf 10469965852)) (node (lf 1876141) (lf 15906480331) (lf 3482023) (lf 12483231802))) (node (node (lf 112710479126669) (lf 3288719401) (lf 53332287348809) (lf 3440975)) (node (lf 118209782210711) (lf 35737953558553) (lf 827491) (lf 3383707)) (node (lf 88521357615247) (lf 56630687899719) (lf 7718330419) (lf 11677319203)) (node (lf 127005875364007) (lf 663625) (lf 3490073) (lf 15435874371))) (node (node (lf 44532435656719) (lf 32439284441139) (lf 1794139) (lf 3375457)) (node (lf 17044376608787) (lf 3959840795) (lf 127558852821190) (lf 9664659472)) (node (lf 53328528793625) (lf 14027399367) (lf 16443662549) (lf 11677491246)) (node (lf 15637815465) (lf 133605361361107) (lf 3211559) (lf 128657491050586)))) (node (node (node (node (lf 1237135) (lf 133056611369066) (lf 1237135) (lf 1237135)) (lf 7315267629) (lf 14295916693) (lf 3522871)) (node (lf 5570256915) (lf 12416622771) (lf 53332555816989) (lf 3244397)) (node (lf 33537051025429) (lf 12685107381) (lf 7181459499) (lf 100066027552796)) (node (lf 319523) (lf 15705145547) (lf 1941693) (lf 133053121708086))) (node (node (lf 110511187435657) (lf 1360112928808026126) (lf 1540278906820018198) (lf 3227973)) (node (lf 30238650327059) (lf 101717107859607) (lf 1585320401323032608) (lf 3424633)) (node (lf 8117414157133615939724) (lf 696397) (lf 1067481769849749676) (lf 102265185058846)) (node (lf 30239724216359) (lf 14027432077) (lf 3211529) (lf 786496))) (node (node (lf 2080514063) (lf 35737416605713) (lf 66526426882073) (lf 3293523)) (node (lf 31337759301641) (lf 66524816023605) (lf 1876195) (lf 95667175669776)) (node (lf 720663361889681550) (lf 14430052551) (lf 134706483716275) (lf 548899)) (node (lf 3288670247) (lf 6510223437) (lf 3359007) (lf 119861129461846))) (node (node (lf 88520417992845) (lf 92487031319405306755432466) (lf 6241869851) (lf 3490145)) (node (lf 50031738724379) (lf 103916399648923) (lf 127008761233574) (lf 95667712540696)) (node (lf 35736342732825) (lf 14564335817) (lf 66527500640313) (lf 11677769774)) (node (lf 1400875) (lf 133055269994707) (lf 3244331) (lf 1876064)))) (node (node (node (lf 1630359) (lf 12684992683) (lf 16443482325) (lf 3522875)) (node (lf 10182981059645284720658) (lf 12685090997) (lf 12839352759550854397980) (lf 3375473)) (node (lf 85835946946058649289785356) (lf 12685058205) (lf 130307900137643) (lf 117658213859356)) (node (lf 368681) (lf 5167996941) (lf 3162371) (lf 117660227125306))) (node (node (lf 5033287691) (lf 96768768688294) (lf 118761685926086) (lf 3211591)) (node (lf 10671562903) (lf 101167352135830) (lf 106993846205060452603936802) (lf 3539321)) (node (lf 18144022454295) (lf 1876169) (lf 202317388120112) (lf 119857371365406)) (node (lf 10847144912192706764834) (lf 183623811153990) (lf 3457297) (lf 15704342592))) (node (node (lf 3154239499) (lf 4362477585) (lf 66526963769369) (lf 3424599)) (node (lf 119307817394313) (lf 101717107875993) (lf 1892455) (lf 9664225296)) (node (lf 87421510402190) (lf 5436416071) (lf 134156727894194) (lf 1876003)) (node (lf 7046832169) (lf 14027423944) (lf 3522847) (lf 126458199326806))) (node (node (lf 6493974569610265067656) (lf 133603213631667) (lf 12765561280206010400794) (lf 3228003)) (node (lf 50029859659787) (lf 103366643826842) (lf 7047274537) (lf 10201096216)) (node (lf 53330676293661) (lf 15638012041) (lf 1693419987324829752) (lf 133052584837166)) (node (lf 129204361732267) (lf 5973385299) (lf 3440943) (lf 983136)))) (node (node (node (lf 1188989886728962057) (lf 15906250925) (lf 1761367) (lf 3408193)) (node (lf 117110136348821) (lf 16443154581) (lf 121510733389981) (lf 3506545)) (node (lf 86322065875085) (lf 1441187618913452080) (lf 129758144315562) (lf 15369207836)) (node (lf 1417385) (lf 7315496973) (lf 3293443) (lf 15369453626))) (node (node (lf 42333143932939) (lf 1450033) (lf 118211594469526) (lf 3293515)) (node (lf 14429659287) (lf 1515577) (lf 128658297356515) (lf 3244411)) (node (lf 1288047087694594062) (lf 125358554317000) (lf 7852679267) (lf 126454441230366)) (node (lf 12282306727) (lf 1712209) (lf 3293461) (lf 14630469699))) (node (node (lf 96217938927759) (lf 97318457409680) (lf 119311374647496) (lf 3211609)) (node (lf 7969822186296669536392) (lf 4094124083) (lf 1612345848116068390) (lf 15369109520)) (node (lf 35736342749213) (lf 7047094345) (lf 66528306159701) (lf 983075)) (node (lf 12416524455) (lf 50033618214931) (lf 3260709) (lf 14630518874))) (node (node (lf 7674638256168252850312) (lf 1482805) (lf 120410684874907) (lf 3359079)) (node (lf 120407194837147) (lf 1548349) (lf 128108608430249) (lf 10201374744)) (node (lf 53330676293649) (lf 7181279307) (lf 876635) (lf 12214362166)) (node (lf 128654538801323) (lf 7852466261) (lf 3162419) (lf 15705350250))))) (node (node (node (node (node (lf 1171593) (lf 128658296356966) (lf 1171593) (lf 1171593)) (lf 4094009387) (lf 14564368595) (lf 3424567)) (node (lf 1812127763) (lf 7852204085) (lf 1810525) (lf 3211625)) (node (lf 119859250954395) (lf 35738221912093) (lf 7315742795) (lf 10201530392)) (node (lf 88521290514584) (lf 99740291233316286277107722) (lf 2007261) (lf 15369420854))) (node (node (lf 13490135177) (lf 1360113478899417126) (lf 1540279456911474758) (lf 3547567)) (node (lf 30238650343447) (lf 1396146124410372118) (lf 53332287299617) (lf 3342709)) (node (lf 121506572181645) (lf 614467) (lf 15906726093) (lf 10603487262)) (node (lf 1876149) (lf 13758980237) (lf 3514795) (lf 548928))) (node (node (lf 112161729937549) (lf 35737416622097) (lf 66526963769431) (lf 3457359)) (node (lf 14429905047) (lf 66524816023607) (lf 860261) (lf 83572547584016)) (node (lf 88521357582479) (lf 6912925767) (lf 7718199347) (lf 12214255651)) (node (lf 15503581351) (lf 794705) (lf 3522841) (lf 15704342595))) (node (node (lf 82209907429036952849072140) (lf 32439284424723) (lf 6241869907) (lf 3408225)) (node (lf 17044376608779) (lf 3959775259) (lf 127558852821158) (lf 85772107743256)) (node (lf 35736342749201) (lf 14564270279) (lf 16443662517) (lf 117659421818926)) (node (lf 12416524425) (lf 133605361377491) (lf 3309863) (lf 133055537627226)))) (node (node (node (node (lf 1368207) (lf 15704457322) (lf 1368207) (lf 1368207)) (lf 7315365933) (lf 14832836821) (lf 3359035)) (node (lf 5570453523) (lf 12685058227) (lf 51133398229021) (lf 3309933)) (node (lf 33537051025421) (lf 103916399599773) (lf 7181262891) (lf 102265050841116)) (node (lf 352291) (lf 1679437) (lf 1810621) (lf 12214796342))) (node (node (lf 2885787659) (lf 97318524510375) (lf 119311441748167) (lf 3293509)) (node (lf 47830836371475) (lf 100617327796375) (lf 1585320401054597152) (lf 3449251)) (node (lf 8117414155484147122316) (lf 11953940565911115726914) (lf 7315726385) (lf 10603724830)) (node (lf 56628540203047) (lf 15906611405) (lf 3293449) (lf 827456))) (node (node (lf 3154255887) (lf 4362477613) (lf 66526963769429) (lf 3342675)) (node (lf 84628054252200188107210772) (lf 66524816023593) (lf 1908965) (lf 100065222246416)) (node (lf 87971601793174) (lf 15503794375) (lf 134706483585203) (lf 14362001443)) (node (lf 3825541159) (lf 6510223433) (lf 3440927) (lf 14362083414))) (node (node (lf 114910844559503) (lf 102816619602099) (lf 6107586635) (lf 3514795)) (node (lf 32437673615379) (lf 103916399583387) (lf 1908841) (lf 100065759117336)) (node (lf 53328528777241) (lf 15638077641) (lf 1693419988130267224) (lf 15369355310)) (node (lf 32438747504683) (lf 133055538430163) (lf 3309867) (lf 15435874400)))) (node (node (node (lf 1630375) (lf 11611234445) (lf 14832803989) (lf 3277117)) (node (lf 10182981059645553156114) (lf 12416622741) (lf 14832853205) (lf 3441009)) (node (lf 88521223397525) (lf 12684992669) (lf 129207851638955) (lf 119857237147676)) (node (lf 434217) (lf 6241787981) (lf 3187075) (lf 119859250413626))) (node (node (lf 2885902347) (lf 96768768688270) (lf 972895731106496662) (lf 3293511)) (node (lf 100615985504407) (lf 828762948696850582) (lf 106994141352965631956762658) (lf 3162491)) (node (lf 18144022421519) (lf 1745101) (lf 202317387923504) (lf 10603986974)) (node (lf 100617059377319) (lf 183623811153934) (lf 3490065) (lf 16241279040))) (node (node (lf 3154370575) (lf 97318524526737) (lf 103972048106303450790821912) (lf 3473751)) (node (lf 119309428072601) (lf 101717040857256) (lf 57731273252903) (lf 117657408552976)) (node (lf 1318945) (lf 5973286983) (lf 134156727763122) (lf 15435874339)) (node (lf 7046897705) (lf 1728595) (lf 3178789) (lf 128657222615126))) (node (node (lf 7674566190327676371080) (lf 102266796671155) (lf 121510733439179) (lf 3260771)) (node (lf 50031738740763) (lf 103366643761306) (lf 8121032777) (lf 117657945423896)) (node (lf 35736342700049) (lf 8560262142083443769480) (lf 942187) (lf 11677925422)) (node (lf 129205167038635) (lf 6241820755) (lf 3457327) (lf 15435874405)))) (node (node (node (lf 10268844169) (lf 15906218125) (lf 48934106587207) (lf 3440961)) (node (lf 116560313417877) (lf 1499191) (lf 14832853149) (lf 3539313)) (node (lf 103914386186389) (lf 1441187618913452064) (lf 129207784521898) (lf 126454307012636)) (node (lf 1482921) (lf 100344827939109294114947084) (lf 3326211) (lf 126456320278586))) (node (node (lf 42333143965709) (lf 35737416622125) (lf 1777753) (lf 3342667)) (node (lf 118209782161559) (lf 35737953558581) (lf 133056343867619) (lf 3277179)) (node (lf 1288047087694561294) (lf 1630279) (lf 7852679251) (lf 128653464518686)) (node (lf 127005875314855) (lf 6510223437) (lf 3326229) (lf 786499))) (node (node (lf 11745353871) (lf 97318457376912) (lf 119311374647448) (lf 3539291)) (node (lf 7969822190145161576584) (lf 4094124075) (lf 1612345298024710182) (lf 126453501706256)) (node (lf 53328528793629) (lf 5436416009) (lf 66528306159669) (lf 100067235512366)) (node (lf 15637749927) (lf 102158438020455122562727954) (lf 3309861) (lf 14630559834))) (node (node (lf 7674638256168252833928) (lf 3825639475) (lf 120960977617098) (lf 3424615)) (node (lf 120409073885339) (lf 35738222026805) (lf 128108541542600) (lf 15369175064)) (node (lf 88521357631641) (lf 5167996939) (lf 876603) (lf 117659958689846)) (node (lf 128655344107691) (lf 7852499029) (lf 3277107) (lf 16241279077))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1492409c3e70869 0x9543b148158992 0x92436948178496 0xed240cc8170d9a) (w 0xdb419e481b878e 0x207e40c8538903b 0x186c410c6c50cf9 0x173636285cc9047)) (q (w 0x209e09d88258c36 0x19fc414c6af0be9 0x1fd2416c2271057 0x1c02417c7ef09e2) (w 0x20ce278883188aa 0x189241ac6c50c35 0x20de19186258b52 0x20e633f86af0b9d))) (q (q (w 0x20c640588310fdd 0x174c19185a70c45 0x20f607182f49077 0x187c41fc6af0d59) (w 0x1a5a421c5711083 0x14e4422c6ad0d5e 0x212607b8798908f 0x1392425c36d08c5)) (q (w 0x116c19e484d8976 0x214636285f2909f 0x214e35686af0cd1 0x215e2b98855895e) (w 0x15ba42cc16b095d 0x1734332485b89e2 0x1aaa42fc13f10bb 0x208435548618d8a)))) (q (q (q (w 0x13c442d84d910c7 0x183e362860e90cb 0x17ca433c5a50d01 0x21843024835906a) (w 0x21ae0ef850090d3 0x1a52436c3a11039 0x16a42ea486f8d8a 0x21c6354868c8bab)) (q (w 0x18b2439c5250bb6 0x21c6197852510e2 0x8ea2dbc66f0b6d 0x6bc113487583f2) (w 0x211e423885a90ef 0x21e623f854b0a31 0xbca43dc8510d29 0x924191487d84ea))) (q (q (w 0x17dc34d85d090ff 0x1ca40fc872c9103 0x221605e843a9107 0x221e2be857f0f2d) (w 0xaca444c0f70279 0x222e0df84eb03d2 0x1b6a40fc4f1103d 0x1c52446c16b02ce)) (q (w 0x1f3437b848d02fe 0x12bc256844708aa 0x15b429c488f82ae 0x1a54191856d895e) (w 0x13aa448c61b0cca 0x1ae42fe4893838e 0x225606281548bfb 0x14d244bc2c70541))))) (q (q (q (q (w 0x10ea44cc24509f2 0x19f244dc36506da 0x211429a489d90de 0x4f2450c575113f) (w 0xbf441e48a39102 0x186c2e8831f027a 0x17cc2fb85ab0b4a 0x594053813e8b57)) (q (w 0x229614682768be7 0x139a453c60f0c35 0x209409f48a9838a 0x1e42456c3211157) (w 0x19bc33648af8626 0x12b4459c6231163 0x191e34d8646916b 0x17e4324c66f0c91))) (q (q (w 0x22e62d18606916f 0xc8245dc85d0959 0x168431848b5916a 0x22fe2f0832f117b) (w 0x17da427c459109d 0x188411585f78b4a 0x181636286049183 0x186a461c8410ae5)) (q (w 0x231e15288c58c0a 0xa94464c5a70c15 0x1abc32a48cb8ba6 0x10ac466c5cf0cab) (w 0x23463628652919f 0x22e42e748d38d56 0x14e42d4869e91ab 0x174c46482a691af)))) (q (q (q (w 0x236e2fa822a91b3 0x191246ec5a90bf5 0xee421588df8caa 0x1dfc16387da91c3) (w 0x71415d48e38f52 0x239e24d833c91cb 0x1e0c3bf84470f1d 0x23ae468866491d3)) (q (w 0x1fd22d3c5a70ba5 0x1e0c3d685d3858e 0x9b42cd85fe91db 0x1f4c0d4459b8bba) (w 0x23c6314832e91df 0x16860cd85a10bc1 0x13342f0c4d30aa9 0x8ac428866491e7))) (q (q (w 0x23de459832091eb 0x8d247cc10102a9 0x7e428e48fb83f2 0x21ce439819a91fb) (w 0x190a47fc4bb0a35 0x240e33289018d8a 0x19fc26e49058772 0x242632385d0920f)) (q (w 0x168c483490b8772 0x241e43386568b47 0x4fa303c8290c0d 0x16043f24829919e) (w 0x1912486c8870f42 0x714275490f8d5e 0x244e0e2823a9223 0x24563cf83030e3d)))))) (q (q (q (q (q (w 0x245e39183030f45 0x4fa48cc4f109b9 0x48404f491b9076 0x23843d44121882e) (w 0x2386148809e882f 0x247626684d30aa5 0x247e1158881027d 0x1e7c39e80e90e3d)) (q (w 0x248e2d286989243 0x111c3bb49258a72 0x21142ba49278ece 0x91c19149298a66) (w 0x24b60bf814e9257 0x68c16b492f8172 0x6bc3f14931833a 0x98c17949338f02))) (q (q (w 0xdda49bc1ed126b 0x1aac2ba493983d2 0xa3414a82f49277 0x24fe0808150927b) (w 0x1652303c6070459 0x142eb89418d72 0x13bc2b849438336 0x251e2ae8572928b)) (q (w 0x252608080590db1 0xbd24a5c4550ae5 0x104c04f494d85fa 0x254630d8320929f) (w 0x254e40782c70f69 0x255611488350641 0x16562cb85950009 0x165e15288690ae9)))) (q (q (q (w 0xc7a4abc21303fd 0xb1c383495985fa 0x229c18f495b858a 0x1d7c1638762914f) (w 0x257e080848092bb 0x15ca2d4c5a90c29 0xb2c4a546158596 0x25860d784de9297)) (q (w 0x182225fc4cd097d 0x148428d49638b4a 0xc8a4b3c1ed12cb 0x13c42ba4969858e) (w 0x21be437864292d7 0x1694310496d8a72 0x25be00b82388b4b 0xc8c2d2c5a50d31))) (q (q (w 0x25ce163872e92e3 0x11fc473c49711cd 0x25de208856a92eb 0xc7c4bcc8c50545) (w 0x85410d823692f7 0x25fe0ed823692fb 0xfb2340c9630d01 0x96411c49638816)) (q (w 0x21ee43d82289303 0x18e24c1c55b0ae5 0x13bc2ba46398d72 0x25664ac82f4930b) (w 0x1ee24c3c8d10d29 0x4c0aa49898596 0x26361f384849317 0x10f24c7c6af0cfd))))) (q (q (q (q (w 0x264e0098991802e 0x10e24cac40f0679 0x2184321499786ce 0x26661d1848090c3) (w 0x1dea4cdc1a304c1 0x267615e82cb0572 0x15ca4cfc19d05b1 0x67412e49a1889a)) (q (w 0x1a04152425d84be 0x156c2b8425f89ba 0x21ee43d85369347 0x14e22fdc8d70bf5) (w 0x250431448d78d2e 0x15524a0c32f000a 0x9d415d49a58962 0x26a615e82b2934f))) (q (q (w 0x66a4d5c27505f5 0x133425e48bf917e 0x23de47b84aa897b 0x1a724d6c3d3095d) (w 0xf9c21c49af8cde 0x126c1c484829363 0x26d642788849367 0xf9424084150aa5)) (q (w 0x26e61a38770936f 0xc8a4cbc9970879 0x26f615189bb918a 0x15042cdc59b0335) (w 0xec403c49bf8506 0x233421443b18752 0x217425549c18276 0x26664cc84849387)))) (q (q (q (w 0x15624e2c0a90275 0xd9427549c784ea 0xe3423f49c986de 0xa8c46a813e9397) (w 0xa4c2a7856a939b 0x230e461831e939f 0x15ba4e8c10105e9 0x13942a984ef0ab6)) (q (w 0xedc48184a893a7 0x23ac25749d5878e 0x25024ecc42b13af 0xbca4edc3dd07b2) (w 0x12ba14dc2930536 0x277609e885d90ba 0x15d24efc04d0792 0x2156278845510aa))) (q (q (w 0x27140548449119d 0xcf41f0838a93c3 0x25fe4bf823a93c7 0x54a4f2c5270a31) (w 0x26bc33649e78306 0x27a613a8554935f 0x5424f5c3c70a6d 0xf1c25649ed81fa)) (q (w 0xed24f8c66513df 0x19624f9c4af1206 0xbf417b48c99192 0x27de46a82a293eb) (w 0x4ea4fcc8cd027d 0xf1c29949fb90ba 0x233e467813a93fb 0xf0c25749ff8166))))))) (q (q (q (q (q (q (w 0x280e0af870a9403 0x281633c84b909b1 0x1c2a503c1650dd9 0xae2504c48d0626) (w 0x28360de8a0b85aa 0x4ea318c631065d 0x280e07180ff1406 0x154a507c01709cd)) (q (w 0x284e25d8a118aca 0x15d250ac0bf0dd9 0x285e27884d910c6 0x24a627883c71251) (w 0x2866055817b13b1 0x136250dc157029d 0x13c41e38533113a 0x19663378658913b))) (q (q (w 0x15942a984b11139 0x1ddc3b38521068e 0x21142994a1d8ed6 0x21163b884f110b6) (w 0x10e2306c6270c19 0x10f250fc435002a 0xb2c19f875f018e 0x1bb43bb8929113a)) (q (w 0x287c21f84590ed6 0x15942a984b1143a 0x2112494c5210ee2 0x26bc2544845878e) (w 0x28861e38a1d8a66 0xf1c40d886f0a65 0x24a650989289447 0xae2509c60d054d)))) (q (q (q (w 0x289e00b8a25802a 0x24a4514c5270679 0x4c15a49298ede 0x109a516c2b31457) (w 0xf1c1a38533130e 0xf8c3b38927130f 0x1ddc2788527067a 0x24a41eb85210ede)) (q (w 0x4ea517c76b0ee2 0x4043944a318166 0x19cc35c86289467 0x198c3524629865e) (w 0x28d619785630c5e 0xae251bc4f109b1 0x19542144a3983c2 0x6fc2734a3b8cd2))) (q (q (w 0x18b6316832e947b 0x139251fc76f1451 0x195c2134a41941e 0x13b434c833f0d36) (w 0x13bc28081df0a66 0x1d9c49383c71482 0x14843b78a3f07c6 0x28bc25d892907ae)) (q (w 0x139443584ec8d33 0x1a6634c876a90d7 0x1da494ca070e51 0x198c5024a07803e) (w 0x144ed859d09e6 0x206c213838307ba 0x1b1434186430ca6 0x12a433686650cde))))) (q (q (q (q (w 0x12a2279c3c7068e 0xcba329c42b11d6 0xe2423f462f8c5e 0x156c25885528cdb) (w 0xcbc45e85e8940b 0x12a4234881a917b 0x1abc3328645145f 0xf1c33e867f0d8a)) (q (w 0x235e10688d68cfb 0x1a2c35685250d5e 0x156c35c856f108a 0x12c425c85530ce6) (w 0x14ec3b687450eca 0xf1c3b884f10a06 0x13c433e84d88a4b 0x2f421e468b8ee2))) (q (q (w 0x1494345833f0d5b 0x1dac50f843f08c6 0x1ddc3b7833d071e 0x28fe1c48974908b) (w 0x249c1a385250d15 0x1da43bb838f0ee2 0x1dac3b78a3f0ece 0xcf451f8769108a)) (q (w 0x83443845258ede 0x28fe429856e908b 0x30c521c05902a5 0x5ac0be87290d9a) (w 0x240c2564a4582ae 0x134524c3b7148f 0x293623483b69497 0x206a482c905095d)))) (q (q (q (w 0xa8a527c6c50c86 0x218442d4a518166 0x26c20d48619036 0x1dc41a3868a94a7) (w 0x154c258876b124e 0x1462345c7670eee 0x15943454a558716 0x28dc3b8468b8a4a)) (q (w 0x25741688a1494af 0x104450f4a158ec6 0x296e50f868a94b3 0x29762ba8841063d) (w 0x1bb417e82d102f6 0x10fc207884f0b26 0x1dac3b184f114b6 0x1a643b7868b0aca))) (q (q (w 0x1dc43bb8525066e 0x1c2c0ba89f28d17 0xde408f8347078e 0x11fc24085930ec6) (w 0x1dc434c84970836 0x1da43b3876b124e 0x14942b285250d16 0x19fe487867e94b7)) (q (w 0xd1c487ca571036 0x11fc258876b06f2 0x296c208840f0aa6 0x1ddc29287710ece) (w 0x27ea52dc68b0ed2 0x284061872902ca 0x38c487833f087a 0x11fc24086ed06f2)))))) (q (q (q (q (q (w 0xf1c21f840f109e 0x1ddc19b876f143e 0x1a2c3b48a5b0ed6 0x29642a984b10a4a) (w 0x206a292c52514b6 0x13bc2b7468b868e 0xd443bb8a41124e 0x206c32186c50d56)) (q (w 0x156c3b7886b067e 0x14641bc876b0aa6 0x149634c85250976 0x4f2321c8d3084d) (w 0xcfc1dc46c5809a 0x296e162832294b3 0x242e026890b0279 0x14b22b5c4d30ad5))) (q (q (w 0x133c27f452d89a2 0x1406267850089ff 0x273a4bbc4d312ed 0x132c2b049cf89a6) (w 0x158e26585628ac3 0xe1a1a4c3250691 0x63c0f84387864e 0x13ee26384fa83e3)) (q (w 0x6c2136c19104d9 0xca41ef41b1831a 0x6d60c681b487bf 0x12da0d9c18d0365) (w 0x64c25a44b78326 0x12e60c984b8896b 0x2672506c0bb1419 0x132c4df499d85a2)))) (q (q (q (w 0x276e19489da937f 0x1250cc4491431 0x167c002459d8b3a 0x162cc80048b3f) (w 0x66a048c5bb0121 0x17640cd45998bae 0x175e2ed819a8b77 0x66a2ecc5dd0335)) (q (w 0x18ac197419b8bbe 0xe7e320839e865f 0x160a202c6510809 0x1afc2c145db8d7a) (w 0x177e36085828bbb 0x172a2c1c6b70b05 0x1b0c04845cb8d86 0xe7e361839e8123))) (q (q (w 0x170a202c6c30809 0x1a6c2da45c38d5e 0x171633785c48b6b 0x171a2dcc6270b71) (w 0x1ae433945c78c4e 0x18ae35c86328c4f 0x17aa2f1c6b90bc5 0x1ae42c145eb8d72)) (q (w 0x16ee35d85ba8b07 0x19d2197c6bb065d 0x1aa400246338d52 0x175e35485d6800b) (w 0x19da316c6a90c59 0x1a4c2ec46418d26 0x16be33185ae8bb3 0x16f22d9c6630b65))))) (q (q (q (q (w 0x198c31b45bd8cc6 0x18f6331863c8c6f 0x1672326c6630c99 0x198c317459d8cc6) (w 0x16c630c85b08c5f 0x17a22dfc6190b7d 0x18642f845e98c32 0x180e30c86028be3)) (q (w 0x12da2cfc6190b3d 0xcac25a44b78656 0x12e619584b8896b 0x12d225bc4c5096d) (w 0x131425c44b5898a 0x130626684c08973 0x26fa262c40b139d 0x5a44ef46198322))) (q (q (w 0x198e0b289e08ca3 0x19be22584430c5d 0xaea321c64310b5 0xc0c18f4673801e) (w 0x19de08282f48ceb 0xbec17a821503f9 0x1a6e2d285368d27 0x167430046a98642)) (q (w 0x15cc46984288c03 0x1ade46f83ba8d5f 0x156235cc0eb1461 0x4f235dc5550816) (w 0x1afe1dd86bd9212 0x167a360c0fb05e9 0xcfc43546c3815e 0x26fe491853691a7)))) (q (q (q (w 0x14024e7c1c90571 0x278615c89df83d2 0x15d252fc23d0641 0x13aa530c3231082) (w 0xcfc2778a638356 0x1af635e83b694cb 0x2692533c04d0796 0x141c29b49a584c6)) (q (w 0x1341e583b714d3 0x1884491861b1202 0x29b605489c094d7 0x30c537c3510879) (w 0x1abe05586ae94e3 0xed2539c0c50e51 0x1dc253ac53310de 0x28421d4a7790d6))) (q (q (w 0x29ee055842894f3 0x120a357c2cb0d5d 0x29fe3948a7d8202 0x1dbc19f834714ed) (w 0x2a06337867894ef 0x120a541c0e30901 0x2a1e1bc8a8581c6 0x2a261eb837908fd)) (q (w 0x14e2545c0e31461 0x10f2546c3230b4a 0x4421e4a8f867e 0x2a4e3b781a89523) (w 0x21aa54ac17511ed 0x2a5e3b784bb06a2 0x139a54cc3491035 0xcf254dc4ef0356)))))))) (q (q (q (q (q (q (q (w 0x192a54ec4a10946 0xf8c5294a9f8c4a 0x18d41a44a538aca 0xc7a550c32f076a) (w 0x2e421d4aa382f6 0x2a9e0e484ec954b 0xc8a554c3490769 0xd444424aab847a)) (q (w 0x2ab65228762910b 0x206a557c4bb0a31 0x29541bc833111a6 0x158a469c4bb0a32) (w 0x154a558c575050e 0x15ba559c56507c6 0x2fc21d4ab19562 0x2ade2b38554956b))) (q (q (w 0x2ae61cb83910769 0xee41da80350b3d 0x2241ef864f1577 0xe32044c4270856) (w 0xf942924abd874a 0x125255fc76f067a 0x287a24ac62d0cc2 0x1dbc23f8389109e)) (q (w 0x19861a886ac8c5b 0xee41da8035070d 0x2b061d380768d5b 0x24a606180bd1251) (w 0x2112561c0c714dd 0x13c429985390736 0x1d943b68503108b 0xf9c50f4ac58eee)))) (q (q (q (w 0x1a262d08688958f 0x11dc557834f0d31 0xc7c45984aa8d33 0x21341b884349593) (w 0x10da565c5250696 0xd2c4734acd817a 0x18b63b784350c5a 0x18c409e80530b3d)) (q (w 0x19c405783410baa 0x57c25789fb13e6 0x1c2c39484910926 0xde407180ff0202) (w 0x1db4243847f0902 0x62567c7450eca 0x2843af801f0392 0x1345018a310d9a))) (q (q (w 0x4044ea87290096 0x11fc240837901c6 0x13bc0e484ea8d9b 0x145c5534ad18ade) (w 0xaea569c47b05ee 0x14741788ad58392 0x162c2c78ad3090a 0x3fc0ba870a95a7)) (q (w 0x10a2366c4810d9a 0x2b44569853f0142 0x15dc3b9857b0ec2 0x13bc531889695a3) (w 0x25742b985750a82 0x1b345688a638ebe 0x19c430685d50ec6 0x19a441f866511a2))))) (q (q (q (q (w 0x15ec3b08acf0952 0xd3c47346cd878e 0xcfc40d837908fe 0x12a433289010d9a) (w 0x15ec3b0876f159e 0x4040a746cd878e 0x2840ab872915a3 0x22c421484af10b2)) (q (w 0x1aac35988d115a7 0x283428084ea95af 0x2b661f683330392 0x1d8a569c65915a5) (w 0x1ddc56c8a6394c6 0x121c53f4ad98eea 0x206c254885906f2 0x195c32a86470cd2))) (q (q (w 0x182c56c833f084e 0x1b341eb8ad715a6 0x1ddc3b38927078e 0x1dd42bd87610ec6) (w 0xdfc01e839e8d9b 0x29418485950926 0x66c21486170c5e 0x14fc27b85990bb2)) (q (w 0xa2410582530a5e 0xc8c2b98575128e 0x1894468883f063e 0x19c433286670cd2) (w 0x1bb40bd82d1095e 0x1db41e387630d9a 0x1d9c3bb87450eca 0xf63ba857b124e)))) (q (q (q (w 0x20fc213853f10b5 0x296332866911a2 0x195c29e886714ad 0x2b3c1eb84270c86) (w 0xd1c1e380a50952 0x1d9c3bb803d0ee2 0x1dd42bd8761124e 0x29655d863e807b)) (q (w 0xeda1cfc2930ad5 0x554241804b06f2 0x28405987290202 0x40450187288a5f) (w 0x14bc21483d70902 0x19942ea890111a2 0xd3c276452f8ce2 0x29fe277884c8d9b))) (q (q (w 0x2b3e25d81c90d99 0x109c299833f14fd 0x199433588d11246 0x1ad40d58a1294ff) (w 0xd3c05989d309da 0x15644e382630ebe 0x9da4e9c4bb0a4a 0x15642a98293159e)) (q (w 0x277a509c4bb0a4a 0x13b427382b9069e 0x2b3e0e480c113bf 0x2344213833f154d) (w 0x2b3c39488590cca 0xf5c25d89270ece 0x13b4007898a954f 0xe2423e8abf069e)))))) (q (q (q (q (q (w 0x14a40fd498b8976 0x12ec4c58aaf0a3e 0x2cc51d498b9426 0x1d7c4c5872910b2) (w 0x1d9c50983d7154e 0x28ca4c5c763124e 0x29024e9c48113a6 0x25742ba8a1389de)) (q (w 0x274c1eb8aa715ae 0x1ddc1e387631316 0xf425d89270ece 0x12ec2c385529317) (w 0x14842778a2093a7 0x11dc34c8aaf109a 0x249c4c5848713a6 0x7244d34699807a))) (q (q (w 0x27ec29780a10ebe 0x1ca40af83c7095e 0x38c07f81010e16 0x1dcc2bf87610902) (w 0x1a6401e89270ece 0x26164c284ea9317 0xacc00a8a21857a 0x28ce13a81c9134e)) (q (w 0x1254241838f0719 0x1ca40ba83ff0202 0x216425784a909ee 0x257429785750ae6) (w 0xf1c56b8a330ebe 0x1ddc3b2876d0ec6 0x1d8423289270ece 0xf5c34c87730afe)))) (q (q (q (w 0x28c2297c03d1316 0x404394815f1386 0xe34242498b81c6 0x155c13a875f1316) (w 0xf449387670b0e 0x126c243857f0ec2 0x1dcc297849f0e16 0x163c17a498b8d32)) (q (w 0x12aa519c2751387 0x20641914a3b9476 0x55c0c1876312ba 0x2cc3768729029e) (w 0x234421480a10156 0x12a433886650c4a 0x11e4519875f078e 0x14bc243898b07ae))) (q (q (w 0x1a643b9857f0ec2 0xf449387670eee 0x243c50288608a5f 0xd1c3b8847f06f2) (w 0x249c01e852f0ee2 0x216a34cc7770ece 0x20fc044842707f2 0x1994334890111a2)) (q (w 0x21861a383c70952 0x2a52487c0ff05e9 0x121c430495d8606 0x14bc3b886991317) (w 0x249c232803d0a76 0x1d943a287770ece 0x120c1bc868a8d33 0x19e431e86ac9467))))) (q (q (q (q (w 0xf1c43084b91572 0x11943a2876514ae 0x195c43386470a76 0x1dc41a383d7084e) (w 0x195c3238a328c7b 0xf0c029894090c3 0x12bc09e8ab90922 0x280c0af80af0956)) (q (w 0x3fc080870b0e52 0x15fc3b0886101c6 0x1d143b2876d0c7a 0x195c323865b0baa) (w 0xf5c21386550cd2 0xf43bb8771068e 0x1d9c29789270d32 0x14ec29787711316))) (q (q (w 0x1d143b28465007a 0xf649387670eee 0x12ec2a9858514a9 0x2ac2297c5250662) (w 0x119c1ec84a910a6 0x282425443d98af2 0x156c29086690b26 0x109c32189870caa)) (q (w 0x12e431386a107b2 0xd1c278867d09b2 0x1d841e3852f0ee2 0x1dcc2bc87750b02) (w 0x28ba1ecc7690afa 0x195c32a86470cd2 0xccc1f5452f884e 0x15e43ba84bb14ee)))) (q (q (q (w 0xf1c297857d0ee6 0x1da43bb83d907ae 0x26e43b38927007a 0xf641eb83c70a5e) (w 0x1da449387670eee 0x16442a943d9807a 0x1a2a2c8c4bb11a6 0x16443b884f306f6)) (q (w 0xf1c25486651202 0x1d143b2876d0ede 0x15e43ba89270ece 0xf43b4857d0ee6) (w 0x2952279c3d9090e 0x164625d8aaf0746 0x1dc42c8852114fd 0xf1c254852f068e))) (q (q (w 0x249c3b384f307ae 0x15f43b985790eea 0xf64243803d0ed2 0xcfc050843c807b) (w 0x1ca40af89f313f6 0x3fc08083790e16 0xf66240847f01c6 0x31c0e48a210571)) (q (w 0x19a4306883f14c6 0x1d8c52284af0ce2 0x178c0d844f386a2 0x157c163859909b6) (w 0x15d4129820d0a7a 0x20fc29c853310b6 0x19ac33488211246 0x2ab43b184af0cca))))))) (q (q (q (q (q (q (w 0x1db4279877109e2 0x1dd41e387770e8a 0x2b14256452f807a 0x191c480866b0d2a) (w 0x2f421b833f076a 0x1dc4385872902be 0x18b407f810106f2 0x10de1e3848108fe)) (q (w 0x9e2316c3510875 0xbec17b863d851e 0x1a661a6843a8cfb 0x10fc3b78527067a) (w 0x21863ba85770ee6 0xe244da834d0679 0x18b425f88610a32 0x1bb421b83e1017a))) (q (q (w 0x10fc229844f08aa 0x15dc3b087730a5e 0x1ddc3b787750af6 0x27ec3944437807a) (w 0x28449483c70186 0x1dcc2928367087a 0x14be071843f0afe 0x2b1c21f83c707b1)) (q (w 0x1204297876107ce 0xf421b83e7158e 0x20541968ab087b3 0xa1c2d086910d4e) (w 0x216c2ba820d03a6 0x19a4491883f0a72 0x13c42548a1d0cd6 0xa1e45d813a841b)))) (q (q (q (w 0x2e439480e902be 0x115421c86ed0142 0x1c2c1e3820d087e 0xf9c4e9849f0ee2) (w 0x15ec2bf87750ee6 0x10de24387450eda 0x298a297c5410545 0x4343b889fb14e6)) (q (w 0x1bb418f80cf10aa 0x1d8c22d80a1142a 0xf1c5568435087a 0x1dc429e885a8d23) (w 0x1a4419f834b14ae 0x171c3068821107e 0x19c433286690c4a 0x2b32348c3c70952))) (q (q (w 0x10fc22a86ed069a 0x13cc25f46918d22 0x15dc3b9858b0a32 0x26d2279c3c70eea) (w 0x1154376834d0ede 0x1a4423b84f310c3 0x239c24d849f0e16 0xf64243876f0eea)) (q (w 0xa8a279c777007a 0x98c13a875f0596 0x1a442c385568d23 0x12a437686710c1a) (w 0x10f421f845b0142 0xd341e38487086a 0x1d8427983e711ce 0x1ddc3b783d9086e))))) (q (q (q (q (w 0x20fc55843d9807a 0x211431786970d4a 0x13c4106848b0912 0x12e41bd8628886b) (w 0xf1c278889d14ea 0x13ce21f8a1e886f 0xd4c3b883c7086a 0x1d943b685251596)) (q (w 0x1dd43b987690e8a 0xd0c55689f28a4b 0x1db4106843508d2 0x15f42bc87450eca) (w 0x263c46b420d878e 0xcfc21b8a57102a 0x1a3c25c80bd0876 0x115431786ed0cf2))) (q (q (w 0x83421f8453089e 0xcf43b8838f09e2 0x1d943b6876f152e 0xf429283c707c6) (w 0x1dd42be87730eee 0x8361ec87690af2 0x10de2b382730aa9 0x295427e85291526)) (q (w 0xcc425d834b109a 0x1dc443084348a4b 0x83419883530a4a 0x1d143b2876d078e) (w 0x16043b0803d0eee 0x15f43b985790eea 0x168201ec3d90ed2 0xe34241420d839a)))) (q (q (q (w 0x10d61f689ca87b3 0x1daa292c2750565 0xaf418f403d807a 0x127424c833c8d23) (w 0x1bb6061862c8933 0x18e6356863911e1 0x5423a2c86f0a6d 0xa3413d47618096)) (q (w 0x7243b6c2bb0572 0xc8a3b8c0c10edf 0x12c52c4773857a 0x18b23bbc1550876) (w 0x2a0c5184861818e 0xea440e48d787ae 0xfb423f481d881e 0x24a61c489e4924f))) (q (q (w 0xbca4c3c5e50365 0x13bc272498b84f2 0x274e19f881a9373 0x273a4f2c02b01bd) (w 0xea419e4a038176 0x28262438a848753 0x12e250ac27505e9 0x10c03a46298c52)) (q (w 0x28861f58552943b 0x1662517c2751459 0x7ea313c4b90c4e 0x112453d4a338432) (w 0x295e4d78536948b 0x164a531c4990905 0x23442134a73898a 0x214e42984aa94ef)))))) (q (q (q (q (q (w 0x168253dc3330949 0xa8a53fc24f04a6 0x2cc09f45438a86 0x10a4238813a9507) (w 0x2a4e1d18994950b 0x19c254ac4ef09d5 0xcdc22e4a97906e 0xa3c13b4aa78662)) (q (w 0x2ae62ad8556955b 0x12ba55fc62f0d49 0x2b2e2998ac5935e 0xfba566c447095d) (w 0xdc44354ad3880e 0x28fc2574ad789ca 0x2b664d78538947f 0x2a9256dc3d3135a))) (q (q (w 0x13c429c4aa5909e 0x2b7e05389cc95bb 0x295e1e98a571359 0x211a570c0b702a5) (w 0xf1c29c484789e2 0x7942804ae39246 0xe9c0234ae586e2 0x2ba6206809e95cf)) (q (w 0x12f2575c4bb10d5 0x2bb60fc8239038e 0x1e22577c0c302a9 0x8e43af4af195ba) (w 0x1e22579c23d0492 0x14e427784f109d6 0x23a4257866b1246 0x1e0257ac7830f1e)))) (q (q (q (w 0x1e2a57bc7790b02 0x2a5c2574af98afa 0xf1c2574afb85a2 0x16405a815295fb) (w 0x5ec367872b0dde 0x2bfe0ab817d02d6 0xf24125877b15ea 0x443af86cf0f06)) (q (w 0x107402f8059001e 0x2c0e168878e9603 0x1bbc582c4550f1d 0x207c1a44b078306) (w 0x73c2cc878f0c56 0x8a41158207050a 0xd6c3bd83210646 0x240449180690772))) (q (q (w 0x19ac31288dd0b72 0x55c25786710cca 0x12c3c28747029e 0x3421d843f0446) (w 0xf240088b010efe 0x164367824b0f06 0x2442a08560903f 0x24c16880cd080a)) (q (w 0x1a8c00e80410922 0x16542d785b30c5e 0xd6c2cc819b0bb2 0xa140e7802f072a) (w 0x1a41dc83b7040e 0xc8c114822b00ce 0x23742dc89010642 0x19c433286670c4a))))) (q (q (q (q (w 0x1d1c3be8aff095e 0xbe12583c90f0a 0x10ec21f80e30ef6 0x1dfc006843d07ae) (w 0x1e0c02c86cf0022 0x10640f804b1602 0x10f421f833f1209 0x7e417d40918872)) (q (w 0x10402f875e8127 0x19ac27889248083 0x10fc1a884af0f12 0x2bc2066ca1f087a) (w 0x6433581c71246 0x10fc21780d5095e 0x2ba406e40d582ae 0x84c130819f03c2))) (q (q (w 0x5c005823b0472 0x55c06680d50876 0x10ea06ac04102a6 0x224421f890114b2) (w 0x3543af804f005e 0x62c12a80cd07ae 0x38c3c787830ef6 0x18c020815302ae)) (q (w 0x1e3c22a8afa805f 0x1e0c3bd86ef04aa 0x54c0ab802f02fe 0x3f43c0402f8082) (w 0xc8418185810e1a 0x234c3c540638ef2 0x1e1c2bc857d0f1a 0x18c08087811202)))) (q (q (q (w 0x248c29c84f10f12 0x199433585210c4a 0x1dec2578a570ce2 0x55c474878f0f06) (w 0xbe017804102a6 0x1d7c031c0130471 0x147a066c23d0496 0x16b400d40d58976)) (q (w 0xfe40ec8397065e 0x34425784ab06ba 0x22c421485750ae6 0x188c468883f0b86) (w 0xb44191861b0c3e 0x5ec3c2877d0f1e 0x2843c1877f0892 0x1dec05a86ef0186))) (q (q (w 0x76624687828037 0xe563bd804115e5 0xc7a00dc01b0026 0x1bbc0ab86251606) (w 0x1c343bc83030306 0x6c0a9877b0302 0x12ba202c6cf0082 0x1bbc2b0c3c7160a)) (q (w 0x54c0ab87830306 0x19c436780410036 0x2be2202c101080a 0x9243af823703f2) (w 0x60411e877b020e 0x6c0a984050f02 0x1e0a202c6cf0082 0x10400d8153160e))))))))) (q (q (q (q (q (q (q (q (w 0x2c0c19145ad8d9e 0x16b425586710c4a 0x1c340c186ef03b2 0x1e0c3bd84050302) (w 0x6c0a981570d9e 0x22c42b041d98082 0x1de418183210c46 0x1bbc0ec87810202)) (q (w 0x10140c0870d0306 0x55c36787830ef6 0x6e020801b02a6 0x6c12a83d3005d) (w 0x2a5c4d6402f8286 0x6c066878f05a2 0x1bbc061877f0892 0x1040178153016a))) (q (q (w 0x1dea017c7830ef6 0x2d437740cd82ee 0xbc0ab8153019a 0x2bd200dc0410036) (w 0x5440ab8395078e 0x55406180150026 0x6e3c180410036 0xbe22a82d11591)) (q (w 0x167a020c8350451 0x1662066c0ef01e6 0x8ea0ecc23f0486 0x71c276823f8a2e) (w 0xbdc14782fa872b 0x158607f82f6880b 0x16b620884070aa5 0x13aa2d7c05b0471)))) (q (q (q (w 0x4e44ec45b38376 0x207e0fc82f68ccf 0x2162469c4bb0b59 0x255c11d48eb91d6) (w 0x2a441449258472 0x255e0dd84e69053 0x24ea574c01b0e55 0xe941c5493b91a2)) (q (w 0x2bce28f8af18a36 0xeda411c82309b5 0xccc23049039206 0x2afc558445f88be) (w 0x2ac63c381a888c3 0x298612484f114c1 0x218e2ba886309b9 0x10ea55fc83f10b5))) (q (q (w 0x8d257ac1530022 0x3ac09e4aff8376 0xa0c35285629603 0xed41c98532960b) (w 0x1a5434186490782 0x239c2404b079042 0x2c2e14982789613 0x165a586c0130875)) (q (w 0x139427684ef0356 0x17ee2fd822a961f 0x10ea463c8c70645 0x10241d44b1195a6) (w 0x9da1d4c4850906 0x2c4e2ac85530526 0x156258ac83f0ae1 0xa4c2ac4b1787ce))))) (q (q (q (q (w 0x250a149c3e70aa6 0x9dc2ac4b19840e 0xae2149c3e70526 0x35c0c54b1b838a) (w 0x231e16288c6963b 0xc8258fc17b0df1 0x1462590c30302e2 0xa8a519c51f1466)) (q (w 0xd2c19e486990d2 0xde4290851c9647 0x2c9e2f58598964b 0x296a594c2690541) (w 0x20d41134a5b8492 0xdc41b4843a906b 0x186c30282a09657 0x3c00884ec965b))) (q (q (w 0x2cc61a5843a965f 0x120a599c43f0875 0x13b259ac0fd093e 0x30415c4b37802a) (w 0x2cee20483ec9673 0x2c2259ec1af0fdd 0x89a59fc33d07ca 0xe9428f4b418356)) (q (w 0xf2c4854b438a36 0x1b2a5a2c6d10e5a 0xee25a3c04f00ae 0xf2c29c4b49868e) (w 0x2b2e1e38aca9697 0x1b6a59ecb3d0f05 0x240c2574b4d8796 0x2cc2144903878e)))) (q (q (q (w 0x1cbc0b486d2969f 0x29c48d4b518f5a 0x1fc4468b5096a7 0x2cc4e64b5582ae) (w 0x2d661e383b696af 0x1a2c2d1c5a30c89 0x15c3974b5b868e 0x14843a2881a96bb)) (q (w 0xf1c28f851b06f2 0x2d7e40081a88e8b 0xbea5b0c79d0351 0x17c0a94b638202) (w 0x3c11a4b65816a 0x2da60f98b67846e 0x6a25b5c3470e79 0x7cc0d44b6d8e76))) (q (q (w 0x6a25b8c7b116df 0x2ec15d4b738f62 0x17c4be4b758386 0x2de606b815296ef) (w 0xb5a5bdc8530ae5 0xaa60ee828d0552 0x1ea25bec4bb09d9 0x139a5bfc7b3068e)) (q (w 0xa541794b818976 0x7840ee82349707 0x2e1e0c18a42970b 0x136a5c4c33f09d9) (w 0xc444c54b8b9042 0x2e3e20483ea971b 0x2e4624289990719 0x2e4e11d81f51249)))))) (q (q (q (q (q (w 0x146a5cac34714ed 0x2e660fa8b978a52 0xbda5cdc05f02a9 0x2e0a5cec1f312fa) (w 0x7741194b83851a 0x70c11d4b9f83c2 0x3c5bc8b0c9743 0x2dc17882bb002e)) (q (w 0x1c9422a86e696f3 0x1fa422a86f89747 0x2e9e1e58854974b 0x118a5d4c86709b9) (w 0x5e45d34bab869a 0x264c00b8b10974f 0xaec178823a975b 0x2e6e0618b9a975f))) (q (q (w 0x70c15d4bb18202 0x2ed608082f69767 0x24f45dbc27905e9 0x2eee1a389d89773) (w 0x1d403e83ad0091 0x37c4a780d8977b 0xbca4a7c0b5004a 0x13bc2734bbf861a)) (q (w 0x2bce0fc8af29783 0x2f0e43a801302a5 0x8ea5e2c1f90a3d 0x148447e4bc780be) (w 0x11e623c8b8e9793 0x2f2e22a817914ad 0x2f3659781c70471 0x8ca5e7c1b90b5d)))) (q (q (q (w 0x2f4612c81b900b6 0x18a5e9cb2d0639 0xd8c00e4063801a 0x2f56278853486c7) (w 0x237c1da4bd78492 0xc4c2b048df884e 0x1d042bc87348ac3 0x2f6e07f848097b3)) (q (w 0x2f760f483710a01 0x2f7e1b883671099 0x28842b389e104ed 0x5400b838b066e) (w 0x12ec1a783511482 0xcf41f28a1093c3 0xd3c4f083891423 0xcf24f0c4bb0e76))) (q (q (w 0x12ec39d8389136e 0xf4c22389f2936f 0x1b2c397873702fa 0xe2c1d083a700f2) (w 0x1ccc52081e5136e 0xd3c597800b16da 0x9cc17881f706a2 0x1d0c19f84bb13c2)) (q (w 0xe241f549b786f2 0x1aec1a8834f067a 0x12ec39d89b70ab2 0x278645b822a936f) (w 0x26dc5a1834f1421 0x2d0c1c584bb0e76 0x2aca4dbc4bb136e 0x2abc39d8a290976))))) (q (q (q (q (w 0xf042304a11936e 0x248c3558533078a 0x1134213865711a2 0xf5c20680dd0dd2) (w 0x1594280855303d2 0x5451483f311a6 0x1ccc52084ef0016 0x1ce4398873b1422)) (q (w 0x1d0c19f84bb0a76 0x26de4db8aaf0a42 0x1aba508c271156d 0xd3c4db46af889a) (w 0x288619b838a936f 0x155413981c703f5 0x2d0e19885009453 0x13b40d185671451))) (q (q (w 0x2d2a514c9b70976 0x92c11388510d2a 0xdd459780790d96 0x7d4394850106de) (w 0x28a45b68213042e 0x77c0d584ef03da 0x26dc42684bb09da 0x114435385629453)) (q (w 0x15d42b882410b42 0x248c35585351132 0xb2c15086090c0a 0x1c9c00980dd0dd2) (w 0x1cac27681ab0e72 0x22662c0873488a3 0xa4422881c70e51 0x15541318271051a)))) (q (q (q (w 0x2db41ba827d0ace 0x14a43a1850115ae 0x77c277853b0e76 0x14844db884d09da) (w 0x114625d8a290a36 0x1ca63d2844d0de1 0x26de223844d0df5 0x26dc38384490fe9)) (q (w 0x1f3c22a86f69453 0x2f8e22a86e897c3 0x20845f2c34709b9 0x28a45f087da97cf) (w 0x1c1422487f297d3 0x2fb613d82b297d7 0x37a5f7c4470f71 0x1d025f8c025017a))) (q (q (w 0x77c11c445188a2 0x340a741df83ca 0x5f439b4bf382a2 0x382446c88d0d96) (w 0x15c09f4bf58132 0x2fe602b813c97ef 0x2fee209809908c5 0x22d618181751169)) (q (w 0x2f82446c88d16a1 0x7441b149b7936e 0xd8e2a08b0483a3 0x2eca582c0b5170d) (w 0x11645294b51818e 0x2d560998b5494a7 0x294a4a7c19f129d 0x5ec0174a538942))))))) (q (q (q (q (q (q (w 0x2e1e10c852c805f 0x1db25d9c00d1521 0xe142ca4be18386 0x213425d8a0e870b) (w 0x2ff61e486c8941f 0x1cda5ffc4d114a9 0x2f9c3554c01895e 0x1c425f3c4f10aea)) (q (w 0x1b342804c0382de 0xd1c3e74c0589ce 0x30261bc8b58980f 0x302e41083471231) (w 0x146a606c0b7029d 0x17940d84c0f83f6 0x1a2634484fa9823 0x276a609c33f09d5))) (q (q (w 0x70c59c4345868a 0x2024278881093b7 0x201c278880e982b 0x306640281a8982f) (w 0x15d260dc4bf0a35 0x102c21c485390a6 0x307e05f82b4983b 0x6a258ac55b1629)) (q (w 0x9bc0d44c21899a 0x185e2ec86169847 0x2d9a612c4f10ae1 0xf9c2a94c2783f2) (w 0x39c072859e9853 0x30b607f84829857 0x308a617c913097d 0x30c617d82f7061e)))) (q (q (q (w 0x28b2619c05b0475 0x28ac2924a2d9846 0x6f461182b49457 0xd9c4ca4c358026) (w 0x13aa4cac439087a 0x30e625e8c3786a2 0x10b261dc8b115f9 0x3415c4c3d868e)) (q (w 0x148429a4c3f801e 0x30462dd8c109883 0x308a621c1c50565 0x311615a82b9037e) (w 0x137a623c0c70571 0xd1c0444c49868e 0x113405585968113 0x9a41514c4b8596))) (q (q (w 0x2e0c5c28c2084d3 0x7a400a8c44989b 0x313e0df84e709da 0x6a2628c30d05e9) (w 0x20ac1154c538ffa 0x20b641684da9057 0x222462ac0e90e2d 0x12ac3f94889827a)) (q (w 0x3dc62a4c578aee 0x15ec2bb87a098ab 0x2cc05386f698b3 0x97e0d7825e98b7) (w 0x3b607680f70e11 0x1bc439680a90f29 0x1bbc054877e98bb 0x29c3804c5b98b6))))) (q (q (q (q (w 0x1fb40d44c5f835e 0x1fe63fc81a898c3 0x22de11488b7076d 0x318e3c781af1015) (w 0xf9c4cc89950901 0xda41b8881298cb 0xd941b6881286d3 0xda45498a1e98cf)) (q (w 0x2a4e1f38481131a 0x31a64f7805710bd 0xd1c635c0570775 0x31be05982a498db) (w 0x16b45d5cbab0879 0xa4c56380c7109e 0x16b658b87ed05e2 0x223415e883b0d89))) (q (q (w 0x8ec02d8c3f0db6 0x2d5a638c7370386 0x12c5d987cf0ba6 0x2cc46c45d382ba) (w 0x6ac4c987cf1462 0x1c640ae85d30476 0x31c43c18b1301fe 0x8f4131873701c6)) (q (w 0x11fa2e9c55916ce 0x12e2638c5530b0e 0x28dc42d83c11502 0x191c433883f076a) (w 0x1f3c3098611068e 0xde40f685ad05d2 0x1fc463889290a36 0x1efc2c0857f0fba)))) (q (q (q (w 0x1564131853b0fd6 0x154c2c280e30ab6 0x2ec15c4a818fea 0x26dc15e88ed0356) (w 0x263c42d857109ba 0x135441787f5107e 0x31ce5068c6098e3 0xb34167819b0406)) (q (w 0x2084355857111da 0x19bc33c84b9146e 0x1d4c3f587bf136e 0x135441787ad0fea) (w 0x19141da83c10ace 0x1f3c1a3855b18e2 0x15ec3f9857f06f2 0x29fc40a853498eb))) (q (q (w 0x2a0434682ff0602 0x12e4240867b0c66 0x190c43283d70962 0x1a5c1da83c118ea) (w 0x1fac1bc8c710c8a 0x16043ee87f50ea6 0x156c26a882f0f5a 0x15fc3e783470b0e)) (q (w 0xf2321c57b0fe6 0x31c11d8783035e 0x10f426d81ab1766 0x2194355833f1042) (w 0x135441787f50ade 0x12c432183e70ab6 0x16142c388790a2e 0x16043ee857f0fe2)))))) (q (q (q (q (q (w 0x146a540c57b0fe6 0x287c21f8a810b5a 0xe2432183e70902 0x1fcc2c2858710f2) (w 0x1fc42c087dd0af6 0x2a3c50b45ad8afe 0x1bec13b82d1018e 0xe242c9884f051e)) (q (w 0x1eb43f6847b0a22 0x30c081447b8962 0x11fc24d849f132a 0x11ee3f68a1f08f6) (w 0x1e0c47688690ae9 0x11ec63280a1018e 0x1fc43fa82db0fda 0x30a426a882f0afe))) (q (q (w 0x1f741f3855704c6 0x16b42bd87f30b02 0x15ec3f983e709e6 0x1e0a23dc5810fba) (w 0x2bc0d581c3054e 0x14c3b5859f0476 0x12c582873718da 0x18c41da83bb169a)) (q (w 0x1a0c583860d0c92 0x145c1a38a370d0a 0x1d4c3f587bf06f2 0x1354417857f0fe2) (w 0x155c13185530962 0x26dc2d6857b0fe6 0x11ec3e7844b0886 0xaf445344f38fea)))) (q (q (q (w 0x36c06e82e902ae 0x23840f68303016a 0x9c28e87190206 0x162c24b849f01c6) (w 0x13cc23f848512ea 0x16043ee82db0fda 0x98c3d6857f0fe2 0x16b42bd87f30aae)) (q (w 0x11ec3fa89b7087e 0xaf459c88ec89e7 0x20fc26d85750356 0xba4309861110ce) (w 0x1c6408181ed0606 0x162c24f80e30a3a 0x1fd416d847f090a 0x154c258882f0f5a))) (q (q (w 0x15ec3f9855704c6 0x15fc3f884f30b5a 0x184626a85810fba 0x109c1e283f908c1) (w 0x192432c86ab076a 0x21943418821160e 0x18441bc8347146e 0x1efc2a984b109e6)) (q (w 0x15ec3f987f50fd6 0x1f3c2d684d5105e 0x2ec37d44f388f6 0x23b4308c2d10572) (w 0x13742ba81ab057a 0x195c46888670d56 0x20bc3d687f5084e 0xf5c23d87cf09aa))))) (q (q (q (q (w 0x31cc13b461389e6 0x164c28d828f042a 0x19bc1e08a750a42 0x12c425c85550cf2) (w 0x1fc43f987eb0f7e 0x1cdc02986c2851f 0xeec2168b4d160a 0x192432c8631076a)) (q (w 0xa3c51b8683160e 0xd1c30989b70886 0xe2423b833d06a6 0x1fac3df87ed06f2) (w 0x1fc43fa82db0ea6 0x16b426a882f0afe 0xf941eb847b0f9e 0x1f742bd87f309e6))) (q (q (w 0xbfc174428f8b02 0x15c41b186438ac6 0x55c01c80df057a 0x167c029813d0776) (w 0x7c39b80cd015e 0x18e43528b4d160a 0x1efc583866f0c62 0x16042bd87530fd6)) (q (w 0x110c21f87ad0afe 0x16a42ea87f50896 0x1aac34186490d0a 0xd1c21680a11042) (w 0x135441786830cb2 0x26dc27983d70f9e 0x31c2279c47b0fea 0x1a7c34b85a90c86)))) (q (q (q (w 0x120c1e080e30a66 0x162c0f6866f0d46 0x19e432082630a42 0x12e42aa85190a3e) (w 0x1efc1a384d90962 0x1eb42bf87f10fd6 0xa3c2d684d5105e 0x1fd423d87cf0886)) (q (w 0x1f742bd87f309e6 0xd1c309428f8b02 0xa3e23d87cf051e 0x11ee124897117ad) (w 0x1e0c47681af17a5 0x13ce3d682490f5a 0x95418f85a51695 0x1dac5e886db02e2))) (q (q (w 0x1eb413182eb09e6 0xbf447687f509e2 0x1c64186831118c2 0x13ce14787990626) (w 0x11f40ed8bc70209 0x7e404988fd16ce 0x6bc411831c8b5b 0x12f42d6876b0492)) (q (w 0x13cc2aa85570962 0x1fd427887ad09aa 0x162417e88ed0f06 0xc44630858d0626) (w 0x13ce1478799061a 0x9240d788350639 0x146c0f681f90ed6 0x1fcc25f85770fe2)))))))) (q (q (q (q (q (q (q (w 0x135417e858d09e6 0x1e0c3d6828f0f32 0x14f426d44f391da 0x20fc4c785ad8ae2) (w 0x89c4b385348c27 0x1fc430985f50d2e 0x13543f984bf0aee 0x1eb412487f509e2)) (q (w 0x12c428d87f08c87 0x14d426d85210a12 0xa84304892310ce 0x1e640f682f304c6) (w 0x23b43fa84f1051e 0x6bc3d6824909e6 0x156c4d246598f06 0x15c444b84db0d4b))) (q (q (w 0x1b0e41f88b9131e 0x190c32c82270bea 0x13c43d68249035e 0x196647687830fea) (w 0x225c26d86a50fe5 0x22e44c786130ae2 0x1fd427887ad107e 0x28c2309c8ed0f06)) (q (w 0x1c6439b87cf02ba 0x1fcc07f8101162e 0x1fc42be85770fba 0xbd417980e303f2) (w 0x1f744098c068d4b 0x3102411c33f0afa 0x7e45b3851b047a 0x14f441187f290cb)))) (q (q (q (w 0x219c3f884dd09b6 0x15d42b8843f10ca 0xa8430486050d56 0xa3c3cc86a504c6) (w 0x1e0c3fa84f10f5a 0x19643b584f311da 0x184e30986970b9e 0xbcc3068263112d)) (q (w 0x12f426d81f90d0a 0x1e6426a86130962 0x1fd427887ad051e 0x19643b584f30f06) (w 0x22344b88b4a8c27 0x8f402d805f0db6 0x1eb40fc887516ce 0x2d5c1f387ce9047))) (q (q (w 0x1c6439b85d302ba 0x15845da82630096 0x1eb417982f70476 0x1f7426a84bd0f06) (w 0x1fc42bb87f30afa 0x1dac30981ab1046 0x13c447684f30cb2 0x174e14787990fea)) (q (w 0x1cdc12a8a6b0645 0x16c02f86db111a 0x108c3e748658f5a 0x14141518ac7146e) (w 0x15d429a8263087e 0x208441f89230d4a 0x187c31085cd0c0a 0x12f43c187ad0c36))))) (q (q (q (q (w 0x1fcc2be87dd09aa 0x219411c823d0aee 0x13c427988230fe2 0x23b414787990fea) (w 0x184c0d586590ed6 0x96449f888c89e7 0x8f4279832302ae 0x1f743d688650472)) (q (w 0x1fcc21b8c610afa 0x208c25e87f10aee 0x13c447686130356 0x174c0f984d50fea) (w 0xa3c3cc86590ed6 0x174e0e1882289e7 0x28bc0f981e118c1 0x1fcc11d8239086e))) (q (q (w 0x1fc425e857710ca 0x18422e9c1c30ba6 0x1fd40e185d3057a 0x58c53045d38f5a) (w 0x1bec5f482d10c23 0x2ce406380bb0e6e 0x174c3b587ad0572 0x1e643fa84f109e6)) (q (w 0x1842309c4d5051e 0x2ec39b86fb17d2 0x278a308c0c70182 0x146450f843b069a) (w 0x2984290843f136e 0x2b4439b447b88f6 0x1bec23d815702c6 0x15e43ee89290fda)))) (q (q (q (w 0x1fcc2bb87f1097e 0x184c15e8611134e 0x135427885d30ed6 0x1e6427987f50f5a) (w 0x7dc5cb447b851e 0x11ec5068c610cb3 0x1fcc25f85770fe2 0x184415d89a704de)) (q (w 0x1dac3d68613057a 0x1fd427884f30ba6 0x11ee26a828f0f32 0x12f42fa8b1513d1) (w 0x21f40f681f7044e 0x12c441646118622 0x31845c18ab703da 0x190c13a8a2f0c22))) (q (q (w 0x13c42e9876b0492 0x135414787990fea 0x11ec0de81ab0f5a 0x19643f845d389e6) (w 0x30d43f984bf0aee 0x11ec2e982bd145e 0xa3c3cc84d50fda 0x7dc43e428f89e6)) (q (w 0x13ce34084da88f7 0xc822e9c0570e6d 0xe2428e46118492 0xb140b1831e8c27) (w 0x1a0661a82b88c87 0x247a133c267054d 0x180c35346a580ae 0x1dae0f0825a8c07)))))) (q (q (q (q (q (w 0x1ec03b81e304b5 0x208e13a855683c7 0x20b6162897914b5 0x22fa432c1a3133d) (w 0x2fa457d48678396 0x21a637b87cf0fb6 0x1ea243cc1b90471 0x291c1da48a797ae)) (q (w 0x259e1688aa2927f 0x21062ba88410639 0x14e429e83cd0c51 0x188441f89230ae2) (w 0x114c227831d0c3e 0x5ac5b287328c53 0x2b8c310497182ae 0x25e63e787db09e2))) (q (q (w 0x189a4cfc1f90ac1 0x1bda313c57b0602 0x1b5a4b8c17b12e2 0x5ac0be8733160a) (w 0x26de07d8bf2934b 0xc82314c6291081 0xb4437b89a512f2 0x1f443dd87cf0c52)) (q (w 0x15c2420c7db09e2 0x269437b489f913e 0xc8c50bc17b134b 0x28b24bcc7cf12f2) (w 0x146c0fb8a47941a 0x14a45234a6b8fa6 0x1bdc313879514d6 0xb3c47182d1059a)))) (q (q (q (w 0x1f444208979057a 0x1f6c258874f0fa6 0x211425646278fae 0x114c3188841879a) (w 0x21043174979889e 0x114c29e84b90cf2 0x22c42ba8571089e 0x1884311883f1246)) (q (w 0xbfc278831f0c3e 0x12e433d85a1059a 0x25c461387950af6 0x93c12987670f9e) (w 0x1eec313823d0492 0x1f5c3ed874f0fa2 0x129c2ba46278f52 0x29fc35348418646))) (q (q (w 0x113c1448a758ac6 0x2a0618f85750ae2 0x5d439989b70e29 0xc8c547c15702d6) (w 0xaf451788e29547 0x14d42d28aa295a3 0x189441f8a808b4b 0x2b8e4fe869f0d2e)) (q (w 0x1694124876712e2 0x15fc282879515a2 0x1f4427887cf0f52 0x12cc3ec87db0e9e) (w 0x4041f546278c4e 0xcc0f84afb85ea 0x89c0f687448067 0x89c019822a8e8b))))) (q (q (q (q (w 0x28062298a008067 0x714602819d189d 0x2e5e0318b1a962b 0x2e5a5e9c1b5044d) (w 0x71460281e503d2 0x1f542588c079152 0x80c4774c418c4e 0x98c1328ab70b42)) (q (w 0x139c0d581bb112e 0x18a43ec84ef09f2 0x1d3c3e887bb0af6 0x1dfc3ed87d50962) (w 0x181431384b50cf6 0x310447183230c36 0x158a627c7cf12e2 0x15c40d5844f1652))) (q (q (w 0x72c27c8c050aea 0x313c18082ff0b42 0x186c30f8605107e 0x12c43a787d10646) (w 0x1f3c4b887db0faa 0x19ec62088e30efe 0x189c25a86410d46 0x18140d988969653)) (q (w 0xbfc132831f0c36 0x17a4594825314fe 0x1d3c3e884b50cf6 0x25c411187db0c4e) (w 0x3104471877f0f9e 0x1d12594c7950afe 0x139c27281ab067e 0x1f3c31387d50962)))) (q (q (q (w 0x310610488148e8b 0xb3c5e981ef0b41 0x13bc31482cd058e 0x1f443dd88510e8a) (w 0x1e543ed87cf0e9e 0x1f5c59487670492 0x189c25a867b0bd2 0xc844b389a4989f)) (q (w 0x1f6c3e78c4f0c36 0x269659487670492 0x186c34a88410a71 0x89c2fa8851107e) (w 0x13e460281ab05be 0xbfc2d081cb059e 0x12d433d89a50602 0x1f54258874f0fa2))) (q (q (w 0x1e543ed87cf0c4e 0x15fc59487670492 0x2cbc43a49a58f2a 0x181413188970356) (w 0xc8c2c6861b05e6 0x7e43bf88e30a36 0x1f5425887d3162a 0x1f3c54787db0c4e)) (q (w 0x18a427787449653 0x1f6c3e787d10f76 0x1f5c594876710a2 0x72c6024629934a) (w 0x17c401985a10356 0xa244a284e68e8b 0x17c401987450356 0x169454d82268be3))))))) (q (q (q (q (q (w 0x18a42f8820f040e 0x1f44191861f107e 0x1f6c3ea84b10e9e 0x19ec3e78a8f05b6) (w 0x2ca43b38627096a 0x17c642889a50fae 0x1d1410180bb1889 0x238c16882cd0dee)) (q (w 0x1f4442885f1057a 0x1f54258874f0fa6 0x12d433d82db0fb6 0x1f5c59487670c4e) (w 0xf1c4484203934a 0x2a3c3ed8203096b 0x1d9a101c7cf134a 0x80c11e8249184e))) (q (q (w 0x139a101c9a50fae 0x18a627785f1838e 0x2c5447185050b4a 0x189c3ea84b10fa6) (w 0x1d1610187cf134a 0x2b440d58bc10b49 0x141428687d9044e 0x1f5425888510aee)) (q (w 0x80c4d287cf0c4e 0x1f6c25a87450ece 0x14363e789a5151e 0x1f3c31384f71531) (w 0x19e431b8ae30fb6 0x15dc282850b096e 0x1f6c3a787d11202 0x238c10187cf151e)))) (q (q (q (w 0x14341248767162a 0x12c431387d5134a 0x18a454044b78fa6 0x12dc30d86ab0aee) (w 0x9243b38b1511c6 0x269454782030a1a 0x12c43a787d30fa2 0x1f6c3e786270faa)) (q (w 0x139c0ef8c048407 0xb2416085a0896f 0x143651284ec8a0b 0x14322d2c0570e65) (w 0x14362738c0503d2 0x1252101c2030f51 0x12bc181839b089e 0x22c41a1832113de))) (q (q (w 0x1a7c34e881b0c4a 0xf1c44885391202 0x7e41bc87950b02 0x1eec290851b0a32) (w 0x1f3c4b884f10fa2 0xae405d86f68c4f 0x136c15e82d10356 0x1a5431288210646)) (q (w 0x80c31385350d3e 0x1f3c4b887db09e2 0x210a313cc070faa 0x2b444f48aa30ab6) (w 0x15fc2bb87950fb2 0x13c43e786270fae 0x1ea43ed8c070faa 0x13c42f887d48c4f))))) (q (q (q (q (w 0x248c1e3853909de 0x1f3c4b883230c42 0x1ea431387db11c6 0xb4453586f68be3) (w 0x135c3ea4627857a 0xf1c40d850d0a72 0x7b41bc82270356 0x2404428851b0a32)) (q (w 0x14340df88ee89af 0x229c2aa87d504e2 0x135c29085290b0a 0x1f6c3e7857b0fb2) (w 0x1d9c26b87ce8a1b 0x18a629089ea89af 0xc84310892309ae 0x1f5231bc7cf142e))) (q (q (w 0x6740d581af180a 0x146c0f681fb044e 0x274c27646798ece 0x6ac0d787d50e8b) (w 0x14640f68379044e 0x240442887cf0a36 0x18a631089230c52 0x18dc3bf88e3063a)) (q (w 0x17c43b387cf0f52 0x2dc09d87328c6f 0xb4415c86f70142 0x6ac312887f057a) (w 0xb7c28682270d3e 0x21442e687db05c2 0x2a8a286c7cf142e 0x135c34f86250c4e)))) (q (q (w 0x1f3a26bc7db0f9e 0x291c37b462793d6 0x189455182bd05a2 0x148429486270d3e) (w 0x1f4c286879509ae 0x135e3ed87cf0ece 0x1f54286c6cd0679 0x154c0d581af07ca)) (w 0x16143e687d9112e 0x16042bd82dd0a4e 0x1d9c3e987950cf2 0x6278fb6)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1787965338231652362),(13,12215115830),(23,4464548965583463874585),(25,747805852612901954708832616486),(30,1425454),(32,1445681871819456526),(49,11812593815),(68,465561775529117575924051373723523234676770),(72,64987511112390551940628494),(73,1058448728716075162),(82,100957518042724789337210898),(102,15089733922307694649371),(106,1094503917571096746),(118,711654509138894875),(144,121508115734677),(205,14905419600110310195234),(216,1324087980348211239),(217,1324114368627277863),(218,1324114369164148775),(232,1188999232510689289),(236,117269494144196338226946082),(239,128104850071694),(241,62870562861605474578579596),(248,10994736881380184383498),(257,14362107990),(262,123616354638624696635285538),(287,8670992143371077992590),(302,11879694480),(303,31435871654542306642878486),(307,11437247068317056942099),(308,11437499272096421175318),(310,11289920815357093109778),(323,29319845686869884500394006),(327,843872),(329,8966135553749580988598),(333,134702725243050),(340,12416606375),(407,14499591248083033849922),(418,2089335804690251633263741172465674),(420,1468229559387750471),(433,222109201236019),(436,1094502817254269129),(450,14352048815742275305490),(451,12175328519691929477130),(458,8671010157771131052174),(463,134706416484531),(468,8412701700842472407194),(472,8154384215269987958920),(492,1053963273782263962),(495,12470512453668838203410),(514,102816485294234),(523,64680778336666091119624206),(538,73148646153823890047664332),(539,133605830910133),(552,1058472916629209118),(559,14564376728),(560,62476170255734852596722090179832643650),(572,121510397894811),(573,8966176069101918019757),(586,247616118703174372530829410332),(588,1026942225773822109),(602,15200662105622258778144),(603,1040455770481934478),(604,194621209395299),(606,15705358563),(607,16242229475),(608,16242262243),(610,16443400371),(619,68626162208266722121841938602496860208),(633,1400676665629884454),(637,13282196222757367775272),(639,15638249672),(640,15638003880),(642,123617129618052973334986786),(646,8523422707027896008870),(658,1094477526137757862),(662,130307833036972),(663,11437508310082001494038),(673,93696068076206599713513494),(688,120409073991837),(689,1675403390463148084),(693,134706416484532),(694,911230258850714928678986711072),(705,1751962934324183098),(712,8966180598543021744346),(714,1751936541212688394),(715,36573843362457421347078166),(716,14315123789751604543522),(717,2312442300355490579888528234397714),(718,1823994135250616330),(719,1842008533760098314),(720,15089887040847405711394),(721,1508763056686546982),(722,963857187447627791),(723,3514655),(724,3547451),(725,750248187656341085507639566350),(726,931039112868091513011654033446),(727,96768768655505),(728,3350793),(729,1044962120431952041),(730,3481873),(731,3514641),(732,3547409),(733,14499591230488700059682),(734,3318037),(735,3350805),(737,3449113),(738,3514649),(739,3547417),(741,3416349),(742,3383583),(745,86867861430287),(746,3547423),(747,14647165183078376472610),(748,14794739135668052885538),(749,1783488131715776570),(750,1801502530225258554),(751,1837531327244222522),(752,133606032556210),(753,3186983),(756,3350823),(757,3186987),(760,1017931175274659888),(761,10551974489564368805902),(763,3481903),(765,3837283081693209870350),(766,3186995),(768,1382641371768307722),(769,3055923),(770,3383607),(771,1400645325454360590),(774,3547447),(775,3383611),(776,1441187618913378336),(777,1062978719374221482),(778,13872496542762075086873),(779,11695686131284848214050),(780,4316799350066922192914),(786,3547457),(787,3457026605922143811248787417460538954500988976),(788,68627906517779184793445442299829289007),(789,3187015),(790,127008090284182),(791,14942313105852063088706),(792,15052993570294320398402),(793,3252579),(795,124830261862856275079430192),(796,55497419007053436558229601451265015874),(798,133053592027315),(800,3285347),(801,11806208974138932191257),(803,3481935),(804,3514703),(806,3318099),(808,436897544447148049),(809,29319845722928921377816598),(810,3449175),(812,129207784399021),(816,127008023134361),(817,3579060201952221806617),(819,1967611635298214628990811881299983),(822,1058466873409683661),(823,122408203798455938494070850),(825,100617260548239),(826,11806208973589243494429),(827,8043627195683594027164),(830,1089973926376063130),(831,2941263),(832,8412557571909225906326),(836,2434149150677748454006948261855266),(837,1504258906900848714),(840,1441253589946695712),(841,1053945129088696474),(844,118761685852310),(845,176478864670768),(850,1771099121151472033814),(852,3984857043629607616544),(854,100957481266341228285886534),(855,4464634531228745654297),(859,188571210792974),(860,86441553801710807428620317),(861,133605831123122),(862,2951812335760220307470),(863,2730433392477196206094),(864,846779546229530781),(865,8539496118570289373311757392994342),(866,1288047087694594065),(870,127008761258150),(886,127008090284191),(916,837753099548024890),(930,12323465497007857868874),(944,87971601793039),(949,101716705263788),(950,1089973376687325334),(951,1089998115900416150),(952,1089998115900416159),(953,1441253589946597408),(955,100953275899622720009322576),(1020,1035926881885814886),(1033,1094495120471548102),(1034,1639370194860736556),(1035,11677343761),(1036,11678122033),(1037,183624952004678),(1038,125359158403281),(1039,1058449279075868826),(1040,3383655),(1041,1099011913835569335),(1042,2629919),(1043,1445673074652561430),(1044,26599578080260235488075790),(1045,1616818657659502606),(1046,19647073935791654179119126),(1047,15435898976),(1048,126454038577241),(1049,8486186887577254764633),(1050,1445681871819456550),(1051,1950094376537817120),(1052,2941215),(1053,1292568830941724704),(1054,103366643826715),(1055,3449209),(1056,7626978329172014125783664483041328),(1057,1445722008624889912),(1058,61146942240142593863819813062277922882),(1059,4464634540025241534512),(1060,837722313356206107),(1061,119311240405144),(1062,1094503917638443206),(1063,1026940026482163865),(1064,3383599),(1065,36573843403009611417452576),(1066,36573806509514864780902425),(1067,36574286124865180886564896),(1068,12986944725439260139551),(1069,1693419988130259032),(1070,1292586425275514912),(1071,1589788262728384526),(1072,127008090284215),(1073,36573843430029008950460454),(1074,12416557208),(1075,3427974836415235819003942357270562),(1076,64683139546934621331914784),(1077,1040456873416392902),(1078,1026940026280878283),(1079,3023183),(1080,269902968788159846498022473772),(1081,269902968788123804504984715298),(1082,1058448728514674830),(1083,11142297321521979711530),(1084,96768768680078),(1085,3984857034282886316046),(1086,1094478076094898346),(1087,1441187618644942880),(1088,2482463),(1089,8670739917045080899614),(1090,127008090284185),(1091,14631256171),(1092,86446239585456102966550542),(1093,1040440377856114857),(1094,10604380193),(1095,871575682010008341325995057232),(1096,124523823969265791388745760),(1097,127558852591791),(1098,968374535870169230),(1099,11437526296992653131814),(1100,119857371111454),(1101,118211527385238),(1102,4464598511228893798470),(1103,4464634542775094149168),(1104,4464598511777978187824),(1105,1364608281359892494),(1106,102266998014131),(1108,1044962122311065775),(1109,1445673074652528654),(1110,19647258394216945615552526),(1111,103914385440826),(1112,3514721),(1113,2892097),(1114,29319845686888028321480733),(1115,2951812344557387202574),(1116,3449143),(1117,1292586425543950368),(1118,10884029409635961733186),(1119,2028448957264014187371642338213922),(1120,1445681871819423758),(1121,36574286084320138514333728),(1122,2629943),(1123,19647073926779507122053142),(1124,2810167),(1125,1292563883072208918),(1126,2810143),(1127,26599578080260235488083990),(1128,3383639),(1129,1094503917571219669),(1130,2547999),(1131,708168201471382084932696539167),(1132,1292563332980850710),(1133,1891538234929102862),(1134,3547439),(1135,3247018815225808371782),(1136,116560246309013),(1137,117659958689849),(1138,1040432131183337622),(1139,125359158419656),(1140,117659958714422),(1141,12654903332112488210463),(1142,12214599737),(1143,963869287847886934),(1144,14315123807345938333762),(1145,16309330098),(1146,1589797059895279630),(1147,29319845722916825407553568),(1148,986391133402873998),(1149,1058448728581857446),(1150,1062978718233223343),(1151,1094504467595583658),(1152,3383631),(1153,436897547332878350),(1154,3579064711052024610830),(1155,2941271),(1156,2744607),(1157,2951794321361710825489),(1158,15705260218),(1159,986391685037965469),(1160,1044962120432017583),(1161,1040432130981970062),(1162,8486340029205837258813),(1163,8929061886975671803965),(1164,1612355193964904486),(1165,19647110820264355939139598),(1166,16309330130),(1167,14508844000472858901004302),(1168,8486340030308973068315),(1169,3481969),(1170,1053944579131490446),(1171,8929215044004330766538),(1172,129207784661197),(1173,11806208971939372072977),(1174,716158662750707862),(1175,968361341596418201),(1176,12416630957),(1177,8486484158686758821927),(1178,103366643761203),(1179,103366642786347),(1180,65289669010057027776749704),(1181,1544801199621603384),(1182,102816753819802),(1183,3579082725450802839584),(1184,247613398103517356855681761290),(1185,247607957051759260403119570954),(1187,13872496542212319518776),(1188,6899798441129872670736),(1189,13872496542762679066649),(1190,102816283836477),(1191,6789163015433742418073),(1192,1855518784631472160),(1193,128649974456375),(1194,19647258394225192691040270),(1195,1044962122311000233),(1196,96720965453179301778620448),(1197,83567246254135),(1198,29319845722916825340444701),(1199,990912328639144095),(1200,13208332681418425950255),(1201,134706416500947),(1202,129207784259693),(1203,11806461196059701379097),(1204,11806461178466844147744),(1205,1693419987257720888),(1206,184175177629744),(1207,109413219557518),(1208,7895994646814563770401),(1209,711635265403674654),(1210,1026941125658230984),(1211,134706416525492),(1212,555401974442485472517610685189528979259424),(1213,19647258430258388293386262),(1214,103915594293390),(1215,96218677321870),(1216,788222854663643278),(1217,1693488158186602552),(1218,113647550331341190040584248),(1219,1765467132109586471),(1220,35188197744665),(1221,8929070911221921120426),(1222,1094495120404332698),(1223,3449191),(1224,118211594215574),(1225,14430126247),(1226,8412710711340798935190),(1227,118211594494102),(1228,120410617782426),(1229,99517681959056),(1230,747680009636225049),(1231,1058466321506099357),(1232,13872496542762007986201),(1233,1693488158186733624),(1235,1094477526070509718),(1236,100617260679225),(1237,1094477526070542490),(1238,1585320401054203921),(1239,3023201),(1240,1094495120471548054),(1241,129207314784410),(1242,1026938926232289433),(1243,102815075917981),(1244,127008761233513),(1245,1400655221998616608),(1246,19647110851799450076315670),(1247,233653469315120),(1248,26599578134303431016529942),(1249,121508585685146),(1250,10551929440923711389721),(1251,1094498968359362743),(1252,127007620407462),(1253,1053963273782313164),(1254,16926990841650492131688462),(1255,127005942538390),(1256,986391685037965471),(1258,436899747296002062),(1259,1544788004408262688),(1260,29319698144468883111936022),(1261,101167352111263),(1262,29319698112917294823981070),(1263,1040455771018805398),(1264,1508732266602610702),(1265,8412683687543608795336),(1266,65288783422205408773849233),(1267,716156463458951310),(1268,1099011914909311159),(1269,202317388062768),(1270,986376289995956366),(1271,193520556802080),(1272,226505905635360),(1273,3579064711052293357600),(1274,102815746965565),(1275,1292563883072307222),(1276,1544752266454679566),(1277,29319698112917294823981078),(1278,202317388120161),(1279,26599578080272879938953242),(1280,1585333595798052896),(1281,127005942538393),(1282,133604756594787),(1283,7674566194725924225164),(1284,120410079993883),(1285,824251651682672790),(1286,12282306713),(1287,133606435258599),(1288,133605830877365),(1289,15503999081),(1290,1094478076094898330),(1291,963823652343128097),(1292,29319661219450040407744537),(1293,87421510402081),(1294,53199119357155448965939336),(1295,14497276114),(1296,14631477451),(1297,486445940870824006),(1299,13356171447),(1300,10201276503),(1301,1094477526137757874),(1302,8412557571909225906344),(1303,133603213639863),(1304,10551929453568162258970),(1305,1058470170803519662),(1306,289712427268365160154757873716),(1307,1612355193965133894),(1308,824256049930616982),(1309,29319845722928921511723030),(1310,1044962122311065769),(1311,36574286156395326617550880),(1312,15571149026),(1313,87971601760401),(1314,12618009843415447429145),(1316,3579082725450802528270),(1317,29319845686892974311727121),(1318,1504253408939999246),(1319,227055661301830),(1320,11437373169657520209951),(1321,1094492921246490777),(1322,1062978719844090060),(1323,3984933617466851196945),(1324,183631797157902),(1325,11806208971389616259097),(1326,36573843362462369485094944),(1327,1441249191900184608),(1328,36573806468974221797482528),(1329,8412701696994047139994),(1330,127000640020519),(1331,333283966692048913),(1332,1657383492113752112),(1334,26599578134303431016529945),(1335,127008023134358),(1336,127008023134367),(1337,1062970472500002995),(1338,289712427268365154106101604386),(1339,1860035030454779974),(1340,118761685827607),(1341,995415378108162204),(1342,990912328102273183),(1343,15089887047994768236578),(1344,4192975678860301840305371918664394373253578784),(1345,10551929453568162258958),(1346,846837428425006340030243004438),(1347,120960976511003),(1348,120960976576587),(1349,10552235715936553009183),(1350,3837283091039662768160),(1351,7896048690010092216353),(1352,118211594076303),(1353,8966167083895043580058),(1354,127006881923177),(1355,1589806406348177440),(1356,100957333674378088793325640),(1358,125359158263965),(1359,2744641),(1360,55497337877413813025728291033219399746),(1361,792346309573511938610876055600),(1362,8412683683694915084441),(1363,14564376781),(1364,100957333674372041076719688),(1365,1441249191900151840),(1366,103916332564659),(1367,1094504467595583690),(1368,819754099772031030),(1369,133605831139541),(1370,972895730301067417),(1371,133605830860978),(1372,133604757094517),(1373,123624987840963528620261394),(1374,15906717899),(1375,1896081971361931352),(1376,62871706699349633019265160),(1377,127008023134391),(1378,1661881594719895584),(1379,133605361385687),(1380,29319845722916825407619104),(1381,486445940870938656),(1382,12987052816778589241376),(1383,127008761110687),(1384,1094492369745264697),(1385,133055538471123),(1386,127005875388566),(1387,1040456873416532166),(1388,194070782279728),(1389,3837359664877174784017),(1390,1657391190238691376),(1391,16926990841650492131713038),(1392,824246703410585742),(1394,15638143153),(1395,111611974123661),(1396,12214255646),(1397,8966176092744169619654),(1398,8375664079363223412878),(1399,118208171557006),(1400,1058470171877400746),(1401,1058470171877269679),(1402,972895727750733974),(1403,119859251167286),(1404,128655075008566),(1405,64685353719232801715667103),(1406,193520556769312),(1407,1040428282691272873),(1408,10551947455322220896270),(1409,819690870134980633),(1410,10671562897),(1411,197369317138502),(1412,1026941125658214554),(1413,134706416238771),(1414,118761685827751),(1415,571996609764109550677930729494),(1416,8929206034605851328662),(1417,1094498968359354550),(1419,1094498968963571890),(1420,2028404386888390116774549011972106),(1421,1040432681274695830),(1422,977382834770772112),(1423,8043465016613079097377),(1424,11806208973588706598929),(1425,8523422700980582056135),(1426,129204025663563),(1427,11031603344631304355874),(1429,128107534688406),(1430,1445686270402904102),(1431,15503999119),(1432,1040450275608436886),(1433,118210788769881),(1434,120410080534685),(1435,127008760971415),(1436,101167352037535),(1437,133055739773139),(1438,1035927976296177703),(1439,8966144560948097646746),(1440,1360178899908419626),(1441,15638044840),(1442,56220880431764381983047706),(1443,86871082655759),(1444,1504258906229702670),(1445,202317119225873),(1446,9664462929),(1447,12617969311018801094687),(1448,118209782366383),(1449,160949132097932079029763121166),(1450,7674638245172531699743),(1451,26296202859679909463449614),(1452,183624952004622),(1453,3837386691425358921766),(1454,86865713946639),(1455,1089970077414260850),(1456,837768498281513018),(1457,986391134678106271),(1458,96218006151321),(1459,11812593834),(1460,102816149790893),(1461,1035914781552861214),(1462,810742502202261534),(1463,8412557569709665771688),(1464,6899893027719043416128),(1465,98967590600768),(1466,100617260753049),(1467,103915594293407),(1468,532370741000900062143799582873),(1469,36574286124867380446691360),(1470,1094503917571063974),(1471,126458199072832),(1472,1094503917638443174),(1473,102816753819818),(1474,101716571013289),(1475,130307833036971),(1476,127008760971335),(1477,1860043827621675046),(1478,8929066404873380405418),(1479,121510666354899),(1480,128657559011482),(1481,837765749569536142),(1482,1860043276859138130),(1483,1040432681274704047),(1484,129207784300717),(1485,118209245339802),(1486,842269349196808334),(1487,833262149740863630),(1488,100617059385486),(1489,702645111263797276),(1490,981868288160776281),(1491,4464575989929402900497),(1492,1914087023149891622),(1493,8006855318472156709014),(1494,1089990971020861590),(1495,56524034363536096271450254),(1496,986406528444915871),(1497,14430126223),(1498,986391685037899935),(1499,8929070911221921120410),(1500,8929070911222122463386),(1501,31133418919791602235080726),(1502,53199082463666751791022216),(1503,102816485359786),(1505,8670811983991813693582),(1506,1058470170803527855),(1507,96218677297311),(1508,1058456975657263213),(1509,4464598507927002882065),(1510,127008761053359),(1511,96768768680081),(1512,96218677321873),(1513,747804643539490373091471999016),(1514,1657391190574424112),(1515,13577348633185682464815),(1516,133055537987614),(1517,990912328639144093),(1518,15638143161),(1519,1094503917571219657),(1520,1089973376687399062),(1521,5829855740962542395422),(1522,1612345848116207654),(1523,4464575984983681204262),(1524,14362542169),(1525,1089954680358510679),(1526,8929061902373466046630),(1527,53332287348800),(1528,7969961814928823419033),(1529,10738720922),(1530,65288783476248604570755208),(1531,1288055334098952214),(1532,1288055334098952218),(1533,977391082450165909),(1534,702640713217220636),(1535,1058471821681836236),(1536,12987219445016529469470),(1537,702614872478982169),(1538,127008760987814),(1539,127008761110703),(1540,183632065732622),(1541,1860053173470421030),(1542,824246703410593945),(1543,8707921672960638042284),(1544,247604330274309425914276274210),(1545,127558852329543),(1546,133056342933609),(1547,128658296356969),(1548,98967590600824),(1549,1090000867968204970),(1550,1103500670391722134),(1551,968375087236792473),(1552,124806650757288),(1553,8412557571359201657000),(1554,1693419988130259000),(1555,129205167063215),(1556,1099011914909573335),(1557,15089733908563597959195),(1558,990912328102273181),(1559,8929246549407895470222),(1560,68915671624569631903293594),(1561,96218677297297),(1562,8412557571909225906343),(1563,127558852731046),(1564,1053969871388991654),(1565,235851754438688),(1566,1540287703248683030),(1567,12349530255),(1568,1639370194860736555),(1569,1040432681274720431),(1570,69823878640316744065187990),(1571,118209849516198),(1572,1612345298024849446),(1573,4464580488031405129753),(1574,8375664084311025746090),(1576,102816485359770),(1577,1053941280395296874),(1578,981870484633411611),(1579,12987597757831394820128),(1580,15704998003),(1581,963870386016215063),(1582,7896044219949998620695),(1583,69518842685763405895426071),(1584,98967590600800),(1585,1035927977906790439),(1586,8966144560948835467414),(1587,1094495120404390089),(1588,3579082707306042089494),(1589,1504242962169978911),(1591,11437373169657520111647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238c31386291545 0x181431b84d70efe 0x17c43b387a910a2 0x285c25a44d78f9e) (w 0x135c313c7db0f9e 0x269a26bc7d70f52 0x89c09d81ab0142 0x2bec07181ed0e66)) (q (w 0xf942c482f505e6 0x1f344f489c704ea 0x15dc2be87950fb2 0x18a642885cd0afe) (w 0x18de2cc85e317a5 0x1f3c3b38a170c51 0x89c0d587448c53 0x1d9c4f585070a12))) (q (q (w 0x1e5455186211246 0x136a33cc7cf0afe 0x1bde3ea84f1035e 0x18a43bf88e30cf2) (w 0x80c42889011042 0x1f6c2f887670f52 0x15fc3ca44d789ae 0x1ea426b86268be3)) (q (w 0xb3c1808c1089af 0x18941918321059a 0x136c1e385390d3e 0x1f6425d87d509e2) (w 0x80c3a787d10af6 0xbca313c76712e2 0x163429481e51846 0xde419f88fd1222)))) (q (q (q (w 0x12c1e38b590772 0x1f4c0e28913046a 0x1492314c1f90f9e 0x136c18881ab189a) (w 0x1f5425f84f110fa 0x189c3ca81f90c52 0x80c14f87cf0fb6 0x1d9c3eb88211202)) (q (w 0x14e427887d48c4f 0x1f64314c3c70976 0xde454c46798af6 0x148447888fd0c56) (w 0x12b4249849109ee 0xf1c38a85390a6e 0x15e426a87cd133e 0x1f443dd87d9097e))) (q (q (w 0x1f3c3ed86790f2a 0x188c49188b10c52 0x238c4b883230c42 0x1d9c31387cf0fb6) (w 0x1f5c48084d70f52 0x18a625d86f68c4f 0x17a43478c4117a5 0x113c1cd86310c5e)) (q (w 0x12bc25684f909ee 0x248c45885390a6e 0x280a33cc6210c46 0x19e4191868f857a) (w 0x12fc26a83c710d2 0x285c3ed87d10f76 0x169233cc7cf053e 0xaf411482b9016e))))) (q (q (q (q (w 0x1894190832305be 0xf1c43485390d3e 0x2fa22d2c7cf142e 0x149415e8a610176) (w 0x6ac2d28795134e 0x12ec3ea84f109b6 0x21441018a170cf2 0x1f6c3e787d71042)) (q (w 0x18ac1a486388b4b 0x113c1cd834991e2 0x14dc25784ad09ee 0x24043e887bb0a72) (w 0x22c41e38a8f09aa 0x2a8c31086231246 0x12fc2bd85790f2a 0x18a43ed87cf0fb2))) (q (q (w 0x1f6c2d2877f11c6 0x135c3d482030c4e 0x21a22d2c7d71042 0x7144d380bb078e) (w 0x2a3c26b84bd0982 0x2f4a313c7cf0f52 0x13e427b844f117a 0x14e425785230a12)) (q (w 0x188c49188b10a6e 0xaf451746298c42 0x1f443dd86291546 0x2a3c3ed84bd09aa) (w 0x15fc3ca829f0f9e 0x1d9c1e385030982 0x135c28188510c4e 0x1ea42d2857f0f2a)))) (q (q (q (w 0x113c55046278f9e 0x12bc291850709ee 0x1f443dd85370a72 0xf1c28184bd09aa) (w 0x248c45887db0f9e 0x238c19186210c46 0x15fc3ca8a8f0c4e 0x169448087a90f9e)) (q (w 0xc04439452389ae 0xb341678a170642 0x14e429a83cd1082 0x1f6425d87d509e2) (w 0x1ea43a787d10af6 0x1aac34a861b09ae 0x1f5c3ed87cf0a46 0x1e5454784b48b4b))) (q (q (w 0x1ea43e787db0b4a 0x16962f884b58a46 0x1f3c2d28ad11545 0x1304291861b0f52) (w 0x12d626b84b50a06 0x136a26bc05d02a1 0x28da0d8c4f10362 0x6ca1a1c2030686)) (q (w 0x21c2291c5990bc6 0x2f343b345a58736 0x12d411e87a90492 0x189e22785a48be3) (w 0x6c42ba85e912f1 0x208441f89231162 0x186c30f86210c46 0x178c0d845e989e2)))))) (q (q (q (q (q (w 0xbfc35585991042 0x93c2f4831f1502 0x17a627882530492 0x1a54314c979095d) (w 0x6c434188211162 0xb3453f85990bc6 0x94c124824f0bd2 0x14cc31384ac8363)) (q (w 0x248c45883430aea 0x18843118821107e 0x1f443dd861b0c3e 0x22c4314434389e2) (w 0x1ac43598a7f1246 0xd0c18f8a8105fe 0x15ec1e381b1058e 0x1eec2f887d509e2))) (q (q (w 0x93c101874f0fa2 0x1d9c3e789710fb6 0x17a63d484b50492 0x12ec2f8c57b0fb1) (w 0x93c1e383428c4f 0x9243b389710fb6 0x189c3ea87a9096a 0xd0e3eb87cf0bd2)) (q (w 0x248c458897915f9 0xbfc35886b314fe 0x1eec1a1831f1502 0x1d9c4b8874f0fa2) (w 0x13c43d484b50492 0x189c3ea857b0fb6 0xd0e3eb87cf0bd2 0xd0c16383c70361)))) (q (q (q (w 0x17a431387d50af6 0x80c3a787d10f76 0x1f3c4b887db0fae 0x1ea425a82490ece) (w 0x6c461387948363 0x12d41248767047a 0x15fc0d8c7d70f52 0x10dc5e788ee8407)) (q (w 0x2d9c0f985770fb2 0x1d9c11e82030f2a 0x12d412a86d70492 0x16ba101c1b10f52) (w 0x80c25e8343838e 0x1b5c1248767047a 0x140c3d484b504aa 0x183415041b18362))) (q (q (w 0x12d607985948407 0xfaa2f4c2551695 0xa9a313c5590d76 0x17344f846298356) (w 0x19e61e388588c57 0x1f5a35dc5e30b31 0xf1c42a46d78afe 0x19c42ea86c48def)) (q (w 0x3bc25a4745895a 0x12d6056859481df 0x89a3a7c0510b39 0x159428641ef83de) (w 0x316c399450d8976 0x1dfe44082288ecf 0x115e197865d08ad 0x1976109821d0a39))))) (q (q (q (q (w 0x14323e8c1e91479 0xff42b1450d8a4e 0x2fb23e9c5710aea 0xb1c3864841836e) (w 0x1806300826c90d3 0x12ba438c24712d1 0x172407c485f90be 0x220411640f9800a)) (q (w 0x7403545c9827e 0xc94194842c803b 0x220611c803c80d7 0x8f402581ab044a) (w 0x6440458600914f 0xb0c12883228c03 0x2cc4fb8a30917b 0xc2630b830891c7))) (q (q (w 0x258230bc4671381 0x7e46194945868e 0x25c60d5887492d3 0xd0422283c313b1) (w 0xb14055897a8787 0x269612b823692f3 0x15c11649c783e6 0x27c602b872a93a7)) (q (w 0x27de4ad8b030ddd 0x26264ad89890de5 0x1ba250bc1ab1825 0x289620e8c5b0156) (w 0x28f612c81b70471 0x291e2bc857d1019 0x66a535cb8b0cc9 0xc8416782cd060e)))) (q (q (q (w 0x1802540c24910fe 0xcfc54a4a8f8506 0x247648e8800952b 0x1b8a54cc57d0fe1) (w 0xb1c3674a9b809e 0x26fc2e84aa18dca 0x2a8e28a8abc937f 0x1b4a55ec24913d5)) (q (w 0x15dc3fe4ad1809e 0x27bc4d789fc95c7 0x2bee1248b5c935f 0x2b661e38ad913dd) (w 0x2c0e4f788b310fd 0xa1410381cf0611 0x2ca63ef8494962b 0x26fa5a5c64b1499))) (q (q (w 0x12443184b8b8a42 0x15f43e34bc18926 0xc142d04bd38f7a 0x2f025f6c31f0c62) (w 0x20ac26e4c118b3e 0x6bc4f08b4889bb 0x186604786189057 0x278626584c70add)) (q (w 0xc8c0d582bd0571 0x2cc3c04c138456 0x11b430b4c338f9a 0x17544688a848c2f) (w 0x12aa542c6710cca 0x1f9a30bca850c2e 0x291e52387e50aee 0x1de2542c0430259))))))) (q (q (q (q (q (q (w 0xc5c5424c4181ee 0x313e04c80d8950b 0x31b604c83150255 0x279223dc31108f5) (w 0x9c460f49e585aa 0x10fc20d4c7185a6 0x181e30382a698e7 0xeda63ac5770e81)) (q (w 0x5f43644c778a1e 0x72425e4c7982ea 0x24de49b889698f7 0x31f648088d10111) (w 0x15d25f2c1af17c9 0x52a63fc2c7088e 0x2db20a5c0b500b2 0x1c92185c30f0616))) (q (q (w 0xb1c3f4486990d2 0x2ac41638c189903 0xc5c18a8b609907 0x1d443de88be990b) (w 0xb5c06f48bf8fbe 0x32264578710990f 0xd1621483450855 0x1c42645c15f0e21)) (q (w 0x15ec3c84c8d891a 0x324610981a8991f 0x324e5b0857f18a5 0x31643d1857f1019) (w 0x1f642bb87d6992b 0x201c612880e992f 0x1e7c61287a49933 0x123445d8b009937)))) (q (q (q (w 0x1e942bf880e9177 0x1cfc2bf872c9603 0x203c2be87e8993b 0x32862be87e2993f) (w 0x31dc1144ca3900e 0x19c433288dd1202 0x1de42bf878a98ef 0x329e02b872c994b)) (q (w 0x22ea654c57b0e81 0x22643964cab878e 0x7b4290887a9133 0x15e42c087a290f7) (w 0x5ac0b286f2995b 0x1e5c2bd87e6995f 0x5ec3744cb1995a 0x16043784cb382d6))) (q (q (w 0x15e43824cb58df2 0x112430b4cb78df2 0x57c37346178152 0x5bc3844cb982ca) (w 0x21720b7ccb90dd2 0x15c655485d878e 0x31d663a873e9957 0x1e9265cc7e10351)) (q (w 0x11543634cbb88aa 0x12ac25683c90dca 0x1b7636e81a8997b 0x1bc265fc4f10f65) (w 0x13c36c4cbb9976 0x3304125822a9983 0x3ec17b4cc38db2 0x20a61a38828998b))))) (q (q (q (q (w 0x20a2663c00d134d 0x15fc403482980ae 0x332e1a38cc98f3e 0x2d824c8c9910571) (w 0x10f2666ccb90b02 0x15c48144e389c6 0x15c1e3885e999f 0x334626784e490bf)) (q (w 0x1c9236bc6d70f29 0x10e2655c7e91956 0x30742b54bab9756 0x3ac3cb497792ee) (w 0x334e2f88794983b 0x2ce2451c8a30451 0x3045214cd58392 0x33661f38bb299af))) (q (q (w 0x206266dc04f0dc9 0x133c5494cdd8446 0x289614f8a249527 0x1a22642c3131909) (w 0x13242d24689898e 0x1436269850c8b4b 0x1182594c7bd1651 0x12ec2a9446193c2)) (q (w 0x57e0af88ba99bf 0xf6245dc3c9076d 0x2e441f68409066e 0x3140808bac87b3) (w 0x2ecc0088b10975b 0x1b6424686c89623 0x338e10c81a899c3 0x7f2672c4f115b5)))) (q (q (q (w 0xa3c3f74ce78426 0x1b8c2bc86d899d3 0x33b62bd86d099d7 0x15ec3784cef8dc6) (w 0x1bc2679c70519e3 0x1b6267ac7030afe 0x2d2267bc6d10b02 0x1ca43ca4cf98c8e)) (q (w 0x1b640b086f899f7 0xf2c5a44cfd8e6a 0x1ae03587ba99ff 0x34063eb844d0e05) (w 0xac247dc1b711f5 0x111c3cc4d038176 0x111c55f47958f2a 0x1e944298798957f))) (q (q (w 0x22c409f8c0090a7 0x300635a86b30baa 0x210253cc33f14f1 0xf9c23f4841833e) (w 0x1e7c2c087e29a0b 0x30642238c609a0f 0x32a43964d0991de 0x2d842bd8b5e9953)) (q (w 0x34362bd879e9a17 0x343e3cc857b0fe5 0x1d0c39b8ce50d95 0x34462bd87a499cb) (w 0x17c43ca4d139022 0x17c66878d13088e 0x340268ac7950f49 0x33ee67d8b010afe)))))) (q (q (q (q (q (w 0x1e6468bc57f0fe1 0x346e0b489ac9a33 0x1e6268ec33f146d 0xb445304d1f8afe) (w 0x32bc659872e9a43 0x5e60bc86d29a47 0x2bee1138afb0459 0x34963c8817b0de1)) (q (w 0x279a693cc3b0c45 0x31445b84d2980ba 0x15e43d54d2b85f6 0x164a697c7b71a5b) (w 0xbf44a84d318a42 0x7b417e895492a3 0x34d617d82f51a67 0x189a69bc34713e5))) (q (q (w 0x2b8c4004d3984ea 0x20d641a832095c7 0x120c1eb84871475 0x16043d54a3b890a) (w 0x2b1429c4d3b8f22 0x13c412483c71a7b 0x35062bd87b69a7f 0x1ed20bcc1790de5)) (q (w 0x10e40d84d438afe 0x1cba6a2c43f088e 0x2e543324c8b9916 0x352624689ee9a8f) (w 0x1eda1f1c3e30aad 0x1c126a5c7b50aee 0x1eaa6a6c7030aee 0x5ac3844c8d991a)))) (q (q (q (w 0x1202645cc8b02ea 0x5ac39e4d4f893e 0xa440974d518f66 0x355624f87249aa7) (w 0x1da6abc17f1819 0xe8c1c54d598096 0xd9c1b580dc9ab7 0x20242bb880686d7)) (q (w 0x357e2078a1e9abb 0x35860be817b0d8d 0x1b4a6a0cd410f21 0x358e63c871102e6) (w 0x359639d816b0f61 0x2dba6b3cd210dd1 0x35a611c823b03c2 0x1db46b5c1011129))) (q (q (w 0x35b606381c300be 0x9ea6b7c0170875 0x67c0ce82b7188a 0xade267850117ba) (w 0x36a1f1c56507c5 0xe944934bdd881a 0x9244604c45866e 0x334456b48c190fe)) (q (w 0x3346124853495af 0x1d9a6b8c23d0469 0x4045f94767944a 0x35ce00784ea944b) (w 0x17a26bac0b91a51 0x2c8c4094d779246 0x35e62f486e09647 0x2a326bdc5e90da1))))) (q (q (q (q (w 0x9543684d7d847a 0x37c14b809e9aff 0x26243bd4d8181b6 0x44006843a9b07) (w 0x59c0ae86c89b0b 0x1cd42be873e9b0f 0x362e6c288949b13 0x36363f8816b0f69)) (q (w 0x1eaa6c7c16b0f55 0x1b826c8c6d902fa 0x363c39a4d9382fa 0x36566c6873e9b1f) (w 0x365e39a815d0e2d 0x1c4437981590e5d 0x366e0b186e69b33 0x1c0a58fcb1f0f55))) (q (q (w 0x1b426cec7b502f6 0x34940be8d9f960a 0xb2c5874da18f22 0x190c0538826961f) (w 0x2ffe2668bfe8c87 0x1b6a6c9cd930fe1 0x35866b086fb02ee 0x1f726d1c0c302a5)) (q (w 0xf243a24da59b1e 0x362c08d8af48e8b 0x36145034af5818a 0x366e0ae8d9a940f) (w 0x26d26d1c05d1b45 0x41c6c54da7869a 0x362e2678a40820f 0x36743f84da9899a)))) (q (q (q (w 0x1c5c0ba87dc9b3b 0x57439b4dab8f56 0x322e64587ad0e32 0x4ea6d6c2db1219) (w 0x162c2c84daf9196 0xebc55984a49b63 0x1f726d9c5910976 0xcc453d4db58b02)) (q (w 0x188c45889ee94f7 0x1e0418182c7063e 0x16043f487ab0e2e 0x36d416d8487020e) (w 0x12c00f83b0820f 0x19c411e85d51112 0x1be44f784f115b2 0x31543a2802f19ee))) (q (q (w 0x1c5c3f187350606 0x41c2c087e90f56 0x36cc50f8409094a 0x36d46d682db090e) (w 0x134c13b8554820f 0x2bd454e81a7099a 0x24c43b5807e9113 0x368a093c0df024e)) (q (w 0xf437c8cf702fe 0x2b64581885504aa 0x1fa416383c709e2 0x341c69d858115ee) (w 0xb6c2438db115ea 0x36de0838db51b5a 0xc7c6dcc2cd0b31 0x28414382e101de)))))))) (q (q (q (q (q (q (q (w 0x12c451b833f0876 0x93c299852114aa 0x1894410892304a6 0x19c4332866b15b2) (w 0x1cd41e389ef09e2 0x1d443f487ab0fc6 0x121c2c087bd0fbe 0x41c6db8db10946)) (q (w 0x1a62077cdad1b6a 0x5d438b4107818e 0x3bc2c085338f56 0x22246b246999b6a) (w 0x92418e4889953a 0x226c09380da9b5b 0x2e40168da315ea 0x160458f8d911b1e))) (q (q (w 0xb6c6da86991112 0x1eb2077c0ef02ae 0x1b32093cd6102f2 0x5e625d834b161a) (w 0x1a6613b88a517e9 0xae2444c57d0ff9 0x2bd605f88a58386 0xc7c15e82c70f02)) (q (w 0x924338803d0c4a 0x5d4181895d0956 0x1fa43d587dd0e2e 0x121c53d84630b02) (w 0x103e077840f087e 0x21543f18bdf1219 0xf1c58f86f905a2 0x1eac3ee8a9d109e)))) (q (q (q (w 0x128c2c087e10fd2 0x3be07782db081e 0x1c22207c9f70645 0x36646cd86e902da) (w 0x2fd66b789a692bb 0x2dba6b0c1ed1145 0xf245254b6f84e6 0x3646031862c9497)) (q (w 0x2dbe17b8b6f05e9 0x269a6ccc04303f9 0x1cb26cdc1c9018e 0x1e443cc816b1b42) (w 0x368e07d892e9b43 0x13b26dbc3511125 0x2b626ddc351038e 0x5a45254dbd8492))) (q (q (w 0x2bbe07d8aee9497 0x2d9a6afc4091abd 0xe8c47e4dbf847a 0xb1c3614dc1875e) (w 0x102420a88228d87 0x10560b386c48813 0x370e0bd82c51605 0x113c229862517d9)) (q (w 0x214c338824f04a6 0xe3c27889ef15b2 0x1e4c3cd8749090e 0x1e6438781750f4a) (w 0x2fb60778db30f3e 0x24345f68d5f0949 0x1e943bc8791058e 0xa241844bed81de))))) (q (q (q (q (w 0x20fc18f8c9b9936 0x19a412782530c4a 0x13c44f78ad90ce2 0x121c6d8879f1b42) (w 0x1e64486879b0e92 0x1e943bc8791058e 0x2fb65f6810b01de 0x1f820bccbdf02f1)) (q (w 0x232c5fb48899112 0x36862be87b49197 0x371602682551235 0x1fc22e1c5c30c3d) (w 0x371e163857d1606 0x8f412a83430dc1 0x27bc33886250646 0x371c01e857d0fe2))) (q (q (w 0x1fc26e4c2c7090e 0x37363908dcb82ea 0x1b626e4cdc90afa 0xc8c11e82550686) (w 0x2c0c33887690c4a 0x1f741e38175095a 0x327c1638dc90e2e 0x36843d54769890e)) (q (w 0x16623b4c7691b93 0xc7c1278253060a 0x14c31284b50646 0x27bc143815f0ce2) (w 0x1c8439f80eb078e 0x2a642be87590ff6 0x322c6d08c9f058e 0x2be43c04bd397a6)))) (q (q (q (w 0x1ed23b4c76915f3 0x1b826e7c72102ea 0x215412a87031aea 0x371c1e38ad9007a) (w 0x1ed440384f1058e 0x2f4c54c857d101e 0x114c22788be97a7 0x20fc18f8575060a)) (q (w 0x19a412782530c4a 0xb1c4f78ad90ce2 0x1eac3f187dd09e2 0x22fe5e987170fd2) (w 0x36ac2be8dcf1531 0x2acc252838f117e 0x2be42438769097a 0x1da627886c2871f))) (q (q (w 0x33741e5804f0bf5 0x5c436548bf8da6 0x36141d84bd38e12 0x1b0a1d8c43b0016) (w 0x1fbc417861f035e 0x36ae1638b0310fe 0x1d0a4f3c0b913cd 0x12c66d89e71956)) (q (w 0x262433888dd0456 0x1fd46318b0313de 0x279e24382491b56 0x1e0c3c484f11b79) (w 0x279e4f3878f1957 0x1b6a6decdbf0645 0x5b40b886fb160a 0x13c456c4dbf8e32)))))) (q (q (q (q (q (w 0x279e24389e69b8f 0x5d463c8b050dcd 0x322c00d8dbf1b86 0x370401e848713ce) (w 0xe3c6d98d5f094a 0x30c1d849e797da 0x2bec254823d087e 0x1a0c46e88b1044e)) (q (w 0xf1c45f84db0d0a 0x1dec3d681af09e2 0x12c44f387b30f72 0x147428c803d03da) (w 0x357c25283a31b82 0x36cc5f684870b16 0x2a643ee438f871e 0x327c1638b028763))) (q (q (w 0x215438149e78762 0x215437c4a99900e 0xf1c54c857d0fc6 0x31e64c48c9f0762) (w 0x23d26afc4871b55 0x1d0c12489ef00ae 0x32aa6d5c7f518c6 0x3622655cdab1abe)) (q (w 0x1d0a6afc3b102d6 0x1caa6d5c7f502d6 0x236a6dfc78302d6 0x6bc12480570ed2) (w 0x9823b4c7ef0e6e 0x84c08d812500ee 0x36146c88b6f0476 0x27241b884fd06ea)))) (q (q (q (w 0xf246dc1c71b6e 0x222454e88db13ce 0x162c2c88313090e 0xe3c5f6859115f2) (w 0x369c63c48db8b16 0x128c46d8889153a 0x2a424e4caf9071e 0x2bbc17a81470aa2)) (q (w 0xf465580fb136e 0x272452a838b11fa 0xc4c251848711b6 0x51e2c5838f17da) (w 0x26dc2c585911abd 0xe3c0a38bed02ae 0x236e6d38d228b23 0x2a7447e803d0ed2))) (q (q (w 0x16446af8bff0716 0x55c4db8dab1b7e 0x2fb4251858b028e 0x5e46d04147871e) (w 0xe2c47e41798f56 0x29aa2c8c4a30b16 0x27bc27887698962 0xf40d7858b14aa)) (q (w 0x5e43d98da10b22 0x1eac5f684a3090e 0x2a743d6877b0f72 0x5e61c781470f62) (w 0x5e40ab89b711b5 0x51c3d887ad153a 0x51e1c78bed0946 0x1be20bcc3c71531))))) (q (q (q (q (w 0x14621c7c7030afa 0x2acc25283a3075e 0x27a46cd84bc8747 0xebe0a3890d0b0e) (w 0x35ec01e81ab0b5d 0x248c11e824909b6 0x19943358ad91042 0x5d43cf89ef09e2)) (q (w 0xe8c3cc8db30962 0x1e441d784870e1e 0x214a1d1c0ef0f4a 0x1bc469282d109e2) (w 0x1e7c0838da7087e 0x128c54e87991b62 0xebc0a384870746 0x3bc3d287910f3a))) (q (q (w 0xe8e2778aca81df 0x2fd2251c8250c21 0x6a2429c463018e 0x214c6388c1f05aa) (w 0x9d453d84a50672 0x3bc1d7847b0812 0x339439e4409828e 0x22345a38cdd1146)) (q (w 0x24007843f00ea 0xf44d38bf50ed6 0x4940638a2f03da 0x21f407180fb0236) (w 0xc4c2c88d9b142a 0xebc077847b0812 0x361c5e940ef828e 0xabc006823a8237)))) (q (q (q (w 0x51e0068ba0824b 0x1caa157c2370079 0x181a1d7cc5b0ece 0x23342164409835e) (w 0x1cf45ab8788894b 0x13409f45918faa 0x14dc10786888ecf 0x3458848538a72)) (q (w 0x2726694803c91b7 0x279e02682551159 0xf2535c8b3095d 0xc7c15e823d172e) (w 0x130253dc3210c22 0x308c0f087d111f6 0x71458d82bb10ca 0x2a66412813c9523))) (q (q (w 0x1a54256839b0a6d 0xee2577c3cd0cca 0xe841ea4bd380ae 0x2fd64848b5897db) (w 0x30c25ffca9d0261 0x1dfc09f4c3181fe 0x316e0e782268eff 0x100620080811281)) (q (w 0x170e43f85c3019d 0x21c01b81cf1631 0x4fc09e822b0452 0x250614285d511ba) (w 0x8a404380370b3d 0x17344288bf7027a 0x75c344408780ae 0x18de62d86368d13))))))) (q (q (q (q (q (q (w 0x189419189410641 0x33c040813a9283 0x237460940818146 0x19c42574b198c4a) (w 0x316e2778c7e9827 0x1c140be8b050dc5 0x1edc0b5874102f6 0x31e607a860098e3)) (q (w 0x1f62638cc710fe5 0x28463889c5087a 0x1a2c0e388089957 0x213c00f87d90032) (w 0x17544808cab0e0a 0x19c433280a1067e 0xf425789fb13e6 0x240c66783c70096))) (q (q (w 0x1d0453386e30fe6 0x353c1bc80e301fa 0x10fc638880112ea 0x32ae20383370666) (w 0x283434082d316bd 0x4ec51880a10f1a 0x199457e4ce59002 0x2176638885c9abf)) (q (w 0x339620e8ce508bd 0xd446bdcc151595 0x28467287d9087a 0x31c4071885d0276) (w 0x24242ec7f3087e 0xf1c42f80570142 0x7e40c2877508be 0x4bc09582f7008e)))) (q (q (q (w 0xcdc21f8c7110ba 0x164c29485210826 0x32c418987f3148e 0x117e20384111956) (w 0x4bc42ec181008d 0x117c3a080fb136e 0x291c18985930a52 0x104c2088cab1962)) (q (w 0x148452b4413866e 0xe7c2c9445f98e2 0x1dd4123845f073f 0x1fcc0c081f90dc6) (w 0x3ec4db82f505ee 0x7e44bf445f8f6e 0x117a672c03d1957 0xfb222fc43f0626))) (q (q (w 0x353c2b081fd1762 0x3ec209845f148e 0xbdc10c839e88bf 0x3ec22f830f05ea) (w 0x15ac2c9445f8826 0x36860d185291b0f 0xb440aa80b50e09 0x1edc40888570096)) (q (w 0x1fcc2ad8903078e 0x4aa6d8cc710b26 0x35ea42ec12f10ba 0x148428887f309ca) (w 0xde421f8c711b62 0x200419e837106ce 0x204469389669af7 0x200442787050fe6))))) (q (q (q (q (w 0x1edc1f68db1887e 0xe246a78d7b05fa 0x32c464a8b3501fa 0x117e2098c7108be) (w 0x24443c688d7169d 0xd1c2ea88d11012 0x12bc4f986710cca 0xdc466783c7007a)) (q (w 0x32541c4833d06ce 0x10fc63888011962 0x14541cf48d786f2 0x2f6a6bdc2f505ee) (w 0x2a9c1c54db387da 0x1d0420988d71b66 0x235e3f987d908be 0x32c464a83891b61))) (q (q (w 0x2b5a6d8c2fd0626 0x156c40485930a22 0x32541e3885710aa 0xe7a6e1c811087e) (w 0x15846bd82f5170e 0xb446e1838b01fe 0xcf442783670e0a 0x20443f984131002)) (q (w 0x31c446b87b71b62 0xb1c1e988569af7 0x307c0c2878d0dc6 0x15ac5fd82990262) (w 0x118c2c9839f0ab6 0x35ec19883a5074e 0x1fcc3db88111b62 0x235c209843f18e2)))) (q (q (q (w 0x2fee693887e91af 0x2004427870505a2 0xe7c17a4d7b887e 0x2af43f94db18a4e) (w 0x148402b89410d3e 0x1f243ff82f5073e 0x1edc1248c710eb6 0xc826e1c81f0eea)) (q (w 0x186c1158323162a 0x228c2e885cd0bee 0x2c561248057027a 0xf45798893097d) (w 0xcf41b38371162a 0x31c43ad87ff1002 0x291c6e180e305b6 0x370e330846286cf))) (q (q (w 0x149c28c84bf154e 0x291c1f783670662 0x42c22f87410626 0x1edc20988d7185a) (w 0x1fcc6bd881086cf 0x35ee18b8da088bf 0x7ec22f85270a39 0x202222fcc950eea)) (q (w 0xb441e388551b6e 0xdc438287f31022 0x3686400833d109e 0x164c2b5819f0a01) (w 0x212a6e8c5270662 0xecc0f481eb01b2 0x46408f812316be 0x71c2758dd1062a)))))) (q (q (q (q (q (w 0x36842938929097e 0x10bc3db8d7b08be 0x11fc49384830862 0x235c1b38cb1192a) (w 0x1c121b3cc710826 0x111c22a87d91aea 0xa2c1e68a348767 0x12bc25584f707fe)) (q (w 0x20fc45885750ae6 0x21fc2e1861f0c46 0x2dc521428b85a2 0xb443c687050306) (w 0x19c4312887f058e 0x204463883c7095e 0x2c1438244138eea 0x104e408841308aa))) (q (q (w 0x11fc1f089290679 0x1fca218c80111ce 0x21c4a8445f878e 0x14841c986310b26) (w 0xedc29c853706b2 0xfcc205845f17a6 0x15c4a0869f0c96 0x1f243ad824918e2)) (q (w 0x120c3f343598ffe 0x7b445180e308e6 0x31c4283880d0a3a 0x177a1c9c52106f2) (w 0x4f4287847305ce 0x23742ea80870452 0xe4c29b869f0d2a 0xedc638875b0f92)))) (q (q (q (w 0xfce1e389048727 0xc8455e82fd1a61 0x19c433586251246 0x143e1e38249095e) (w 0x170e2b1860304d9 0xae2301c58311e1 0x7e40db82b3024a 0x2d7c6118bbe91af)) (q (w 0xa646b449059002 0x234421449519046 0x208a521c6ab07ae 0xbc41ec4d3187ae) (w 0x21be43783b69b43 0x10a4698c55b1a61 0x28bc5d682b89ba3 0xb4c15a4bad8186))) (q (q (w 0x375625281409ba7 0x322607b80eb1911 0x262a6ebc22b0079 0x2ac3bd4dd99706) (w 0x27dc6c14ddb8de6 0x105e5bf84169b07 0x2c241bc80e30d79 0x38c09e4ddd88fe)) (q (w 0x29526efc4830baa 0x12b252ac5190742 0x58c4634de1890e 0x58c32148c7814e) (w 0x378e1248a8c8c87 0x10a26f2c1f91b79 0x26926f3c44d0152 0x10941dd49a583ea))))) (q (q (q (q (w 0x21ca212c6490282 0xa1418381cf007e 0xc8411580670a6e 0x23742dc869510fe) (w 0x5c432589010c4a 0xc8c1428872807f 0x20ec09e45b98422 0xc8c29884ae9077)) (q (w 0x20fc30d86650aea 0x25026f4c5cf0b9a 0x68c12d4deb80ae 0x2b1429b425b833e) (w 0x12c4554ac5878e 0x22ae0f989c71b7a 0x92443f80570081 0x296652c84ea8083))) (q (q (w 0x2bfc11d81e50096 0xf4c2564ded8376 0x188c4588d489bdf 0x149c1c488fc9a93) (w 0x37ce4588dee9be3 0x626fac96904c1 0x11e42ab4df7803e 0x37e60cf827316de)) (q (w 0x2f026fdcc2b0279 0x7f41794dfd8b62 0x380651b87b29bff 0x380e22084450c61) (w 0x25ae3c7896b0f11 0x109c1fc853f0ac5 0xf043184e058d4e 0x4c43a43c5878a)))) (q (q (q (w 0x38262bb878a9c0f 0xcb41ed80a50d59 0x24044688c7d084e 0x12bc33285810afe) (w 0x1c45ff40a5868e 0x9446dc4071805a 0x936190831f049a 0x19c25785b50cd5)) (q (w 0x2ffe081848087b7 0x29b26dcc1e100c5 0x209c18f4e0b87ae 0x38360098524904f) (w 0x1e426cbcd970f55 0x1dea707c7a5058e 0x5743924e118166 0xb1c43f4e138f72))) (q (q (w 0x38563c687b71022 0x89a657ccaf0f59 0xfd41ef4e178492 0x21da70cc42b085a) (w 0x189446e832105be 0x38761f089ca9c37 0x228e45182e112a9 0xb7c1738a990641)) (q (w 0x1fa451c0571146 0x228a015c02b0092 0x21bc29b48a38492 0xe861d08ac090df) (w 0xcf44d98db31929 0x10a2560c8010932 0x2b041f449d793ae 0x2b061ca880887d3))))))))) (q (q (q (q (q (q (q (q (w 0x36ce19f83470096 0x387e3ba88df1206 0x1edc4088359088e 0xde41eb8c71078e) (w 0x164c5c3856086b3 0x298c1ac8c950626 0x2a743f9840b066e 0x1f641f483f11002)) (q (w 0x20243e889ce86b3 0x298428982790142 0x1fcc40882d10516 0x2fac5af82f705ea) (w 0x2743db85290e0a 0x1f2420d85930136 0xc4c40f87750ffe 0x61430b87048837))) (q (q (w 0x7dc42e80470e82 0x4ac09782f70fe6 0xcdc20d84190626 0x106c6d8833c8837) (w 0x1f9c6588a470626 0x2a741b38c710902 0x86442e441b9002 0x185e18985610b26)) (q (w 0x1f462c9852910b9 0x387a4e7cdb30ee9 0x117c3db85f10a1e 0xf5c6388617192a) (w 0xde419b87f3081a 0xfc41ac8741166a 0x1f6420d83e90816 0x30b21acc801153a)))) (q (q (q (w 0x2844e043e9893e 0x7243ec85f10eda 0x27021f8cc7110c2 0x106e3ec85f10166) (w 0x2c3411d88a30ee9 0x1e3420d8d8506a2 0x147c3db84bf07e2 0x120c07187a318e2)) (q (w 0x3254658847f07ae 0x2a7620d878c8c2f 0x2cd43a083670c2d 0x2a7230bccb1093e) (w 0x127c1b38c7107e2 0x2f821f8c0e31962 0x106c4e0878d0142 0xfc425f8a330be2))) (q (q (w 0x1d046388c950fb2 0xf5c24180e3166a 0xfc6658849f08fe 0x360c11e84551141) (w 0x204460a82390e0a 0x36140838da7161a 0xd344048801051e 0x24a421885190a42)) (q (w 0x35ec0fd8367097e 0x127c23f83f107c2 0x106e64a86171962 0x13bc11e845f1519) (w 0x364405e87b71b06 0x106c31688611b6e 0xfc41f08d7b03f6 0x31c464a847f0c2e))))) (q (q (q (q (w 0xfc6658849f06ce 0x127c1b3847d143d 0x215456087748837 0x360c3f988111146) (w 0x1c1422f87410f6e 0x41c21d89b50186 0x353c4f1834d1b0a 0x1e8c63888010836)) (q (w 0xfc41c4849f06ce 0xfb21b3ccb1192a 0x353c1b383590666 0x273c4f943599962) (w 0x1fcc2f886bd1146 0x1e8c638845f0f6e 0x1d043ec8c9506f2 0xd9c1ac80e301fa))) (q (q (w 0x1d21acccb107e2 0xb4442b436784b2 0xf21f8ccf31976 0x274639441b962a) (w 0x1e4468588590ad2 0x22c4677803d04b2 0x21bc34e804d00ae 0x25d41bc83c70a6e)) (q (w 0x8f43ce8cb1093e 0x27664a85290a42 0x31740c2801f01b5 0x295c4e08cef0142) (w 0x334c2f8879102d6 0xf5c20383e1081a 0x38c07e8ca9013a 0x276290823d1962)))) (q (q (q (w 0x4bc0958073008d 0x14a404e8d4f081a 0x15ec658849f192a 0x1e7a039c33706b2) (w 0x13c401e833f1126 0x333c04ec9f309de 0x32a42f8816b147e 0x3f41bc83c7143e)) (q (w 0x10443c8848112ea 0x164c689855b0816 0x1e74658849f00e6 0x1ce68783590af6) (w 0x67c25f85011b6d 0x14742b581fb1252 0x149c1c48593124e 0x1e7424f8d7b067a))) (q (q (w 0x28fc58a809c8863 0x287c65485f102d6 0x38c07e8379078e 0x10443c8848112ea) (w 0x344c687855b0816 0x32c424f810b0b26 0x2763a4879b0f3a 0x1e6c28a8b670835)) (q (w 0x28ca20dc0e30e92 0x1db40e181c9097e 0x270405080b30ef2 0xf5c1f08cd30be2) (w 0x32a40b5841b08fe 0x325408580e301fa 0xaba2b4cd0f1962 0x55c0368ca9199e)))))) (q (q (q (q (q (w 0x4bc09587d1008e 0x10341bc85150be2 0x15a46a7848307c2 0x14a42c28d0f0f22) (w 0x10c419b8073013a 0x15ec658849f192a 0x9406d406d86b2 0x29b44e08cf30142)) (q (w 0x334c2f88d0f02d6 0x32c41eb840707c2 0xf546ac890280e7 0xcdc3288cef0042) (w 0x287c2f8409d82d6 0x25d41bc809d087e 0x1cc6878cb10f3a 0x47c08c81231952))) (q (q (w 0x321445780e301fa 0x92429c40739962 0x8d4358803d1246 0x1de427781e518fe) (w 0x21ac44584eb0a2e 0xcfc1a3879f0382 0x9ec68783c711be 0xf841bc8cd30be2)) (q (w 0x1cc6a7848307ae 0x32c424f8c951a26 0x321445783150f3a 0x1ce1ac857b00da) (w 0x7ac0f480bd01b1 0x190c1a884eb19e6 0x6e44948779097e 0x32a413d81fb16a2)))) (q (q (q (w 0x47c08c89270a3a 0x26cc1c480e301fa 0x3214039833d0a4e 0xbf418a8317115e) (w 0x32c424f8c9500da 0x1b61ac857b0f3a 0x10f40fd847d0a39 0x190c3bc80c716a2)) (q (w 0x32c46d3834d19e6 0x38c198879d192a 0x33bc025836680e7 0x2c545338903007a) (w 0x5ac3a4879b0be2 0x1cc49383791a1e 0xa407183331962 0x464091827b1952))) (q (q (w 0xccc6bd810b01fa 0x32c424f8c9500da 0x3214457831505fa 0x2162014c3590af6) (w 0x33cc65d89671166 0x369c1f640739a26 0x27619983310f3a 0xf1c6928a6b12cd)) (q (w 0x33cc6878d131976 0x22bc0148d4f013a 0xd642bd8cb105fa 0x3f442e402980da) (w 0x48e1e383f08233 0x4bc0958047030a 0x464654816b1a26 0xf1c42b40479962))))) (q (q (q (q (w 0x344c04e8122825f 0x9ee1f88d128247 0x3642f880a113f5 0x8c13d81851b4e) (w 0xde41e38a6719de 0x11c071812308fe 0xa7408c8ca902d6 0x156c3c8856b0532)) (q (w 0x1e7401485931a1e 0x35ec19883590af6 0x127c64a806d0666 0x11e2c280299962) (w 0x2b1208cc09d1a9d 0x249c2f8841b047a 0x1e440b581191b4e 0xcc43ce810b1a1e))) (q (q (w 0x32c424f806d0666 0x15ec64a80290a42 0xe5c24a411986b2 0x32ec0178073128e) (w 0x15ec3c9879b195a 0xb4418f861f107e 0x1ce67981631a26 0xc24312824f0645)) (q (w 0x12bc27c855f0ce2 0x1e6c1e38acb04f6 0x33cc68982d10e92 0x5ac039857b1976) (w 0x42c08c8d0f0f22 0xa4290806d06a6 0x1e7a014c3590af6 0xd34025803d072a)))) (q (q (q (w 0xfb4481850f10aa 0xb4465d817b078e 0x344c687879119e6 0x1b4199849f013a) (w 0xde407e8d4f008e 0x32540148ca9166a 0xa61ac857b1962 0x13c0a8818119d5)) (q (w 0x1a7c46e82290096 0xf459a8249157a 0xbdc0f6881f0a2a 0x11e29080fb0626) (w 0x352c697851507d1 0x2cd40238a4680db 0xc4c17b806d1546 0x164a023c02901f6))) (q (q (w 0x127c5ed839f0816 0x106442e406d8626 0x1ce1cf8593066e 0x103c31188b11979) (w 0x19c44f7409d890e 0x3040aa804b1632 0x5fc6978819013a 0x121c5f981570302)) (q (w 0x207c0fb803d00e6 0xbd4023806d148e 0xa418980fb05ee 0x2d7c2bc8cb8808f) (w 0x27652684ac80e7 0x19c208cc1ed116d 0x15c12489ef1282 0x4f42398b588247))))))) (q (q (q (q (q (q (w 0x19c433285d51202 0x2d4a13dc05713de 0xde45e44315858a 0xe4a1acc53706a7) (w 0x1d6c02b89410c96 0xd9e63887ff0f92 0xe4e6588c27148d 0x1c8c18988d71315)) (q (w 0x96437183d302be 0x1fcc3f38b5f170a 0xfc66588a4703f2 0xbcc203ca21073d) (w 0xfc4188821d0cba 0x32c452381f90726 0x8f4163883a8727 0x309c408878d01c6))) (q (q (w 0x68c186890505ee 0x291c0fc8393033e 0xe4e3f9816b1962 0xfc616389bb112d) (w 0xbcc408878d04c6 0x5ac0d1830d120a 0x8dc11e8cab0fe6 0x12c43a81ab03f2)) (q (w 0x10666588a470726 0x6a45cc8c2f1719 0xe4c0258cab0832 0x32c452381f91002) (w 0x12fc02f89128727 0x10660fc8b99171a 0x32c4523805f1955 0x32c420c80728837)))) (q (q (q (w 0x30544504419948e 0xb1c1d98969038e 0x1e3411e82610a42 0x241461385931022) (w 0x10640d1830d0536 0x7e41c987410836 0xa6e3f98a471962 0x12343718df30c45)) (q (w 0x1c8c638841310fe 0xbdc3c680fb058e 0xf43f987e7120a 0xc340d1819f0536) (w 0x8a21c9ccb11022 0xf4c44888511536 0x104c1d9c6e302fa 0x1fcc408839303da))) (q (q (w 0x1d0414d803d0492 0xa6c20987f28727 0x9243f988110766 0x7b43a0829b007a) (w 0x14e466a8c148767 0xbf415e898b078e 0x189449183210646 0x9243f986710cd6)) (q (w 0x32c43a0829b007a 0x33121c9c3930766 0x117c25644198626 0x1c8c24681750726) (w 0x32c43a083b30832 0x1c121c9c7f30fce 0xc8c70a82d1141a 0x26a21d9c8110c4a))))) (q (q (q (q (w 0xecc1918e151846 0xd9a1d9c8010c4a 0xe4c14d803d0492 0x34ba14dcd2f08be) (w 0x8f4613803d0492 0xeca1c9ca471962 0x224433888511682 0x121c3f9845f095a)) (q (w 0xa6c613803d0726 0x291c65881f703da 0x14721c9cd2f1022 0x291c14d858b1ab6) (w 0x9ec5ec43938726 0xece6ad88fc84f7 0xf412e841304f5 0xe4c2c58d2f0766))) (q (q (w 0x1fcc3f38a471962 0x976638829b090e 0x5c439a84190e2d 0x2c146d2427b82ce) (w 0x9742bc827b0db2 0x34bc6588a4703f2 0x2bfc25f8af28537 0xeda1c9c1f904b2)) (q (w 0x37d21acc3cb06b2 0x12fc6138ded0462 0xde447e851f0a52 0xf1c448890116b2) (w 0x291c14d8d2f03f2 0x15e43f487dd1962 0x1ca1d9c04b04ba 0x106e658830d0622)))) (q (q (q (w 0xfc43c081251149 0x106c17982630552 0xecc65588750356 0x291c14d8d2f03f2) (w 0x9742bc87e91962 0xece11e8c268537 0xa6e5238cb10536 0x10c665883b3148d)) (q (w 0x248c30d890106b1 0x32ac02584310c42 0x32c452383930db2 0x235a1acc25d0af2) (w 0xbf44c581f9170a 0x1b640bb83590642 0x9742bc819f0726 0x32dc6588a4703f2))) (q (q (w 0x1e021acc4310536 0x2bcc18a84bf1522 0x25a40068bd919fa 0x1f84025823100be) (w 0x309c218829b196e 0x32c4523825d0af2 0x71425f8b988727 0x5b419145159846)) (q (w 0x181420c861b0e2e 0xb1446382a10e6a 0x21d40d585150f02 0x106c17982630726) (w 0x9742bc87e106b2 0x32dc6588a4703f2 0xa6e69784310536 0x101a1acc28d04f1)))))) (q (q (q (q (q (w 0x7dc294851d1ab6 0xa34523841b00e6 0x13c454643939962 0x13ac0bb83cb0fc6) (w 0x15e402c80110db2 0xf4697824904ba 0x9742bc87e90536 0xe4c0f482d5196e)) (q (w 0xe4e1ac800f057a 0x6d40f8820917ad 0xdc2ce85e70bde 0x1734428813d0452) (w 0x246c30d869f0146 0x92443f88c11632 0x1ef428181cb0fd2 0x58c14f82bd0ea2))) (q (q (w 0xb6c5238cb705b2 0xa6c01e825d0af2 0x32c41468d2f0096 0xe4c5ec83590556) (w 0x363c54c887e8147 0x7dc17b80e30fba 0x28c16a841b00e6 0xa341ac839317b2)) (q (w 0x15e45238cb1057a 0x12c14d803d04ba 0x28e61f80739a5e 0x61436c8d1b0fb9) (w 0xaac08282f68557 0x19c406c80dd087e 0x32c418a8941196e 0x12c3a887bd0fbe)))) (q (q (q (w 0x9742bc878100e6 0x9e4148863d17b2 0x924003800d0146 0x41614d803d1a5e) (w 0x55c0b180d9196d 0x1f746c781048557 0x20b2082c25d0af2 0x3643e68cb70156)) (q (w 0x5240038b1104f6 0xbdc14881451292 0x32c4082863d04f2 0x98c697829b007a) (w 0x15e4051878100e6 0xe742dc410584ba 0x1a5403388bd0a6e 0x17e442885b70c36))) (q (q (w 0x286c4aa82290796 0x16400686d919ba 0xf43a887df0a06 0x1e04697804b0536) (w 0x7b412e85790146 0x32c408282f1148e 0x186c640887e80cf 0xaac124822910a2)) (q (w 0x9e4148800d000e 0x4140f6806717b2 0x15e403980a30f02 0x12c14d803d04ba) (w 0x15e46d240679a5e 0x38c6b0407384ba 0x32c4051cd3505e6 0x9245ec80670096))))) (q (q (q (q (w 0x1cc14d803d1a5e 0x5161e08386820b 0x173409e80e31a69 0x41417e86110c36) (w 0xf4658824900e6 0x19c697804b0536 0x128c09e407397b2 0x34d405180e305fa)) (q (w 0x320469740a38492 0x742082c25d0af2 0x12b4257835b1bfa 0x22c411583b900d2) (w 0x188c42889010b6a 0x1a61e4861b0c42 0x4140e8c2b10f01 0x1f740348323057a))) (q (q (w 0x3c06487bd0fbe 0x91c69a80fb0e2e 0xf405a80590db2 0x34bc033804b0536) (w 0x9742bc8cb100e6 0x5c407d8716820b 0x16436c81051436 0x34bc12e8579016a)) (q (w 0x1f72082ccb100e6 0xc4c360427b963e 0xaf416281d08557 0x8a4428861b0646) (w 0x5240f6800f048e 0x12c17a82f31292 0xedc59285368293 0x240449183cb03a3)))) (q (q (q (w 0x186c310894905de 0xbf412486111a6a 0x41465b827b0292 0x12c697806700e6) (w 0x9742bc8a471962 0x291a033c29b007a 0xf1c3ee407383a2 0x24044918073020b)) (q (w 0xbf4190861b0c42 0x15e4697827b05de 0x620a4ccb104ba 0x841d0833f0286) (w 0xde4660838b076a 0x19c29b85210a3a 0x248c30d89010292 0xf412483210c42))) (q (q (w 0x9ec17e8a470536 0x106c0e082ef1a5e 0x86658825d0af2 0x41612e85790209) (w 0x146c52340218042 0xbbc01084bf0b1a 0x16c400e40219962 0xd842d28bc10422)) (q (w 0x12b41fd85370a72 0x16d445883d3095e 0xc8431086231246 0x1f7458281570db2) (w 0x8406480b502a6 0x1f7c52385030492 0x19c14d803d0f7a 0x15e4189871705fa)))))))) (q (q (q (q (q (q (w 0x72c6588d2f04ba 0x2d40aa401d8836 0x15044d087e88043 0x1f343c08979058a) (w 0x15e40aa80c30182 0x924190861f107e 0x740108cb704f6 0xa6c01e825d0af2)) (q (w 0x7669782fd00ce 0x304a0a1c53f0851 0x13c0a4c3c91632 0x34bc3ee8157048e) (w 0x1b6401e80b502a6 0x15e414d8067160a 0x1a449541d184ba 0x1f345d68cc1057a))) (q (q (w 0x1f7c0e887e9088e 0x3ec38b80c90f7a 0x91c3ee81570042 0xf405a81531a5e) (w 0x32c40338b050db2 0x74612e85790536 0x2c223843b0f99 0xc5621f80dd0fd2)) (q (w 0x18941acc8710fd1 0xa4418a89ad0ce2 0x7443c082791bb2 0x34bc3ee815705e6) (w 0x1b6401e80b502a6 0x32c4033801d160a 0x74612e85790536 0x186c4288cc10451)))) (q (q (q (w 0x1b641238359062b 0x2d40a98d2f02ae 0x7440f68b05007a 0x9742bc829b00ce) (w 0xb541698cb886b3 0xd643c082b506b7 0x2d40e881f705e2 0x19c12e85790042)) (q (w 0x28b20e8ccb1148e 0x1f846588a4703ee 0xac21acc25d0af2 0xbc40aa42b1837a) (w 0x19c06083590562 0x67434042b19962 0x9742bc80c10fc2 0x72460d43599962))) (q (q (w 0xd6465c85291672 0x15e415882f304de 0x32c4523801d04ba 0x188c5d28c3a803b) (w 0x34bc52d87dd0563 0x9742bc815302ae 0x32dc033829b007a 0x151c357406783a2)) (q (w 0x19c3c043598a82 0x19e12e8579003a 0x29121c9c15702a5 0x20b430d854711a2) (w 0xa6c01e8d2f14b6 0x743c081d1196e 0x19c06187cd0142 0x15e43ee825d0af2))))) (q (q (q (q (w 0x15e413d401d84ba 0x74033c1d104ba 0x744158887e803b 0x746978067057a) (w 0x9742bc829b007a 0x7612e85790fba 0x2504325869f00e5 0x1ef43ef8057078e)) (q (w 0xf412e85790ea2 0x34bc00e8bd90536 0x1ce5fb803c80cf 0x369400e8bd90536) (w 0x74152860b0b4e 0xb1c14d803d035e 0x9742bc87811a5e 0x10ec21f8a6083a3))) (q (q (w 0x7440508c331b4a 0xa6c01e87e9058e 0x1e04697801d17b2 0x15ca0e8c25d0af2) (w 0x9ee52884470a82 0x82427581ab1c2d 0xfec22985a509de 0x12b442c85370a72)) (q (w 0x214449188b1020a 0x21fc30d86210c46 0x1f743f48d8f058e 0x9742bc87bd0a06) (w 0x924523801d17b2 0x41614d803d1a5e 0xf2158c34110a5 0x745ec829b00ae)))) (q (q (q (w 0x1f8c0828780873b 0x41612e857903a2 0x186c48083c717a5 0x1fa46c782c70646) (w 0x1e0400e8bd90fba 0x15e41248105067e 0xa6c01e8d2f04ba 0x74634f8538820b)) (q (w 0x1f7c4a086710cf1 0x9245ec87510f7a 0x363c14d803d1a5e 0x1f743f48447003a) (w 0xf402b825d0af2 0xf0600e8bd90536 0xc8c31188b10cf1 0x1fa45ec82d108aa))) (q (q (w 0xa6c01e8d2f0492 0x15e400e87dd1b1e 0xbac2c9440784ba 0x48c0338521090e) (w 0x9bc34f8977157a 0x2fc1ce80a31282 0xf043e68407196e 0x4143ee82491b1e)) (q (w 0xf400e8bd91a5e 0x1f7c3de87510536 0x76658825d0af2 0x4f4033c3791411) (w 0x19c42e68b5913de 0xf1c58c88910c96 0x164a082c24900ae 0x283461183110a52)))))) (q (q (q (q (q (w 0x126c6d388e684bb 0x640e484be8537 0x2fc427842f1252 0xcf425f8928873b) (w 0xf841ce81070c5a 0x2fc082439d817e 0x2d9a1e0c01d0362 0x25f42c9821d19c6)) (q (w 0xb5416989770352 0x972203c0bf114a 0xe7400482bb098a 0xf1c2bd80910f22) (w 0x746a587b716ba 0x6c4203803d017e 0x68c1698680873b 0x7dc18882f28833))) (q (q (w 0x10644bb81a904ba 0xf0463a8ca9141a 0xa6c203803d073a 0xe760d880bf003a) (w 0x4141e0c1f90079 0x1ec439d851b1a16 0x6840d284d115c6 0x101e00e81a7099a)) (q (w 0x6c405f825d0ce5 0x13c46be8b6884bb 0xaf416a8d5d0352 0x41401e88a5180e) (w 0x9742608d4b078e 0x6c414d80bf12ee 0x9bc15a4419803a 0x97463a441b85a6)))) (q (q (q (w 0xa6c20d89770832 0x2fc203839d003a 0x1dbc25f425d8362 0x14a42c982150a36) (w 0x6c405f89771a16 0x30fc16a82d3192a 0x101c14d839d04ba 0x9760d8801d017e)) (q (w 0xa6e24d85270b25 0x147417780290205 0x149c4d983890536 0x213c6c2429b803a) (w 0x35ca14dc9770536 0x140423f84bf085e 0x116c24d83891252 0xa6c0cf8d85109e))) (q (q (w 0x377c338429b803a 0x240c257849b06f2 0xe761e3843f109e 0x12c14d8c751b0a) (w 0x25bc01e429b803a 0x1e2a203c23d0492 0xb1c51b878d0966 0x13c44488a8d1042)) (q (w 0x8f412488808833 0x5c6ae84190837 0xf1c21d833f0c5a 0xb1c704878c8833) (w 0x36ec6ae84f10aea 0x15c334803d107e 0x106421f839d095e 0x13046a58c75078e))))) (w 0x1cec29b003a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1787965338231652362),(13,12215115830),(14,1982682),(16,87421510426766),(20,16241868957),(21,4219246330294658387534535309074577),(23,4464548965583463874585),(25,747805852612901954708832616486),(30,1425454),(31,455995985973440741594506320497503442706446),(32,2398328957002716545055),(35,133051578556513),(49,11812593815),(51,120402764980251),(52,436939176443989452683625968299425346494478),(53,188030850195478),(54,8929287101596556484765),(56,4624854908588223342843527471177865),(57,1288125153087315990),(64,708186330525489717430808944659),(67,1022662087549966119252370128927),(68,465561775529117575924051373723523234676770),(72,64987511112390551940628494),(73,1058448728716075162),(78,106397794988027802357596174),(81,56523849400633970967961614),(82,18943588268311194510422005431646044192),(102,15089733922307694649371),(106,1094503917571096746),(118,711654509138894875),(119,133605495619799),(124,222849156487367541195838472202),(130,4442300834593277056524394011295775),(131,118761685852343),(140,6309146801864008130574),(141,711654512695713825),(144,121508115734677),(145,2028481148540517520282072822054943),(146,824257149844930711),(147,10201727009),(151,4464634536726706454560),(161,12618099930801560543254),(162,12175328519692265021450),(163,100617059385495),(164,30409133005207464730926401968905789454),(165,720663361889706129),(175,3579078221848289452046),(183,711654513232846881),(188,579425457228541002073577553952),(205,14905419600110310195234),(216,1753174),(217,1324114368627277863),(218,1324114369164148775),(232,237501491576880),(236,117269494144196338226946082),(239,128104850071694),(241,62870562861605474578579596),(247,11142099159290017587238),(248,10994736881380184383498),(257,1950089428668399654),(262,123616354638624696635285538),(287,8670992143371077992590),(294,7870367244415686452791706793541649),(301,12148154542),(302,599218293200231666898088673312),(303,31435871654542306642878486),(307,11437247068317056942099),(308,11437499272096421175318),(310,11289920815357093109778),(317,7626953570371634246551086041587743),(323,29319845686869884500394006),(325,164715609117155298699053889915028322328598),(327,843872),(329,8966135553749580988598),(333,4908907689727211040547415127760928),(340,12416606375),(341,102816283877533),(343,96768432914478),(344,500915584596579397276623123355137135149090),(347,599233407466489758337000063126),(388,247606446115881701997610811420),(389,6973711525362110013470),(394,97024340453057956220887082),(407,14499591248083033849922),(417,127005405601937),(418,56826586155609843855182518111602655242),(420,454634856546371332106716069926179239952450),(425,1058448728514207819),(428,4464630027627306311705),(429,8043613682685285965914),(433,222109201236019),(435,599229474140420830169101885471),(436,1094502817254269129),(437,7416487435122425118868),(450,14352048815742275305490),(451,12175328519691929477130),(455,128657491427352),(457,87421241901089),(458,8671010157771131052174),(462,329432215723266900283257279254778893574176),(463,8929287102147990094003),(464,7564079388915934544008),(465,1049398093315506208),(468,8412701700842472407194),(471,963870386419859479),(472,15705260128),(473,129205167054897),(480,129205167022126),(481,436896997509955606),(482,1837523629186359362),(492,1089999767382704282),(493,240186966941090537341242687500),(495,12470512453668838203410),(497,133605092925618),(500,120410080764061),(504,36572404367797585294180384),(505,436897547064442894),(512,2028471240184721324206693776793610),(514,102816485294234),(515,109410936954929),(516,31131869222130632009891854),(519,11806735945873540644896),(521,73146432269774778989813825),(522,1288065229636452369),(523,69521130230665477202558990),(525,91268995096625),(530,1062238995113066030127984623630),(538,73148646153823890047664332),(539,133605830910133),(552,1058472916629209118),(555,2434136767347830231678982132613144),(559,16241279057),(560,7626485626920758319577906935300162),(572,121510397894811),(573,1094503914618151085),(586,247616118703174372530829410332),(588,1026942225773822109),(594,1292580927314640918),(602,117570471175457090184601610),(603,1040455770481934478),(604,194621209395299),(606,15705358563),(607,16242229475),(608,16242262243),(610,16443400371),(619,788217906391629969),(622,31435871654537908059422734),(625,8523418197380820164758),(633,1400676665629884454),(637,13282196222757367775272),(639,15638249672),(640,15638003880),(642,123617129618052973334986786),(646,9039999101135031689382),(647,73752592000782358588809248),(657,252569993078376515249381892130),(658,1094477526137757862),(662,130307833036972),(663,11437508310082001494038),(665,981870487184031777),(673,93696068076206599713513494),(688,120409073991837),(689,1675403390463148084),(693,134706416484532),(694,911230258850714928678986711072),(705,1751962934324183098),(712,4665484102188652763256395961466894),(714,1751936541212688394),(715,36573843362457421347078166),(716,14315123789751604543522),(717,2312442300355490579888528234397714),(718,1823994135250616330),(719,1842008533760098314),(720,15089887040847405711394),(721,1508763056686546982),(722,32947139713123221101887532),(723,3514655),(724,3547451),(725,750248187656341085507639566350),(726,931039112868091513011654033446),(727,96768768655505),(729,1044962120431952041),(733,14499591230488700059682),(734,3318037),(735,3350805),(737,35365286459710967164330002),(738,3514649),(739,3547417),(740,14206428078128464511811598),(741,3416349),(742,3383583),(745,86867861430287),(746,3547423),(747,14647165183078376472610),(748,14794739135668052885538),(749,1783488131715776570),(750,1801502530225258554),(751,1837531327244222522),(752,133606032556210),(753,3186983),(756,202317119365137),(757,3186987),(760,133055269781593),(761,10551974489564368805902),(763,3481903),(765,3837283081693209870350),(766,3186995),(768,34456821090472030252523530),(769,2312457168331085211591417321242682),(770,3383607),(771,16624574905800796888285198),(774,3547447),(775,3383611),(776,1441187618913378336),(777,1062978719374221482),(778,13872496542762075086873),(780,4316911943906366947368),(786,3547457),(787,1094498968896454834),(788,1396207697397170198),(789,157786428899360),(790,127008090284182),(791,14942313105852063088706),(792,15052993570294320398402),(793,3252579),(795,411078048925822023393198867443441444667426),(796,55497419007053436558229601451265015874),(798,133053592027315),(800,3285347),(801,2398346975798534291481),(803,3481935),(804,3514703),(806,3318099),(808,436897544447148049),(809,29319845722928921377816598),(810,3449175),(812,129207784399021),(814,129206173704365),(816,127008023134361),(817,3579060201952221806617),(819,1967611635298214628990811881299983),(822,1058466873409683661),(823,122408203798455938494070850),(826,11806208973589243494429),(827,8043627195683594027164),(830,1089973926376063130),(831,2941263),(832,8412557571909225906326),(836,297137347494716231541116469282),(837,1504258906900848714),(839,127005875183673),(840,1441253589946695712),(841,1053945129088696474),(844,534846318737317434148089176200),(845,176478864670768),(850,1771099121151472033814),(852,3984857043629607616544),(854,100957481266341228285886534),(855,4464634531228745654297),(859,188571210792974),(860,86441553801710807428620317),(861,10884029392041627942946),(862,2951812335760220307470),(863,2730433392477196206094),(865,1042418959786412277015595376678),(866,1288047087694594065),(870,127008761258150),(875,128657223270486),(878,810742502202146832),(886,127008090284191),(891,4464575989929402957849),(916,837753099548024890),(930,3579082699059637731345),(935,122406174417886809864421391),(944,87971601793039),(947,1288047087694561297),(948,1589895470011703334),(949,101716705263788),(950,1089973376687325334),(952,1089998115900416159),(953,1441253589946597408),(955,100953275899622720009322576),(959,14508844018487257410486286),(970,963872582959571002),(1001,113652751966364216383176756),(1020,1035926881885814886),(1033,1094495120471548102),(1034,1639370194860736556),(1035,11677343761),(1036,11678122033),(1037,183624952004678),(1038,125359158403281),(1039,1058449279075868826),(1040,3383655),(1041,1099011913835569335),(1042,2629919),(1043,19647258430245742634549270),(1044,31133086873872682381991961),(1045,31133049948863736691679246),(1046,19647073935791654179119126),(1047,15435898976),(1048,126454038577241),(1049,8486186887577254764633),(1050,19647258394225192691089440),(1051,1950094376537817120),(1052,2941215),(1053,19647110820264355939172366),(1054,103366643826715),(1055,3449209),(1056,8929061902373466005673),(1057,1445722008624889912),(1058,61146942240142593863819813062277922882),(1059,4464634540025241534512),(1060,837722313356206107),(1061,119311240405144),(1062,1094503917638443206),(1063,1026940026482163865),(1064,3383599),(1066,36573806509514864780902425),(1067,36574286124865180886564896),(1068,12986944725439260139551),(1069,1693419988130259032),(1071,3579064692907532607510),(1072,127008090284215),(1073,36573843430029008950460454),(1074,12416557208),(1075,3427974836415235819003942357270562),(1076,819740898450939932),(1077,1040456873416392902),(1078,1026940026280878283),(1079,486432745187573774),(1080,96718529974000387191210001),(1081,269902968788123804504984715298),(1082,1058448728514674830),(1083,11142297321521979711530),(1084,96768768680078),(1085,8744526850458294542350),(1086,1094478076094898346),(1087,1441187618644942880),(1089,8670739917045080899614),(1090,127008090284185),(1091,14631256171),(1092,15705350362),(1094,10604380193),(1095,871575682010008341325995057232),(1096,124523823969265791388745760),(1097,127558852591791),(1098,968374535870169230),(1099,11437526296992653131814),(1100,119859250970654),(1101,118211527385238),(1102,4464598511228893798470),(1103,4464634542775094149168),(1105,292766414526480415),(1106,101167352111254),(1107,3288653839),(1108,1044962122311065775),(1109,3793243927188003799253202512371734),(1110,19647258394216945615552526),(1112,3514721),(1113,2892097),(1114,29319845686888028321480733),(1115,2951812344557387202574),(1116,3449143),(1117,1504255606821888014),(1119,648575525241348134),(1120,2398328957002448109582),(1121,36574286084320138514333728),(1122,2629943),(1123,2398324453952576544793),(1124,2810167),(1125,16926990828142991851642902),(1126,2810143),(1127,26599578080260235488083990),(1128,3383639),(1129,1094503917571219669),(1130,2547999),(1132,1292563332980850710),(1133,133055538454671),(1134,3547439),(1135,3247018815225808371782),(1136,116560246309013),(1137,26296202859679909463449626),(1138,1040432131183337622),(1139,125359158419656),(1140,117659958714422),(1141,12654903332112488210463),(1142,12214599737),(1143,963869287847886934),(1144,14315123807345938333762),(1145,16309330098),(1146,1589797059895279630),(1147,29319845722916825407553568),(1148,986391133402873998),(1149,8670811988390934077609),(1150,1062978718233223343),(1151,1094504467595583658),(1152,3383631),(1153,436897547332878350),(1155,2941271),(1156,2744607),(1157,2951794321361710825489),(1158,15705260218),(1159,986391685037965469),(1160,1044962120432017583),(1161,1040432130981970062),(1162,8486340029205837258813),(1163,8929061886975671803965),(1164,1612355193964904486),(1165,19647110820264355939139598),(1166,15369650290),(1167,14508844000472858901004302),(1168,8486340030308973068315),(1169,3481969),(1170,1053944579131490446),(1171,8929215044004330766538),(1172,129207784661197),(1174,716158662750707862),(1175,968361341596418201),(1176,12416630957),(1177,8486484158686758821927),(1178,103366643761203),(1179,767579650770084912868771586086),(1180,65289669010057027776749704),(1181,1544801199621603384),(1182,102816753819802),(1183,3579082725450802839584),(1184,71946493676246668789299004826024402958),(1185,247607957051759260403119570954),(1186,13208332681419566800943),(1187,13872496542212319518776),(1189,13872496542762679066649),(1190,102816283836477),(1191,6789163015433742418073),(1192,4929190097820775491742683230421134),(1193,128649974456375),(1194,19647258394225192691040270),(1195,1044962122311000233),(1196,96720965453179301778620448),(1197,83567246254135),(1198,86871888822305),(1199,990912328639144095),(1200,13208332681418425950255),(1201,134706416500947),(1202,129207784259693),(1203,11806461196059701379097),(1204,1058448728514674833),(1205,13872987471405342195766),(1206,184175177629744),(1207,109413219557518),(1208,1058448728514478119),(1209,711635265403674654),(1210,1026941125658230984),(1212,26296534923593984359268377),(1213,19647258430258388293386262),(1215,96218677321870),(1216,788222854663643278),(1217,1693488158186602552),(1218,113647550331341190040584248),(1219,1765467132109586471),(1220,10201014327),(1221,8929070911221921120426),(1222,1094495120404332698),(1223,3449191),(1224,968389380955103382),(1225,14430126247),(1226,8412710711340798935190),(1227,118211594494102),(1228,120410617782426),(1229,99517681959056),(1230,747680009636225049),(1231,1058466321506099357),(1232,13872496542762007986201),(1233,1693488158186733624),(1234,1058442131310518414),(1235,1094477526070509718),(1237,1094477526070542490),(1238,1585320401054203921),(1239,486445940870971424),(1240,1094495120471548054),(1241,129207314784410),(1242,1026938926232289433),(1243,102815075917981),(1244,127008761233513),(1246,19647110851799450076315670),(1247,157787166998576),(1248,26599578134303431016529942),(1249,121508585685146),(1250,10551929440923711389721),(1251,842269349196734606),(1252,716156463458951214),(1253,1053963273782313164),(1254,16926990841650492131688462),(1256,986391685037965471),(1257,1360112928808026143),(1258,436899747296002062),(1259,29319698144469983294652438),(1260,29319698144468883111936022),(1261,101167352111263),(1262,29319698112917294823981070),(1263,1040455771018805398),(1264,206716307021912),(1265,8412683687543608795336),(1266,65288746528717261354746001),(1267,2398346963154150539281),(1268,1099011914909311159),(1269,202317388062768),(1270,986376289995956366),(1271,193520556802080),(1272,819741997224288271),(1273,3579064711052293357600),(1274,102815746965565),(1275,100065759207481),(1276,1544752266454679566),(1277,29319698112917294823981078),(1278,202317388120161),(1279,26599578080272879938953242),(1280,1585333595798052896),(1281,127005942538393),(1282,133604756594787),(1283,65289927295978364233457804),(1285,824251651682672790),(1286,12282306713),(1287,133606435258599),(1288,133605830877365),(1289,15503999081),(1290,1094478076094898330),(1291,127558851551271),(1292,29319661219450040407744537),(1294,53199119357155448965939336),(1295,14497276114),(1297,486445940870824006),(1298,120409073909919),(1299,13356171447),(1300,10201276503),(1301,1094477526137757874),(1303,133603213639863),(1304,10551929453568162258970),(1305,1058470170803519662),(1306,289712427268365160154757873716),(1307,1612355193965133894),(1308,824256049930616982),(1309,542278793642921171429886263318),(1310,824254950418817166),(1311,36574286156395326617550880),(1312,15571149026),(1313,1697973063901700118),(1315,16242262234),(1316,3579082725450802528270),(1317,436899746356125713),(1319,227055661301830),(1320,11437373169657520209951),(1321,1094492921246490777),(1322,1062978719844090065),(1323,3984933617466851196945),(1324,12323470003356264169486),(1325,11806208971389616259097),(1326,36573843362462369485094944),(1327,1441249191900184608),(1328,36573806468974221797482528),(1329,8412701696994047139994),(1330,127000640020519),(1331,333283966692048913),(1332,1657383492113752112),(1333,1445708812606111776),(1334,26599578134303431016529945),(1335,127008023134358),(1336,127008023134367),(1337,1062970472500002995),(1338,289712427268365154106101604386),(1339,1860035030454779974),(1340,118761684787223),(1341,11806956639297712128032),(1342,990912328102273183),(1343,15089887047994768236578),(1344,8194885798074113179567715988537373),(1345,10551929453568162258958),(1346,8117346603139205382289),(1347,120960976511003),(1348,120960976576587),(1349,10552235715936553009183),(1350,3837283091039662768160),(1351,35365286378646173804355594),(1353,1094502817254269082),(1354,127004733939783),(1355,1589806406348177440),(1357,1089950282311655439),(1359,2744641),(1360,819734301381173264),(1361,15906463915),(1362,8412683683694915084441),(1363,14564376781),(1364,100957333674372041076719688),(1365,1441249191900151840),(1366,103916332564659),(1367,1094504467595583690),(1368,819754099772031030),(1369,133605831139541),(1370,972895730301067417),(1371,133605830860978),(1372,133604757094517),(1373,123624987840963528620261394),(1374,1657384043010334767),(1375,15532703509396941709399),(1377,127008023134391),(1379,133605361385687),(1380,29319845722916825407619104),(1381,486445940870938656),(1382,12987052816778589241376),(1383,127008761110687),(1384,79169132552207),(1385,133055538471123),(1386,127005875388566),(1387,127008761389254),(1388,468427693734887456),(1389,3837359664877174784017),(1390,1657391190238691376),(1391,16926990841650492131713038),(1392,824246703410585742),(1393,16242262245),(1394,15638143153),(1395,111611974123661),(1396,12214255646),(1397,8966176092744169619654),(1398,8375664079363223412878),(1399,1855536377958367264),(1400,1058470171877400746),(1401,1058470171877269679),(1402,968375087236767897),(1403,119859251167286),(1404,128657491673142),(1405,1360173952038944806),(1406,193520556769312),(1407,1040428282691272873),(1408,15704998008),(1409,3579082717203257483296),(1410,10671562897),(1411,197369317138502),(1412,1026941125658214554),(1413,134706416238771),(1414,118761685827751),(1415,571996609764109550677863374870),(1417,1094498968359354550),(1418,2028401910101432673325495343087642),(1419,1094498968963571890),(1420,1072111387911702669827462397966),(1421,1040432681274695830),(1422,977382834770772112),(1424,11806208973588706598929),(1425,601708682971479263127449272524),(1427,11031603344631304355874),(1428,65889888668765151050661916),(1429,128107534688406),(1430,1445686270402904102),(1431,15503999119),(1432,1040450275608436886),(1433,118210788769881),(1434,120410080534685),(1435,127008760971415),(1437,133055739773139),(1438,1035927976296177703),(1439,8966144560948097646746),(1441,15638044840),(1442,56220880431764381983047706),(1443,86871082655759),(1444,1504258906229702670),(1445,1945606172422307854),(1446,9664462929),(1447,12617969311018801094687),(1448,118209782366383),(1450,7674638245172531699743),(1451,26296202859679909463449614),(1452,183624952004622),(1453,3837386691425358921766),(1454,86865713946639),(1455,1089970077414260850),(1456,837768498281513018),(1457,986391134678106271),(1458,96218006151321),(1459,11812593834),(1461,1035914781552861214),(1462,810742502202261534),(1463,73450656103665879947215002),(1464,6899893027719043416128),(1465,98967590600768),(1466,100617260753049),(1467,103915594293407),(1468,532370741000900062143799582873),(1469,36574286124867380446691360),(1470,1094503917571063974),(1471,126458199072832),(1472,1094503917638443174),(1473,102816753819818),(1474,101716571013289),(1475,130307833036971),(1476,127008760971335),(1477,157795824042032),(1478,8929066404873380405418),(1479,121510666354899),(1480,128657559011482),(1481,837765749569536142),(1482,1860043276859138130),(1483,1040432681274704047),(1484,129207784300717),(1485,118209245339802),(1486,842269349196808334),(1487,833262149740863630),(1488,100617059385486),(1489,702645111263797276),(1490,981868288160776281),(1491,4464575989929402900497),(1492,1914087023149891622),(1493,968390482211307670),(1495,56524034363536096271450254),(1496,986406528444915871),(1497,14430126223),(1498,986391685037899935),(1499,8929070911221921120410),(1500,8929070911222122463386),(1501,31133418919791602235080726),(1502,53199082463666751791022216),(1503,102816485359786),(1504,123314123386407213708361757),(1505,8670811983991813693582),(1506,1058470170803527855),(1507,96218677297311),(1509,4464598507927002882065),(1510,127008761053359),(1511,96768768680081),(1512,96218677321873),(1513,1504246260704862239),(1514,1657391190574424112),(1517,990912328639144093),(1518,65289853522512868277403784),(1519,1094503917571219657),(1520,1089973376687399062),(1521,5829855740962542395422),(1522,13208337187767973240879),(1523,4464575984983681204262),(1524,14362542169),(1526,14027415752),(1527,53332287348800),(1528,7969961814928823419033),(1529,10738720922),(1530,157786428751886),(1531,1288055334098952214),(1532,1288055334098952218),(1533,3579064702804748001312),(1534,702640713217220636),(1535,8117553796211801309340),(1536,113947088066166841755746318),(1537,702614872478982169),(1538,127008760987814),(1539,127008761110703),(1540,183632065732622),(1541,1860053173470421030),(1542,824246703410593945),(1543,8707921672960638042284),(1544,2028481148842970340611067096481802),(1546,133056342933609),(1547,128658296356969),(1548,98967590600824),(1550,8043618117555973234715),(1551,968375087236792473),(1552,124806650757288),(1553,8412557571359201657000),(1554,1693419988130259000),(1555,129205167063215),(1556,1099011914909573335),(1557,15089733908563597959195),(1560,68916852234211894783967389),(1562,8412557571909225906343),(1563,127558852731046),(1564,1053969871388991654),(1565,235851754438688),(1566,1540287703248683030),(1567,12349530255),(1568,6863008500583537827867),(1569,1040432681274720431),(1570,8929291605748087439565),(1571,118209849516198),(1572,1612345298024849446),(1573,4464580488031405129753),(1574,8375664084311025746090),(1575,55617266144289887205113992),(1576,102816485359770),(1577,1053941280395296874),(1578,981870484633411611),(1579,12987597757831394820128),(1580,15704998003),(1581,113647623771502378138214455),(1583,69518842685763405895426071),(1584,98967590600800),(1585,1035927977906790439),(1586,8966144560948835467414),(1587,1094495120404390089),(1588,3579082707306042089494),(1589,1504242962169978911),(1590,8117382631936224346265),(1591,11437373169657520111647),(1592,16241279009),(1594,133056611729438),(1595,13023883245182758805518),(1596,282277834454694390589498318875),(1597,128658095661223),(1598,68623707732133950399835851584589807650),(1599,113643491624268673533354039),(1601,6715425585332478287929),(1603,534845109737661303627906728072),(1604,851230361647308827),(1605,10604478497),(1606,981870487184056384),(1607,12483190848),(1608,1026919682966642856),(1609,1053944579467083944),(1610,16242262202),(1611,133056612188246),(1612,13873005512194010202168),(1613,511822898926746058105587992600947309428764),(1614,128655343992862),(1615,15705260152),(1616,126458467803238),(1617,128658297274470),(1618,128655344189494),(1619,837756396002205711),(1620,133053390503966),(1621,1058448728514699406),(1623,83567178948639),(1625,711652310518341665),(1626,119859250921496),(1628,981883686357368922),(1629,837753100084912186),(1631,126451958227008),(1632,981863889644150799),(1633,11142815284410213326886),(1635,1094477526070509711),(1636,128658297012326),(1637,1053968769124851783),(1638,981886985429156008),(1639,3579064707751946223647),(1640,1657384043480096815),(1642,127005942538399),(1643,100616052662417),(1644,133605361377423),(1645,79172890648591),(1646,9664077871),(1647,1099011915513651410),(1648,8043483056850581823504),(1650,1058448728111824942),(1651,128654740144299),(1652,1884256),(1654,102264246001680),(1656,102264782872600),(1658,128655343943704),(1659,119859250855952),(1660,1914086472320417806),(1661,1053959973032362073),(1663,1504258906229186574),(1664,8634040080387332194393),(1665,828762948696850585),(1666,1094495670428688586),(1667,126458468450406),(1668,963869287847886937),(1669,1089973376486047912),(1670,126456320385126),(1671,16241868896),(1672,12483231859),(1674,117660227149882),(1675,15704260667),(1676,15704997984),(1678,1612398076126617698),(1679,12483125344),(1680,36573806468974221193379865),(1681,86871619936289),(1682,837753100084658209),(1683,176478126538784),(1684,788217356233130129),(1685,6899884020519587233856),(1686,14630674496),(1688,1094477526070108243),(1689,57128054056024804384047118),(1691,31133418919791602235424800),(1692,8966135553199758074039),(1693,14631256128),(1694,3837359664879322398752),(1695,36573806509519263431516192),(1696,16241868864),(1697,15703998523),(1698,945838393240854617),(1699,1589827299216908370),(1700,1445708812807045149),(1701,16242262080),(1702,133056611680280),(1703,120410617389210),(1704,1035914782559707169),(1705,66497856869826268782346380),(1706,121510732693532),(1707,824246153520562329),(1709,14832845003),(1710,133056612319334),(1711,226505905602592),(1713,85771571437601),(1714,125904685375521),(1715,3204997087722713151561456230334494),(1716,68915671633582329186009230),(1717,8080642281021287686286),(1718,8929210538203599462559),(1719,118761685573782),(1720,96218677297201),(1722,968370137823649937),(1723,233653200756753),(1724,13577857559734986276929),(1726,6530615820439255449632),(1727,837748699890663473),(1728,65289816399338940839149704),(1729,12215058489),(1730,14497276047),(1731,8929287102147990094004),(1732,128657491476510),(1733,15504023778),(1734,128649974259743),(1735,981871586695659553),(1737,1053921484755968033),(1738,128653464518689),(1739,981871590655082529),(1740,8633859946850014077069),(1741,1094501717473976503),(1742,128653061865505),(1743,837756952133451792),(1744,73148646149317539829014699),(1745,968376734893449369),(1746,119857371365409),(1747,1026938926232314009),(1748,1892581),(1749,86869472190497),(1750,1441187618913452079),(1751,16926990787607296603275286),(1754,14630518843),(1755,127558852731055),(1756,101716571005079),(1757,127008761372847),(1758,11806704430571753766944),(1759,819741997962543137),(1760,1058467422225785007),(1761,8523373161384681029832),(1762,2398328948755641057297),(1763,4464575989931819008032),(1764,15705260096),(1765,1053900591283314717),(1766,1053928081825734689),(1767,1053928081825996833),(1768,846824436014648203379881992214),(1769,824258249557745814),(1770,26297162157915291007500302),(1771,1360182748199043086),(1773,819738700904136727),(1774,4624934149446303581156742321659918),(1776,1585388571379499040),(1777,3837283091039662759968),(1778,96722736381154319414001696),(1779,12618117929806504124441),(1780,86744892106313027725754400),(1781,8782530966338704686193726175051807),(1783,1585320401322639377),(1784,1058466322714157231),(1787,7305658334849832984718),(1788,4949509651067026421044859769364655),(1789,1012721392766666868564733173774),(1791,8633923006042299809964),(1792,13208904651217364893760),(1793,123314123386405015691821122),(1794,123323051700608133906350132),(1795,1058448728514551950),(1797,63774084003459423694700569),(1798,1094477526137757847),(1799,102258474164279),(1800,819702965232459799),(1801,85769960300575),(1802,11807006178347145617440),(1803,1360122824748253222),(1804,846853145309220564801958363154),(1805,1072087206259336866963938205728),(1806,8634067138825045057740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x234430686ab04f5 0x121c5bd427b8cb6 0x2d3c1eb853f0902 0x37a451880e304f6) (w 0x13442c9427b888e 0x1ad42d6441989a6 0x129454144318d0a 0x59c4f344a38166)) (q (w 0x14560b18cae8967 0x15a669186fb0e6e 0x1cba2c2c3a70091 0x242463545ad8492) (w 0x15c39e45b197ee 0x16de6b287ec8b6b 0x2fb22dcc3c71699 0x1d4446436f86de))) (q (q (w 0x38c4fa461782ae 0x19e60fc851a8ce7 0xee2360c62510fd 0xd74344476f8796) (w 0x13436747cd8a6a 0x77449e81a88fa3 0x214e055842a8fcf 0x217600b8015134d)) (q (w 0x1782440c00f198d 0x8543f385e19842 0xa540ee82751356 0x1ee44d086f28fcf) (w 0x173441f861b063e 0x1f9c50a488b8b9e 0x1f9e13a82b50576 0x1cba450cd311bcd)))) (q (q (q (w 0x1b062ea86c10276 0x5b439f8c0d0e05 0x21fa457c15702ba 0x68c5c648439086) (w 0xf40718bf8917b 0x315c22387f291af 0x369c0d84905890e 0xcc405380b30e0a)) (q (w 0xa7c6388e149213 0x31c409f85cd0c36 0x216a484cae31212 0x15c484492b888e) (w 0x262437b828e9213 0x369c6a68c711022 0x25260d8833115c6 0x6c44a48dbb1ab9))) (q (q (w 0x2426484803d0982 0xa1a4a4c1c70d99 0x291c1e383d901c6 0x2cc638848712ef) (w 0x10d4484841d0fe6 0x242420e8331148e 0x142c51b49098666 0xcfc1a789f31aba)) (q (w 0x70c02580270032 0x2a401e813d0e0a 0x25dc09180e30142 0x1f243ad83d9078e) (w 0x111c2438d4b0ffe 0x208433885d50fe6 0x204464b89050cca 0x203463889090f1a))))) (q (q (q (q (w 0xcc45238435148e 0x2e9c37140278666 0x36ec00c8d5d00b6 0x10d606384c10386) (w 0x34846ae81c909d1 0x352c1688435007a 0x10fc1b988110fe6 0x369c0838b2b1a9a)) (q (w 0x1e34013834d018e 0x31c457184c11212 0x2a940c540278662 0x441c683d9166a) (w 0x3040a7815500b2 0x68c13c41078202 0xf6221ac69303fa 0x41c33e84351762))) (q (q (w 0xcc401387410202 0x9e64a8ae3148e 0x1b8a083c3d9148d 0xc8c11e82550b5e) (w 0x36bc2e681ab0c36 0x40463a80b31462 0x352c163810701c6 0x1e345238c711022)) (q (w 0x2d7a083cc95192e 0x16be18882ef17a2 0x40421ac4350cf9 0x173430d8e14920b) (w 0x10d40718a311213 0x41c01e890518ea 0x291c6388c95192e 0x387419e41078f1a)))) (q (q (q (w 0x28c31e839e886b 0x4f24bbcc951a96 0xf463880571212 0x291c64a890518ea) (w 0xe944bb490981c6 0x120c1f0833d00ae 0x241463a89091612 0x239c6388c95007a)) (q (w 0x41c5238ae3004e 0x2c2c2c482f49213 0x8e4031829a92ef 0x2a3442a823d0e0a) (w 0x357460a82c7078e 0x36ec40887f30372 0x25dc2c9830d16be 0xe940f98bb11a96))) (q (q (w 0x31c426084830cfa 0x291c571802711ce 0x325448481070f1a 0x16be2d78d868537) (w 0x215438280bd0739 0x36dc3f98d5d078e 0x352c3c682c715c6 0x25dc6dd84fe92ef)) (q (w 0x9c63884c11022 0x32540808909020e 0x41c21a829b148e 0x291c571802711ce) (w 0x9742318d84820f 0x10740e1828f1ad2 0x31c44088b5104de 0x31c4528d6d066e)))))) (q (q (q (q (q (w 0x9c2608dbb1aba 0x32540838a4715c6 0x164c14c82b284bb 0x1b8c2d7830d04de) (w 0x4041bc8c7514ce 0xf64622892701c6 0x239c638833704ba 0x32545238ae3004e)) (q (w 0x27ca12ec1070386 0x111c1a38acb0a0e 0x301c3f98d5d182a 0x20441f08c9708be) (w 0x2034260833d1396 0x2b8c01388e718e2 0x97612e8107148e 0x30fa14dc0570145))) (q (q (w 0x104c1ec8d85163a 0x3040aa8bf3008e 0xf1c1b387410202 0x239c6a582490fe6) (w 0x41c5238ae3004e 0x9e12e803d192a 0x3572023cb2d10fd 0x67c0d581af180a)) (q (w 0x1304131827907e2 0x9761a38d5c820f 0x12aa209c2591921 0x23440a14435888e) (w 0x325c680861b1186 0x5b405080c7063e 0x6f46a682b905a2 0x314c6a582fd141a)))) (q (q (q (w 0xc4c390830d0622 0x32540138577101e 0x5740808c748287 0x1c846a58a47115e) (w 0x325401385770626 0xccc1f08b0889ff 0x121c01787f08b5f 0x31d408083d8805f)) (q (w 0x325c4d0853f1bce 0x35340138c95148e 0x53c02c818a87b3 0x2d643f8480d82aa) (w 0xde4013857700ae 0xbb4241880d18ea 0xbc1ec80c70576 0x187c48088d1107e))) (q (q (w 0x35340b6831f0c36 0x50c15e82d503ba 0x352c17e8a47007a 0x1c84186831118a6) (w 0x15dc4078c950626 0x13c46bc402f804e 0x36ec1758d5d17a2 0x203c6a584c116a2)) (q (w 0x15dc1888c53005e 0x248c64a830d004e 0xbf4168831f0c42 0x15dc27f880f1a96) (w 0x2fc5054143804e 0xbc0db81430e06 0x9c2bb831118a6 0x314a0a1cc95061a))))) (q (q (q (q (w 0x9c2bb8311141a 0x9721eccc95061a 0x109c2ba84ef1152 0x186c30f88d1107e) (w 0xb44461831f0a7e 0x325c1ec8d4d1a02 0xbf426084ff0286 0x9c2bb880f1a96)) (q (w 0xd64407402f805e 0xbc3c58c9712f2 0x15dc189872102da 0x32546a582fd004e) (w 0x15044a587f08287 0x2ec463a80a712f6 0x20fc5238143101e 0x1e2c162831f0c3e))) (q (q (w 0xc4c390816d005e 0x352c17e80270aee 0x11543f84143992a 0x15dc40780270aee) (w 0x139c6ae425d804e 0x225c0d581af06b3 0x230c2ba854109de 0x50c01e825d101e)) (q (w 0x186c30f8605107e 0x1304162816d063e 0xc4c3908d4b05fa 0x15dc017878b192a) (w 0x13bc1ac4143804e 0x225c2ba81ab035e 0x186c30f8605107e 0x574461831f0a82)))) (q (q (q (w 0xc4c39082fd0982 0x15dc017878b058e 0x97664a8d4b004e 0x121c3f881751591) (w 0xc4c3908d4b05fa 0xd660138577192a 0xf412e890518e9 0x97664a802f148e)) (q (w 0x12c37088bb0fe1 0x240405081551a52 0xc7c2a0861b12f6 0x50c38182fd1186) (w 0x29f41bc810104ba 0x1e2c1638359148e 0x352c0138577005e 0xec08a425d992a))) (q (q (w 0x1684615859f012a 0x12ac1ae8bc10b7e 0x2b42ba87f110b2 0x25ec2e5883f1162) (w 0x187430f862318ea 0x9742a0855f0aba 0xb1c6e588c3063e 0x1f1c3ac87fb101e)) (q (w 0xc4c3908d4b05fa 0xc341888c530396 0x50c017878b192a 0x12b201dc0270aee) (w 0x37ec5e08631077e 0x186c31185cd1162 0xb1c229844f063e 0x1d643fd87f1101e))))))) (q (q (q (q (q (q (w 0x1c846a582fd0f8e 0xec017878b0626 0x97664a80270aee 0x150426c8a7912f5) (w 0x357464c84f10a7a 0x187c410883f12ae 0x111c18f81b10c36 0x13040ef880f058e)) (q (w 0xc446298d4b05fa 0x15dc017878b061a 0x325401d843f004e 0x15dc3f8825d0096) (w 0x17c010403b804e 0xec63a81010043 0x15dc0a18703148e 0x235c01dcc95004e))) (q (q (w 0x32541898d4b1b9a 0x2fda0a1c0270aee 0x9e434941df8142 0x31d430d85cd0286) (w 0xec01e89050c22 0xc4c6a5802f1b9a 0x325452382fd061a 0x102017c0270aee)) (q (w 0xb1c0f68c751b1a 0x291c3c5898b120a 0xf4407802f192a 0xee01385771a96) (w 0x2242082c1df0209 0x9241e381050b9a 0x203c5238d8d020b 0x9c2bb8d4b0fe2)))) (q (q (q (w 0x7f410c85928287 0x2ed44af82f5098a 0xec0a18c750202 0xbc64a8a47007a) (w 0x17c06081548077 0x14b210cc10103bf 0x7cc2628593074a 0xbdc17a84810906)) (q (w 0xacc6dc82ba84bb 0x70c0f982f118a6 0xe9615e8a8c86b3 0x8ec11e8c3f078e) (w 0x31d46c6835916ce 0x357427881c30432 0x203c6a584c1180e 0x97401385770fe2))) (q (q (w 0x291c64a802f0076 0x2b8c1ce81788433 0xb1c13d81b11b76 0x3fc645878b18ea) (w 0x352c40787f10202 0xec12e84c10432 0x15dc5238c95005e 0x2f40bc4359804e)) (q (w 0x9ec0d88dbb06b2 0x322c3c58c75058e 0x97407f82190202 0x325452384c10076) (w 0x1fc44078d4b005e 0x4ea01dc0270aee 0x29c07181799bd2 0x9e46a682f508aa))))) (q (q (q (q (w 0x126c0178c951b4e 0x9ec0d88ae311ce 0x1c840ba878b058e 0x1fc4523803b093e) (w 0x9c2bb8d4b101e 0x31d40808bb68433 0xbc64a8a470432 0x1b8412a8ad88433)) (q (w 0x1c840ba848700b6 0x15dc3f88a47093e 0x2b6a1accd4b004e 0x283437080c717d2) (w 0x8f46488259114a 0xd6411c8d690476 0x301c6ae84f10386 0x325457184c10432))) (q (q (w 0x127c3908175101e 0x15dc3f88a470076 0xb6210ccd4b004e 0x30fc0088da1154a) (w 0x3040fe8155033a 0x4045da82f50202 0x3254571814318ea 0x291c01d849b005e)) (q (w 0x35720a1c219007a 0x89c43b81ab0d9a 0x7b443f861b10a2 0x50c3c5898b058e) (w 0x5d410c803d0492 0xec473849f0e42 0x32545718a470982 0x1fc44078d4b005e)))) (q (q (q (w 0x31d201dc0270aee 0x291c0ab816b144a 0x15dc3f88d4b192a 0x41c6ff4143804e) (w 0xbc64a82230492 0x15dc3c581a3101e 0xf1c5464107804e 0x30146ae84f10433)) (q (w 0xb1c26083f10356 0xd660138577101e 0x150464c81c71809 0xc8c30f883f06b2) (w 0xb1c0cf87f10982 0x9c2bb880f0f16 0xd666a58107007a 0x36bc1ce80a71a99))) (q (q (w 0x9ec11c81b10356 0x40463a806300b6 0x1fc45718a4701c6 0x1b84407878b058e) (w 0x15dc1ac823d04aa 0x41c01e8c95004e 0x9ee6a5803b0286 0x1d440e80dd030d)) (q (w 0x124011815500f2 0x239c24f806300b6 0x97449e82910936 0x954370827b05ea) (w 0x41c01e8359047a 0xbc64a8ae3148e 0x68c01385771a96 0x2712083c1430076)))))) (q (q (q (q (q (w 0x35345f482bd1bd2 0x2d445ba82b3192e 0x38c0808c750386 0x41c13782f51bfe) (w 0x1fc401d81a30286 0x32545238d4b101e 0x9e01780270aee 0xbe0678113063d)) (q (w 0x1ec03c801f030d 0x9544df86c48077 0x1cfc0b18a6c80f3 0x23940d88d010182) (w 0x208c25e83d71b36 0x1ed4407870313d2 0x38c51582d30532 0x68c0138a151bfe))) (q (q (w 0x3404214407b861a 0x16242aa41078fae 0x1a4a0a1c4bd0227 0x30439f425d85de) (w 0xc7c30d85cd0276 0x1c0c4d3816d0142 0x38c15e82d503ba 0x50a13dc0271356)) (q (w 0x1c8413d8525037e 0xc4418987b518a6 0xbf403d802704ba 0x6dc1888c528287) (w 0x50c03d80270a4a 0x8cc10d8c52837f 0x6fc44081c3173e 0x50c03d802705de)))) (q (q (q (w 0x208c1eb8106837f 0x230c30d855b11a2 0x1c0c0b18d01063e 0x1cfc5a887b5101e) (w 0x314c06082bd05aa 0x26ac05081f31c1a 0xbf40a181bf0fce 0x2542083c07b004e)) (q (w 0x1cfc44081631c16 0x1c0c06087d71a02 0x1ed44d38b51101e 0x28ac62981b705aa) (w 0x21f403d87fd03e6 0x9c0838a1501c6 0x6fe05d82d88287 0x9764e980570b55))) (q (q (w 0x15c1168d8d0b55 0x6ac15e81ed0f6a 0x67443e81bf134e 0x41c0a1803d1bfe) (w 0xb6213dc02700f6 0x72425e862716f2 0x269c13d873f0202 0x67450a807b037e)) (q (w 0x41c43e81431bfe 0x1ee0138a2f004e 0x209a083ca2f004d 0x50e39a87ab1b2e) (w 0x1ea444588a10f71 0x195430d831f0de6 0xaf409d85cf0b9a 0x20fc6e88572837f))))) (q (q (q (q (w 0x186c30f844d11a2 0x1ccc397831f0e86 0xaf44ae81bf0dd2 0xc4c083802705fa) (w 0x38c06380bb0182 0x284013887d1356 0x164c5a1852c837f 0x7f425e8df91222)) (q (w 0x68c0d38567156e 0x9ee013885d033e 0x8e40f085e11ad1 0x41c15681fd06b3) (w 0xbbc13d80271102 0x41c43281bf018e 0x134372427b8176 0x1a4c10a8358873b))) (q (q (w 0x220413d8a15127a 0x6fc08382ad004e 0x8562f081a8837f 0x210a13dc43705b1) (w 0x9743a1873d09e2 0xd66223812e855b 0x185c15687b90f5a 0x7b467382170362)) (q (w 0x6a401e831110fa 0x22040e181c90012 0x10dc58b855b09a6 0x6ac15e8c7b0aaa) (w 0x9c0df89a703ba 0xc4465c4217820e 0xf2156c87d1706 0x1cd40d582bd04ba)))) (q (q (q (w 0x269c0ee82ad03da 0x1eac01381bf020e 0x97610b807b0afa 0x71410a84bd156d) (w 0x6fc4d381dd03e6 0x1f721ecc107004e 0x1cd43d5825d02d6 0x77410b82ad07b2)) (q (w 0x15f408381bf134e 0x9ea10bc02700f6 0xab463d862716f2 0x1f9c0ee82170202) (w 0x15f408381bf134e 0x1e4203dc02700f6 0x290c4d041079a86 0xa2a0dfc55b0ab2))) (q (q (w 0x1e4c3cd879902f6 0x1fc46ce828a842f 0x85c2bf87fb0f8e 0x28429d81c5007a) (w 0x33d408380c519f6 0xacc58082b5016e 0x155210bc07b004e 0xb4410b84bd037e)) (q (w 0x6c467a8b0119f6 0xad405080c5016e 0x6fe03d8027020e 0x77416c8c7b156d) (w 0x85e06481bf004e 0x85e10b80c10575 0x6c42238d171a29 0x9c21f8ac704bb)))))))) (q (q (q (q (q (q (q (w 0x138c25e427b921a 0x1562145cb1707ce 0x1552156c02718f6 0x1aac2b9855b18f6) (w 0x9ec0df82bd11a2 0x85c67a80b70576 0x2b520dfc02700f6 0x6fc2138ccb016e)) (q (w 0xa2c0d882ad07ae 0x33d405b82bb04f6 0x1ec013890d042e 0x3e20dfc07b1602) (w 0xc408687490f26 0x4fc04080cf05c2 0x18942ea85c7063e 0x58c4e084290cb6))) (q (q (w 0x1d2407c42178152 0x33c1708031021a 0x171c09d813f0102 0x15cc46186b50baa) (w 0xca42ab855b1602 0x9c054821707ae 0x32740b1890d08ca 0xaea054c07b037e)) (q (w 0xa6416c81dd018e 0x2a40d883e70aae 0x33d44868027020e 0x9a10bc2bd00f6) (w 0x9ee03d890d158e 0x1ec10b843f19f6 0x33ec16880a8842f 0x41c5808cf50dae)))) (q (q (q (w 0x21fc01e40a980f6 0x1894191823d172e 0x10fc2ad85730d6a 0xf9c13d84bd0aae) (w 0x58c16880a9162e 0x24340138b01020e 0x1ec67a81bf193a 0xf942ab40a9842e)) (q (w 0x92411542178aca 0x38c6a78c8a8517 0x10a40a0813f07ae 0x17d42fc86550b4e) (w 0x1b5c12e80570516 0xad460f81ab0142 0x2c040df8c9d0566 0x1ec48680a9020e))) (q (q (w 0xa2e25e8c43007a 0x41c6c6816b1a3d 0x1b442bf86e0855b 0x10fc13d825c87b3) (w 0xdda13dc07b1602 0x1384016807f01ae 0xcfc47282bb1032 0x10a4213821f0142)) (q (w 0xf9c2a586d70b26 0x133419e89cb07ae 0xbf45bd8487097a 0x346442b83bd1186) (w 0xc8c11e86ab11a2 0x9ec2b986b50c4a 0xb541698c93055a 0x9c10b82bd020e))))) (q (q (q (q (w 0x2a4145890d1602 0xb603d81bf193a 0x88405088e50401 0x25d407183a70276) (w 0x14ac2c9854b1612 0xc8c11e802d0662 0x1ad417e86250baa 0x2dec2b988c3090e)) (q (w 0x346415684bd099a 0x41c16a82d31926 0x2c04013828b057a 0x24340df8c9d0152) (w 0xf2016c27b00f6 0x346415688e5020a 0x6fc64e8b01020e 0x41603d890d097a))) (q (q (w 0x10a4100c8d11abd 0x346415681050142 0xf5c13d81bf193a 0x156c2ab83e70dae) (w 0x1ec013890d005a 0x15c460586aa805b 0x332415e81ab09e2 0x2c0447282b50576)) (q (w 0x2c5c36b85550ab6 0x1ec013890d005a 0xeec03384aa820b 0x17543238665027a) (w 0x109c32d865711a2 0x33241a38d1904ba 0x1b5c2ac83d71602 0x9c486802d162e)))) (q (q (q (w 0x1ec0df8c9d00ae 0xeea033c105007a 0x191c09e821f950e 0x109c32d86570baa) (w 0x1aac4dc856e8443 0x120c1bc8cce84f7 0x9ec2e6813d01c6 0x15c4868221067e)) (q (w 0x2c0468c825d0b0e 0x15641eb85550ab6 0x24340168b170dae 0x1ec0df8c9d004e) (w 0xb60338105007a 0x1b5c68c825d13ad 0x2a405d802c80cf 0x1ec0df8c9d055a))) (q (q (w 0x243410b8026805b 0x33d458283d880f7 0xab40bd817d193a 0x1c82054cd19020e) (w 0xe32082c70f0afe 0xc4c48741bf808a 0x85c5128c8a842f 0x56c369422182ae)) (q (w 0x46e08d87110e5e 0x373a0adc2210151 0x3652110c5330afa 0x8841558d8f0afa) (w 0x2a60ad80a90762 0x14520adc2590685 0xcc46d3427b8192 0xab619d85ae8517)))))) (q (q (q (q (q (w 0x4921bbc1690e89 0xf2c03c412585e2 0xbe0b6802e80f3 0x2c52091c16b0245) (w 0x13c03443a79146 0x13664738ddc80d3 0xa2a270c1f9046d 0x59c6e2428b866a)) (q (w 0x1e60b3807889c7 0x1a215bc371056d 0xd4425e406982e6 0x2841f38b17087a) (w 0x9c518813b0362 0x10fc4c143718152 0x13fe1f38ac70aae 0x15ca28ac43f15f9))) (q (q (w 0x15ca299c4290c32 0x14f60188a51151e 0x128a2a0c3470945 0x62a2afc347009a) (w 0x189418f8b7104b2 0x8e45f484290cb6 0xbec628841d0152 0xbd40168d8305fa)) (q (w 0x9c2c4855707ae 0x2840a882f50556 0x159602f81550026 0xa0c20180830b85) (w 0xb2c30a80cf0546 0x18342e3844d0156 0x15be46886ab0cb6 0x159c11c81e50429)))) (q (q (q (w 0x155c02f81c709d6 0x6a22cfc027100e 0x155c57681e50ace 0x71c27684eb00be) (w 0x167c2be87e10fc6 0x10a419f83d7068e 0x327c226856f0856 0xb6c054853b03e6)) (q (w 0x40457c80ab004e 0x6ac5e3459f805a 0xc7c30d8605054a 0xbcc6e482fd058a) (w 0xe3c57c80ab0b3e 0x2a401685650202 0x1ad43128a5a8acb 0xf5c2ab855b0ae6))) (q (q (w 0xb2c2b784291b92 0x9c29d8c9f089a 0x159401e82db0152 0xe3c0168af90156) (w 0xbec18881fc8b3f 0x167c0fec10113a2 0x840fe45658aca 0x223a0fec5650202)) (q (w 0xc7c31188b1078e 0xbf46e483b1058e 0x107405482f5029e 0x7f464f802d15f2) (w 0x16ae12a83228b3f 0x12ac2d7c6710c4a 0x15f439086e1091a 0xb457c82c70152))))) (q (q (q (q (w 0x14b42c945c3993e 0x155c1f58479066e 0xf4443343eb804e 0xc1c18284910926) (w 0x230c5bd88570352 0x1b641f5855b0ace 0x1d443de87df0e2e 0x111c16385c30fc2)) (q (w 0x167c17783b11b92 0xaac20e80a91a52 0x327c0168af90aca 0x2d40fe802703e6) (w 0x15f465c42ef8aca 0xc3402f897f18a6 0x7f417782f30622 0x91c18a887085df))) (q (q (w 0x2a422385c30db2 0xf40168af90556 0x327c2b282ef160a 0x37240fe83b103fa) (w 0x201a18ac1ed03fa 0x111c28743d18afa 0xec42c4858f193e 0x3724177803d0152)) (q (w 0x7f618a82f303fa 0xf62177c0fd1259 0x60c21f8d19135a 0x2d404f894f01ba) (w 0x4b40df8ae6862b 0x3f424f817f166a 0x6744868315037f 0x3f40bf8bf2862b)))) (q (q (q (w 0x22c418a83eb8632 0x8f40f083230c46 0x243218ac19d121a 0x6fa1f5c19d07d6) (w 0x22c44d641bf833a 0xf64296c8710c46 0x3464553802b0acb 0x2d9401e819d1602)) (q (w 0xdb422e402b887e 0x329405480db0056 0xae03d80b5005a 0x167e02f81b90465) (w 0xf642cf852d0079 0xac0c18d1904ba 0xc541f581bf013e 0x2434054819d03fe))) (q (q (w 0x329458082c700f6 0x9742b2402b805a 0x6fe58081831a32 0x27c18ac0fd17e5) (w 0x2d448681bf01b2 0x71c5f38cc8837f 0x11741b580190356 0xbbc04f825d01ba)) (q (w 0x2d4486841d00be 0x6fc01e436b9602 0x2a401582d706d6 0x2c04163807b083a) (w 0xae01681fd194a 0x188c45889ad1a31 0xac00f83d90b56 0xb465282c70152))))))) (q (q (q (q (q (q (w 0x10740fe8b0104ba 0x34a41308b668057 0x239c68c850f007a 0x67c05a890d0152) (w 0x7fc0138567034e 0x34a4368407b8346 0x19d412a81bf807a 0x19c4312832310fe)) (q (w 0xe3459a810515fa 0x1ec1988d19121a 0x2c04163825d0056 0xb4652841d0152) (w 0x412015c0b503fa 0x171c240802f01fa 0x1ad41eb84870c4a 0x24344d086af16f6))) (q (q (w 0xa8a017c2c50156 0x1894306831f05ba 0xf5c214865b0ade 0x3464017855b0aae) (w 0x2ac1628b0119f6 0x9c29d802b19ea 0x7f4652841d0152 0x1e4c317402b805a)) (q (w 0xe5c1ff835d0336 0x6340e682dd0502 0x12ac4f085730aea 0x199435582a50546) (w 0x10a432d88d10c1a 0x82c223841d00ce 0x19e4e483d8805f 0x1ee3fd857f0f35)))) (q (q (q (w 0x189418f802f0645 0x111c16384290cb6 0xdae2bf8792805f 0xffc51a438d8f8e) (w 0x12ac2578355072e 0x20fc45884270ae6 0x186c30f862311a2 0xac08343d9888e)) (q (w 0x111c5bd402b83fa 0xf5c0178d1883fb 0xac64e80b30152 0xbe083802d194a) (w 0x250a1f5c41d04b9 0x234018818d0502 0xa8c5a7820b039a 0xc8c5188a83054a))) (q (q (w 0x18942ea860d11a2 0x230c2b986b50d56 0xbc2ab855b07d6 0x1ec0548027058e) (w 0x32740598107071a 0x2c040168ca50056 0xc441868c20805f 0x1b940258980811b)) (q (w 0xfae1a3855f0946 0x38c2c98b8b1461 0x2346848b6f1bf2 0x624070445d883a) (w 0x940f08259013e 0x8f4109845d033e 0x2fa421f82390476 0x117625e81c7083a))))) (q (q (q (q (w 0x1c02d81891b01 0xf41e3845d001a 0x155410b8be90536 0xbc20e80a90fea) (w 0x1e3c0158743100a 0x327c1f287b9005a 0x202a22ec027087e 0x19541f5842d1712)) (q (w 0x306451881b90b9e 0xbcc17a81f301c6 0x159c05983d70b12 0x45c04f43eb8a96) (w 0xc4406e80df05f2 0x6a416b895b03da 0x4c00488cb0b92 0x13b402b81ab0382))) (q (q (w 0x128c19f83471016 0x1ee440283d700ae 0xfac01e878f0166 0xf9422e85670a96) (w 0x10fc3a1878f193e 0xac054802d004e 0x297c43c43eb805e 0x314417a8c1905fa)) (q (w 0x12c5fb803d173a 0x38c31285d51506 0x2cc5a789c10cb6 0xb43a1878f0f72) (w 0xf5c017802b0152 0x38c4ac43eb87d6 0x2cc32d89c10c4a 0x2cc4fc445d969e)))) (q (q (q (w 0xa6c3bd8b5d169e 0x157e19889ca8a5b 0x2bb22b2cc9f0b0e 0xf402586e50826) (w 0xbcc14d8b5914ce 0x191c2c488050fea 0xde40718a310ba2 0xbc054847f0902)) (q (w 0xb43c7802b0e86 0x155c2ac85670f72 0xfac4028c9f11ce 0x2fd409f4413804e) (w 0x327c2c389ca8b3f 0xcc401383eb0aae 0xa6c39b43eb8826 0x1362209c4470f5a))) (q (q (w 0x136601e8057078e 0x8f412a83430d9d 0x2bf433886250642 0x156425e80a9005a) (w 0x13641f58447004e 0x134c47680a9058e 0xfac01680270aae 0xcfc2d98d2a8b57)) (q (w 0x27ec4ec84ef01c6 0x16ce22383c7147e 0x170e2d9885f0079 0x2a42d5877b0166) (w 0x23b422384bd0ab6 0x9c01785570ab2 0x1caa2d5c3eb005a 0x56c36745e192e6)))))) (q (q (q (q (q (w 0x7cc0718c210ca2 0x136626c82f305ea 0x136405982c70b85 0x111c2f085ab05fa) (w 0x156c054802d11da 0xac0178567097a 0x15641f5855709a6 0x17545fb44d9804e)) (q (w 0x15cc01e86b50b57 0x1eb405984470b66 0x92448d45b38ef6 0x2cc30ac0570b87) (w 0x22ac0ad8c208c2f 0x2cc22384e30db6 0xbd42ea8a8a82b7 0x230c2b982fd0d6a))) (q (q (w 0x56e30b803d02b6 0x56c474812f0f05 0x1cda097c41d0b66 0xb426c812f06b2) (w 0x156425e855b0152 0xbc1f585570ace 0x161c2af80270056 0x10d2097c0270aae)) (q (w 0x2cc61e415b9166 0x11e44e1802e86b3 0x6ca23cc12f083a 0x31bc21685e7068e) (w 0x1814468859d032e 0x186c0c8808b0c02 0xbd417e831f12f6 0x2a0c518803101c6)))) (q (q (q (w 0x22e05982db17ee 0x2a520cbc41d11d1 0x109c2ba896b038e 0x199433488d1107e) (w 0x14b43c18afd007a 0xbc01580a9005a 0x23a409783d707d6 0xd0a26cc41d005a)) (q (w 0x173436d861b1556 0x1fbc01e808b09c6 0xa3c20987ad0f7e 0xac054853b088e) (w 0x4bc1eb83eb005e 0xa3e26c80b3004e 0x2a0c29e845d0f4d 0x23442ea860d0d56))) (q (q (w 0xa3c5a789c10cb6 0x9c29d84d90166 0xfac01782db0152 0x1cda147c12f07ae) (w 0x1176332841395fa 0x15d401e84ef1125 0x19a42ad883f0a1e 0x1cdc1e38afd10ae)) (q (w 0x2344213833f16d6 0x117639783d708ba 0xa3c22e84470e6d 0x4bc1f5802b0152) (w 0xb1c0cb428f88f2 0xedc0578384832f 0x25344808767049a 0x19c433286250baa))))) (q (q (q (q (w 0xf24328885901c6 0x2a840cb8783009a 0xb1c3c287470efa 0x71c02d8df6832f) (w 0x2843c4829b007a 0x109c214833f068e 0x1e0c57e866511a2 0xac2f0878b032e)) (q (w 0x360c054802f07ae 0xfac14782c7025e 0x107416388e9005a 0x65e01683eb051e) (w 0x1eb42238201169d 0xa3c2f081970ef6 0x2a4016812f07ae 0x1802097c3eb0056))) (q (q (w 0x28c452883050062 0x1754306831f1506 0x73418441978c4a 0x80619182810416) (w 0x28c42e6861b063e 0x82e05988e31b5e 0x82e10583131079 0xbc16d80a90e42)) (q (w 0x36241f58dc9058e 0xb40978af90056 0x9362be87fb0eb2 0x123c1bd83dd08e9) (w 0x14cc2ff866f04da 0xc1c0e685d90336 0x186c18f8323060a 0x173432d865f0d6a)))) (q (q (q (w 0x1ae40cb88e31b5e 0x1fec3e3824d01d6 0x9c29d857d0eb2 0xb1c01782db0152) (w 0x362405983eb1b92 0xb40978af90056 0xd1c30b81b2849b 0x1794136808f085a)) (q (w 0x7342ec85bb0bfe 0xc1c2e6861b0646 0x238c6d78a31060a 0x1f7c3a880b30286) (w 0x1ef40cb865b0216 0x111c1d8408f858e 0x1ad432d80b30a66 0xb6c16387bd032e))) (q (q (w 0x250a0a1c0270a76 0xb1c0a1897b060a 0x1f7c3de87510166 0x22ac62881a88287) (w 0x94412186d9007a 0xb1c01780a90396 0x362405983eb1b92 0x1f840168af90056)) (q (w 0x25ea121c12f049a 0x2cc0cc83070c02 0x107c70c419981ce 0x1814327853d0116) (w 0xc8c30d8c2b0b9a 0x1ad432d80b31236 0x39416d82c7032e 0x22c12181428117))))))))) (q (q (q (q (q (q (q (q (w 0x38c07280e70332 0x2a4013853b011e 0x2be4163802f05b6 0x36241f58dc9005a) (w 0x9343de87510056 0x82c38b408b825e 0xbc16d80a90116 0x36241f58dc9058e)) (q (w 0x1d440168af90056 0xae097824d0fbe 0x158c1ff84ab0761 0x16842ab86a707ce) (w 0x15d42b981d50ab6 0x6c429d86650d56 0x2a419180270056 0x2c5c33b890c805f))) (q (q (w 0x8940d984d5097a 0x16ec2cd85e50542 0x9c01581b10a76 0x201c58b8ca08117) (w 0xac0d88027097a 0x2b4129808a811f 0x1734302813b027a 0xbf41828307005e)) (q (w 0x42c054831f0646 0x1ef4608402f8266 0xec42558a01091a 0x156c2ab83e700a6) (w 0x4ec09e8573015a 0x188c2e6883f1162 0x2a4017861b0c3e 0xbe013802b0362)))) (q (q (q (w 0x1ad43ef85d506e1 0xbc3fd89e10afa 0x230c1f38ab8805f 0x2a416d8303121a) (w 0x22e013802b0362 0x175409d80a114dd 0x12f42ad85730d6a 0x2be41f38b170aae)) (q (w 0x6c4054808b005e 0xbe013802d0056 0xac097cac70361 0x21fc0d94143804e) (w 0xc1418385bb0bca 0xc7c19184c703aa 0x173441f861b0ae2 0x65e09d8daf0b9e))) (q (q (w 0x2a409d80a10c59 0xa820ccc02b0362 0x166c2dd887f130e 0x15c405684c703aa) (w 0xc1c1828323032e 0x2b41364197863e 0x17640e68daf112e 0x158c35086a30bfa)) (q (w 0xc1c0cb84cb07fa 0x186c18f8323060a 0x173c2e6883f1172 0x9c29d84d50332) (w 0xb6c0168af90152 0xbc21f8143121a 0x42c17e8676832f 0x30920ccc90d0266))))) (q (q (q (q (w 0x66418f861f107e 0x15542ad808f0152 0x10fc0a18027097a 0xdc2017c197005e) (w 0x15f430587510b4e 0x6343a38759112e 0xbe016802f0322 0xf9c58b86610979)) (q (w 0x6c46c182c715f2 0x65e013802d0056 0x6ca0ccc3e714dd 0x7342dd85e50d82) (w 0x1ce4393860d054a 0x754050819883ab 0x75626a89d10e56 0x73406780830b35))) (q (q (w 0x2e415282a319ea 0x32743a481990142 0xc8c0ea8ca500f6 0xc1c31285c70c1a) (w 0x230c35a82fd060a 0x10fc2ad808b0ae6 0x2c5c0a18557097a 0x6c4054853b07ce)) (q (w 0xbc013802d0056 0xe8c6db407b832e 0x14845c3852b1bfe 0xec401581b10152) (w 0x164a045c90d05e6 0x1bb421f808b01de 0x6c425e8a710a96 0x26120eac0270056)))) (q (q (q (w 0x65c37681c1087e 0xd4401581b1097a 0x23418f861f107e 0x2a425e81d505fa) (w 0x243401581b1032e 0x1bb41a88ad683ab 0x6a411e88788417 0x18940f9805f0646)) (q (w 0x15c442186b5007a 0xbcc105808f09e2 0x65c47980a90b12 0x15542ad8ab7121a) (w 0x75401581b1004e 0x65c017807b1b12 0x1c842be8716805f 0x82e48682ab00f7))) (q (q (w 0x662112cd4f0209 0x2c5c25e82438186 0x9c01581b10416 0x32941b88c9c8417) (w 0xdc4386424d805a 0x175412682170e12 0x10fc2ad85730d6a 0x6c41f381430aae)) (q (w 0x65c013802d0056 0xf2126c02f0416 0x1fec3ac8251874e 0x2fc408b80dc84db) (w 0xe3c6b480bd004a 0x10fc22a81b91b0a 0x156c2b388570352 0x961d8890d004e)))))) (q (q (q (q (q (w 0x115421d80bd071d 0x12f40458351087e 0xac0d885550b26 0x92045c3b1004e) (w 0x2a41d8808b078e 0x9c01581b111e6 0x243418982f503e6 0x15f40cb80a904da)) (q (w 0xbc1058d8900f6 0x243418982f3049a 0x3bc126802f00f6 0x934013802b0362) (w 0x186c10082a2804b 0x36bc2e785cd1172 0x22e05386430276 0x4c412c80991921))) (q (q (w 0x36a08bc18500ea 0x45c08e8045109e 0x61400f82f305ea 0x12c02b86d9007a) (w 0x45e05e813d0d8a 0x36ec2ad8c25011d 0xac0d88aed0aaa 0x2ca2047c90d004e)) (q (w 0x22ec500844f06fa 0x1b641d883770ca2 0xbcc047804b00b6 0x191c2e7883f0fca) (w 0xc8c11e86650ba2 0x3bc08b85cd0c36 0x1d443ef808b071e 0xc4c0128af905b6)))) (q (q (q (w 0xbc1058d8900f6 0x9c479824d121a 0x2a4016802b0362 0x1d443ef8251032e) (w 0xbc1058d89004a 0x3724012c24d0152 0x2f46c184fe805f 0xd442e7843d107e)) (q (w 0xf9c4e8872f06e2 0xac0d88b17097a 0xb4017877b004e 0xf9c2ab8589004a) (w 0xbc013802b0362 0x370a012c025020e 0x155c0a183e30aca 0x6c41f38b17097a))) (q (q (w 0x327c017c0270056 0x243441e8025804a 0xa6c0ea8d888117 0x2a42c48c9f0aaa) (w 0x24340458dc9004e 0x224c25e4117807a 0x13bc2ab8555085e 0x10fc46185750ab6)) (q (w 0x187c41f802b0362 0x45c64f8197063e 0x22c6e482fd004e 0x30e4089411d8152) (w 0x36140dc808f03ca 0x187c41f830d042a 0xbec64f8197063e 0xc4408b802501c6))))) (q (q (q (q (w 0x24340458dc905fa 0x6c4013811d0152 0x43418f408b8056 0x18942e380cf0f5a) (w 0x2dec35a87190df6 0x353c01780a90ae6 0x121c63280a1087e 0x2664479884f0902)) (q (w 0x156c0a1802501c6 0x6c404583e70aae 0x213c6c180270056 0x22c1f381431332) (w 0x6c4479802501c6 0x96013802d0056 0xb601682751219 0x2d22017cc551839))) (q (q (w 0x1e62045c3470b46 0xb443d2408f9a4a 0x79457f40a98de2 0x7d45b3410d92ae) (w 0x45e0ed8a388227 0x4760ab812d1915 0x1d0a0a1cdab0f71 0x383c3bc41978bc2)) (q (w 0x7d6168885483ab 0x1ecc3dc86f70de5 0x359c3a142018f5a 0x2d645a6420b8e7a) (w 0x114427424d876e 0x23ec0f0852484a3 0x29c46541b7836e 0xa0616586f684db)))) (q (q (q (w 0x24ca147c347084d 0x25ea155c1af07a2 0x26dc6c44371858e 0x2f4c0ab822106f7) (w 0x1a5431289010646 0x164c2908abd0d3e 0xf1c6e48249121a 0x2f4c3bb873486fb)) (q (w 0x186c5818901091a 0xc4c18e822100f6 0xcfc1be82fd05da 0xb1c21c843b0a9e) (w 0x74012827515f2 0x37241248c9f121a 0xdea1bec3b1078e 0x8860ab822102d6))) (q (q (w 0x28415186051122 0xec413183c706fa 0x9413a8af9058e 0x92464f890d003a) (w 0x884486437b9b92 0x148434d42219b92 0xbac11e85930646 0x36142a7823b0472)) (q (w 0xb1c0d583c7143e 0x327c13a8af91b92 0x243401283b10442 0xdf61bd803d003a) (w 0x7cc0d48d8510f1 0x181411e861b1b7a 0xf41be889707e2 0x327c163822106f6))))))) (q (q (q (q (q (q (w 0x2be413982631b92 0x243400e802504ea 0x7407783b11112 0xa24278852286f7) (w 0xc7c2ba81cd049e 0x20fc265887f0646 0x19c433488570c4a 0x327c1e38afd058e)) (q (w 0x9d457c8dc90442 0xec4486801d004a 0x7360c6837b087e 0x9413a82ab15f1) (w 0x15d2155c90d003a 0x22c435584af0a62 0xfc4163860b0c0a 0x37241108c9f112e))) (q (q (w 0xec41bd843f039a 0x74131827515f2 0x12120e6c025121a 0x24621bdc4831676) (w 0x10b21bec3b90cfe 0x1cf21c2c2a71192 0x1e321d1c7890166 0x342a1d3c7790af6)) (q (w 0xf460d381a1034a 0xf8e3f085810f39 0x10a43c480ab0e01 0x5c436d43eb851e) (w 0x5c66b187190f5a 0x18e21ffc1651051 0x107e1da8391064e 0x32d40bd8db5011d)))) (q (q (q (w 0xf6418f445d9a76 0x109c1a383a287b3 0x351c57e43a38852 0x1e942c087e888eb) (w 0x154c288847e88f3 0x14a426881a90ace 0x13660bf89ec891f 0x138e37482d10e85)) (q (w 0xaf415a8c1f018a 0x10fc223812e89ff 0x95c12c8b6c825f 0x322a295cbcf0a47) (w 0x67c295452d8626 0x14ce0e3823a8a57 0x9a29ec0ff1b11 0xc2c39d853d16de))) (q (q (w 0x36400989688a7b 0xb6c11188831706 0xc2c39d80710a7a 0x10dc01340718132) (w 0x309c5b3805b15da 0x7c50e407180e2 0x148c5b6830b80b6 0x15a42958c8b00e2)) (q (w 0x25b45a4407182ae 0x2cc12f452b89e2 0x92c415453d868e 0x192c1dc4553809e) (w 0x1ecc56e87b88abf 0xaae15583f08ac7 0xa5e06f829701b5 0x1e5c07580ed0e1d))))) (q (q (q (q (w 0x98c01240ed98aa 0x10962d384248acb 0x161e275833f17a5 0x2dfa2d1cc410f01) (w 0x5022d9c33f15d6 0x175432a842d08e2 0x14da2ecc64b0c8a 0xb4438845e18492)) (q (w 0x17f60ba87f48bcb 0x17fe3fa817d0dc9 0x16622f2c5e50dcd 0xafc16181d903de) (w 0x7be058826683b3 0x234430285430851 0x9c139802484cf 0x18661b085a48c2f))) (q (q (w 0x1b9c37d81750de5 0x5b60b687188c87 0x197e3c188e30e6d 0xf240268cf90ba1) (w 0x25c43c846618ece 0x17cc15282690096 0x9a605385d50c1a 0x1154134867115f9)) (q (w 0x9ec6c1877b0f72 0xd7c20042698de6 0x9ec22a8afc8cdf 0x251c3a783628cef) (w 0x17cc04082a31296 0x17542e3860d107e 0xf433b86710cd2 0x1e9c13d80a704d2)))) (q (q (q (w 0x1ee437984550e96 0x9a040cd830ef6 0x3612134c0c50fce 0x308c0fb8c31163a) (w 0x1484036427b8f62 0x33743d68bcb0316 0x9ec16a87b90de6 0xae415d87e7029e)) (q (w 0x164369805f007a 0x1edc6968895018a 0x225400780c50fce 0x31dc256406d84d2) (w 0x5ce1118173102e 0x1c440b980590da5 0x29f459a83c7090e 0x1eac1bc804b0f5a))) (q (q (w 0x5ce28181070702 0x1ee2134c44715f9 0x1b4c66e83cb0a56 0x164276827b8f66) (w 0x17c01e800f0022 0x9ea1c0c7a90096 0xf402583810976 0x33643d4805900be)) (q (w 0x17ec27887b884f7 0x1dec66e81af0796 0x1ecc0258d3b1102 0x17c01e800f16fa) (w 0x4413d80590da6 0x98c5bf838484f7 0x38c2388c8905f2 0x1ea4440877b0166)))))) (q (q (q (q (q (w 0x17ac00081f085f3 0x74c10285990b36 0xa9c152822b04fe 0x173c2e888b90bee) (w 0x12c0f682f90282 0x1d2c3d785030a76 0x9ec39780b30b02 0x22043bd81af0f52)) (q (w 0x3c0088b7d0f66 0x50413f8c788003 0x17e445c85a7054a 0x6bc11684090bea) (w 0x22043bd80b30002 0x14ec0258d3b0b02 0x1eac13d872f0f4e 0x445be87b30f52))) (q (q (w 0x3842000c03d001e 0x5a469d86611102 0x11cc6ea41d38da6 0x16c0e987ac840b) (w 0x2df43d987a90002 0x9ec397800f0022 0x2bcc2a880928003 0x194407180f70f22)) (q (w 0x9ec397805b0da6 0x10ec21f8bb30f56 0x443d68001001a 0x3ac189871081ef) (w 0x94408e41d38f56 0x802128c7b10ad2 0x1144da82f99b06 0x3dc13d80610f62)))) (q (q (q (w 0x3c0088b7d0002 0x4b40c282f88703 0x1c440e982510702 0x1eac39780e301d6) (w 0x9ec030800d0876 0x220400080ef01ee 0x3ae007801116fa 0x1cbc02583c713b9)) (q (w 0x3421d843f04f6 0x3ac00880010f5a 0x17ec11e8b5481d7 0xf1c2a584f114aa) (w 0x1ecc18985270b26 0x213c02287b90f5a 0x6bc0758c8b0ad2 0x1ec402588810ef6))) (q (q (w 0x10ec39787b3000e 0x445be8bb3001a 0x9ec030803d001e 0x34ec00080ef01ee) (w 0x10fc40987a88003 0x174432389dd1692 0x1cbc02583c7027a 0x2df400087b304f6)) (q (w 0xa3a075c00f0022 0x18fc70183870d6e 0x19545f7828e81ef 0x3dc1df8b490c8a) (w 0x269c3c880cd01e6 0x1e9c3d784a30ef6 0x108425540f38e96 0x24042ea8665027e))))) (q (q (q (q (w 0xde424383bb0c96 0x3cc1eb84850902 0x140c02580eb01c6 0x119413d872f001a) (w 0x33645bf87b30f52 0x3c0088b7d0002 0x87c0a040eb8f5a 0x196c32b85d50c8e)) (q (w 0xf1c5a440f38856 0x1ea407bc6570c8e 0x281451b41d38f5a 0x1acc34187b91256) (w 0xf5c23f8379084a 0x3cc09a81d3051e 0x1eb43d987a9087e 0x156c61241d396fe))) (q (q (w 0x123c21285930d66 0x11fc4f2811f06f2 0x4d41eb877b0902 0x111c079828f0166) (w 0x1ecc3d487b902ae 0x36c5bf8c8b0f5a 0x22340e980df057a 0x33642b481570e5e)) (q (w 0x1c0088b7d0002 0x9ec025800d001e 0x1ecc3d480f701d6 0x2df40008cd90f5a) (w 0x127c025800f0022 0x9ec00080eb1916 0x146443d851e81d7 0x234c5ef833c81e7)))) (q (q (q (w 0x16c4b789b481ef 0x185c5e781a8826b 0x1fba0e9c4e1138e 0x87e3ea880b159a) (w 0x308a016c02d0039 0x133c15c82bb03d2 0x9ee69086fa84a3 0xbe60d283390091)) (q (w 0x324a1c0c2d3189d 0x34f21c2c1a1034a 0x36d43cc43bf8492 0x1086031803c8813) (w 0x322c0bd8b050c85 0x6ac20d442582e2 0x17ce0cf899a891f 0x2cda330ca1f0361))) (q (q (w 0x2e9c37346778026 0x96450686c90bca 0x1c7411c823b1922 0x2a3233fc1c30e4a) (w 0x1b245fe869384aa 0x30fc02d82bd0d47 0x284438c84250cfe 0x1c94603871f09e2)) (q (w 0x2ff427886928cff 0x2cbc02d871f0d92 0x1a9e38c84250e4a 0x1c6421288690431) (w 0x2bf210cc72509e2 0x1c3c2c08717025e 0x6ac361866903a6 0x1a8c10c823d0836)))))))) (q (q (q (w 0x1c34392871d09e2 0x21a43538719084a 0x71c25b41d38cfe 0x1a9c0e9871f096f) (w 0x12da0e9c67f10d2 0xaf442144b7965e 0x19fe4f48a2f0ab6 0x1c5c1e3812f077d)) (q (w 0x19fc353c70f0b02 0x13c438c8219084a 0x74c01e82490e4a 0x19fe0e489de8433) (w 0x1abe27381e91809 0x7041548ab705ad 0xa742aa42a98d5e 0x1b9c06e809f11c2))) (q (w 0x18b427787151896 0x21ac56b84e50666 0x1c740d58009002e 0x19fc154870d0e4a) (w 0x2610c871f0cee 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1094503916698198080),(2,1787965338231652362),(4,8966135525158318252060),(13,12215115830),(14,1982682),(16,96217939001497),(18,1917106),(19,1982698),(20,16241868957),(21,15704932439),(22,15705260215),(23,8043618171432042995739),(25,747805852612901954708832616486),(29,62870636585529175610343564),(30,1425454),(31,455995985973440741594506320497503442706446),(32,2398328957002716545055),(35,19647110851799450009255968),(49,11812593815),(51,70729023352407690131652624),(52,6510901100098929594213157218484241),(53,188030850195478),(54,7932942225441410990144),(56,6899870500373311791134),(57,1288125153087315990),(60,486424495964504081),(61,128657491460124),(64,71031107201812666079772703),(67,1022662087549966119252370128927),(68,465561775529117575924051373723523234676770),(69,3837386685927330725902),(70,124807254859944),(71,102264782405665),(72,64987511112390551940628494),(73,1058448728716075162),(78,106397794988027802357596174),(81,56523849400633970967961614),(82,18943588268311194510422005431646044192),(84,837753097937174585),(102,15089733922307694649371),(106,1094503917571096746),(117,133606434529344),(118,8043618172539943247899),(119,133605495619799),(121,71032730740451889146880014),(123,8966176092744169758924),(124,222849156487367541195838472202),(130,128655343976476),(131,15704997952),(134,1040455770481967273),(137,129204428857517),(139,100617193595030),(140,6309146801864008130574),(141,86871888756769),(142,8117414156033902870561),(144,121508115734677),(145,247617327702699892612557717535),(146,6899906540717217112215),(147,10201727009),(151,1094495114095239257),(154,68916704736816650817577105),(161,10604183585),(162,12175328519692265021450),(163,100617059385495),(164,30409133005207464730926401968905789454),(165,720663361889706129),(173,11843354684208932642848),(175,3579078221848289452046),(182,702614322790277145),(183,711654513232846881),(184,10470162465),(185,5866708689015257169967),(188,2454411749008239845541545320333334),(203,100066161795102),(204,1094501717742641302),(205,14905419600110310195234),(216,1753174),(217,1324114368627277863),(218,1324114369164148775),(219,8966176068551893704873),(223,56220917365828906513711120),(230,15705260247),(232,237501491576880),(233,8966135529556364763164),(234,102266795671609),(236,64473683330876377718920003313610309666),(239,100617059295386),(241,62870562861605474578579596),(247,11437373171306787553299),(248,10994736881380184383498),(250,36573806509514865384882201),(254,36574286124867380379582496),(256,1035911481474351136),(257,1950089428668399654),(258,225331384312119664761597247502),(261,569500176249356255218192613406),(262,123616354638624696635285538),(266,1094473677444317352),(267,120409074057373),(268,8966135519107447529500),(271,12987543773460409483296),(272,128657490976801),(274,8634062630275668721692),(287,8670992143371077992590),(289,1094501717742641311),(294,183628106121230),(296,8597025012095827361942),(301,12148154542),(302,1053959973032108121),(303,31435871654542306642878486),(307,1022573837773095336522956595222),(308,1585333595798167584),(310,16926990828142991851642905),(317,376370345749260619233137909792),(320,4464575989929335848985),(323,29319845686869884500394006),(325,14430052505),(327,1540287703315832914),(329,8966135553749580988598),(331,7969808679346279465096),(333,6899883960038326534175),(341,38884584370696058699427461822308278304),(342,120410953392282),(343,96768432914478),(344,500915584596579397276623123355137135149090),(347,73148609309874236937257110),(375,986375740105891990),(380,15369207949),(388,247606446115881701997610811420),(389,53199193202680189032800401),(394,120407261962397),(407,14499591248083033849922),(417,127005405601937),(418,56826586155609843855182518111602655242),(420,454634856546371332106716069926179239952450),(425,1058448728514207819),(428,12618036865013211652127),(429,8043613682685285965914),(433,222109201236019),(435,599229474140420830169101885471),(436,1094502817254269129),(437,12483125315),(439,15638077643),(440,36572404390318332344270870),(443,436899743470403601),(445,1089991520709853338),(446,4464575980584493694990),(448,55315034689386229911437448),(450,128658229903540),(451,12175328519691929477130),(454,15704997955),(455,128657491427352),(457,87421241901089),(458,8671010157771131052174),(462,79172890517519),(463,8929287102147990094003),(464,7564079388915934544008),(465,103371643899066700337438802),(466,6825763725618608209952),(467,133053390700598),(468,8412701700842472407194),(471,963870386419859479),(472,15705260128),(473,129205167054897),(479,31435650374691410231549984),(480,129205167022126),(481,436896997509955606),(482,1837523629186359362),(488,16242221242),(492,1349350269887736204471605127866178319371632672),(493,240186966941090537341242687500),(495,12470512453668838203410),(497,15369715898),(500,120410080764061),(501,103371643899063401802555474),(504,36572404367797585294180384),(505,436897547064442894),(511,31133418919791600020480025),(512,2028471240184721324206693776793610),(514,102816485294234),(515,109410936954929),(516,14631256160),(519,11806735945873540644896),(521,1585353936158851102),(522,1288065229636452369),(523,69521130230665477202558990),(524,15369732284),(525,91268995096625),(527,6774587281134563412350251209130054),(528,11812397102),(530,85768417058849),(536,130568453148416927244681254),(538,12987052816778924843040),(539,133605830910133),(552,1058472916629209118),(555,2434136767347830231678982132613144),(558,119859250921505),(559,16241279057),(560,7626485626920758319577906935300162),(570,3800466176732373336096),(572,14631256184),(573,1094503914618151085),(583,78069688049703),(586,247616118703174372530829410332),(588,1026942225773822109),(593,26297162157928485549760526),(594,1292580927314640918),(601,292766963208470545),(602,117570471175457090184601610),(603,15503999151),(604,194621209395299),(606,15705358563),(607,16242229475),(608,16242262243),(610,16443400371),(619,788217906391629969),(620,986375740105891982),(622,31435871654537908059422734),(624,1058448728581857422),(625,711652308370792478),(633,1400676665629884454),(637,13282196222757367775272),(639,7932924208287813410846),(640,15638003880),(642,123617129618052973334986786),(646,9039999101135031689382),(647,73752592000782358588809248),(650,193528609906720),(657,6641625099887354978334),(658,1094477526137757862),(661,4464575984433455562766),(662,103916399476769),(663,11437508310082001494038),(665,127005338452110),(670,31435871731103500308176927),(672,31133049957870934872547342),(673,93696068076206599713513494),(681,3800421136335905349649),(687,237499880882190),(688,120409073991837),(689,1657451112078770224),(690,1916979),(692,10604445729),(693,134706416484532),(694,911230258850714928678986711072),(695,849263441162063704976221536281),(705,1751962934324183098),(706,111611974221965),(707,100953866267494516076699679),(712,4665484102188652763256395961466894),(714,1751936541212688394),(715,36573843362457421347078166),(716,14315123789751604543522),(717,2312442300355490579888528234397714),(718,1823994135250616330),(719,3579001634266345029646),(720,15089887040847405711394),(721,8043618185727237677083),(722,32947139713123221101887532),(723,3514655),(724,3547451),(725,1950084479322415126),(726,86864707313694),(727,1589806406348046353),(728,2730433400723600564246),(729,73450914538241742059659328),(730,1035914782559297551),(731,15369224225),(732,1179729),(733,14499591230488700059682),(734,3318037),(735,3350805),(737,19647110815760756311769102),(738,3514649),(739,3547417),(740,14206428078128464511811598),(741,3416349),(742,3383583),(745,86867861430287),(746,3547423),(747,14647165183078376472610),(748,101250895091998261088796686),(749,1783488131715776570),(750,1801502530225258554),(751,1837531327244222522),(752,1657384041869484079),(753,3186983),(754,702645112874147868),(756,202317119365137),(757,3186987),(760,133055269781593),(761,12148154512),(763,3481903),(765,3837283081693209870350),(766,65975060013085),(767,79172890796065),(768,34456821090472030252523530),(769,2312457168331085211591417321242682),(770,3383607),(771,16624574905800796888285198),(774,3547447),(775,3383611),(776,1441187618913378336),(777,1062978719374221482),(778,2398328957002045448214),(779,15705006261),(780,269902968972667826779395211308),(786,3547457),(787,1094498968896454834),(788,1396207697397170198),(789,157786428899360),(790,127008090284182),(791,14942313105852063088706),(792,15052993570294320398402),(793,3252579),(795,411078048925822023393198867443441444667426),(796,55497419007053436558229601451265015874),(798,133053592027315),(800,3285347),(801,85772107784216),(803,3481935),(804,3514703),(806,3318099),(808,436897544447148049),(809,29319845722928921377816598),(810,3449175),(812,129207784399021),(814,129206173704365),(815,450657930411919904025178538010),(816,14497235030),(817,3579060201952221806617),(819,1967611635298214628990811881299983),(822,1058466873409683661),(823,16617236411973846406574652797659201545),(825,102815746203675),(826,11806208973589243494429),(827,15503999127),(828,1062978719843836079),(830,1089973926376063130),(831,127008761110678),(832,8412557571909225906326),(836,297137347494716231541116469282),(837,1504258906900848714),(839,127005875183673),(840,1441253589946695712),(841,3837283091039662637073),(844,534846318737317434148089176200),(845,176478864670768),(849,386280817423904424652144115740),(850,1771099121151472033814),(851,40379073286426964950593634178540240924),(852,3984857043629607616544),(854,100957481266341228285886534),(855,127008761127078),(861,10884029392041627942946),(862,2951812335760220307470),(863,2730433392477196206094),(865,1042418959786412277015595376678),(870,127008761258150),(878,810742502202146832),(891,4464575989929402957849),(916,837753099548024890),(935,122406174417886809864421391),(944,87971601793039),(948,1589895470011703334),(949,101716705263788),(950,1089973376687325334),(951,183623139598350),(952,1089998115900416159),(953,1441253589946597408),(955,100953275899622720009322576),(959,14508844018487257410486286),(970,963872582959571002),(998,61146921962684447436697584575447400482),(1000,819734300642762767),(1001,113652751966364216383176756),(1011,1094477526070411414),(1020,1035926881885814886),(1033,1094495120471548102),(1034,1639370194860736556),(1036,11678122033),(1037,183624952004678),(1038,125359158403281),(1039,1058449279075868826),(1040,3383655),(1042,2629919),(1043,19647258430245742634549270),(1045,31133049948863736691679246),(1046,19647073935791654179119126),(1047,15435898976),(1048,126454038577241),(1049,8486186887577254764633),(1050,19647258394225192691089440),(1051,1950094376537817120),(1052,2941215),(1053,19647110820264355939172366),(1055,3449209),(1056,8929061902373466005673),(1057,36574286156377732283752480),(1058,61146942240142593863819813062277922882),(1059,4464634540025241534512),(1060,837722313356206107),(1061,119311240405144),(1062,1094503917638443206),(1063,1026940026482163865),(1064,3383599),(1065,12617969311017995788313),(1067,36574286124865180886564896),(1069,1693419988130259032),(1070,133604018970807),(1071,3579064692907532607510),(1072,127008090284215),(1073,36573843430029008950460454),(1076,819740898450939932),(1078,1026940026280878283),(1079,486432745187573774),(1081,269902968788123804504984715298),(1082,1058448728514674830),(1083,11142297321521979711530),(1086,1094478076094898346),(1087,1441187618644942880),(1088,133603213631631),(1090,127008090284185),(1091,14631256171),(1092,15705350362),(1094,10604380193),(1095,871575682010008341325995057232),(1096,124523823969265791388745760),(1097,127558852591791),(1098,968374535870169230),(1099,11437526296992653131814),(1100,119859250970654),(1101,118211527385238),(1102,4464598511228893798470),(1103,4464634542775094149168),(1105,292766414526480415),(1106,101167352111254),(1107,3288653839),(1110,19647258394216945615552526),(1112,3514721),(1114,29319845686888028321480733),(1115,2951812344557387202574),(1116,3449143),(1118,1089973926376087722),(1119,648575525241348134),(1120,2398328957002448109582),(1121,36574286084320138514333728),(1122,2629943),(1123,2398324453952576544793),(1125,16926990828142991851642902),(1126,2810143),(1127,26599578080260235488083990),(1128,3383639),(1130,2547999),(1132,1292563332980850710),(1133,133055538454671),(1134,3547439),(1135,3247018815225808371782),(1136,116560246309013),(1137,26296202859679909463449626),(1138,1040432131183337622),(1139,125359158419656),(1140,117659958714422),(1141,12654903332112488210463),(1142,12214599737),(1143,963869287847886934),(1144,14315123807345938333762),(1145,16309330098),(1146,1589797059895279630),(1147,29319845722916825407553568),(1148,986391133402873998),(1150,1062978718233223343),(1151,1094504467595583658),(1152,3383631),(1153,436897547332878350),(1155,2941271),(1157,2951794321361710825489),(1158,15705260218),(1161,1040432130981970062),(1162,8486340029205837258813),(1163,8929061886975671803965),(1164,1612355193964904486),(1165,19647110820264355939139598),(1166,15369650290),(1167,14508844000472858901004302),(1168,8486340030308973068315),(1169,3481969),(1170,1053944579131490446),(1172,129207784661197),(1173,13872496542763082063959),(1175,968361341596418201),(1176,12416630957),(1177,8486484158686758821927),(1178,103366643761203),(1179,767579650770084912868771586086),(1180,65289669010057027776749704),(1181,1544801199621603384),(1183,3579082725450802839584),(1184,71946493676246668789299004826024402958),(1186,13208332681419566800943),(1187,13872496542212319518776),(1188,127008761258159),(1189,13872496542762679066649),(1193,128649974456375),(1194,19647258394225192691040270),(1197,83567246254135),(1198,86871888822305),(1199,990912328639144095),(1200,13208332681418425950255),(1201,134706416500947),(1202,129207784259693),(1203,11806461196059701379097),(1204,1058448728514674833),(1205,13872987471405342195766),(1206,184175177629744),(1210,1026941125658230984),(1212,26296534923593984359268377),(1213,19647258430258388293386262),(1215,96218677321870),(1220,10201014327),(1222,1094495120404332698),(1223,3449191),(1224,968389380955103382),(1225,14430126247),(1226,8412710711340798935190),(1227,118211594494102),(1228,120410617782426),(1230,747680009636225049),(1231,1058466321506099357),(1233,1693488158186733624),(1234,1058442131310518414),(1235,1094477526070509718),(1237,1094477526070542490),(1238,1585320401054203921),(1239,486445940870971424),(1240,1094495120471548054),(1241,129207314784410),(1242,1026938926232289433),(1243,102815075917981),(1246,19647110851799450076315670),(1252,716156463458951214),(1254,16926990841650492131688462),(1258,436899747296002062),(1260,29319698144468883111936022),(1261,101167352111263),(1262,29319698112917294823981070),(1265,8412683687543608795336),(1268,1099011914909311159),(1269,202317388062768),(1270,986376289995956366),(1271,193520556802080),(1272,819741997224288271),(1273,3579064711052293357600),(1274,102815746965565),(1275,100065759207481),(1277,29319698112917294823981078),(1278,202317388120161),(1279,26599578080272879938953242),(1280,1585333595798052896),(1281,127005942538393),(1283,65289927295978364233457804),(1286,12282306713),(1287,133606435258599),(1289,15503999081),(1291,127558851551271),(1292,29319661219450040407744537),(1295,14497276114),(1297,486445940870824006),(1298,120409073909919),(1299,13356171447),(1300,10201276503),(1303,133603213639863),(1304,10551929453568162258970),(1305,1058470170803519662),(1306,289712427268365160154757873716),(1307,1612355193965133894),(1309,542278793642921171429886263318),(1310,824254950418817166),(1311,36574286156395326617550880),(1312,15571149026),(1316,3579082725450802528270),(1317,436899746356125713),(1319,227055661301830),(1320,11437373169657520209951),(1321,1094492921246490777),(1323,3984933617466851196945),(1324,12323470003356264169486),(1326,36573843362462369485094944),(1328,36573806468974221797482528),(1329,8412701696994047139994),(1330,127000640020519),(1331,333283966692048913),(1332,1657383492113752112),(1333,1445708812606111776),(1337,1062970472500002995),(1338,289712427268365154106101604386),(1339,1860035030454779974),(1341,11806956639297712128032),(1342,990912328102273183),(1343,15089887047994768236578),(1344,8194885798074113179567715988537373),(1345,10551929453568162258958),(1346,8117346603139205382289),(1348,120960976576587),(1350,3837283091039662768160),(1353,1094502817254269082),(1355,1589806406348177440),(1357,1089950282311655439),(1359,2744641),(1360,819734301381173264),(1361,15906463915),(1363,14564376781),(1364,100957333674372041076719688),(1366,103916332564659),(1367,1094504467595583690),(1368,819754099772031030),(1369,133605831139541),(1370,972895730301067417),(1371,133605830860978),(1373,123624987840963528620261394),(1374,1657384043010334767),(1375,15532703509396941709399),(1377,127008023134391),(1379,133605361385687),(1381,486445940870938656),(1382,12987052816778589241376),(1383,127008761110687),(1384,79169132552207),(1385,133055538471123),(1387,127008761389254),(1388,468427693734887456),(1389,3837359664877174784017),(1391,16926990841650492131713038),(1392,824246703410585742),(1394,15638143153),(1395,111611974123661),(1396,12214255646),(1397,8966176092744169619654),(1398,8375664079363223412878),(1399,1855536377958367264),(1400,1058470171877400746),(1401,1058470171877269679),(1402,968375087236767897),(1403,119859251167286),(1404,128657491673142),(1405,1360173952038944806),(1406,193520556769312),(1407,1040428282691272873),(1408,15704998008),(1409,3579082717203257483296),(1410,10671562897),(1411,197369317138502),(1414,118761685827751),(1415,571996609764109550677863374870),(1417,1094498968359354550),(1419,1094498968963571890),(1420,1072111387911702669827462397966),(1421,1040432681274695830),(1422,977382834770772112),(1424,11806208973588706598929),(1425,601708682971479263127449272524),(1427,11031603344631304355874),(1429,128107534688406),(1431,15503999119),(1432,1040450275608436886),(1433,118210788769881),(1434,120410080534685),(1438,1035927976296177703),(1439,8966144560948097646746),(1442,56220880431764381983047706),(1443,86871082655759),(1444,1504258906229702670),(1445,1945606172422307854),(1447,12617969311018801094687),(1448,118209782366383),(1451,26296202859679909463449614),(1452,183624952004622),(1453,3837386691425358921766),(1454,86865713946639),(1455,1089970077414260850),(1456,837768498281513018),(1457,986391134678106271),(1458,96218006151321),(1459,11812593834),(1461,1035914781552861214),(1462,810742502202261534),(1463,73450656103665879947215002),(1465,98967590600768),(1466,100617260753049),(1467,103915594293407),(1469,36574286124867380446691360),(1470,1094503917571063974),(1471,126458199072832),(1472,1094503917638443174),(1474,101716571013289),(1479,121510666354899),(1480,128657559011482),(1481,837765749569536142),(1482,1860043276859138130),(1483,1040432681274704047),(1484,129207784300717),(1485,118209245339802),(1486,842269349196808334),(1488,100617059385486),(1489,702645111263797276),(1490,981868288160776281),(1492,1914087023149891622),(1493,968390482211307670),(1495,56524034363536096271450254),(1497,14430126223),(1498,986391685037899935),(1500,8929070911222122463386),(1501,31133418919791602235080726),(1502,53199082463666751791022216),(1503,102816485359786),(1504,123314123386407213708361757),(1505,8670811983991813693582),(1506,1058470170803527855),(1510,127008761053359),(1511,96768768680081),(1512,96218677321873),(1513,1504246260704862239),(1514,1657391190574424112),(1517,990912328639144093),(1518,65289853522512868277403784),(1520,1089973376687399062),(1521,5829855740962542395422),(1522,13208337187767973240879),(1523,4464575984983681204262),(1524,14362542169),(1526,14027415752),(1529,10738720922),(1531,1288055334098952214),(1533,3579064702804748001312),(1534,702640713217220636),(1535,8117553796211801309340),(1536,113947088066166841755746318),(1537,702614872478982169),(1538,127008760987814),(1539,127008761110703),(1540,183632065732622),(1543,8707921672960638042284),(1547,128658296356969),(1548,98967590600824),(1552,124806650757288),(1553,8412557571359201657000),(1554,1693419988130259000),(1555,129205167063215),(1556,1099011914909573335),(1562,8412557571909225906343),(1563,127558852731046),(1564,1053969871388991654),(1565,235851754438688),(1567,12349530255),(1569,1040432681274720431),(1571,118209849516198),(1572,1612345298024849446),(1573,4464580488031405129753),(1574,8375664084311025746090),(1580,15704998003),(1581,113647623771502378138214455),(1583,69518842685763405895426071),(1584,98967590600800),(1585,1035927977906790439),(1586,8966144560948835467414),(1587,1094495120404390089),(1588,3579082707306042089494),(1589,1504242962169978911),(1590,8117382631936224346265),(1592,16241279009),(1595,13023883245182758805518),(1598,68623707732133950399835851584589807650),(1599,113643491624268673533354039),(1601,6715425585332478287929),(1603,534845109737661303627906728072),(1605,10604478497),(1606,981870487184056384),(1607,12483190848),(1608,1026919682966642856),(1613,511822898926746058105587992600947309428764),(1614,128655343992862),(1615,15705260152),(1617,128658297274470),(1618,128655344189494),(1619,837756396002205711),(1620,133053390503966),(1621,1058448728514699406),(1625,711652310518341665),(1626,119859250921496),(1629,837753100084912186),(1631,126451958227008),(1632,981863889644150799),(1633,11142815284410213326886),(1636,128658297012326),(1638,981886985429156008),(1639,3579064707751946223647),(1640,1657384043480096815),(1642,127005942538399),(1643,100616052662417),(1644,133605361377423),(1645,79172890648591),(1646,9664077871),(1647,1099011915513651410),(1648,8043483056850581823504),(1650,1058448728111824942),(1652,1884256),(1654,102264246001680),(1656,102264782872600),(1658,128655343943704),(1659,119859250855952),(1663,1504258906229186574),(1665,828762948696850585),(1666,1094495670428688586),(1667,126458468450406),(1668,963869287847886937),(1670,126456320385126),(1671,16241868896),(1672,12483231859),(1674,117660227149882),(1676,15704997984),(1678,1612398076126617698),(1683,176478126538784),(1689,57128054056024804384047118),(1691,31133418919791602235424800),(1692,8966135553199758074039),(1693,14631256128),(1694,3837359664879322398752),(1695,36573806509519263431516192),(1696,16241868864),(1698,945838393240854617),(1700,1445708812807045149),(1703,120410617389210),(1704,1035914782559707169),(1705,66497856869826268782346380),(1706,121510732693532),(1707,824246153520562329),(1709,14832845003),(1717,8080642281021287686286),(1718,8929210538203599462559),(1719,118761685573782),(1720,96218677297201),(1722,968370137823649937),(1723,233653200756753),(1726,6530615820439255449632),(1727,837748699890663473),(1728,65289816399338940839149704),(1729,12215058489),(1730,14497276047),(1732,128657491476510),(1733,15504023778),(1737,1053921484755968033),(1738,128653464518689),(1740,8633859946850014077069),(1742,128653061865505),(1743,837756952133451792),(1745,968376734893449369),(1746,119857371365409),(1748,1892581),(1750,1441187618913452079),(1759,819741997962543137),(1760,1058467422225785007),(1763,4464575989931819008032),(1764,15705260096),(1769,824258249557745814),(1771,1360182748199043086),(1773,819738700904136727),(1776,1585388571379499040),(1777,3837283091039662759968),(1778,96722736381154319414001696),(1781,8782530966338704686193726175051807),(1783,1585320401322639377),(1784,1058466322714157231),(1789,1012721392766666868564733173774),(1792,13208904651217364893760),(1794,123323051700608133906350132),(1795,1058448728514551950),(1801,85769960300575),(1802,11807006178347145617440),(1803,1360122824748253222),(1805,1072087206259336866963938205728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17a40ab8bbd0d91 0x1ac4312892310fe 0x31fc38c409f8d6a 0x6740f28715013e) (w 0x3014005835109de 0x21a400484ed09ce 0x2cbc33b867f0e1a 0x74c01e82190e3e)) (q (w 0x1402004c7110e4a 0x21a2005c37503d6 0x21a204fc2bd0572 0x1c9415e85e51406) (w 0xaf4517886883a7 0x111c6c281b083d7 0x86638c8725087e 0x1acc458842515f9))) (q (q (w 0x1c9427882190aea 0x1a8a10cc7110e32 0x13ac38484ef00b2 0x3c008871516ae) (w 0x9d45d9870d084a 0x9408282630aa2 0x2410c871f0976 0x86602587110e32)) (q (w 0x2f454684070875 0x2e8c0d883c7084a 0x1c64392843f088e 0x106c29c429d8e22) (w 0x248c26d81ab078e 0x15d435586b11042 0x12c439284f1053a 0x86438887190012)))) (q (q (q (w 0xc8c2478896853b 0x9d4312860d0e1a 0x94082867104c6 0x1c4438c8725095e) (w 0x109438c42198432 0x8621bac7110553 0x12ec1ba8719078e 0x22140d840098012)) (q (w 0x2421f84471746 0x1c7a004c7190e4a 0x1c2a004c009053a 0x27c27881c30d4e) (w 0x2ec38f842503d6 0x242f2886903a6 0x2639287190e22 0x74e21f84470cc1))) (q (q (w 0x378c3858d7d0471 0x13c41e38711013e 0x5c38f80bd0e4a 0x2f421d8d850c5a) (w 0x1c942238ba30362 0x1c3a04fc719087e 0x2439181eb8af6 0x1c44154809e8433)) (q (w 0x70c5d78154813f 0xaa6060829d80be 0x55c02581490e31 0x30404f8bf302aa) (w 0x40400e4149848e 0x2c143648149080f 0x52600482a90e16 0x27c38c842517f5))))) (q (q (q (q (w 0x5242f28711084b 0x1c2a0a4c7250e22 0x7ac0608149053a 0x12520a4c0090e46) (w 0x12bc255835d079a 0x20fc45889470aea 0xc8c2bc861f0c46 0x21a421241eb8492)) (q (w 0x12ba14ec7110292 0x1743648bfd0b5e 0x381c0aa4425813e 0x9c2bd870f0202) (w 0x10940048723003a 0x524434871906ea 0x52614e870b0e22 0x37943118c3b0e31))) (q (q (w 0x27c0048219004e 0x2ec452429d8e22 0xa7415e85e510d2 0x9a14ec7110e4a) (w 0x1a0425f80090cb2 0x21a410c8a030176 0x2438e82bd0bca 0x7aa10cc7110e4a)) (q (w 0x1c8c39287130e36 0x86438c809f0012 0x322c388829d0e16 0x2ab46a940098292) (w 0x8c452c409f84ee 0x312c3fa41498096 0x21f20f5c7830df6 0x19341ef42198626)))) (q (q (q (w 0x23d46f7423186c6 0x2fec3ba429d8496 0x11543db82d102f6 0x29c5fb43758e0a) (w 0x1fcc1ba8810884b 0x48c243836686eb 0x1ffc3e4875b078e 0x1dd43db82490fe6)) (q (w 0xd1c223842a86cf 0xde42438a48891f 0x11fa276c4850902 0x17341bc86651bc2) (w 0x13b4071813d0d7a 0x1f2424886028b5f 0x119401385030ffe 0x2c141ba45e5803a))) (q (q (w 0x12522f4c3670e82 0xe6c1fd836100d2 0x1aa46f78539135a 0x188c49188b107a6) (w 0x1b8c12383210c42 0x1f2400e84650bd2 0xdd406487750ffe 0x1a63db8c710fe6)) (q (w 0x14e41fd820f0c31 0x1a7c6f789ad0bc2 0x3261e982470ce2 0xb6c24ac029122d) (w 0x178610785a10bbe 0x83c2d284531021 0x2a6c58c46038f92 0x31c41ba8e15016e)))))) (q (q (q (q (q (w 0x1b8c12383670e82 0x32431287750f6e 0x31c43f987c90a06 0x1edc2f486e300d2) (w 0x2042034c0270eea 0xfec30140c99122 0x1e346b687d886cf 0x7403482c7088e)) (q (w 0x1a7c31283231022 0x31c428183670a6e 0xa140eb85d686cf 0x189440a83230d1a) (w 0x2b6c338820f0736 0x1d6c1b389ad14ae 0x9541e985030ffe 0x75c2f0436798e2))) (q (q (w 0xc8c29b8539050a 0x19c433586251246 0x742328367095a 0x31c428187ff0eb6) (w 0x2f0a1b3c25507a6 0x1eda1bac06900be 0x1b8a1bac375092a 0x245c0c087f306ce)) (q (w 0x101c40f436786ea 0x1edc17e806906ce 0xdd640f87a286cf 0xf1c4fd82e101c6) (w 0x101e17e8069088e 0x204463880b30fe6 0xaf46f284948bc3 0x2843388b1b0c4a)))) (q (q (q (w 0x31c4034840715fa 0x1e343f984470f6e 0x20441b387410bc2 0x37c41a889b4880f) (w 0x1edc400801d092a 0x101e20387d900d2 0x20fc3e984f90b31 0x187c3508305060e)) (q (w 0x15846f285830e46 0xb4424a82db03f2 0x1c1400e84650f6e 0x1ffc3ad8811080e) (w 0x101e638850300d2 0x1a7c0d582c30405 0x308c29a89690f1a 0x1e40e584f50dc6))) (q (q (w 0x148418283070b32 0x8f4071872304c6 0x158417986790b06 0xb6c0fc8c27103e) (w 0x20043ff875b092a 0x1a45cc82fd0a06 0x1d043db801d08ca 0x101c25f880906ce)) (q (w 0xd9e1cc88728407 0x101e009800d10e9 0x214a27ac2cb0549 0xf1c45a444d889a) (w 0x121c24f87f30e46 0x25227cc01d0f6e 0x8442df81150106 0x2bf42d28bc108aa))))) (q (q (q (q (w 0x188c2e588b11402 0x1aa417484910c3a 0x1c8c48b88b50642 0x1f24448860f0052) (w 0x140c13e87b70ffe 0x117c3f982db1022 0x25611e8b5f004e 0xed40a4833f0729)) (q (w 0x224419989010a02 0x164c2dc87f30ad6 0x12fc1bc84f91022 0x8740138b990a3a) (w 0x68c109821b04ae 0x1edc11e8069012a 0x351405e8704812b 0x230c4a5840b0be2))) (q (q (w 0xb1c41f855b0ad6 0x1e3430f85210b26 0x210419086a90632 0x67c03482030052) (w 0x20443db87f3033a 0x78411e87f307a6 0xb6c03482590dc6 0x9c04a823d09f2)) (q (w 0x9c1708374812b 0x45617e80e300d2 0x1a412b825916bd 0x80e14688e48293) (w 0x84638284551021 0x113c24988450691 0x22c425784ad1402 0x188431189011246)))) (q (q (q (w 0x1e3218cc3c70c36 0xaf4163870515ea 0x31c4034867512ce 0xa439188110632) (w 0x1ffc3e487a3092a 0x1194013850318e2 0x309c20e87b7003a 0x20221a4c069004e)) (q (w 0xb1c3c68b9708ea 0x1a43ff87c907b2 0x70c681437598e2 0x259c16387050f1a) (w 0xe5663880690cea 0x2d9a1eccc7115f9 0xe5413182e903da 0xf6433886250b52))) (q (q (w 0x1e8c24a806901c6 0xba640880290e46 0x8e416381c30f19 0x2754312804b0cea) (w 0xf6424383790ce2 0xdd41eb8481090a 0xba4034801d18e2 0xa439184950f46)) (q (w 0x22c41ec42e99022 0xba415e831f0c46 0xc7a174c49518e2 0x17c417482cd1a4e) (w 0x1edc63884951022 0x9c61383490fb2 0xc340a442e980d2 0x67c130434985d2))))))) (q (q (q (q (q (q (w 0x302447e43758436 0x1aa406485211202 0x2d7c65587b70096 0x9c638806906ea) (w 0xd2410d82fd047a 0x1792064c2e9078e 0x242c328849306ae 0x38c16d8c7106ee)) (q (w 0x1c8c0fc8bb50e82 0x9c064881f01fe 0xd261e3801d00d2 0x25a40d583f11021) (w 0x31c403486e30f6e 0x9bc3c6823d004e 0x98c1a486e30292 0x1a40fc80c905e6))) (q (q (w 0x1eda034c2e9004e 0x8f463880c98642 0x2e43bb414985d2 0x12bc21f85f10422) (w 0x186c31189011162 0x31c407181150292 0xc6208ac3c700d2 0x188c45884af088e)) (q (w 0x140c63887ff0f92 0x1c8c00e8465004e 0xf1c03488110052 0x52416f80948423) (w 0x1e8c1748c71022a 0x32208ac21100d2 0x1d04074809505be 0x8f46388211022a)))) (q (q (q (w 0xa439187a305d2 0x76c275406980d2 0x71c4b4409583ca 0x1a603487f28193) (w 0x310c179821b1899 0x25b208ac1c5046a 0xf2c27583b709de 0x95c1bc86d30022)) (q (w 0x1ec40f08c230cba 0x8d411e88750096 0x21d461f81f9038a 0x51c4724149838a) (w 0x35020a3c1f90292 0x714472801516fa 0x87447f4149828e 0x2f340f28c9116e6))) (q (q (w 0x1ec45c084bb04e2 0x51c6a08149038a 0x52601381478ec6 0x5240a38881020d) (w 0x78429281068423 0x84c0a4814704c2 0x71410882391226 0x9c401242118ec6)) (q (w 0x1d8c12b825916e6 0xd0c1088149028e 0x1a20a3c7630422 0x122c478414996fa) (w 0x26dc22e42118912 0x190c37d8cb302ae 0xc5437c421388ca 0x32cc32181570426))))) (q (q (q (q (w 0x2c5c03442138df6 0x1b940b487f485d3 0x16e42a941698e86 0xc563c186db0fde) (w 0x2cf43f784f103d5 0x338425541eb8fea 0x19541a24349935a 0x156403443758bea)) (q (w 0xe561eb84b10a92 0x146428d83790231 0xf660268cfe8233 0x3062205c3cb0aa5) (w 0x8d40dc845d8622 0x1fa222fc2f7080a 0x1f6c1db8c6508e6 0x2a0c09e83cb0142))) (q (q (w 0x24041ce86e5027e 0x306430d8bd10b9a 0x117c11e821b0642 0x1e3c3a182fd100a) (w 0x117e4d5840505ee 0xc3c3728bd11831 0x1ee422f8e1302ce 0xc3e3a182f7080a)) (q (w 0x17c5bb897f1831 0xc3e20282f7061e 0xf2c3548965004d 0x2e8402d86e502ce) (w 0x1ee46b881df0e86 0x12fc17e863d0386 0x77e17d82f7061e 0x7e4202845d05ed)))) (q (q (q (w 0x101c58d863c861f 0x2e045c282f705f6 0x77c57f81bb03ca 0x1e20ddc1f9061e) (w 0x1ee40b38a6706a6 0x1b943a181bb01c6 0x9a03cc05f00b6 0x9a0ddc07919b2)) (q (w 0xac43b7430f80f2 0xf2c12a84b307b2 0xb0c15f89230c8e 0x2cc5418b570ba2) (w 0x9413182750f1e 0x6ec3ed830f0eba 0x16c37281690f72 0x17c3a180790096))) (q (q (w 0x5a403c8c9e82d3 0x14040f480e082d3 0x20e426f41bb8016 0x2ac1098dda83d3) (w 0xc3e10986f28563 0x58e36581630d8d 0x58c0bb81670dd1 0x6440c6860682c7)) (q (w 0x28dc3cf4167831e 0x64647f806882ef 0x1a21a9cbe30e85 0x9c403443d987ce) (w 0x9ce139806884e3 0x1a21f3c56700d1 0x155c034445d8aaa 0x121625d806888bf)))))) (q (q (q (q (q (w 0x130224ac53b0ad5 0x153403444b38a76 0x13062a880688977 0x9e226fc54b00d1) (w 0x14ec1f742798a76 0xf961f2806887df 0x1a21f6c53b07d9 0x9d403444f98a9e)) (q (w 0x14064c6806884eb 0x12fa2a4c53b12c5 0x269c03444bf8a76 0x153655980688a97) (w 0x1a22a7c84d00d1 0x2abc034455194a6 0x155640980688aa7 0x1a22abc53b0ee1))) (q (q (w 0xa4c034455995d6 0x159e29d876c8527 0x2ee22b5cb3f00d1 0x283c03445838a76) (w 0x16fe56380688b53 0x1a22e5cc2900d1 0x27a403445e1945e 0x17a643e80688bcb)) (q (w 0x1a2292c52500d1 0x2c4c0344603956e 0x183e4d880688c0f 0x1a230cca9300d1) (w 0x3194034461d98ce 0x10de21b80688c87 0x1a21b4c36900d1 0x35403446278c4e)))) (q (q (q (w 0x1436286806881ab 0x343a326ccdf00d1 0x14ec46d46518a76 0xade29d82b68cc3) (w 0x35b2346c53b1951 0x14ec2f846a18a76 0x3be07780688be3 0x1a2351cd0500d1)) (q (w 0x11ec03446a796de 0x18f629d863c88f7 0x1a2354cb2300d1 0x26ac03446b18d86) (w 0xe7e29d839e8d6f 0x1a235ccb8100d1 0x1f9c0344215842a 0x19f629d867c8d83))) (q (q (w 0x72361c53b15a5 0x14ec013401d8a76 0x6660cc8068804f 0x1a2362c88100d1) (w 0x217403446c791e6 0x1b5e29d88bc8d97 0xe9a1bdc53b06f5 0x14ec01443a78a76)) (q (w 0x4be09780688053 0x1a21e8c53b07a1 0x6dc03445b38b66 0x86610c8068836f) (w 0x1a207bc0f700d1 0x403440eb81d6 0x14ee29d8be08003 0x1a2121c24300d1))))) (q (q (q (q (w 0x336403446d99a72 0x1b8e40c8dd680d3 0x11e2373caa10da5 0x21da376caf7058e) (w 0xdcc00c46f98412 0xdce5d58463085e 0xbca231c8750399 0x1c0e17e8af30982)) (q (w 0x7cc17884370429 0x8562708b67097a 0x1c16046858908b9 0x1c0c47b470985e6) (w 0xf1c2b1470383f2 0x19ac11e89230e06 0x33a40e684ab09c2 0x54c21f81c702ae))) (q (q (w 0x264c361805f0186 0x5c5868b9b0202 0x6a410e85928e07 0xbb413984c50832) (w 0x121c10a822f0e12 0x2c344c986c30e06 0x4040e380170372 0x404231805f1736)) (q (w 0x2e420dcc05f1736 0x111c3f4421587b2 0x23640a0422f8fba 0x10663e6853685db) (w 0x9a231c3c713e5 0x1e1c427801d1be2 0x379418c8782898b 0x1e1401385790aee)))) (q (q (q (w 0x5743c7841d0efa 0x27dc38681b90e56 0x184a262c77b098a 0x213c0f686138a4e) (w 0xc14183840f0c6e 0x1dec308824910fe 0x74013862511ba 0x1d1c3c284ab0ce2)) (q (w 0xf4386843f0f0e 0x34f2381c4d5098a 0x2a02384c4f7079e 0x924384862f0632) (w 0x1d1c3c285770ef6 0x1e3c20e843f0efa 0x1c0c24684930922 0x18be262803d0e1a))) (q (q (w 0x18bc381c1750ef5 0x34fa317c7830e1a 0x1e243c1877b02ea 0x131401e878f0c5e) (w 0x13161d3870d087e 0x14dc18384f70b49 0x2f0227bc3210a72 0x12c2d083f30682)) (q (w 0x37940fc8237059a 0x924129824f007a 0x1e3c1e384f7047a 0x10fc3be87470f0a) (w 0x9c3bd84910362 0x15ec2bb89230ef2 0x1454338866b0c4a 0x1c34381870d098a)))))))) (q (q (q (q (q (q (q (w 0x23dc08783da846f 0xf1c3e8825506ee 0x43e21f81750d9e 0x14e427880c90f11) (w 0x10fc255866b1246 0xf1c091803d0766 0x1df43a387850f1e 0x5d401383a7021e)) (q (w 0x2ba438682370ef6 0x18745f6410f8f06 0x36fc3bd42378d46 0x17f439243418036) (w 0x17fc3dc43778f72 0x10240be8cf68767 0x5d43cc43db9a76 0x7f2262c7910e1e))) (q (q (w 0xec46e481b1058e 0xf3425441fd839a 0x6ce0d982a08b43 0x1eb20b6c17b02d9) (w 0x5b6187816d1806 0x1fbc3d981750e3d 0x740008dc88bfb 0x94427585628003)) (q (w 0x24045da86950622 0xde445b83b703da 0x74080806d06f6 0x44006804b0a96) (w 0x17c3b18cdd001e 0x1b602c86d30796 0x2cd41bd89b50315 0x7b44d988b706f2)))) (q (q (q (w 0x53c3d880270cfa 0x142443742518202 0x3ac3da8173116e 0x34025800104a2) (w 0x17c3b18cdd0022 0x1b402c86d30796 0x12c42ad85ca80db 0xcfc3c48a3710b6)) (q (w 0x5ce3c385550d52 0x3dc4278d8312d5 0x1e1c24b849b02e6 0x19a441f86651042) (w 0x1e3c1a084870956 0x31f41fc828e82e7 0x2dea128c8d1078e 0x213c3c787831b06))) (q (q (w 0x172c2ad8341087e 0x121c4cc84bd0f0e 0x24fa2ffc3d90902 0xcfc3c18341078e) (w 0x121c1bc85ff0aaa 0x14061ec84810a02 0xd043bd8d8302f1 0x10fc050878f0e56)) (q (w 0x257c07185550f06 0x10f41498481017a 0x28409d417987b2 0x19c44ca85d50bff) (w 0x10fc3c184ab0936 0xd04080872b0b7e 0x121c3c3829307b2 0x13a40b985008c3b))))) (q (q (q (q (w 0x16fc4c98015087e 0x1e0c3c386430c32 0x38c30e44e987b2 0x118c3c144e989d2) (w 0xcfc2df843f0a03 0x13a4351817906f2 0xcfc28041798682 0xde41ec8341087a)) (q (w 0x13a62df843f0d46 0x1e0c280c5150b7d 0x1cac09d85cd0cca 0x13a405083410186) (w 0x13a61ec848101c6 0x30e230cc78711ce 0x1e0c0bc81731326 0x13a430c8369087e))) (q (q (w 0x29da0b9c5bf07b2 0xf7c4f7866511d2 0x193c1c3832d0722 0xee455d80350c7e) (w 0xd043be87471036 0x140c0b981b108ca 0x23a457e4179878e 0xd040bc89010cca)) (q (w 0xfdc147417982e6 0x6c40578178851f 0x164a0bcc78302e6 0x193422e8477155a) (w 0x28fc290855b0aa6 0x1e3c3c183c71596 0x13bc24284230682 0x6c41a387890a9e)))) (q (q (q (w 0x5e60bc833f02e6 0x83c0eb82850611 0x2af443f8611077e 0x248c3388625078e) (w 0x1dec184cafd0cd6 0x9c00e899f0ebe 0x1e1421f83a70af6 0x43c08583410e8e)) (q (w 0xa4413c410f8f06 0x14ca148c2f50256 0x1dcc58d432d80be 0xe1e0fc832c86d3) (w 0xf41c384b3096d 0xf7e163831e870f 0xf7a1fbc1b90079 0x742f2415b82b6))) (q (q (w 0x108e1f184cd09a6 0x2f9a274c20903e1 0x34246418533835e 0x16a43c387f9100a) (w 0x134c2e585e511de 0x69c0d08b73099e 0x133433c803d034a 0x26dc17c455389a2)) (q (w 0x1bfc39d818303c6 0x1b7450c804b00ae 0x1fe420583471056 0x19e401e82491b52) (w 0xf545b984d1099a 0x1fb41e383350672 0x6840d381a511de 0x55c02584ec83c7)))))) (q (q (q (q (q (w 0x3040a7815507da 0x2f4a17cc33b0202 0x16dc5b68deb0c96 0x2dcc3e187550986) (w 0xbe40d281a70342 0xf43f687f9068e 0x23bc26884cd0cf2 0x362c0d081a7034a)) (q (w 0xf412481e30f0e 0x2dcc26884cd0cf2 0xf1c0d281a70342 0x1cea0f1c5530fda) (w 0x46402580571ad6 0x133433c803d0492 0x69c0d08b7309a2 0x4663f683c7034a))) (q (q (w 0x13c443b88dd0861 0x146c4028c8303da 0x1e1c6d487f9035e 0x9242a981e30232) (w 0x13442668679007a 0x6940d381a116e6 0xde459a871c8233 0x11d446f81750b6e)) (q (w 0x16a41e387f9068e 0x24744778d0907ae 0x133408c83d10b96 0x6845b984cf09a6) (w 0x4663f681a5034e 0xbc40ab8bf30b6d 0x6bc402851b07e2 0x98c01e87f90492)))) (q (q (q (w 0x1b1c33c87871b52 0x46400e83e30846 0x6845b984d1099a 0x1aaa08cc1a5034e) (w 0x34242788575172a 0x23bc5b988051906 0x1fe40d081a7034a 0x6840d288890b96)) (q (w 0x9c2f2891d07ae 0x4641c284cd09a6 0x14e208ccda9034e 0x23ac21441a18d2a) (w 0x10cc21681b0834b 0x69e1eb80a1067e 0xcdc24e83ef01dd 0xbe608c833c83c7))) (q (q (w 0x213a19ac11910d9 0x46447343378232 0xcee08c89b48673 0x6a219ec11913c5) (w 0x46440e41a98232 0xf4608c8498870b 0xea21f1c1190ab1 0x4642b543a98232)) (q (w 0xfc608c897487df 0x30d2205c1191845 0x4644ca44238232 0x126608c86808863) (w 0x298a24ec1190c85 0x46435344c38232 0x133e08c8c90899b 0x3da268c1190b65))))) (q (q (q (q (w 0x46409a40f78232 0x4d605584f48233 0xe5c067866f01a1 0x1eec059806a872f) (w 0x134e2c087bc80d7 0x1efa276c4ef1345 0x289439884f582d6 0x154e3d3887f02ae)) (q (w 0x156619383251035 0x1efa2b5ca4f0c35 0x16ce48085a98ab2 0xb1c2d9861b0aa5) (w 0x15f43de87cb0f4e 0xcac19289608aa7 0x179649a88968b6f 0xc8a30cc81b0f7d))) (q (q (w 0xc9451281570ad6 0x31aa2b5c249064e 0x13d4191861b1202 0x743df856b0e62) (w 0xb1c1248327064a 0x15ae3b287a70f96 0x36b443b82fd126d 0x1a1431288dd0c1a)) (q (w 0xcac19281af146e 0x227a30ec2c70492 0x1ae42cc84ef0512 0x1d343e081ab035a) (w 0x248c5098534835b 0x121412485e50c12 0x18743e281910a42 0x14842f581ad0eca)))) (q (q (q (w 0x7b4103819103e2 0xb1c12482db0006 0x1d943e3861d0f8a 0x284c2b8400385fa) (w 0xa84131845d0ab6 0x6b645c883f090a 0x14e42ba84a70f7d 0x6b40d586b909de)) (q (w 0x17d4428883f0d2a 0xa8c06586f4894f 0x11740d3826301be 0x15d42ad843f0c9a) (w 0x20fc45c86550ae2 0x1b52065c157090a 0x14e41de806500fa 0x2c0f280cb0d2e))) (q (q (w 0x1ae460286af09de 0x8a40d5804b0292 0x92400184a7044e 0x18743e28485058e) (w 0x55c3e387650f96 0x13bc00580ca8007 0x6ac0a486b90d5e 0xc18e861f035a)) (q (w 0x1f1424282c70492 0x1f1c3b287cb0c3a 0xc8c2d9861a8007 0x9243e582c70006) (w 0x15ac3b285530f4e 0x1a0c32486188007 0x12143e285b700cb 0xc9c19284d30526))))))) (q (q (q (q (q (q (w 0x1f1c3c98765053e 0x1e4c2bd800306d6 0x111c3df40038006 0x1eec1948325084e) (w 0x195c32386188197 0xc3e580cb034f 0x28da001c327064a 0xc943e5806580ca)) (q (w 0x6b63e2832b064e 0xe1c39881a700d5 0x6b41118327064a 0x2a7c6f2406b8006) (w 0x1f2c3df82c71036 0x6e439887a709ea 0x9c193832500d6 0x1ae001857b0f26))) (q (q (w 0x10dc32c810d0351 0x16a2086c48503f2 0xa4c06586570c8e 0x1e4c2c087cb0f7a) (w 0xc14f8485021a 0x16c44686be8197 0xbc4398823b0096 0x13045c880e30202)) (q (w 0xc9c19281c7096e 0x942be87bd0006 0x1ac06587c7071a 0x4341494003835a) (w 0x111c3e5406b890a 0xc941e388df0197 0x1efc3dd8329064e 0x28dc56187c4821b)))) (q (q (q (w 0x206c322898f0f96 0x1df41958327064a 0x4341ec87bf0006 0xc063877c834f) (w 0x7242a5410d821a 0x436001877d021a 0xc9408680650f89 0x1963e5832b064e)) (q (w 0x1ef403285810f25 0x1b0c21d4065834e 0x3ec2b38993002e 0x1df4062806501fa) (w 0x11544f9410d8006 0xc9c19287cb0792 0x1b540ab892f0dea 0x314086814f0302))) (q (q (w 0x27b2086c0030efa 0x6041dd801d0096 0xf2432b86d50c8e 0xc9c19288df084e) (w 0x19408687bb0652 0x2dc177801c834f 0x1df40d384490dea 0x19408687bb0006)) (q (w 0x6060c084d6821b 0x118a086c10d0f7d 0x1e9c0ba8327064a 0xfc36a40cb8196) (w 0x164124881b078e 0x6e444a87650096 0x15dc00e87930202 0x1f0419383250af6))))) (q (q (q (q (w 0x1df403287a70e9a 0x1c4c06587bb0006 0x2c6201fc7bf021a 0x19cc19040cb8492) (w 0x12c11e86250d7e 0x156443a82350c96 0xc9c19281c503f2 0x1e9c01f873102d6)) (q (w 0x1e4c0d680270f7e 0xc3be80650af6 0x192c05080ca80cb 0x1d9463585b100ae) (w 0xfc398816b00ca 0x1e9c19383250f7e 0x28fa001c0030efa 0x118a01fc4750a7e))) (q (q (w 0xa41bd84c506f2 0x17c4328801d0af6 0xfa032c1b1068e 0x35201fc3c709e2) (w 0x3d409e40cb95e2 0x12842c940d580a6 0xb4c0d4410d8822 0x45c1304175941a)) (q (w 0x9c0fc8b99046a 0x4944fa41a7897e 0x186c15982b90642 0x4f441d85cd057a) (w 0x21d411a804b047a 0x714111814703f2 0x17442778d76835b 0x33b419f841509d6)))) (q (q (q (w 0x51c0e281ad168a 0x9c111857b0266 0x173444886508373 0x33b412a84150796) (w 0x69a113cc8f1a22 0x6e411381c3080e 0x9c0e18969004e 0x31c0818064834f)) (q (w 0x19668680290a76 0xda20d3c133034e 0x12c05086250836 0x2bf44ee89fb0ce2) (w 0xf1c0e28223028e 0x32ec05f85668373 0x6b432881b90be2 0x15ec01381a7038a))) (q (q (w 0x92424884f6817f 0x19443878123078e 0x1d2468885770052 0x186c001857b0f36) (w 0x4f42e885cd1246 0x15ec0998c8f194e 0x15c205fc0bf007a 0x69e41f88b90a5e)) (q (w 0xbe20d6c28b0679 0x1640aa422787c2 0x21fa18ec0c30567 0x194426283258632) (w 0x1e6c68885770af2 0xc647857b0e1e 0x323c3688b050152 0xa420e803d009e)))))) (q (q (q (q (q (w 0x12c00e857b11f2 0x34341408cf0864f 0x8e436881c71aea 0x754191823d04aa) (w 0xc6435083a7191e 0x15ec3cd80290e1e 0x15dc6888579083a 0x15ec3cc8003003a)) (q (w 0x740a9815711f2 0x120a193c04b064e 0xd3444941038206 0x162c5958519097e) (w 0xa400e81030672 0x11dc2184103804e 0x351419f84628653 0x61c03b432b887a))) (q (q (w 0xcf444d80230516 0x1b444d285850656 0x1cb4688804b009a 0xa464586510af6) (w 0xc9c081838906f2 0xf2026c027003a 0x134081c57b194e 0x11f433e404d864e)) (q (w 0x82e02b820a8657 0x72427285170cf9 0x6423e843f0416 0x8c5d585690876) (w 0xccc595828b069a 0x745ae8b470096 0x82a011c327004e 0x322c1a8843f066e)))) (q (q (q (w 0xcf45ed843d0872 0xe241948b5d0046 0xc9c013801d009a 0x70c19589928047) (w 0x8c01e81f910ea 0x1340258027003a 0x2f140e384be8047 0x10fc105432990ea)) (q (w 0xcec21d8b5d0ad2 0xc9c25f89290417 0x8c00e8329007a 0x5c013804b009a) (w 0x1d0c0cb83248657 0xc9602b80030e72 0x2d742e980091916 0x15dc2bc832b0392))) (q (q (w 0xf419383e9083a 0x134011801d0652 0x62195c0270096 0xcce1a884eb0016) (w 0x162c1a6822708fd 0x12fc49485190416 0xf4193832b0666 0x134011801d0652)) (q (w 0x2d72011c0270096 0x174c0b78009064a 0x10742bb8579009b 0x101c01e80ff02df) (w 0x8c06380c3017a 0x72105c01d004e 0x5ba113c0270c26 0x101c01e80bd018e))))) (q (q (q (q (w 0xbd20b7c0230186 0x5bc0134325873e 0x2a8c33e416f8626 0x31c241816f064a) (w 0x7410582ad0046 0x5bc24f804c82df 0x15dc2bc8407007a 0x2f406180c7083a)) (q (w 0x13600e80270046 0x194411e8319081d 0x15dc2bc8063191e 0x1e6c68880c7083a) (w 0x1cb4014870f02b2 0x2f4678857b0186 0x30c02681030006 0x10140d440238046))) (q (q (w 0x1360fc8cab173a 0x1bcc36981610e5d 0x2a5c6f7406382c6 0x122451a410382fa) (w 0x8120acc0030916 0x15c2ec83bb08de 0x1ae4276845c82c3 0x98c0d58025090a)) (q (w 0x22e441f82a3054a 0x5be0cc81cc82c7 0x66617c80f71661 0x664198835107c5) (w 0x5be0b784850a9a 0xd4456b84c10879 0x1542ca41998c5a 0xcfc48c41f98006)))) (q (q (q (w 0xbda105c43b040b 0x31243ab43258622 0x1320c9c18d0326 0x2a0c518804b01c6) (w 0xa8c46a813a864f 0x6a42058bbe8653 0x4c1a881488657 0x6bc09a433182de)) (q (w 0x12ac14181588667 0xd5441f86650ae6 0x27ec47185cf0b9a 0x5660598a3113fe) (w 0x1672002c0030009 0xc422433d8006 0xda600188f086ab 0xcba1b5c0030c61))) (q (q (w 0xc2ca432f8006 0xe7e0018638871b 0x1182066c0030199 0xc04443bb8006) (w 0xf2e001874e8113 0x16921f1c0030969 0xc5e0440f8006 0x3e600180f88823)) (q (w 0x31f220ac0030c01 0xc4a044278006 0x100600184008863 0x37ea043c003010d) (w 0xc09144618006 0x115e00184568247 0x2921e2c0030789 0xc6f540a58006))))))))) (q (q (q (q (q (q (q (q (w 0xc66001831888df 0x942108c0030421 0xc1cb42518006 0xf411e82388007) (w 0xbe085802e872f 0xffa076c13301d9 0x1294518410b8892 0xf6424043ff8166)) (q (w 0xda61c683688893 0x9ae151894704d6 0x8a21d0c01f0741 0x15ca123c247009e) (w 0x100223bc2c70a86 0x12ac257835f0916 0x171445880d1019e 0xa8c19480310c16))) (q (q (w 0x346053816515be 0x12ac25780f50005 0x17142d388b10276 0xd8a001c0a702ca) (w 0x20c20180970b7a 0x20e1418165019e 0x122c1ae826b0829 0x4ec25584af01ea)) (q (w 0x17042e385cd0ce2 0x252c2ba82830106 0x34400186b30c16 0xe22a8165014e) (w 0x181a041c38d0b31 0x5ac3964097890a 0xf1c2d740d18f22 0xa9a0b2c05701eb)))) (q (q (q (w 0xd84344426b8142 0xc841918afd050a 0x2c6a141c61b0cca 0x6ac15042038406) (w 0x13ec20789fc8543 0x8421aec253049e 0x11ac1da8357071a 0xa5a06ac0d501e2)) (q (w 0xbe2108c0bd003e 0xa3422f43578136 0x2f7421c428d8532 0xd2c17c435f9b02) (w 0xd8e4998cc28697 0x5c41778da307b5 0x1fba1dac0590186 0x5f63d986df02fa))) (q (q (w 0x1d603e83ad00e9 0x30c0ab83b502a5 0x49c02c8392876b 0xcda02cc3b50186) (w 0x1a8c2b4888d0742 0x1a42df805902ae 0xf4422d85688727 0x16464585bf0726)) (q (w 0x322c14583d08727 0xe4a1d0c0590ad2 0x16464580ff0052 0xa402c852c876b) (w 0xcdc02283b5025a 0x322c1d0839302ae 0xe4e02c8569111a 0x4b40f0821b0351))))) (q (q (q (q (w 0xd3449c412d80fe 0x11402182f90352 0x10c6c280768087 0x84406d80df0136) (w 0x223405e801f0726 0x1640ab85691916 0x22340ab8a06869b 0xe4e02c856900b2)) (q (w 0x10a1d0c0590ad1 0x84406f80db0136 0xe8405e888d003e 0x10e02c81570726) (w 0x46c05e801f06bd 0x1640ab804312ba 0x46e6a887ee8087 0x8ac2fa84f10d61))) (q (q (w 0x12c08d81af0002 0x223402d803d047a 0x4b2000c66100b2 0xd0436282b90212) (w 0x2f457284eb0002 0x1984008800f0286 0x2ecc0f1825b069a 0x7c03b805b00fe)) (q (w 0x322c19b804502ae 0x602c8043111a 0x15a2021c0d10f31 0x2232000c0590002) (w 0x7c2b4404580b2 0x133a022c059008a 0x1de11c823b03c2 0x125427c82bb05ad)))) (q (q (q (w 0x1dac10d80d18b26 0xeac03a807703c2 0x10ec17c81e3002e 0x26c1458a1f1b0a) (w 0x55c10880df01b6 0x223464580450002 0x26e02c8569017a 0xc4c0848029046d)) (q (w 0x55c06981290262 0xcdc1d683851916 0x1642b4809b0002 0x7ec28e890c81a7) (w 0x6206dc88d179e 0x6a406d806f03b6 0x47c18983170752 0x36404c888d0756))) (q (q (w 0x1be2b48c8b02ae 0x137c1ec85190399 0x2640378593092a 0x55c21780d301b2) (w 0xe1405e8c8b008a 0xcdc1d5833506da 0x15a404d800108b2 0x156c423406f80b2)) (q (w 0x50c21f83bd0b26 0x1d411e83850756 0x55c19b80451766 0x1bc21e83510236) (w 0x22342b4809b017a 0x117a04cc00100b2 0x36408f809f0052 0x322c2b48157144e)))))) (q (q (q (q (q (w 0xa540f081a881a7 0x1624189831701a6 0x2ecc21e80750132 0x322c022815700de) (w 0xeb44468385017a 0x1642b4809b066e 0x265c17c40018002 0x1c3c0ae872c808b)) (q (w 0x1be119803c80b3 0x323a04cc49f0891 0x166014857b00b2 0x364a04dc1e500e9) (w 0x1ed46ca8d9d160a 0x3661aa89ee81a7 0x199206dc0a102dd 0x1834151410984ce))) (q (q (w 0x4a60f9803c823f 0xe52096cb9d0079 0x6bc4a282a704c6 0x1eb4040872e8263) (w 0x57618083208103 0x19a20f0c4b70079 0x47c32d41e382c6 0x7ce193803c823f)) (q (w 0x1ca026c04d0079 0x11dc2144073864e 0x7ee41f88b90caa 0x1f72108cde50079) (w 0x20946f242339092 0x6341164237864e 0x1dc58d4239831e 0x44e12b811284b7)))) (q (q (q (w 0x1b9a0bcc0b302f1 0x99e190831f04aa 0x96a14ac8d10745 0xdaa101c1c50406) (w 0x5bc0d8425b889e 0x1662193c0a10166 0xa0c29c433587c6 0x12146034283878e)) (q (w 0xd5623486bc869b 0xf4653812308da 0x1e641e3890d069a 0x1604099879b0e92) (w 0x228c1a6803c86bf 0xd7c3cb890d06db 0x27bc06a8afc86bf 0x173c33486450276))) (q (q (w 0x1e641e3832702c6 0x1d243d2877903aa 0xd7c2c0801d0f36 0xb8409d40d5803a) (w 0x58c30f85cf07be 0x1fa43c082c7064e 0x741af80d50f2e 0x4cc02140d59a76)) (q (w 0x4cc6d2858101aa 0xd5c0dd40d581aa 0x3dc24286b90d9a 0xd5e22686f28377) (w 0xc8c15e8a030151 0xd7c129808286bf 0x4444f786710c4a 0x3940738307060a))))) (q (q (q (q (w 0x1d2405f80290e1e 0x22c456640838f36 0x29ec05fc6230632 0x1194014870f0106) (w 0xf1c3d2879b0a06 0xf1c05f40838f32 0x39c072838c817f 0x27ec22984108223)) (q (w 0x114c12d4319850e 0x14c35e89dd06fe 0x1664088831907c6 0xc1c182825314fe) (w 0x2fc088c3df0646 0x1de40ea80290e1e 0x140c06a84650106 0xf1c3d287490f36))) (q (q (w 0x1a5414140838f32 0x20e2bd808284b7 0x10c41bc864b16b1 0x329c079c24901e6) (w 0xf1c3a4879b0266 0xc9c0f18acc8507 0x1de40ea83198362 0xa0c01e834d00d6)) (q (w 0x3543d28799078e 0x28c2035c083090a 0x187c2e783df05c2 0xd7e1638163069b) (w 0x200c3ae83c701e5 0x228c01e40f380ae 0x1ac041836c86ff 0x38c4a483ee870b)))) (q (q (q (w 0x186c0ae825a871b 0x99415f897a82bb 0x94c34385bb05fe 0x248c0ae835d049e) (w 0xa1c2e885cd0882 0xf41c68a3113f6 0x1e3c1e3892901e6 0x140c26a88030eba)) (q (w 0x1c32079c3c3090a 0xb843128d4f07be 0x19c41eb80e301d2 0xf1c57e81a513f6) (w 0xa4c0d880f3088e 0x6c40bc80d5090a 0x121406a83850526 0x6c2079c06b0106))) (q (q (w 0xa4c1938163069a 0x1fd41b6878311da 0x121406a806b01e6 0x20e647806b8106) (w 0x23740a481ab15f5 0x2774338833f05ce 0x6c42238acd07e6 0x4cc0a3833116ba)) (q (w 0x1eb41e387b90f22 0x522079c08300d6 0xcfc172860d0c52 0x2b344ec89fb0ce2) (w 0xa4c19381b1088e 0x20c24280f30ef6 0x1ee43c880d5078e 0x25a035c06b0f5a))))))) (q (q (q (q (q (q (w 0x58c30f408387ca 0x4cc02c40f387be 0x127c645426580d6 0x72449481ba850f) (w 0x180c64342e7890a 0x6ec34c80130382 0xb9c242892901ee 0x15a40ab80d5003e)) (q (w 0x1ac099888d1916 0x13244fe406b84ca 0x1ac0134265898e 0xd360358b0085cf) (w 0xf41aec1c51249 0xf642d7804b194e 0x12c1ae436d8266 0xd7642f813f007a))) (q (q (w 0x12c59784c10b5d 0x92421842038406 0x284101803d00ae 0x9433885d506ba) (w 0xdb40d88d15159a 0x1e6c3a48799078e 0xd3406a82e700d6 0xd761ec8ac28407)) (q (w 0x6e407180e90449 0x6c422380250982 0x3541bf8c0706ba 0x80c1a682e700d6) (w 0x36520dcc06b1a32 0x6e4101c0430afe 0xd7a0dcc06b0266 0x12740d842258166)))) (q (q (q (w 0x19a4050816286bb 0x4bc1afcafd02de 0xf1c18c81d50ef2 0xb9c06a877903aa) (w 0x3ca18cc1b9069a 0x98c050832905c2 0x5cc163802502de 0x6c41128ca486db)) (q (w 0xb9c06a831906da 0x346403581b9069a 0x1ac099820300d6 0x6e60c68e1681ab) (w 0x35603580d5020d 0x38c0748d550905 0x194141803c8407 0x442032c4bf0266))) (q (q (w 0x2fc032877903aa 0x140c1e380290e1e 0x1e6c00e8d1108ca 0x40a032c0d50e92) (w 0x15ec032410384aa 0xd9a032c0270ca2 0xc6c5ea8539041e 0x1c0427882cd059e)) (q (w 0x44616886fd0dd6 0x1da032c065191d 0x16c0e188a518da 0x33dc01e86f1030a) (w 0xf1c525812303ea 0x341c23c80ef018e 0xf7a107c7490f36 0x93c312883f1936))))) (q (q (q (q (w 0x27bc56c86710cd2 0x33340e587490f36 0x6140778c6d150a 0xc08186f119ee) (w 0x194107877903aa 0x1d243cd802f01c6 0x1e5c236847309e2 0x354683847901da)) (q (w 0x6c468a84748007 0x11c406a8d070006 0x342001c7990f2e 0xb545d98529062e) (w 0x32d403b835b0aa2 0x2d440fa82b904e2 0x8cc1e381c3018e 0x243407788a3007a))) (q (q (w 0x354683847901da 0x10ea017c58100ca 0x19ec21f84b91a3a 0x208441f80cd0aea) (w 0x25ec30d861f0142 0xbc2d186ed07be 0x11e4443806509e2 0xb8417280d51a0e)) (q (w 0x292017c5810ea2 0x8cc066c22f078e 0x16043a8802f0362 0x19406a8d070006) (w 0x140c00285da8007 0x3940638293097a 0x12746a7870f01ce 0x1d24071846507b2)))) (q (q (q (w 0xf1c33383f2805f 0xd1c3cc80d1888e 0x1e9401781b10f3e 0xbe06a80650006) (w 0xae2072c0c70939 0x192c05d86250d22 0x1fd423a868b1452 0xf5c01e81b10386)) (q (w 0x127c6a788a30892 0x202c101872506f2 0x39e17080e901c6 0x4cc490834701a1) (w 0xf1c09c81a481db 0x120c1eb83791206 0x6c4076849f1a9e 0x33a407180e5025e))) (q (q (w 0xc03280d501ce 0x2cc1ae40e5805e 0x21a4386897b0142 0x3b6323868a81cf) (w 0xd1c21686570fea 0xde4405878f0166 0x234433282688273 0x4e467484470746)) (q (w 0x120c22483d70362 0x394073849f1a9e 0xbc07482e505c2 0x35409980e30006) (w 0xd54091400380ca 0x1d243cd8133194e 0x16c6bf402f878e 0xaf41698077151a)))))) (q (q (q (q (q (w 0xbc01e88a50386 0xf1c0fa86f10176 0x1e94674879f09e2 0xf9c2c940e58f2e) (w 0x4645e7852716c2 0x22c406c40e78226 0x188c22784531246 0x13c41ef8a5d0c42)) (q (w 0x3bc07340d9878e 0x6c468a815881cf 0x33dc06c82fd01ce 0x2a3401e823d04aa) (w 0xa041e3802f0de2 0x221c48687970f36 0x1e9427880e50ef2 0x1a4a017cce90f3e))) (q (q (w 0x75401740e787a6 0x354032800301ca 0x361421f89dc805f 0x9c403b40e58096) (w 0x31c0e18b510572 0x2e4c1388c1881df 0x4660e18b75141a 0x4e645281c300ed)) (q (w 0x70c09c82710575 0x5661388dd28273 0x31c1e380e50271 0x396451803d19d2) (w 0x3940d880cd19d1 0x3362c087511a0e 0x15c41fe82ff14e9 0x186c278857507be)))) (q (q (q (w 0x20ec2e785cd107e 0x1f7c3a88479027a 0xcd419440e58b02 0xb7417f830104a6) (w 0x1d441e380d9151a 0x33a427885810fbe 0x39423c888700a6 0x341c0668af70dda)) (q (w 0x194001802f01aa 0x209c16e8328805f 0x14440868044819b 0xfc417e8bff0712) (w 0x265c1ef84bd0672 0xf640b982930c1e 0xde42318798808b 0x10f421f83f1067e))) (q (q (w 0xf64063860f132e 0x12e432085dc81b3 0x173c4c781770a16 0x233a072c13d0d7e) (w 0x176c0028d15015e 0x4360d887490a06 0x5de565850708c5 0x4343d08ce9025e)) (q (w 0xd1c27880e500a6 0x1e943cf80d90362 0x1a4077405388ca 0x3961c483f081b3) (w 0x33a2077c0d906fd 0x191c4058b49078e 0x2bf2086c13d0ba2 0x17343328ce9025e))))) (q (q (q (q (w 0x3bc0d8810d030b 0x198c383410d827a 0x4664058119068e 0x4640c285ff0271) (w 0x12c02b803d19d2 0x14c07781b1021a 0xbc032800301aa 0x3be07a87f480a7)) (q (w 0x28406680f50f31 0x186c07782c7008a 0xf64099813d0b9a 0x39419b410d82e6) (w 0x29c30789970e0e 0x19c42ea813b0142 0x3961ec87f50a02 0x28406685010f31))) (q (q (w 0x4cc30d8665008a 0x8fa022c173058e 0x265c21e83f1002e 0x1142e6813b0142) (w 0x12c02b803d01ca 0xf640b98293021a 0xf0c1e3841e802f 0x27fc1fa87f513de)) (q (w 0x202c3c7834707fe 0xbc23280d51006 0x19942e8864700a6 0x116001813b0b9a) (w 0x1994022826919d1 0x6c40bc813b0b9a 0x14c00180d5002e 0x5e2818065005e)))) (q (q (q (w 0x98c16388e30361 0x946528293008b 0x19d2066c4bd1602 0x5c066410d8c4a) (w 0x354001802f00a6 0x16c01e400380ca 0xbe0018d3a802f 0x2640d88b7f01a1)) (q (w 0x1e4407180e90e22 0x12c419f8e0080a7 0x3640508293087a 0x1754410803d0276) (w 0x3d4338866516ba 0x14c09983d90a02 0x1ee406a8065005e 0x111c052402f8006))) (q (q (w 0x14c01781b080a7 0x1e443a58065078e 0x1eb406a87b30f72 0x35467440038006) (w 0x34ec017c00302d6 0x1a5c1288abe80b7 0x2ea2032c4470d2a 0x123c20b8657114e)) (q (w 0x2665bf84470f66 0x4dc00c81ab06f9 0xf541b280990142 0x158c11e807d00ea) (w 0x7c1e384f100ca 0x2dfc02c810701d6 0x3543d9874b02ae 0x1eb4099888d0ad2)))))))) (q (q (q (q (q (q (w 0x40d8802f0f72 0xe02d84650006 0x6646e82390861 0xbe16182530645) (w 0x16e4d28a3d0351 0xd2a03ac1c9186d 0x26621c843b07c2 0x2a9c07b40cd866e)) (q (w 0x7941b7807c81a3 0x139c60284c3003e 0x105203ec6cd165e 0x6bc15382a504fe) (w 0x183409d813f0062 0x24ec22640318baa 0x3a6165857481ab 0x27bc1a38265083d))) (q (q (w 0x3de2228441078e 0x46628087690525 0x4de28080f70361 0x33c15180850461) (w 0x1834199408587f2 0x90c25e40cf8cb6 0x6bc11541398526 0x1b2438f804f0496)) (q (w 0x2ac042894a8277 0xfac380880b0596 0x208441f8193014a 0x19a42e3860d11a2) (w 0x2fa425786710cca 0x3a43d240858362 0x9dc22e40e98de2 0x6160e1803c82f3)))) (q (q (q (w 0xf20d2c1c70079 0x8d401e405f80be 0x71e11d803c8387 0xf20e2c1c50079) (w 0x96401e405d80ba 0x80e12b803c8397 0xf2107c8fd0079 0x88c519422595da)) (q (w 0x8c657f803c845f 0xf2119cb650079 0x2d9c01e423597a2 0x8fe579803c8477) (w 0xf2121c8750079 0x88c030424b93b6 0x946626803c80c3 0x303a129cc070079))) (q (q (w 0x133401e42578446 0x9fe6e0803c84b3 0x3662141c3430079 0x207c01e42a58446) (w 0x24e049803c8597 0xf2167cb990079 0x309c01e42d18cf2 0x496092803c85a7)) (q (w 0xf2170c4e10079 0x1c401e40218042 0xb96185803c80e3 0xf2173cbcf0079) (w 0x6dc01e42ff8a46 0xaa6154803c836f 0xf2185c4070079 0x32401e43179736))))) (q (q (q (q (w 0x45608a803c8193 0xf20efc1df0079 0x1e401e416982d2 0x88e11186e280f3) (w 0xf218cc32d0079 0x1dc01e41818302 0x8de11b803c80ef 0xf206cc0d90079)) (q (w 0x44c01e405b80b6 0x44e00081b0807b 0x4d218dc15717e5 0x1ca4074844d14ca) (w 0x222074c7a50de2 0x2bf42548113051e 0x1acc48088d11162 0x22627885750d56))) (q (q (w 0x10fc22385bf0e65 0xf1c44c85810112 0x1cdc393872d0d1a 0xc0cb873d0e86) (w 0x6ac1cb4135853e 0x33c45828cec851f 0xa4262828101ce 0xb1c3cc879f09e2)) (q (w 0x344409a857b191e 0xcb6358861e8653 0xa7c0ea879110fe 0xcce0d787a509e2) (w 0xf6408c88a70121 0x29436987a915b6 0x34ec09780b5160a 0xf1c27882810de6)))) (q (q (q (w 0x1e443a587b30f5a 0x367c3784091853e 0xf1c27881f501ce 0xc0c00441f58f3e) (w 0x74c18b8a5d01fa 0xa3c191428187b2 0xb74312860d112e 0x111c63f8a5d0d6a)) (q (w 0x17c16382810362 0x106c41b428189e2 0xf6428089930ce2 0x19c4086871e851f) (w 0xa3c042821f09b2 0x160409a829f0652 0x7d4140805f078e 0x4d41948091058e))) (q (q (w 0x2d44e48cf6821b 0x1bdc2788cb501ce 0x244163810d1a0e 0x1b6a048c1350652) (w 0x352086c5b90d26 0x3563e786fb17d2 0x5b2048c09119d1 0x3ac4f68153016a)) (q (w 0x84a0fac1571a76 0xa060ab817b0466 0x20bc1a3823301a9 0x7d416382810fde) (w 0x2440ab80010226 0xe7a048c1350652 0x40c30d84931202 0x2c1439286e50cea)))))) (q (q (q (q (w 0x294220844509b2 0xa3c0d88085068e 0x1d743dc850300be 0x11e43fa83c71006) (w 0x4d4194880b0b02 0x21604887a5053e 0x248c4588137095d 0x186c31086231202)) (q (w 0x1b9439282551642 0x256c02f8b0509b2 0x140c23c8581010a 0x1ee43d281350652) (w 0x2443fa83c71016 0x84c26c8478810b 0xecc1bb817b00ba 0x2443dc87f5010a))) (q (q (w 0x14c3d4405d826a 0x13c40d78d3b0232 0x1d2c3d987ad078e 0x11a042c29f0f22) (w 0x6bc199887705c6 0x21fc30d88510492 0xf1c280821e8123 0x188c45880911a0e)) (q (w 0xb1c02e832910fe 0x40e02e8329010a 0xb1c08180910fdd 0x21602e8329010a) (w 0x1ab40f780050c75 0x1a0c583860d0c92 0x24642c080350d0a 0x13c40d78b5b0116)))) (q (q (w 0x1ecc3d683c716fe 0x14ca002c7910e96 0x52a01ac447058e 0x17f4683808b81fa) (w 0x84c01a815702fa 0x44c002813502f6 0x140c02e80850002 0x110c2258368806b)) (q (w 0x218c0588055160e 0xd1c12f84dd17ca 0x1fbc59e882f0492 0xb1c01a87530fd6) (w 0x2140008113000a 0x1602e8503053e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761313),(1,1523743),(2,1058472368752500791),(4,1277980),(5,1908873),(11,9731956782),(12,1072086299564922611997035716622),(13,12215115830),(14,1785971),(16,87421510426670),(17,14429347855),(18,1917106),(19,1917043),(20,12483534963),(21,15704932439),(22,15705260215),(23,1441187618577784864),(24,8782565639842110285384908540207126),(25,747805852612901954708832616486),(29,62870636585529175610343564),(30,129204227285038),(31,36574249258403579571134496),(32,2398328957002716545055),(33,102265185058849),(34,529892440708975342364601344026),(35,19647110851799450009255968),(38,1058448727105191982),(41,2454453843504228103284447313674272),(44,102265185525793),(45,8670793972341076508718),(46,1058472368751960110),(47,10671480878),(48,86871083442223),(49,86871620321313),(50,913636323204975558307839926306),(51,70729023352407690131652624),(52,120410952818802),(53,129208119935007),(54,102815008677952),(55,792727004046802990),(56,6899793932026177134622),(57,708172733762614003679984082966),(58,127558852731063),(59,833264898251276334),(60,1058448726366814254),(61,128657491460124),(62,4685796233536106523411750715596945),(64,8670789456647290773568),(65,71032915284526946693070962),(67,124836680528061379620634655),(68,2454453843504228116799645651763234),(69,8080394567646874640529),(70,124807254859944),(71,102264782405665),(72,460548152800342523143917002784),(73,1058448728715903022),(74,127006882013353),(75,8671010161618616500338),(76,8523382169133892862102),(77,70427492918818678030581896),(78,106397794988027802357596174),(79,66497783087353573571510412),(81,56523849400633970967961614),(82,2312449739784081361135498239950880),(84,837753097937174585),(95,794794079138417635939288612893),(100,1058472918575620142),(101,8671010170416856907890),(102,8523382168583398432918),(103,103669853607938883508887577),(104,1058472920589451378),(105,15704342561),(106,529884280459868606545678237751),(108,986406528175980590),(109,127008022347799),(114,4766908539579540082492614539206682),(115,3837359652233327935505),(116,7627032855660173533161111750656055),(117,129202213765184),(118,1914086472991563850),(119,8080619726179376816142),(121,4685536234389827135951622015025174),(122,8080619713534993096718),(123,61151628041262602118884343343112445984),(124,27202970916779489044348938),(130,128655343976476),(131,15704997952),(132,874021033058849703535061688342),(133,3800466176179932749849),(134,5313130720370518065184),(135,119309226369078),(136,911193387757022915744395403321),(137,704545),(138,69823841746828046554710062),(139,100617193595030),(141,126454441230369),(142,8117414156033902870561),(143,1544765462205054998),(144,121508115734677),(145,30226724573082932021051423),(146,6899906540715874902062),(147,10201727009),(148,102815948431406),(150,842268248410013742),(151,986354846498824281),(152,886458763679773548573985464342),(154,126456320737335),(155,500954136914303014331657140493654766067744),(156,70730241089736278185074802),(157,91282385585819119482429468),(161,10604183585),(162,12175328519692265021450),(163,127005874454574),(164,1058472919313989746),(172,824258247879999602),(173,299610809352780439751368302624),(174,8356649893145104067222001521279008),(175,3579078221848289452046),(176,3357699273068780970006),(177,127247965455200005283831830),(178,8080619713535999737887),(179,247723820377620494),(180,102813934747694),(182,10470228001),(183,127008022642802),(184,10470162465),(185,986406528108871734),(186,101717107900569),(187,3948071659467310678048),(188,9003029023752843591794),(190,126453501706273),(192,716158662750642222),(194,12282290222),(200,1062978720179241074),(201,196828017123363),(203,100066161795102),(204,1040449723436286066),(205,14905419600110310195234),(208,226506375299120),(210,15503515694),(211,127243907144476693860114454),(212,12081004712),(214,968389932053258393),(216,1753174),(217,767611684168065468537604784168),(218,1324114369164148775),(219,8670811988390463815726),(220,1360122824748253219),(221,581901641457230741620535795826),(223,56220917365828906513711120),(225,96768433111086),(226,127005875298350),(227,93469629595694),(229,97318121644078),(230,15705260247),(232,237501491576880),(233,115456841883737),(234,102266795671609),(236,64473683330876377718920003313610309666),(239,8486344540505536135214),(240,15503999022),(241,106696226521751309313826838),(244,1292589724481404966),(245,8486322012607902048303),(247,11437373171306787553299),(248,10994736881380184383498),(249,708172733762614003680923615263),(252,1751926095852224527),(253,1042382087327481035551121268758),(254,70730203772871276845522976),(256,1035911481474351136),(257,97318390079534),(258,1612398076126617638),(261,108206830817305545040257062),(262,123616354638624696635285538),(263,1062978718233223214),(264,96722736381093845670412320),(265,83567246057496),(266,1053962723757604978),(267,120409074057373),(268,842273747042017394),(271,12987543773460409483296),(272,128657490976801),(273,1360166255457517582),(274,8375664079362954739758),(275,13758709875),(279,1058470170803519535),(280,1040428282355720238),(281,87971601784878),(282,93469830946862),(283,4766829272729370187430001906024479),(284,166029410197518),(285,11812552750),(287,1058470171877269550),(289,1058448727910498350),(291,1360122824748253201),(293,101167351980078),(294,183628106121230),(296,8375664084310824402990),(297,127008761110574),(299,8707921672960638025775),(300,6936818037214422122542),(301,8356649893145104067215953938890784),(302,1053959973032108121),(306,24696889441),(307,11806735941475494232096),(308,1585333595798167584),(309,1396198901304148006),(310,16926990828142991851642905),(312,100617462112370),(313,102816485367922),(314,102816619585650),(316,100067639189619),(317,376370345749260619233137909792),(319,1058467422225784878),(321,127005405356078),(323,121510733004833),(325,14430052505),(326,115461137539186),(328,544750443698991235197847158899),(329,8338914727845095194738),(330,124830077197226368188473426),(331,7969808679346279465096),(333,6899883960038326534175),(334,29319845538254395399086094),(336,1396207697464320050),(338,8633846428353745231919),(340,102816619421742),(341,38884584370696058699427461822308278304),(342,120410953392282),(343,96768432914478),(344,6715299437806084169751),(345,87421510402193),(347,70428452365695938834120819),(357,1058449279075696686),(359,129207784284206),(360,1062978719843835950),(361,129205167063086),(368,1058448728581586990),(370,53199119357155449502834734),(371,96768365830190),(372,1017933926738837618),(374,16624574865262352122691598),(375,986375740105891990),(380,14228750536),(383,6641625090540632915998),(388,2028481147331554775654098836652060),(389,129205166858286),(391,10200817688),(394,8486322008209855537199),(396,127005002817582),(397,10671570977),(398,118208171557009),(402,102815948423322),(403,1040394189776609303),(404,126456320385079),(405,842273747176341672),(406,794794079433583558814008270886),(407,1769969634775760968),(408,129208120172658),(411,119311441690777),(413,118211191816345),(414,222653386473482),(416,12214255649),(418,56826586155609843855182518111602655242),(420,106393515609144217955926048),(425,711652310518538270),(427,103368765932232590506852407),(428,12618036865013211652127),(431,4685768969234640919338906108223520),(433,91282385865063193073369135),(437,1837523629186318408),(440,36572404390318332344270870),(441,65592158768899718504431758),(442,50346599676158378974776458692735975434),(443,10469965857),(445,986405979695562867),(446,4464575980584493694990),(448,55315034689386229911437448),(451,1040434328931033134),(455,128657491427352),(462,79172890517519),(465,103371643899066700337438802),(466,6825763725618608209952),(467,102266796138550),(471,963870386419859479),(472,15705260128),(473,9664659489),(477,930967483754975380807849967688),(479,31435650374691410231549984),(480,129205167022126),(482,224307083640913),(485,14942074387581001416719),(492,120410953375858),(493,119859250855969),(495,11806461178467179749408),(500,120410080764061),(501,103371643899063401802555474),(502,117661972979827),(507,118210050646062),(511,26297162157928485549760538),(514,102816485294234),(516,14631256160),(517,842273747646120104),(519,4021867640762111950892),(520,15052993577442286829597),(521,1585353936158851102),(524,7464223872398003729398358012690466),(528,11812397102),(529,842274297670369447),(530,10551785333982039891993),(531,8376917447770257617167462351634466),(536,8782530966035846037480816169443342),(538,12987052816778924843040),(539,124257364779122),(550,12618117929805699014681),(552,1058472916629209118),(555,297135835857889432578000748568),(558,134155586650226),(560,123623216746345976574484494),(567,1072086299564922611997169942559),(570,3800466176732373336096),(572,14631256184),(573,1058448729051603058),(578,129208120270962),(583,12618117938603604238358),(588,842274297670369430),(590,986406526230118514),(593,26297162157928485549760526),(601,15705333875),(604,194621209395299),(605,134705409581170),(606,15705358563),(607,15436898419),(608,124808731189362),(610,102265050841121),(616,8670933594922560315456),(625,711652308370792478),(628,10994750418568285085706),(633,1400676665629884454),(639,7932924208287813410846),(642,123617129618052973334986786),(646,9039972078437486870642),(647,73752592000782358588809248),(650,193528609906720),(658,842274297670320242),(661,4464575984433455562766),(665,36573806468986316425453615),(670,31435871731103500308176927),(672,31133049957870934872547342),(676,134704537428083),(677,842273746773524594),(679,1058473471284658290),(682,986407080079966322),(683,1040433780786192499),(687,237499880882190),(688,120409073991837),(690,1916979),(691,837770147146154099),(692,10604445729),(694,911230258850714928678986711072),(695,849263441162063704976221536281),(705,6936818046562150334579),(707,100953866267494516076699679),(712,4665484102188652763256395961466894),(715,36573843362457421347078166),(716,14315123789751604543522),(717,2312442300355490579888528234397714),(719,3579001634266345029646),(720,1585320401323098189),(725,1950084479322415126),(726,86864707313694),(730,1035914782559297551),(732,1179729),(735,120411020517490),(737,19647110815760756311769102),(740,14206428078128464511811598),(741,1099002568590942322),(742,3383583),(745,86867861430287),(746,3547423),(747,14647165183078376472610),(749,1783488131715776570),(751,1837531327244222522),(752,102816686727282),(753,3186983),(756,846779546565165170),(760,117660227362905),(761,12148154512),(763,3481903),(765,3837283081693209870350),(770,3383607),(771,1017928976990388338),(774,3547447),(775,986407080079573106),(776,1441187618913378336),(778,2398328957002045448214),(779,15705006261),(786,3547457),(787,1017933376915914866),(789,157786428899360),(793,3252579),(795,411078048925822023393198867443441444667426),(798,103916064104563),(803,3481935),(804,3514703),(808,12483190880),(809,29319845722928921377816598),(810,3449175),(812,129207784399021),(814,129206173704365),(815,450657930411919904025178538010),(822,1058466873409683661),(826,11806208973589243494429),(827,15503999127),(830,842273197286178931),(831,127008761110678),(837,1504258906900848714),(838,102265185525790),(839,127005875183673),(845,176478864670768),(850,1771099121151472033814),(855,127008761127078),(856,1042382087290659613793833115686),(859,842273747041992818),(860,1058473471284396146),(861,10884029392041627942946),(862,2951812335760220307470),(864,842273745968218226),(866,102816619290738),(869,109413957820530),(870,127008761258150),(875,842273197487636595),(876,8338910223695779127410),(883,100065222270992),(892,91277921235013572783104045),(898,851283145856974962),(944,87971601793039),(959,14508844018487257410486286),(970,963872582959571002),(1000,819734300642762767),(1040,3383655),(1045,31133049948863736691679246),(1046,19647073935791654179119126),(1047,15435898976),(1048,126454038577241),(1049,8486186887577254764633),(1050,19647258394225192691089440),(1053,19647110820264355939172366),(1055,3449209),(1057,36574286156377732283752480),(1061,119311240405144),(1064,3383599),(1067,36574286124865180886564896),(1071,3579064692907532607510),(1072,127008090284215),(1079,486432745187573774),(1083,11142297321521979711530),(1087,1441187618644942880),(1090,127008090284185),(1091,14631256171),(1094,10604380193),(1095,871575682010008341325995057232),(1096,124523823969265791388745760),(1099,11437526296992653131814),(1100,119859250970654),(1102,4464598511228893798470),(1110,19647258394216945615552526),(1112,3514721),(1115,2951812344557387202574),(1116,3449143),(1119,648575525241348134),(1120,2398328957002448109582),(1122,2629943),(1123,2398324453952576544793),(1125,16926990828142991851642902),(1126,2810143),(1128,3383639),(1132,1292563332980850710),(1134,3547439),(1135,3247018815225808371782),(1136,116560246309013),(1140,117659958714422),(1142,12214599737),(1148,986391133402873998),(1152,3383631),(1155,2941271),(1158,15705260218),(1162,8486340029205837258813),(1165,19647110820264355939139598),(1167,14508844000472858901004302),(1169,3481969),(1172,129207784661197),(1173,13872496542763082063959),(1176,12416630957),(1193,128649974456375),(1194,19647258394225192691040270),(1197,83567246254135),(1200,13208332681418425950255),(1212,26296534923593984359268377),(1220,10201014327),(1223,3449191),(1224,968389380955103382),(1225,14430126247),(1230,747680009636225049),(1238,1585320401054203921),(1239,486445940870971424),(1241,129207314784410),(1243,102815075917981),(1246,19647110851799450076315670),(1254,16926990841650492131688462),(1262,29319698112917294823981070),(1269,202317388062768),(1271,193520556802080),(1272,819741997224288271),(1273,3579064711052293357600),(1275,100065759207481),(1278,202317388120161),(1280,1585333595798052896),(1281,127005942538393),(1286,12282306713),(1291,127558851551271),(1295,14497276114),(1297,486445940870824006),(1298,120409073909919),(1300,10201276503),(1304,10551929453568162258970),(1309,542278793642921171429886263318),(1312,15571149026),(1320,11437373169657520209951),(1326,36573843362462369485094944),(1328,36573806468974221797482528),(1332,1657383492113752112),(1333,1445708812606111776),(1337,1062970472500002995),(1342,990912328102273183),(1345,10551929453568162258958),(1348,120960976576587),(1350,3837283091039662768160),(1361,15906463915),(1364,100957333674372041076719688),(1368,819754099772031030),(1370,972895730301067417),(1374,1657384043010334767),(1381,486445940870938656),(1382,12987052816778589241376),(1383,127008761110687),(1384,79169132552207),(1392,824246703410585742),(1394,15638143153),(1395,111611974123661),(1399,1855536377958367264),(1403,119859251167286),(1404,128657491673142),(1405,1360173952038944806),(1406,193520556769312),(1408,15704998008),(1409,3579082717203257483296),(1410,10671562897),(1415,571996609764109550677863374870),(1420,1072111387911702669827462397966),(1422,977382834770772112),(1427,11031603344631304355874),(1431,15503999119),(1433,118210788769881),(1434,120410080534685),(1438,1035927976296177703),(1445,1945606172422307854),(1447,12617969311018801094687),(1451,26296202859679909463449614),(1452,183624952004622),(1454,86865713946639),(1457,986391134678106271),(1461,1035914781552861214),(1465,98967590600768),(1471,126458199072832),(1479,121510666354899),(1480,128657559011482),(1490,981868288160776281),(1498,986391685037899935),(1501,31133418919791602235080726),(1514,1657391190574424112),(1517,990912328639144093),(1524,14362542169),(1531,1288055334098952214),(1533,3579064702804748001312),(1536,113947088066166841755746318),(1538,127008760987814),(1547,128658296356969),(1552,124806650757288),(1554,1693419988130259000),(1567,12349530255),(1571,118209849516198),(1580,15704998003),(1581,113647623771502378138214455),(1583,69518842685763405895426071),(1584,98967590600800),(1585,1035927977906790439),(1588,3579082707306042089494),(1589,1504242962169978911),(1590,8117382631936224346265),(1595,13023883245182758805518),(1599,113643491624268673533354039),(1605,10604478497),(1606,981870487184056384),(1607,12483190848),(1614,128655343992862),(1615,15705260152),(1617,128658297274470),(1618,128655344189494),(1629,837753100084912186),(1631,126451958227008),(1632,981863889644150799),(1636,128658297012326),(1639,3579064707751946223647),(1640,1657384043480096815),(1642,127005942538399),(1643,100616052662417),(1645,79172890648591),(1646,9664077871),(1648,8043483056850581823504),(1650,1058448728111824942),(1652,1884256),(1654,102264246001680),(1658,128655343943704),(1667,126458468450406),(1670,126456320385126),(1672,12483231859),(1674,117660227149882),(1676,15704997984),(1689,57128054056024804384047118),(1691,31133418919791602235424800),(1693,14631256128),(1694,3837359664879322398752),(1700,1445708812807045149),(1703,120410617389210),(1707,824246153520562329),(1709,14832845003),(1719,118761685573782),(1729,12215058489),(1730,14497276047),(1732,128657491476510),(1738,128653464518689),(1745,968376734893449369),(1746,119857371365409),(1763,4464575989931819008032),(1764,15705260096),(1773,819738700904136727),(1777,3837283091039662759968),(1794,123323051700608133906350132),(1803,1360122824748253222),(1805,1072087206259336866963938205728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c434f813715f9 0x11e42c08e1b0c96 0x92440587a50a06 0x22c23c40358f72) (w 0xecc1bb817b0426 0x1ee43fa803502ae 0xca409a805d000a 0xd65bf8356800b)) (q (w 0x1760ab8233011d 0x21618f88c514a1 0x8f412a828319d9 0x15e438780bf0646) (w 0x1e943c881d50052 0x15ec281879b0f32 0x1a32045c005053e 0x172058c00500d6))) (q (q (w 0x17604580b10af6 0x1e6c28180bf0f31 0xa42bc870f0f4a 0xa7c3c881d510fe) (w 0x131202ec57b00ba 0x1762bd805d0052 0x32ec3788433161d 0x5bc05080b9012e)) (q (w 0x12140358451053e 0x22e3d2800500ba 0x17404bc48503c1 0x34545fd40b1800a) (w 0x7543cc808b0207 0x22e058829f0f22 0x117436682630541 0x24a42ad860d05f2)))) (q (q (q (w 0x34ec42b86710106 0x111c24283c715fa 0x17419881b10f5a 0x88a08cc29f000a) (w 0x2d40a9818315a2 0x237417c86cd0356 0x19c4041892901d6 0x4646c18afd1a76)) (q (w 0x6c424287ad088e 0x1ac22880b10662 0x46602e829f000a 0x11c16e82e31069) (w 0x1b340d581358492 0x4de041892905f2 0x1402e80b1090a 0x464163808b053e))) (q (q (w 0x20fc62d86b88297 0x21fc09a861f0356 0x464163814b0812 0x17405883310362) (w 0x11e2045c08b000a 0x12143d2829f026e 0x1ee4058800500ba 0x7bc0fc822a8233)) (q (w 0x214430281ab03b2 0x24a417c815d0d9a 0x92408c84790106 0x1ee43ae88030fea) (w 0x6c426a808b0f4a 0x17405884850662 0x532045c29f000a 0x181c117801308fa))))) (q (q (q (q (w 0x3ac17c86cd090a 0x1ac22880831252 0x1424280b102ae 0x4e045805d053e) (w 0x2e242800b1481 0x6a2009c0131a75 0xa5c498811983ba 0xa7c09ac0b501be)) (q (w 0x1abc05a80de826f 0x12140bd830f026e 0x114209bc00b02ae 0x22c0ab806b026a) (w 0xa7c002805d0016 0x95c2868178826b 0x4d4602819f033a 0x1402e80b1090a))) (q (q (w 0xd3c17c4135853e 0x8bc20483890106 0xc3c1588be9161e 0x1ac2288137026a) (w 0x34405884850226 0xa7c002808b0002 0xc3a035c01300ba 0x1ac3fa817b026a)) (q (w 0x22c00080d10026 0x1062002c00500ba 0x1462c40138a42 0x1ae0c781b880bb) (w 0x353c095840d07d9 0x22c41344083893e 0xa4c0d88c7f0d66 0x17466484bd09e2)))) (q (q (q (w 0x1e844438b010f22 0x6fa045c29f000a 0x6c468a80e9135a 0x1814468883f1162) (w 0x186c30f862302de 0x1e44079831f0142 0x7540028b010f32 0x2c6001872d053e)) (q (w 0x1402e829f0271 0x6cc12786ba81d3 0x1894306802f0646 0x2bf442b86710512) (w 0x2c40748d15078e 0x754396808b09aa 0x2c0444382630006 0x1d2414f8799004a))) (q (q (w 0x1e4400287a10f36 0x3a4081408b80ba 0xc0ea872d110e 0x22c00287a1053e) (w 0x9da045c7990f22 0x9424f80fd18da 0x55c002829f0442 0x10c3cc808f098a)) (q (w 0x3f40c040438116 0x1b8452e8303020a 0xa4c04880e704ba 0x32741638c1701a6) (w 0x34642bf890d1992 0xa7c25e81071602 0xc02e8043000a 0x9dc0d18ae68117)))))) (q (q (q (q (q (w 0x3f459a8181013e 0x26b4033408f893e 0x25e445880a119ea 0x19d4181862301e6) (w 0x10c2bf808f0e42 0x3a40d8802504c6 0x1408382c7121a 0x9745fd829f00ba)) (q (w 0x327416380d301d2 0x2c0468c857f121a 0x14001808b020e 0x2fa413d40058086) (w 0xc34640438fde 0x4bc05281b080bb 0xf1c39e889901b2 0x1cb4393873708a2))) (q (q (w 0x1400187430e56 0x285c1dc406780ba 0xc397408b8456 0x22640978d3c811f) (w 0x1cf41e3874309e2 0xc39b84510492 0x176033805d011e 0x17602e80031939)) (q (w 0x159a033c005074d 0x17403381850182 0x174002801a80cf 0x1a7c2b6887e811f) (w 0x1c3c58c80bf0ce2 0x15dc011879b078e 0x34442bd80290af2 0x3140338c8f0492)))) (q (q (q (w 0x157a014c08f00ba 0xfc68640679632 0xa40d88d110be2 0x1944047805d0aae) (w 0xaec13880768053 0x614060805f0496 0x1de014808f00ba 0x23e002817315ed)) (q (w 0xf6404482bd1321 0x1e4469d8581025e 0xf1c3dc87b30e96 0xaf45fd4091818a) (w 0xf643078991087e 0x35bc15c409f818a 0xefc6f1843f057a 0x341c23c83c709e2))) (q (q (w 0x23c0628091013e 0x24603b805d0052 0xf1c3c488e90149 0xa400287790e8e) (w 0x1ee204fc0910362 0x1d2c1e387b300a6 0x13c41df40538f22 0x2c63d287950f3e)) (q (w 0x111c5f48b0519b5 0xefc278875c81b3 0xd1c03380d9014a 0x2961e382490182) (w 0x184448a82ef0221 0x19ac5fd86251246 0x111c683857f0ce2 0x2c4052880b043e))))) (q (q (q (q (w 0xa40608053078e 0x27c04881b100ee 0x3140b7405380ba 0x14c014805d011e) (w 0x41c2428ace811f 0x143bd802900a6 0xb7c70b409180ba 0x189435c86110356)) (q (w 0x19c42778ca510a2 0x1e3c57e83bf1122 0x143bc83c711d2 0x92404780530052) (w 0x19fa04fc0770122 0xaf466a40a5890a 0x294580825d17f6 0x24404f805d0052))) (q (q (w 0x2c603b8053011e 0xa1418082df0c6d 0x189446e861100d6 0xefc0548671098e) (w 0x2dc5148bfb15fa 0x1404f83c70162 0x6c402984d500ba 0x1dc0488249011e)) (q (w 0x3462035cce900a7 0x2943c1407780a6 0x1ac03b80c1000a 0xa402980050f06) (w 0x192c1db402980ba 0x16c0ff806e80a7 0x5c17f818505ca 0xd0405d801f0702)))) (q (q (q (w 0x19200fc157000a 0x92429c80590b02 0x322c44683c7003e 0xa408987370ad2) (w 0x13c439787270e5a 0x7e00187430e7a 0x3274014805908a1 0x335a001c01f0006)) (q (w 0xa41a0800302ae 0x3f41ed401f800a 0xd040b881271aae 0x7c00180050052) (w 0x55c66b81268007 0x7e16d8002800b 0x10442ea802308c1 0x26bc229869f16fe))) (q (q (w 0x1d2c56589fd1446 0x322c3888cbf0f5e 0xde439787b90f5a 0xb4428f85210ac2) (w 0xa600183c1097e 0x136c41083c70341 0xabc25c81ab047a 0x3ac31984f1038e)) (q (w 0x176c3dc87ad0f66 0xc1e0850308ca 0x2d62014c029003e 0xd1c48081b10046) (w 0x13c44fe8a230d2a 0x30942ae83c480b3 0x240441f8461076e 0x186c30f80230b9a))))))) (q (q (q (q (q (q (w 0x23b411b82110362 0x1cdc3f587530e32 0xc64580590f06 0x1f6c2ea81f280b3) (w 0x3d429b80230d3e 0x8ec23e83c7047a 0x1e3c0ef87430fea 0x148428f837900b2)) (q (w 0x12fc2b08c8b05a2 0x16600180290782 0xb1c02dc0bf0421 0x1fdc3f7805d8e3e) (w 0x322c02c87891016 0xf0428184650ac2 0x6c202cc0030052 0xcfc1a3843f0aaa))) (q (q (w 0x196278889d1596 0x5cc163805b0011 0x26001850308ca 0x240d884471a6d) (w 0x1484264820f06f2 0x260018065078e 0x6c41a381e903e5 0x38c0e380e50356)) (q (w 0x1e3c0ef874300f2 0xc1e085610012 0x202c3fb805c8013 0x12e467480090f12) (w 0x15842ed8c8b0c66 0xa41e0850308ca 0x2600f800300b2 0x84418582bd0931)))) (q (q (q (w 0xb3c5ea869f0c4a 0xc25f82d10a42 0x1fbc1e3886e80b3 0x5a411e8c8b00b2) (w 0x70c2b083790096 0x61428f85210486 0xa41e084bf05a2 0x1c12014c0030012)) (q (w 0xa42f481b704ea 0x2600183c10012 0x127c6a78aa314e5 0x3fc18983e9042e) (w 0x9bc00140298006 0x16e139800280b3 0xa02ec30d0005 0xf04001406583ee))) (q (q (w 0x1be07f800280d7 0xa03bc1010005 0x3ec001407985e2 0x2461798002811f) (w 0xa04fc2f70005 0xc4c00140a585ea 0x2c617d80028153 0xa06cc01f03e1)) (q (w 0x4a400140e584ea 0x3a6175800281cf 0xa079c3110005 0x7c2ef40fb8a96) (w 0x3fe107800281fb 0xa080c2250005 0x160c0014103976a 0x41e11f8002820b))))) (q (q (q (q (w 0xa088c2430005 0x2f6c0014127825a 0x4ae2b080028253 0xa096c40b0005) (w 0x17a4001412f8846 0x4de2928002826b 0xa019c01f0065 0x9440014139886e)) (q (w 0x3e600f80f88297 0xa0a6c2590005 0x368c001415384fe 0x5e635b800282bb) (w 0xa0c0c2cb0005 0x29f400140938126 0x6765128002830b 0xa0cfc2d10005))) (q (q (w 0x339400141a185a6 0x49609280028347 0xa046c08d0005 0xb8400141b38cb2) (w 0x7563608002837f 0x166a0ecc67d0005 0x28c00141dd803e 0x7a600f856e8147)) (q (w 0xa0f7c29b0005 0x1b2c00141f18d8a 0x7de36b800283eb 0xa038c0710005) (w 0x185c00141f98422 0x83e2f0800283ff 0xa0dbc1b70005 0x1b6400142118552)))) (q (q (q (w 0x32606480028427 0xa08ac1150005 0x101400141df83be 0x5a60b48002842f) (w 0xa10fc47b0005 0x2d8c0014221936e 0x89614880028447 0x13a2117c01f0611)) (q (w 0xfdc0014237803e 0x90e1c38002847f 0xa036c06d0005 0x23e400142198432) (w 0x93e1f480028497 0xa026c04d0005 0x7cc0014251864a 0x956195800283e7))) (q (q (w 0xc2001c0730005 0x24013401f803e 0xba403c82148063 0x111c14a866480e7) (w 0xe742a04257959a 0x9662dc82571016 0x1d0a12ec1cb05cd 0x16e412b878f04b2)) (q (w 0x2e441eb8ce904ba 0x7fc01281a900f2 0xc403981b101ce 0x71a039c009097a) (w 0xc41ec80691326 0x2a241ff406980e6 0x121c40583470d16 0x191c33289ef04d2)))))) (q (q (q (q (q (w 0x95e51885d10b9a 0x23a4278834702ed 0x6c43c787890f16 0x65c223808882ef) (w 0x1c9c39e8743078e 0xf1c5bf89f28113 0xbf451d837106f2 0x38c0ef809f088e)) (q (w 0x5dc04482570166 0x6c4012826308ca 0xbf4071809e8113 0x23b405983710cbe) (w 0x1e0c39b87f50f5a 0x6c401282630112 0x1cc018800900d2 0xc40148c8a8063))) (q (q (w 0x1a40958c8a80d3 0x39401240318062 0x240188069804e 0x1d0c1ac880a8013) (w 0x6c41d188e9088e 0x1ce03580268063 0x2eea044c0090039 0xf1c0d884470166)) (q (w 0x362464f81cd1946 0x95e035800915f2 0x95c069857d1b49 0x1ac1d8806b0012) (w 0x29ac13340d38012 0x5c07581d30b72 0xbf402681070982 0xb1c04281b081d7)))) (q (q (q (w 0x2be46e48d89039a 0x98c17e81df01d6 0x240548c8b0162 0x21604480d3013e) (w 0x20bc3d682350219 0x322c0d4808511da 0x85c04f80a901e6 0x1304048408581a6)) (q (w 0x4440d18993011a 0x4f40f9804b0362 0x32344f740d380d6 0x3ae17e80a907be) (w 0x3fc2c981530715 0x8f425d89eb0a42 0x199407581a10122 0x17442e689230c36))) (q (q (w 0x41c03580e301a6 0x2ac402d809081d7 0x1f440d1803d011a 0x18aa079c06b0096) (w 0x3cc35e813d08d2 0x38c07583c70f02 0x8f40d040eb820e 0x65c39784f1151a)) (q (w 0x3ae075873d078e 0x2cc1b0848908ad 0xa9c26d84ad095e 0x22e44c7866504c6) (w 0x1734463809115de 0x6ac046823d0b9e 0x68c0df80d3078e 0x1e3c3dc87e90222))))) (q (q (q (q (w 0x200c3a181691016 0x12c403580e301d6 0x2240428009020e 0x36240e680448113) (w 0x327c0128dc915f2 0x21407180090112 0x195c23480ec808b 0x1c4059848f0ca6)) (q (w 0x223422383c7068e 0x44c0a1811b1b4a 0x11600480450682 0x1eb42e6861b03f1) (w 0x41c25f80d311da 0x1c61d8878301c6 0x24425f805b18c1 0x1ac083803d0346))) (q (q (w 0x223405480170762 0x11439b80711916 0x2bf201ec009010a 0x12fc083404581ee) (w 0x23408340718012 0x1ac03881b7026a 0x24016803d0012 0x16340c04009807a)) (q (w 0x12fc0138077033e 0x132016c01d0012 0x845f4403d80be 0x47a026c077047e) (w 0x92c6c183eb0142 0x2e441eb805f0042 0x1dc01e823f0362 0x134012817704c6)))) (q (q (q (w 0x2411f8077007a 0x43458280d4807b 0x1eb44768347105e 0xf43c187ef0fea) (w 0xf6004823f0362 0xf40ab805f02a1 0x164a01ec00900ee 0x3084294865d1ab6)) (q (w 0x234048805b0976 0x8ec083805f0346 0xf4016800900d6 0x1c60f4844c809b) (w 0x225c70281930419 0x183446888210646 0xc1c18284cb0c4a 0x56c0fe86710cca))) (q (q (w 0xb1c0128263086a 0x111c65183471b92 0x109c332888e810b 0x123424883c90ea2) (w 0x2c14119808519c2 0xe3c010808f00f6 0x327c1a3844700e2 0x8fc0d88af91946)) (q (w 0x24026803d005a 0x86026803d0762 0x55c110823302d9 0x22010c0090042) (w 0x6a2004c0210422 0x49c15781c703b6 0x1e40124021842e 0xf627982a6805b)))))))) (q (q (q (q (q (q (q (w 0x136073825d0351 0x9201ac0350f71 0x80c09640718126 0x1dc00e407b8396) (w 0xd4404a8420810b 0xb1c0f140898332 0x372457c80b3159a 0x16e41d88d89193e)) (q (w 0x223400480938362 0x1342608b910112 0x1cc02d814d03c2 0x1c4004806b01d2) (w 0x942039c1d9009b 0x4404a4089809a 0x2240d480210462 0x24039807100b6))) (q (q (w 0x1ac0168021809a 0x7dc04a8260809b 0x71c00880c90476 0x9c004804d034a) (w 0x2fa4600857480b7 0x6240708d83075e 0x16e4049849f0242 0x24425d80970b26)) (q (w 0x2b9410d821d1b0a 0x13ac61082d709de 0x4400385f3012a 0x71c0258169002e) (w 0x840d281e10476 0x86004805b009a 0x13ac16b8ae501bd 0x1c03185f3012a)))) (q (q (q (w 0x71c00b800d0022 0x840ab823b034a 0x30fa006c04d0012 0x70c04f821b0296) (w 0x94c259811100d6 0x5e004800d038a 0x16e427584ef1519 0xae400882bd111a)) (q (w 0x8f403d8017024a 0x1ac08881c3022a 0x94c0e281470966 0x1a2008c009001a) (w 0x341298011090a 0x5404a400d8012 0x17c0f081550202 0x3400480e70352))) (q (q (w 0x4600680090632 0x44121809703fd 0xc62008c00d0012 0x441218097005a) (w 0x2552004c00d0012 0xa2c1bd400d8492 0x1cbc05980028023 0x196c31285d50c22)) (q (w 0x11d200ac1b10062 0x6c400a878911d2 0x6b40068080802b 0x12041eb80150046) (w 0x16342c78ce90a32 0x7b417e89b3097e 0x3600480a91916 0x3600682790149))))) (q (q (q (q (w 0x2dfc39784a30ef5 0x7200ac1b116ba 0x16d2006c027001a 0x5e124822910ee) (w 0x6c44c783370415 0x29c05985f50de6 0x6bc2e48afb0142 0x1ecc3dc877b16ba)) (q (w 0xdf2010c0090e5e 0x10ec3d6833f078e 0x1bcc0d880a1066e 0x6bc136853d1196) (w 0xb627880090ef6 0xc601c80370d79 0x3600682790161 0x3e43fb80bf0fdd))) (q (q (w 0x20ec0d780ad006e 0xb1c43f88c11236 0xe60048249031e 0xce1038b270065) (w 0xcfc1dc814518d5 0xdc043843b0c7e 0x246c41d861b0142 0x2582026c24910fe)) (q (w 0x11c30d85451042 0x8da02dc1af10fe 0x20a02fc209164e 0x15c00440638152) (w 0x214401c822880d7 0x1ecc163887f0c36 0x1cf403580091016 0x1ac12487b280d7)))) (q (q (q (w 0x8143dc406b8012 0x1c637983370876 0x1c1c07781ad0021 0xbe40388323058e) (w 0x263c30d81b1055a 0x214405080a70166 0x26cc115891f0bea 0x9c00e8009035e)) (q (w 0x2302008c00900ae 0x240d7872f032e 0x1cbc0cb805a80e3 0x1c401181b116d6) (w 0x15dc03580090022 0xf1c3d640118af2 0x8406c803100d7 0x91412085d70bda))) (q (q (w 0x26cc13e874b0f5e 0x15c00482490012 0x3400e80270aee 0x442d680110012) (w 0xf1c3c140118012 0x1a7c3c784f10a72 0x22010c7850032 0x843bd403193e2)) (q (w 0x9243bd40218012 0x1e2439580310042 0x4600480110043 0x7414382251915) (w 0x440ab800d00ba 0x46098842c801b 0xafc18380130a35 0x184412481ed0072)))))) (q (q (q (q (q (w 0x1ecc38f801710fe 0x17dc49185030012 0xc62e6861b0ba2 0x8ac2a382490029) (w 0x59c01881af05da 0x7403785790012 0x17442fb80b3097e 0x3407181b11462)) (q (w 0x262202ec00900ae 0x9243dc802d0676 0x147c1bc8c6b067e 0x6bc115822d03da) (w 0x17dc32382390062 0x174011813d0ba2 0x15e407180091252 0x12fc006801d00de))) (q (q (w 0x385c0198610801b 0x1a6a016c249005e 0x92470b802d00be 0x22c434a8044805b) (w 0xb42fc88510c92 0xb0c15f8737078e 0x1540d88b6b00b6 0x1cbc2bc80710046)) (q (w 0x1c9c39c873d035e 0x842818009001a 0x6e43a5400d8012 0x340134021831e) (w 0xb621f8412801b 0x13bc2758433143d 0xb404c80a1034e 0x188c458861f003a)))) (q (q (q (w 0xbe004872f10fe 0x1ccc018c2690e6d 0x8a40f68227005e 0x188c0d588511162) (w 0x1d0c43f88c10c36 0x343978249032e 0x2404045402f8012 0x378c30d84ef10a2)) (q (w 0xc2019c24910fe 0x1d0c43f86231162 0x8c399872f032e 0x332017c02f0012) (w 0x89c06640319366 0x1041e381ed0df6 0x2405080a70066 0x11600485c3003a))) (q (q (w 0x26cc113807903dd 0xcdc4424055803a 0x24022895b00aa 0x1160068027005e) (w 0x2a0c2e6861b10fd 0x81c12d87f480b7 0xb1c12486110efe 0x59c2e6861b00b6)) (q (w 0x1140d880b31506 0x24017800d09aa 0x1eb43328514808b 0x38c09e85cd110a) (w 0x28405386f30062 0x13bc29885868063 0x16e46581a70356 0x2804227839106d5))))) (q (q (q (q (w 0x1eb4634885f0b3e 0x24120805b0a0a 0x173c3dc87af0e96 0x173433285d10c8e) (w 0x1ac045405b827e 0x17dc2e781a709de 0x2409f85d10c8e 0x33202ec00d005e)) (q (w 0x89c02e8989017a 0xc402d877f03da 0x1ee4004802f003a 0xc60068027008a) (w 0x173433282690f59 0x1ee401881b11506 0xbc02b802f008a 0x22144fb402f8012))) (q (q (w 0x15404c80a11236 0xc6004801d0492 0x81c2cc85e30369 0x22b43bf81cf059a) (w 0x362022c6a51236 0x179c2f781b5032a 0x230441d8037067a 0x1e0a01bc2490082)) (q (w 0x19c401881b104d2 0x1d1c08782490862 0x243c7877b0f0a 0x9c395800913e2) (w 0x362006c02f001a 0xadc03a402f8bde 0xc60e480c710c2 0x38c1bd40558362)))) (q (q (q (w 0x15c66789dd06f2 0x1a3c019405b878e 0x16c2238be90f72 0x10740048057078e) (w 0xa6014812a8067 0x2bc15c82bd006d 0x92402281c90142 0x174c3d687f50fd6)) (q (w 0xa7c00480330ea6 0x3402a84d50a06 0xc40064033803a 0xaf450184e28063) (w 0x1cdc3a1844717f6 0xcc01887330e5e 0x2672018c009001a 0x80437982bd025e))) (q (q (w 0x3d41f082f90516 0xce3dc87ad018e 0x212c1b9807f00c1 0x38c0c6804d055a) (w 0x79c41d88c10082 0x311c0c3864b057a 0x6f45068b19022e 0x9240148049018e)) (q (w 0xcc051812d0012 0x7401189290366 0xc425f85030af2 0xfa019c00d0012) (w 0x1eb43d48037888e 0x1fd201fc7b30f72 0x125c28740438086 0x10c07a854907da))))))) (q (q (q (q (q (q (w 0x6a4506805717d2 0x12fc0d981ef00b2 0x3401f8009003a 0x2bf2019c0330062) (w 0x19c338833f1666 0x92401180c71632 0xdc3a1403f8e5e 0x24006803f0e66)) (q (w 0xcc1e380310e7a 0x19c2006c0330e6e 0x3401340318032 0x2fdc466848e801b) (w 0x131c2648cd08067 0x322c0378062806f 0x74006800102ae 0x88c69980a4801b))) (q (q (w 0x10e18d800c807f 0x1165148d8317f5 0x360c566810910ad 0x30c05a81b117d2) (w 0x1ee403681550142 0x1363d6877b078e 0x18f4470810501b9 0xfc003818b066e)) (q (w 0x53c01489b3055a 0x30c18e802302aa 0x1e013800d0012 0x16e40aa804b116d) (w 0x9240228b05016a 0x28a40fd4023809a 0x1b6c0aa8b050142 0x214411482470096)))) (q (q (q (w 0x1e0c43f861b0c3e 0xde401187f511da 0x92400381b106f6 0x7640f6804d0012) (w 0x34042801d001a 0x311c0148b1c800f 0x3e00e800f1b0a 0x8a417e81ed0205)) (q (w 0x8e31288dd0c22 0x3c1bd837900a6 0x12c159814f003a 0x16e466e80c102aa) (w 0x3040aa806d0566 0x214003800d0012 0x2140214007801a 0x42003c00d000e))) (q (q (w 0x42c377400d868e 0x3e4e685910f06 0xd4c5d280570139 0x4667483c717f6) (w 0x16fc07e80870059 0x24124800708ca 0x240445880210022 0x21fc30d862310a2)) (q (w 0x140c00483310402 0x4600385691b06 0x360c1008bfb03d5 0x16ac32d401d8ad2) (w 0x7040a4833f0856 0x114409c81b30352 0xebc5f4801d090a 0x1c00480110362))))) (q (q (q (q (w 0x15c48d40118ad2 0x121433b867e803b 0xaf41074027800e 0x2fea01fc201005b) (w 0x5e2021c73706a6 0x10441d81ed01c6 0x924003804300ae 0xfc003802d0012)) (q (w 0x752016c0070ad2 0x2fdc09e80a101c6 0xb201fc0070012 0xfa008c011004e) (w 0x642016c00900ae 0x81c14289230026 0x22b42e8818d03da 0x15c5fb86a50efe))) (q (q (w 0x2412484d5000e 0xc0b185ce8027 0x1c228877b0f72 0xfe30a80088007) (w 0xe00384510006 0x24162800d0e01 0x364c786551172 0x1e0c377810b0f11)) (q (w 0x245fb85cf001a 0x1ecc0678034801b 0x360c15140358de6 0x29c008802504c6) (w 0x1cbc21285cf1172 0x15a400486f30ef6 0x1c06d803e8083 0x159441640459b06)))) (q (q (q (w 0xebc6c1803e809b 0xfe0208569008a 0xfc30a8c5f1181 0x1046c1800900ae) (w 0x5cc0e640458ad2 0x1160088007008a 0x340158263001d 0xebc0d8800900ae)) (q (w 0x15a4008803f008a 0x10c004400d8082 0x10439582c50ad2 0x4da006c00d0dd2) (w 0x21fc11582bd0356 0x186c00380090492 0x15c2e885cd0bee 0x32007c009005a))) (q (q (w 0x9aa006c01100d2 0x1dc174849d04c6 0x419882008023 0xd7c100402b800e) (w 0x1eb43dc84550002 0x1dec0038d830de6 0x5b4047831a807f 0x1eb40f182688083)) (q (w 0x1ee401a80410f72 0xfc0d88ddb1b06 0x1dec004800d000e 0x1dc06081d4806b) (w 0x121c0c2403f800e 0xad415e802a8087 0xd4072800d018a 0x5b4100402b800e)))))) (q (q (q (q (q (w 0x75415a808f057a 0xac10984850182 0xd4072800d007e 0xae01a8069000e) (w 0xd603b80c30939 0xcc2022c17b061d 0x1be43c74053800e 0xfec1b08833081e)) (q (w 0x2fec4f58a8d1062 0x214412489ef078e 0x22c431089230c36 0x1ac202ac87f0c46) (w 0x2cf43f787f5105e 0x16600380090f06 0x187c281805300aa 0xac004800110fe))) (q (q (w 0x1e4065405b9b06 0x19dc12581550c4e 0x1760038485165e 0x114004805503d5) (w 0x34004805d03d6 0x6c46c185030056 0x2ac026404580b6 0x73202ac6fb0f06)) (q (w 0x18d45548379030a 0xe6c1fd8361065e 0x2af457e8a8d090e 0x92420e83c71606) (w 0x188c458861b1202 0x21fc3108923006e 0x36c02640378002 0x400386fb0f06)))) (q (q (q (w 0x3426a80370012 0x360c02280090056 0x440d78036809b 0x12f402c81cd0036) (w 0x186c30f8605009a 0x34003800110fe 0x360c02280090056 0x2fa45fd80548023)) (q (w 0x360c00881b10082 0xac0068009008a 0x73403b82148023 0x4401f800c8037) (w 0x21440f68e16806f 0x6ac0de861b04aa 0x31427f80fb10fe 0x87c07281330012))) (q (q (w 0x2e3c2c9403f800e 0x23414c828d0a26 0xad40de82d904aa 0xfc10980c101f6) (w 0x394015800d043e 0x1a401b80070022 0x4400680050022 0x333c23989dc800b)) (q (w 0x46027829c801b 0x2cf42e98249123d 0x3d2015c7370f5a 0x245ae801507ae) (w 0xde00385be802b 0x741638c630d49 0xac00a801d8492 0x560d880090166))))) (q (q (q (q (w 0x1cf43a1844714c1 0xae39781970e6e 0xce3dc80330f65 0xf5406f803b0311) (w 0x1ae436686af03ca 0x6a433b8b2f0382 0x6cc49481390092 0x1214029800b01a2)) (q (w 0xa60148005000e 0xdc19b849b0cd9 0xde002800707b2 0x27c412483c70a55) (w 0x1dec3c1878f0f12 0xec00a802a8077 0x2401480370362 0x87c0ba820e802b))) (q (q (w 0x5600a8005000e 0xa663484690b3d 0x1c004816f0142 0x2cc223885e8057) (w 0x2d7401580378362 0x1dec00384510012 0x543d687b90f56 0xc16380128057)) (q (w 0x6c400384510166 0x57c117400380a6 0x1e044f888e9078e 0xc3a387850f06) (w 0x1c22880150012 0x32001c0530056 0xa4050843b087e 0x2d741e3837d067e)))) (q (q (q (w 0x3600487b3035e 0x19c45a784670869 0x2cc223801f0cb6 0x1ecc3d5800d0362) (w 0x1c3bd87ad0f72 0x360018009002a 0x48a009c01d0011 0x15c1e3846f1696)) (q (w 0x200c3ae87f50fd2 0x15c01c401d8492 0x11b4091401f8012 0x248c13282491076) (w 0xba014c87f0c42 0x7c01480510796 0x8400b89eb0412 0x188442880591246))) (q (q (w 0xb1c43f861b0c3e 0x2b40048249003a 0xc00a85030026 0x11bc0e84013801a) (w 0x1e143a38249078e 0x1e0c3c4878f09e2 0xc004800d0026 0x6bc278832c801b)) (q (w 0x65c39e874310fe 0x1c006872f0e56 0x272001c0090006 0x3c3d687ab078e) (w 0x1744323800900ae 0x3601685cd0cca 0x92427883a5041d 0x1cdc39e8743078e))))))))) (q (q (q (q (q (q (w 0x54013800d0e5e 0xe00480070006 0x318a006c4f1117d 0x70403e400f858e) (w 0x22340ab800500de 0x1c24280031916 0x134427e854e8027 0x4c6d28161067e)) (q (w 0x12140d9813916e6 0x2cc00380010012 0x237a009c0030226 0xf5c1bc83c716fe) (w 0x424f8129049e 0x50c08987ad088e 0x502000c0031916 0x1a140ee85d501e2))) (q (q (w 0x19ec25c84db007a 0x5616082c90a0a 0x24ac1dd83f9169d 0xf342fa883f0caa) (w 0x9042fd822b079e 0x13c42cb8007002a 0x2cc2238009035e 0x136c4838b4e802b)) (q (w 0x19ec1e584b907ba 0xb2400385050336 0x240d785970582 0x119c2d040178166) (w 0x23444588b4f068a 0x7605986950d3a 0x8241cc837510ed 0x90400e8bd50a72)))) (q (q (q (w 0x13c400a8051002e 0x369400484470166 0x1eb4009811b0002 0x44c281874b0f5e) (w 0x6ea000c0030286 0x1435c8b2f0136 0x31840e08007090a 0x121400581b30272)) (q (w 0xc645888d02ae 0x20bc29e400b800e 0x5ac163800b0236 0x50c08983410002) (w 0x14ca000c0090006 0x1cdc39e8197088e 0x240a1800108a2 0xc0898341000e))) (q (q (w 0x2e05d80048003 0x3ec15a81590231 0x39410c80650016 0x322c0008005000e) (w 0x59400440018006 0x2e00383d90007 0x81c284869f0831 0x22b43bf8019057e)) (q (w 0x4e12480b316ae 0x1ee4004800b006d 0x15c00940158f5a 0x254c16388030eba) (w 0x941318249137a 0x6c400484d50166 0xc9c4de40138016 0x98c00988ed0492))))) (q (q (q (q (w 0x540038009004a 0x560008dc88027 0x6c413180b31379 0x73401282c70492) (w 0x4c00a8017993e 0x9a2009c0010012 0x9243c289f10062 0x2400381730362)) (q (w 0x4c3c787830ef6 0x4e000801315f2 0x2fda00cc2491379 0x2c3d6401d91b2) (w 0x7400789cc8017 0x23b4421400f80ae 0xf64001882f0fea 0x1c00585cb0ab6))) (q (q (w 0x4c0008009097a 0x2401987ac8007 0x98c007400b8166 0x2c0598009004a) (w 0x4c00080030362 0x24009803a8007 0x1c00181730362 0x22005c0150007)) (q (w 0xc000800b002e 0xe001800115f2 0x240b780a10031 0x22005c72b000e) (w 0x2c0d8844717f6 0x6bc023400b84c6 0x94131800b0e7a 0x1cbc000872b0012)))) (q (q (q (w 0xc39b8743032e 0xc00080688007 0x474152812a8007 0x2a46d2806f093e) (w 0x365464580090afa 0x6001888d0002 0x93425683790085 0x924011864b0ce2)) (q (w 0x4029805c8007 0x9a45688c768017 0x337436981b107a6 0x54412581830172) (w 0x37243dc806d00ee 0x1400487ad0f6a 0x29a4126400f8002 0xc325869f0fe2))) (q (q (w 0x26f2009c2490046 0x92c36786e70142 0x98c009804b009e 0x16e4009c249004a) (w 0x14004819d0306 0x56000800b001e 0x6c4163844717f5 0xec40e68af9193e)) (q (w 0x2c00780150012 0x88458281708017 0x4002800b02ae 0x458280048017) (w 0x1ee40d7800c801f 0x932006c77b0f66 0x75c142805f0706 0x841b1822913d6)))))) (q (q (q (q (w 0x2404491832110fe 0x19ac263862511ba 0xd2469e86710cca 0x5600685b919ba) (w 0x5e476882f0219 0x1fa4372848d0021 0x4ea008cc630e4a 0x2144163887f1a92)) (q (w 0x12346e340199122 0xd8c00c870d0f12 0x5c008889110a2 0x14003815d006a) (w 0x342dc8cdd0002 0xa00bc0090016 0x2405a824b0096 0x643c44003800a))) (q (q (w 0x5469e8cc109e2 0x40018011088e 0x342dc8cdd0a06 0x2400b81b1062a) (w 0x882001c00b001e 0x4001800502fe 0x4c1558c9e8007 0x98c0d8831502ee)) (q (w 0x16e400680250036 0x33740058001000e 0xe0048003001e 0x16e4415808f0ec1) (w 0x3c0be8cdd02e2 0xc0ab81130682 0xe00580010012 0x2ad4109821f0979)))) (q (w 0x7d40e48ae101ae 0x1dc16a81a903e2 0x3ec0ea82b502b2 0x400180e5016e) (w 0x5000e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h39 h55 h56 h59 h61 h67 h73 h95 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u120 := (R u56 Z2859 56)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4148,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1075 u69 69) u81 81),(R u34 Z2135 34),Z3560⟩,⟨(R u1 Z411 1),(R u18 Z1293 18),(R (R Z2325 u111 111) u125 125),Z3789⟩,⟨Z660,Z1502,(R (R Z2699 u120 120) u124 124),Z3934⟩,⟨Z805,(R u39 Z1866 39),(R u63 (R u61 Z3140 61) 63),Z4040⟩⟩,⟨⟨(R u67 Z173 67),Z1126,Z2174,Z3617⟩,⟨Z512,(R (R Z1363 u31 31) u59 59),(R u126 Z2374 126),Z3842⟩,⟨Z704,(R (R Z1630 u31 31) u64 64),Z2753,Z3956⟩,⟨(R u82 Z909 82),(R u98 Z1932 98),Z3328,Z4060⟩⟩,⟨⟨(R Z272 u2 2),(R u56 Z1186 56),Z2224,Z3672⟩,⟨(R u67 Z555 67),Z1398,(R (R Z2539 u81 81) u97 97),Z3872⟩,⟨(R (R Z750 u31 31) u47 47),(R u39 Z1751 39),(R u61 Z2919 61),Z3978⟩,⟨(R u67 Z953 67),(R u56 (R u39 Z2014 39) 56),Z3432,Z4087⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R (R Z1234 u96 96) u120 120),(R (R Z2274 u112 112) u124 124),Z3745⟩,⟨Z617,(R u61 Z1457 61),Z2624,Z3913⟩,⟨Z782,(R u34 Z1813 34),(R Z2987 u62 62),Z4018⟩,⟨(R u82 Z1007 82),Z2091,Z3496,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4155,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u18 Z1083 18),(R u98 Z2148 98),Z3577⟩,⟨(R u1 Z421 1),(R u18 Z1306 18),Z2330,Z3800⟩,⟨(R (R Z670 u69 69) u73 73),(R Z1525 u62 62),(R u61 Z2709 61),Z3940⟩,⟨(R (R Z827 u96 96) u112 112),Z1886,(R u128 (R u126 Z3216 126) 128),Z4044⟩⟩,⟨⟨(R u67 Z177 67),(R (R Z1153 u31 31) u55 55),(R (R Z2193 u47 47) u59 59),Z3632⟩,⟨Z519,Z1369,(R (R Z2456 u47 47) u64 64),Z3854⟩,⟨Z719,(R u34 (R u1 Z1668 1) 34),(R u126 Z2788 126),Z3963⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1942 98),Z3339,(R Z4068 u96 96)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u56 Z1191 56),Z2230,Z3686⟩,⟨Z565,Z1403,(R u34 (R u18 Z2560 18) 34),Z3896⟩,⟨Z761,(R Z1770 u3 3),Z2932,Z3985⟩,⟨(R u67 Z963 67),(R u39 Z2020 39),Z3445,Z4097⟩⟩,⟨⟨Z378,Z1248,(R u61 Z2284 61),Z3760⟩,⟨Z621,(R Z1468 u31 31),(R Z2644 u123 123),Z3919⟩,⟨Z786,(R u98 Z1828 98),(R u126 Z3010 126),Z4024⟩,⟨(R u82 Z1011 82),(R Z2111 u97 97),Z3506,(R Z4131 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R Z4165 u124 124),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R u18 Z1095 18),(R u98 Z2157 98),Z3593⟩,⟨Z429,(R u82 Z1322 82),Z2342,Z3817⟩,⟨Z681,(R u126 Z1535 126),Z2732,(R Z3946 u96 96)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1910 34),(R u126 Z3220 126),(R Z4050 u96 96)⟩⟩,⟨⟨(R u1 Z205 1),Z1161,Z2200,Z3641⟩,⟨Z528,(R Z1388 u95 95),Z2488,Z3862⟩,⟨Z723,(R u98 Z1735 98),(R u56 Z2878 56),Z3967⟩,⟨(R Z938 u3 3),(R u98 Z1949 98),Z3359,(R Z4072 u96 96)⟩⟩,⟨⟨Z314,Z1199,Z2239,Z3708⟩,⟨Z590,Z1413,(R u98 (R u82 Z2586 82) 98),Z3902⟩,⟨(R (R Z774 u95 95) u111 111),(R u67 Z1792 67),Z2958,Z3997⟩,⟨(R u18 Z973 18),Z2029,Z3464,Z4116⟩⟩,⟨⟨Z391,Z1265,(R u61 Z2295 61),Z3764⟩,⟨Z631,Z1490,(R u56 Z2652 56),Z3924⟩,⟨Z791,(R u98 Z1839 98),(R (R Z3093 u59 59) u64 64),Z4028⟩,⟨Z1048,(R (R Z2116 u73 73) u97 97),Z3525,(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u82 Z1109 82),(R u98 Z2163 98),Z3613⟩,⟨Z497,(R u82 Z1329 82),Z2362,Z3829⟩,⟨Z700,(R Z1547 u96 96),(R (R Z2747 u119 119) u125 125),(R Z3952 u112 112)⟩,⟨(R u18 Z894 18),(R u34 Z1917 34),Z3321,(R Z4056 u112 112)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1180 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3661⟩,⟨Z545,(R (R Z1392 u95 95) u123 123),Z2513,Z3866⟩,⟨Z735,(R u98 Z1740 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3973⟩,⟨(R u67 Z949 67),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3399,(R (R Z4077 u96 96) u124 124)⟩⟩,⟨⟨(R u67 Z331 67),Z1214,Z2253,Z3722⟩,⟨Z612,(R (R Z1446 u96 96) u124 124),(R (R Z2615 u55 55) u59 59),Z3908⟩,⟨Z778,(R u34 Z1802 34),(R (R Z2964 u123 123) u125 125),Z4007⟩,⟨(R u18 Z986 18),Z2065,Z3489,Z4121⟩⟩,⟨⟨Z402,(R (R Z1285 u73 73) u81 81),Z2309,Z3773⟩,⟨Z643,(R Z1498 u125 125),(R u56 Z2665 56),Z3930⟩,⟨Z795,Z1852,(R u63 (R u61 Z3136 61) 63),Z4034⟩,⟨Z1064,(R u34 Z2125 34),Z3542,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4149 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1076,(R u34 Z2137 34),Z3561⟩,⟨(R u1 Z414 1),(R u18 Z1297 18),(R (R Z2326 u111 111) u125 125),Z3791⟩,⟨(R (R Z665 u69 69) u73 73),Z1503,Z2700,Z3935⟩,⟨Z808,(R u39 Z1867 39),(R (R u61 Z3149 61) u62 62),(R Z4041 u112 112)⟩⟩,⟨⟨(R u67 Z174 67),Z1129,Z2179,Z3618⟩,⟨Z513,(R (R Z1364 u31 31) u59 59),(R u126 Z2375 126),Z3847⟩,⟨Z705,(R (R Z1631 u31 31) u64 64),(R u56 Z2756 56),Z3958⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),Z3333,Z4062⟩⟩,⟨⟨Z287,Z1187,Z2226,Z3680⟩,⟨(R u67 Z556 67),Z1399,Z2541,Z3875⟩,⟨Z751,(R u39 Z1752 39),Z2922,(R Z3979 u124 124)⟩,⟨(R u67 Z960 67),(R u39 Z2016 39),Z3434,Z4088⟩⟩,⟨⟨Z353,Z1235,(R (R Z2275 u112 112) u124 124),Z3756⟩,⟨Z618,(R u61 Z1465 61),Z2636,Z3915⟩,⟨Z783,(R u34 Z1814 34),(R Z2990 u62 62),(R Z4019 u96 96)⟩,⟨(R u82 Z1008 82),Z2093,Z3498,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R Z4156 u124 124),(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u18 Z1087 18),(R u98 Z2151 98),Z3578⟩,⟨(R u1 Z423 1),(R u18 Z1308 18),Z2331,Z3810⟩,⟨Z671,Z1532,(R u61 Z2717 61),Z3943⟩,⟨(R (R Z829 u96 96) u112 112),(R (R (R Z1900 u69 69) u97 97) u103 103),(R u128 (R u126 Z3217 126) 128),Z4045⟩⟩,⟨⟨Z184,(R (R Z1154 u31 31) u55 55),(R (R Z2195 u47 47) u59 59),Z3633⟩,⟨Z522,Z1370,(R (R Z2458 u47 47) u64 64),Z3858⟩,⟨Z720,(R u34 (R u1 Z1669 1) 34),(R u126 Z2799 126),Z3964⟩,⟨Z917,(R u98 Z1943 98),Z3341,(R Z4069 u96 96)⟩⟩,⟨⟨Z300,(R u56 Z1192 56),Z2231,Z3688⟩,⟨Z572,Z1404,(R u34 (R u18 Z2561 18) 34),Z3897⟩,⟨(R Z771 u95 95),Z1780,Z2946,(R Z3987 u96 96)⟩,⟨Z970,(R u56 (R u39 Z2021 39) 56),Z3452,(R Z4099 u124 124)⟩⟩,⟨⟨Z379,Z1251,Z2285,Z3761⟩,⟨Z622,Z1478,(R (R Z2645 u119 119) u123 123),Z3920⟩,⟨Z787,(R u98 Z1829 98),(R Z3015 u124 124),(R Z4025 u112 112)⟩,⟨(R u82 Z1012 82),(R (R Z2112 u73 73) u97 97),Z3517,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u82 Z1103 82),(R u98 Z2158 98),Z3594⟩,⟨Z472,(R u82 Z1323 82),Z2344,Z3823⟩,⟨Z690,(R u126 Z1536 126),Z2733,Z3947⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1911 34),(R u126 (R Z3228 u125 125) 126),Z4051⟩⟩,⟨⟨(R u1 Z206 1),(R Z1176 u95 95),Z2211,Z3642⟩,⟨Z531,(R (R Z1389 u95 95) u123 123),Z2499,Z3863⟩,⟨Z724,(R u98 Z1736 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3970⟩,⟨(R Z940 u3 3),Z1955,Z3378,(R Z4073 u96 96)⟩⟩,⟨⟨(R u39 Z315 39),(R u56 Z1200 56),Z2240,Z3716⟩,⟨Z607,Z1423,(R u98 (R u82 Z2587 82) 98),(R Z3903 u96 96)⟩,⟨(R (R Z775 u95 95) u111 111),Z1799,(R (R Z2959 u123 123) u125 125),(R Z3999 u112 112)⟩,⟨(R u18 Z981 18),(R u56 Z2031 56),Z3465,Z4117⟩⟩,⟨⟨Z393,Z1268,(R u61 Z2296 61),Z3765⟩,⟨Z632,(R (R Z1495 u95 95) u125 125),(R u56 Z2653 56),(R Z3925 u96 96)⟩,⟨Z792,(R u98 Z1840 98),(R (R Z3094 u59 59) u64 64),Z4029⟩,⟨Z1051,Z2117,Z3536,(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R u82 Z1113 82),Z2166,Z3614⟩,⟨Z498,(R u82 Z1332 82),(R u126 Z2363 126),Z3830⟩,⟨Z701,Z1617,(R (R Z2748 u119 119) u125 125),Z3953⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),Z3324,Z4057⟩⟩,⟨⟨Z255,(R (R Z1181 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3665⟩,⟨(R u67 Z546 67),(R (R Z1393 u95 95) u123 123),Z2525,Z3868⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1742 98),Z2912,Z3974⟩,⟨Z950,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3403,Z4081⟩⟩,⟨⟨(R u67 Z332 67),(R (R Z1230 u96 96) u120 120),Z2258,Z3724⟩,⟨Z613,Z1447,(R (R Z2616 u55 55) u59 59),(R Z3909 u112 112)⟩,⟨Z779,(R u34 Z1803 34),Z2965,Z4011⟩,⟨(R u82 Z997 82),Z2068,Z3491,(R Z4122 u124 124)⟩⟩,⟨⟨Z403,(R (R Z1286 u73 73) u81 81),Z2311,Z3774⟩,⟨Z647,(R (R Z1499 u95 95) u125 125),Z2671,(R Z3931 u112 112)⟩,⟨Z796,(R u39 Z1854 39),(R u63 (R u61 Z3137 61) 63),(R Z4035 u96 96)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u34 Z2128 34),Z3543,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z4150 u124 124),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u18 Z1077 18),Z2140,Z3572⟩,⟨(R u1 Z415 1),(R u18 Z1299 18),(R (R Z2328 u111 111) u125 125),Z3792⟩,⟨(R (R Z666 u69 69) u73 73),Z1512,(R u61 Z2705 61),Z3937⟩,⟨Z814,(R u39 Z1868 39),(R u128 (R u126 Z3214 126) 128),Z4042⟩⟩,⟨⟨(R u67 Z175 67),Z1135,Z2185,Z3619⟩,⟨Z516,(R (R Z1366 u31 31) u59 59),(R Z2377 u112 112),Z3848⟩,⟨Z706,(R u34 (R u1 Z1663 1) 34),(R Z2778 u62 62),(R Z3959 u124 124)⟩,⟨(R u82 Z912 82),(R u98 Z1937 98),Z3335,(R Z4063 u124 124)⟩⟩,⟨⟨Z288,(R u56 Z1189 56),Z2228,Z3683⟩,⟨Z557,Z1400,(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨Z752,Z1754,(R u61 Z2930 61),Z3981⟩,⟨Z961,(R u56 (R u39 Z2017 39) 56),Z3437,Z4091⟩⟩,⟨⟨Z362,Z1236,Z2276,Z3758⟩,⟨Z619,(R u61 Z1466 61),(R (R Z2641 u119 119) u123 123),(R Z3916 u124 124)⟩,⟨Z784,(R u98 Z1826 98),(R u126 Z2997 126),Z4020⟩,⟨(R u82 Z1009 82),Z2096,Z3500,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4159,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R u18 Z1089 18),(R u98 Z2152 98),Z3579⟩,⟨(R u1 Z424 1),(R u82 Z1316 82),Z2333,Z3813⟩,⟨Z677,(R u126 Z1533 126),(R u61 Z2718 61),Z3944⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z1901 u69 69) u97 97) u103 103),(R u128 (R u126 Z3218 126) 128),Z4047⟩⟩,⟨⟨Z185,(R (R Z1155 u31 31) u55 55),(R (R Z2196 u47 47) u59 59),Z3635⟩,⟨Z524,Z1375,(R (R Z2459 u47 47) u64 64),Z3860⟩,⟨Z721,(R u34 Z1723 34),(R Z2802 u120 120),Z3965⟩,⟨Z922,(R u98 Z1944 98),Z3352,(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨(R u39 Z309 39),Z1196,Z2233,Z3704⟩,⟨Z573,Z1407,(R u98 (R u82 Z2577 82) 98),Z3900⟩,⟨(R Z772 u111 111),(R u67 Z1781 67),Z2947,Z3989⟩,⟨(R u18 Z971 18),(R u56 Z2025 56),Z3460,Z4114⟩⟩,⟨⟨Z381,Z1260,(R u61 Z2286 61),Z3762⟩,⟨Z628,Z1479,(R (R Z2646 u119 119) u123 123),Z3922⟩,⟨Z789,(R u98 Z1836 98),Z3091,Z4026⟩,⟨Z1023,(R (R Z2114 u73 73) u97 97),Z3521,(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u82 Z1107 82),(R u98 Z2160 98),Z3596⟩,⟨(R Z483 u2 2),(R u82 Z1325 82),(R Z2354 u62 62),Z3826⟩,⟨Z692,(R u126 Z1545 126),Z2736,Z3950⟩,⟨(R u18 Z890 18),(R u34 Z1912 34),Z3317,Z4054⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1177 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3644⟩,⟨(R u67 Z543 67),(R (R Z1390 u95 95) u123 123),Z2511,Z3864⟩,⟨Z725,(R u98 Z1737 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3971⟩,⟨(R Z941 u3 3),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3395,(R Z4074 u96 96)⟩⟩,⟨⟨(R u39 Z316 39),(R u56 Z1202 56),Z2242,Z3719⟩,⟨Z609,Z1428,Z2594,Z3904⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1800 34),(R (R Z2960 u123 123) u125 125),Z4002⟩,⟨(R u18 Z983 18),(R (R (R Z2058 u103 103) u112 112) u120 120),Z3467,Z4118⟩⟩,⟨⟨Z400,Z1274,(R Z2298 u47 47),Z3769⟩,⟨Z633,(R (R Z1496 u95 95) u125 125),(R u56 Z2654 56),Z3926⟩,⟨Z793,(R u98 Z1841 98),(R (R Z3096 u59 59) u64 64),Z4031⟩,⟨Z1053,(R u34 Z2119 34),Z3539,(R (R Z4139 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R u82 Z1115 82),Z2170,Z3615⟩,⟨Z504,(R u82 Z1334 82),Z2364,Z3831⟩,⟨Z702,(R (R Z1628 u31 31) u64 64),(R (R Z2750 u119 119) u125 125),Z3954⟩,⟨(R u82 Z906 82),(R u34 Z1924 34),Z3325,Z4058⟩⟩,⟨⟨Z256,Z1182,(R (R Z2222 u111 111) u123 123),Z3668⟩,⟨(R u67 Z547 67),Z1394,(R (R Z2537 u81 81) u97 97),Z3869⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u61 Z2917 61),Z3975⟩,⟨(R u67 Z951 67),Z2011,Z3418,Z4083⟩⟩,⟨⟨Z334,(R (R Z1232 u96 96) u120 120),(R (R Z2270 u112 112) u124 124),Z3726⟩,⟨Z615,(R u61 Z1454 61),(R (R Z2619 u55 55) u59 59),Z3911⟩,⟨Z780,(R u34 Z1811 34),Z2968,(R Z4013 u124 124)⟩,⟨(R u82 Z998 82),Z2077,Z3493,(R Z4124 u112 112)⟩⟩,⟨⟨Z404,Z1288,Z2320,Z3784⟩,⟨Z648,Z1500,Z2683,Z3932⟩,⟨Z797,(R u39 Z1855 39),(R u63 (R u61 Z3138 61) 63),Z4036⟩,⟨(R (R Z1072 u69 69) u81 81),(R u34 Z2131 34),Z3553,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4153,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R u18 Z1081 18),(R u98 Z2145 98),Z3575⟩,⟨(R u1 Z417 1),(R u18 Z1303 18),Z2329,Z3794⟩,⟨(R (R Z669 u69 69) u73 73),Z1514,(R u61 Z2708 61),(R Z3938 u124 124)⟩,⟨(R (R Z826 u96 96) u112 112),Z1877,(R u128 (R u126 Z3215 126) 128),Z4043⟩⟩,⟨⟨(R u67 Z176 67),(R (R Z1151 u31 31) u55 55),(R (R Z2191 u47 47) u59 59),Z3620⟩,⟨Z518,(R (R Z1367 u31 31) u59 59),Z2453,Z3849⟩,⟨Z715,(R u34 (R u1 Z1666 1) 34),(R u126 Z2787 126),Z3961⟩,⟨(R u82 Z914 82),(R u98 Z1938 98),Z3337,(R Z4065 u96 96)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1190,Z2229,Z3684⟩,⟨(R u67 Z558 67),Z1401,(R u34 (R u18 Z2557 18) 34),Z3895⟩,⟨Z755,(R u39 Z1763 39),(R u61 Z2931 61),Z3983⟩,⟨(R u67 Z962 67),(R u56 (R u39 Z2019 39) 56),Z3439,Z4093⟩⟩,⟨⟨Z377,Z1247,(R u61 Z2282 61),Z3759⟩,⟨Z620,(R u61 Z1467 61),(R (R Z2642 u119 119) u123 123),Z3918⟩,⟨Z785,(R u98 Z1827 98),(R u126 Z2998 126),Z4023⟩,⟨(R u82 Z1010 82),Z2102,Z3505,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z4160 u124 124),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R u18 Z1094 18),(R u98 Z2154 98),Z3589⟩,⟨(R u1 Z426 1),(R u82 Z1319 82),Z2338,Z3816⟩,⟨Z679,Z1534,(R u61 Z2720 61),Z3945⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,(R u128 (R u126 Z3219 126) 128),(R Z4048 u124 124)⟩⟩,⟨⟨(R u1 Z200 1),Z1156,Z2198,Z3639⟩,⟨Z525,Z1381,(R (R Z2460 u47 47) u64 64),Z3861⟩,⟨Z722,(R u34 (R Z1729 u2 2) 34),(R u56 Z2872 56),(R Z3966 u96 96)⟩,⟨Z935,(R u98 Z1948 98),Z3357,(R Z4071 u96 96)⟩⟩,⟨⟨(R u39 Z310 39),(R u56 Z1197 56),Z2235,Z3706⟩,⟨Z588,Z1412,(R u98 (R u82 Z2583 82) 98),Z3901⟩,⟨(R (R Z773 u95 95) u111 111),(R u67 Z1782 67),Z2948,Z3995⟩,⟨(R u18 Z972 18),(R u56 Z2028 56),Z3463,(R Z4115 u112 112)⟩⟩,⟨⟨Z389,Z1262,(R u61 Z2293 61),Z3763⟩,⟨Z630,Z1481,Z2647,Z3923⟩,⟨Z790,(R u98 Z1837 98),(R (R Z3092 u59 59) u64 64),Z4027⟩,⟨Z1025,(R (R Z2115 u73 73) u97 97),Z3524,(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u82 Z1108 82),(R u98 Z2161 98),Z3602⟩,⟨(R Z484 u2 2),(R u82 Z1328 82),(R u126 Z2361 126),Z3828⟩,⟨Z698,(R u126 Z1546 126),Z2745,Z3951⟩,⟨(R u18 Z891 18),(R u34 Z1916 34),Z3318,Z4055⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1179 u95 95) u119 119),(R Z2218 u111 111),Z3649⟩,⟨Z544,(R Z1391 u123 123),Z2512,Z3865⟩,⟨Z729,(R u98 Z1739 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z3972 u112 112)⟩,⟨Z948,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3397,(R Z4076 u96 96)⟩⟩,⟨⟨(R u39 Z320 39),Z1211,Z2247,Z3721⟩,⟨Z610,(R (R Z1442 u96 96) u124 124),Z2604,Z3907⟩,⟨Z777,(R u34 Z1801 34),(R (R Z2961 u123 123) u125 125),Z4005⟩,⟨(R u18 Z985 18),Z2064,Z3488,Z4119⟩⟩,⟨⟨Z401,(R (R Z1282 u73 73) u81 81),Z2307,Z3771⟩,⟨Z634,(R (R Z1497 u95 95) u125 125),(R u56 Z2664 56),Z3929⟩,⟨Z794,Z1850,(R u63 (R u61 Z3135 61) 63),(R Z4032 u124 124)⟩,⟨Z1058,(R u34 Z2122 34),Z3540,Z4141⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u82 Z1121 82),Z2172,Z3616⟩,⟨(R (R Z510 u66 66) u73 73),Z1341,(R u126 Z2365 126),Z3832⟩,⟨Z703,(R (R Z1629 u31 31) u64 64),(R (R Z2752 u119 119) u125 125),Z3955⟩,⟨(R u82 Z907 82),Z1929,Z3327,Z4059⟩⟩,⟨⟨Z262,Z1184,Z2223,Z3670⟩,⟨Z548,Z1395,(R (R Z2538 u81 81) u97 97),Z3870⟩,⟨(R (R Z749 u31 31) u47 47),Z1746,(R u61 Z2918 61),Z3976⟩,⟨Z952,(R u39 Z2013 39),Z3420,(R Z4085 u112 112)⟩⟩,⟨⟨(R u67 Z343 67),(R (R Z1233 u96 96) u120 120),(R (R Z2272 u112 112) u124 124),Z3741⟩,⟨Z616,(R u61 Z1456 61),(R (R Z2620 u55 55) u59 59),Z3912⟩,⟨Z781,(R u34 Z1812 34),Z2969,Z4017⟩,⟨(R u82 Z1000 82),Z2089,Z3495,Z4125⟩⟩,⟨⟨Z405,(R u18 Z1290 18),(R (R Z2323 u111 111) u125 125),Z3787⟩,⟨Z654,Z1501,(R (R Z2694 u120 120) u124 124),Z3933⟩,⟨Z804,(R u39 Z1856 39),(R u63 (R u61 Z3139 61) 63),Z4039⟩,⟨(R (R Z1074 u69 69) u81 81),(R u34 Z2134 34),Z3559,Z4147⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
