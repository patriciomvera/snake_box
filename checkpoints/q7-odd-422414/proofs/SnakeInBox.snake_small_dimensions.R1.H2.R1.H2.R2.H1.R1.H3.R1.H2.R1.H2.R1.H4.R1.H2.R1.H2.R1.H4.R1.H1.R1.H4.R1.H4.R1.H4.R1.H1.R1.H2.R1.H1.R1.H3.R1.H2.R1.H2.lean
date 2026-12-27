import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2569788 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 15435874371) (lf 155659) (lf 155659)) (lf 1384611) (lf 6241755211) (lf 14020088509751603462204)) (node (lf 122891) (lf 12684992653) (lf 1540278906820018198) (lf 3178821)) (node (lf 100615985504407) (lf 12416639143) (lf 106994141370980030466244642) (lf 3162491)) (node (lf 846764701413179532) (lf 1532087) (lf 1974385) (lf 128653464518686))) (node (node (node (lf 2617368583) (lf 15369764960) (lf 2617368583) (lf 2617368583)) (lf 88859811120682653817520134) (lf 183623408467982) (lf 3490065)) (node (lf 114908697059469) (lf 7583834161) (lf 66526963769429) (lf 3277139)) (node (lf 84122774184073) (lf 66524816023577) (lf 1612345848116068390) (lf 123154966773776)) (node (lf 18144022470673) (lf 811075) (lf 63228563054643) (lf 15436374118))) (node (node (node (lf 110511187370119) (lf 128658296356966) (lf 110511187370119) (lf 110511187370119)) (lf 11879653543) (lf 1080987069898653896) (lf 3227941)) (node (lf 3422773267) (lf 133603213615283) (lf 123709622493337) (lf 3162467)) (node (lf 32437673615379) (lf 4094124075) (lf 136905372803303) (lf 15369175064)) (node (lf 53328528744465) (lf 118210990497927) (lf 136905641320661) (lf 126456051843126))) (node (node (lf 11476885643) (lf 1053936882281627786) (lf 6241820755) (lf 3309875)) (node (lf 17044108140563) (lf 12416622771) (lf 68725987057749) (lf 3441009)) (node (lf 12550627467) (lf 68723839311925) (lf 130307900137643) (lf 128653330300956)) (node (lf 123708011454621) (lf 15638012103) (lf 136905574121656) (lf 136351925076026)))) (node (node (node (node (lf 1138823) (lf 16643981379) (lf 1138823) (lf 1138823)) (lf 1482921) (lf 5436448781) (lf 3227907)) (node (lf 253967) (lf 3288653839) (lf 972895731106496662) (lf 3342661)) (node (lf 118208171532435) (lf 35737953558581) (lf 827491) (lf 3375485)) (node (lf 17044242358287) (lf 1581121) (lf 1657386792259289136) (lf 10604216350))) (node (node (node (lf 13355786375) (lf 133055940280416) (lf 13355786375) (lf 13355786375)) (lf 819747502366670982) (lf 6510223433) (lf 3162395)) (node (lf 114910844690577) (lf 132504104607917) (lf 66526963769369) (lf 3424599)) (node (lf 119307280490633) (lf 136901614297257) (lf 127558852821158) (lf 131951059927056)) (node (lf 35736342749209) (lf 1679561) (lf 133605898215603) (lf 16107462768))) (node (node (node (lf 1812062219) (lf 15436054630) (lf 1812062219) (lf 1812062219)) (lf 12416589993) (lf 12470512450370236071954) (lf 3162407)) (node (lf 10403111059) (lf 6863008549520194945170) (lf 136904298930329) (lf 3359079)) (node (lf 87421711769739) (lf 3959775259) (lf 136904835915945) (lf 133051108442136)) (node (lf 88521357631633) (lf 126457260597382) (lf 1117027414004498644) (lf 136351656640566))) (node (node (lf 86321394720907) (lf 3020251149) (lf 5973385237) (lf 3506487)) (node (lf 30238247673863) (lf 12416622741) (lf 68725987057693) (lf 3539313)) (node (lf 51131384569877) (lf 95509714816837451367415836) (lf 129758144315562) (lf 10469998620)) (node (lf 123708011454609) (lf 15638143177) (lf 1024107) (lf 123158187999296)))) (node (node (node (node (lf 1335435) (lf 15369683030) (lf 1335435) (lf 1335435)) (lf 1876149) (lf 13758980237) (lf 3350935)) (node (lf 86871083442310) (lf 166029074677774) (lf 1777753) (lf 3293515)) (node (lf 7896026205551489900690) (lf 35737953558553) (lf 1876195) (lf 83572547584016)) (node (lf 1288047087694561294) (lf 1441187618913386528) (lf 132506990543024) (lf 12483584058))) (node (node (node (lf 11208417415) (lf 15436914790) (lf 11208417415) (lf 11208417415)) (lf 3825541159) (lf 62128917192721) (lf 3359007)) (node (lf 7674638256168252850312) (lf 132504104607889) (lf 119311441764505) (lf 3293529)) (node (lf 7969822190145161576596) (lf 136901614280857) (lf 66528037642343) (lf 85772107743256)) (node (lf 53330676293663) (lf 1876173) (lf 1099011914909499570) (lf 1335420))) (node (node (node (lf 5033385995) (lf 15704490090) (lf 5033385995) (lf 5033385995)) (lf 8560118009301034123400) (lf 14295916691) (lf 3326251)) (node (lf 14161240211) (lf 3825639475) (lf 9150562459341049888920) (lf 3539303)) (node (lf 10537361547) (lf 12550824091) (lf 136904835670185) (lf 10940022812)) (node (lf 106113677910161) (lf 4899528713) (lf 66528305946681) (lf 117660227125306))) (node (node (lf 112711552868493) (lf 4094009357) (lf 14295916693) (lf 3350935)) (node (lf 47832446984211) (lf 1499191) (lf 1585320401323032608) (lf 3342709)) (node (lf 86322065875085) (lf 103916399665309) (lf 68727060930605) (lf 102265185058846)) (node (lf 811043) (lf 1663051) (lf 876603) (lf 128655746220096)))) (node (node (node (node (lf 1006706695) (lf 133055269191766) (lf 1006706695) (lf 1006706695)) (lf 6912548903) (lf 1062963875027697804) (lf 3547567)) (node (lf 82209907429036952849072140) (lf 7583703085) (lf 66526963769431) (lf 3457359)) (node (lf 48930482233367) (lf 66524279136281) (lf 1892455) (lf 102264245534736)) (node (lf 10671579279) (lf 869298094524989600) (lf 7852679219) (lf 14362001443))) (node (node (node (lf 9740205152083120300038) (lf 16241279077) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3288670217) (lf 132506252353737) (lf 3490079)) (node (lf 3422724115) (lf 32439284441139) (lf 136903762043081) (lf 3473761)) (node (lf 1269787) (lf 7084382990303170461848) (lf 66528037642281) (lf 105563317338136)) (node (lf 35736342732817) (lf 6912811079) (lf 68727597867061) (lf 117659958689846))) (node (node (node (lf 13624254603) (lf 136355683172466) (lf 13624254603) (lf 13624254603)) (lf 129205167038635) (lf 16309182611) (lf 3506479)) (node (lf 99516339658901) (lf 3825639445) (lf 1720474) (lf 3342697)) (node (lf 102815008776331) (lf 35738222026781) (lf 7315742795) (lf 117658213859356)) (node (lf 106113677893785) (lf 5973286921) (lf 1693419988130136120) (lf 126456320278586))) (node (node (lf 2080514063) (lf 15906218155) (lf 1761367) (lf 3473729)) (node (lf 47832446984199) (lf 1396146124410372118) (lf 15101264032) (lf 3449251)) (node (lf 6936696433977169445004) (lf 864795044787683500) (lf 130307900154029) (lf 123155906297886)) (node (lf 1859747) (lf 15772246155) (lf 8389501021) (lf 12885917760))))) (node (node (node (node (node (lf 548875) (lf 15704342595) (lf 548875) (lf 548875)) (lf 1417379) (lf 7315497035) (lf 3162371)) (node (lf 2080497671) (lf 15906349229) (lf 119311441748167) (lf 3195205)) (node (lf 118208171548823) (lf 12416639127) (lf 133606435250403) (lf 3187075)) (node (lf 1302559) (lf 1532063) (lf 1657386792527921232) (lf 131951999451166))) (node (node (node (lf 2617434119) (lf 126458870415456) (lf 2617434119) (lf 2617434119)) (lf 127005875314855) (lf 1712209) (lf 3522833)) (node (lf 114910844559503) (lf 7583703057) (lf 53332287332377) (lf 3293523)) (node (lf 101715094462613) (lf 94300641405253634983526424) (lf 1612345298024710182) (lf 15369109520)) (node (lf 35736342749213) (lf 696393) (lf 134706483716307) (lf 15704342563))) (node (node (node (lf 92919001391241) (lf 131956831289446) (lf 92919001391241) (lf 92919001391241)) (lf 12416524455) (lf 1080978823225868432) (lf 3260709)) (node (lf 5570256915) (lf 133603213631667) (lf 136903762026649) (lf 3260771)) (node (lf 32437673615371) (lf 4094124059) (lf 132506789404873) (lf 126454038577176)) (node (lf 53330676293657) (lf 127007083520135) (lf 136905641320629) (lf 128655075131446))) (node (node (lf 13624369291) (lf 1417261) (lf 7852433491) (lf 3359031)) (node (lf 30238247673875) (lf 12685058227) (lf 53332555767837) (lf 3457393)) (node (lf 6862900449933387776138) (lf 35738221912093) (lf 129207851638955) (lf 131951865233436)) (node (lf 106113677861009) (lf 14564335817) (lf 136905573990584) (lf 12483264570)))) (node (node (node (node (lf 1204359) (lf 1015875) (lf 1204359) (lf 1204359)) (lf 1876137) (lf 7315628109) (lf 3285391)) (node (lf 87420906365067) (lf 166029477363750) (lf 118761685926038) (lf 3211591)) (node (lf 118208171532423) (lf 31339772813337) (lf 860261) (lf 3391869)) (node (lf 10551681742394114621454) (lf 35738222010417) (lf 132507057856689) (lf 12214255651))) (node (node (node (lf 10134610055) (lf 136354475212896) (lf 10134610055) (lf 10134610055)) (lf 1035927981128999074) (lf 7584096337) (lf 3244315)) (node (lf 6493974569610265067656) (lf 132503030833297) (lf 103972048137830297449857048) (lf 3473751)) (node (lf 119309428007061) (lf 136901614297241) (lf 127558852591782) (lf 133050571571216)) (node (lf 53328528793625) (lf 1745097) (lf 134156727894226) (lf 16241279011))) (node (node (node (lf 2885804043) (lf 131957099724906) (lf 2885804043) (lf 2885804043)) (lf 15637815465) (lf 14430150867) (lf 3162411)) (node (lf 12013723795) (lf 8929061900174174208146) (lf 136903761928345) (lf 3424615)) (node (lf 10671595675) (lf 12685107371) (lf 136905372803273) (lf 136349643374616)) (node (lf 123705863954589) (lf 1646665) (lf 1103514964915290292) (lf 12214829110))) (node (node (lf 112711552835723) (lf 7315234859) (lf 7852499029) (lf 3522871)) (node (lf 47832447000599) (lf 16443187381) (lf 1843297) (lf 3178869)) (node (lf 85837127663781805736280084) (lf 106115557187765) (lf 129207784521898) (lf 10603487262)) (node (lf 319523) (lf 14564270217) (lf 1024059) (lf 12885729344)))) (node (node (node (node (lf 1335443) (lf 126458199326806) (lf 1335443) (lf 1335443)) (lf 1026919682631073954) (lf 15906513101) (lf 3449251)) (node (lf 1187857) (lf 1450033) (lf 53332287348821) (lf 3342667)) (node (lf 7896026205551489900678) (lf 66524816023607) (lf 1908965) (lf 85771570872336)) (node (lf 1288046537603203086) (lf 1441187618644951072) (lf 132506722107568) (lf 12885426211))) (node (node (node (lf 13355901063) (lf 15704342629) (lf 13355901063) (lf 13355901063)) (lf 2751782921) (lf 132506252353741) (lf 3408159)) (node (lf 7674638256168252833928) (lf 864788446778294416) (lf 123709622509769) (lf 3318163)) (node (lf 7969822186296669536392) (lf 106115288604825) (lf 62129454243881) (lf 86871619387416)) (node (lf 18143888220177) (lf 125358554317000) (lf 133605831098546) (lf 102266795671606))) (node (node (node (lf 5033517067) (lf 133057014022256) (lf 5033517067) (lf 5033517067)) (lf 1400875) (lf 16309215443) (lf 3359023)) (node (lf 14161436819) (lf 4094074931) (lf 9150593986187708924056) (lf 3178857)) (node (lf 12550643867) (lf 12550758555) (lf 8855486620552901755048) (lf 100066027552796)) (node (lf 123705863954577) (lf 5973352521) (lf 66527500640313) (lf 123157785346106))) (node (node (lf 112711552966797) (lf 11879686315) (lf 16443449557) (lf 3375425)) (node (lf 30238650327047) (lf 1396146674501828646) (lf 1585320401054597152) (lf 3252619)) (node (lf 103914386186389) (lf 103916399599773) (lf 110016824868412175078228012) (lf 105563719991326)) (node (lf 1368227) (lf 12175328511995280900106) (lf 1702428836518248506) (lf 131954281152576)))) (node (node (node (node (lf 1543577607) (lf 136353804124246) (lf 1543577607) (lf 1543577607)) (lf 56628540153895) (lf 183623811153990) (lf 3211529)) (node (lf 82209907429036952849072136) (lf 4362477609) (lf 53332287348761) (lf 3490127)) (node (lf 48929945346057) (lf 35737953542169) (lf 57731273252903) (lf 105562780467216)) (node (lf 720663361889681550) (lf 581699) (lf 64329148424243) (lf 14362632278))) (node (node (node (lf 9740205152083657170950) (lf 16242221170) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7046832169) (lf 123709085524113) (lf 3522847)) (node (lf 1812127763) (lf 63225610018867) (lf 119311441666201) (lf 3490145)) (node (lf 17044376608787) (lf 9150449853405433594024) (lf 108807456308923179341512744) (lf 10201096216)) (node (lf 53328528777233) (lf 6912925767) (lf 66528305913909) (lf 123157516910646))) (node (node (node (lf 10403045515) (lf 16241361010) (lf 10403045515) (lf 10403045515)) (lf 129204227498123) (lf 1089988771796639890) (lf 3522863)) (node (lf 117108525703317) (lf 7852204085) (lf 1654938) (lf 3244397)) (node (lf 10671579275) (lf 68723839311931) (lf 7315742763) (lf 123155772080156)) (node (lf 123705863938201) (lf 7047028745) (lf 1693419987324829752) (lf 128655343566906))) (node (node (lf 2080514063) (lf 12685025453) (lf 1540279456911474758) (lf 3506497)) (node (lf 87421443301523) (lf 12416639155) (lf 15101198496) (lf 3473785)) (node (lf 720662262378037388) (lf 1581243) (lf 132507057627309) (lf 10604027934)) (node (lf 368681) (lf 128656552321162) (lf 8389500989) (lf 14362001475))))) (node (node (node (node (node (lf 548883) (lf 16107044931) (lf 548883) (lf 548883)) (lf 1482915) (lf 6241787981) (lf 3187075)) (node (lf 2080497671) (lf 15906218125) (lf 118211661586583) (lf 3227973)) (node (lf 100615582834823) (lf 828762948696850582) (lf 1053968771944571042) (lf 3219847)) (node (lf 18144022454287) (lf 1499295) (lf 1657386792527921200) (lf 133051511095326))) (node (node (node (lf 10134560903) (lf 128657893703776) (lf 10134560903) (lf 10134560903)) (lf 127004935774343) (lf 6510223437) (lf 3424537)) (node (lf 97316510998665) (lf 62126769446929) (lf 66526963769417) (lf 3342675)) (node (lf 119309428007063) (lf 136901614297269) (lf 128108608643271) (lf 126453501706256)) (node (lf 53328528793629) (lf 696397) (lf 134706483716275) (lf 15704809578))) (node (node (node (lf 110511187435657) (lf 133056342933606) (lf 110511187435657) (lf 110511187435657)) (lf 11342766217) (lf 1728595) (lf 3309861)) (node (lf 5570453523) (lf 133602945163411) (lf 136904298930377) (lf 3309923)) (node (lf 10404224881745549475850) (lf 3959840811) (lf 132506789404841) (lf 128653061865496)) (node (lf 53330676293649) (lf 127008023044231) (lf 134706483601589) (lf 131953610063926))) (node (node (lf 13624500363) (lf 3288703019) (lf 6241853525) (lf 3424567)) (node (lf 30238650343447) (lf 16443154611) (lf 68725987057741) (lf 3482023)) (node (lf 1286173) (lf 68723839311917) (lf 129758144512202) (lf 133051376877596)) (node (lf 123705863905425) (lf 15638077641) (lf 136904768684216) (lf 12885450816)))) (node (node (node (node (lf 1335431) (lf 123159664394326) (lf 1335431) (lf 1335431)) (lf 1482925) (lf 14027432139) (lf 3293443)) (node (lf 87420906365063) (lf 166029477363726) (lf 118761685827734) (lf 3162443)) (node (lf 118209782145159) (lf 66524279136309) (lf 893029) (lf 3416479)) (node (lf 1288047087694594070) (lf 1441187618913452080) (lf 132506990739664) (lf 12215148598))) (node (node (node (lf 11208351879) (lf 15033401440) (lf 11208351879) (lf 11208351879)) (lf 1384489) (lf 6510223377) (lf 3326235)) (node (lf 7674566190327676371080) (lf 106114751733905) (lf 123709622509781) (lf 3490135)) (node (lf 6789122479188201341064) (lf 106115288703129) (lf 127008761233574) (lf 136349106503696)) (node (lf 35736342749201) (lf 1876169) (lf 134156727894194) (lf 16241680498))) (node (node (node (lf 5033287691) (lf 133056611369066) (lf 5033287691) (lf 5033287691)) (lf 15637881001) (lf 133605092925651) (lf 3244331)) (node (lf 14161207443) (lf 8929061901273685835922) (lf 9150593986187843240136) (lf 3457383)) (node (lf 10537361555) (lf 12685107355) (lf 136905372803241) (lf 10201563160)) (node (lf 88521357598865) (lf 5436416071) (lf 1117027413064843444) (lf 105565599039546))) (node (node (lf 95118293082253) (lf 4094042157) (lf 14564368595) (lf 3211577)) (node (lf 30238650327059) (lf 16443220149) (lf 1585320401323098192) (lf 3277173)) (node (lf 85837127663781805736280076) (lf 106115557187757) (lf 1941613) (lf 10940039198)) (node (lf 352291) (lf 15638012041) (lf 942187) (lf 15369502784)))) (node (node (node (node (lf 89070240874630) (lf 128657222615126) (lf 89070240874630) (lf 89070240874630)) (lf 1368103) (lf 14027432077) (lf 3482023)) (node (lf 44532435656719) (lf 4362477613) (lf 66526426882133) (lf 3359055)) (node (lf 7896026205551422750854) (lf 31339772715033) (lf 1941733) (lf 86871082516496)) (node (lf 88521357615247) (lf 12953526449) (lf 1085497268139327664) (lf 12886237248))) (node (node (node (lf 13356032135) (lf 15705350250) (lf 13356032135) (lf 13356032135)) (lf 7046766631) (lf 123709085556881) (lf 3440927)) (node (lf 1204243) (lf 1080969475564863656) (lf 136904298930391) (lf 3375457)) (node (lf 7969822190145161576584) (lf 136902151184537) (lf 66527500755017) (lf 100065759117336)) (node (lf 35736342732825) (lf 1630279) (lf 2007157) (lf 105565330604086))) (node (node (node (lf 9597722763) (lf 136355548954736) (lf 9597722763) (lf 9597722763)) (lf 3020251147) (lf 14430134419) (lf 3440943)) (node (lf 7748434236364146507923) (lf 7852171315) (lf 14161633435) (lf 3211625)) (node (lf 102815008776339) (lf 846779546229620890) (lf 9150666052578913616040) (lf 102265050841116)) (node (lf 123708011454623) (lf 7047094345) (lf 1693419988130267224) (lf 12483076154))) (node (node (lf 918828892453707914) (lf 12684992683) (lf 14564368533) (lf 3408193)) (node (lf 47830836371463) (lf 1396146674501828630) (lf 15101264080) (lf 3375481)) (node (lf 103914386186381) (lf 106115557138589) (lf 132507057873101) (lf 10603749406)) (node (lf 1400995) (lf 15772262603) (lf 8389566557) (lf 133053792796736)))) (node (node (node (node (lf 2617319431) (lf 14362312790) (lf 2617319431) (lf 2617319431)) (lf 6912663591) (lf 183623811153934) (lf 3326217)) (node (lf 79724190736521) (lf 7583703081) (lf 66526426882121) (lf 3539279)) (node (lf 84628054252200188107210772) (lf 66524816023605) (lf 1612345848116297798) (lf 9664225296)) (node (lf 1318945) (lf 614467) (lf 7718330419) (lf 15033172003))) (node (node (node (lf 84122371432583) (lf 1015909) (lf 84122371432583) (lf 84122371432583)) (lf 3825541129) (lf 132505178546321) (lf 3178789)) (node (lf 3422740499) (lf 92487031319405306755432466) (lf 136903762043033) (lf 3514795)) (node (lf 17044376608779) (lf 1531963) (lf 108807751456828358694338600) (lf 117657945423896)) (node (lf 53330676293661) (lf 98531217821732469624815622) (lf 112434528969722038816768052) (lf 12214640694))) (node (node (node (lf 11476787339) (lf 16644014200) (lf 11476787339) (lf 11476787339)) (lf 129205167022219) (lf 1744981) (lf 3162419)) (node (lf 954862087519248530) (lf 4094074901) (lf 14094516378) (lf 3285391)) (node (lf 12550660251) (lf 68723570860061) (lf 7181262891) (lf 15369207836)) (node (lf 106113677893777) (lf 14027399367) (lf 136904835801273) (lf 131953878499386))) (node (node (lf 139279) (lf 11879686285) (lf 1540279456911474710) (lf 3522881)) (node (lf 118207768879251) (lf 101717107957927) (lf 123709555343520) (lf 3506553)) (node (lf 846764701413228692) (lf 1581239) (lf 1067481769849749676) (lf 15369224222)) (node (lf 827437) (lf 1679437) (lf 8389369917) (lf 15033172035))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279043) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417385) (lf 7315529805) (lf 3195139)) (node (lf 122887) (lf 8707709976289488486540) (lf 118761685926086) (lf 3293509)) (node (lf 118207768879239) (lf 1515577) (lf 1089997568963535010) (lf 3342715)) (node (lf 18144022421519) (lf 105565600006302) (lf 1657386792527724592) (lf 136350046027806))) (node (node (node (lf 11208302727) (lf 131956428636256) (lf 11208302727) (lf 11208302727)) (lf 127005875298439) (lf 7583965261) (lf 3522841)) (node (lf 114910844559501) (lf 106114751766673) (lf 53332287234073) (lf 3359063)) (node (lf 101715094446217) (lf 106115288719513) (lf 127558852821190) (lf 128652524994576)) (node (lf 18144022437905) (lf 11953940565911115726914) (lf 134706483585203) (lf 16107044899))) (node (node (node (lf 1812045835) (lf 136354877866086) (lf 1812045835) (lf 1812045835)) (lf 15637749927) (lf 47834460741651) (lf 3326245)) (node (lf 10403094675) (lf 133603213598867) (lf 123709622395033) (lf 3342691)) (node (lf 87421711769747) (lf 3959840795) (lf 136904835915977) (lf 131951596797976)) (node (lf 88521357631641) (lf 117661167575174) (lf 136905641074869) (lf 133053121708086))) (node (node (lf 1155085) (lf 4094009387) (lf 7852466261) (lf 3473719)) (node (lf 47830836387863) (lf 12685090997) (lf 53332555702301) (lf 3506545)) (node (lf 33537051025429) (lf 68723839311901) (lf 129758144512170) (lf 136349911810076)) (node (lf 123708011454617) (lf 14027399305) (lf 1024115) (lf 117660629778496)))) (node (node (node (node (lf 1204363) (lf 14362124374) (lf 1204363) (lf 1204363)) (lf 1876141) (lf 15906480331) (lf 3326211)) (node (lf 86871083442314) (lf 166029477330958) (lf 118211594469526) (lf 3244363)) (node (lf 6715326495144419672198) (lf 35737953558569) (lf 958565) (lf 3383707)) (node (lf 1288047087694594062) (lf 1441187618913452064) (lf 132506990739632) (lf 12482723875))) (node (node (node (lf 13355835527) (lf 15435874405) (lf 13355835527) (lf 13355835527)) (lf 3288670247) (lf 7583965201) (lf 3391773)) (node (lf 7674638247921714299016) (lf 132503030800529) (lf 136903762043093) (lf 3539287)) (node (lf 7969714099905612644488) (lf 136902151184565) (lf 1908841) (lf 9664692240)) (node (lf 53328528793617) (lf 1745101) (lf 134156727763122) (lf 1015843))) (node (node (node (lf 2885902347) (lf 136355146301546) (lf 2885902347) (lf 2885902347)) (lf 15637749897) (lf 16309199059) (lf 3309867)) (node (lf 12013756563) (lf 1482805) (lf 8265118743802991411352) (lf 3506535)) (node (lf 102814874558603) (lf 12550824107) (lf 132506789159081) (lf 86871887822876)) (node (lf 123705863954585) (lf 7047028807) (lf 2039929) (lf 12482797626))) (node (node (lf 112710479126669) (lf 3288702989) (lf 16443416787) (lf 3277117)) (node (lf 47830836371475) (lf 9002857885867424759956) (lf 1585320401323098144) (lf 3309941)) (node (lf 88521223397525) (lf 106115557187741) (lf 68727060930637) (lf 100066161770526)) (node (lf 417827) (lf 8560262142083443769480) (lf 942139) (lf 126456722931776)))) (node (node (node (node (lf 1105927) (lf 131955757547606) (lf 1105927) (lf 1105927)) (lf 3691323431) (lf 15906480269) (lf 3514795)) (node (lf 82208726765350394861289480) (lf 3288702993) (lf 53332287348809) (lf 3440975)) (node (lf 1253401) (lf 66524279136297) (lf 2007269) (lf 100065222246416)) (node (lf 10671579287) (lf 12953460897) (lf 1990771) (lf 548899))) (node (node (node (lf 7305658333200028598407) (lf 16107044965) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3825606697) (lf 132505178579089) (lf 3473695)) (node (lf 1812111379) (lf 1466419) (lf 123709622509721) (lf 3440993)) (node (lf 7969822190145161560200) (lf 136901614182553) (lf 66527500754985) (lf 102264782405656)) (node (lf 53328528777241) (lf 5839069255) (lf 68727597867123) (lf 12214362166))) (node (node (node (lf 11476770955) (lf 16107143280) (lf 11476770955) (lf 11476770955)) (lf 90068884532266470469812234) (lf 133605092909203) (lf 3457327)) (node (lf 86321931657363) (lf 4094107701) (lf 1720522) (lf 3309929)) (node (lf 10671579283) (lf 1548349) (lf 1925227) (lf 105563585773596)) (node (lf 88521223381137) (lf 7047159881) (lf 1693419988130267192) (lf 15369453626))) (node (node (lf 1171471) (lf 11611234445) (lf 1098997070630109332) (lf 3440961)) (node (lf 47832447049751) (lf 1396146674501730326) (lf 123709555343520) (lf 3424633)) (node (lf 103914386137229) (lf 106115557073053) (lf 132507057873069) (lf 117658348077086)) (node (lf 1466531) (lf 13758980235) (lf 8389566525) (lf 136352327729216)))) (node (node (node (node (lf 1543626759) (lf 15033213024) (lf 1543626759) (lf 1543626759)) (lf 56628540137479) (lf 183623811121166) (lf 3457297)) (node (lf 97316511015053) (lf 4362477585) (lf 66526426882073) (lf 3162451)) (node (lf 84628054252200188107210760) (lf 66524816023593) (lf 1612345848116297766) (lf 117657408552976)) (node (lf 18144022470681) (lf 680003) (lf 7718199347) (lf 15033720928))) (node (node (node (lf 92919001325703) (lf 1876092) (lf 92919001325703) (lf 92919001325703)) (lf 7046897705) (lf 132506252353681) (lf 3195173)) (node (lf 5570224147) (lf 133602945179827) (lf 136904298930389) (lf 3539297)) (node (lf 32437673631771) (lf 4094124083) (lf 108807751488355205353373736) (lf 123155503644696)) (node (lf 35736342700049) (lf 127008023060679) (lf 112434676543674628493180980) (lf 15369420854))) (node (node (lf 13624270987) (lf 837764100167843978) (lf 5973385299) (lf 3277107)) (node (lf 1237015) (lf 7852236853) (lf 14094516378) (lf 3375473)) (node (lf 12550627475) (lf 35738221977629) (lf 130307900334283) (lf 126454307012636)) (node (lf 123705863938193) (lf 14564270279) (lf 136905574121688) (lf 133053390143546))) (node (node (lf 2080497675) (lf 15906250925) (lf 1540279456911376406) (lf 3547567)) (node (lf 87421443301511) (lf 101717107957911) (lf 1859683) (lf 3539321)) (node (lf 846764701413228684) (lf 1581215) (lf 1080994217999302828) (lf 126454441230366)) (node (lf 10773348927599370633250) (lf 5436448843) (lf 68727329366077) (lf 827459))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15ca42fc453090d 0xa8438d45738a1a 0x10ac20d48618546 0x21961f183b290c7) (w 0x1b22433c0790519 0x21a633986c98e1e 0x19cc318c70f0c61 0x1952436c18d10d7)) (q (w 0x1c3c339486f8df2 0x175c30a86fa90e3 0x186433e46fb8d9a 0x1b2c37c86348cfb) (w 0xe4c30b867a90e7 0x1be437b48758c72 0x175c43cc67710ef 0x1bdc37c86e090f7))) (q (q (w 0x21fe281852690fb 0x194a25dc4bb0765 0x18c437a48818e1e 0x1be435b48838322) (w 0x6c427946f78dee 0x221e31886b4910b 0x1c3c37a48898322 0x223636486f49117)) (q (w 0x194a447c6150d99 0x222c331465390e2 0x222e123855490e3 0x1b7a432c40d10c9) (w 0x186431d48918e1e 0x188635e86208c77 0x1b7a449c21d0515 0xa841c948959102)))) (q (q (q (w 0x195c3728636912f 0x226e083848c9133 0x22760d881ad0e41 0xe4c27985d30b11) (w 0x227e33986b50dbe 0x22860fb82c70029 0xbca32ec7030cb9 0xd6c1c648a38626)) (q (w 0x2296150828b0ca6 0xa7614e85390b09 0x14e61ee83e30919 0x642453c899031d) (w 0xb22454c1ab01ca 0x11b443248ab85c2 0x136c26c84f909f6 0x22be25e85e4915b))) (q (q (w 0x22c61c8886b0321 0x19ec35dc6bd0d75 0x1a6245ac4f11167 0x1af434d46998dca) (w 0x199245bc6590d37 0x221c27846138c26 0x22ee3d880149173 0x523cac7950029)) (q (w 0x1e4400a479f8f3e 0xe9c30886888f23 0x12c425d48bd8c8e 0x22fe45983908977) (w 0xa3c32bc6150cad 0x1c3c33148c18cf2 0x21e643c85d88cc7 0xbdc461c6630ce5))))) (q (q (q (q (w 0x231e30b8668918b 0x1aa2464c63905ee 0x232e31a86a98df2 0x1c3c35348cd88fe) (w 0x18d2467c6f50d4f 0x186437448d18c26 0x231c17c48d38b12 0x1e3400a48d58c72)) (q (w 0x186630c865a8f1b 0x11fc46bc6a90d2d 0x1ee4189881a91b3 0x12643e448db8fce) (w 0x1ad246ec7bb0f72 0x1c3438548df8d4e 0x238630b86388e17 0x1eec3f483131055))) (q (q (w 0x19b4382863e91c7 0x185c32c466d83fe 0x197a30bc639051e 0x182e32182bd0c16) (w 0x18e6408879b0425 0x84a3cdc681074d 0x191a3d8c83f0f62 0x1a24308c1ff0c22)) (q (w 0x16b216cc3a705b2 0x159a323c5110a2e 0x23041c848e58a06 0x1c3e387869491cf) (w 0x23440c548e98d6a 0x21242a088568317 0x23b634c863691d7 0x150440948ef883e)))) (q (q (q (w 0x223c35548f1902e 0x1996437866491e7 0x1a5a437c8cd0321 0xb0c3b848f58df2) (w 0x1e242f385eb0f0a 0xd6c1ac876891ef 0x1d841b3885086b3 0x23e6298852086b7)) (q (w 0xc8a43ac8750321 0x145c2d543238cda 0x22640c8466d8a22 0x91c2c948fb851e) (w 0x4fc3af48fd8482 0x164a47fc7d90efe 0x1b8a480c3e307d2 0xa0c2b446e38c2a))) (q (q (w 0x104c2bf428384ea 0xa7c1c949038a2a 0x241e22284de920b 0x22542c2490987e2) (w 0x81c106833a9217 0x8ae121822a921b 0xeca487c4bb0911 0x9341f749118896)) (q (w 0x15f628a857c9227 0x180a332c6650521 0x7fc003863d0e06 0x245e29785d6922b) (w 0x1fc223ac47501b9 0xe4248cc84f0626 0x1a48dc28d0ca6 0x1e7a301c6050c06)))))) (q (q (q (q (q (w 0x21c42ed460582ae 0xd5c1c7487185ee 0xc44189874a923b 0x24860ae84d8923f) (w 0x148a491c3190bb1 0x14442834925843a 0x1854333450783f2 0x184031856a8c2b)) (q (w 0x17402f856a924f 0x24a6189839280bb 0x1dca34ac8910d29 0x115426f48918626) (w 0x230c17a492b82be 0xbd2497c38f125b 0x62e18c80e50316 0x1b32498c15f09b1))) (q (q (w 0xab405546158c2a 0x225644a828c8d9b 0x164a499c21d05e5 0x1c0c34f49358526) (w 0x1762340c6810d3f 0x1c0c34649378b6a 0x24e60ab88ba8d1b 0x24ee150829f0e51)) (q (w 0x1b7a49ec52f0bbd 0xc643fb493f8d4e 0x250e22984de9283 0xa3a4a2c6f90d95) (w 0xd743ab490b9216 0xc401a848e86bb 0x25261ef848a928f 0x252e25684b30765)))) (q (q (q (w 0xeca4a6c4d50915 0xbac2e5494f898a 0x17624a8c5df0bca 0x185417b4953893e) (w 0x22542c346158a42 0x196e469865a912b 0x52469c61305e9 0x10e41d942018402)) (q (w 0x25561f283b28873 0x13e24abc4ff0b59 0x25661d483af09a2 0x7fa4adc52f0bc1) (w 0xf8c27c48bd917a 0x1444282495d89f6 0x22fe45f84ee8a0b 0x136a4afc4530915))) (q (q (w 0x12ec44d496187ea 0x258e22784d89137 0x25962ef824d0bc5 0xe4a4a4c949091d) (w 0x1e438b49679186 0x182e30581fe92d3 0x11f24b5c2d50b32 0x6324b6c18d1196)) (q (w 0x10d427d496f81ce 0xf74295497183d2 0x140c2d5497387ca 0x135c03183fa92eb) (w 0x23440c8497789b2 0xd9c1c7497985ea 0x21e643c838e92f7 0x13d427c81df0885))))) (q (q (q (q (w 0x164a4bec3af0756 0x237c279497f8a82 0xeca4c1c47f1303 0x164a263c4c70982) (w 0xe4c2ed82930a5e 0x12fc4a749858642 0x10ce2198438929f 0x63c21cc88709e5)) (q (w 0x39c24d88cc910f 0x684398498792de 0x10ac2c349898e22 0x263621584f09317) (w 0x263e27988e90835 0xbd2463c8c70d59 0x264e0c6899191a2 0x265623e88cb0321))) (q (q (w 0x160a4cbc4390319 0x23340c649998856 0x14a24cdc0f7119b 0x10a4279499d8a8a) (w 0x1a2634483a6933f 0x26724d0c03d0259 0x2676109857f044a 0x1ab24d1c4ff0ad5)) (q (w 0x97445046ad8d7a 0x26960f284fc8d7b 0x25ea4d3c3c9090d 0x19aa4d4c6bf0cfa) (w 0xcc245466b8cfe 0x1a542c149ab890e 0x13ea4d6c42b10c6 0x26ac4d349af833a)))) (q (q (q (w 0x26c619485e4934f 0x135a4d9c4b509e9 0x24fc23d49b5881e 0x24fe21583bb0b06) (w 0x6324dbc3bb08f5 0x113c1d949b981ee 0x26f6298851c9377 0x152429482430bc9)) (q (w 0x15241118528937f 0x170c15f85ac9383 0x1a1634283a69387 0x27162948035078d) (w 0x222c29649c78a4e 0x15042ef488b8a4e 0x94c1f885689393 0x27361fa84d69397))) (q (q (w 0x273e2e182bf0b5d 0x1732343c687074d 0x27462d585b305ca 0x147429182350a7d) (w 0x1a0634083a6846b 0x14724e9c4c30bc5 0x3dc17a49d58a5e 0x11de06d847693af)) (q (w 0x1b2a4d4c9a909dd 0xeec43146cb91ea 0x27661fa83b291eb 0x63a4edc5410b19) (w 0xc441c949dd80f6 0x1ec477818e93bf 0x14160fc850491df 0x8a2165c1f70595))))))) (q (q (q (q (q (q (w 0x145c2e4422983e6 0x172e28b85ca8b93 0x98212fc1f504bd 0x7dc166426183ea) (w 0xb260fb82c8859b 0x154a28bc5170b99 0x144c2aa45538a26 0x15fe28a857e8aab)) (q (w 0x8aa2e6c1f71155 0x142c29d422b83e6 0x16fe28785be8a77 0xfca1dec39b0779) (w 0x7b412b43f3873a 0x14f6285853c84af 0x16f229fc50b0a7d 0x7bc15e45bd8a1e))) (q (q (w 0x11261cf8448857b 0x1402110c1eb0441 0x143c4b5450183e2 0x25ae006899c9157) (w 0x1a306c60d000d 0x181c003460f8c1e 0x1e30480068c0f 0x7fa304c63d03fd)) (q (w 0x19040ff463d8c7e 0x190632181fe8c7f 0xe9a0ffc64503fd 0x1c1c2f943a78d06) (w 0x17ce38085f28c87 0x1892317c70d0c5d 0x1b9430f46258df2 0x188e33f86228c3f)))) (q (q (q (w 0x1b02313c67f0c4d 0x1c0c31446458e06 0x192638186488c53 0x17ca325c7030c95) (w 0x1c1430345f38e06 0x18f6382863c8c0f 0x1a1d3c705074d 0x1bcc31f40078de6)) (q (w 0x19fe37986848c7f 0x1902341c6dd0d85 0x1acc34846418dba 0x1a4635986a28d0b) (w 0x1832351c6b30d61 0x1acc343460d8d66 0x1876338861c8d0f 0x1942316c6710c59))) (q (q (w 0x19c430746518ce2 0x7ce0f980148c1f 0x52102c2050029 0x7d400a41f983f2) (w 0x7de0fb801483eb 0x52101c2030029 0x1e8400a46718eda 0x1ace3d680148d63)) (q (w 0x52360c7a90029 0x1e9400a46c38ea2 0x360068212802b 0x84a008c0110425) (w 0xe8428040138026 0x7bc45542138a12 0x14260d589868a03 0x147236ec51512d5))))) (q (q (q (q (w 0x89c16446e591e6 0xbfe17f85cc8de7 0x7da37cc44f12ed 0x22f2380c011001a) (w 0x198229ac5350a6e 0x11bc2d947038c1a 0x23b40c747058b5a 0x1842386c4210e0f)) (q (w 0x17044e4475186ca 0x1e860ef84fa8edb 0x1c1c20e47a5886a 0x1ea615b89568e0f) (w 0x135a3d6c44509b1 0x22ae4d98453081a 0x15fa45ec4bf0ed9 0x12324abc56b04f2))) (q (q (w 0x1a1c36b496b81be 0x39c0d38994930f 0x1b5429d499d893e 0x57426d49e18c7a) (w 0x279609c84da93c7 0x11144f3c3f109ad 0x27ae225848a93d3 0x14ea4f6c02f091d)) (q (w 0x40c24549ef847e 0x27c60e1838e8207 0x16324f9c3bf0919 0x163a4fac3e107ba) (w 0x1b124fbc59107ca 0xac42c946918d22 0x27ee28189d093f3 0x16fa4fec5030ac9)))) (q (q (q (w 0xb6e2ea85db05b6 0x106c026801f0c1d 0x2fc22449ff883e 0x1a92500c47b08fe) (w 0x11fc05f844913fe 0x103c1fd40bf88f6 0x280e1fc84da87f7 0x27bc2ec4a0582a2)) (q (w 0xfd42b249ef8baa 0x123a504c575140f 0x1341f94a0b820e 0x2b2026c41f0836) (w 0x184436c44118822 0xe3c45984ee941b 0x28460a88942941f 0x1a4a509c1611405))) (q (q (w 0x17dc1c749ff93fe 0x136c030856a942b 0xf842944a1787f2 0x1941304a198a5a) (w 0x27e629789f884c3 0x286e36286850099 0x28761da80df091d 0x63250fc3c50919)) (q (w 0x166417a48b99172 0x35606b80d49443 0x273426d80d108b5 0x13ea22dc3af07ea) (w 0x9642bf4a238866 0x13e2512c56b0aca 0x136a513ca23095a 0x42c50f4a2987e2)))))) (q (q (q (q (q (w 0x134346879a9457 0x149c01a8228945b 0x17941808a2f8a52 0xeca180c529137e) (w 0x12bc1d94a318a96 0x18412f4a338972 0x15942b58579146b 0x28e60868a1e946f)) (q (w 0x28ee270849309d9 0x28f629383df138d 0x28fe26584c30765 0x25461d5854b12a1) (w 0x1362520c5750b19 0x39c4c14a43829a 0x1ec43a4a458356 0xcdc0218134948f))) (q (q (w 0x292e21185929493 0x28ba520c4331481 0x11642d94a4d937e 0xc062818300949f) (w 0x16562bd82ab0b29 0x16ba528c0e50319 0x2aa529c5c30582 0xc1c2f24a5580da)) (q (w 0x84c322860894af 0x296e2ba83b294b3 0x13ba52ec27904bd 0x3dc0c846f78dee) (w 0x298606784d894bf 0xc02531c5c10b55 0x113c2d54a658a82 0x29a6124859294cf)))) (q (q (q (w 0x29ae1d483af0999 0xb22536c3e90999 0x1a1c37742e385c6 0x114622884d88ddf) (w 0x1792537c4591485 0x5e2538c549066e 0x3944bc4a7386ea 0x29de28185ac94eb)) (q (w 0x29e6371842b0b11 0x7ca445c5031115 0x95a066c031019a 0xb6253dc6090c96) (w 0x8dc137840908d2 0x1e32137c16d02d6 0x13a44d442d9828e 0xd9c27488be9353))) (q (q (w 0x29fe19087c894fb 0xb62540c5030ad5 0x17ac3d942d98292 0x12a41908a0e9507) (w 0x2a16329828c941f 0x2a1e18e8361071d 0x2a2614a829b0c11 0x2a2e14a829b03fd)) (q (w 0x1efc00980110f19 0x11b42d54a8d801a 0x2a462818a8f88e6 0x135a549c8df1109) (w 0x21ba54ac4db01a2 0x23a420e486f81ce 0x1bbe37782da952f 0xdd4546c7bf1519))))) (q (q (q (q (w 0x22342904a9986ee 0x140c4ab488d8bb6 0xfa41d9495793fa 0x140c5488a3d1537) (w 0xb042e185ac953b 0xcb41998a8c953f 0x238c25e873e9543 0x3342464aa38622)) (q (w 0x196c1474aa5890e 0x231646283928cb7 0xb22553c0cb03ed 0x2aa62d985ab05ca) (w 0x123c24583df0791 0x2aae43b85d68793 0x16ca556c4530b65 0x2abe22985ab05ca))) (q (q (w 0x16ca558c2671229 0x2ace2298aaf0592 0x8a2462c3111189 0x2ad6293852d048e) (w 0x1812551caa30f75 0x29742b2460582b6 0xefc1d94a5d8ad6 0x2ae61518718956f)) (q (w 0x277a55dc64b0c11 0x194c14549df8542 0x19cc33182f28ca7 0xb4017852c957b) (w 0x2b0610e8822957f 0x296a561c5410a51 0x27542ef4a5b9202 0x2b162a5858c93ab)))) (q (q (q (w 0x17341088a9b0bc1 0x164c2bf4a9b8592 0x178419c82070492 0x28fc1d9886507d2) (w 0xdec2b3856b0a2a 0x34c54d834f153e 0x2a6e54785ad0b56 0x103e2b3840f0ad5)) (q (w 0x2b1e3ee85eb10ad 0x1fe2477c42f11dd 0x120c1e34ac98bd6 0x1cba565c009156a) (w 0x2b2c12f4acd8bd6 0x8241d485750aa6 0x103c1a782c9041a 0x17342f08a0701a6))) (q (q (w 0x34c54d840f069e 0x1c52503c5ad0b56 0x162254dc07d0112 0x2b043dd4acb885e) (w 0x2b3e21787209583 0x2a5e2158a9709e5 0x21ba568c0f708f9 0x6bc38d4ad38776)) (q (w 0x13ba56ac7e90ee6 0x39443a4ad789d2 0x2b6e2bb856695b3 0x173412c840f1375) (w 0x25942f182e10e02 0x34c50385df0a26 0x26b256ec5ad0b56 0x1dfc3bc89ad8776)))))))) (q (q (q (q (q (q (q (w 0x2b5256fc7770f06 0x2b860ce80b3113a 0x24ec01b80df10e9 0x2b8e1838a9b011e) (w 0x16143e28a5f102d 0x19cc33c86310dc6 0x3dc4bc4ae58726 0xa843e2881715cf)) (q (w 0x2b8c057807715ca 0x8ae570822b060e 0x1fbc3f389ad0fd1 0x7dc56f822b0fe6) (w 0xfe41c1837b09ea 0x16ac06985cd056e 0x114c2b683f10b5a 0x151c1f083ed07ca))) (q (q (w 0x159c142827f15ba 0x96456d852f0ad6 0x178c17087010b9a 0x281c2ef851312ca) (w 0x8ae2d685ab01a6 0x1dca170c42b0839 0x183432749ad8112 0x4400686b2940f)) (q (w 0x343c84add9076 0x2b7e00987d70022 0x19c2570c3bb0efd 0x4c3be800d0022) (w 0x4c3ca4ae38efa 0x2b963f6800d0022 0x164c2bec4130af9 0x1bdc2ec4ae98b1e)))) (q (q (q (w 0x2bae50c83c68def 0x1f9a576c5030a59 0x14a2577c7ef0776 0x1b2428f4af18a06) (w 0x2bd621584f295e7 0xf2257bc4330b25 0x11d40964af988ae 0xfe07f803f026a)) (q (w 0x10ee21a843b0765 0xea23ac27915c5 0x161200ec3d9003a 0x23f21ecc2a10a62) (w 0x153c294852707ba 0xaac1578ae295f7 0x11ec46b841a95fb 0xb0438283b295ff))) (q (q (w 0x1e043c287711412 0x1df42f485e70bd6 0x15042c74b018f12 0x136403181629607) (w 0x10cc27a4b0589ae 0x2c2621e83b2960f 0x1e22585c15309b1 0x17ac3b84b0d8bd6)) (q (w 0xfa41ef887e961f 0xb240078a5c9623 0x1af457182238446 0x140c2d585b30b86) (w 0x151411185289627 0x255c13c86bd15c6 0x88e28189fd0ad6 0xb2258ac0d314c1))))) (q (q (q (q (w 0x113c2d585c511ee 0x19c41e183f50766 0x194281877d162a 0x115c33848f7869e) (w 0x11643384b15878a 0x16cc38289d90786 0x140c3be806511ee 0x11641fc867091ef)) (q (w 0x2c6645b828e962f 0xeac1e18b1713a1 0x155258dc5030efa 0x1b744e3820715b6) (w 0x17145308671078a 0x159c1fc844f0b56 0x103c58d83b30e0a 0x23de281877d11ee))) (q (q (w 0x11342d585c50445 0x274428183af0e0a 0x140c3be83c5162a 0x171436e422391ee) (w 0x1b761d7844f0b56 0x1a3c24a849d0cfd 0x1c3c353804d08f6 0x1c5421785830dbe)) (q (w 0x27441258445015e 0x105c20987830aaa 0x1b741d983fd1412 0xf1c2978abf0052) (w 0x1dd43be8777138e 0x1e1c1da85570ef6 0x15ac4fe82790ada 0x88a014c50311ee)))) (q (q (q (w 0x15ac014894300c2 0x2ba014c50311ee 0xa441458a9b0526 0x10bc2c987828447) (w 0x2bc38a8a9b083e 0x160e5868770882f 0x140c47b856b04ba 0x16cc06784dc8dbb)) (q (w 0xf0c36e867108b2 0xa628188f70052 0x15ac13c89bf15c5 0xf7c1e18b1713fa) (w 0x137601485c30a06 0x103c4fe854908e9 0x13741d989d9138e 0x1704281877d162a))) (q (q (w 0x2c4a23ac0290b86 0x2b8c2a48529006a 0xa428189fd04f2 0x1df41d9840f07ea) (w 0x140c01485c30b82 0xf0c4508b0e806b 0x140c23a85b3006a 0xafc11540358f12)) (q (w 0x137628184758b5a 0x178c52e8a9113b1 0x16b406982c905f6 0x8aa36ec5030b56) (w 0xf0c26e86dd0586 0x16ac2d680d30ce2 0xa4281877d006a 0x96c1fc856a806b)))))) (q (q (q (q (q (w 0x27045718503006a 0x13762818029057e 0xecc1ef85471499 0x170c16486bd081e) (w 0x24281877d0b82 0x13740148035001e 0xa428184dd0456 0x105c45b822289bb)) (q (w 0x2b8c4818241048a 0x854129827900ae 0x2458b856a80af 0x140c26e85b3006a) (w 0x1741da80568447 0x1524294806513fa 0xd4111825b15c6 0xa426e85ad0b86))) (q (q (w 0x24044df40578a06 0x90402b85750766 0x27f457185490a52 0x170c111806504b6) (w 0xd426e85ad0e0a 0xa6281877d0052 0xd62ba85430765 0xd42aa83a912ad)) (q (w 0x16b438285c3006b 0x27f455a8ae3057e 0x1df4004806504b6 0x21fc281852d048e) (w 0x2a7c12f40578052 0x16b4160825e8447 0x96c2e2803484b7 0x9e42b08ae30446)))) (q (q (q (w 0x140c29682470efa 0xd602b802910fe 0xa2a15fc38104bd 0x2f415e865d1512) (w 0x186433582f705e6 0x1dcc18985d70dfe 0xcf43bd876b06f6 0x21fc297859704be)) (q (w 0x16d41678253042a 0x96c15f876f0f0e 0x14b402b820d0446 0x19c2111c5030052) (w 0xafe069825b8de6 0x1c1428b854713b1 0x15c3be82bf0b5a 0x2b8c12c803513fa))) (q (q (w 0x140c29682470446 0x2ad201ac02910fe 0x14b412d800b058a 0x96c01a85b284b7) (w 0x15c1118ae304b2 0x21fc281852d048e 0xa8c48540358052 0x17405787151536)) (q (w 0x85443f852f04b6 0x159c2b680290a5a 0x2aea02bc503006a 0x12c12b830d062e) (w 0x19ac145828f05e6 0xa8c2c286e90c32 0x2ad455f80af0e2a 0x15c19e82c30ede))))) (q (q (q (q (w 0xfb428b85ad056e 0x1e1c2aa83ab07ca 0x14bc2ab877b0ed6 0x21fc2968247042a) (w 0x8343c1856d0052 0x15fc142827f04c6 0x140c01a8567081e 0xecc2e08a6680af)) (q (w 0x21fc3be80570a8e 0x140c01a840f0052 0x2b6c5808ae280af 0x14b412380570a86) (w 0x140c01a802910fe 0x1f8424f87368053 0x15e1f28554806b 0x17624c849f0e7d))) (q (q (w 0x1743a5849b1055 0x2034254873c80bb 0x169c06982ca8447 0xeec29040d385ca) (w 0x174111881a848f 0x88e014878480bb 0x2ba42f0847314b5 0x1534574425b8bca)) (q (w 0xafe0cf8a50850b 0xb0e24383e10bc9 0x161a165c8f30a45 0x1ad436f84ed0bf2) (w 0x17e427642e58e1e 0x95c328869287c3 0xa342f5805307e6 0x15c41f086bf0c32)))) (q (q (q (w 0x95a1f0c5870ade 0x1a4c33f865103fa 0x14c27283f30d1e 0xa342f58a3b09da) (w 0x1ba437386190d76 0x107c1ce83b707c2 0x7f621582e5083a 0x227438a81c50ef1)) (q (w 0xf86044876e85cb 0x1f2a20bc42b0f89 0x29e431b44dd95ae 0x15c604481928adf) (w 0x194615382ad1519 0x1af620684130ad1 0x4da27ec94b09f9 0x2240c846dd81b2))) (q (q (w 0x1bce0448a968dcf 0x227651f83310db9 0x4bc173819702f1 0x1e32479c0d90dba) (w 0x13ea07dc0fb01fe 0xc9c55048f783a6 0xb961728ad4864f 0x3ea00ec2330039)) (q (w 0x10dc2ca40fb8202 0x8ce00987008203 0x2a8a2cac3ad12a1 0x12e416147018712) (w 0x19b633689d08587 0x29f2480c49b1489 0x82401f4903837a 0xa161038284807f))))))) (q (q (q (q (q (q (w 0x23ca44ec2111139 0x142c29a41c7838e 0x23c00480908a6b 0x4440058112811f) (w 0xfe005803e8123 0x107a088c1c3141d 0x44e1dd842d00fa 0x23ce41681a50ed1)) (q (w 0x16b23ebc7d715bd 0x27b228bc7050a2e 0x140c4e2490b8056 0x10b4397495190fe) (w 0x144c28a858e9383 0x27161dd88488a27 0x15524e8c1b70ead 0x1c524ecc5291432))) (q (q (w 0x10ac217877903d2 0x2124298885c93db 0x1594032825e941f 0x283429e4a3b8ace) (w 0x159c207857e941b 0x21142988858948b 0x2946575852c949b 0x34008801303f1)) (q (w 0x4c0f94a5b8a22 0x11be23785ca94c3 0x175a2e5c6410cdd 0x114c2d5466f8a62) (w 0x29e622989aa94cf 0x29f609e813b0c1d 0x1792550c15309b5 0x147a551c3e507c6)))) (q (q (q (w 0xeec05f4ad58a62 0x1e140148780817f 0x21c2014c5e70bd2 0x21c618c849f01d6) (w 0xc96192832914b5 0xca603080651285 0x7d256fc8c10719 0x28ba575c013001a)) (q (w 0x261c29f4b018a82 0x3dc072873c930f 0x185610e8614961b 0x44009800d0f3d) (w 0x1dc407387d0961f 0x39c3dc4b138e6e 0x1d0a58acb0d0e6a 0x1c8258bc21d01ca))) (q (q (w 0x2c3a58dc1a70356 0x3435848219042 0x1ac641880110026 0x23ea009c01315b9) (w 0x22dc20e4831843a 0x87442348b7851a 0x114c26c4add8f92 0x26340448888961f)) (q (w 0x2c7604484209113 0x3dc17b4b1f8776 0x147c2da87a89643 0x184c4a285d71146) (w 0x2243bc47a990ee 0x2c9615083909647 0x2c9e18881a9071d 0x291a594c08911f5))))) (q (q (q (q (w 0x21843f94a47853e 0x92415a4b2b9276 0x1d0c0d4877e856b 0x2cbe1dd841e965b) (w 0x2962598c0790eed 0x13843434a598b72 0x1d461b087509667 0x1a2259ac04b04ad)) (q (w 0xa3a270c4e509c2 0x267a59ac28b166a 0x139459944a5894a 0x149c1ee89c6933f) (w 0x2cce04487768a4f 0x161259bc06902f1 0xeca2ffc5d70bfe 0x11644984b399432))) (q (q (w 0x14b455f83c69677 0xfc443143c79432 0x50e0a18602957f 0x178a59ec5410bc1) (w 0x10fc2c94b3f8992 0x2d0e2dc85d69683 0x15d45a2c3f50ad1 0x1e9426384f8968f)) (q (w 0x2d2e38f87591693 0x20324d2c43b1349 0x6c40d681a31696 0x6a439e8811033a) (w 0x2d3645e84329697 0x245a5a7c0f30c05 0x29dc40949178b6a 0x2d4606b811494ef)))) (q (q (q (w 0x63431a833f11a5 0x2d4e0ed84f891a7 0x13e427d84c10875 0x2d5e21189da96ab) (w 0x2d663e885eb1039 0x147c29183cf0a7d 0x5060a0814296b7 0x2d6a0a1c0ed169d)) (q (w 0x10fc27d4b4f8426 0x2d7621f87a096b7 0xa325afcb150eed 0x140c5284b619132) (w 0x164c2bd8a3096c7 0x10dc584457b8b22 0x18e2584c57b1463 0x292a5b2c2af0556))) (q (q (w 0x8542904a4b8526 0x176c23385be8a43 0x1f438f44678bae 0x151c26585e48b7f) (w 0xb145274b678656 0x293e4a784f8858b 0x163a5aac1e516a9 0x1c0c15e425b84b6)) (q (w 0x24a614f89288e07 0x18ae003862b0289 0x101c30085e70b79 0x2a2c30886870de2) (w 0x16f614a830f0612 0x644378c8990521 0x2be21180ae9133 0x11240a2862d0d49)))))) (q (q (q (q (q (w 0xe7c24040c38186 0x304381462d8736 0x26444dc470383de 0x172c1b44b6981ee) (w 0x172e03c88b086d3 0x2a2a5b5c5790ad1 0x179c4264b6d8612 0xeec4924b6f8bd2)) (q (w 0x169c2d4822a96e3 0x15462a885e496e7 0xedc24b84291305 0x172e14f85ca876f) (w 0x2dd63e085410f89 0x2dde216842b0e51 0x1f2a5bcc5e91049 0xc443884b7b8bd2))) (q (q (w 0xabc2c94b7d8e2e 0x2e0603783b296ff 0x29fe48f8a7f0e69 0x250648f89410e71) (w 0x11e458a80eb0e65 0x2e1612c8ada9707 0x2baa5c3c0e70dcd 0xcc42f14aeb8022)) (q (w 0x2e2e07b87c49713 0x2e3615582af0465 0x4a16ac2d50e05 0x1f439540139076) (w 0xa7c03e891a971f 0x1942b083fa9723 0xfee150898a80cb 0x1c6a4c5c42b0fe5)))) (q (q (q (w 0xd9c42b4b9380fa 0x22cc44b4b958ec6 0x179c40c4b97931a 0x139c27186889733) (w 0x87458c8b2e89cf 0x2e6e06285009633 0x1752503ca0704ad 0x1792287c50f0a16)) (q (w 0x8f43044b9d8a82 0x17d443c423d8c06 0x1b40bf4b9f8bfa 0x2e8e02180aa9743) (w 0x2e961c788971729 0x1d925d3c04f0c55 0x1bc0bd4ba989d2 0x2db65b6838e9757))) (q (q (w 0xbe2098c0d90261 0x15dc14346658cca 0x4b25d6c06d04b2 0x7143894baf8086) (w 0x170c2f14bb1837a 0x1a9c05f4bb38662 0x8741234bb58e1e 0x215c2f4884a848f)) (q (w 0xc4c24c85da9097 0x2ee63228a88976f 0x4da1b8c3710c71 0xeec3ec4bbb81b6) (w 0xcc419b8ae2977b 0x2f061228134977f 0x17825e1c8ed14bd 0x6943ab4bc58b86))))) (q (q (q (q (w 0x2f262f587cc978f 0x1d525e5c27315d5 0x17b44284bcd834a 0x1f7433787e0979f) (w 0x17c4427466f8fb2 0x17c43b84bd18fc2 0x17ac3ed4bd38f02 0x17c42f487e28fb7)) (q (w 0x23ce479878897ab 0x2f5e3d985f10f85 0x2f663c085e90f11 0x1f725edc0890ee1) (w 0x17ac3d84ab99572 0x17ac42d47d78fae 0x1f7a5efc5ef17bb 0x2f865ef87e30bce))) (q (q (w 0x14c05d80f3140d 0x94c2b68894940f 0x2f8e2838a08912b 0x2f960d881ab0e71) (w 0x2f9e0d881c30e65 0x2fa60d581a50e61 0x2fa439981b70e9d 0x2fae1dd884297d3)) (q (w 0x27f6540827913f9 0x2fb63a684a910b9 0x1d9e42e84e90ecd 0x2fbe0d781c10e65) (w 0x2fbc38a81ab0e21 0x774153839897df 0x2fce1ba801297e3 0x2b4a3edcbd50fb5)))) (q (q (q (w 0x2f3c42d4ad38112 0x1f6c4284b6f96de 0x17c44204bcf97aa 0x2a3c3364bf58fb2) (w 0x2fc61bb8bf097ef 0x5f25fcc54d04a1 0x7741cc4bfb86ae 0x9742b54bfd86de)) (q (w 0x440068a6097ff 0x7760ee817c8023 0x1ec2530c42b0f05 0x229c1464c018bce) (w 0x300e2f3881c914f 0x30161b781d90731 0x2e0a603c15b161d 0xec45204b8385e2))) (q (q (w 0x29061558bac8763 0x2d22506c50b1419 0x6b42e54b4983ae 0x291e0d68a468b97) (w 0x2c222bdc20f0af5 0x144c12d4b09841e 0x144e28786ee84b7 0x29022dec3130b79)) (q (w 0xaac58446ef86e6 0x26a60de89a88557 0x1cda13cc27915d5 0xd43e84a418bde) (w 0x2eb60d387129613 0x1da24c4c9890e65 0x1d8a604c789033e 0xe62605c783033e))))))))) (q (q (q (q (q (q (q (q (w 0x67c5d64c0d86ea 0x13045114bad9312 0x10bc5974a2389f2 0x18b631687fa981f) (w 0x30463e884990fa5 0x304e41684991039 0x215a605cc0b0e8d 0x179c42e4c158bce)) (q (w 0x30660cf875a982f 0x269a60dc3b512d5 0x307622989cd1296 0x13e260fc45309ad) (w 0x1c5221ac4351296 0x2eb44c4874f0366 0x262660887e08367 0x135a5d6c2ad0731))) (q (q (w 0x7d45224c2187f2 0x30962158b2e9847 0x309e5f28be70ee5 0x2f820e0c1c10e35) (w 0x70c39b4c298702 0x17d445f4c2b8f9a 0x2f243fc4c2d8bee 0x2cde0eb8b369793)) (q (w 0x1ce2329c6530721 0x75c09641c18382 0x122c5ac4c2f81ae 0x1dca618c4910932) (w 0x75c0bc4bc7978e 0x6f40d8874e9867 0x6c43bf4bc7978e 0x6c43384c358fde)))) (q (q (q (w 0x7dc28b46718f2a 0x207261bc1f9040a 0xe145e94c399732 0x11ec3558699163e) (w 0x2d6426d83f10776 0xe045fa844508a6 0x13642298b590932 0x2ef25e9cc290702)) (q (w 0x11ec5dec9c50bd6 0x30da5fac6b50d4e 0x30a426c84591406 0x13a43ab4bd397a6) (w 0x11144bb4c3b8ff2 0x33c06885b2987b 0x310622284d6987f 0x63c31a86a908f6))) (q (q (w 0x7dc03184d69887 0x311e0448582988b 0x12645de85831886 0x18c0ad8c1f16b2) (w 0x2f4c09c8381186e 0x10143404c439852 0xf541cf84610892 0x175423d84ef09e6)) (q (w 0x21dc35486b50a1e 0x311c0c786350c62 0x2d642da8bbd0b06 0x55c2d78c310792) (w 0x33c06480d102be 0x2f4c09c8c43016a 0x1c42068cc290b2e 0x1b0a1e4c1c50386))))) (q (q (q (q (w 0x534338450f837a 0xe145e38bd302a2 0x1c6a068c0d106fa 0x1a065d887570376) (w 0xe32361c3f10e19 0x19f436f86f50bfe 0x135a5d8c6d10d92 0x11c409743f787ee)) (q (w 0x11460ab845097a7 0x230644b82a11181 0x25da498c4551261 0x2e0c5af43f787ee) (w 0x23f4013822892ef 0x9e2a1852b07de 0x308a114c3af0df1 0x8044ec46f98406))) (q (q (w 0x7e437c41f383e6 0x23f60ad8a028df3 0x2b4058827d00e9 0x9f655b885e80eb) (w 0xaca501c5411479 0x159c2c6824b04e6 0x90414242738b22 0xa1658085410a52)) (q (w 0x13e255bc4b709f1 0x5643604b01839e 0xf74243415582aa 0x2d7e1c18b5882b3) (w 0x4bc09a82e901b9 0x25064a087b49707 0x26b43f788310f69 0xac2464c238ee6)))) (q (q (q (w 0x68c3894c29805e 0x2c6c3bc4c31835a 0x1fc258dcbef0e7e 0x1e045f7c8250362) (w 0x1ce40cf87728f03 0x6a43984c438eae 0x2c9c072886c9893 0x31362e189c89897)) (q (w 0xf2439f81bf0e41 0x15342bb8ae28793 0x26c2627c5930b22 0x86c17b49b18a9a) (w 0x32c17f4c51862e 0x177c29285aa8197 0x6ac072888885ff 0x31260d18c488a4b))) (q (q (w 0x1de2629c3c11135 0x2f1c3f4875b0346 0x3156464818c978f 0x7061e481c10fd1) (w 0x1d3a1e4ca7f0725 0x310c6248733036a 0x1da40d187f89887 0x1d1c18887c49893)) (q (w 0x1c9410e871698af 0xd5c129835498b3 0x30161998c0498b7 0x1ea262ec1ad0efd) (w 0xe0c3c447a98626 0x210c10e87c498bf 0x318e55d8b3498c3 0x1b9a632c12302f1)))))) (q (q (q (q (q (w 0xa9443a48c99192 0x1f432d42a580f6 0x1fcc38d8b2b085e 0x31a607288c898cf) (w 0x31ae3a781b90e29 0x20ae41581b10f0d 0x31b63dd81b10edd 0x1632637c21d18d1)) (q (w 0x30c46354c718a9a 0x31ce1bf878498d7 0x1dba5e1cbc3165d 0x11ea4bbcb1512ee) (w 0xbec2e646e58dca 0x173610e866485f7 0x120263ac8cb0901 0x8745944c778776))) (q (q (w 0x31ee34c841e98f3 0x1ddc3dc88311025 0x2cc6598871e9063 0x1b9a63ec07b0321) (w 0x18ec63e4c7f8c76 0x320e60d841e9903 0x27245ce82eb08dd 0x27264c6885288df)) (q (w 0x321625184a70d11 0x1fd2175c2eb0671 0x22cc2794c8786fe 0x322e435818e9913) (w 0x107a646c3ed0bc9 0xe040694c8f8112 0x21d2069c5e3060a 0x103422043058112)))) (q (q (q (w 0x324e47682e09923 0x1e45b0cb610321 0x96e2bb825a992b 0x325e373842b0871) (w 0x11c138801b0479 0x26404d818f0176 0x6e16b80790322 0x13c01182311561)) (q (w 0x63c147828d0176 0xb5c31d86190322 0x8c027860e808f 0x63c147828d0176) (w 0x22431888810dce 0x276c13f897e8133 0x8f611f8a0c8463 0x19f41c980470721))) (q (q (w 0x47405b818c808f 0xe0c5f040b781c2 0x9c60d880e18f0a 0x4a13fc14b0335) (w 0xddc1ba81750d9a 0x28361388c868d9b 0x2ac5f882ad0025 0x2ac6090812301b2)) (q (w 0x602643c32d0025 0x11cc2e44c999562 0x4dc0a982cd05de 0xab4009832d113a) (w 0x5c4037806d0d9a 0xccc64342cd8eca 0x1b4166839905df 0x41401286cd1932))))) (q (q (q (q (w 0x3240a886b30056 0x1d9439587490fea 0xbbc5fe8be0859b 0x772366c06d0b93) (w 0xab400980d906ea 0x7763b2806d0d9a 0xdd400982ad1745 0x774558817906ee)) (q (w 0x36453941dd8eca 0x172404f82ad0026 0xddc6328bf08b93 0xb340ee85c900da) (w 0x6943a4872b0eca 0x28343c281ab035e 0x77613887f5033a 0xb36036837702fd))) (q (q (w 0x4c1568c0517c1 0x2fca2e4c2cd01b2 0x172409681790086 0x4a2e4c2cd05de) (w 0xbbc06c8177175a 0x29460680128d9b 0x1724366812d0086 0x1cac3b282cd05de)) (q (w 0xdfc3c281af034a 0x77413887f5033a 0xe64052812c859b 0x22322e4c17502e2) (w 0x211452683bb043a 0xb440c852b0932 0x15c3598c29005e 0x4ac05580b300b6)))) (q (q (q (w 0x214c183812701ae 0x28c405946cd90b2 0x60409380db0d9a 0x1b41bb8bf1066a) (w 0x1f1c41d8207054e 0x2ebc00946cd86fa 0x2276177837502e6 0xab400980d90301)) (q (w 0xbbc2e4889d0732 0x69439587650d9a 0x9c43fa819d035e 0x1fd463982cd03ba) (w 0x6ac639401384e2 0x9c43fa80130e92 0x77605381808027 0x2dba138c37b17c1))) (q (q (w 0x4a405942cd88b6 0xbbe037812982f6 0x4c414883b16a9 0x1cac0d680e08b93) (w 0x172613887f50b92 0x1b36034814902f5 0x11b444ec14b09b1 0x1d9427c84fb0876)) (q (w 0x6fc0da87850e56 0x1fd42e487490352 0x674009882904e2 0x10ac64440139076) (w 0x17261c087c684e3 0x229a138c271112d 0x21342b4825313ca 0x15b41f880130ab2))))))) (q (q (q (q (q (q (w 0x15741a486428ab3 0x18ec04c828d031e 0x161c37486df0c32 0x4c3d588070ab2) (w 0x23a420f4559883a 0x190e1b38b248abb 0x2c822f9c5f30f35 0x219a426c6350c26)) (q (w 0x8bc3a848678546 0x1ce2474c393071e 0x31ec35549e5834e 0x293663a8192941b) (w 0xa0613d82810165 0x29ce19b833115d5 0x13ea4a0ca7f1281 0x2e1a558c1d30876))) (q (q (w 0x77c27c4aeb8352 0x2eb6640869c9747 0x13641f881390e0d 0x15044e34baf89ae) (w 0x12044f48420938f 0x18d431b86a90d32 0x1c324f4ca5f01ee 0x135c26c83f10272)) (q (w 0x301609c818e97e7 0x4dc09a803116a1 0xcdc02188af04a2 0xabe2a689b1055e) (w 0x22be07281a91189 0x68c03f81430319 0x2d460d48c4a9363 0x303624f80e708f9)))) (q (q (q (w 0x63a625c3830eed 0x2d62632c7771662 0x2d625a5cb4b1896 0x2d2c3f38c4b86f6) (w 0x31ce0a98b589697 0x2d221b8c37306e1 0x2840bd4c7b9022 0x19742f382bc8143)) (q (w 0xb4c13683690c12 0x18c405a8673071e 0x6444bc8875022a 0x4bc18380df0056) (w 0x2d2c3cc880f026e 0x8b40b2833d0f72 0x1ddc5ac837b0fce 0x17c550436980ee))) (q (q (w 0xda406b8b590402 0x2e02640c1d70086 0x2e9a5c0c0b307de 0x18c4373818f01da) (w 0xa8444f8881051a 0x2e042118a31102e 0xcdc124824d1036 0x5c015802f026a)) (q (w 0x1e641b480db1902 0x1ee45a588110ff6 0x20340eb8165067a 0xdec3f3804318f6) (w 0xbe03b877716b2 0x19cc23580990d11 0x206c46d83930bb2 0x205c5b282ef147e))))) (q (q (q (q (w 0x108c214842b084a 0x1afc37f84f309de 0x1fec3cc880f008e 0x20340eb8b4b1022) (w 0xdec3f3820918f6 0x3b62488c7316b2 0xfa409680db0999 0x2842c942ef849a)) (q (w 0x75c17782510256 0xcdc5fc43698086 0xa4c150881706d2 0x31ec015802d01da) (w 0x2d641bd87e70086 0x2ca1b4c07718e6 0x28c221bc06f086e 0x13360eb80a101b6))) (q (q (w 0xbbc2ed80df1105 0x236c26685930a5e 0x204421b8a3f1036 0x10c63d81d71696) (w 0x1dc6398b5906f6 0xbbe3bb802f0922 0x17641508c2d1039 0x2fec1c744cd9696)) (q (w 0x133437f867d1107 0x28fc06b881b11b6 0x204402a806f0402 0x31ec40681d71696) (w 0x31cc5ac837b0fce 0x1ddc01783690922 0x2c9202ac2ef102e 0x5fc35f83570cfa)))) (q (q (q (w 0x1540598423110a 0x75c5a582ef102e 0x1f9c0218c7b101a 0x12446398b5906f6) (w 0x5ea02ac777005e 0xa4c07642ef81ae 0x1ddc03b802f00aa 0x20345a58af4805f)) (q (w 0x224023405598f6 0x203c02a86bf01db 0x1f9c5a587fb0f32 0xa4c3bb8b5906f6) (w 0x225c2f288da80ab 0x14bc1b4c7e71696 0xa8444b8589060e 0x1afc33e87e71696))) (q (q (w 0x108c44286b90dc6 0x13365ac837b0fce 0xecc46d80db1105 0x19f426683e3147e) (w 0x108c03788850d7e 0x204402a80b10156 0x31ec40681d71696 0x2d641bd87e70086)) (q (w 0x156017877718e6 0x28fc0be88db1239 0x13363f38b4b1022 0x133409780df0dcd) (w 0x36c35f867d0c76 0x2c42118a31110a 0x15440b8b65086e 0x20340eb8b4b1022)))))) (q (q (q (q (q (w 0x1f9c021820918f6 0x1ddc6398b5906f6 0x3043154055805e 0xbd417b80210092) (w 0x18c43318191031a 0xc1c06f88830ce6 0x1fec3cc8137025e 0x59419e87b91696)) (q (w 0xdec3f3804303ae 0x12443bb8c7316b2 0xf7401b443780aa 0x1a403782010766) (w 0x48c12482430156 0x35c06d804303ae 0x9440378954899b 0x18c437346b98156))) (q (q (w 0x1ae412583690ce6 0x4d406f81150062 0x20445188817099a 0x2d641bd81d71696) (w 0x124401787770086 0x10dc06b80db00aa 0xecc01983ee86d3 0x1a403781350402)) (q (w 0x2c405682490496 0x10dc06d80d706d2 0x204401780550922 0xbe5af804303ae) (w 0x2e8202ac307172d 0x31cc5ac802f06e2 0x3640be436983ae 0xbc1b883690c72)))) (q (q (q (w 0xbe0eb8c7316b2 0x18c43398b6d1161 0xbc39e43698322 0x13360178758886f) (w 0xc442f284c90e79 0xcbc5e246b9860e 0xdac1b68638865f 0x177c17585e486d7)) (q (w 0xdb62f4881c85d7 0xa8444b80891509 0x227e15088ae9107 0x2cca457cb5f1665) (w 0x4f40a1491d8706 0x1e643bb8831031e 0xe0c3dc8b4b0ff6 0xbc3ac83630c12))) (q (q (w 0xc2432c873d11c2 0xa3c4738311061e 0x2d643f382a11182 0x14645a58799101e) (w 0x2d641bd87b9043a 0x10bc00d4143915e 0xdec3f388c111ce 0x1e644078b590eee)) (q (w 0x23843108b4b0ff6 0x1c7c151828f0cb2 0x22bc3dc821d0286 0x10da00dcb590706) (w 0xc120a1c7590622 0x2d2c39e89770622 0xa845af87770f72 0x2ce221bcc4b0fce))))) (q (q (q (q (w 0x4e410a896312c2 0x140c044818f051e 0x17a43188881102a 0xbc3ac86430ce6) (w 0x20445a58b99086e 0x2d7c3bb801b1026 0x10de62587e70542 0x1cf44bb831110e9)) (q (w 0x18863bb87b91696 0x13c221bc4371039 0x4e44b148318862 0x28642078c650766) (w 0x19cc10a82530c62 0xd9c32188e71236 0x2cc415088111696 0x54c45648af8a06))) (q (q (w 0x22bc3ac81db12ab 0x207440885e9102a 0x188400d881316b2 0xa845af84371662) (w 0x6e61c8c4b0fce 0x20c42c385f91039 0x1ba400d880d0862 0x1c7c59880470d7e)) (q (w 0x312c3f382a1086e 0x1e644078b5f0eee 0xa3a00dcb4b0ff6 0x25dc46444318b7e) (w 0x18861bd87e6886f 0x1ee45a584370eed 0x147c52c85d6886f 0x199c331888f0dea)))) (q (q (q (w 0x22be169860a9063 0x25ea4f0c23b13c1 0x2d2c3f388db10f6 0x76c511487b8b9e) (w 0xe4c1b3814294b3 0x50e3dc8b4b0722 0xc44642875113e1 0x13a43ac802f0e7a)) (q (w 0x1fec3cc880f09ca 0x30143bb49f18f72 0x2a165a589e309b6 0x164a599c61d09cd) (w 0xd4426c4b399462 0x98426d4b5f8b4e 0x26ec2d8426186aa 0x205415b84ff1412))) (q (q (w 0x1b242f482f30a3e 0xe3c10e86730cc6 0x15142a788db1026 0x20443dc8b4b0a9a) (w 0x6c40b881d1872 0x197a2a7c7e70a5e 0x2f415e82130d06 0x87417982f70a3e)) (q (w 0x17a440a8a770d07 0x29de36486630b2e 0x140c4ba8a091375 0x9d456d49bb8a86) (w 0x147c16784ff0c72 0x26ec409821d0d06 0x198c29785971022 0x19cc2f488150d92)))))))) (q (q (q (q (q (q (q (w 0x207419e8b4b12f6 0x9d61b887590fce 0x17a41a58b471029 0xc442f1873d147e) (w 0x153c13a830711b6 0x30e440887b90fce 0x2d6400d8817103a 0x16e4341427586ae)) (q (w 0x21dc30989450bae 0x2d641bd82748697 0x132456b880c84eb 0xc442f1873d0922) (w 0x20743dc8b4b11b6 0x21ec3ac454f8fce 0x151440d836b06e2 0x205c5ac881311e2))) (q (q (w 0x16d4297881d0036 0xd2c33b436b84ea 0x2d2c3f388db071e 0x30e42cb833d0f72) (w 0xdc640d8b59103a 0xdac1ab852f1896 0xa0c206857a86d7 0x170431c83b304f6)) (q (w 0x20541b5854d0a96 0x30e400d88171022 0x9d61b6827505da 0x25ec2dc8a770ce5) (w 0xcf43dc8b4b10f6 0x14bc5ac881d1872 0x21dc5a142838fce 0x24a4339867714ee)))) (q (q (q (w 0xa0c3ac802f0e3e 0x30e419e87b91696 0x1f9c2978b59103a 0xbc494871e8507) (w 0x21ec37f87590cfa 0x20743dc8b4b0bae 0x2b6a176c7e70a5e 0xd2c40a88130a06)) (q (w 0xd2e2cb86770bd2 0x24a44bd84cd0e3d 0xd3c16086390696 0x2d2c17685b50506) (w 0x207461c833d0f72 0x1f9c297801b102e 0x3040a2428396b2 0x6340c882f50092))) (q (q (w 0x175c37f863b0cd6 0x25ec54486290bee 0x5161c78a870792 0x12401085b90e05) (w 0x64417a82f70bae 0x18c43318877031a 0x25dc0a286730cee 0x203c1c187770506)) (q (w 0x1ee45a587fb0f32 0x207461c8597067a 0x1f9c40d852f16b2 0x1a0a0a2cc4b11b6) (w 0xd842fb88310df6 0x17a410e837106ca 0x204c1bd87e711b6 0x206c0a2822d0a8a))))) (q (q (q (q (w 0xcf43dc8799101e 0x205c40e8c390b2e 0x5162978b590036 0x197433e8a890725) (w 0x2f434182bd0da2 0xa0e10e82f705e6 0x2b6c33984ff15e5 0xd8431c838f04b2)) (q (w 0x84a176cb4b059e 0x19cc28f83931772 0xa0c3338663111e 0x2d2c3cc880f05da) (w 0xa0e2ab821d067a 0x1d64176c3f51541 0x20442f1854f147e 0x147c36786bb16b2))) (q (q (w 0xe2410e822b09fe 0xa0c18383110e7a 0x14bc0a2854d11e2 0x205c61c8597103a) (w 0xd2e5ac87b90036 0x15dc2bd8415050d 0x170431c83b304b2 0x1882143c8110b86)) (q (w 0x2d6461c82870696 0x205c2a5854d04ea 0x2cc2143c01b028a 0x17a440a434b8706) (w 0xa1e40e828706d7 0x94c2b484d506a9 0x147c36886190516 0x2a7c52984ff0a0a)))) (q (q (q (w 0x186463143718582 0xa0c368830f0612 0x13fc282851f0aae 0x87419e8799101e) (w 0xa0c56d836a8507 0x2f2c13182a90fce 0x23c410e83710c72 0x165c40887b90a82)) (q (w 0x14bc5ac881d1872 0x162c125829304ea 0x51400d8817050e 0x9d61b68814828b) (w 0x30e44098503145d 0xa3a141c275028a 0x2204141821d123a 0x83415981430ce6))) (q (q (w 0x2d6440e87b90412 0x50e62587e70526 0x4e4598861718c9 0xa1e5a583550706) (w 0x1b1c36c8929169d 0x22043a889450ce6 0x224c329822d0caa 0x87414382531796)) (q (w 0x20445a58799101e 0x205c5b2871f0526 0x140c12085288553 0x51461c88130506) (w 0xd2c473428384ea 0x2d9415483570567 0xa4c40b881d1696 0x165c0a1821d0fce)))))) (q (q (q (q (q (w 0x155c5ac801b1872 0x1ee41418c4b04ea 0x9d65a582b28287 0x1794406849109dd) (w 0xbcc40d83070d72 0x196430986bb1146 0x16fc14785fd0caa 0xadc1608b8d04ea)) (q (w 0x1f9c141821d0286 0x1ee45a582931896 0x205c40e8c391022 0x50e0a28b590036) (w 0x163c40d830704b5 0x205430988a305e6 0x207414785e90caa 0x6c40b891d043a))) (q (q (w 0x1ee40a1814516b2 0x27c4278425b856e 0x2d2c33986b5110a 0x281c20e4275903a) (w 0x1c3c0c781910522 0x17a413a86311102 0x108c21f8777101a 0x1c7c48e85930706)) (q (w 0x96c14a829f0536 0xcf45a587fb0f32 0x207400d881716b2 0x1ee410e8143028a) (w 0x239a12dcb590c42 0x2d2c049829f0b7e 0xc4421b4093843a 0xbe01783830e7a)))) (q (q (q (w 0xdec3f380930e3e 0x13c42fe84e90eb2 0x2d2c35f85930846 0x2d6400d8817103a) (w 0x1ee410e8143028a 0x1ee40178b588127 0x1c7c14f8430805f 0x18643dc821d005e)) (q (w 0x1c7c2e08b38805f 0xc1c46d829f0bc2 0x1d641b3897b0722 0x20445a587e7005e) (w 0x6c40b881d1872 0x24c33e8143028a 0x2032017cb5906f6 0x5140a1802f1682))) (q (q (w 0x2a12017c01b102e 0x205414388e10ac2 0xa3c2f483570cb2 0xa7c2c7807d11ce) (w 0xdec3f3802f0e3e 0x205c40e8b4b04b6 0x50c0a28b590036 0xdaa017c7b9043a)) (q (w 0x205c2c7881d0aee 0x24e0a181450036 0x24c57485030a4d 0x50c01788130b26) (w 0x6c40b8c39028a 0x19cc37a89848037 0x111c4ff804c805f 0x1a9c5da847b074a))))) (q (q (q (q (w 0x13cc35a85f10e1e 0xb7448a40938776 0x47411c801904da 0x64408f8393016e) (w 0x51660d84208287 0xe3a11cc0e71499 0x21b41c741438286 0x1d840d187f084b7)) (q (w 0x1f8418987cc84eb 0x1e140098a5e8507 0x2f943f442878f8e 0x120422f84488553) (w 0x2f743ef42b388fe 0x135a1a5c38305bb 0xd0c48d436b8906 0x322c1c8436d914e))) (q (q (w 0xdb41a0834906e3 0xbc41c343418112 0xe1e150834086db 0xb721d2c40d0821) (w 0x104099441186f6 0x10de4be84408863 0x314a220c1db12b9 0x94c45b44478752)) (q (w 0x263402386be899b 0x2b62293c0890542 0x1a742ac454f8622 0x201c3d58089008e) (w 0x228a2acc0131072 0x29d22b0c31312ce 0x722bbc3110352 0x13c427983d11666)))) (q (q (q (w 0x1aec147841f0136 0x19ec440870f0c3e 0x7621686730cf2 0xfca054c0a903b9) (w 0x109c441869300a6 0xbda04cc099163a 0x323a0eec0e50622 0xe4c339870f0132)) (q (w 0x31d452f40998542 0x6a415443d181ee 0xaa6613873f0ef2 0x1d22213c5e71059) (w 0x162e3a6857b8bce 0x163e3d281df149d 0x1d7c39283670b95 0xe422dfc7ef1092))) (q (q (w 0x161430bc7f3172a 0x18dc31886e30ce6 0x215c15087f88c43 0x1b9c4768b1c8c53) (w 0x2ddc56788268c73 0x19661f28c908ca7 0x1a0e3ec85eb1091 0xce2349ca9b11f5)) (q (w 0x17043b68b3d0986 0xce6103820d0556 0x1ae61078b4d0461 0x8f237dc42f083d) (w 0x3ac23f43d587aa 0x7d23acc49b0e3f 0x11144b641f5819e 0xcac51f84308edb))))))) (q (q (q (q (q (q (w 0x4ce64681328863 0x13ba3cccabd112d 0x126427947b98932 0x1f9e07286e68fbf) (w 0x254a406c3bb13d1 0xdec3f8480f90ee 0x9e628a82789023 0x59c3c787cf0c55)) (q (w 0x4741a180490032 0xe3c0c880b7023e 0x1abc33e863b0c4e 0x39c0d4896d08fa) (w 0x30c449d88e68033 0x11f463f86ae816f 0x18ae1c08bce82cf 0x204e15683330731))) (q (q (w 0x1d5c3b981a10e35 0xdec5e7475798d6 0x542f488ba902b 0x205e2f487f0802b) (w 0x17a43fc81b11059 0xebc1d8481b97de 0x78e0f188128763 0x2eaa366c1c90d99)) (q (w 0x6a42a7481383be 0x20c628589e08a9f 0x10da157c1d7055d 0x7ac47444378756) (w 0x149e0d8852690db 0x16f200ec07d0039 0x173c068438b8716 0xeb61d6844681a3)))) (q (q (q (w 0x10da152c1ad0549 0x4142184437875e 0x760dd801c8863 0x22b20ddc8170ff1) (w 0x206c0ce8b6f0c8e 0x20545e7838317b2 0x31242f48274888f 0xe0c5ec844702a6)) (q (w 0x29e213acbcf102a 0x3dc00d8447896e 0x20d45aa87270b96 0x4e43e18b510e8a) (w 0x1e414f83708b7b 0x29e44dc801a86e3 0x22fc33984910c62 0x19c05748178722))) (q (q (w 0x63c0b684f100ee 0x19ec318862f0d76 0x63a033c6730cea 0x102434340af9362) (w 0x13bc278846907a6 0x18bc35a816b02da 0x2a2405786330c62 0x19c1c7830903fe)) (q (w 0x205c14982950536 0x13a41b88727007a 0x20cc3d185bd104a 0xd9c5a887451006) (w 0x4e43e181530ec2 0x123c1e2850480cf 0x6c06f8453155a 0x18ac5b789b9031a))))) (q (q (q (q (w 0x12f453c40af84ea 0x1fc4033885082d7 0x5413a862b16de 0x19e5e7816102be) (w 0x16cc22289c50901 0x18d43548b6f0a0a 0x5840af8015015e 0x1f2c07b8139179e)) (q (w 0x18ac03385e902db 0x1cbc19c8ae883ff 0xa8414f862911d6 0x18ac14981ff0a32) (w 0x2dbc03385e90ff2 0x156c04488a683ff 0xf5c50044098c42 0x102429e83a3079e))) (q (q (w 0x2dbc2cb8519173a 0x173c31a86a90272 0x1b5432086a1060e 0xe441b1835f0c7a) (w 0x20f45e781530ed2 0x19cc1c9830f0f5e 0xe8e2f487f90c62 0x139a0b6c62b02d9)) (q (w 0x20b42778997079a 0xe8c24884c9119a 0xd7c187861102da 0x7fc1c8839306c6) (w 0x9d40b5801b01ee 0x54c3b4880b0ff2 0x1ad4339883d0f5e 0x17a43e580af0c62)))) (q (q (q (w 0x57c00a862b00ce 0x2dbc09c8bcf02c2 0x124405c811c82db 0x6c32f8a79057a) (w 0xd7c11781ff0c82 0x39417a839304da 0x1d341888b2703ba 0x9d45b7859702da)) (q (w 0x54c3b487f9067a 0x184c312883d0f5e 0x2bc31886730c6a 0x18ac03385e90f96) (w 0x2f3c0b0815f002a 0x124449b40b98272 0x5b62298a790b5e 0x127428d82a11061))) (q (q (w 0x119c0628ad10902 0x190432f86ed057a 0x3dc5908b69045e 0x9b41af816d0036) (w 0x21741898393071e 0x184c35486730172 0x2bc31a863110ee 0x1da43e587af107a)) (q (w 0x18ac03385e90ff2 0xcf413a8b6f0b2e 0x57c00a81530272 0x1762033cbcf02c2) (w 0x19a057c47d1736 0x1f0a033cbcf06f6 0x269439740b996f6 0x1fe4189883f148e)))))) (q (q (q (q (q (w 0x7fe1bd80f702db 0x304c0ff8c0d0e99 0x7fe23c8ad10922 0x127c3a6837b02d9) (w 0x3dc23c84911826 0x176401082d482db 0x8be0248b2113ae 0xc4c136c37b0ff1)) (q (w 0x26e452f816d045e 0x1a9c31d866b0dea 0x111422781ff0d5e 0x2dbc2cb885d09b2) (w 0x19c5e7833d04ea 0x5b6405862b0172 0x2d820ffc40d09e9 0x22444c422f8112))) (q (q (w 0xd8e03384d885ab 0xa4c3148a3112fd 0x2241e888b1138a 0x1cbc3fc883f01ee) (w 0xdec3fc80f70b96 0xa7c64a43a3979e 0x18a41558260879b 0x94c1e6872f045e)) (q (w 0x113c1d1835706aa 0xdec3fc8363088a 0x2f3c13a8b6f02da 0x18ac05c80f700ce) (w 0x22c462d8b6082db 0x19c5e782750112 0x8be31580b901ee 0x2c0c4bf83390af9)))) (q (q (q (w 0x175c24e853a84c3 0x21b42fb80af0db2 0xc4c1c78b2113ae 0x2dbc28c8261109e) (w 0x2e407b8bcf067a 0x212c2f487f11066 0x18d4354861310ee 0xf42130c6310ce6)) (q (w 0x21042d984450776 0x2dbc0c882610a0a 0x18ac05c80f704ea 0xa8414a829b0526) (w 0x5b42f487f1045e 0x8be5e7837b0112 0x1c9c5e783cd1021 0x3dc0b685e9045e))) (q (q (w 0x98613a862b0172 0xd5c1bd85cb0fe1 0x1c9c130825306aa 0x3dc0338bcf045e) (w 0x5b42f4862b0172 0x6c229836280cf 0x19e5b7862b00ce 0x21720b6cb791059)) (q (w 0x2f62117c84f0bd2 0x19e5e780670706 0x1bda130c5f10f9d 0x127c00c42758932) (w 0x5be0b780dc8033 0x1dba19ccc930321 0xa5441843639122 0xf3645987b88747))))) (q (q (q (q (w 0xf3e3b98779071e 0x1c0a204c0f718ed 0x275c1af80490042 0xe3c52f89b91642) (w 0x8633e863b0cd6 0x23e21afc1e109f1 0x1e1c3c1877f15c2 0x7544f644678eee)) (q (w 0x23646074469959e 0x1f643e8807d0776 0x17ac3e944e78e32 0xeec31c451b905a) (w 0x156e24d898e8a7b 0xbfa2becc2b0fa5 0x306439f42ff8b82 0xb1c2d945bd97d2))) (q (q (w 0xaac04742c788ae 0x115e1688702811f 0x1e1a310c82b0fed 0xa0c3d9436386c6) (w 0x1fcc18988548507 0x3f4617462b8f8a 0x197e04487828c83 0xd643aa83670fc5)) (q (w 0x159413c856a86b3 0x107c36588f884f3 0xbe446384808ceb 0x1f0407b877e8d43) (w 0x1c9e34c8b1c8ddb 0x1f5a3b0ca830f95 0xeac155843d16fe 0x2ef4372443d8a96)))) (q (q (q (w 0x6e439046e58d06 0x1a06340875b0fd2 0x1c863a685eb0e6d 0x12aa3bbc3850b05) (w 0x241c240445f88be 0x20f42f587d48957 0x140c28e86828f47 0x2b223e1cbcf09fe)) (q (w 0x15f6390857d0386 0x2ef45ac84b910bd 0x2f3c5f083b510fe 0x1f461fc8a108973) (w 0x2d623f8c42b158d 0x8544a38523177a 0x237c23d48118d06 0xdfc2c1481789da))) (q (q (w 0x20ae19a8720904b 0xcd439081ab1049 0x23404586f8904b 0x52c09180d70336) (w 0x2b7c03b8a549067 0x20cc0bc835704f6 0x11403682a1043a 0x1cbc3d887610296)) (q (w 0xcdc19583310b06 0x1fe42be81b1038a 0x2b1c5e7819d104a 0x1c82412c51b060e) (w 0x217c5ac48338656 0x1f3241fc3b5177a 0x20ae0d881ab1056 0x152c21e85c30bbd)))))))))) (q (q (q (w 0x10ac3ee484f97c2 0x82c10787d690a3 0x6c4564485f8422 0x1d8407b896d1056) (w 0x1cba436c3350656 0x21ee3fc88f317e2 0x1f343aa8bf10e31 0x6c40d7887b0bd6)) (q (w 0x21ee0c1851b034a 0x58a441cbf509e5 0x108c20c807300d6 0x60c436887b1106) (w 0x15e45f089fd0a36 0x4e426b8445152a 0x1ae5e783f509b6 0x1c413b8b470ca5))) (w 0x15e41fa84230832 0xe3 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696149510),(6,1026919682631073927),(8,1026919682631073959),(9,16241279009),(10,128652659474566),(12,460550267830307604527801688089),(13,14362787926),(14,794787731945670116479890292753),(16,589388002770738417019819339684221330645021),(19,72846304000435343800713398),(20,127004197232670),(23,1020135437826175646525613670425),(26,9150422813659485626426),(31,55616823422433217888854151),(35,8782530966338704686186579215245326),(38,12323911287394498347078),(42,6825804267362915459104),(43,1117024664621293736),(46,1117015867252736089),(50,15906463915),(51,1917106),(53,5050874650411177009178039615676447),(56,1058469071493111889),(58,515044717463179285298995609736),(71,9187564032777396666511),(72,963870386419859607),(73,155185875094005305429377068496044394020887),(76,2292174749659604364762822614450207),(80,63172277740117775260721295),(84,7711585796857854591121),(87,511841506800300719987525046715560516452374),(91,594258372276902562681422340110),(92,15704965174),(95,56831271426894235268499945912483201058),(97,34457485285851971472023562),(101,102266997989527),(102,116009685147786),(104,1035928528602734689),(105,75263602214811197378969750),(106,63475173277808086433841299),(112,16241279006),(118,1072086299601892661888010158111),(125,716156463526002742),(128,1085495067303846033),(129,972895731106177177),(136,4464548965583463874585),(137,1504258906900848657),(148,4401797920247394928487996469682316),(152,65288783476248604570755222),(153,75263602169775199091867796),(160,117570471193471488694116358),(161,239478555724302879372056982676053456799775627191435274),(162,12323397936959958736910),(170,8855279415932480438384),(172,972895731106586825),(179,3247018815222586794006),(181,1121529912307687559),(182,15705309280),(183,7822230223706865705106),(197,299598114081900267279946555406),(217,711654513233231905),(221,15705047104),(224,1008911879848984609),(227,65288672696703320975310984),(238,11437274089914821238809),(241,869298093518168209),(249,74962256293718157952106630),(250,806238351946498182),(251,98416089710726),(252,124804368777350),(254,309519165886895823173596872718),(255,123709555318987),(256,92918531571846),(257,95117554827398),(258,99515601338502),(265,194621209395299),(272,10847144912192706764806),(273,1058472916629209118),(276,16309371093),(277,9187577560622870315190),(279,16644915320),(280,1121528813870252205),(281,1026919683100868776),(282,7302553858654636807934968194465862),(284,26297162157915291007524878),(286,297137347494716231541116469282),(291,1612345848116207671),(299,10994736881380184383498),(301,19647258430245742634549270),(303,102266125508746),(304,12483125315),(310,12550373440),(311,212523165492200682788326650029407069528578917757329434),(312,4169401058205087760416),(313,72846488553454369890631824),(314,36574286124867380379582496),(316,1058470170803470504),(318,73450766964290252902662348),(319,720663362091008142),(320,7674696810111240904840),(321,9150449853955188408377),(322,9187564044875917443254),(323,86447125146319662665621518),(334,1657391190910009385),(338,4169256925422543880209),(340,1008911880251703329),(341,1121528812594897041),(343,616566985314505793359047762065),(345,103375628089502813068115986),(346,1080969476101775532),(350,11289920815357093109778),(351,10551785325185745502233),(353,1121514518809747640),(354,133605830877331),(355,1094498968694907027),(356,837769598330101906),(357,1544791303614152742),(358,16242098381),(362,189172077218226198),(364,6715331001493094449206),(365,931043344219167655751412547668),(366,16241868914),(368,1504264404458881038),(369,851282596369686674),(370,1008911880251637793),(373,75264192533143952200892568),(374,129206375112861),(375,5903665253401217884300),(381,102266997989522),(383,75264598429080764441837767),(384,9187573052624995147992),(386,2398328957551801262102),(401,2434136757675242939008448914014232),(402,1121521114201645228),(403,869296444452053046),(404,133605092581515),(407,1121529913448865973),(412,34155733405747540530479118),(416,292766414593589279),(421,16241647730),(428,102265050898493),(429,1053928081825734717),(430,7084252354570109820987),(431,123709555220637),(433,9150449851754554531870),(436,67128042189048957772373294533440618510),(437,119311441674439),(438,105565599809591),(440,2398346963154150572049),(451,508942495980453919),(453,34712057819312087065533747433496562255796153753634),(465,277330306866150151540777033762),(466,7564079388915934544008),(467,14499591248083033849922),(470,118210990121095),(472,1085496718383653069),(475,436896997509955606),(478,12027736550504451858438),(483,1040455773099180175),(484,96723215973969593341706272),(486,11843354684208932642848),(487,37222278495847171376844260680000602142),(488,26297162157928485549760526),(490,297137347494756763937762803746),(492,13577348635934797389889),(496,100066161770511),(505,1486246156249423882),(507,15705194635),(509,1657386792527863873),(516,12618036865013211652127),(519,129207784546474),(520,16241926258),(523,1080963972637270070),(531,15033327712),(536,616563055863014316976903454855),(537,1085492869623087313),(538,8412728725739240947857),(539,1080982672120619165),(540,1292586425275514912),(541,1026944424327389329),(542,9187564026730955309201),(544,123708548292761),(547,1094498418938814599),(548,1522279351851835410),(552,14295490707),(555,282270278373169389826809610246),(557,133056679297229),(559,103972048137830297382748184),(563,886440030384621484789832400926),(564,58336611296578067346628638),(567,9187568552323835429075),(570,9187577560622870315189),(571,9002984002601855721625),(594,1585333595798052896),(597,12618482758210296528918),(604,1121523864054480967),(605,1026940026482163865),(611,1026944424662892697),(614,770159521711915022),(622,106392187177827743641632797),(624,123315045737123898500644930),(627,569517102465461685009051500566),(638,8412728725739174199456),(640,4316799350066922192914),(642,15705358563),(643,16242229475),(644,3579060201952221806617),(647,47153494035810483368894497),(649,62476231120297846563851675032787419202),(651,1117026313418735794),(653,15033909344),(656,1612380482799722566),(658,4169401060403439722521),(659,279804675603069025610186899487),(666,2454431560583041301546289728946210),(668,118211527385238),(669,13282160193960348811304),(670,3800421133035826831382),(671,13282196226605859799080),(679,2398324453952106733582),(680,1121515067961442473),(681,1080992019110232232),(682,1117024664621220008),(684,599200459920898706104090230815),(685,29319661219452239766355993),(686,194069171585038),(688,36572404367797585294180384),(695,1292595222442418224),(696,157232243359766),(697,13429788191944845393964),(699,2398324455051618361358),(701,133051108532248),(702,8265006138415116984353),(703,131957301805228),(705,12483543070),(709,16241590296),(711,1121521666641600657),(714,1121529364297220297),(734,8264852999535111446559),(735,69520318880206195565781014),(740,133053457252406),(741,292766963208470545),(742,3800277004654282457102),(761,2515301073221988146218706173182010),(767,7627097172625338603273428251639856),(769,14351864145614343323654),(770,1008893738108371040),(771,14499438098204019736582),(772,14315123789751604543522),(773,2312442300355490579888528234397714),(774,14942159955973048975366),(775,15089733908562725388294),(776,15089887040847405711394),(777,3449143),(778,3837386676579871416342),(779,96722920871102612439957536),(780,3547439),(782,3350793),(783,3481873),(784,9150593972440189042721),(785,3547409),(786,3449113),(787,3547417),(788,131954281250865),(789,9150666030035837517881),(790,188030850195478),(791,3416349),(792,3383583),(796,333304857480126486),(797,3547423),(798,14499591230488700059682),(799,14647165183078376472610),(800,64986551913254707258335368),(801,11806479219254303653917),(802,3187043),(803,16309330098),(804,3186983),(805,3186987),(808,7121262966551994310710),(809,131956428898385),(811,3481903),(812,1080992018707652811),(813,4169432579003291844622),(814,3186995),(815,131951999451151),(817,3383607),(818,2029367051181713702926),(821,3547447),(822,1117026313418997970),(823,931005871798895159290219675704),(824,58034269170230913495998497),(826,36574175471417937675730958),(830,3547457),(831,14647165200672710262850),(832,1008911880117420065),(833,15436562534),(834,3318091),(835,14942313105852063088706),(836,15052993570294320398402),(838,3187019),(840,2908499),(841,47757882753264755734208534),(842,3023183),(844,3481935),(845,3514703),(847,3187027),(848,26297162157928486757777430),(849,3318105),(851,3383639),(852,3449175),(854,3514711),(856,1035926881885814886),(857,1089951383434608754),(860,9187573055923462873261),(861,3514721),(862,129206643695786),(864,1080944184179867760),(865,7489693363494260523022),(868,3383655),(869,2941263),(870,716158662347989131),(878,65288783476248604570755208),(881,3481969),(882,69520097285064840721391698),(883,157232310509590),(886,8486322015906839584791),(887,8892389092256384262289),(888,157782737469454),(889,4169401058205691543583),(891,36574286124867380446691360),(892,1080993112984207494),(893,1504264402646474766),(896,67707852753721205614714937),(897,282270278373146871828672757766),(898,133605831123122),(899,2951812335760220307470),(901,3416445),(902,2730433392477196206094),(903,3383631),(911,12617969311017995788313),(912,12483493912),(915,233651187531807),(936,123617277192009961460531234),(939,864778000343892001),(940,12618009843414642122777),(944,12483739702),(947,1116978477548707933),(950,63774084003459423694700566),(955,12483747870),(960,8634085138376321482785),(966,819735405792378934),(968,837749804301860922),(970,864771402066083904),(972,34154552733074675485425696),(973,14315123807345938333762),(975,1008886590141939808),(976,123709018054801),(977,1523813),(978,123708816728209),(980,1042418959786412277015595376678),(982,1261651),(984,98967590600828),(988,12987052816778924843040),(993,13208963256292542840902),(1000,1094503916496986251),(1003,102266662387880),(1005,15704998013),(1007,12987052816778589241376),(1011,1288059732145463321),(1016,131953878376529),(1030,3800421122590466367502),(1031,15532703509395867631641),(1032,108207347303641405067419746),(1033,8301958157414907936913),(1034,1917121),(1035,29319845722928921512116294),(1037,1053965470992179231),(1040,1008905284121591904),(1042,41377089701768275930340788033372872737),(1045,75262495293025347348733983),(1048,277330306866150144393750085666),(1049,1121498574213275672),(1055,1094501167785263175),(1061,16108044400),(1062,10588822942266880737311),(1063,9187564034978299199633),(1064,1080966171660525626),(1071,1876154),(1072,105562780868657),(1073,1504264404458881094),(1074,1026940026280878283),(1075,1360149212691685393),(1076,2941249),(1077,2629919),(1079,26599578080260235488075790),(1080,4464580488031405129753),(1081,2941215),(1082,19647110820264355939139598),(1083,3449209),(1084,36574286084320138514333728),(1086,3088753),(1087,1094503917638443206),(1088,3383599),(1091,29319698112917294823981070),(1092,4169401060401896218646),(1093,614091710584585833374241325254),(1094,36573843430029008950460454),(1095,3481959),(1097,1360143716006101034),(1098,8744526868602383892494),(1099,1441214007528063008),(1100,1549697656571709014030),(1101,8412683683694915035271),(1102,14094164125),(1103,4169256924873257902105),(1104,1094477525801844870),(1105,11437526296992653131814),(1106,37783101119884235198775334),(1108,10551974489564368805902),(1109,1121529912979284173),(1110,125359426371738),(1111,2312442301262406305528384630046738),(1112,19647258394216945615552526),(1114,1445708812874547232),(1116,29319845686869884500394006),(1117,80273610948732),(1118,9187573055923462873301),(1120,4169256925423013724174),(1121,2629943),(1122,19647073926779507122053142),(1123,2810167),(1124,2066283055127843823638),(1125,2810143),(1126,26599578080260235488083990),(1127,3088727),(1128,2547999),(1129,151046518514938761147261861910),(1130,1292563332980850710),(1131,2810191),(1134,9150593984536427307062),(1136,3514655),(1137,9150593972441799458873),(1138,1094504467595583658),(1139,2398346971950713405454),(1141,1121524408642306150),(1143,4169279430226541232145),(1145,1008893188419584033),(1146,12322934004627232448586),(1147,123709018071185),(1149,1771058585456223633422),(1150,15771885707),(1151,8486340030308973068315),(1152,3579060207452397232153),(1153,4612122915974116933661),(1154,1441187618644819985),(1156,10335445067),(1157,118211594018951),(1158,1116998273120780461),(1159,68916704763853643288092822),(1160,1026938926702100680),(1161,65289669010057027776749704),(1163,1693488165703065656),(1164,9150639008432972570679),(1165,2398346971950981840910),(1167,1116976274834137143),(1168,14094393503),(1169,13872496542762075086873),(1170,1612345298024710199),(1171,129207784136843),(1173,118211057508499),(1174,1445686270402904086),(1175,19647258430258388293386262),(1176,14429937811),(1177,1396172513092231218),(1178,132506722107441),(1180,716157562165182588),(1181,131951059542065),(1182,136905573990505),(1183,279807093713012228540345278546),(1184,1116998272919207993),(1185,133605092835482),(1186,3449191),(1188,118211594494102),(1189,1026944424662982860),(1190,972895730636382358),(1191,1121521666642092236),(1192,8966176093294126874824),(1194,1026944422649266333),(1195,8966198612941531087050),(1196,9150598488137598763160),(1197,136905573728361),(1198,15101141152),(1199,133605160050838),(1200,15772262554),(1201,16309199002),(1202,136905573990569),(1204,819734300642762767),(1205,118761685827607),(1207,10551929440923711389721),(1208,123708817023121),(1209,127007620407462),(1210,1099011915513651410),(1211,963870386419859479),(1212,16926990841650492131688462),(1213,11806479192865420607517),(1216,1544788004408262688),(1217,29319698144468883111936022),(1219,2434166482744992868098160277864488),(1220,9150593984536695742522),(1221,1080969470195408960),(1222,1585329197751697440),(1224,1292563883072307222),(1225,16926990841650492131721238),(1226,26599578134303431016497166),(1228,1657386792527921249),(1229,26599578080272879938953242),(1230,36573216146123571549315086),(1231,122408351372412926619615298),(1232,55616491349509745386070151),(1233,129206173646947),(1235,1035946675981140168),(1236,4612122915974116999197),(1237,118761685926023),(1238,105563719991311),(1239,15101198369),(1241,136904298914000),(1242,15906521293),(1243,1540287703315832914),(1244,10551929453568162258970),(1246,13208413754460270772294),(1247,1121523315976634537),(1248,79173159493713),(1249,1121529913046130869),(1250,126452159406151),(1251,9187564043226314358984),(1252,106394401431145632039141408),(1253,129758143275051),(1254,15772303565),(1255,1121529911972389045),(1256,7084252339176946802713),(1257,1121530461929537689),(1258,108208048433055081740124230),(1259,11437373169657520209951),(1260,9150666051479267508390),(1261,1121528814205984976),(1262,1288047087694594065),(1263,11806425149669825052697),(1265,13557522591),(1266,7084234306634415071249),(1267,1720395),(1269,118761685950614),(1271,931039717331005828323848421448),(1273,1040450275608436886),(1274,132506990485703),(1275,132506990485680),(1276,1085481872358776937),(1277,74962366992199753001500882),(1278,1094503917571096749),(1280,103375628089503363965288518),(1281,9187564043226314383574),(1282,15771869323),(1284,132506923581645),(1285,968389381894381703),(1286,188571613446158),(1287,1117019159747502185),(1289,15772115083),(1290,11806479221453327106080),(1291,15772434571),(1292,127008761258150),(1293,13098692552888808996934),(1294,118211593429015),(1295,1040450275608019079),(1296,11437508310082001494038),(1297,1085492869622661273),(1298,8855495625551522644155),(1299,1085492869623111840),(1300,1261643),(1301,1040450275608092807),(1302,6774587281134231325916529580097602),(1303,1044962122311057576),(1304,1085492868750647441),(1305,1121521666105204940),(1306,102266125508763),(1307,8670987640872774353051),(1308,1040450275608289415),(1309,1062978719843827884),(1310,1044962122311344342),(1311,1121521666105114777),(1312,102264782872600),(1313,14094147731),(1314,1080993118353195178),(1315,292764764185214993),(1316,75263602025646816876478609),(1317,132506721067057),(1318,26297162157915291007500302),(1320,1040455773099180166),(1322,53199119357155448965939336),(1323,136904768684089),(1324,1085492869622636697),(1325,124806650757288),(1326,1058470170803519626),(1327,10551929453568162258958),(1328,1080950778497736734),(1329,1121529913046376658),(1330,9187573055923731357912),(1331,134156727894231),(1332,1085495067505270953),(1333,1117015867454570701),(1334,9150634522432981614804),(1335,16308740243),(1336,1121523315305160857),(1337,9187505471138766872729),(1340,133605160050823),(1341,2150183023526277184971203076702218),(1342,123615100178952994481725446),(1343,1116992773347090489),(1344,1094503917571096746),(1347,11806479223652350337056),(1348,14315123796898967068706),(1349,14905419607257672720418),(1350,819754099772031030),(1351,133605831155925),(1352,1094503917571219669),(1353,12654903332112488210463),(1354,1654931),(1355,4169401058205691543566),(1356,7121294492848293650486),(1357,10604380175),(1358,73450914551760238665187532),(1360,13557522589),(1361,136903225057464),(1362,972895730300936330),(1363,98416425255046),(1364,8966135548799832473746),(1365,1896081971361939512),(1366,133605831139506),(1367,133605831139509),(1368,1026944424326979729),(1369,8966135551548611543186),(1370,1040455772025569414),(1371,123709487841433),(1372,1080966174814453809),(1373,11031603344631304355874),(1375,1504313883556061254),(1376,1035951071812124711),(1377,1121528813870399654),(1378,1121528814205796553),(1379,16107651184),(1381,1657386792259026961),(1382,9664159760),(1384,12617969311018801094687),(1385,3800425643782279782425),(1386,13208413754460270772262),(1387,12987070831177165439005),(1390,1117019163639873575),(1392,1035914781552861214),(1393,810742502202261534),(1394,864790096045736000),(1395,26296202859679909463449614),(1397,1288077326546100249),(1398,1094503917571063974),(1399,1035945574924869696),(1400,1094503917638443174),(1402,1585329197751664672),(1403,8892375604000980631728),(1404,8966153565944704819334),(1405,1085494518957547689),(1406,8892141388778314014750),(1407,3247018815225808371782),(1408,123709554942105),(1409,1121528814205984944),(1410,945858186933665938),(1411,1085492869623120084),(1412,9150548933144977547322),(1413,14094393501),(1414,963853886832238615),(1415,16309215386),(1416,1094503917571219657),(1417,7896044219949998620695),(1418,963870386016215063),(1419,8486186851288941322263),(1420,3800421136335905357838),(1421,1008893188151312417),(1422,183623408467999),(1423,1504258906229653535),(1424,11437373169657520111647),(1425,123155906297871),(1426,1441214007528095776),(1427,11806208974138932191257),(1428,216193674982449174),(1429,131954281414705),(1430,8486213926217247629345),(1431,1504258906229702670),(1434,91284894117785883143143462),(1435,56825306493165181198278795),(1437,16308986003),(1438,1121530463808970936),(1439,1121530462734844057),(1442,129758144340138),(1443,132506923409578),(1444,1026944420635943057),(1445,14362001441),(1448,2398346975798534291481),(1449,123709554925721),(1450,125359426314385),(1451,1121528814205984849),(1452,14362820694),(1453,132506251952273),(1454,132506251927697),(1455,134706483388595),(1456,1771076599854733115406),(1457,8966176092743229816966),(1459,1121523314298642585),(1460,26296202859679909463449626),(1461,1058458625931321514),(1463,1982698),(1464,1612345298024849463),(1465,9187573052623585460403),(1466,9187527987483609186358),(1470,6715299469142836846608),(1473,534854175943384603354314457224),(1474,1085496717980688557),(1475,1288077324331507737),(1476,1121530462130839705),(1477,8855256872091256086551),(1479,133050571571215),(1480,292766963946749969),(1481,105562780467215),(1486,1121528813870317752),(1487,37783396393906147640672288),(1489,123709554925713),(1490,11806997156850951454752),(1492,8928926761944420720733),(1494,1508723469435715601),(1495,945799904360652814),(1496,888878731603387024313852297264),(1497,1121529912375025817),(1498,8376917447770183825685918350065698),(1499,113643491624268673533354039),(1500,13097638688034136662050),(1501,65289853400915678606860424),(1502,126456320155719),(1503,9187311809207024689182),(1504,65288783422209257534333078),(1505,31133049948863735617806350),(1507,1008911880251736097),(1508,12886425664),(1509,1026919682966642856),(1510,6862891410292029530143),(1511,1917114),(1512,136355146842232),(1513,65289853522512868277403784),(1514,1523819),(1515,128655344189494),(1516,15704768542),(1517,102265185058831),(1519,1982523),(1520,1982650),(1521,1090003616747274445),(1523,711652310518341665),(1524,711654513232846881),(1525,1080990361923018823),(1526,1116976278793887833),(1529,945794406802513934),(1531,1117026313419038930),(1534,7121285486749087408273),(1535,1058470170803527819),(1536,98967590600819),(1537,14362239062),(1539,133605092483211),(1540,711654511353274393),(1541,8855148809893817745441),(1544,8265105217604838694970),(1545,1008923972597653593),(1546,16107069552),(1547,16643981427),(1550,73450914547256639574696136),(1551,16309215434),(1552,15772303499),(1553,569510453225942875412977942550),(1554,12322934004627232448526),(1556,118761685377159),(1560,702640711069343775),(1561,56825306493165181198278796),(1562,8486367051903113371681),(1563,1117026308049682566),(1565,864776896872423488),(1566,15705145427),(1567,133605830647955),(1568,1654867),(1569,864778000343957537),(1570,945854338441560198),(1571,12483543055),(1572,864776898683871263),(1574,9187573055923462799541),(1575,616566986015657720641381187614),(1576,11437526317883373985814),(1578,16926990787607296603275286),(1579,8855256894083166642233),(1580,1035927979517337616),(1582,8486213898726973644817),(1583,12550373406),(1584,1080990366620844071),(1587,8855301925680856956966),(1588,2066283055127843823641),(1590,8264961087019841667105),(1591,3800281511002017882137),(1592,1121528814205796521),(1596,3800277003554099814422),(1598,1288047087694561297),(1601,12323397936960361390094),(1602,123314123386405014953541657),(1607,183623811121183),(1610,1771076599854733115409),(1611,4169401058202872963094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569788,get4 s2569788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b601e837f0d01 0x1da43b183451149 0x404499821d0eaa 0x30ec3408761037a) (w 0xc1c2ee83350656 0x13cc0ce886d025a 0x1abc353866b0d6a 0x1c45de847b102e)) (q (w 0x56c06e820301fe 0x111403585830296 0x124426b8a9509b6 0x146c25e8b590986) (w 0x2f844fe86830992 0x2f3c42f8a3f07ea 0x27042f5871880d7 0x4062ba8c7080e3))) (q (q (w 0x311c0ce814b007d 0x1a6435a8b2f09e6 0x26dc21586ab0d4e 0x2412f8a810d06) (w 0xfe5e783f516b2 0x311c4db842b1419 0x1845408683177a 0x2b1c01f820102b6)) (q (w 0xcdc5ac8be10202 0x135c22284db152a 0x1b9201fcbcf07ea 0x15a45e7410192b6) (w 0x136c01f8413146a 0x12f4248806b0fae 0x28fc1fa84c90a36 0x282201fcbcf10be)))) (q (q (q (w 0x2f3c29785530f86 0x26dc355888f0bc2 0x170c1048683177a 0xfd426b844517c2) (w 0x270c5b9406b979e 0x132c03585030b5a 0xcc426b8be10b86 0x124425e8b59007e)) (q (w 0x2f3c42f8a3f07ea 0x1ae2e18474807f 0xc944478b710ec1 0x14bc4db85e10d56) (w 0x13fc28186e50d06 0x12444e6844500d6 0x2f845e7820d0b86 0x8d430e86d884bf))) (q (q (w 0x47c1db842d0072 0xc1c2be8af509e6 0x86c10f85e1065e 0x1ad43e185230a5e) (w 0x1aac3538627111e 0x173c07587590d5e 0x170c39084910f46 0x11e454e8bbd0d06)) (q (w 0x97c4a7851b007e 0x2f3c03584ff10be 0x1114080403997c2 0xe43b089cf064a) (w 0x170c248806b09fe 0x2f3c106825f153a 0xe623c885f17c2 0x1d845978385188d))))) (q (q (q (q (w 0x13fc20c8b710846 0xfd45b5827904ee 0x4065e78579040e 0x1c4c0da83591649) (w 0x311c558814b1726 0x40208fc85f00fa 0x1aac44786990072 0x27342228683136e)) (q (w 0x2f3c42f8491129e 0x47c0e884688203 0xa3c27d8c470112 0x184402682990846) (w 0x1b1c1688ac70d0a 0xbe417b8a090d8a 0x87427f81f10426 0x2f545f0859716e2))) (q (q (w 0x2f3c4b084eb0f46 0x12fc39080eb07fa 0x1abc33586190cfa 0x26dc355888f0d32) (w 0x12444a789cd088a 0x8b45e7885f007e 0x8e2026c0390fae 0x1d841c28583188e)) (q (w 0x1a0c5de8101009a 0x258409c803f0e42 0x253c5e789cd088a 0x140c51b404d90be) (w 0x253c4b083f5009a 0x13642f8bcf17c2 0xb22080c1ab15a5 0x4042c18451070a)))) (q (q (q (w 0x11cc54885af0d06 0x13428d84cf089e 0x11e401c87210922 0x1365f08bcf007e) (w 0x1d6410e84ff0595 0x55c1c287611552 0x160c1f484b909b2 0x146c58886830202)) (q (w 0x2f845e7804d098a 0x47e248803f0e42 0x23d4563843d00e1 0x26dc355869915fe) (w 0x746566871880e3 0x2cbc0ce807700e9 0x10f4563842b15ea 0x136c0a5815b03a2))) (q (q (w 0x1ad4089807107e2 0x26dc35586a70d32 0x4042c1811f088a 0xea401c87210922) (w 0x131428d83e307d6 0x1a0c01f83e90972 0x2f845e7804d1622 0xfe48085828073)) (q (w 0x2d6460f83f51465 0x217c5e78be10072 0x3240fc85b28073 0xfe424584d9154e) (w 0x13660f84531356 0x1d842c182e51019 0xc0c0cb839500fa 0x27dc58385e503a2)))))) (q (q (q (q (q (w 0x2d6442f854b087a 0x2f845e78039009a 0x146c2f5882a80e3 0x2444dc8441104a) (w 0x65c3b08583160a 0x1345ac85e50606 0x4e45f08bcf0072 0x106c34e863b09b2)) (q (w 0x20fc1f883ef0846 0x7e401280330072 0xfd41d9807107f2 0x16bc2e085c310be) (w 0x157c5f085030d06 0x23d2012cbcf09b2 0x13d4367851b0d36 0xce29783e50f86))) (q (q (w 0x2d640388ac7004a 0x157c26c83f1009a 0xe4281883f0d06 0x16bc2e083b30b86) (w 0x217c5e783f517c2 0x1340198b58804b 0x140c41f868307e2 0x2f842e083b30072)) (q (w 0xce42f8bcf07ea 0xcac1c2803f0e41 0x2514291821d0ec2 0x146c21588f50d2e) (w 0xfc40268b5909ea 0x17945e7883f0d06 0x1d8201fc03917c2 0x64c07b80e71066)))) (q (q (q (w 0xdc03b81990b06 0x1a5c31d89451022 0xf9c1ee841b0d3a 0x2d642f2803f0846) (w 0x136409c83f1009a 0x17041d98039107e 0x217c5e783f517c2 0x1040b78134807f)) (q (w 0x13fc019803e8083 0x16bc28183f903f2 0xce0128bcf17c2 0x1d8401b8385011d) (w 0x1a5c4a28b191022 0xf9c03e87d70836 0x74414982490846 0x27d44fb8ac50bca))) (q (q (w 0xcc563854b087a 0x17042e183b3004a 0x1345ac885f0b5e 0x157c27f83f507e2) (w 0x20fc34183f903f2 0x2f8401c8bcf0a06 0x1c842be855a804b 0x169417d85e28067)) (q (w 0x9601c8be1004a 0x74428d884f0fe1 0x1084211807d09ea 0xfe1f880390836) (w 0xce28d83f10065 0x10c4082832b0081 0x7444278ac68083 0x146c019842d0856))))) (q (q (q (q (w 0x2f8401c804d16b2 0x6542c14033979e 0x32c17e896f006e 0xf9c1ee8aa3033a) (w 0x18ec01984f509f2 0x1345ac803f0d3a 0x4e45f08bcf0072 0x12e2019c72106fa)) (q (w 0x1345ac8bbd0a8e 0xde5f08bcf0072 0x170c0fb80410066 0x16ac2d98aa90766) (w 0xe442f802514c6 0x2f3c1fc83f517c2 0x10ec0e8402589b2 0x1c3428d807b09ea))) (q (q (w 0x217c3908c430a12 0x4e41f8804d16b2 0x17040ab858314de 0x140c41f80cf0b5e) (w 0x2f3c26c8025187e 0x4ca019cbe10072 0xe41be80330656 0x17041d980c70192)) (q (w 0x136401280cf0b5e 0x217c5e783f517c2 0x1a5c4a289248067 0x20fc34184ff007e) (w 0x17041d98c3f0a06 0x217c1fa80cf0b5e 0x136401280330ec2 0x965f08bcf0072)))) (q (q (q (w 0x3ac07387770ec1 0xfc34b86a90902 0x111401c804d16b2 0x9422783b3006e) (w 0x2f3c42f83f517c2 0x14bc29040338e42 0x2d9c2f280d30d06 0x1a0a020c0390656)) (q (w 0x2d642978547048e 0x2f845e78039009a 0xa3c15087cc80e3 0x87429986110572) (w 0xa3c11d837f0a7e 0x191430686d30102 0x84c17986c50d8e 0x87413181f10742))) (q (q (w 0x1a0c3eb8b71048e 0xc042e18307066e 0x160c03885df0bca 0x1d8407b80f101f2) (w 0x251424080df0082 0x1a5c30c866b0d52 0xdc019803f0d3a 0x111422783b30796)) (q (w 0x2f542cb85cf004a 0x1345ac885f0f46 0x2f3c1fa8be10072 0xecc5e78a37004b) (w 0x1f0c42f8be1089e 0x111423d86ab111e 0x126c01284db09ae 0xe40268b590a36))))))) (q (q (q (q (q (q (w 0x14bc3908be1179e 0x100c34c8a1a8067 0x24fc57f86ab0426 0x135c222847b0dca) (w 0x152c3418ac70856 0x165c29780330a8e 0x146c24d802517aa 0x2f3c01c804d16b2)) (q (w 0x1da2019c72117c2 0x215a01bc7550bd6 0xe457a89c1109e 0xdc0db8ad709e6) (w 0x160c353814b0d6a 0x4e4222850908f6 0x126c01284db09ae 0x2f3c01c804d16b2))) (q (q (w 0x17041d9403f97c2 0x2b1c2c685df0aea 0x2f3c5f084230856 0x2602020c03910be) (w 0x111401b847b036e 0x160c26d84d70296 0xfc020849b1202 0x1345ac851b0066)) (q (w 0x945f08bcf0072 0x46c24040338e42 0x1aa4430809b08f6 0x1a7434b81d50c46) (w 0x1f447786fb0b06 0x2c1c21d8ac703a2 0x67409c8445089e 0x13e426d84d70846)))) (q (q (q (w 0x2d6442f803309ea 0x2f845e78039009a 0x255a019c721004a 0x140c43f8541146e) (w 0x9401fc4db107e 0x2f3c01c8033076a 0xed401f403397c2 0x945f08bcf0072)) (q (w 0x10610287d6807f 0x2f84281892714b9 0x1c601284db179e 0x160c62380f71499) (w 0x9452e8bce80eb 0x24601c8964811f 0x135c2d180390bc5 0x2aa063cbe1004a))) (q (q (w 0x1f40e8803d039a 0x1b4430c829100ee 0x9dc5b8821d00ea 0xcac5398bcb0ec2) (w 0x168c04880c70662 0x217c129808f09fe 0x2f3c01c804d16b2 0x4e401f803317c2)) (q (w 0x9426b844509b6 0x4ba038c0710d06 0x28b2047c03d039a 0x24620d8401073a) (w 0x125c249842d09e2 0x744580851b0d02 0x160c0a580dd011e 0x11ec24080df01ee))))) (q (q (q (q (w 0x2f5434d86ad0d76 0xe40268b590f46 0x2a5426d803f179e 0x9426b844f088a) (w 0x1d8419a833117c2 0x1f0a065c0330656 0x31c06586cf127a 0x135c2d1803f0072)) (q (w 0x1c42b58be1004a 0x102038c025179e 0x2a5403882010406 0x15ac5e74041804a) (w 0x9426d804100c2 0xcac03a876080e3 0x1345ac8071018e 0xcc5f08bcf0072))) (q (q (w 0x135c2228139007e 0x9426d804102b6 0xce0358278804b 0x11f423d83bb0dd9) (w 0x13cc21484e08073 0xf4c137403f89de 0x126453c8b588083 0x10fc21b406b8922)) (q (w 0x1e9427e894b0876 0x2cbc34a858880e3 0x3dc30a40758a62 0x2c6439240c78776) (w 0xa8c58c40cb8e2e 0xba409740d380fa 0x127c01740dd826a 0x4165f5899a805f)))) (q (q (q (w 0x44e3da81ad0e2d 0x46e3c181a30ec5 0x1aec2c385f909e1 0xe4c33c867b0dc6) (w 0x4ce0058af8823f 0x19a0b7c5970b29 0x30fa0cacb6f0582 0x6d43ad41978a06)) (q (w 0x7361c08024836f 0x242a0eac05f09b5 0x22542b5422d88a6 0x6b43c142358aca) (w 0x1dba11cc7f30e52 0x29644f241138226 0x296211dc7ed0e36 0x6a40d687110e46))) (q (q (w 0x2c441d9423b8476 0x3fc0cd425f9522 0x1e4023426f811a 0x201c3c2872b04ef) (w 0x9de14f827684f3 0x1d7a14cc46d025d 0x1e1a15cc84906ce 0xde2165c74b0352)) (q (w 0x1fc0a142818502 0x1ce039817e80ff 0x1d720a1c4710531 0x67427c42998346) (w 0xa643be42e9896e 0x2fdc4d542998fda 0x14a412689d885f7 0xfb41278554849b)))))) (q (q (q (q (q (w 0x1afc33e8a14849f 0xc0627786f705fb 0xc0e0a4808b0335 0xc9655a84851551) (w 0xcae0088a5b1585 0xcd62a68a690bc9 0xeac257844d134d 0x5660ac89a6872b)) (q (w 0x121a181c1c90605 0xbfe51983b305fe 0x31a21f3c1df00e1 0xc644c843e98632) (w 0x27721f5c0e5057e 0x25c44a743ed8342 0x2e7c42d43ef89f2 0x10662fb885a8807))) (q (q (w 0x12a420186f70222 0x1fd43a481c30642 0x1fc45441118822 0x1f1c1c1878501ca) (w 0x20e440387ab039a 0x10443fa80250386 0x1fc18885c880ff 0x189c01284110fea)) (q (w 0x13bc35f867d0c76 0x1fe20887f50386 0x22a40ee82890725 0xd2c3e387850622) (w 0x19f431d866b0702 0x9420887f50386 0x211410e88c8839b 0x1e14188854101ca)))) (q (q (q (w 0xcd41a587c705d6 0x1d2420887f50702 0x1afc27884231392 0x9403f8491039a) (w 0x10443fa87490386 0xb7203fc11110b2 0x2a845d441cd8702 0x2b0c581855f10b6)) (q (w 0x77610a821d108a 0x1f9a144cc6901c1 0xd2c33987850c62 0xa240ee82930726) (w 0x10443fa83110386 0x1f1c0128b6f10b2 0x44442c807f039a 0x129c2f941dd8e92))) (q (q (w 0x2bd408f840b0946 0x20e4403842b07f6 0xa845b785570386 0x1b8c35d84110fea) (w 0x214c4ef86790cf6 0x7343e3831103ba 0x216403f8025067a 0x1fd43a481c30222)) (q (w 0x7343e3407f8822 0x38208fc3110223 0x10443fa829f0a9e 0x1d245c781110e56) (w 0x1fc27d882883bb 0x7343f387c68513 0x1d944bd86730c62 0xa240e981df0f0a))))) (q (q (q (q (w 0x20a4009843f10b6 0x10443fa874900fe 0x25844a541d383ba 0x20641da813912d6) (w 0x2bac3738099031e 0x20ec40387ab0112 0x225c33986310aae 0x20a400981d310a6)) (q (w 0x10443fa874900fe 0x1fd43a4811f01c2 0xb3203fcb6f0822 0x216a04cc4c7096e) (w 0x136c09c837106ce 0x13d4211841d07e2 0x1e452c87650132 0x73c3c282770d3a))) (q (q (w 0x1fd43d588071072 0x288c0f2872b0822 0x47e009807f1076 0x7ec134803b012d) (w 0x181c326861b04ae 0x8c05d813d000e 0x219c4588371016e 0x26a011c2a100f2)) (q (w 0x220430f802307b6 0xd9c2c486730cf2 0x1d9403c86e90c86 0x76c211878504f2) (w 0x13e427a872b039e 0x1eac42d8bdf16aa 0x155c08b8839100e 0x1fc04c801316de)))) (q (q (q (w 0x47c42982a11076 0x1562011c4110fea 0x1eac215852709d2 0x8c4148839100e) (w 0xee20887f50542 0x3b434e8a2905c1 0x1d945f081530112 0x20e440387ab0076)) (q (w 0xa8401180131052 0x4a201dc4110fea 0x1744277407983ae 0x19cc35a8601071e) (w 0x18c427483670e16 0x54c0c787650c66 0x15942b684db0272 0x1fd401180131052))) (q (q (w 0x2dbc28380890822 0x206204bcbe110b6 0x1c341da83bb121e 0x4c41d813909aa) (w 0x2824422808900fe 0xec4298b6f0a0e 0x226c359409987e2 0x269a04dc07f1076)) (q (w 0x12ec04d83c11222 0x26e359807f1076 0x2de58f88d7136d 0x147208fc4990f5a) (w 0x84c25084250a6a 0x267c322803f09e2 0x2a2c54484a50c22 0x1ad454382950536)))))))) (q (q (q (q (q (q (q (w 0x1a74387867d01da 0x20e440387ab0842 0x1fd401180131052 0x2245b785570822) (w 0x26e22a809a8253 0xed421086cb0251 0x206425d809b0912 0xfc41fc8099023e)) (q (w 0x20a441d885b012e 0x2114044807f0046 0x214c5b785071412 0x126423f40978076) (w 0xfe45ff40998776 0x41c07e86b30137 0x1aa45f080991032 0x25c06f86e70c6a))) (q (q (w 0x20a403f88450a0e 0x25e5b780230026 0xb4c14a88310bad 0x25e41c783930832) (w 0x22401d87ab0626 0x18d443b80970a32 0x18c435a84a50ce6 0x8c00988290dce)) (q (w 0x44608884110fea 0x2e7c180411f81be 0x9745a341298626 0x112c1df86b30766) (w 0x122c2468a1f08aa 0x216c5f081290922 0x8c00988291076 0x206420887f516de)))) (q (q (q (w 0x47c0e687c701ee 0x25c088803b10a6 0x4e44f38706812f 0x13a427185f28223) (w 0x2dbc2ab8839100e 0x25ec0208390823f 0x1ad408f84ef06ce 0x18cc318862f0ce6)) (q (w 0x4e40a9818f0eca 0x20a441c88070f56 0x10443fa80230026 0x2164012885b067a) (w 0x109421484d9012e 0x4c4148089175e 0x2f8c1d940238046 0x12f4225859508de))) (q (q (w 0x10642c883b1032 0x2114568849108dd 0xf4431a83bb0d52 0x60c0098041050e) (w 0x2dbc01283810f8e 0x214c04b885900fe 0x22401184450076 0xf5c2e989868027)) (q (w 0x4c0704023847e 0xee18c82f68027 0x3072020c49f0e3d 0x1fe2c587410966) (w 0x1ce204bc5031411 0xa4c1c083970792 0x1bfc33e8a41033a 0x4c3a685b70baa))))) (q (q (q (q (w 0x1d2c2488a27012e 0x16441d8852f096a 0x12b4219894b0aea 0x27ea04bc07f0e82) (w 0x1d042bd888b0906 0x1fc25684b3096a 0x1d3203fc74d012e 0x1fc04bc7450bd2)) (q (w 0x386026801280ff 0x13d4583844d02b1 0x162c0268744823f 0x1fe03f874d0bd2) (w 0x4a603d8c8318f9 0x4f62818a091539 0x1c820e6caed0025 0x74e39f8be70706))) (q (q (w 0x4a0eec37b0e41 0x97c02641fb955a 0x74c0ee8738809b 0x2c8411b828e83bb) (w 0x195c31a8613042e 0x39403f42378c6e 0x2c72134c977047f 0x2b9a13cc39b073a)) (q (w 0x7a438942878112 0xb362d980128513 0xb4e22284ff0b42 0x15942b383f10999) (w 0x8fe11f8b0c85bb 0x31f2069c42f01a5 0x22845b742eb91aa 0xc06007800b00ce)))) (q (q (q (w 0x4a190c1e112a9 0x25044bd41338266 0xe5e26484f88697 0x310c3ab829916a9) (w 0xcaa1d8cbc70533 0x310a118c231189a 0xcae0ce8bc7072e 0x1ce21cbc5e91081)) (q (w 0x6b43f743bf83a6 0x6a438843c98e4a 0x6b439943d78e2a 0x19920dfc3d7037e) (w 0x7be0f681ef03d6 0xf5e4fd85c512e9 0x4a1edc8e50025 0xb0400943fb88a6))) (q (q (w 0x100e2e180128583 0x4a205c5ad0025 0x16c400944118b5e 0x10c628180128833) (w 0x4a21bc5a90025 0x113c009443d889a 0x113e22c8012889b 0x4a228c5a70025)) (q (w 0x250c00944538b82 0x11a62cb850688b3 0x4a238c9630025 0x22ac00944758cda) (w 0x121e4fd80128907 0x4a244c8bd0025 0x1c14009449f90fe 0x12b653280128953)))))) (q (q (q (q (q (w 0x4a22dc59708b5 0x29bc00944af951e 0x12e655980128967 0x4a262caaf0025) (w 0x2a74009422b8456 0x133628b80128997 0x4a267c9510025 0x299c00944e194f2)) (q (w 0x13ce554801289c7 0x4a194c3290025 0x2a0400944fd961e 0x141e59d80128a07) (w 0x2f82284c9750025 0x307400945178b2e 0x148660380128a3b 0x4a162c2c50025))) (q (q (w 0x30fc0094533986e 0x8a611480128a6b 0x4a29fcc1f0025 0x1ea4009427d84fa) (w 0x153e5b980128a83 0x4a237c59708dd 0xcbc009455395e2 0x15665af8012865f)) (q (w 0x2dba2adc6b90025 0x5ac00945658b2e 0x15e62cb858a82d7 0x4a2bdc6470025) (w 0x1ac009457d94c6 0x162e3e8801280d7 0x4a163c2c70025 0x65c00940338066)))) (q (q (q (w 0x97e12f8012832f 0x4a17fc2ff0025 0x111c0094325864a 0x16364af8012888f) (w 0x4a17dc2fb0025 0x8b40094395872a 0x16565b18012845b 0x4a08fc11f0025)) (q (w 0x134009413d827a 0x8c61188012809b 0x4a2cbcbb30025 0x2184147401387ae) (w 0x16865f6882c87af 0x8fa2d1c8d50325 0xf542c245a583ce 0xdfc3da43d58b0e))) (q (q (w 0x179c3e545a78ede 0x16ae5aa87168b53 0x22b222dc45b0ac9 0x920e5c1cb0296) (w 0x126c21c45ad86f6 0x70c2d345af970e 0x16ac3dd45a78356 0x2b403480fa8b57)) (q (w 0x278c3b045b18336 0x6842d587348b67 0xdfc3b7819f034a 0x1cd22d5c7530f7e) (w 0x6e438b81b516aa 0x16ac3da81bd0f76 0x13da0dcc7bf0ea6 0x17a40fe45ab898e))))) (q (q (q (q (w 0x1ed415887c507c2 0x12ec07d801b18da 0x1efc09b812d0922 0x1eec14987cb033a) (w 0x16c463687b483fb 0x7f406c81710ca2 0x2c403780690b56 0x6e40ce87bf015a)) (q (w 0x1ed41378c6c83fb 0x5c406b83990f1a 0x6e4034819d02ee 0xe640ba84d88563) (w 0xecc636846d0f6a 0x4dc09683e301f6 0x10540ce87bf0562 0x29e05381b900d2))) (q (q (w 0x29c2638bbb0875 0x6e40ce87bf082a 0x5d61ba8650814f 0x31b41f1c6cd01f5) (w 0x4b405481750f6a 0x1d822d8c1b9033a 0x1ed42dbcc6d0706 0x2d242d880d90ca2)) (q (w 0x1efc0fe80a70156 0x1e320fec1b9033a 0x14fa2d8c08b011a 0x4d432c8a6d0b52) (w 0x2a64016802b04a2 0x31b43da83990372 0x7543c6402d833a 0xe642d68173005a)))) (q (q (q (w 0x28c42d88c6d0f6a 0x7f405180db01ae 0x1efc0ce81b91692 0x28e015878c805b) (w 0x4b40eac05b0192 0x674053802d02f6 0x131a016c1fd0372 0x5d461940a79026)) (q (w 0x5d60dc819d0166 0x5d404f8bfd0ec1 0x3240538c6d0f6a 0x6e43df80fb0f1a) (w 0x4b40158137005a 0x116204fc1fd033a 0x17c02d81150b52 0xac04f800f0116))) (q (q (w 0xae0fe819d025a 0x1ed402fcb4918d9 0x27e0dc87bf0ca2 0x2cc03785ab0561) (w 0xb40dc819d0f7e 0x36404f402d8056 0x35c2d8802d0372 0xae0dc81fd0056)) (q (w 0x6741998a990301 0xad2016c12b0372 0x27e05580ad1462 0x30cc05082e70501) (w 0x4941c181470336 0x6743df805f0256 0x2863da802b0372 0x60412482e71519))))))) (q (q (q (q (q (q (w 0x163c21d890d0166 0xebc0dc819d0f7e 0x27c13d80a8814f 0x31b42d880ab015a) (w 0x1efc1d780a1014e 0xac09581b9033a 0x131c2db40a18f6a 0x1ed43df80a1014f)) (q (w 0x28403780a68143 0x2860dc87bf0f6a 0x284193806d0059 0x1e32016c02b0372) (w 0x4bc06b817104de 0x1a4016819d01f6 0xc9c3da805f0372 0xac0dc87bf00da))) (q (q (w 0x53c05180aa80bf 0xb9c54683790492 0x24340bd81810192 0x6e40ce87bf0b1e) (w 0x30cc13d83788143 0x5240558383038e 0x28463680fb0116 0xb40dc819d0712)) (q (w 0x22e015812300be 0x2a6405581d502f1 0x67419683330ca2 0x1ed2050c1230372) (w 0xac02f80a10116 0x10ec13f8c6c8117 0x36c02f87bf015a 0xb40ce808b025e)))) (q (q (q (w 0x92405940a18372 0x31b42c7843b0676 0x1efc1c480a10b62 0x36c06e805f0056) (w 0x674045812f01ae 0x1d82015c1b9005a 0xac3da802d86f6 0x36c03983b28057)) (q (w 0x6e40ce87bf02f2 0x31b417785b080bf 0x67402f8a990f6a 0x3640bd405f8372) (w 0x6e40ce805f151a 0x16c0a6878c80bf 0xf402281b900be 0x2d24015809d0086))) (q (q (w 0x6e202fc1b90f7e 0xf8a039c7bf1692 0x31b416c819b0242 0x6e40ce8a990f6a) (w 0x17c0158043007a 0x2cdc07d408b80e6 0x67416c819b0242 0x17c015803d0372)) (q (w 0x19441cc405f8116 0x6e40ce80d9024e 0x2941938398813b 0x1ed404e818100da) (w 0x1cc045805f18da 0xae0dc819d0056 0x13ec26088650b65 0x44c0e287bb1602))))) (q (q (q (q (w 0x6743df802d0f6a 0x1dba015c02b0e2e 0x1cd43da81a90396 0xb60dc87bf0056) (w 0x1efc01683210ec1 0x169c39a402d8372 0xae01687bb0056 0x2e8c21d846d1615)) (q (w 0x77c27d87610f7e 0xac437876e805b 0x273412f405f8036 0x26741dd84450f82) (w 0x12443df801b00be 0x14fa02fc76f0b52 0x17c4a5807387ea 0x2f5a02fc5a90f7e))) (q (q (w 0x22e2d483fb1616 0x13444ce83a91879 0x17c114808b0036 0x1dbc2d487c90e6a) (w 0xb438b87bf0396 0x17e016871700fa 0x4a2045c7bf0395 0x21d204ec6310e1e)) (q (w 0x25dc59e87b5060e 0x2a342648403065e 0x2bdc14982410462 0x12242ad852b0866) (w 0xed41dd87c116ea 0x16043b7802b0f7e 0x122408f40a18036 0x2552051c4b5160e)))) (q (q (q (w 0x291a052c7610f7e 0x19ca053c76f12ee 0x13d42118905013a 0x17c4a080a70056) (w 0xb438b808b0ede 0x2940ed81e10f6a 0x10841f88aa080bf 0x31f431b86990ec2)) (q (w 0x76c4bb87170056 0x1efc05180a1014a 0xb44b485a900be 0x2eb202fc08b0ede) (w 0xfc41fd841d12ee 0x16a40158aa11616 0x10bc3b789690ec2 0xb438b805f0f8a))) (q (q (w 0xb605281db0116 0x1fa202fc1c3036d 0x17e1df805f13a2 0x13f2045cbe90ef1) (w 0x28625c809d8a6a 0x12bc1fd84b508e9 0x7ec2ac84e28147 0x10ac45c40a58142)) (q (w 0x276c3e587c509d2 0x1dbc01584eb09a6 0xdec1a587b4814f 0x18c433987cb0056) (w 0x1eec25a802b031a 0x123c06f8107014e 0xfd42068505078a 0x2941d483af136a)))))) (q (q (q (q (q (w 0x138426c81390a7e 0x24843b78b0b0ea6 0x1ad426e40a587f6 0xac06f86e70c62) (w 0x1dbc58587530922 0x252c3dd83fb1242 0x29627087bf014a 0x123c1da83e10e19)) (q (w 0xac490876f014a 0x136409c853f07e2 0x2f5a052c76107f6 0xf7c23983b307ea) (w 0x33c247858d0822 0x2943c685070192 0x1efc29f84d900c6 0x13fc4ea406387f6))) (q (q (w 0x29e23089b6814b 0x1e52054c6d713dd 0xc4c1c740b38a1e 0x271c501816e8193) (w 0x55c0ad879081f7 0xd641ae87f88227 0x4861e680c8823f 0x159a091c26b04ad)) (q (w 0x20d428a8511069e 0x300442f85e90af6 0x83c108820b0f62 0xeec298888c824b) (w 0x4945aa4127843a 0x4de338879e8253 0x1fca0a3c8cf0bb5 0x304c42e414f8362)))) (q (q (q (w 0x47c1ac87cc82eb 0x5ee549847c823f 0x6de3b881ab0e6d 0xed424284810035) (w 0x5fa0dcc44501be 0x1660ec845900b2 0x45402c837b0a2d 0x1661be8009021e)) (q (w 0xdbc1718a0500cd 0xf9a02cc05906fa 0x54402c4115824a 0x5e60a8817880b3) (w 0xeca0e3ca090ac9 0x49443241d5824a 0x76e09284ba83b3 0x226a0fec1251159))) (q (q (w 0x4944a5420b824a 0x8460928910841f 0x121a114c125098d 0x4940064231824a) (w 0x9460928a32801b 0x28fa13dc125144d 0x4941194281824a 0xac609284ca8467)) (q (w 0x2c1a15ac1250875 0x4945a442d9824a 0xb9e092843485c7 0x9f2177c1250a39) (w 0x494518427d824a 0xcbe0928a58864f 0x4219dc1251795 0x4944aa4011824a))))) (q (q (q (q (w 0xd3e092858e8697 0x97a038c12500e1 0x49417f425f824a 0xd660928a2285ff) (w 0x1321aec12507dd 0x494009404d824a 0xc8609283208027 0x72a09ec1250279)) (q (w 0x49404f41cb824a 0xee075803a813f 0x18b2075c751071d 0x1dd2092c7fb01ee) (w 0xea658e83798706 0x5f21d9c5e91015 0x17ac405417d829a 0x10c4504804c879b))) (q (q (w 0xf7e2f3880a809b 0xf8e1d98803009a 0x3dc31687270d55 0xe741cd83e30ff6) (w 0xf9e50481d487c7 0x1dd41e683830f9d 0xf343e743e387c6 0xe741cd83a8879b)) (q (w 0x148c1e686cf0d36 0x200410e839b0742 0xe6c49243a987c6 0x61c1bc43e38742) (w 0x2014150828f05ee 0x1ff20c3c3130752 0x6b40d8871d069e 0xcae3f287750656)))) (q (q (q (w 0x19cc1bc870f04f1 0xb3426a850284f3 0xde6218835106a6 0x2241e884fd0ff5) (w 0xcac1cf839b06f2 0xf7c1d988030eea 0x99c53d43798706 0xe4c1c88309061e)) (q (w 0x19f430c88930656 0xde440083e30da2 0xc3cb87ff0706 0x20143f282a1067a) (w 0x225a187c3b30752 0x19f430c866b030e 0xe6c10e89bd0da2 0xc4c1d488050742))) (q (q (w 0x161443e85d68657 0x154c304852f05be 0x1e5c3ff8215042e 0x2c210bc3a9100a) (w 0x154c5178241048a 0x108c04a852f0e3a 0x1dc37185870b0a 0xbc40c3828f0cce)) (q (w 0x10c41d488050542 0x20041ed856d033a 0xa7445741878656 0x220430986df05e6) (w 0x192c10b81870caa 0x99c1ed82570ada 0xc3cb87ff04a6 0x2014150833d000a))))))))) (q (q (q (q (q (q (q (q (w 0xcac40083130752 0x90c5e040039006 0x4642a98a2f0e76 0x175c2ec852f0922) (w 0x37c15b840b0b6a 0x10c417882f705e6 0x163098877033a 0x154c29785ff1015)) (q (w 0x21dc36f8005042a 0xea440286551102 0xbd408c873a830f 0x102c0dc82b7026a) (w 0x176c2da84910a12 0x21dc30986a90bae 0x4660ce843105e2 0x108c04a80b10e39))) (q (q (w 0x92c08c86e10b12 0x2764126852f049e 0x85403b81cd0aa6 0xc0c3828b051a) (w 0xc4c1d488050542 0x202419588010862 0x462001c19d1006 0x154c126852f049e)) (q (w 0x19dc0028215039a 0x20141508003071a 0x200421883130752 0xe40188090656) (w 0xc4c00182790725 0x1f94150830f1012 0xf7c1d983a9100a 0x1c7447b87fc8007)))) (q (q (q (w 0xdec00140058846 0x1de129840e8007 0x106c3ba807d0009 0x1658e842110c6) (w 0x20041f186cf0d36 0xe741cd80a10862 0x200c1d4880505e2 0x1f3c2f7800304c2)) (q (w 0x2c043fe407d8006 0x124424c87750e76 0xe6c23d81250082 0x1204ac7fb073e) (w 0x202404a86ab0d32 0xe741cd807d004a 0xe00183a9100a 0x164e6820f01c1))) (q (q (w 0xf3203ec3f514b9 0xe00187b70702 0x310a04ac44d0af9 0xe241a58c310252) (w 0x133a08cc19d0306 0x4962bf82070aaa 0x2d120c3c3270b21 0x171c0ea41b986a6)) (q (w 0x2e1450487b1042f 0x178c2f284690a9a 0x145c2b28b9d02de 0x150c29542418bce) (w 0xf1450f80cd0422 0x166455542619356 0x30240c7818b0c6a 0xc644b082ed0272))))) (q (q (q (q (w 0x1e2428b8565182e 0x6e213cc5790bce 0x6e64d989610826 0x1a2c34c83bd1459) (w 0x128c45483a70c6e 0x6e4416842b094e 0x17b41fe827911d6 0x146441e851708f2)) (q (w 0x15e42f387890aca 0x175a0dcc0030a5e 0x9e643b86131442 0x18d40c8819d09ed) (w 0x305c2d0831904f2 0x6e40ea854712e6 0x14ac2bc852f0112 0x1e243e580df020e))) (q (q (w 0x28e450f844b019a 0x5c4d583c51456 0x284c2f384911176 0x145c49885650a2e) (w 0x15e444f826c802f 0x22ec08581070f12 0x30542f387cb0a2e 0x212428b821d1262)) (q (w 0x6e62f387cb002e 0x752145c4910915 0x124424683c112c2 0x22ec2b2828b0896) (w 0x179c0dc828b08aa 0x1cbc01e8b828373 0x63c1f6874d033a 0xa42145c769057e)))) (q (q (q (w 0xa2c31b865700ee 0x11a42488565075e 0x179c00b8849043a 0x5c2348089144a) (w 0x12444a685170aca 0x1e240af81530272 0x1de2f3851702ba 0x23242978a57141d)) (q (w 0x167460489450a3e 0x64c2d185790c6a 0x22403b80df020e 0x57c0ae88bb0f12) (w 0x8740dc813902a6 0x21242488517182a 0x1de2f387cb002e 0x6e660b83070481))) (q (q (w 0x752120c4910919 0x282412083c113d6 0x1594248801708d2 0x6a418888c88483) (w 0x42c2bc878904da 0x87412080df020e 0x1f2c42485171176 0x1de00b80770bce)) (q (w 0x26c03b89310a2d 0x5c23485170aca 0x184200bc5170702 0xfd40ea40778536) (w 0x90615a84f68137 0x2c9a145c3810a2d 0xa760d487e710d6 0x18c438781450dcd)))))) (q (q (q (q (q (w 0x3240dc41458112 0xfc40a28673071e 0x1f2c14e874d03b6 0x179c2b283f50516) (w 0x6c40fe882c8373 0x1fe43c481b9033a 0x179c28b837b0706 0x6c408c882c8373)) (q (w 0x179c13685170bce 0x2c9413641198a2e 0x20b410781450ce6 0x145c0448119152e) (w 0x179c1fa83f1002e 0x15941ab81b9182a 0xd3428b85e718be 0x21dc49141198a2e))) (q (q (w 0x62c0a2c6350b32 0x15e460b80890fce 0x83c0ed825111e6 0x57c26a88bb1356) (w 0x1f2c00b813902a6 0x15941fc83f50516 0x179c28b83830f12 0x26ac1d682108317)) (q (w 0x84622a84d88373 0x1d340ed81b91176 0x1fe415b80890aee 0x1e240c5837b06aa) (w 0xfd41fc81190706 0xa2c3e585170aca 0x284c2b241198bce 0x9c5d2418b8a2e)))) (q (q (q (w 0x1fe4234831112e6 0x145c2b2837b0ad6 0x18c433985e70f96 0x4e40a985711812) (w 0x37c085878909b6 0xeb42468aa50af2 0x26ac22581d50782 0x179c145818b1176)) (q (w 0x9e28b81191256 0x1e2415f814507d5 0x4e40a9815d0ed2 0x136c0a2c5170bce) (w 0x76c1288579182e 0xa2c3e58017004e 0x221a013c1190bce 0x20b4479842b0112))) (q (q (w 0x13d20c5c7890272 0x305c0a2874d096e 0x136c4f1818b1366 0x2d1c35e8c1505da) (w 0x179c14587cb002e 0x9c28b81190aca 0x145c1a984da804f 0x9cc60a4119804e)) (q (w 0xa7c16e8423085e 0x22403285630ff2 0x1cbc2b28119004e 0x19628b837b0bce) (w 0x1d3442481db04c1 0x18ec14887e7043a 0x21220a2c0890c32 0x62e10a821d0a5a))))) (q (q (q (q (w 0x2264072820b0e99 0x1a7421083b50316 0x5c3798c15028a 0x974129828b0f96) (w 0x2242b183f507e2 0x159408c8517004e 0x6c413640178bce 0x5e2f38517002e)) (q (w 0x6a460483210ff1 0xed40c541458306 0x9a40a288990c72 0x5c41681290af2) (w 0x94c14587cb00ca 0x2240c1856307e2 0x159408c8517004e 0x24c445d40178bce))) (q (q (w 0x9c28b825d002e 0x145c62f85e70aca 0x2a540b140178bce 0x12422b402789b6) (w 0x26e452f82f91642 0x196001863b0cd6 0x1dca08cca3d137d 0x6fc39c871b034e)) (q (w 0x62e21884cc82c7 0x7f20dcc971041d 0x1da441687890296 0x6740da81c30352) (w 0x1bd450785da837f 0x11744248bb510ae 0xac4211843f0632 0x13ec42e81d50922)))) (q (q (q (w 0x145c5e7895d09f2 0x1cbc0a2834f12e2 0x1e240d581a7105a 0x20740ce87af06fe) (w 0x51600181bf0ff2 0x1fe40a2837f1811 0x4543974145837e 0x30240d581a7105a)) (q (w 0x82e1bf81bf8f12 0x1fe40da889d0ed1 0x5c0df83fb0416 0xfec0024145828a) (w 0x154c48b840a800b 0xadc10a80670862 0x184c43b82f505ee 0x33c1e28c448417))) (q (q (w 0x19c1fd84fd091e 0x75412f89f284bb 0x9b61fd848e84c3 0x10f42454273878a) (w 0x7ea130c25f04c2 0x103c19484fd03ea 0x7d6218827304c2 0x732130c3830f05)) (q (w 0xc61398031078a 0xa540e6c2df1061 0x57c0b086c084e7 0x209c094872882bf) (w 0x1e0c60581a50342 0x4240fa428b8ec6 0xa7610e803a8213 0xb76064886b14bd))))))) (q (q (q (q (q (q (w 0x1a16fc0fd0915 0xc30640078006 0xc86001860e861f 0x1a1a194c0030cfd) (w 0xc3cd432b8006 0xd5e0018688869b 0x144a1bcc0030c05 0xc53e438d8006)) (q (w 0xe76001899e8737 0x50205fc003017d 0xc1c541418006 0xe7e00187028717) (w 0x3212023c003008d 0xc29343a18006 0x24e0018092874f 0x3b2010c0030041))) (q (q (w 0xc00e40ed8006 0xfe001803e803b 0x9da011c0030045 0x57c27e40038006) (w 0x4740b484ee84ef 0x18d431886250d6a 0xc440728b51057e 0x197c5f9411d8362)) (q (w 0x1d1c083848f076a 0x4e40a98763023a 0x1fcc0c181b109fa 0x1384248882706f6) (w 0x9841fd83810f8a 0x82c282411d84ee 0x1f140028855123e 0x43431a80a3096a)))) (q (q (q (w 0x57c0c684e1088e 0x1fcc0d184fd0272 0x474585876306f6 0x13620afc0df07f6) (w 0x57c3c1810b02aa 0x14282415587f6 0x163424780a3078a 0xfec08e815504ee)) (q (w 0x4760c185bc8147 0x22a007c00f00b1 0x142c0114059823a 0x22e0c182688047) (w 0x40208ec1ab0b5d 0x8ec3ab41018936 0xf3c3c3415585ca 0x190c3a7415f86c6))) (q (q (w 0x146a0b4c7730f12 0x68e0e88583035e 0x23ca11dc2c70141 0x122c45d84b7029a) (w 0x6fc3a6805b1216 0xfec27e805b1272 0xf41d2405b845a 0x1cbc29f88bb04c3)) (q (w 0x20b447981af029a 0x13f42c681db096e 0x1d343c4819d00b6 0xb5202dc017037e) (w 0xe043e5414d84a6 0x17642cd82f4837f 0x57401242698626 0x23aa0aec44509b2))))) (q (q (q (q (w 0x27141dd852b192e 0x20b40ae87890362 0x854188874d0992 0xed424882f905ea) (w 0xa0423c845a82bb 0x184c0ae81be84ef 0x265431a85170b3e 0x1244044819110de)) (q (w 0x57613b874d0352 0x1d1a0dfc1cf06b1 0x6c40d4882705c6 0x1fcc3c1811b0472) (w 0x73e21884f28237 0x1dc20a7c14f0f05 0x1fe211cc7cd0362 0x2eba13bc7890362))) (q (q (w 0xb1e04482bf8856 0x75216ac4990871 0xf406e42f58aea 0x2f343b843a9820e) (w 0x6ac1bd8582875f 0x6ae27581dd06fe 0x1f4a0eec33d0a35 0x4540d581dd06f6)) (q (w 0x7762188a2e8357 0x1640ce81b909f1 0x14fa02cc37f0356 0x13ec107840d002e) (w 0xdfc02c8b1b09f2 0x67455b8059833a 0x41c00782008357 0x76c20684da801f)))) (q (q (q (w 0x5cc09a817700f2 0xccc320800f025a 0x16415681e30086 0xddc3d8400f833a) (w 0x4ac614404386ea 0x1e603682030302 0x296c095c5170141 0x179c050412d86fa)) (q (w 0xdd41bb804314b6 0x4b2021c00f06fa 0x10c1cc832d001e 0x29520b9c059033a) (w 0x1e6101803d00f2 0x1b403c815102fd 0x10c1cc805902e6 0x35c0be4079833a))) (q (q (w 0x67402c804300f2 0x41c4d0404386f6 0x35e06c817c80f3 0x35c102806902f1) (w 0x4b419680d900f2 0x3c0ce805906f6 0x1f5a02cc043054e 0xa9c02c836f06ea)) (q (w 0x122a007c00f0086 0x23ca021cb8317a6 0xdec3e980598bd6 0x1a60d5800f034a) (w 0x3c1bd85eb0ea9 0x1a4007876900d2 0xdec02c83ae80d3 0x6ac0348779001e)))))) (q (q (q (q (q (w 0x3c1bd81a2801f 0xed4136400f8356 0x1a60ed858c80b3 0x1e60fc81f70999) (w 0x13f2007c37f001d 0x6641c180d78a2e 0x3c0a5868081b3 0x67408580d90336)) (q (w 0x54625b8b00825b 0x5c404f80251219 0x23c09a80430286 0x66c005800f0206) (w 0xe0c0a8812d007a 0x67408580d9070a 0x2c420a80aa8017 0xe9428b853e8087))) (q (q (w 0xf41c1800b03b6 0x67406c8151025a 0x23e0fa825c8017 0x17a04fc2e709f5) (w 0x2340cd809f0296 0x2c085800f033a 0x110c206853e813f 0x5c085827b0a72)) (q (w 0x674007800b0382 0x27c0e084fb013e 0x2e007819d0016 0xaa4172826103b5) (w 0x3c0ce853f135e 0x27e11684e10016 0xbb43c085e900b5 0xaa40838bc70012)))) (q (q (q (w 0x76c28b800f0016 0x2c4d782a9013e 0xf04489409f801e 0x1bc03681d5001a) (w 0x1b461480ac80db 0xea4097813501b6 0xb94083803d013e 0x6744d782a9178e)) (q (w 0x208a036c00b001e 0x8e43e9406f986a 0x2ae08a8162813f 0xb92056cc430552) (w 0x3c0ce8163156e 0x45462140d98016 0x3c06c803d0552 0x2ac62140d98016))) (q (q (w 0x67455b800b001e 0x17a42b487808157 0x104c1d2800900b6 0xea409a82490676) (w 0x30a41d681d50086 0x364083812f01b6 0xb940368bc70552 0x2c055819d001e)) (q (w 0x12c40ec836a8087 0x1b405582a90086 0xaa202dc00f0016 0x3c00580ab1416) (w 0x36428b83fa81b3 0x7645e38aa100b6 0x2ac15480430962 0x2e007800b00da))))) (q (q (q (q (w 0x3c5e384551485 0x16e13b882c8087 0x282036c1570421 0xe1408981f90bde) (w 0x1b400584d902b6 0x2c2f781128157 0x6740fe80ab07f6 0x52c05986048157)) (q (w 0x3664a481d48167 0x1c206dcc490f11 0x53c4134071833a 0x44e16587f68207) (w 0x4ca056c00f0159 0x2ac056411581fa 0x17c0a580d6825b 0x17e00780ad025a))) (q (q (w 0x1b427e85210165 0x2ac28b800b001e 0x17e174805e8157 0x10c3c0858b026d) (w 0xec402f809f0be2 0x2c00780ab0a2e 0x2f1c0a984fc8017 0x10e00b800b001e)) (q (w 0x17e00783b100e2 0x10c02f834b0ead 0xe0c007819d0016 0x7e4095400b8016) (w 0x9fa007c383070a 0x724007808d0216 0xe0c28b400f80da 0x10c0a484fc8087)))) (q (q (q (w 0x1a3c1f9400f801e 0xeac13e4007800e 0xb4a021c25105fe 0x8745b882f9056e) (w 0x1b6049898280bf 0x260a038c5f704e9 0x102046cae114c2 0x9a423e40939196)) (q (w 0x27e43b86130d52 0xd32055c4451329 0x4c2056ca010d3e 0x7ac14840b38662) (w 0x1adc3dc410b83da 0x4b607b87608257 0x4be21682d518f9 0x1b1a098c84d14bd))) (q (q (w 0x13ea099c2130642 0x10439c4137856a 0x109427284f08287 0x53e1d0803e8293) (w 0x5460a4831b0c22 0x1ee42fa839d0151 0x2a635f86ff094a 0xde4110804f0521)) (q (w 0x2a2407a80ef0c92 0x2a1c373818f0536 0x19f430c863b01da 0x60c1788bdb0152) (w 0x1f843c787d50a32 0x4aa076c7e30b02 0xa0c0968b9f0416 0x26243f180ed0f66)))))))) (q (q (q (q (q (q (w 0x1f8428b804d16b2 0x1a7417040ed8fa6 0xa8411a804707e2 0x1e3c3ea818317b6) (w 0x1f4c07687dd0856 0x2172076c5170862 0x2ac118412b8bd6 0x4e40a0847101ea)) (q (w 0x27bc23587b88157 0x109443b86b50656 0x221c31a86310852 0x18f436a80ab031e) (w 0x146418e8a8b1512 0xa5414d84990112 0x21dc29d82da8283 0x75433b85bb0796))) (q (q (w 0x21e436986eb0c12 0xd0c0558471071e 0x17ac3d785190272 0x176c0e6838e8157) (w 0x10a443b86730bb2 0x63c44386350c62 0xa6c14a81410156 0x1e8c2f583410f5e)) (q (w 0x146409580890932 0x10c4504858101da 0x13628b804d16b2 0x18d406483431371) (w 0x2ae189820b0cee 0x1340768387158d 0x249c27e404d8a36 0x7d401881fb154e)))) (q (q (q (w 0x3dc04f40ed8862 0x1360268bc8813f 0x11c422684230221 0x4f404482d909ea) (w 0x446026851701da 0x276409282071475 0x1be41fa82271432 0x10c416280ed14ba)) (q (w 0x10c40888a17024b 0x65c0e741118a2e 0xb620a0c471089a 0x50421880a1027a) (w 0x3241058676827b 0x55c3d0811e82af 0xa0c1528719056a 0x56e3f087dd0f66))) (q (q (w 0x47c3b0831302ad 0x2ac01641578256 0x4f40ad812b02ae 0x2845ac812d0282) (w 0x13428b81110862 0x6c428d404d9792 0x552088c04d0157 0x4f60ce818316b6)) (q (w 0x4dc02681ad03a1 0x28140ce81250282 0x1340888299027a 0x1365e485170306) (w 0x4463f087b90fa5 0x496285850d1331 0x12941ab84a1007d 0x10b45d741378292))))) (q (q (q (q (w 0x11e1508046827b 0xfdc0fb81f903f5 0x6420aac3fb0966 0x13f45ac40f381e6) (w 0x24ec094874682af 0x1345e7415b8542 0x5ce2488ba282e3 0x13f2086c10d01a1)) (q (w 0x1a6458f41778272 0x11141f880b682f3 0x1ac5ac84d909b6 0x212409c80d109fa) (w 0x2d745c8872e82fb 0x21743b4817d105a 0x5f61a48343027e 0x5ea0bfc38710a9))) (q (q (w 0x5ee54b842b0312 0xfc40bd80b71085 0x2d6426c84db088a 0x4e406884fd00d6) (w 0x5ee1c38842816f 0x14f441380e702b5 0xfc40bd83870682 0x13641fd84db16b2)) (q (w 0x2de09c817f016e 0x2da073c38710ad 0x1f8c28b817102fa 0x24bc07b8156816f) (w 0x2dc42e87610626 0x4e43f183470686 0x234c12d40b78a2e 0xb341fb81f682af)))) (q (q (q (w 0xed4361853e82b7 0x4361fd810d091e 0x2f3c08680051059 0x1ac62089b682f7) (w 0xa7c397406b81a2 0xbc3a683410252 0x108c1f8806b105a 0x2d641dd8b2f0e1a)) (q (w 0x18c4354869902f6 0x1f8c0c786350c6e 0x39c0c18c471092 0x145c0b887e310ba) (w 0x3dc04c402f816e 0x39e0968b5881a3 0x5ee57a849101c1 0x2d620bec9cd03b5))) (q (q (w 0x28415b831316d2 0x14145e8806717ae 0x1ce03981da82ff 0x3945ac874d0b1a) (w 0xc4c0ab80df01ee 0x5fc3f1885d0f96 0x145c0b880b7005e 0x1aac1f88178805f)) (q (w 0x1aa05bc09909b6 0x1aa434c842107e2 0xe42035c6350c6e 0x12942fe839d1516) (w 0x19cc35a8a870222 0x146c3f0878f0faa 0x108448489b682af 0x6240ab870f0d4e)))))) (q (q (q (q (w 0x1f8428d8989016e 0x13f45ac8bbd0fb2 0x1aa425540b78272 0x1b9c29e863507e2) (w 0x13f45ac8bbd0fb2 0x14400341578272 0x1e597842107fe 0xc028c12903a1)) (q (w 0x2c4c07a80070d3a 0x2dc0ab80bb0312 0x4e427e8b59177a 0x1f643c787d50306) (w 0x2f6c08640b78bd2 0x146a086c7e10306 0x2dc3ed810d000a 0x4360b88517005e))) (q (q (w 0x146c623806b031d 0x2ef43ec87e10306 0x4159406b96b2 0xd34346869f07e6) (w 0x1aa43868b2f07fe 0x63431b86990c6a 0x233424e8495188e 0x17a43ec87d50306)) (q (w 0xdc438c4157977a 0xd6419781e5023e 0x2c942fd83d882f3 0x1b8c3398179158e) (w 0x5e63ec86370c62 0x2c4c0bc8c47031d 0x4345ac806b02ae 0xbc0b887e1016e)))) (w 0x35c1830a2e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,130869909614851019696758801),(2,129207717519474),(3,55497419014480169582861145540393025542),(5,1761313),(6,98967590600839),(7,118208171581585),(8,98967590600871),(9,9150643533480057020530),(10,128652659474566),(11,1761395),(12,460550267830307604527801688089),(13,14362787926),(14,97019986809764287260852241),(16,71946777681974601931646337049015083037),(17,4132543599405718667321),(18,2039994),(19,909829389914701962),(20,127004197232670),(21,12214255649),(22,123707273224246),(23,74960485203569018073776159),(24,1058472920454586482),(25,9187537018878160076914),(26,9150422813659485626426),(27,12483526684),(28,103371643899066700337438802),(29,11437526309087280939033),(31,123323420671525002857349152),(32,12618117929805699014681),(33,9187518998432873807986),(35,1072090229865184998748361842702),(38,9150643533478849101855),(40,123707541626896),(42,6825804267362915459104),(43,1117024664621293736),(44,118207567249479),(45,1008911880251473953),(46,1117015867252736089),(47,108210298300753607003660310),(49,118209714733110),(50,71946777681972486200700469567958466566),(51,1917106),(52,968386080339574898),(53,614076294787903108440133992479),(54,18943588268311194510422007630669299744),(55,8486511185786645037089),(56,309521583406471140555536924704),(57,1058465223873339506),(58,36574175471421786637598734),(59,123616354697173141394128930),(60,9150395788766475239538),(62,1058470171004846218),(63,123709487775768),(69,8301854571868054609943),(70,4868347805050621116166544071835670),(71,127008022642802),(72,826975986466621506997858140230),(73,10588976081697648336921),(74,136904366006386),(75,15704719384),(76,12618117938603604238358),(77,129206845006024),(78,124259243548786),(79,1042382087327481035551121268767),(80,1017931725769457778),(81,1080982120619196528),(82,108208048433061136637419590),(83,12618036868312149450837),(84,71780847373201256789206015135735013408),(85,1008908575474720799),(86,6936866365004220860874691359342662),(87,511841506800300719987525046715560516452374),(89,75263602079690012673384598),(92,15704965174),(95,6937411062853300203674309803769890),(97,34457485285851971472023562),(99,3837386685925720252447),(100,11806461178467179749408),(101,569507429509121542460664840206),(102,116009685147786),(104,103367622153040725920899103),(105,508963388580618257),(106,63475173277808086433841299),(107,14429929626),(108,968390482211733654),(109,864778000343728161),(110,7969808679346279465096),(112,129207113539698),(115,963872587052736535),(117,8296297847301297351307029624668192),(118,129208120172658),(121,10551785325735635435527),(125,9187564043226314358899),(128,463924093771833369),(129,8855446067260836151329),(130,4868347791147642144683789977378842),(132,8671010164365583343730),(133,20267163662),(136,871584749322702885673759096864),(137,9150449838560012861473),(138,1035946122064060530),(140,9187523510829668024489),(141,1080969474289303585),(142,436896997979709465),(143,105565599793213),(144,299610809352780439751368302624),(145,10994750418568285085706),(146,202317723639905),(147,36574175471422336863240247),(148,15100747921),(149,16643981371),(150,837769592087765015),(151,36573585103523594035707921),(152,26296202859673312393682958),(153,34458297014635613919461382),(155,123323420671536547930841120),(158,7748069377716133175310),(160,8671010163267883942002),(161,846809020918896792027456340023),(162,68173412179993),(163,1544801199621603384),(164,1585335794821341216),(166,770136429149020182),(167,1010265462141132823406598946841),(168,479138343840596636246881671159805177495577),(170,1053960520841871474),(172,1035946675981140177),(173,8634094155470375796850),(174,616559728365143962602726219798),(175,41210611604507597074156980532410581022),(177,864778000075456545),(179,3247018815222586794006),(180,96721149830549149059383326),(181,1121514514984001650),(182,15705309280),(183,1121528812863561843),(184,1117019714067316767),(185,123705595404377),(186,1117015867252506713),(187,14429339675),(189,106394143064138610494939168),(190,1058465223873806489),(195,1085497266796888209),(197,9150643533478043730034),(202,15705006261),(203,1058472916428152946),(217,711654513233231905),(219,6862900447730471485473),(221,15705047104),(223,132506251944089),(227,132506319429747),(229,15100797085),(231,71032915243979706371031154),(232,12483428368),(233,1008889883777048600),(234,14228750536),(237,119311441690777),(238,8671014676762847412338),(247,30238918754318),(249,74962256293718157952106630),(250,1058472920454709362),(252,124804368777350),(253,124259243802738),(254,15100805274),(255,123709555318987),(261,127247965455200005283831830),(265,194621209395299),(267,1121531011081502901),(273,1058472916629209118),(276,123709622419609),(277,9187577556224219463794),(279,16644915320),(280,9150643533480191475826),(281,98968060395688),(283,10588822941716185341966),(285,1017931725500735602),(286,297137347494716231541116469282),(287,1013393482733314071),(288,1013428677642551441),(291,1612345848116207671),(294,9150666051479267647654),(295,136355549880457),(299,10994736881380184383498),(301,19647258430245742634549270),(303,1058472920589369458),(311,5903674260600472608903),(312,4169401058205087760416),(313,2373319253934111589753369781477410),(314,36574286124867380379582496),(316,127243907144476693860114454),(320,136903761952921),(321,9150449853955188408377),(322,9187564044875917443254),(323,3209985700644520198175),(324,8301904116418535981072),(325,1080950782457413665),(334,11437526317885521584153),(340,1008911880251703329),(341,1121528812594897041),(343,616566985314505793359047762065),(344,8671010165468786425970),(345,103375628089502813068115986),(346,123709286916241),(348,1035913683047817277),(350,11289920815357093109778),(351,7748141471044366229518),(352,102816485367922),(353,1121514518809747640),(355,945818050664595487),(356,837769598330101906),(358,124258908258418),(366,299607786041985620508739362830),(367,972895731106128019),(368,1504264404458881038),(369,123705595469969),(370,1008911880251637793),(373,16624574865262902214049809),(374,129206375112861),(375,8671005666267272642674),(378,1085497818096500936),(381,9150602992287317287026),(382,13023964330318157512736),(384,15705006227),(385,716158662482206859),(386,2398328957551801262102),(391,1823976541990764550),(400,1841990940500246534),(401,2434136757675242939008448914014232),(402,4685796232327918672635962653196402),(403,132505379938449),(404,1787984033285242952),(407,132506251927705),(410,1121528812863619241),(412,34155733405747540530479118),(421,123707608793245),(423,136904298438801),(428,132506251952281),(429,1053928081825734717),(430,1121520015226699921),(431,123709555220637),(433,9150449851754554531870),(436,67128042189048957772373294533440618510),(438,105565599809591),(440,2398346963154150572049),(453,4237311745521495003116912528498490324432592930),(454,7626493056676983223126425174900808),(458,1121522765482598514),(459,128658296512614),(461,15089589791726120427526),(462,14942425704640249831496),(463,34456525915544701768908806),(465,277330306866150151540777033762),(467,34155844189827761847943199),(472,105563720744993),(475,436896997509955606),(479,1008911879848075288),(483,1040455773099180175),(484,8486367044206531452959),(488,26297162157928485549760526),(490,61146921975065661993044060364001869858),(491,11142698190821445124110),(493,1062978720179241074),(496,100066161770511),(499,1085496717980893384),(500,4464359784710085533721),(505,1486246156249423882),(507,15705194635),(509,14430134386),(516,12618036865013211652127),(523,1080963972637270070),(524,1099002567986659442),(531,15033327712),(536,129208120270962),(539,124808731189362),(544,123708548292761),(547,1013428123927109746),(548,1522279351851835410),(550,14295916658),(551,14161174642),(552,134704335839346),(553,136905641074802),(559,103972048137830297382748184),(563,886440030384621484789832400926),(564,15436898419),(567,9187564043225643245683),(568,14295449714),(570,1117016966630621298),(571,9002984002601855721625),(577,1121520016703463538),(591,1058473471284658290),(594,1585333595798052896),(596,124259109585010),(598,9187564045425673175154),(610,124259243827314),(614,1117016964482875506),(615,8671014676764995158130),(624,118761685311602),(627,569517102465461685009051500566),(638,14429667442),(640,4316799350066922192914),(641,1058472919582457970),(642,15705358563),(651,1523827),(653,15033909344),(658,4169401060403439722521),(665,1116972981198831730),(672,1042382087290659613793833115686),(679,9187537010630480781426),(680,1121515067961442473),(681,1058473471284396146),(685,9187564043226246914162),(686,194069171585038),(688,36572404367797585294180384),(690,1917043),(695,1292595222442418224),(696,157232243359766),(697,13429788191944845393964),(699,2398324455051618361358),(700,10201489432),(705,12483543070),(709,1058464120469282930),(710,118761685434482),(714,8671010163816297185394),(715,1121515066619011186),(721,16624574865262352122691598),(722,8301904116411758010391),(724,12214755382),(735,69520318880206195565781014),(741,292766963208470545),(742,3800277004654282457102),(772,14315123789751604543522),(773,2312442300355490579888528234397714),(776,15089887040847405711394),(777,3449143),(779,96722920871102612439957536),(780,3547439),(784,9150593972440189042721),(788,131954281250865),(789,9150666030035837517881),(792,3383583),(797,3547423),(799,14647165183078376472610),(805,3186987),(809,131956428898385),(811,3481903),(812,1080992018707652811),(813,4169432579003291844622),(814,3186995),(815,131951999451151),(817,3383607),(821,3547447),(823,931005871798895159290219675704),(826,36574175471417937675730958),(830,3547457),(833,15436562534),(840,2908499),(841,47757882753264755734208534),(844,3481935),(845,3514703),(848,26297162157928486757777430),(849,3318105),(851,3383639),(852,3449175),(854,3514711),(856,1035926881885814886),(861,3514721),(868,3383655),(878,65288783476248604570755208),(881,3481969),(883,157232310509590),(886,8486322015906839584791),(887,8892389092256384262289),(888,157782737469454),(891,36574286124867380446691360),(896,67707852753721205614714937),(899,2951812335760220307470),(903,3383631),(912,12483493912),(944,12483739702),(947,1116978477548707933),(950,63774084003459423694700566),(968,837749804301860922),(972,34154552733074675485425696),(976,123709018054801),(977,1523813),(984,98967590600828),(988,12987052816778924843040),(1005,15704998013),(1007,12987052816778589241376),(1011,1288059732145463321),(1030,3800421122590466367502),(1031,15532703509395867631641),(1034,1917121),(1037,1053965470992179231),(1040,1008905284121591904),(1061,16108044400),(1064,1080966171660525626),(1076,2941249),(1080,4464580488031405129753),(1081,2941215),(1082,19647110820264355939139598),(1083,3449209),(1084,36574286084320138514333728),(1088,3383599),(1092,4169401060401896218646),(1094,36573843430029008950460454),(1095,3481959),(1097,1360143716006101034),(1099,1441214007528063008),(1100,1549697656571709014030),(1105,11437526296992653131814),(1108,10551974489564368805902),(1112,19647258394216945615552526),(1114,1445708812874547232),(1117,80273610948732),(1120,4169256925423013724174),(1121,2629943),(1122,19647073926779507122053142),(1123,2810167),(1124,2066283055127843823638),(1125,2810143),(1126,26599578080260235488083990),(1127,3088727),(1128,2547999),(1130,1292563332980850710),(1134,9150593984536427307062),(1136,3514655),(1137,9150593972441799458873),(1139,2398346971950713405454),(1143,4169279430226541232145),(1149,1771058585456223633422),(1150,15771885707),(1151,8486340030308973068315),(1153,4612122915974116933661),(1154,1441187618644819985),(1158,1116998273120780461),(1164,9150639008432972570679),(1165,2398346971950981840910),(1170,1612345298024710199),(1171,129207784136843),(1174,1445686270402904086),(1178,132506722107441),(1184,1116998272919207993),(1186,3449191),(1188,118211594494102),(1196,9150598488137598763160),(1198,15101141152),(1200,15772262554),(1204,819734300642762767),(1211,963870386419859479),(1212,16926990841650492131688462),(1213,11806479192865420607517),(1220,9150593984536695742522),(1221,1080969470195408960),(1222,1585329197751697440),(1225,16926990841650492131721238),(1226,26599578134303431016497166),(1229,26599578080272879938953242),(1233,129206173646947),(1236,4612122915974116999197),(1238,105563719991311),(1241,136904298914000),(1244,10551929453568162258970),(1250,126452159406151),(1253,129758143275051),(1254,15772303565),(1257,1121530461929537689),(1259,11437373169657520209951),(1260,9150666051479267508390),(1276,1085481872358776937),(1281,9187564043226314383574),(1282,15771869323),(1284,132506923581645),(1287,1117019159747502185),(1291,15772434571),(1292,127008761258150),(1294,118211593429015),(1303,1044962122311057576),(1307,8670987640872774353051),(1314,1080993118353195178),(1315,292764764185214993),(1316,75263602025646816876478609),(1317,132506721067057),(1320,1040455773099180166),(1326,1058470170803519626),(1327,10551929453568162258958),(1328,1080950778497736734),(1333,1117015867454570701),(1336,1121523315305160857),(1343,1116992773347090489),(1347,11806479223652350337056),(1349,14905419607257672720418),(1350,819754099772031030),(1357,10604380175),(1360,13557522589),(1370,1040455772025569414),(1371,123709487841433),(1372,1080966174814453809),(1373,11031603344631304355874),(1375,1504313883556061254),(1376,1035951071812124711),(1379,16107651184),(1381,1657386792259026961),(1384,12617969311018801094687),(1385,3800425643782279782425),(1386,13208413754460270772262),(1387,12987070831177165439005),(1390,1117019163639873575),(1392,1035914781552861214),(1393,810742502202261534),(1394,864790096045736000),(1395,26296202859679909463449614),(1399,1035945574924869696),(1402,1585329197751664672),(1405,1085494518957547689),(1406,8892141388778314014750),(1410,945858186933665938),(1412,9150548933144977547322),(1418,963870386016215063),(1419,8486186851288941322263),(1420,3800421136335905357838),(1423,1504258906229653535),(1424,11437373169657520111647),(1425,123155906297871),(1426,1441214007528095776),(1428,216193674982449174),(1429,131954281414705),(1430,8486213926217247629345),(1434,91284894117785883143143462),(1439,1121530462734844057),(1443,132506923409578),(1445,14362001441),(1449,123709554925721),(1451,1121528814205984849),(1452,14362820694),(1454,132506251927697),(1456,1771076599854733115406),(1460,26296202859679909463449626),(1464,1612345298024849463),(1470,6715299469142836846608),(1474,1085496717980688557),(1476,1121530462130839705),(1477,8855256872091256086551),(1487,37783396393906147640672288),(1495,945799904360652814),(1496,888878731603387024313852297264),(1499,113643491624268673533354039),(1500,13097638688034136662050),(1502,126456320155719),(1503,9187311809207024689182),(1505,31133049948863735617806350),(1508,12886425664),(1511,1917114),(1516,15704768542),(1517,102265185058831),(1525,1080990361923018823),(1537,14362239062),(1544,8265105217604838694970),(1546,16107069552),(1547,16643981427),(1552,15772303499),(1553,569510453225942875412977942550),(1554,12322934004627232448526),(1565,864776896872423488),(1571,12483543055),(1575,616566986015657720641381187614),(1576,11437526317883373985814),(1578,16926990787607296603275286),(1579,8855256894083166642233),(1580,1035927979517337616),(1582,8486213898726973644817),(1584,1080990366620844071),(1587,8855301925680856956966),(1591,3800281511002017882137),(1596,3800277003554099814422),(1607,183623811121183),(1610,1771076599854733115409),(1611,4169401058202872963094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aa003c0f5000d 0x35a035c02f0bd6 0x17dc09040b78272 0x262406bcb9f0dee) (w 0x4365ac87e10fa6 0x640ea84410e41 0x258426c8445089a 0xacc1cd86a48033)) (q (w 0x198c5908bbd043e 0x4ec01086730d5e 0x6408f87550192 0x2d6407b810d0fb6) (w 0x145c0178139016e 0x5c43ec87e10f1e 0x6603582830f66 0x2d424884e10a65))) (q (q (w 0x21dc2c5860b0bb2 0xd841b285f70436 0x31544c98635023e 0x1f54017818d04b6) (w 0x1ecc3ec87e10f1e 0x28428280190506 0x860b8806b0a2e 0x3942c680730e6d)) (q (w 0x284282802101be 0x1ac3d9851702e2 0x19bc19780348043 0x86c43b86a9015e) (w 0x18d408f83650bee 0x26e45b4825b18aa 0x845ac810d01ee 0x1f643d982830032)))) (q (q (q (w 0x5c4035802f0fc2 0x665e4802f0bd6 0x861fd894905dd 0x1f82017c0ab0031) (w 0xb8c39040358256 0x60c01783b103a2 0x2f2400c81ad0352 0xbe04280f28033)) (q (w 0xca2035c0250031 0x1a64347841f0772 0x64419c863707e6 0x2162a381d480e7) (w 0xdf40508431179d 0x7840fe40ab8a2e 0x2d60f484f8815f 0x9c5e780610a05))) (q (q (w 0x108c20e83f109b6 0x19a013c35f09ea 0x7845828197019e 0xfc4383842309f6) (w 0x111426c84d70272 0x1a64013849115a2 0x1b9c31a86370d52 0x2d6407b81830112)) (q (w 0xdf43b085170156 0xfec2418042804f 0x2d6428b808e8087 0xbe2030c0df01ee) (w 0x1f2055c291068a 0x286452881d50012 0x50405080ab042a 0x261be88150862))))) (q (q (q (q (w 0x41c07e81551609 0xfec050808f0862 0xe3203ec18306fa 0x214423080a913f2) (w 0x2bd420287190846 0x44409787df08fa 0x1cdc03e8b591312 0x1f4c10584a50632)) (q (w 0x1ad400487d50fc2 0x21dc30986a90cae 0x18d431b86310c76 0x9c28c86e70112) (w 0x1d8401280610a2e 0x114c4e9402786fa 0x1f60f3835880c3 0x25e431a859b101d))) (q (q (w 0xc6407b8a5f132a 0x150c57d81dc8153 0x2de535825e8157 0xf412586590161) (w 0xf1c29489d909b6 0x2574221403d94a2 0x2d743aa40b189f6 0x1cdc0d3819f0e32)) (q (w 0x33409a40cf80fa 0xbdc15b8307059a 0x2864022821505f2 0xfe41fa82b103aa) (w 0x19ac00440f38862 0x111456886af0c32 0x60c623817508ea 0x2d2c1be802b01ee)))) (q (q (q (w 0x9428b80270016 0xd1437840098bd6 0x22407ec5a30326 0x10c40a08008821b) (w 0x261be8517102a 0xf9a055c4310155 0x2ac088c4310282 0x3cc4638ad08257)) (q (w 0x3dc11884db088a 0x297426a81ce81e7 0x3cc493812f832e 0x6740a080251312) (w 0xdf4015800b1696 0x1f4c0db81af0e32 0x2f3c21880270306 0x28da004c0090a2e))) (q (q (w 0x13ec0fe80b1081a 0x4ba079c4310252 0x4be21881fd140a 0xd7405a89590561) (w 0x2f3c079812f0366 0x2c0ce818306fa 0x260048517004e 0xdf4004812b179d)) (q (w 0x1ad40bd40098a2e 0x1a0c04c8034804f 0x7c409940f3804a 0x27340ed874c8257) (w 0x1734341412f87f6 0x2434141338012 0x4ec10e810c8277 0xac0058b4b01ee)))))) (q (q (q (q (q (w 0x4ee2a582f4821b 0x5561be817701cd 0x1a0c3b08c470b99 0x554004818306fa) (w 0x5562f783470692 0x163403180e5025d 0x17bc2f580df06fa 0x3f2073c37d01ce)) (q (w 0x60c3418c47043a 0x241be8063025f 0x3cc5ac41578bde 0x18d4354800902ae) (w 0x20540aa80e7031a 0xd1c1a4813281cf 0x2c5a580f7030a 0xdf428d80e70056))) (q (q (w 0x146c08680e681e7 0xe7a073c0f306fa 0x20c17c82f705a2 0x19d2024c049043a) (w 0x145c4288bdb00b2 0x60c06f80f716b2 0x1f7401287e10fa6 0x1f641be87b3043a)) (q (w 0x64202cc00901ce 0x18ec335818d0092 0x100402980728093 0x325c44c833908ca) (w 0x1644288bdb1112 0x1f4c3ea81830aae 0xdf43d9821d0fba 0x2f3c00480e70fb2)))) (q (q (q (w 0x1aac34c8c8e80b3 0x1f6442880990776 0x3dc01287e10012 0xdf43d9800b1696) (w 0x16607387d300b2 0xa441298b4700d1 0x2f6c0c786370cae 0x1cdc28b8177043a)) (q (w 0x37c07b80e516b2 0x1ecc00487d90306 0x166073805906fa 0xbe412b80010579) (w 0x1824309864b0cba 0x99418683170c6a 0x2ca446486e71132 0x16428b821d17b6))) (q (q (w 0x1f643c787d50306 0x1f841be87b30012 0x1662ab80e7004a 0x99406082d10c15) (w 0x15c462882f905ee 0x18ec3358291051e 0x2f6c04c86af0c32 0x2d2c07b8517043a)) (q (w 0x1f540c180590016 0x1ecc00487d90f1e 0x943f087d306fa 0x2d6202ccbcf01ce) (w 0x3dc11f85a5156e 0x1a61be87b300b2 0x2c2418c81470081 0x1ce5ac87e10e6e))))) (q (q (q (q (w 0xfa455c81290e6d 0x1f84034821d1652 0xdf43ec87b3004a 0x2d62034c0590012) (w 0xdf406f812d0042 0x12041c0590012 0x30602c80690bde 0x4e42488bbd1335)) (q (w 0x240f080af09f2 0x1ec14440e780b2 0x4fc47f880d03fa 0x60c02c80090272) (w 0x1db44e6407b81ce 0x4a427c80b10922 0x2d6403d805903ce 0x1a42f780830182))) (q (q (w 0x2ef402087208163 0x18d435480b1006a 0x3045ac807b031a 0x17bc04180250012) (w 0x2d438b404180d2 0xeec46688ef0922 0x18c3a98b59027e 0x1043e087c5005a)) (q (w 0x20c02c800906fa 0x2b4a020c0690bde 0x243ec87371612 0x632034cb59004a) (w 0x2d64034807b0126 0xd45de87210ec2 0x20c03e800516b2 0x10402c800906fa)))) (q (q (q (w 0x1ca002c517004a 0xd45de812f0a62 0x2bc09c8683158e 0xdf40158b4b01ee) (w 0x164002800b004a 0x67c39040418012 0x1060028041006e 0x2b1c248812f09cd)) (q (w 0x3dc05784f90272 0x2c1be802b1696 0x4a40048005033a 0x1c62034c0590082) (w 0x23fa039c7d901a6 0x1ee1a383490b9a 0x316410e81a10ebd 0xa2c039807b01fa))) (q (q (w 0x1040948a9b00d2 0x3dc00480590306 0x14015800b1696 0x514390400986fa) (w 0x16403e80cf0bd6 0x241be80050056 0x4940484005979e 0x124c215898d0776)) (q (w 0x115416f4009892e 0x1abc335829c8083 0x1a61dd806c80b3 0x2d2a036c1f903e5) (w 0x152c0ea40738016 0xdfc002858280f7 0x1cc05380be800b 0x1a9c35d8af509da))))))) (q (q (q (q (q (q (w 0x176c37a86fd0e1e 0x141b6407d8a62 0x225c2a086768107 0x1417882830f9a) (w 0x24610e87e10a62 0x24444983450f31 0x19cc44082a1043a 0xc4c0934091912e)) (q (w 0x145e440938932 0x2b1c0488682814f 0x24605383130a2e 0x146c56380930d05) (w 0xd40488073014e 0x6c60880d68123 0x2492049c31305e2 0x198c36482f7143a))) (q (q (w 0xd9403b40af843a 0x3241c98a87026e 0x13fc05786730d6a 0x1f8c04980a107f6) (w 0x29c18982f10f1e 0x1de34187a30a2e 0x241408f800f03a1 0x13fc05786730192)) (q (w 0xbc400280a107f6 0x2b2007c5170626 0x21e4339846b0d4e 0x24e18980c90242) (w 0x24c19f89350ac1 0x108c21284290a5e 0x5d44e28069111a 0x1ebc10e800f0036)))) (q (q (q (w 0x1e8c34180770bd6 0x24404182f10a2e 0x3e28d80a70626 0x22ec034c44f01a9) (w 0xbdc15b80df0606 0x1de0a583131146 0x3c423186910891 0x11fc23d85d90426)) (q (w 0x223c35686f516e2 0x24633386690cc6 0x17ac18180690f21 0xbdc03b82b701be) (w 0x9bc5de80911146 0xdc0e8821d0296 0x70c0e985170d06 0x29c18981bd038a))) (q (q (w 0x67404185570932 0xd428d800f00e6 0x1400c8582801f 0x1a60948c668033) (w 0x2b5203bcaef0285 0x12c05e87dd0256 0xa3c17b8345003e 0x220410e88930ac2)) (q (w 0xe4c33986c90cc6 0x145c56382a10626 0x37c010401f814e 0x198c01d82f70036) (w 0x1c8408f80c90ce6 0x87400f81bf0396 0x145c34180a70626 0x3c2ab82f1000a))))) (q (q (q (q (w 0x34c028401f8032 0x87429888710e42 0x1cc0078683158e 0x10fc392403b803e) (w 0xda025c29f09f6 0x6fc0e58721036a 0x6400f803b014e 0x2b8a007c035001e)) (q (w 0x8aa00cc0b31492 0x15b44e5401f814a 0x18403d85e4806f 0x230c4eb403b8502) (w 0x124c0114051871e 0x113426184768047 0x4ec2c9407b88a6 0x3a041c327030e))) (q (q (w 0xe2c278400f804a 0x7d408483248127 0x2ad2050c4310062 0x37c07f847f076a) (w 0x12641388ac6814b 0xc4c28d82f10036 0x88c17880a1014e 0x14007804d0a2e)) (q (w 0xb240c540ad806a 0x150c2278a2f0412 0x10c40a081110462 0x1c2404983908163) (w 0x2b2049c6730d6a 0xbc400785170162 0x127c02b84f4815b 0x75450c83c3044a)))) (q (q (q (w 0x297429983f50562 0x2c4118844f11fa 0x88c05080ad0282 0x3c2188005009a) (w 0x154a02bc51705e2 0x28ba050c2150a5e 0x10c41278553048a 0x24341218010815b)) (q (w 0xbda008c13501ba 0x4406f80a5118e 0x292059c2f1042a 0x14bc09a8bb7119e) (w 0xefc0598553049a 0x67421881c30932 0xc4c17880ad00e6 0x15c00580b70a36))) (q (q (w 0x140268223014e 0x2c401a800f0a2e 0xd6178800f0a2e 0x23f452e84d503f9) (w 0x67401a81410462 0x145c111843100ae 0x3c1788005009a 0xd62a48118801f)) (q (w 0x135a007c025001d 0xa045c4402588de 0x15e2b683d4809b 0x36c0d6834f0e5d) (w 0x3c5e740a58f12 0x1ac2c1400f8ec2 0xe140074005800a 0x5644d94005800a)))))) (q (q (q (q (q (w 0x53a007c4b507f6 0xcf4002406b8292 0x2c61bd8004814f 0x12059c2c10009) (w 0x58400240bf84b2 0x3260a980048183 0x95a067c3550009 0x29c15e40d5814e)) (q (w 0x3761c0800481af 0x12073c3830009 0xd4c00240f386a2 0x3fe1b9800481fb) (w 0x2cd2084c0a70a01 0x29c061410d814e 0x44637780048187 0x182a08ccaa10009))) (q (q (w 0x2e14002411f814e 0x4960ca80048243 0x12093c34b0009 0x29c091412d8602) (w 0x4be17680048247 0x12032c0a700c9 0x29c02440058146 0x28e1f881188093)) (q (w 0x29e2f483130ff1 0x8ec26282fb00f1 0x126403e407987f6 0x1dfc3c38a6106c6) (w 0x1e203ec7830ed6 0x211a03cc3fb07ee 0x237424c87870812 0x2bd2099c01b0072)))) (q (q (q (w 0x3443f740098012 0xe42068c7f70f6a 0xb43a987cb06ce 0xbc03241358f6a) (w 0x14c45d8402f81ee 0x29e053891880cb 0x37c4bb84b50b19 0x1de03b87f6826f)) (q (w 0x185a09dc3130261 0x18c437186730b12 0xf443da413f8c6e 0x6c4d68aef0ee6) (w 0x283c18980c68283 0x1f2c3c488490ff2 0x305c60185e7182a 0x13c38340c7802e))) (q (q (w 0x2c4063404f80a6 0x9ac55d8122818f 0x212407b8c788247 0x179c3e586290f12) (w 0x50e05880171806 0x179c3fc80a500b5 0x29605880c70286 0x300c3fc813b182d)) (q (w 0x31e04485e7002e 0x2f0c2a68a4b11f5 0x5c60187b101ee 0x8742b281210bce) (w 0x87405880c70112 0x1e242f3884908d2 0x31e05285e70b52 0x16c06d832f0af1))))) (q (q (q (q (w 0xac05885e7028a 0x31e05280c701b7 0x85a0a1c20d1489 0x15e4140804d02de) (w 0x4c409d831110ba 0x22400b8c030bce 0x71c05885e70ff2 0x50c07b814c809b)) (q (w 0x1342b280171806 0x31c2f38849043a 0x1f2c2f3878908d2 0x13605280db0bce) (w 0x2202fc05f0901 0x2634d86bb0dbe 0x17642eb849d0745 0x225c2cc82bb10aa))) (q (q (w 0x21dc07b8ae710ea 0x297c31886730c6a 0x179c05887f8814b 0x15cc203804e818f) (w 0x18fc1ea86db0246 0x2c94146830904ce 0x19cc41e8629112e 0x179c60a86e30cae)) (q (w 0x7bc31b8631046e 0x13e1c480f714be 0x31c02780170035 0x13e2ab85190b9e) (w 0x36e213817515e9 0x325420e80370b0d 0x1d3201bc2a3085e 0x2d409484910152)))) (q (q (q (w 0x1fe406d80370e5e 0x305c37186990d6a 0x18dc31885e7182a 0x5c00d80f714be) (w 0x29201bc04d009e 0x305c3d7881d0626 0x13c01b85e7002e 0x1e2201bc04d0a32)) (q (w 0x13401b80298052 0x13e2f387f8806f 0xfc42af8b570839 0x1a642f3815d004a) (w 0x3ec07b8a5f0c6e 0x2c402780170036 0x127415d83a2804b 0x27c573887504f2))) (q (q (w 0x7bc31a8c170626 0x5c00d80f714be 0x31c01285810a32 0x1340148037009a) (w 0x159402680290112 0x962498092802f 0x13a41f881190ea5 0x1afc34e82e1131a)) (q (w 0x37400b85a88053 0xa6c0a880ea802f 0x1ad401bc06b052a 0x232c04c404d8ce6) (w 0xeec003404f8dce 0x4a439740078176 0x4a439640938e9a 0x24c02d40998e96)))))))) (q (q (q (q (q (q (q (w 0x6b41c480170bce 0x5e00b80c70352 0x27e05f80ff019d 0x5e00b85e70f11) (w 0x5a052c3bb00bd 0x34c3f9401781ce 0x2a63da87ef0e36 0x43a05ac01709f9)) (q (w 0x27621881f5013a 0x18ec01783e10321 0x8541da847f0d5e 0x10c41118595156a) (w 0x272017c01b002e 0x31bc3f740318062 0x27639c87730f6a 0x47205dc2a10609))) (q (q (w 0x2fe3f487391316 0x132063c9770175 0x1f1452f88750c62 0x1d1c41b87a710ae) (w 0x6c063865f104e 0x15c1ed40c792ee 0x94c13382d70dc6 0x2d84458863703d6)) (q (w 0x5c04486e71652 0x315c02bc2a10a32 0x6c11180bf018e 0xaa400b803112ee) (w 0x33c50184ac819f 0x5c01884310b9e 0x6c06380be819f 0x82c31a40bf8552)))) (q (q (q (w 0x88c3da87f70dce 0x151426740c7802e 0x11d400983ab001a 0x59a006c4310242) (w 0xbc05f800d088a 0xaa4067894100ba 0xc44bb801b0446 0x151c04d400d802e)) (q (w 0x4e01a81dd0066 0xbe00b8431012a 0xa8442a820b0f89 0x22437388750c6a) (w 0x5c11180c7002e 0x11c412f82408067 0xec40b180c9025e 0x8ca01ac017033a))) (q (q (w 0x7542a284a90166 0x48450480ab099e 0xbc4a080350066 0x10c40188977001a) (w 0xa43e5400d802e 0x2244608b171582 0xbe05d88970cfa 0x1aec017817b0ef1)) (q (w 0x3404e88970cf6 0xbe00b80050552 0x149461d80c909f9 0x1dcc3f487b50e72) (w 0x2b02018c017000a 0x1b9c5948631004e 0xafc3804027802e 0x9c06f83fb0b1a))))) (q (q (q (q (w 0x1404482a1002e 0xc443b74027802e 0xc401380358e66 0x9e154800d005e) (w 0x1ad4132861100d5 0x8743188c231132 0x22a418a830b01ca 0x1fe44d687ef013a)) (q (w 0x1fac3f487b50e72 0xbe15487730f26 0x1d0c41780371091 0x21d44648ac1043a) (w 0x18c435a86730112 0xdc3e540318dce 0xc43de87bb0e6a 0x195c33986b50216))) (q (q (w 0x21d437386370c62 0x26a439840318112 0x163427e84910192 0x5c072873f0e9a) (w 0xc400b806301be 0xa7c0418716806f 0x198c026405d8526 0x7ea041c8c505ee)) (q (w 0xfec15b80af09fe 0x5c026866305e6 0x8743c4877b0ed6 0x1ac0408320809b) (w 0x19ec44086bb051e 0x3a402683930ce6 0x1e2410e808301c6 0x1ccc3bc876f0efe)))) (q (q (q (w 0xde01b876b0ef6 0xb0c1298b4703a9 0x1d0c10e83fb1132 0x18c18380170622) (w 0x1360448a7f002e 0x13f406c80fd168d 0x13406f806b87f6 0x29fc1ca8035002e)) (q (w 0xaa400b8027006e 0x20a013c00d005e 0x1dbc3bf8789043a 0x1dac3bd87330ef2) (w 0x2943a140318062 0x251435486130622 0x1cd408087c0806f 0x1b9c31a80370f76))) (q (q (w 0x6c4bb8031006a 0x34154802f004e 0x47c00080d4804f 0x184c31f82f90c9a) (w 0x308c31a889904ca 0x22c18587e7043a 0x26b43f7809d062a 0x1e4c3f587b50e72)) (q (w 0x1d4a000c0170ee6 0xbe3e5802d12f6 0x316415c81df0095 0xbc4648c61043a) (w 0x21d43188673071e 0x22437380bb148e 0x22c0318b14805f 0x9c0008017005e)))))) (q (q (q (q (q (w 0x1d3a017c557001a 0x19cc21f897b0f42 0xa7c33187830e2a 0x1e2446282f70542) (w 0x37c01089768063 0x1dbc3bf821d0062 0x400b802f0e66 0x862ab800d004e)) (q (w 0xc4401b807f0e79 0x10fc25f84f4805f 0xa7c3e28b7d00ba 0x19cc01781350542) (w 0x29fc37386350c62 0x8453f8017026e 0x9c2ab800d0002 0x155c0008021006a))) (q (q (w 0x1da000c027001a 0x8639c87ef00b2 0x19a4356817308fd 0x2cb410e83bb05ee) (w 0xd3c4a081130042 0xec4015816312ee 0x9c000800b00e6 0x4aa000c0dd001a)) (q (w 0x40dd400d8102 0x25c15b85768043 0x404480b900ce 0x3740008bd90042) (w 0x114c042400181ce 0x8600b85e30bca 0x2122000c0b10001 0x12f40704027872e)))) (q (q (q (w 0x4c017c0170002 0x5c21880dd012a 0xc600b80ec8027 0x325c44484990ecd) (w 0x88c019862b11c6 0x3cc2544035802e 0xa84481403788e2 0x1eec3e588dd0f8a)) (q (w 0xd407b87b50ea6 0xc400d80170446 0x282405581d4806b 0x12e00b8431006e) (w 0x194c47d865b1715 0x440eb8a9b1656 0x127c10a80cd0a5e 0x1b40ea83c31432))) (q (q (w 0x113c26d83f907ea 0x2b401a82310192 0x6c05b80370096 0x88c21880130062) (w 0xd6000801701ba 0x1e0c0b488691249 0x13607b86ed15c2 0x2c8c41382a111f5)) (q (w 0x1663bc87e91582 0x2492036cc3b1111 0x2fac4218a5f10e6 0x4fa03bc7830cbe) (w 0x14bc37382a10856 0xa8418283070bca 0x13a445a406d80da 0x1e243a7816914c2))))) (q (q (q (q (w 0xc245dc406d80da 0x1fe09888fb0426 0x1e9c630883700ee 0x1b43c187f30cbe) (w 0x2c62036c01700b2 0x298409582a10102 0x1343b987790f06 0x3dc37680f101f2)) (q (w 0x325c082404d802e 0xfd426d8139011a 0x16403684910502 0x6c2ab8001009a) (w 0xe9a026c035005e 0x1eec3e587c509d2 0x1e2c3de87b50ea6 0xafa026c04d0ede))) (q (q (w 0x1b64d68141088a 0x1794297856f0dcd 0x1b41508305060e 0x1b240044083806a) (w 0xe7402a40098d9e 0x84c29786c50bca 0xedc0048b71048e 0x1dec3b987890efe)) (q (w 0x5c2ab80590106 0x15601a802f0036 0x2458c800d16e1 0x1dcc3bc8a610542) (w 0x3dc37680f101f2 0xd42ab801700aa 0x1fa004c02f0036 0x318441b807701ee)))) (q (q (q (w 0x1e0c3f9865f0f4e 0x155c004800d802e 0xa0401a802f0036 0x26000804d025e) (w 0x1f141f080470051 0x1ef43da87bb0f96 0x26004876f0f16 0x1abc368861300bd)) (q (w 0x2bbc52f80490c6a 0x3dc00b89ad0fde 0x2b5c012897a8053 0x21243af82b909d2) (w 0x19cc35a80a5105e 0x18c430986a9128a 0xedc37381ef0c6a 0xbc00d80f70112))) (q (q (w 0x316408886b0804b 0xcdc52388c9043a 0x5c097803b060e 0xbc00d80f70002) (w 0x1a8c1e9845e808f 0x1abc1e8847f191e 0x1241dd83690d3a 0x20b44118b2306ce)) (q (w 0x9440f879d0eb6 0x5c07b8029008e 0x6c2e78001022e 0x15742784025805e) (w 0x239c1498c4f0846 0x1ad4364801e808f 0x108c19384f108a6 0x11c54d8afd189e))))))) (q (q (q (q (q (q (w 0x42cb836709d2 0x153c26c4047802e 0xec19b8ae3013e 0x11c3a780c9025e) (w 0x1e243bc877f043a 0x165c012877315c2 0x6c0048001002e 0x9601a80dd005e)) (q (w 0xfd45a380fd09b5 0x25ea023c0010502 0x114c183801f10d2 0x7e00b800100c2) (w 0xaac19383351519 0x13400e8716809b 0xd9c00f805d0722 0x5c0008597022e))) (q (q (w 0x4f438b401d8f7a 0x2a3404f81110a9e 0x324097803b066e 0xf841dd801d0ea6) (w 0x1ed43dd87c10f96 0x11c2cb80250ede 0x374004802f0036 0x2601a8001002e)) (q (w 0xfec0be801701c1 0x2ca200ec001002e 0xa84182831315ba 0x3dc02c806d003f) (w 0x1f43bc40258036 0x7400d800d004a 0x2401a8557002e 0x105c03a801a803b)))) (q (q (q (w 0x1f143e083e10542 0x1ed43dd80630f92 0x2401a8017003a 0x41c258806a803b) (w 0x454610853309c2 0x96000801707f6 0x1363fb804f0fdd 0x2edc18282730bb1)) (q (w 0x211c189849905ba 0x21dc04481ef076e 0x15607b86e70c6a 0x91c464802308fd) (w 0x109402a821d0776 0x25140998445175e 0x22437386350d52 0x1604026801b01ee))) (q (q (w 0x74012801b01ee 0x2322011c0350012 0x3dc01188e31582 0x2400e80250036) (w 0x1c40af4023806a 0x1e1c24c8789173e 0x8c3b983630ef2 0x2400e80250036)) (q (w 0xbf413a4023806a 0x63a026cb9f09de 0x1ad431d870f000e 0x95448d40558d7e) (w 0x17f419086111516 0x12943dc803f073a 0x13418f831d00aa 0x13c07780f50f96))))) (q (q (q (q (w 0x1f2446e87c107c2 0x1e2c3de87b50f76 0x9400d80230ede 0x7400480350aae) (w 0x99c11e400981ba 0xd841b28322803b 0x23ec45888750432 0x1ed2011c001022e)) (q (w 0x4c017801b0052 0x13245a985be8053 0x1a4a01ac0010252 0x2400081291656) (w 0x94c5a3803a807f 0x2a6c0988899060e 0x3dc01a821d007e 0x40948013002e))) (q (q (w 0x1c1b840358012 0xd9c01180078d3a 0x25a43a9829f0006 0x1f2c01687c10e2e) (w 0xa401a878b0f7a 0x4a400985cf0aae 0xbc00d80090002 0x1b9c46880a48047)) (q (w 0x3dc02486d10d5e 0xd600d8029802e 0x3607b801f0019 0x2cac1eb80a11595) (w 0x4a43f980170e36 0x18dc37186570002 0x1ed407b89ad0dce 0x2402580310036)))) (q (q (q (w 0xc4c02b862a803f 0xce01180f70066 0x94c4ec82071489 0xd9c473891b042a) (w 0x1f141f087530542 0x7c01987cb005a 0x10c4018801b0096 0x7e0118009002e)) (q (w 0x43f9853100d1 0xc63da87ef043a 0xc3414b80c5023d 0x4c461182eb046e) (w 0x50438d80f714be 0xc401281290036 0x240008017135a 0x8c3fb87eb0f26))) (q (q (w 0x1ed400f87ef043a 0x1046108532804b 0x5c22384b707f6 0xa7c04c40318002) (w 0x16fc10e813b11f6 0x3419781291536 0x36000811701ee 0x1c5c00180070b95)) (q (w 0xf843a983670252 0x1ef43e5802d0f82 0x6c000800d0f16 0x155c00f80250062) (w 0x2b72001c0230012 0xcbc3a740078626 0x34c473878306ce 0xa7c10e80011536)))))) (q (q (q (q (q (w 0x36094801b0e2a 0x1dfc3b78001005e 0x19200fc0170446 0x32011c4670542) (w 0x43c4801f0062 0x88c3bf87730012 0x374001876f002e 0x8c406680108007)) (q (w 0x32450b8037007a 0x2b405b84310002 0xec4005819d002e 0x12c001801305ca) (w 0x1aa44a2805e8013 0x1a7434b866b001b 0x2c4d68aef184a 0x3dc03787e900e6))) (q (q (w 0xc015800900e6 0xabc2cb8ae48023 0x4440238001002e 0xb941d880110206) (w 0xfc44d140118006 0xa4458f8b7104a6 0x1aac30c8699111e 0x1cc06889ad0d5e)) (q (w 0x44001802b043a 0xc3f4800900de 0x1954309800c8023 0x1cc59183bb051e) (w 0xac03980f70542 0x1bc00881b11582 0x2082006c0030012 0x400b82af0b2e)))) (q (q (q (w 0x340818111008e 0x440d882e50762 0x1254061400d8006 0xa4423f848100a6) (w 0x2c8c1dd8b1f0ae2 0x195c34c88e10d5a 0x238c59086670cd2 0x1bc560800d0c42)) (q (w 0x3dc00881b10012 0xac00b83b102ca 0x2b8a004c00300e6 0x75402286dd0aa2) (w 0xa04064807b013e 0x3600b8001025e 0x111434c8abf09bd 0x4617c86a10cce))) (q (q (w 0xadc04f8bbf0019 0x1dfc10e80010022 0x5c1118ae10192 0x1b4430c810c801b) (w 0xc3c1318b710c9e 0x37c07880190256 0x2c640408087001a 0x155c08d8a610542)) (q (w 0x1dcc3b58073033a 0xac111877f043a 0xc1d8812f0502 0x2b8a006c001002e) (w 0x3408882af0b2e 0xec4000812f0502 0x1de400182e5002e 0x1b245b8400d8012))))) (q (q (q (q (w 0x176426686f509fe 0xa5408f8109059e 0xadc10e8017051e 0x111427f84188023) (w 0x176401c8b710b6a 0x5c43b86a9128a 0x1bd42dc85d88033 0x2dc433086c901ae)) (q (w 0x7e00b812b061e 0x195400f80810021 0xadc05e80f90032 0x24429b88a305ee) (w 0x16c2ab8ae1111a 0x8743b9877b0ed6 0xac00b82230efe 0x34310849906c6))) (q (q (w 0x243bc800300e6 0x32c58c8c5c8013 0x2a6c59580a90846 0x674009834f09f6) (w 0x24197802b00e6 0xc1d8800101ba 0x2cac58c83c8801b 0x108c15a849f1536)) (q (w 0x75427b83e507ba 0x32409784710452 0xcbc0158073033a 0xec400080dd0012) (w 0x8a008c0170006 0xd8c3c18787043a 0x1dcc111877f0f12 0x24197800d0022)))) (q (q (q (w 0x2c1d880dd0056 0xe00080170006 0x13f400d40098376 0xb1c002400b81ee) (w 0x72002c01707f6 0x22c45b0813f0612 0x10ac37381ef15ce 0x3dc64b84970112)) (q (w 0x212c1508067056e 0x464968392801b 0x6c28c85cf0019 0x1362002c16d000a) (w 0x19c00b843701e6 0x16002800d850a 0x212c04480a30671 0x5c064800b02da))) (q (q (w 0x56a002c00d000a 0x5c000816b07f6 0x9a005c505025a 0x14005801b0052) (w 0x2e2002c0030012 0x2f62002c0050006 0x1600280098006 0xc4c15b82a10021)) (q (w 0x2e11780671096 0x41c00a80c109f9 0x4b400b8001011e 0x4e053822e801b) (w 0xadc006801b050e 0x2e4001800500ce 0x2354373400d8006 0x6400389788033))))))))) (q (q (q (w 0x13c01340078112 0x2e407b822f02da 0x141400b80790036 0x24002800d0006) (w 0xc40d400581ba 0x160018bd9000a 0x135a003c0f7000d 0x2cfc010845103fe)) (q (w 0x156c5958011060e 0x4a400d823301ee 0x4264804314e2 0x52004c017056e) (w 0x5c05a84470182 0xd6a006c12d0002 0x291c19780930bd2 0x6c07b80510016))) (q (q (w 0x45c0048013001a 0xadc09280050002 0xc0dd80b900ce 0xd400b800e8003) (w 0x2e40008027000a 0x1c00d40098006 0x4282800900f2 0xadc00b80b90376)) (q (w 0xc5ec800300ce 0xec40ce81268003 0x39c06e80050002 0x162) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h39 h55 h59 h61 h95 h97 h109 h110 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569788 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4091,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z901 82),(R u34 Z1910 34),(R Z3203 u64 64)⟩,⟨(R u39 (R u23 Z316 23) 39),(R u82 Z1119 82),(R (R Z2196 u47 47) u59 59),Z3632⟩,⟨Z544,(R u95 Z1372 95),Z2513,Z3865⟩,⟨(R Z723 u110 110),(R u127 (R u95 Z1592 95) 127),Z2859,Z3976⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4134,(R u1 Z100 1),(R u1 Z100 1)⟩,Z941,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3397⟩,⟨Z383,(R u23 Z1191 23),Z2235,Z3703⟩,⟨Z593,Z1413,(R (R Z2619 u55 55) u59 59),Z3909⟩,⟨Z779,(R u34 (R u1 Z1669 1) 34),Z2932,Z4006⟩⟩,⟨⟨⟨Z176,Z4153,Z176,Z176⟩,(R u82 Z997 82),(R Z2058 u103 103),Z3491⟩,⟨(R u1 Z423 1),Z1268,Z2262,Z3765⟩,⟨Z630,(R u61 Z1456 61),Z2678,Z3933⟩,⟨Z795,Z1781,Z2994,Z4044⟩⟩,⟨⟨(R u65 Z237 65),(R Z1072 u87 87),(R u34 Z2122 34),Z3560⟩,⟨Z513,(R u82 Z1316 82),Z2341,Z3828⟩,⟨(R u109 Z664 109),Z1513,Z2736,Z3956⟩,⟨Z819,(R u98 Z1828 98),(R (R Z3119 u123 123) u128 128),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4099,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z907 82),(R u34 Z1918 34),Z3321⟩,⟨(R u39 (R u23 Z320 23) 39),(R u23 Z1135 23),(R Z2218 u111 111),Z3641⟩,⟨Z551,Z1395,(R u34 (R u18 Z2551 18) 34),Z3873⟩,⟨Z735,Z1606,(R (R Z2884 u55 55) u64 64),(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4138,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z964 u87 87),(R u39 Z2016 39),Z3441⟩,⟨Z399,Z1223,Z2242,Z3719⟩,⟨Z606,Z1429,(R (R Z2642 u119 119) u123 123),Z3914⟩,⟨Z783,(R u98 Z1735 98),Z2958,Z4010⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4157 u126 126),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1007 82),(R Z2089 u45 45),Z3498⟩,⟨(R u65 Z443 65),Z1282,Z2268,Z3784⟩,⟨Z646,(R u61 Z1467 61),Z2682,Z3937⟩,⟨Z805,(R (R Z1795 u97 97) u103 103),(R Z3012 u126 126),Z4048⟩⟩,⟨⟨Z275,(R u18 Z1082 18),(R u34 Z2132 34),Z3578⟩,⟨Z520,(R u82 Z1328 82),Z2345,Z3832⟩,⟨Z690,Z1525,(R (R Z2750 u119 119) u125 125),(R Z3960 u126 126)⟩,⟨Z823,(R u98 Z1839 98),(R u63 (R u61 Z3126 61) 63),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4117,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z914 82),(R u98 Z1938 98),Z3328⟩,⟨(R (R Z351 u87 87) u103 103),(R (R (R u23 Z1155 23) u31 31) u55 55),Z2223,Z3668⟩,⟨Z561,Z1400,(R u98 (R u82 Z2577 82) 98),Z3895⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),(R (R Z2909 u119 119) u128 128),Z3986⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4142,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z972 18),Z2031,Z3460⟩,⟨Z404,Z1228,Z2253,Z3730⟩,⟨Z614,Z1436,Z2652,Z3918⟩,⟨Z787,(R u98 Z1740 98),(R Z2963 u125 125),(R Z4016 u126 126)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4161 u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1021,(R u109 Z2097 109),Z3525⟩,⟨(R u65 Z450 65),(R u18 Z1290 18),Z2273,Z3792⟩,⟨(R u109 Z653 109),(R u95 Z1485 95),Z2693,Z3942⟩,⟨Z811,(R u34 Z1803 34),Z3087,Z4054⟩⟩,⟨⟨Z289,(R u18 Z1093 18),(R u98 Z2152 98),Z3613⟩,⟨Z528,Z1341,(R (R Z2459 u47 47) u64 64),Z3849⟩,⟨Z702,Z1532,Z2768,Z3965⟩,⟨(R u18 (R u1 Z840 1) 18),Z1852,(R u63 (R u61 Z3139 61) 63),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4121,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u23 Z924 23),(R Z1955 u110 110),Z3339⟩,⟨Z377,(R u23 Z1186 23),Z2229,Z3684⟩,⟨Z572,Z1404,Z2594,Z3902⟩,⟨(R u95 Z764 95),(R Z1658 u128 128),(R u61 Z2919 61),Z3995⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4147,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z982 18),Z2054,Z3465⟩,⟨(R u1 Z414 1),Z1236,Z2257,Z3761⟩,⟨Z618,Z1441,Z2665,Z3925⟩,⟨Z791,(R u39 Z1752 39),Z2978,Z4039⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4165,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1058,(R u109 Z2109 109),Z3542⟩,⟨Z497,(R u18 Z1302 18),(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3800⟩,⟨Z658,Z1503,(R u61 Z2708 61),Z3950⟩,⟨Z815,(R u34 Z1814 34),(R (R Z3094 u59 59) u64 64),Z4059⟩⟩,⟨⟨(R u23 Z308 23),(R u82 Z1109 82),Z2170,Z3617⟩,⟨Z532,(R (R Z1367 u31 31) u59 59),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3861⟩,⟨Z718,(R Z1548 u126 126),Z2789,Z3972⟩,⟨(R u82 (R u65 Z866 65) 82),(R u109 Z1898 109),(R u61 Z3185 61),(R Z4078 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4093,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z902 82),(R u34 Z1911 34),Z3317⟩,⟨(R u23 Z317 23),(R u82 Z1120 82),Z2198,Z3633⟩,⟨Z545,(R u95 Z1373 95),Z2525,Z3866⟩,⟨Z724,(R u127 (R u95 Z1595 95) 127),(R (R Z2880 u55 55) u64 64),Z3977⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4135,(R u1 Z102 1),(R u1 Z102 1)⟩,Z952,Z2011,Z3399⟩,⟨Z389,(R u23 Z1192 23),Z2236,Z3704⟩,⟨Z594,Z1418,(R (R Z2620 u55 55) u59 59),Z3911⟩,⟨Z780,(R u34 Z1720 34),Z2946,Z4007⟩⟩,⟨⟨⟨Z184,Z4154,Z184,Z184⟩,(R u82 Z998 82),(R Z2060 u103 103),Z3493⟩,⟨(R u1 Z424 1),Z1274,Z2265,Z3771⟩,⟨Z632,(R u61 Z1457 61),Z2679,Z3934⟩,⟨Z796,Z1782,Z2995,Z4045⟩⟩,⟨⟨(R u65 Z238 65),Z1076,(R u34 Z2125 34),Z3572⟩,⟨Z515,(R u82 Z1319 82),Z2342,Z3829⟩,⟨Z665,Z1514,Z2745,Z3957⟩,⟨Z820,(R u98 Z1836 98),(R (R Z3120 u123 123) u128 128),(R Z4064 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4101 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z909 82),(R u34 Z1922 34),Z3324⟩,⟨Z328,(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z3644⟩,⟨Z556,Z1397,(R u34 (R u18 Z2557 18) 34),Z3874⟩,⟨(R Z745 u31 31),Z1617,Z2898,Z3983⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4139,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z965 u87 87),(R u39 Z2019 39),Z3445⟩,⟨Z400,Z1224,Z2249,Z3721⟩,⟨Z607,Z1430,(R (R Z2645 u119 119) u123 123),Z3915⟩,⟨Z784,(R u98 Z1736 98),(R (R Z2959 u123 123) u125 125),Z4011⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4158,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1009 82),(R u109 Z2091 109),Z3517⟩,⟨(R u65 Z446 65),Z1286,Z2269,Z3787⟩,⟨(R u109 Z648 109),(R u95 Z1475 95),Z2690,Z3938⟩,⟨Z807,Z1799,(R Z3016 u126 126),(R Z4049 u126 126)⟩⟩,⟨⟨Z283,(R u18 Z1083 18),(R u34 Z2134 34),Z3579⟩,⟨Z522,(R u82 Z1329 82),Z2435,Z3842⟩,⟨Z694,Z1527,(R (R Z2752 u119 119) u125 125),Z3961⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1840 98),(R u63 (R u61 Z3128 61) 63),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4118,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1943 98),Z3333⟩,⟨Z353,Z1182,Z2224,Z3670⟩,⟨Z563,Z1401,(R u98 (R u82 Z2583 82) 98),Z3896⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),(R (R Z2910 u119 119) u128 128),Z3987⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4143,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z973 18),Z2051,Z3462⟩,⟨Z405,(R Z1229 u87 87),Z2254,Z3756⟩,⟨Z615,Z1437,Z2654,Z3919⟩,⟨Z788,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2964 u123 123) u125 125),Z4034⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4162,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1023,(R u109 Z2102 109),Z3536⟩,⟨(R u65 Z452 65),(R u18 Z1293 18),Z2275,Z3793⟩,⟨(R u109 Z654 109),(R u95 Z1487 95),Z2696,Z3944⟩,⟨Z812,(R u34 Z1810 34),Z3091,Z4056⟩⟩,⟨⟨Z293,(R u82 Z1103 82),(R u98 Z2157 98),Z3614⟩,⟨Z529,(R (R Z1363 u31 31) u59 59),(R (R Z2460 u47 47) u64 64),Z3854⟩,⟨Z703,Z1534,Z2778,Z3966⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1877 u45 45),(R u61 (R Z3149 u45 45) 61),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4122,(R u1 Z90 1),(R u1 Z90 1)⟩,Z926,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3352⟩,⟨Z378,(R u23 Z1187 23),Z2230,Z3686⟩,⟨Z574,Z1406,Z2604,Z3903⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1663 1) 34),Z2922,Z3996⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4148,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z983 18),Z2055,Z3467⟩,⟨(R u1 Z417 1),Z1239,Z2258,Z3762⟩,⟨Z619,Z1442,Z2670,Z3926⟩,⟨Z792,(R u39 Z1763 39),Z2981,Z4041⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4166 u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1059,(R Z2114 u97 97),Z3543⟩,⟨Z498,(R u18 Z1303 18),(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3813⟩,⟨(R u109 Z659 109),Z1504,(R u61 Z2709 61),Z3952⟩,⟨Z816,(R u34 Z1815 34),(R (R Z3096 u59 59) u64 64),Z4060⟩⟩,⟨⟨(R u39 Z309 39),(R u82 Z1113 82),(R (R Z2191 u47 47) u59 59),Z3618⟩,⟨Z539,(R u95 Z1368 95),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3862⟩,⟨(R Z719 u110 110),(R u127 (R u95 Z1583 95) 127),Z2795,Z3973⟩,⟨(R u18 Z890 18),(R (R Z1901 u97 97) u103 103),(R u61 Z3186 61),Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4095,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u82 Z903 82),(R u34 Z1916 34),Z3318⟩,⟨(R u39 Z318 39),(R u82 Z1121 82),Z2211,Z3635⟩,⟨Z546,(R Z1391 u123 123),(R Z2537 u97 97),Z3868⟩,⟨Z726,(R u127 (R u95 Z1598 95) 127),(R (R Z2881 u55 55) u64 64),Z3978⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4136,(R u65 Z116 65),(R u65 Z116 65)⟩,Z953,(R u39 Z2013 39),Z3434⟩,⟨Z391,Z1202,Z2240,Z3706⟩,⟨Z601,Z1424,Z2623,Z3912⟩,⟨Z781,(R u34 Z1723 34),Z2947,Z4008⟩⟩,⟨⟨⟨Z185,Z4155,Z185,Z185⟩,(R u82 Z999 82),Z2064,Z3495⟩,⟨(R u1 Z426 1),Z1277,Z2266,Z3773⟩,⟨(R Z643 u45 45),(R u61 Z1465 61),Z2680,Z3935⟩,⟨Z797,Z1792,Z3001,Z4046⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1077 18),(R u34 Z2128 34),Z3575⟩,⟨Z518,(R u82 Z1323 82),Z2343,Z3830⟩,⟨Z671,Z1515,(R (R Z2747 u119 119) u125 125),Z3958⟩,⟨Z821,(R u98 Z1837 98),(R (R Z3122 u123 123) u128 128),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4115,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z910 82),(R u98 Z1932 98),Z3325⟩,⟨Z331,(R (R (R u23 Z1153 23) u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3661⟩,⟨Z558,Z1398,(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),(R (R Z2906 u119 119) u128 128),Z3984⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4140 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,Z970,(R u39 Z2020 39),Z3449⟩,⟨Z401,Z1225,Z2250,Z3722⟩,⟨Z612,Z1432,(R (R Z2646 u119 119) u123 123),Z3916⟩,⟨Z785,(R u98 Z1737 98),(R (R Z2960 u123 123) u125 125),Z4012⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4159,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1011 82),Z2093,Z3521⟩,⟨(R u65 Z447 65),Z1287,Z2270,Z3789⟩,⟨(R u109 Z651 109),(R u95 Z1476 95),Z2691,(R Z3939 u126 126)⟩,⟨Z808,(R u34 Z1800 34),(R Z3017 u126 126),Z4050⟩⟩,⟨⟨Z287,(R u18 Z1087 18),(R u98 Z2145 98),Z3582⟩,⟨Z524,(R u82 Z1332 82),(R (R Z2456 u47 47) u64 64),Z3847⟩,⟨Z695,Z1528,Z2753,Z3962⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1841 98),(R u63 (R u61 Z3135 61) 63),Z4072⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4119,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z917,(R u98 Z1944 98),Z3335⟩,⟨Z362,(R u23 Z1184 23),Z2226,Z3680⟩,⟨Z564,Z1402,(R u98 (R u82 Z2586 82) 98),Z3897⟩,⟨Z752,(R u95 Z1637 95),(R Z2911 u128 128),Z3988⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4144,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z974 18),Z2052,Z3463⟩,⟨Z406,(R Z1230 u87 87),Z2255,Z3758⟩,⟨Z616,Z1439,Z2655,Z3923⟩,⟨Z789,Z1746,Z2965,Z4035⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4163,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u23 Z1026 23),(R u109 Z2103 109),Z3539⟩,⟨Z455,(R u18 Z1297 18),(R u109 Z2320 109),Z3794⟩,⟨Z656,(R Z1498 u125 125),Z2699,Z3945⟩,⟨Z813,(R u34 Z1811 34),(R (R Z3092 u59 59) u64 64),Z4057⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1107 82),(R u98 Z2158 98),Z3615⟩,⟨Z530,(R (R Z1364 u31 31) u59 59),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3858⟩,⟨Z705,Z1538,Z2782,Z3967⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 Z1886 109),(R u61 Z3183 61),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4123 u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u23 Z935 23),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3359⟩,⟨Z380,(R u23 Z1189 23),Z2231,Z3688⟩,⟨Z588,Z1407,(R (R Z2615 u55 55) u59 59),Z3904⟩,⟨Z777,(R u34 (R u1 Z1666 1) 34),(R u61 Z2930 61),Z3999⟩⟩,⟨⟨⟨Z172,(R Z4151 u126 126),Z172,Z172⟩,(R u18 Z984 18),Z2056,Z3488⟩,⟨(R u1 Z420 1),Z1260,Z2259,Z3763⟩,⟨Z620,Z1447,Z2671,Z3929⟩,⟨Z793,Z1770,Z2989,Z4042⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4167 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1069,Z2117,Z3553⟩,⟨(R Z510 u66 66),(R u18 Z1305 18),(R (R (R u109 Z2327 109) u110 110) u125 125),Z3823⟩,⟨(R u109 Z660 109),Z1510,(R u61 Z2720 61),Z3954⟩,⟨Z817,(R u98 Z1826 98),Z3117,Z4061⟩⟩,⟨⟨(R u39 (R u23 Z310 23) 39),(R u82 Z1114 82),(R (R Z2193 u47 47) u59 59),Z3619⟩,⟨Z542,Z1369,(R (R Z2486 u111 111) u128 128),Z3863⟩,⟨(R Z720 u110 110),(R u127 (R u95 Z1586 95) 127),(R Z2804 u126 126),Z3974⟩,⟨(R u18 Z896 18),Z1905,(R u61 Z3187 61),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4097,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z906 82),(R u34 Z1917 34),Z3319⟩,⟨(R u39 (R u23 Z319 23) 39),Z1126,(R (R Z2217 u111 111) u123 123),Z3639⟩,⟨Z547,Z1394,(R Z2538 u97 97),Z3872⟩,⟨Z729,(R u95 (R Z1600 u87 87) 95),(R (R Z2883 u55 55) u64 64),Z3979⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4137,(R u65 Z117 65),(R u65 Z117 65)⟩,Z963,(R u39 Z2014 39),Z3439⟩,⟨Z395,Z1222,Z2241,Z3716⟩,⟨Z605,Z1426,(R (R Z2641 u119 119) u123 123),Z3913⟩,⟨Z782,(R u34 (R Z1729 u2 2) 34),Z2948,Z4009⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4156,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1000 82),Z2068,Z3496⟩,⟨(R u65 Z437 65),Z1280,Z2267,Z3774⟩,⟨Z645,(R u61 Z1466 61),Z2681,Z3936⟩,⟨Z804,(R (R Z1794 u97 97) u103 103),Z3007,Z4047⟩⟩,⟨⟨Z247,(R u18 Z1081 18),(R u34 Z2131 34),Z3577⟩,⟨Z519,(R u82 Z1325 82),Z2344,Z3831⟩,⟨Z677,Z1516,(R (R Z2748 u119 119) u125 125),Z3959⟩,⟨Z822,(R u98 Z1838 98),(R u63 (R u61 Z3125 61) 63),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4116,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z912 82),(R u98 Z1937 98),Z3327⟩,⟨(R (R Z350 u87 87) u103 103),(R (R (R u23 Z1154 23) u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3665⟩,⟨Z559,Z1399,(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R (R Z2907 u119 119) u128 128),Z3985⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4141,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z971 18),(R u39 Z2021 39),Z3452⟩,⟨Z402,Z1227,Z2252,Z3724⟩,⟨Z613,Z1433,Z2647,(R Z3917 u126 126)⟩,⟨Z786,(R u98 Z1739 98),(R (R Z2961 u123 123) u125 125),(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4160,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1012 82),(R u109 Z2096 109),Z3524⟩,⟨(R u65 Z449 65),Z1288,Z2271,Z3791⟩,⟨Z652,(R u95 Z1484 95),Z2692,Z3940⟩,⟨Z810,(R u34 Z1802 34),Z3071,Z4051⟩⟩,⟨⟨Z288,(R u18 Z1088 18),(R u98 Z2151 98),Z3602⟩,⟨Z525,Z1337,(R (R Z2458 u47 47) u64 64),Z3848⟩,⟨Z698,Z1529,Z2767,Z3964⟩,⟨(R u18 (R u1 Z838 1) 18),Z1850,(R u63 (R u61 Z3137 61) 63),Z4073⟩⟩⟩,⟨⟨⟨⟨Z88,Z4120,Z88,Z88⟩,(R u23 Z922 23),(R u98 Z1950 98),Z3337⟩,⟨Z374,(R u23 Z1185 23),Z2228,Z3683⟩,⟨Z565,Z1403,(R u98 (R u82 Z2587 82) 98),Z3901⟩,⟨(R u95 Z762 95),(R u95 Z1640 95),Z2912,Z3989⟩⟩,⟨⟨⟨Z139,Z4145,Z139,Z139⟩,(R u18 Z981 18),Z2053,Z3464⟩,⟨(R u1 Z411 1),Z1235,Z2256,Z3760⟩,⟨Z617,Z1440,Z2656,Z3924⟩,⟨Z790,(R u39 Z1751 39),Z2966,Z4036⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4164 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1048,Z2106,Z3540⟩,⟨Z486,(R u18 Z1299 18),(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3799⟩,⟨(R u109 Z657 109),Z1500,Z2700,Z3946⟩,⟨Z814,(R u34 Z1813 34),(R (R Z3093 u59 59) u64 64),Z4058⟩⟩,⟨⟨Z300,(R u82 Z1108 82),(R Z2166 u110 110),Z3616⟩,⟨Z531,(R (R Z1366 u31 31) u59 59),(R (R Z2483 u110 110) u111 111),Z3860⟩,⟨Z714,Z1540,Z2783,Z3970⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z1887 109),(R u61 Z3184 61),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4133,(R u1 Z99 1),(R u1 Z99 1)⟩,Z937,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3395⟩,⟨Z382,(R u23 Z1190 23),Z2233,Z3697⟩,⟨Z590,Z1412,(R (R Z2616 u55 55) u59 59),Z3907⟩,⟨Z778,(R u34 (R u1 Z1668 1) 34),(R u61 Z2931 61),Z4000⟩⟩,⟨⟨⟨Z175,(R Z4152 u126 126),Z175,Z175⟩,(R u18 Z985 18),Z2057,Z3489⟩,⟨(R u1 Z421 1),Z1265,Z2261,Z3764⟩,⟨Z621,(R u61 Z1454 61),Z2673,Z3931⟩,⟨Z794,Z1780,Z2990,Z4043⟩⟩,⟨⟨(R u65 Z233 65),(R Z1070 u87 87),(R u34 Z2119 34),Z3559⟩,⟨Z512,(R u18 Z1306 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3826⟩,⟨(R u109 Z663 109),Z1512,Z2732,Z3955⟩,⟨Z818,(R u98 Z1827 98),(R (R Z3118 u123 123) u128 128),Z4062⟩⟩,⟨⟨(R u23 Z314 23),(R u82 Z1115 82),(R (R Z2195 u47 47) u59 59),Z3620⟩,⟨Z543,Z1370,Z2488,Z3864⟩,⟨(R Z721 u110 110),(R u127 (R u95 Z1589 95) 127),(R Z2805 u126 126),Z3975⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1906 34),Z3195,Z4087⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
