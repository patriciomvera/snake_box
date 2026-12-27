import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2083950 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241680498) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8265006124671624773784) (lf 127007486189767) (lf 134706483716307)) (node (node (lf 43432789794827) (lf 737347) (lf 43432789794827) (lf 43432789794827)) (lf 129205167055019) (lf 50033618231379) (lf 3244315)) (node (node (lf 47830433718279) (lf 136355683172466) (lf 47830433718279) (lf 47830433718279)) (lf 92487031319405306755432466) (lf 136904298930391) (lf 3490145)) (node (lf 102815008776331) (lf 7084382990303170461848) (lf 1892455) (lf 126454038577176))) (node (node (node (lf 9597689991) (lf 131953073193006) (lf 9597689991) (lf 9597689991)) (lf 1482921) (lf 598025) (lf 16712114389)) (node (node (lf 113811198697611) (lf 13825163342) (lf 113811198697611) (lf 113811198697611)) (lf 1433647) (lf 7852499029) (lf 3326247)) (node (lf 118209782161559) (lf 7852171285) (lf 6241869907) (lf 3309941)) (node (lf 1302559) (lf 12953542813) (lf 132506789404873) (lf 10469720092))) (node (node (node (lf 110512261243017) (lf 136351656640566) (lf 110512261243017) (lf 110512261243017)) (lf 127005875314855) (lf 927853687049044106) (lf 1121530463204868280)) (node (node (lf 792721505079378060) (lf 133055269191766) (lf 792721505079378060) (lf 792721505079378060)) (lf 35737416622121) (lf 47834326425623) (lf 3375425)) (node (lf 101715094462613) (lf 1396146124410372118) (lf 123709890928797) (lf 86871082516496)) (node (lf 35736342749213) (lf 175926222979120) (lf 130307900334251) (lf 113260301500446))) (node (node (node (lf 7453250302387237781643) (lf 13087801408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879653513) (lf 13893165199) (lf 3227907)) (node (node (lf 14161240211) (lf 15704342629) (lf 14161240211) (lf 14161240211)) (lf 132504104607917) (lf 1777753) (lf 3440975)) (node (lf 17044376608779) (lf 106115288719541) (lf 15101304993) (lf 133050571571216)) (node (lf 53330676293657) (lf 1728707) (lf 15906480301) (lf 12483584058)))) (node (node (node (node (lf 1597575) (lf 102266258800686) (lf 1597575) (lf 1597575)) (lf 417827) (lf 127008023109831) (lf 134156727894226)) (node (node (lf 43433863667727) (lf 1876163) (lf 43433863667727) (lf 43433863667727)) (lf 8633859947400709554314) (lf 63227757748243) (lf 3408159)) (node (lf 30238650327047) (lf 102816619585683) (lf 136903762043033) (lf 3309923)) (node (lf 10478164982626875818004) (lf 9150449853405299277976) (lf 1612345848116068390) (lf 136349643374616))) (node (node (node (lf 11208351879) (lf 105565330604086) (lf 11208351879) (lf 11208351879)) (lf 1876149) (lf 15638143177) (lf 1693419988130267224)) (node (node (lf 113811198828687) (lf 126457662455886) (lf 113811198828687) (lf 113811198828687)) (lf 1360113478899417102) (lf 14832804051) (lf 3457327)) (node (lf 118209782210711) (lf 16443154611) (lf 6107586587) (lf 3424633)) (node (lf 1288047087694561294) (lf 12550774941) (lf 128108608430249) (lf 126454307012636))) (node (node (node (lf 1812062219) (lf 113262180548666) (lf 1812062219) (lf 1812062219)) (lf 127005338427527) (lf 893005) (lf 876635)) (node (node (lf 1812127763) (lf 1876058) (lf 1812127763) (lf 1812127763)) (lf 62126769446957) (lf 1540278906820018198) (lf 3506497)) (node (lf 119307817394327) (lf 100617327796375) (lf 14832738461) (lf 102264245534736)) (node (lf 53328528793625) (lf 12953526449) (lf 129758144512170) (lf 10604027934))) (node (node (node (lf 95117487743115) (lf 123158187999296) (lf 95117487743115) (lf 95117487743115)) (lf 15637749897) (lf 6510207049) (lf 3350935)) (node (node (lf 15944596496403) (lf 16241279077) (lf 15944596496403) (lf 15944596496403)) (lf 132503030800529) (lf 66526963769431) (lf 3227987)) (node (lf 50031738724379) (lf 106115288719513) (lf 106994141370980030466244642) (lf 10939990040)) (node (lf 106113677910169) (lf 1679555) (lf 7584161841) (lf 1597603)))) (node (node (node (node (lf 1335443) (lf 113261375242286) (lf 1335443) (lf 1335443)) (lf 1466531) (lf 7896134315035445444742) (lf 2007157)) (node (node (lf 113809185431691) (lf 15705071722) (lf 113809185431691) (lf 113809185431691)) (lf 1417387) (lf 133605092909203) (lf 3522847)) (node (lf 84023517546404981246148614) (lf 6863008549520194945170) (lf 136904298930377) (lf 3457383)) (node (lf 10537361557) (lf 3959775259) (lf 127558852821190) (lf 95667980976156))) (node (node (node (lf 13356032135) (lf 117659958689846) (lf 13356032135) (lf 13356032135)) (lf 56628540137479) (lf 1663051) (lf 136905641238745)) (node (node (lf 7600842271574581174406) (lf 136353267253326) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 96218744414351) (lf 16443449557) (lf 3326259)) (node (lf 7896026205551489900690) (lf 1482901) (lf 53332555817045) (lf 3187075)) (node (lf 10805829775) (lf 1581237) (lf 136904835670185) (lf 136349911810076))) (node (node (node (lf 10403029131) (lf 12483076154) (lf 10403029131) (lf 10403029131)) (lf 8486322021408760414342) (lf 15906611405) (lf 16443613405)) (node (node (lf 10134659219) (lf 16241279066) (lf 10134659219) (lf 10134659219)) (lf 132503030849709) (lf 14564384967) (lf 3195205)) (node (lf 6789122479188201341064) (lf 100617260679318) (lf 1843359) (lf 113259361976336)) (node (lf 18143888220177) (lf 106115221553312) (lf 1941613) (lf 131951999451166))) (node (node (node (lf 112711552868493) (lf 128655746220096) (lf 112711552868493) (lf 112711552868493)) (lf 58827831894059) (lf 7583948817) (lf 3547567)) (node (node (lf 117108525703317) (lf 128658296356966) (lf 117108525703317) (lf 117108525703317)) (lf 8855234388183685070992) (lf 66526963769429) (lf 3473751)) (node (lf 50029859659787) (lf 136901614297241) (lf 8929278099347788546210) (lf 105563317338136)) (node (lf 106113677893785) (lf 1745101) (lf 132506990739632) (lf 14362632278)))) (node (node (node (node (lf 2617368583) (lf 11677769774) (lf 2617368583) (lf 2617368583)) (lf 1384611) (lf 598087) (lf 136905641320629)) (node (node (lf 96217938927759) (lf 16241942642) (lf 96217938927759) (lf 96217938927759)) (lf 15906250925) (lf 5973385299) (lf 3326245)) (node (lf 87421443301511) (lf 3557187605) (lf 9150593986187843240136) (lf 3441009)) (node (lf 14832378013) (lf 12550758555) (lf 1908841) (lf 10469531676))) (node (node (node (lf 92919001325703) (lf 15369420854) (lf 92919001325703) (lf 92919001325703)) (lf 100617059377319) (lf 129206509478091) (lf 136905574121688)) (node (node (lf 97317584773257) (lf 15369683030) (lf 97317584773257) (lf 97317584773257)) (lf 96768768655502) (lf 16443416725) (lf 3506487)) (node (lf 48930482233367) (lf 11437233557518980268054) (lf 53332555767837) (lf 3416479)) (node (lf 720663361889681550) (lf 1482909) (lf 9150634525732254580904) (lf 102265185058846))) (node (node (node (lf 13624270987) (lf 131953878499386) (lf 13624270987) (lf 13624270987)) (lf 12416524455) (lf 1695823) (lf 16376496348)) (node (node (lf 10403111059) (lf 128657893703776) (lf 10403111059) (lf 10403111059)) (lf 106114751783057) (lf 14430134423) (lf 3211591)) (node (lf 7969822190145161576584) (lf 66524816023607) (lf 123159665295518) (lf 15369109520)) (node (lf 53328528777233) (lf 680003) (lf 15906726093) (lf 11678277678))) (node (node (node (lf 25840603766799) (lf 13825065027) (lf 25840603766799) (lf 25840603766799)) (lf 129204361732267) (lf 6510157841) (lf 3211543)) (node (node (lf 17044108140563) (lf 133056611369066) (lf 17044108140563) (lf 17044108140563)) (lf 1466419) (lf 66526426767385) (lf 3244381)) (node (lf 87421711769739) (lf 106115288604825) (lf 1876195) (lf 117657945423896)) (node (lf 106113677861009) (lf 1630279) (lf 1990771) (lf 15704342563))))) (node (node (node (node (node (lf 1138823) (lf 16643981347) (lf 1138823) (lf 1138823)) (lf 8265006124671624773776) (lf 113812943986823) (lf 134706483716275)) (node (node (lf 43433863536651) (lf 1597530) (lf 43433863536651) (lf 43433863536651)) (lf 129204361715851) (lf 63227757764691) (lf 3375389)) (node (lf 47832447000599) (lf 102816619602099) (lf 123709622509721) (lf 3514795)) (node (lf 711654513434574986) (lf 9150449853405433594024) (lf 57731273252903) (lf 128653061865496))) (node (node (node (lf 11208302727) (lf 133052584837166) (lf 11208302727) (lf 11208302727)) (lf 1876137) (lf 14564270279) (lf 16712114357)) (node (node (lf 96217938911367) (lf 123159127523406) (lf 96217938911367) (lf 96217938911367)) (lf 26941189349415) (lf 6241820693) (lf 3309867)) (node (lf 100615985488019) (lf 12416622771) (lf 51133398278171) (lf 3342709)) (node (lf 10551681742394114621454) (lf 1581243) (lf 132506789404841) (lf 123155772080156))) (node (node (node (lf 756688309946753158) (lf 105565599039546) (lf 756688309946753158) (lf 756688309946753158)) (lf 127004935774343) (lf 1053954476615417994) (lf 942187)) (node (node (lf 792721505079378056) (lf 136353804124246) (lf 792721505079378056) (lf 792721505079378056)) (lf 35737416622097) (lf 1540279456911474758) (lf 3408193)) (node (lf 119307280507029) (lf 101717107957927) (lf 15101305037) (lf 10939924496)) (node (lf 53328528793629) (lf 175926222979104) (lf 130307900137643) (lf 117658348077086))) (node (node (node (lf 1155085) (lf 113262583201856) (lf 1155085) (lf 1155085)) (lf 15637815465) (lf 113813011087502) (lf 3285391)) (node (node (lf 14161436819) (lf 15705350250) (lf 14161436819) (lf 14161436819)) (lf 132503030833297) (lf 53332287348821) (lf 3457359)) (node (lf 32437673631771) (lf 101717107974297) (lf 15101272225) (lf 136349106503696)) (node (lf 53330676293649) (lf 1859779) (lf 8855504637150434525356) (lf 12885426211)))) (node (node (node (node (lf 1204363) (lf 105564793733166) (lf 1204363) (lf 1204363)) (lf 811043) (lf 127007486173319) (lf 134156727894194)) (node (node (lf 81605370723237347941498886) (lf 15435874371) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 8633913990596238000266) (lf 102158438020455122562727954) (lf 3440927)) (node (lf 47830836371463) (lf 133603213631667) (lf 136904298930389) (lf 3342691)) (node (lf 10478164982626875817996) (lf 1531963) (lf 1612345298024710182) (lf 86871887822876))) (node (node (node (lf 13355835527) (lf 12214362166) (lf 13355835527) (lf 13355835527)) (lf 1026919682631073954) (lf 14564270217) (lf 1693419988130267192)) (node (node (lf 6420178585566483398790) (lf 128656685744206) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1360113478899384334) (lf 16443416787) (lf 3522863)) (node (lf 118209782145159) (lf 1515701) (lf 6107521051) (lf 3449251)) (node (lf 1288046537603203086) (lf 1532077) (lf 136905372803273) (lf 128653330300956))) (node (node (node (lf 2885902347) (lf 117660227125306) (lf 2885902347) (lf 2885902347)) (lf 127005875298439) (lf 14832738507) (lf 876603)) (node (node (lf 5570224147) (lf 15435874394) (lf 5570224147) (lf 5570224147)) (lf 62126769446953) (lf 14564384979) (lf 3522881)) (node (lf 119307280507017) (lf 101167352135846) (lf 1008927826794610844) (lf 105562780467216)) (node (lf 35736342749201) (lf 12953526433) (lf 129758144315562) (lf 15369224222))) (node (node (node (lf 112710479093899) (lf 12885729344) (lf 112710479093899) (lf 112710479093899)) (lf 8560118009301034123400) (lf 7583948873) (lf 3449251)) (node (node (lf 86321931657363) (lf 16242221170) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607889) (lf 53332287348761) (lf 3342675)) (node (lf 32437673615379) (lf 136902151184567) (lf 133606435250403) (lf 95667712540696)) (node (lf 106113677910161) (lf 1679561) (lf 1657386792527921200) (lf 13825064995)))) (node (node (node (node (lf 1597587) (lf 117659421818926) (lf 1597587) (lf 1597587)) (lf 1859747) (lf 8486430125394151096454) (lf 13724904574675183108148)) (node (node (lf 87420906365063) (lf 16107044931) (lf 87420906365063) (lf 87420906365063)) (lf 15906218155) (lf 963886882651390098) (lf 3178789)) (node (lf 87421443301523) (lf 8929043885775664726162) (lf 123709622395033) (lf 3506535)) (node (lf 10537361549) (lf 1414162721943142426) (lf 127558852821158) (lf 100066027552796))) (node (node (node (lf 7305658333200028598407) (lf 12214550582) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 88858040197222780681601030) (lf 50033081294923) (lf 136905641238713)) (node (node (lf 7600842271574514024582) (lf 14362034262) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 792729753094504590) (lf 14564368533) (lf 3359031)) (node (lf 7896026205551489900678) (lf 2007221) (lf 53332555817037) (lf 3219847)) (node (lf 10671579287) (lf 12953428125) (lf 9150666052579048063176) (lf 10940039198))) (node (node (node (lf 11476770955) (lf 15369453626) (lf 11476770955) (lf 11476770955)) (lf 1384489) (lf 14832738445) (lf 2007277)) (node (node (lf 10403094675) (lf 16643981402) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 14564384919) (lf 3227973)) (node (lf 7969714099905612644488) (lf 1515577) (lf 1761487) (lf 117657408552976)) (node (lf 35736342732825) (lf 1597507) (lf 16175177963) (lf 133051511095326))) (node (node (node (lf 918828892453707914) (lf 131954281152576) (lf 918828892453707914) (lf 918828892453707914)) (lf 90068884532266470469812234) (lf 7584096333) (lf 3383707)) (node (node (lf 954862087250813074) (lf 131956831289446) (lf 954862087250813074) (lf 954862087250813074)) (lf 8855301943827497320592) (lf 66526426865689) (lf 3490135)) (node (lf 50031738740763) (lf 106115288703129) (lf 827491) (lf 10201096216)) (node (lf 123705863938201) (lf 1876173) (lf 16175169712) (lf 737315)))) (node (node (node (node (lf 2617434119) (lf 15369355310) (lf 2617434119) (lf 2617434119)) (lf 1417379) (lf 5973286983) (lf 16443662549)) (node (node (lf 113811198713999) (lf 16643981379) (lf 113811198713999) (lf 113811198713999)) (lf 1417357) (lf 6241820755) (lf 3162407)) (node (lf 100615985504407) (lf 7852171315) (lf 8265118743802991411352) (lf 3457393)) (node (lf 14832345237) (lf 102816283967642) (lf 66528037642343) (lf 13087506460))) (node (node (node (lf 92919001391241) (lf 128655075131446) (lf 92919001391241) (lf 92919001391241)) (lf 96218610196615) (lf 129206375243915) (lf 136905574121656)) (node (node (lf 6493974569610265067656) (lf 126458199326806) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 96218677297294) (lf 9003002018649834406036) (lf 3522871)) (node (lf 84628054252200188107210772) (lf 1396146674501828646) (lf 53332555702301) (lf 3383707)) (node (lf 1318945) (lf 1417373) (lf 9150666052578913616040) (lf 105563719991326))) (node (node (node (lf 11476885643) (lf 133053390143546) (lf 11476885643) (lf 11476885643)) (lf 11342766217) (lf 1504245711217672206) (lf 3162371)) (node (node (lf 12013723795) (lf 131956428636256) (lf 12013723795) (lf 12013723795)) (lf 132504104607919) (lf 118211661586583) (lf 3342663)) (node (lf 7969822190145161560200) (lf 66524279136281) (lf 1843297) (lf 126453501706256)) (node (lf 53330676293661) (lf 811075) (lf 15906726061) (lf 12214255651))) (node (node (node (lf 43432789811215) (lf 13826023502) (lf 43432789811215) (lf 43432789811215)) (lf 129205167038635) (lf 7584096273) (lf 3424537)) (node (node (lf 17044108140551) (lf 136355146301546) (lf 17044108140551) (lf 17044108140551)) (lf 32439284441139) (lf 136903762043093) (lf 3318163)) (node (lf 102814874558611) (lf 136902151184553) (lf 1908965) (lf 10201284632)) (node (lf 123705863905425) (lf 56630687948871) (lf 7852679219) (lf 15704809578))))) (node (node (node (node (node (lf 1204359) (lf 16644333688) (lf 1204359) (lf 1204359)) (lf 319523) (lf 127008023060679) (lf 134706483585203)) (node (node (lf 25840603750407) (lf 15033172035) (lf 25840603750407) (lf 25840603750407)) (lf 129205167022219) (lf 63228026216531) (lf 3391773)) (node (lf 30238650327059) (lf 133602945179827) (lf 136903762043081) (lf 3539297)) (node (lf 837756402512576650) (lf 9150449853405433594008) (lf 1612345848116297798) (lf 131951596797976))) (node (node (node (lf 13355786375) (lf 136351119769646) (lf 13355786375) (lf 13355786375)) (lf 1482925) (lf 15638012103) (lf 9150688575524852891828)) (node (node (lf 113810124955783) (lf 13825253454) (lf 113810124955783) (lf 113810124955783)) (lf 26941189316623) (lf 7852433429) (lf 3359023)) (node (lf 118209782145171) (lf 1482931) (lf 6241869851) (lf 3252619)) (node (lf 1288047087694594070) (lf 12550840477) (lf 136904835915977) (lf 10469810204))) (node (node (node (lf 900812294115631238) (lf 12482797626) (lf 900812294115631238) (lf 900812294115631238)) (lf 100617059360903) (lf 1679437) (lf 942171)) (node (node (lf 792721505079361672) (lf 15033172058) (lf 792721505079361672) (lf 792721505079361672)) (lf 62126769446959) (lf 1540279456911474710) (lf 3440961)) (node (lf 88520954929289) (lf 101717107957911) (lf 15101304989) (lf 95667175669776)) (node (lf 18144022437905) (lf 175926222913568) (lf 129207851638955) (lf 10603937822))) (node (node (node (lf 9887797121270329483274) (lf 117660629778496) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 12416524425) (lf 6510207053) (lf 3293443)) (node (node (lf 7748434236364146507923) (lf 16107044965) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751733905) (lf 66526426882133) (lf 3490127)) (node (lf 50029859676187) (lf 136901614297269) (lf 123709823844512) (lf 85772107743256)) (node (lf 88521357631641) (lf 11953940565911115726914) (lf 1974385) (lf 12886237248)))) (node (node (node (node (lf 1335435) (lf 11677491246) (lf 1335435) (lf 1335435)) (lf 1368227) (lf 127008023044231) (lf 134156727763122)) (node (node (lf 87420906365067) (lf 15436636262) (lf 87420906365067) (lf 87420906365067)) (lf 7315234859) (lf 133605092925651) (lf 3473695)) (node (lf 47832447049751) (lf 133602945163411) (lf 123709622493337) (lf 3359079)) (node (lf 10805813403) (lf 3959840811) (lf 128108608643239) (lf 10469269532))) (node (node (node (lf 11208417415) (lf 13087719478) (lf 11208417415) (lf 11208417415)) (lf 1368103) (lf 15638012041) (lf 1693419988130136120)) (node (node (lf 7600770206283894702214) (lf 131955220676686) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1360112928808026126) (lf 14295916693) (lf 3277107)) (node (lf 6715326495144419672198) (lf 12416622741) (lf 12765561280206010400794) (lf 3506553)) (node (lf 10805829787) (lf 1532061) (lf 136905372803241) (lf 131951865233436))) (node (node (node (lf 5033385995) (lf 12482986042) (lf 5033385995) (lf 5033385995)) (lf 6715398561535624495238) (lf 15906480331) (lf 745531)) (node (node (lf 3422773267) (lf 15704342618) (lf 3422773267) (lf 3422773267)) (lf 62126769446929) (lf 119311441748167) (lf 3547567)) (node (lf 119309428007063) (lf 101167352135830) (lf 1843415) (lf 9664225296)) (node (lf 53328528793617) (lf 12953460897) (lf 1062978719843958954) (lf 126454441230366))) (node (node (node (lf 95118293082253) (lf 15369502784) (lf 95118293082253) (lf 95118293082253)) (lf 1400875) (lf 7584096335) (lf 3482023)) (node (node (lf 99516071190675) (lf 16643981413) (lf 99516071190675) (lf 99516071190675)) (lf 7084346957107568115856) (lf 66526426882121) (lf 3359063)) (node (lf 50029859659795) (lf 101717107875993) (lf 8634112179769926238370) (lf 100065759117336)) (node (lf 123708011454623) (lf 1745097) (lf 132507057856689) (lf 13825761358)))) (node (node (node (node (lf 873787397950750854) (lf 11677679662) (lf 873787397950750854) (lf 873787397950750854)) (lf 434217) (lf 8486466154191170060422) (lf 16712114419)) (node (node (lf 96216999387271) (lf 16107724912) (lf 96216999387271) (lf 96216999387271)) (lf 1450157) (lf 1089987672217763986) (lf 3260709)) (node (lf 100615582834835) (lf 8929061900174174208146) (lf 136904298930329) (lf 3539303)) (node (lf 14832345243) (lf 12550824107) (lf 127558852591782) (lf 102265050841116))) (node (node (node (lf 1122313) (lf 123157516910646) (lf 1122313) (lf 1122313)) (lf 88859811084653856798556166) (lf 50033081278475) (lf 136905641107641)) (node (node (lf 1187857) (lf 123159664394326) (lf 1187857) (lf 1187857)) (lf 96768768688294) (lf 16443482325) (lf 3424567)) (node (lf 7896026205551422750854) (lf 16443154581) (lf 53332555816989) (lf 3244411)) (node (lf 10671579279) (lf 1581229) (lf 9150666052579048063144) (lf 95668115193886))) (node (node (node (lf 10403045515) (lf 126456320278586) (lf 10403045515) (lf 10403045515)) (lf 7046832169) (lf 15906480269) (lf 2007261)) (node (node (lf 12013707411) (lf 15369764960) (lf 12013707411) (lf 12013707411)) (lf 97318524493969) (lf 119311441649815) (lf 3293509)) (node (lf 7969822190145161576596) (lf 35737953558581) (lf 1761439) (lf 9664413712)) (node (lf 53328528777241) (lf 581699) (lf 132507057873101) (lf 136350046027806))) (node (node (node (lf 918828892453732493) (lf 133053792796736) (lf 918828892453732493) (lf 918828892453732493)) (lf 102816082665643) (lf 6510190609) (lf 3293453)) (node (node (lf 954862087519248530) (lf 136354877866086) (lf 954862087519248530) (lf 954862087519248530)) (lf 8855301943827497287824) (lf 66526963769417) (lf 3539287)) (node (lf 85232590957988797898440714) (lf 136902151184565) (lf 860261) (lf 13087473688)) (node (lf 123705863938193) (lf 1876181) (lf 16175136944) (lf 1335386)))) (node (node (node (node (lf 4764917767) (lf 126455514972206) (lf 4764917767) (lf 4764917767)) (lf 1482915) (lf 729161) (lf 16443662517)) (node (node (lf 96217938911371) (lf 16644595832) (lf 96217938911371) (lf 96217938911371)) (lf 1941677) (lf 7852466261) (lf 3211559)) (node (lf 100615582834823) (lf 3825639445) (lf 9150562459341049888920) (lf 3482023)) (node (lf 14832345229) (lf 12953542837) (lf 66528037642313) (lf 113260167282716))) (node (node (node (lf 110511187435657) (lf 131953610063926) (lf 110511187435657) (lf 110511187435657)) (lf 127005338443943) (lf 129206509461643) (lf 136905573990584)) (node (node (lf 720655664502898824) (lf 128657222615126) (lf 720655664502898824) (lf 720655664502898824)) (lf 1450033) (lf 1761367) (lf 3391803)) (node (lf 84628054252200188107210760) (lf 1396146674501828630) (lf 12839352759550854397980) (lf 83572547584016)) (node (lf 18144022470681) (lf 864793395117523100) (lf 1925227) (lf 10603749406))) (node (node (node (lf 13624369291) (lf 136351925076026) (lf 13624369291) (lf 13624369291)) (lf 15637749927) (lf 13893198023) (lf 3187075)) (node (node (lf 14161207443) (lf 133055940280416) (lf 14161207443) (lf 14161207443)) (lf 132503030849681) (lf 14430036119) (lf 3342667)) (node (lf 1269787) (lf 66524816023605) (lf 1585320401323098144) (lf 128652524994576)) (node (lf 35736342700049) (lf 1630403) (lf 16175177933) (lf 12215148598))) (node (node (node (lf 43433863553039) (lf 14362001475) (lf 43433863553039) (lf 43433863553039)) (lf 129204227498123) (lf 12396644405983100600336) (lf 3490073)) (node (node (lf 30238650343447) (lf 133057014022256) (lf 30238650343447) (lf 30238650343447)) (lf 32439284424723) (lf 119311441764505) (lf 3375457)) (node (lf 102814874558603) (lf 136902151184537) (lf 1941733) (lf 123155503644696)) (node (lf 123708011454617) (lf 47834057990151) (lf 7718330419) (lf 16107044899))))) (node (node (node (node (node (lf 1335431) (lf 100067235512366) (lf 1335431) (lf 1335431)) (lf 352291) (lf 127007083520135) (lf 133605898215603)) (node (node (lf 43432789794823) (lf 15033983072) (lf 43432789794823) (lf 43432789794823)) (lf 6862972516324592599178) (lf 50033618214931) (lf 3359007)) (node (lf 47830836371475) (lf 133603213615283) (lf 119311441666201) (lf 3162467)) (node (lf 1286173) (lf 9150449853405433495704) (lf 1612345848116297766) (lf 133051108442136))) (node (node (node (lf 10134610055) (lf 102266795671606) (lf 10134610055) (lf 10134610055)) (lf 1876141) (lf 13490512009) (lf 2039929)) (node (node (lf 113811198697607) (lf 15369617486) (lf 113811198697607) (lf 113811198697607)) (lf 1360113478899417126) (lf 14564368595) (lf 3440943)) (node (lf 100615985488007) (lf 12148170901) (lf 6107586635) (lf 3375481)) (node (lf 1288047087694594062) (lf 1532085) (lf 136904835915945) (lf 15369207836))) (node (node (node (lf 1138699) (lf 13087752250) (lf 1138699) (lf 1138699)) (lf 127005875364007) (lf 761933) (lf 942139)) (node (node (lf 3422724115) (lf 827482) (lf 3422724115) (lf 3422724115)) (lf 62125695688721) (lf 1540279456911376406) (lf 3473729)) (node (lf 101715631349911) (lf 101717107859607) (lf 14832803997) (lf 100065222246416)) (node (lf 35736342749209) (lf 1441187618644951072) (lf 129758144512202) (lf 123155906297886))) (node (node (node (lf 86321394720907) (lf 12885639232) (lf 86321394720907) (lf 86321394720907)) (lf 15637881001) (lf 7583948877) (lf 3326211)) (node (node (lf 1220629) (lf 16108003440) (lf 1220629) (lf 1220629)) (lf 132504104607913) (lf 53332287348809) (lf 3244369)) (node (lf 50029725442067) (lf 106115288719529) (lf 1859683) (lf 86871619387416)) (node (lf 88521357598865) (lf 1646787) (lf 7584194609) (lf 1335363)))) (node (node (node (node (lf 1597579) (lf 13087653934) (lf 1597579) (lf 1597579)) (lf 1400995) (lf 8486466157489772093634) (lf 133605831098546)) (node (node (lf 96216999387275) (lf 15704342595) (lf 96216999387275) (lf 96216999387275)) (lf 11879686315) (lf 133604958691475) (lf 3490079)) (node (lf 47832446984199) (lf 133603213598867) (lf 136903762026649) (lf 3424615)) (node (lf 86322065875085) (lf 3959840795) (lf 128108608413863) (lf 10940022812))) (node (node (node (lf 13355901063) (lf 113261912113206) (lf 13355901063) (lf 13355901063)) (lf 56628540203047) (lf 1044953874296258696) (lf 1693419987324829752)) (node (node (lf 7600842271574581174410) (lf 133054732320846) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 97318524477583) (lf 14832836821) (lf 3309875)) (node (lf 7895918115861830975622) (lf 16443187381) (lf 1810525) (lf 3539321)) (node (lf 10805829783) (lf 12953493661) (lf 132506789159081) (lf 133051376877596))) (node (node (node (lf 9597722763) (lf 123157785346106) (lf 9597722763) (lf 9597722763)) (lf 8486285992611741450374) (lf 13758980237) (lf 1702423338423107642)) (node (node (lf 5570453523) (lf 16107044954) (lf 5570453523) (lf 5570453523)) (lf 97318524526737) (lf 119311441748119) (lf 3178821)) (node (lf 119309428072601) (lf 101167352037526) (lf 1843407) (lf 13087408144)) (node (lf 53330676293663) (lf 106115288670369) (lf 129207784521898) (lf 128653464518686))) (node (node (node (lf 112710479126669) (lf 126456722931776) (lf 112710479126669) (lf 112710479126669)) (lf 32438747488267) (lf 6510206993) (lf 3514795)) (node (node (lf 99516339658901) (lf 16644874360) (lf 99516339658901) (lf 99516339658901)) (lf 8855301943827497320616) (lf 66526426882073) (lf 3424599)) (node (lf 32437673615371) (lf 136901614297257) (lf 8929260084949279064226) (lf 102264782405656)) (node (lf 88521223381137) (lf 1876169) (lf 16175169768) (lf 14362001443)))) (node (node (node (node (lf 1105927) (lf 123156980039726) (lf 1105927) (lf 1105927)) (lf 10773348927599370633250) (lf 8486466157489704943750) (lf 136905641320661)) (node (node (lf 113809185431687) (lf 16241279043) (lf 113809185431687) (lf 113809185431687)) (lf 11879686285) (lf 1744981) (lf 3309861)) (node (lf 118207768879251) (lf 1482805) (lf 136903761928345) (lf 3375473)) (node (lf 10805813389) (lf 12550824091) (lf 127008761233574) (lf 105563585773596))) (node (node (node (lf 84122371432583) (lf 12214640694) (lf 84122371432583) (lf 84122371432583)) (lf 88859811120682653817520134) (lf 99740291233316286277107722) (lf 136904835801273)) (node (node (lf 88520417992841) (lf 14362124374) (lf 88520417992841) (lf 88520417992841)) (lf 96768768688270) (lf 14832803989) (lf 3473719)) (node (lf 1253401) (lf 1499191) (lf 51133398229021) (lf 3342715)) (node (lf 10671546511) (lf 1581213) (lf 8855486620552901755048) (lf 100066161770526))) (node (node (node (lf 11476787339) (lf 128655343566906) (lf 11476787339) (lf 11476787339)) (lf 11879653543) (lf 1062970472097464460) (lf 1941725)) (node (node (lf 14161191059) (lf 126458870415456) (lf 14161191059) (lf 14161191059)) (lf 132503030849705) (lf 14430134471) (lf 3342661)) (node (lf 7969822186296669536392) (lf 35737953558553) (lf 1695903) (lf 123154966773776)) (node (lf 35736342732817) (lf 614467) (lf 132507057873069) (lf 11677319203))) (node (node (node (lf 1171471) (lf 136352327729216) (lf 1171471) (lf 1171471)) (lf 96218878664843) (lf 7584096329) (lf 3244303)) (node (node (lf 1237015) (lf 131957099724906) (lf 1237015) (lf 1237015)) (lf 8855301943827363070096) (lf 66526963769369) (lf 3359067)) (node (lf 87421711769747) (lf 136901614280857) (lf 958565) (lf 113259898847256)) (node (lf 123708011454621) (lf 1026937276964864194) (lf 132506990739632) (lf 15033720928)))) (node (node (node (node (lf 4765048839) (lf 128654538260526) (lf 4765048839) (lf 4765048839)) (lf 1417385) (lf 860233) (lf 134706483601589)) (node (node (lf 113810124955787) (lf 117661569302606) (lf 113810124955787) (lf 113810124955787)) (lf 15906218125) (lf 5973385237) (lf 3309863)) (node (lf 118207768879239) (lf 7852204085) (lf 9150593986187708924056) (lf 3539313)) (node (lf 8117288054694580748428) (lf 12953542829) (lf 136905372803303) (lf 117658213859356))) (node (node (node (lf 110512261177481) (lf 133053121708086) (lf 110512261177481) (lf 110512261177481)) (lf 100616656707719) (lf 1053955576194228418) (lf 136904768684216)) (node (node (lf 792713258540826760) (lf 131955757547606) (lf 792713258540826760) (lf 792713258540826760)) (lf 35737416622125) (lf 48934106587207) (lf 3350935)) (node (lf 84122774184073) (lf 1396146674501730326) (lf 15101305045) (lf 85771570872336)) (node (lf 18144022470673) (lf 1581121) (lf 130307900334283) (lf 13087522846))) (node (node (node (lf 13624500363) (lf 12885450816) (lf 13624500363) (lf 13624500363)) (lf 12416589993) (lf 13893197967) (lf 3195139)) (node (node (lf 12013756563) (lf 136354475212896) (lf 12013756563) (lf 12013756563)) (lf 106114751766673) (lf 972895731106496662) (lf 3359055)) (node (lf 17044376608787) (lf 66524816023577) (lf 15101305049) (lf 131951059927056)) (node (lf 53328528744465) (lf 1663171) (lf 16175177901) (lf 12482723875))) (node (node (node (lf 25840603750411) (lf 14362894422) (lf 25840603750411) (lf 25840603750411)) (lf 102816082649227) (lf 1728595) (lf 3522841)) (node (node (lf 47830836387863) (lf 136355548954736) (lf 47830836387863) (lf 47830836387863)) (lf 63225878470707) (lf 123709622509769) (lf 3440993)) (node (lf 102815008776339) (lf 136901614182553) (lf 2007269) (lf 15369175064)) (node (lf 123708011454609) (lf 98531217821732469624815622) (lf 7718199347) (lf 16241279011))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x240e3ab82c7102d 0x241616382cd1015 0x24143a282c50e95 0x241e39d870c920b) (w 0x1cec34349098d82 0x694486c6c11217 0x1c3c39586a6921f 0x235c2cd88de8d4f)) (q (w 0x244e39d86c09223 0x69448ac90d0789 0x236c27b8784922f 0x19c4365491991fe) (w 0xf1c33786c88d97 0x1cac394491b8d1e 0x18ac48fc6c5123b 0x1cac38c4921878e))) (q (q (w 0x15ac2c849238e52 0x141e28383f6924b 0x1c9a493c73b0d49 0x1cac37f49299216) (w 0x18a2496c7291257 0x242c37e492f8b36 0x24ce39d87269263 0x1c9a49ac73b0df9)) (q (w 0x24bc2c28937920e 0x19b438849398b36 0x24f612c834c9277 0x244c352493f86a2) (w 0x244e49986b28d4b 0x24ce1ef83e30b8d 0x1c5a4a0c25d0b75 0x115c1fb49438e76)))) (q (q (q (w 0x251e3388690928b 0xa9a4a4c2810575 0xc2c1a6494b845e 0x474122834e929b) (w 0x25464938716929f 0x1eb24a9c2c5078d 0x1a324aac8cf0a6a 0xd324abc6a90e3a)) (q (w 0x192c4264959822a 0x5cc0d3495b8c92 0x257e13882a892bb 0x1d5a4b0c7b50f72) (w 0x524b1c1cf0396 0x232a4b2c211061e 0xcea4b3c8b30812 0x250c386496986b2))) (q (q (w 0x18bc49185ea9287 0xadc02c85ca92d7 0x25be36083c292db 0x3f40d446738ce6) (w 0xc8c18849718392 0x25d62e985ee92e7 0x18fa4bbc7250da5 0x185430649798a12)) (q (w 0x25f648681a892f7 0xdcc115497f878a 0xedc1d688429303 0x21fc3f880149307) (w 0x261e1b68150930b 0x1b24380c7030e01 0x1b8e38e86e29313 0x23bc1be85150c81))))) (q (q (q (q (w 0xf4238ec57b0afe 0x1c0c372498b85ce 0x19ae33586b4931b 0x1af235ac73b0ded) (w 0xeb442746bd8e72 0x220c3fa80148def 0x21340bd817d0feb 0x21843f28014931f)) (q (w 0x1fdc44380148fcb 0x211c3f080148fef 0x150c29f83f68fc3 0x26061bc89809323) (w 0x2282283c4fd0a0d 0x2a445049938a9e 0x27c4504995902a 0x19b4354409f8fea))) (q (q (w 0x265e36382ab0d53 0x18b24ccc73b0d65 0x2664360499b923e 0x1ae24cfc33f133b) (w 0x1a3c19f89a18cde 0x15f42bf86589347 0x269e39586ee934b 0x26ae26389a98d16)) (q (w 0x1c9c4d6c73b0dd9 0x26c6335868a935f 0x26ce34789a10681 0x524dac0d90269) (w 0x1aaa3eec82d0fba 0xd6446146718ce2 0xd42355c8651062 0x13a4420482d848e)))) (q (q (q (w 0x1a3a4dbc8351062 0x974115466f8cde 0x21a41ac88de9373 0x26ac0d149bb906a) (w 0xc0433186ac937b 0x1fc411546638d2a 0x1b3c1f246959172 0x85c33486988d5b)) (q (w 0x1a6630a863c8cd3 0x18fc2bf86191371 0x182a3f8c20d0c7a 0x26fe2bc89b98afe) (w 0x1fd24e0c9890789 0xad24e1c18102fe 0xa042e549c58502 0x272630a860a938f))) (q (q (w 0x17224e5c7270c59 0x265c1e249cd8ad6 0x1b7e39d86de939f 0x1a324e8c6150c71) (w 0x17742f949d38dc6 0x8f42d1859493ab 0xccc131822a93af 0x276614a863d0c7e)) (q (w 0x276410682110695 0xf4431385150e3a 0x3d238ec36903fa 0x66e19884b70336) (w 0xd2a4ecc3dd0829 0x26ac0d449db864a 0x215c32688cc93bb 0x1cac37049df92b6)))))) (q (q (q (q (q (w 0x278e123859493c3 0x27961ee83e30b2d 0x6a24f3c59b0b11 0x203c00a49e99236) (w 0x1fb400a49eb8fb2 0xc9c07a47ed90f6 0x1e8c0b288c493db 0x15e42bf860893df)) (q (w 0x27ce13f82b693e3 0x27d615589570351 0x17d2127c20d049d 0xb4c15c49f784ba) (w 0x15fc31d49f98472 0xc241a649fb8af6 0x10a42fa49fd822a 0x2806336871a93ff))) (q (q (w 0x280e40984e91049 0x2816148829d0b95 0xe12503c5990be9 0xf1a1c2c3870442) (w 0x25442f543878586 0x14c02b80ba92a3 0x282e12f82ec9413 0x2836467847b0ea9)) (q (w 0x283e419822f1195 0x18aa508c7310cb5 0x24c3aa4a138b32 0x13dc3164a159386) (w 0x286625980f4942f 0xf1250dc42b0089 0x1a941e24a1d8d82 0x196c0004a1f8552)))) (q (q (q (w 0x244c317465b8cba 0xa3c145465d867e 0xd5c1ac87889227 0x201c1ac880a9443) (w 0x28961ad862c9447 0x162a50bc35b142d 0x15e42b74a27845e 0x19b435b456f8426)) (q (w 0x15c02c85ce9453 0x28b61ac83c69457 0x1722517c47b1159 0x19b43634a318ba6) (w 0x28ce14082b68cdb 0xf1c336c66d0e35 0x28d62e986588e37 0x1eea51bc47b0fa1))) (q (q (w 0x25441544a3986b2 0x26764ce833c92a3 0xccc32c4a3b8786 0xa4414a82b6947b) (w 0x290612b82b6947f 0x9aa388ca290e21 0xaf42fa4a298856 0x109c212826a9487)) (q (w 0x29162fa87d084d7 0x1d7a523c5f510e5 0xb14524c8210586 0x24145244a4b8542) (w 0x29361ad88769493 0x1c3a527c47110e5 0x12bc1fb4a518e56 0x21cc238874a94a7))))) (q (q (q (q (w 0x17cc13185b894ab 0xa541de4a578bde 0x296e28883f694b3 0xfda52ec21f0711) (w 0x13bc3164a5f8952 0xbd410f82f294c3 0xbd617c839a85e7 0x298e2c48711067d)) (q (w 0x18e431e82670b6d 0x299e131863e94cb 0x29a61a68259049d 0x1da400a4a6b86a2) (w 0xcac1e847698eea 0x450886ce8eeb 0xc941884a1187ca 0x86610c801494db))) (q (q (w 0x233a537c5670c15 0xc2c1a84a7188e2 0x29d6185839a94e7 0x1daa53bc4b10cb1) (w 0x1e0253cc80706ae 0x15e42b64a7b845e 0x88c01f83f68adb 0x29fe4e0855c94fb)) (q (w 0x2024540c64d1029 0x1822542c1811507 0x13ac2ae4a87896a 0x16c428286389513) (w 0x18e4133863c9517 0x201c03c8746951b 0x17ec3318216951f 0x193446746638636)))) (q (q (q (w 0x6944d484c49523 0x2a56498855c9527 0x3fc0d24a97834a 0x2a6e185860e9533) (w 0x10ce21984351421 0x6a221ac56b0c11 0x8aa54ec33d1362 0x2a3432c832b053a)) (q (w 0x266c1e14a9f8c7a 0x166430886289337 0x2a8e2c886091543 0x692552c59f0be9) (w 0x25dc3734aa782e6 0x284223ec47d07ca 0xfda373c4870902 0x296a4bbc5130a1a))) (q (q (w 0x58c0d24a5b8a16 0x3fc27589aa9553 0x6fc3b24aab9532 0x290415d4aad8e7a) (w 0x2abe185860a9483 0xb2c164835d042d 0x8aa558c3c50786 0x194c3044ab38bb6)) (q (w 0x10441f68493156b 0x16ea55bc56b0b92 0x185c1158ab98bae 0x18f455c4abb8c3e) (w 0x129c18283430456 0xfdc55d86090c16 0x11b440b4ab984ba 0x203c249854d1577))))))) (q (q (q (q (q (q (w 0x183c1948ab2957b 0x16844108abd0c12 0x9741268ab907da 0x206c3ec85910b2e) (w 0xfda559c56b101e 0x135c20286090c36 0x10ec4088ab3156e 0x206c2e785c9087a)) (q (w 0x2ace005856b101e 0x183c142861f0621 0x1f642b58ab30c12 0x13f43b54ab38016) (w 0x2ade07b80fd09be 0x1c0c17c86b90679 0x4f4258867d0c1a 0x4b427b835b09be))) (q (q (w 0x201c3da8ab70ed6 0x2ae617c860c8cfb 0x2af650283b10455 0x187c03080690455) (w 0x2afe307860d0b82 0x4fc30d86570975 0x2c33e84fd09be 0x203c5598413006a)) (q (w 0x1dac01d8abc806b 0x73c0e487451016 0x1ed42ac8035039a 0xd640b881b0fb2) (w 0x4fe04681e70371 0x12ee19e89a10de5 0x288c17c867d898e 0x4fc55e8abf01ee)))) (q (q (q (w 0x206c3ec808d0076 0x26862aa8813100e 0x7ec0aa84b70ac9 0x28144c04abd8a1a) (w 0xcbc191860c9303 0x1e4255fc9810706 0x1bf4033855d0a6a 0x1ec39d80610e8a)) (q (w 0xcf454e86b300ee 0x182430685c105f2 0x205c27084b10392 0x2b0607e854d09be) (w 0x2ae619e86111571 0x1c0c39386b90c5a 0x131c37686f30e76 0x2b0440983fb09de))) (q (q (w 0x2c3da812d01fa 0x1dac1ad8ab3103a 0x1a0c0c44ac1900e 0x14d40d286870e76) (w 0x39c078879102ca 0x56c078879081cf 0x1a1a341c1bb0386 0x1a1e0d286738ce6)) (q (w 0x288c561c79102ca 0x56c0fc81ef1016 0x2a72073c68301ce 0x12d403b860d05f2) (w 0x2b0c033819f017a 0x51c4c0880b039e 0x1f6407383530282 0x39e40b88071036))))) (q (q (q (q (w 0x39c0a0c46f0e89 0x1ae455c8a1681cf 0x1bcc39d87030e4e 0x13bc08184c70dda) (w 0x1544409881707f6 0x1dac560835b0aaa 0x1a0e4038ab3103a 0x39c2a685550069)) (q (w 0x1ed440b84df156e 0x201c2aa854d09fa 0x2acc20988150d06 0x2af201ac811101e) (w 0x2082073c03b157e 0x98427ec4710bea 0x39c3a2804504d2 0x39e408881b0fb2))) (q (q (w 0x6944d8c9b10679 0x18340b281c105f2 0x3c425c880b0f22 0x5640a983531302) (w 0x29224c0c81b0fb2 0x288c03d89e90ba6 0x7ec0fe87451016 0x143407389810376)) (q (w 0x1ed42ac8135021a 0x1a0c40386270016 0x204c4078413102a 0x39e5598811006a) (w 0x205434189a10281 0x204c1fd880f0826 0x280c559881d1022 0xd40738551102e)))) (q (q (q (w 0xbac405450d8c4e 0x166c0ed88210186 0x1bf438985850aba 0x1cec38185670a6a) (w 0x1bb437985cf0f22 0x2f4263805300ce 0x79c09f808d01ee 0x154440b881107f6)) (q (w 0x205c501850d0282 0xd440980e70aa2 0x204440e86270d06 0x20544078ab30826) (w 0xc8c2eb822a806b 0x39e31e8a8d14ca 0x166431d83530679 0x1c0c35c87130b0a))) (q (q (w 0x201c0a0c4c70de6 0x40c3b5450d85f2 0x204c1fd850d0a1e 0x159c07384e109f6) (w 0x1f6430b86090c1a 0x143640e88071036 0x1572341c5d31041 0x2092377c6ef1256)) (q (w 0x2acc408850d006a 0x24ae0488462806b 0x1bb40d285290989 0x1bf4366873b0d22) (w 0x260608686918e0a 0x24ac3a2847b0d05 0x6a2495c54f102e 0x24aa4d0c4c51352)))))) (q (q (q (q (q (w 0x203c01a8553082a 0x105423140359566 0x2acc40784158aa6 0x1832495c03500aa) (w 0x288e30b84fb01ce 0x174c55bc46d1041 0x20442a688171573 0x1dac0818140957b)) (q (w 0xbe407384e10a1e 0x206c3ec86170c1a 0x6920a0c807103a 0x2afe08689ab9356) (w 0x156c560c1a10ab1 0x2b0c54287b49587 0x16142cd8682950b 0x14fc2b246838e26))) (q (q (w 0x69426381bb09c2 0x1a0c381868f0de6 0x205c2a887b5021a 0xfec0a08825150a) (w 0x5744038abd1026 0xd402d85cf0ace 0x2acc40e892b1022 0x185c21a8a22806b)) (q (w 0x1a3e32688088283 0x164a495c28514e9 0x1822511c2410b46 0x2ace2b58a858c36) (w 0x1572561c30b0d1d 0xb941e84ac589ee 0x2b260e18790958f 0x2b2e306830b1505)))) (q (q (q (w 0xc2c566c61b0c19 0x1592567c8150d1e 0x2b3c01a4ad189c2 0x2b4e2df8a84806b) (w 0x17041cd4035806a 0x203c54189650c1e 0x2a0c06f8acc9507 0x1f644078035002a)) (q (w 0x2a0e1d68790806b 0x26042ae8acd8a6a 0x724347830b100e 0x2b562ab88150f6a) (w 0x2b544088acb0a19 0x296c28788170ed6 0x183440980e709c2 0x206c3ec86170282))) (q (q (w 0x266a073c3f1101e 0x202c1a581cf06a6 0x60c11583a1047e 0xe6c308861f140a) (w 0x2a6c18585c10c1a 0x14001881b0fb2 0xdb41a741418f6a 0x504347450d847e)) (q (w 0x26042ae4141902a 0x202c1d087908c3f 0x2b3430f81cf0386 0x5044038a811012) (w 0x20543da88171406 0x154c2ab854f1026 0x2ae44084141904a 0x1b5e36b83e49303))))) (q (q (q (q (w 0x2b242ae4a8188ca 0x1a0c2b38a849573 0xa7c2a080729593 0x7ec01b80bd0aca) (w 0x116c03b807b0e8a 0x13bc243876b0866 0x131c26484e109da 0x2b2438186e50de6)) (q (w 0x1ed45678807021a 0x260440b8551102a 0x204455e881307f6 0x203407388250282) (w 0x125c1f888190fae 0x207401a80170006 0xc42c9403595a6 0xd6559803481cf))) (q (q (w 0x18ba0a0c5670b9d 0x20842cd8585126e 0x24d43594433903a 0x1bca2a0c55d090f) (w 0xa144b246b38e06 0x24d636583c28dcb 0x11b440849378e0a 0x1aee36686ba9303)) (q (w 0xd02559cabb1021 0x10544c04abd8d76 0x2b26143800300ae 0xfda565c4e10ab9) (w 0x203c01a8acf8bb2 0x203c56740359036 0xb41274ad39036 0x201a56ac34b069a)))) (q (q (q (w 0x4340d24ad78616 0x296c2558a6495b3 0x11c43a24adb87ee 0x1b3a56fc1fb15bb) (w 0x1b3e1f287070e62 0x2b8641085531301 0x184c36a86fb0e41 0x11cc18f8ae387ca)) (q (w 0x1c9c23b86290c5e 0x24f41154ae58b36 0x20241d38a730616 0x3dc08688070c9a) (w 0x2b9439d86ed098a 0x20442ab87b50bb6 0x29944128a0308da 0x125c25384ab102a))) (q (q (w 0x2b8440985d907ee 0x206c40c87d9101a 0xd423f85f9101e 0x1612376c821103a) (w 0x7ec3a24ae18b36 0x153c40884fd0aca 0x119c23586ce89fb 0x1bcc38186830ad2)) (q (w 0x16f440c87d7101a 0x17ac15e84fc8d07 0x1bce12f834e8d9f 0x8b42b283cd05de) (w 0x1cec386858909fa 0x1dac40386cf0e2e 0x132427780f7021a 0x166c2ed86830986)))))))) (q (q (q (q (q (q (q (w 0x129c25488250b66 0x17641fb8adb092e 0x17442fc880f1036 0x1ed4410803508fe) (w 0x153c40883fb0aa2 0x1bb440b854d1026 0x269c26244fd903a 0x13f62e984fc8d07)) (q (w 0x18fa376c0dd0699 0x1c0e2d3859304b2 0x2b6e2d382410b25 0xfdc25384a9153d) (w 0xf9254fc5d90c2a 0x2a7c01a46d38da6 0x2a7e3ec881b101e 0x16442c980310821))) (q (q (w 0x2b9e205859695cb 0x25062c889410b2d 0x102c2e786e50d1d 0x26042b5880f08ba) (w 0xd456984ab0c16 0x15ac54f89411042 0x2b4e40a881b09fa 0xc42574c4d70069)) (q (w 0x110430585cf072a 0xd3c24983f10956 0xc002802f0442 0x10442dd825d04ce) (w 0x1f64574854f15ca 0x2a7c4a08035101e 0x205c40d84fd0ad6 0x196201ac5d315a6)))) (q (q (q (w 0x260441044fd8c2a 0x15342a98ab29303 0x2ace12e85b6953f 0x2b4e30c83050c19) (w 0x2ba626380ff0ed5 0x172c40b83951591 0x18342258543140a 0xd43ec861509fa)) (q (w 0x208440d880f07ee 0x2bae36a83e49593 0x183254fca9f1041 0x2b3455c4aed872a) (w 0x1ca439586ff075a 0x1a3c57686110c52 0x155c21c87b50b96 0x207450189810b36))) (q (q (w 0x1ca654f88251042 0x183c2e483951011 0x260649c85670c9a 0x1e4440581c11561) (w 0x193440483ad0746 0x1614386873b0d82 0x1bec34b87090ad2 0x13b427283e50daa)) (q (w 0x264432c86111302 0x154440887b507f6 0x203439488170a9e 0x16f42fc88190fae) (w 0x2084412859b088a 0x2b2454f8813103a 0xd440d880f07ee 0x16b411546d5902a))))) (q (q (q (q (w 0x112c1928a050bde 0x1c3630a84fd0c1a 0x1c32394c3711299 0x203c1fb80350fb2) (w 0x2022386c6d51036 0x1cee0b981651506 0x206c01a870d14ad 0xeac34746d58daa)) (q (w 0x12bc1928a8d0456 0xd440d87d909fa 0x1a3e36a86170c1a 0x2052386c10d0679) (w 0x295c410468f8d1e 0x24dc2ae47d788da 0x171c02f8440926f 0x2b8441049818b92))) (q (q (w 0x27843874a83903a 0x278629f86588e1f 0x1f5c40b4a9f8c36 0x2ac640d881113c2) (w 0x70c30f8ac3100d 0x196429785470f22 0x20543da88171406 0x183455885570a9e)) (q (w 0x204c01a86d50d1e 0x206c3eb88109563 0x1b5430d8ab08faf 0x154c3eb88168dab) (w 0xd434786d50a9a 0x1b564c886588d1f 0x1f5e1ca8291050d 0x1f644e6860f00be)))) (q (q (q (w 0x1a3c01a856b0b8e 0x1f662cf85ee8d1f 0x130a558c22d0b0d 0xd7c4cd4ab9935e) (w 0x2b2603d81a69587 0xd2a576c357078d 0x18f2577c34d005a 0x12ac36a4af186d6)) (q (w 0xd4407881b07ee 0xf8c2b74af38d1e 0x27b606a89ec8adf 0xc522b6c2130ad9) (w 0x83412643158422 0x124e1f08492849b 0x15c2312c57f0c49 0xf7420b45718426))) (q (q (w 0x103e1ee840e882f 0xc4a208c3dd0821 0xf8424a43138422 0xa1e1078286892b) (w 0xa22145c20f0515 0xf7c2204289841e 0x94610682508883 0xc42209c3dd0825)) (q (w 0xf7c22143118422 0x178e2be85e28887 0x16d221fc3df087d 0x15ec2d945b58af6) (w 0x16de2bd85b68b67 0x16e22ddc57b0b75 0x8444b945b98af6 0x29261df8a4892e7)))))) (q (q (q (q (q (w 0x1f5a489c20f1225 0x15dc30947d78422 0xffe1ea83fe8c27 0x9ca21bc3d7086d) (w 0x8241804273840e 0x8ce10282328603 0x8da245c3d90915 0x81411a4237840a)) (q (w 0x82e1058568846b 0x29b2286c11d0a19 0x15dc33145698422 0x1b9e1ec86e68cc7) (w 0x2332c6650001 0x197c00046678cce 0x633080008cbf 0x85a330c693042d))) (q (q (w 0x1b441f242178d2e 0x1a4e39a864e87cb 0x1a12327c7370c9d 0x1cac33d46858e72) (w 0x19fe366867e8cf7 0x1a6a34bc7310e0d 0x1ccc32f469b8e62 0xf9639983e48cbf)) (q (w 0x2366c7250dd1 0x1c9436940018e4a 0x19d637d86748da3 0x2baa332c6fb0cc9) (w 0x1afc35046d38df6 0x1ac635f86b08d43 0x52333c6bf0ccd 0x87400a420d841a)))) (q (q (q (w 0x84e1098014843b 0x52107c20f0029 0x86c00a42118422 0x1afe3f380148437) (w 0x52374c7b30029 0x1e3c00a46fb9002 0x1c9640280148e0f 0x52395c7fb0029)) (q (w 0x1c11540158e86 0x36006822a800f 0x8aa008c0110455 0xf6c105422b8fd2) (w 0xf8c2b6420b8ae6 0x15c62bc85708ae7 0x1afa109c3e30425 0x222411546bf87a6))) (q (q (w 0x1ba63df86e88457 0x1c1a37dc8990df5 0x227439247078f36 0x1cae448872a8e4b) (w 0x198a00ac74f0029 0x72455546638412 0x206c40786d48e63 0x13943694733806a)) (q (w 0x179c36744e589da 0x1b2c38c876b078a 0x24e438a8a5109de 0x153c40883fb1506) (w 0x20842cd854d1026 0x2ae449744ed903a 0x13b4384820a8bcf 0x16cc2f384e109ca))))) (q (q (q (q (w 0xfec40688191042 0x1534409854f1022 0x70452b8825103a 0xeb41d187911016) (w 0x112c32688090c2a 0x1ccc30886010b8e 0xd42de85f91036 0x1ed440a844508fe)) (q (w 0x13b63478af30aa2 0xd3419782910021 0x182c2cb825d049a 0x1406e80e30822) (w 0x2b9422083f10926 0x171c02f854d0a9e 0x1a3c276856b139a 0x13b640d880f006a))) (q (q (w 0x20522d9c34512e5 0x13b4300c81f0c92 0x1b3e015841289db 0x1cce00680070421) (w 0xf1a39ac4510be5 0x374535473786be 0xa441444739800a 0x199435747438736)) (q (w 0x18b44d784c48d5f 0x1ece48e862e8f1f 0x295a3f3c16515b1 0x12a454347e98bba) (w 0x182c255860e8ff7 0x116c4e981a69003 0x206614e85e2900b 0x41c333488993c2)))) (q (q (q (w 0x84a4d7c1a90216 0x124a4e9c1270246 0x38c24949e181ba 0x2a0e333870a94db) (w 0x18ba543c2bd0789 0x2ae61e38aab923e 0x17cc2f782bd0b32 0x4400389ea95d7)) (q (w 0x11fc30649eb801a 0xe2257ac2f915e7 0x2bde539834d0482 0x29ba57cc1651531) (w 0x48c1a64a6f85f2 0x192440f4afb861a 0x1a2c277868295fb 0x2bfe08689e88d07))) (q (q (w 0x1e3a580c0ff1525 0x191440a478f8206 0x175c2f94b039046 0x68e4d481a2960b) (w 0x1a0a583c1650f21 0x40c262468381fe 0x2c2e014820c9613 0x26823c7c35b0f1d)) (q (w 0x268627780ff038a 0x204a586c9350de9 0x1ec4de4b0f8a9a 0x71454c49bd87f6) (w 0xf4414a82f09623 0x206640c865885e3 0x38c39c4b138c42 0x241439b876a8e73))))))) (q (q (q (q (q (q (w 0x6ec0fb81f31016 0x189619986248e6f 0x19620fac1f50e6d 0x112c2e346258c4a) (w 0x2c562b58a568e6f 0x27aa58bc0351036 0x76c53f49eb9036 0x168c30e89ea9633)) (q (w 0x9ec52b85ef146a 0x26042e385c90896 0x2c6e01a881b101e 0x2c762cc822d0b25) (w 0x151e2a3854907ed 0x29da58fc2950be5 0xb8c4f54a77895e 0x2c8e0f083c29643))) (q (q (w 0x2c9620285a10b21 0x2602593c3b71015 0x10942f74b2987d6 0x2cb61e3880a9657) (w 0x184a597c56b0b8d 0x182218fc62f063e 0x18a2598c61b091a 0x1874305431f863e)) (q (w 0x2cd6120834e9667 0x130c26380cb0915 0x2cde1fc89248197 0x14f636886f90a79) (w 0x1572368c44f0179 0xdb41a646f99312 0x2cee308860a9673 0x2cf62cb84250b25)))) (q (q (q (w 0x183259fc10d1475 0x16bc5904b418caa 0x28d44ba85f30c3a 0x1d1423688210ba6) (w 0x2045084b2188de 0x2d162d785ee9687 0x2c8458bcb171635 0x208c326880908b2)) (q (w 0x2054324881f0c8a 0x112c4c04b1b956e 0x152a590c56b165e 0xfac1f68b47875a) (w 0x2adc2ad8459162e 0x2024411881f1636 0x205432686450c92 0x2c6e1928312962f))) (q (q (w 0x25d255bc975156d 0xd6c19e4b498852 0x2d2e17c830b100e 0x2d3630e83070c15) (w 0x2ba6270851315d1 0x2d3e220800b0925 0x25d44c085a10add 0xc2c1a54b518ba6)) (q (w 0x8ca5aac22d16a7 0x1a8416581030202 0x1c2c1e384c70b12 0x82c36589ad120e) (w 0x18bc219872f0e4e 0x20742cd81d306be 0xe8c40541019042 0xb2e1a9894c8467))))) (q (q (q (q (w 0x6941e3880701ee 0x8cc0b281c10fce 0x161438a86cb128e 0x159c40e879107f6) (w 0x2c842cc8545057a 0x25d42b285f31302 0x202440f8b490ba6 0x1164407864d0c92)) (q (w 0x204c58184ed07d6 0x20542a887b50a9a 0x2cea119cb17102e 0x2d2c2c2892f0ace) (w 0x26b435d893b0e4e 0xfec57486f50de2 0x249407f881d0b36 0x144c21184290ed6))) (q (q (w 0x124a219c4ed09c2 0x1944304860b061e 0x3d2289cb210ad6 0x1a860ac815b01a2) (w 0x4063b584ef0201 0x98c1e8880b0d42 0x16d4216822104ce 0x26063c883ed104a)) (q (w 0x124c0a989ed1681 0x10bc20b8005005e 0x404574c3ed007a 0x26043c8880b15ba) (w 0xfb4289881d07f6 0x15942a2880f08b2 0x1934404881f0866 0x192441285510f6a)))) (q (q (q (w 0x204c1198821102a 0x2c0c2fc84ed0a9a 0x20241d18b17102e 0x27aa080c8150c9a) (w 0x16bc30e82338756 0x202440f8975146a 0x13b440a864d0c92 0x10ce58b88171606)) (q (w 0x40458b8adf102d 0x15ac48e8aa28a27 0xfec54c881d0d16 0x131c23f852907f2) (w 0x4040dd8b03098a 0x20942778649103e 0x2c1c0d2481f81fe 0x1bd4365894703ea))) (q (q (w 0x144c3b580ff103e 0x209440a85510f6a 0x4040dd8b17102e 0x205c58784331042) (w 0x158408041f5962e 0x40658b881703ea 0x9320fac5d30fb1 0x177432c44338062)) (q (w 0x164c21985908a27 0x207e2ea85ee8867 0xfda4c0c4651685 0x2b92551c50509f6) (w 0xfda56ec5910846 0xf4256fc5170a1e 0xcac4f54b0786fa 0x188c1b2863a961f)))))) (q (q (q (q (q (w 0x25f64be83c2962f 0x137a59dc30906a1 0x18f41a784ab0b1e 0x2d061b881210c7e) (w 0x18fa5a1c3650c79 0x2d5e2d38b4b86de 0x16b42f8825f0c7d 0xec0ac4b598ba6)) (q (w 0x2d762cc897496b7 0x2d7e1dc83bb13d5 0x2d8631b858d069d 0x2d0a5b1c4d10b21) (w 0xb8c3a24b438c32 0x13f25b2c46f0be6 0x203c2d280351642 0x2d9e07e81a4806b))) (q (q (w 0x2da630c83070c19 0xf0c1a9894d14f1 0x193440483a31016 0x7542ae87050d96) (w 0x133c29785490f22 0x1a3c3b584fd102a 0x2a8c28285090bb2 0x138440b881b101e)) (q (w 0x1612407cb030202 0x182c37885671276 0x124c1fd80e30986 0x1a3c40e847f094e) (w 0x11642cc8429006a 0x2adc409861509c2 0x203c5818101102e 0x2bd4262403595fa)))) (q (q (q (w 0x1b044cc89ad067a 0xd440a480f8786 0x207603680ba806b 0x8ca4a6cb4709f9) (w 0x2d9458742338656 0x2aec41086010ba6 0x185431e8a8d102e 0xd60808b03006a)) (q (w 0x18063048a6d0c15 0x18f432682331011 0x144430a8815151a 0xd40808b0309da) (w 0x40613185b6806b 0xa1a288c43907ed 0x18845324a6d8526 0x18841fb4a7987da))) (q (q (w 0xd4c1be8b2c956f 0x175c17185f29577 0x2c262758b0895eb 0x26ba587cb1307ed) (w 0x18924d7c1a702c2 0x1462589c3f70bb2 0x2cb62e98b4914ee 0x152a496c92d0ab9)) (q (w 0x5740d34b4787da 0x2dae08681a896cb 0x294a3c8cb270f21 0x16642ca4a538896) (w 0x2d2453b83f6964f 0xfc428c4b6d8ba6 0x4345534b6f87d6 0x2dce14e85f296e3))))) (q (q (q (q (w 0x297a5bac30f0735 0xfe42634a5f8896 0x201c394876a96ef 0x2de636987208e53) (w 0x14a43068ad915ad 0x2b5e326880908fe 0x3dc08680ff0e51 0x19344048ad7098a)) (q (w 0x26b438289470c2a 0x18b2394c55d0dfa 0x184440380f70596 0x14a456b8ad9034a) (w 0x155c3da85531026 0x204440a864d1012 0x96411942cb806a 0x201c1858a73069a))) (q (q (w 0xb2c26280f7021a 0x1ca4412864d1012 0x1bfc4a389ad123a 0x204c2ae87050dfa) (w 0x2c0c40a85570f6a 0x8ce01a88110aa6 0x2d7c21c8a790a95 0xa4427e85cb139a)) (q (w 0x2a341bb89eb0bb6 0x13ac30a876b0c7a 0x206c11984e11406 0xd440885531026) (w 0x205457e88171606 0xc34249868e8467 0x18f41a68b4914ee 0x201c3b580f706e2)))) (q (q (q (w 0x1cec56c8a99034a 0x174c40a88130c2a 0x28d45af854a8597 0x16642d786290c22) (w 0x1ca61f583ed12ea 0x14b42188b150b8d 0x1ca4347873b08fe 0x1ad448e82cb104a)) (q (w 0x1c1437e86ff128e 0x155c3da881b0aba 0x2c0c11985d3102a 0xd44088553102e) (w 0xaf43608aba8a5b 0x1dac2f9863d1216 0x280c27586150596 0x204c2e9852d09c2))) (q (q (w 0x20442ab87b50aa6 0x8cc40b8b03006a 0x1e42119c81515fa 0x1ed411981cf0386) (w 0x205c01a88110aae 0xb2e1258ae68467 0x14b6125840b0b29 0x1ad62c884291281)) (q (w 0x18961f885dd0c49 0x1ca62d3837f0c7d 0x20543268acd1011 0xf1a119c8170466) (w 0x2474360862f0bd2 0x1cee24284c48bd3 0x2c4a3b5c4850985 0x153c40847919322))))))))) (q (q (q (q (q (q (q (q (w 0x18f201ac233006a 0x3f454e42338c46 0x201e35d833e8f6b 0x177432c86310bdd) (w 0x206e2b5860a9013 0x18aa412c56b1281 0x3741064a039376 0x9242b64abb805a)) (q (w 0x20ba2b6c2810572 0xeb43c94acd88de 0x192441d4ad78a6a 0x2bf614185ca95cf) (w 0x1d1a581c1770fb9 0x11b441a4b1388e2 0xd7c4204b15907a 0x2b3656687469693))) (q (q (w 0x173a5afc2810735 0x5e45814b7b8ad6 0x2c0e142839a82f3 0x2df627b835f126d) (w 0x19825bfc6a50551 0x28ca5c0c2bf0582 0x14d458c4b838136 0xafc1608216970b)) (q (w 0x2e1e0e083c4842f 0x1f725c4c3250735 0x1c41c8011001a 0x12c425386089717) (w 0x2e3604a82b88963 0x12c25c7c23d0b29 0x80c0a84b918ad6 0x2e5616882b69727)))) (q (q (q (w 0xaea5cbc4a70925 0xaea5ccca4104a2 0x2772489c2b91226 0x8f42c949dd81fe) (w 0x278625389e09737 0x173c2e4844d0881 0x2de65bc831e973b 0xf425c5c8391715)) (q (w 0x2ae25cfc2e506f2 0x94255cc2c50b36 0x10a41fb4ba184ba 0x2b762b58b9115ba) (w 0xad25d1c1eb07a1 0x2c4c41e4ba5847a 0xdcc1bc8b8a9627 0x2ea60b281a6974f))) (q (q (w 0x2eae18d87210c25 0x1e2a5d6c2db0be5 0x8b41554baf83b2 0x1d0451b87c69763) (w 0x250e4a18586946f 0x165c2cc822d0cb9 0xb442f94bb38b22 0x2ede1a4839a976b)) (q (w 0x8424cfc99f078d 0xca41884bb981b6 0x1d5a5ddc60f0c12 0x91c1a74bbd88e2) (w 0x83c10682ba977f 0x267e1ab899e9783 0x16442cb825d0499 0x2f160f0877a9787))))) (q (q (q (q (w 0x2f0a5e3c1d70789 0x10342cb4bc9880a 0x173c53685c69797 0x2f36214859494db) (w 0x23ba163c2c70e91 0xb144cf4bcf93f6 0x9b433882a697a3 0x2bb61628aec97a7)) (q (w 0x165a352c6a5054d 0x235a5eac0290056 0x163c1274bd7845e 0x276621189d897b3) (w 0x3a60b380e90311 0x17ba0b3c615155d 0xe541884bdb8b56 0x196422583250b9a))) (q (q (w 0x2a8c30045cd8bb2 0x182407185cd07c2 0x2f7625886150c16 0x18044a685030701) (w 0x15f45e783110746 0x12c45ee82290446 0x182407185cd0c4e 0x1cca281c6150c16)) (q (w 0x25cc191857b0756 0x140c31e8a8d0c72 0x182c30483e101c6 0x11342e745038c2a) (w 0x11c43a4444d8b92 0xb144a845cd9092 0x2f76236886292a3 0x2243a04bdf90d2)))) (q (q (q (w 0x1e43a84be180fa 0x228a5f0cbe10f82 0x11b44394be3977a 0x2f5e5eb883497cb) (w 0x13125f3c3fb13b9 0x2f7c4394be9821a 0x1eec0e6874a97bf 0x11b43e34beb90d2)) (q (w 0x11b445a4bed8f82 0x2fc607e89e897df 0x17225f9c25f0c75 0x10445e14bf58bae) (w 0x1f425fbc4410006 0xa742e44bed97da 0x1f025fdc27b17f3 0x227a5fec7d108da))) (q (q (w 0x218a5ffc8bf08da 0x30062f5846d058a 0x300e43180890f75 0x23ac00680070df5) (w 0x3400387e0980b 0x83415a4c0790a6 0x8ac0068007041e 0xad402a8b0a9813)) (q (w 0x11bc3a44b0b856e 0x301a606c8491817 0xfd43004c078022 0x446044c0f8afe) (w 0x304623887c09813 0x1f2c003800d0dd1 0x1d02609c7cb0022 0x443f24c1588e2)))))) (q (q (q (q (q (w 0x305e4368007001a 0x3066122811d06a1 0x306e04e80a30fc9 0xae413b80a3041d) (w 0x21a213bc2d1056a 0x15542a8886509d2 0x24b6496862c983b 0xe6a60fc46f0e95)) (q (w 0xd0c1c14c218522 0xca611c2590646 0x2cf42084c258816 0x30a62b58596984f) (w 0x30ae43783fb10c9 0x218a616c56b0b25 0x96415a4c1f983e 0x241c2c34c2f84be))) (q (q (w 0x30ce25484929863 0x212261ac29d0cb1 0x1d244278c3788de 0x30ee2ef8bb49873) (w 0xaca5fcc27917f1 0x28ba61ec25f04b2 0x11ec3a44a2f88de 0x11b43ce4c3f90b2)) (q (w 0x310e23688ce9883 0x13dc3bd4c459142 0x14d43ca4c4791a6 0x174c2f84c49909e) (w 0x26404e80149897 0x2f744394c4d8146 0x313e236875e97bb 0x1a628c24506a1)))) (q (q (q (w 0x1d72629c37506f6 0x11bc3aa4c5588de 0x1d8262cc8a118af 0x1cea62dc8fd08f6) (w 0x28640a846ef8dde 0xec0614a1982b2 0xa045ce4c5d8136 0x318614085ce98bf)) (q (w 0x228c5decbbd11b5 0x227c237875298c7 0x28bc627875098cb 0x28a2627cc63145f) (w 0xa046174a298852 0x31a61bd83d098cf 0xae2635c54d0925 0x2e32636cbd50492))) (q (q (w 0xb415c4b8d8476 0x31c65dc8c6f804e 0x2aca639c34f0696 0x2ace31d863d0852) (w 0x31d63e587bf1321 0x31de15c80570515 0xb1463cc59b0bd5 0xb8c1748c1298f7)) (q (w 0x1f4c32287c498fb 0x32061998a3498ff 0x1f3a641c59f0be1 0x321e3e28c858c92) (w 0x97c2fb4c898ba6 0x16b412f85f49917 0x323e2378740991b 0x323431d86510bdd))))) (q (q (q (q (w 0x190c3e74c8d8b5a 0x17d2649c9751923 0x324c3e94c958b5a 0x157429a87c49927) (w 0x7841e186c90e02 0xeb43dd87670f16 0x18ec1a9837b06fe 0x324a64bc4e10b5a)) (q (w 0x324e2d68c970c2a 0x296a64bc2d70be9 0x1efc64987c71012 0x1f4a404cc8d0f96) (w 0x2d6454686151922 0x20261d38c131012 0x1ee4646c64d0f89 0x2492404c8091923))) (q (q (w 0x2cba649c4290846 0x164a64cc4390bb2 0x19343dc4c9b8b4e 0x1ba421e85cf0dca) (w 0x20043df848f0f8a 0x98c15c448f8ad6 0x327e11e8c9d8b26 0x32641fb848f1509)) (q (w 0x1f2c3df840b0802 0xe5464844018ad6 0x10440028492891f 0x103424886e8950b) (w 0x32645948a849933 0x17c247860f1002 0x10042b587bf0b86 0x10145a78ab4891f)))) (q (q (q (w 0x11342e4840107da 0x1042542c56b091e 0xfdc22080031662 0x1efc247844d150a) (w 0x123e200856b0f96 0x1efc567856b1661 0x2a162478b2f0f96 0x1c9c235846716f1)) (q (w 0x1d9c27784c3135a 0x99c23f84ad02ae 0x186c3e885bb0c12 0x2b3c24b8b910ba6) (w 0x10442cc8025005e 0x1efc54287c315ca 0x17e43e487bd0f96 0x10043e083f90ad6))) (q (q (w 0x11ae2478b2f0faa 0x2912542c2bd017d 0x291605f874108e2 0x10cc55ac3051665) (w 0x14c52282571826 0xa4c3e08a2b0506 0x109424785cf165e 0x11ac59e8401084e)) (q (w 0x13bc3c744018ad6 0x2aec06b81570ece 0x29b4187860f08fe 0x964120823d0f6e) (w 0xa4c3df861d1826 0x18442b585cf165e 0x1f0c20086e90c02 0x10142038427167a))))))) (q (q (q (q (q (q (w 0x123c23583ed0846 0x2732200c56b0faa 0x2b6c60985db0522 0x1854281860b060a) (w 0x304a200c4010ad6 0xa0c13e8bc3156a 0x15ac2cb825d0006 0xa1a203c401124a)) (q (w 0x38c18386e90492 0x89430e86090c16 0x15ac2008597080e 0x304c13d8c90880f) (w 0x15ac2cb825d080e 0x3242203c401124a 0x304c30e860b060e 0x24942cb825d0bb6))) (q (q (w 0x15ac20385c90802 0x101e02e81848803 0x1dba212c29d163d 0x1df2235c85d09de) (w 0x237a247c4e909de 0x1e3e247878909d6 0x291645a84f70ef1 0xc52572c36707a1)) (q (w 0xca6194860501c6 0x1e3e3c78a451185 0x1f42594cc110fa1 0x15c15a4b4f88e2) (w 0x326623687d09823 0xd3c1a580db0629 0x328e23787c09943 0xae24b6c28312d9)))) (q (q (q (w 0xb846094c119822 0x10043e94ca585ce 0x98c12e82b8994f 0x2d9e0de8b669953) (w 0x314c00680110e55 0x314e1bd837511c6 0x15e42b9823d1811 0x15ec28d86389957)) (q (w 0x32b61f7857f07ea 0x258c3a081e30f8d 0xb7c1728b8a92c7 0x1b5c03f8666995f) (w 0x44c08c87dc9963 0x32ce03783bc8fbb 0x16e4214842d02b5 0xfac1f8851a996b))) (q (q (w 0x15c61f18570996f 0x278255dc3e11575 0xda45d344cf899e 0x258e4b18bea93c3) (w 0x29125d3c1f9173d 0xf7c529448f891e 0x294e1f08a5e948b 0x1cca3eec11b0fb9)) (q (w 0x17ec5d547338022 0x297e13c8b948bf7 0x2be25d5c12b18a1 0xfd453c4af9837a) (w 0x2ace4fd8ab294f3 0x2d425a0c4fb1681 0x1c46594b5187ce 0x2bc00180b080e3))))) (q (q (q (q (w 0x4c40028132815f 0x172402f84408163 0x8ac39941318b8e 0x1cce1f58b508267) (w 0x15b25a8c1e116f9 0x19dc045456d8012 0x214c603408b8002 0x2df616e85f48cef)) (q (w 0x24942b580e70821 0x1cfc237879c81cf 0x17c149828a97d7 0xd941a645c38b86) (w 0x31461fd8588980f 0x4c2659c3250699 0x32ee1f98cb98afa 0x15f42f84cbd8af2))) (q (q (w 0x91c5594cbf8af6 0x48c18683509983 0x1f1c0ff8c149987 0x3306660834e982b) (w 0x16ea662c1d50f2d 0x1d02663c593167a 0x11c43b14b299652 0x332e23788b09993)) (q (w 0x180260ac46d1829 0x17c1434ccd8ff6 0xa1a667c5c90b8e 0x2734597805f051e) (w 0x2ac6558834e99a3 0x2f02669c3330c75 0x443924cd58022 0x23bc66bc007001a)))) (q (q (q (w 0x309e613859699b3 0x2374462873b1169 0x337606c818299b7 0x302222ac45500e5) (w 0xd3266fc39f073a 0x11c44574ce18242 0x339647e8ce38ec2 0x1c00680110425)) (q (w 0xc0c0994ce78af2 0x33ae008820c99d3 0x18aa676c23919bd 0x57c3334cef8b36) (w 0x15bc2e44cf182c2 0x33d616e82b699e7 0xaea67bc3a919d1 0xb41a64cf9812a))) (q (q (w 0xd3267dc30b16a6 0x33f6016823f19d2 0x304a67fc4ef0e75 0xd3a680c32b0756) (w 0x118a681c029004e 0x15451f4d058806 0x3641a64d078736 0x342e51589489a13)) (q (w 0xd2a686c1250699 0x9046744d0f848e 0x309a688c34d069e 0x168c2fa4d138482) (w 0x345e1fd87c09a2b 0xf4268cc4010f9d 0x197268dc37903fa 0x19761ad84ef0206)))))) (q (q (q (q (q (w 0x34761958c2f19cd 0x347e1b2836f19cd 0x18f2690c333155d 0x265c1e04d238702) (w 0x3400887689a4b 0x1da63bf80070efe 0x4400680070e55 0x8e41a7477f91c6)) (q (w 0x1c1074d2786da 0x154c4504d298022 0x3400387ec9a57 0x17c23f6c8a70022) (w 0xaaa696c63b0ca6 0x58c3d046a78d4e 0x34c60d3895d1a5f 0x34ce33b864b0efd))) (q (q (w 0x19da69ac59f0865 0x272460283a30c8e 0x2f3c0088ce70266 0x34de1d883b50c4e) (w 0x34e62bd857d0bdd 0x34dc17385ad1a59 0x34ee30a863a9a6f 0x1b52697c1731a5d)) (q (w 0x17dc2bd86330b56 0xdd41da83c90456 0x1592319cd3706f6 0x18e432885f5079e) (w 0x8ac2be85dd14b6 0xdd41bd86330bbe 0xf2c2b243cf9a6e 0x296c1e785ab1322)))) (q (q (q (w 0x15f42ef85dd0456 0x34dc1bd83750c66 0x192c1d186768797 0xdd42e985df0efe) (w 0x314a1e7cd3706f6 0x272460286431462 0x339c108820f0c67 0x34dc1ba837b0456)) (q (w 0x25cc14386329a7b 0xdec673836b0716 0x18ce1508d3706ea 0x1c31983a310a5) (w 0x34dc1bd83751a7a 0x314c1e48c4a8c67 0x25cc4e48c050c86 0x18cc006857b0746))) (q (q (w 0xdd41bd8ce706d6 0x152c32c46339a6e 0xf2c1fa83f3076e 0xf3c31980110afe) (w 0xf2e69b837506f6 0xb6c1e7ccbf1811 0xdec1ba83cb13d6 0x3f43bc43cb9a6e)) (q (w 0xed41e54633821a 0x25ce1178a628797 0x1c1c3fb85350fe9 0x4400387f693d7) (w 0x5cc3c54a63801a 0x5943ca416982d2 0x1ee407f884a98a7 0x3fc4184d3d8ede))))) (q (q (q (q (w 0x1d5a319c6330eda 0x257269fc1c50392 0x526a0c2a912ae 0x23545314d43801a) (w 0x35160088c0494c7 0x23d26a0c0791a81 0x6126a3c841045e 0x116a6a4c00f0026)) (q (w 0x35361fd8d4b8112 0x31ea6a7c10d067d 0xaea38dc2c50e36 0x18445374d5184ae) (w 0x294431589690b0e 0x2b62537c91d0cd6 0x1c442c34d53921a 0x355614a82b48e23))) (q (q (w 0xf126a9cd530789 0x35663608d57858a 0xf0a6adc90b11b6 0xd3a6aec357038e) (w 0x2244514d5f99fa 0x358e32688c49ac3 0x3596161807913d1 0x18e2358c6b10e45)) (q (w 0x21ca6b3c57f0af6 0xbba482ca4b120a 0x2c1884d6984be 0x183c30e83950fae) (w 0x2f413082ee8faf 0xdfc3f64d6b8182 0xc2c3064d6d86ee 0xd5c4ce8aec9adf)))) (q (q (q (w 0x33d604c8cf4933b 0x22ca52ec22514b9 0x242c0d24d718c9a 0xa7c14c80c09ae7) (w 0x35d611d82b8853f 0x35de0b98079034d 0x2c8a6a0c2711a81 0xd7c5914d798d96)) (q (w 0x18bc48f83c09af7 0x35f632288b2923f 0x304415c809512c9 0x360639c84929aff) (w 0x360e16782d50d29 0x3616125811d069d 0x361e2c98ca9198d 0xfda683c27f1a0d))) (q (q (w 0x8bc2c34d89967a 0x363607b81a49b17 0xada5f7cbef113d 0x23c4f94d8f8506) (w 0x364605082b693e7 0xae26c9cbd5184d 0x18ea6cac0a7048a 0x145431e4d978b3e)) (q (w 0x15ac11e8c9a9b33 0xb5c16886949937 0x367621c85ca9b37 0x14542b24d9f8baa) (w 0xa45d085f49b43 0x6e26d1c2b5056e 0x124a089c11302ee 0x22d20bbc60f1002)))))))) (q (q (q (q (q (q (q (w 0x1dc15c480188de 0x18641ba863c9b4b 0x16862d085f49b4f 0x1d4a6d4c1090cb5) (w 0x36ae44f88019002 0x165a6d6c5a31895 0x277a6d7c2b908c2 0x18445094db18ba6)) (q (w 0x36d621685f49b67 0x17ca6b8cd711095 0x206c45d4db78cae 0x36e64bb85649037) (w 0x286a6ddc4f10dad 0xcc40aa81510046 0x194c2f94a1b8656 0x2e860148ba09b7b))) (q (q (w 0x6926dfc90b034d 0x2c8a6e0c90b071e 0x1b046ae4dc3921a 0x371e6e086c09b8b) (w 0x18fa6e4c5d31905 0xdfc2ee85ad15be 0x37362d585f49b97 0xef26e7c6691501)) (q (w 0x169c69d4dd18522 0x37562ab889e9ba7 0x17cc4ff845107ed 0x284e48e8a129baf) (w 0x198410582550b0d 0x214333865b0e16 0x8bc15382ad00fe 0x196e0828da884ab)))) (q (q (q (w 0xa9a330c20b0b0d 0xbf41c68255057e 0x2664483896905f6 0x192c32386c1124e) (w 0x95611781cf0786 0x17ca17dc5d30be5 0x1b041e042fd99a2 0x36a62ee83f68e17)) (q (w 0x2a0a6ecc56b0a05 0x161c2c4820b003a 0x21403f8664803b 0x2a0e07183108b13) (w 0x36262b5861b1b11 0x375a6edc6330f85 0xdf46cc4dd7895e 0x255e4ab82a89bbb))) (q (q (w 0x172a6efc56b184d 0xd3a6f0c28f0532 0x1b0407b89271762 0x1a525d8c3c512fe) (w 0x3026f1c2e905c6 0x30446384de580da 0x31c61238bbf0696 0x31ca6f3c78f15d5)) (q (w 0x10a40804c739822 0x18f2080c6991a76 0x2c5c31185b70852 0x37a61318974962f) (w 0x25d26f5c56b1569 0x17646c44ded8b46 0x18bc24e86129b13 0xa5417d449d8c56))))) (q (q (q (q (w 0x37c615e82fa9bdf 0x17ac29785d109f9 0x34ec270859914fe 0x145c31f4df38d32) (w 0x1a622d2c3710b4a 0xcac1a54df589c2 0x99c2f84df7864a 0x37ee2d783f69bf3)) (q (w 0x35aa6fec2391941 0x16340984dff852a 0x38061618a7e8b1b 0x332a701c3590f25) (w 0x1abc1804ccb89d2 0xd643398b6a8d5f 0x28b61618a2c9c0b 0x1b044858b6b1945))) (q (q (w 0xd6403c8afe9947 0x4344bf4aff8586 0xf12703c2c300f2 0x382e1618e098d96) (w 0xd42706c99912dd 0x44003800d041a 0x1572707cce90456 0x26c2ac4ccb9996)) (q (w 0x384e3f388d29c23 0x25c2f98455017d 0x434081749c2b 0x5d623f8d6e8003) (w 0x1443608a87017d 0x694392890b00aa 0x6ec07b8145023a 0x1a060ae81e70faa)))) (q (q (q (w 0x69a70bc07913e9 0x16b441e4e19921a 0xf642644e1b9716 0xae401a4e1d87aa) (w 0xaf403b822d054a 0x82406686ae854b 0x388603c87549c3f 0x1dc4d68b7708c5)) (q (w 0x2dde1e2897f0d82 0x26c608689b115b1 0x33da549c5211525 0x25fa67bc34f04ba) (w 0x11b447e4e2380f2 0x389e23688f69c4b 0x3252714c3fb144d 0x19cc56c4e2b85d2))) (q (q (w 0x33e61408cf89c5b 0x18f2717c6070a05 0xa546414e3195be 0x29c15d4c83853a) (w 0x388e1618e229c67 0x1f9a71ac6450fa5 0x23fc3d684e9152a 0x2dac03c873e9c6f)) (q (w 0x24c45d44e398fce 0x1e4c54788330aba 0x13a42ae4931936e 0x15742748762951f) (w 0xb9c64a4ccb9996 0x38ee2168044992b 0x298a54bc165152d 0x9b40a04e3d8b4e)))))) (q (q (q (q (q (w 0x3534156858b0862 0x16520a0c22f07f6 0xa945b54e3f8b4e 0x11d623a8a109c83) (w 0x234a243c4870679 0x39162ae8e4389d2 0x28ea723c5ad145d 0x146a724c3570206)) (q (w 0x18ec2578e4b8852 0x365c4654e4d8c7a 0xba42fa4e4f919e 0x394e16782b69ca3) (w 0x2d243b64e5584ea 0x29343b84b499442 0x17d45174a219442 0x18cc0818766949b))) (q (q (w 0x2240d44e57897a 0xae272dc0ff1cb3 0xae272ec2d50472 0x34a272fc2390de6) (w 0x18f2694c22b001a 0x2342730c62306ee 0x55a731c8cd0c86 0x188418989ed01b6)) (q (w 0xec1bf8a8d0d32 0x191443a4e659cc2 0x39a61d581329ccf 0x155c1d682031cca) (w 0x39ae2708d671cc2 0x4ca736c6150c01 0x1b5a732ce611cca 0x11dc56c8e6f99e2)))) (q (q (q (w 0x14ec04286c11216 0x29fc4bf83c50a72 0x39c671588cf058a 0x4341d583a70266) (w 0x1fcc44088c90f42 0x39ce01a8833118e 0x3672732cd671cc9 0x15cc56f8d9d8bb2)) (q (w 0x34ec30085a707c6 0x27ec28785530c2a 0x39de16288fc9ceb 0x1eba73cca7f0c8a) (w 0x39f629a8e7b8c8a 0x4cc7158e751cf2 0xe54732814f13f6 0x80c73983ab074e))) (q (q (w 0xd473581bb075a 0xb143e84e798aae 0x14d41d58a7f1012 0x39e43e283ad0f16) (w 0x39ac2ab80350376 0x1f9c29a8a949cf3 0x219c1d68797152b 0x39fe0dd87bb1052)) (q (w 0x39ae2ab8e6b1cf2 0x1a6473cc64511b9 0x34ec1d58e3c9d03 0x3a042708cdb060e) (w 0x269c1a0822f11ae 0x26c434583530cd6 0xeb43d189ef0fce 0x1f1c4628835021a))))) (q (q (q (q (w 0x154c0dd82f91cd6 0x55a66dc557006a 0x18f271ec03b06fe 0xd4c4678dbd9b7a) (w 0xf141e182bd058a 0x38ac23988ce9cd7 0xe6c3338d290dae 0x5740b0815f010a)) (q (w 0x1b044858ad916d6 0x1fcc44087a11cd6 0xeac6b38833118e 0x27245468ce69d03) (w 0x340c14e838c2a 0x192447c4e858022 0x15bc2e48e878c8a 0x3a1454687290ca6))) (q (q (w 0x359c73085570732 0xf7c2884e898756 0x3d40ab45118b8e 0xa24001800b026a) (w 0x194c2b785b10a22 0x2a34394863f0c42 0xe6c694803b06fe 0xeac7408e831d12)) (q (w 0x398401a85570aa6 0x138c27384e11ace 0xeac7418e3489cf 0x39842ab84e70f8a) (w 0x3a0c73344e789c2 0x398427388670756 0x38ac46d4e8189c2 0xeac1e28a63058a)))) (q (q (q (w 0x1e8c3f3890b0d82 0x1f1c43488c5106a 0x39842ab80351d02 0x10647374e8189c2) (w 0x157404284830a76 0x2b645b58be9098e 0x1b2448589ad0e02 0x39ac468810d0d82)) (q (w 0x231c3f988810f42 0x14c4a24e6b9066 0x1444144800f00be 0x1954329856f0b62) (w 0x2a34394863f0c42 0x3a241cd8d2906fe 0x3a0c6b380351cd6 0x29fa02fc3a70756))) (q (q (w 0x14d43e88945858a 0x1f143c588091cd7 0x6ec73f805f1cdf 0x17e1d58557006a) (w 0x17c744ce791189 0x3a041d383ab1d06 0x155c66d83ad0406 0x3564467405f8376)) (q (w 0x3a1456c8e2b1216 0x34a26acc55702ba 0x4346ac839b1ce2 0x231c3f988810f42) (w 0xf126acc0351066 0x269c360873b1cee 0x43456c868b1216 0x20f456b89449ce3))))))) (q (q (q (q (q (q (w 0x3a147158e751ce2 0xeac2ab839b02ba 0x20f273bc9fb074e 0x1c14162894716d6) (w 0x14bc03b855d14fe 0x176421c84fd082a 0x2e5c56f8573000a 0x34ec30683e30b4e)) (q (w 0x145c2a986151392 0x20f2745ce2b13f6 0x59453f8e71058a 0x38ac7458e7b0a6a) (w 0xd46ac8e771a52 0x39bc4fd83a70756 0x155c01a81bb1cfe 0x356a737c14f0756))) (q (q (w 0x1e8c53187e71c56 0x1f1c43488c5106a 0xeac1d3805f1cde 0x155c1018e81006a) (w 0x17e0dd8cdb075a 0x3a2266dc64511f9 0xb8c5b94d5b8616 0x39c67438e629cdf)) (q (w 0x33a45ab856f0b92 0x27ec1d583950ca6 0xdc4270863d0616 0x2d5c6798e629cef) (w 0xeac1ca865319d2 0xc2c1b889fb0c7a 0x398c329851099e7 0x3444715856f1566)))) (q (q (q (w 0x143c1a783ab19d2 0x27ec67981490a2e 0xc2c2ab820306e2 0x1bec4f586ee9cc7) (w 0x14442ec83f7001e 0x16c4743856f01ee 0x27ec2868b571c7a 0x27b431f830b13fa)) (q (w 0x1bbe1b8863d0c42 0x1bbc4f5c3ab19d1 0x1bea377c37113f6 0x2b7c0078e3d8c8a) (w 0x15bc74385110bb2 0x27f44fd8d1119fa 0x1bbc28785170616 0x5241d58371069e))) (q (q (w 0x398c73c81bb0dde 0x155c1d682031cee 0x32288c05f0616 0x9ec11546ef8756) (w 0x60c106839b0e86 0x398431f825d0dde 0xd341a58aef0292 0x27ec4fe83ad0a22)) (q (w 0x17e2ab805f06e2 0x14461d583a714c5 0x398e18586451181 0x176421c83950b95) (w 0x230445e869915be 0x21fc45c86450c92 0x17aa21cc5531166 0x192445e4e7f8cda))))) (q (q (q (q (w 0x53c1d58e649d17 0x197c33c44398872 0x398c21c4e8d8222 0x155c45983ad0406) (w 0x1bf221cc55300be 0x22ec2ae822f1862 0x37642b384e10b32 0x22f44e486991a76)) (q (w 0xd432286491182 0x154c45985351062 0xdfc1d586949863 0xeb43cf8c3106ee) (w 0x30c62a988b50376 0x398431f825d0ddd 0xd2c5778149130a 0x30c41b889fd069a))) (q (q (w 0x154c02f88b90872 0x10e61ac8b3e80bf 0x1f14469883310ce 0x174c5754b3f8376) (w 0xcf429285409863 0x43427483591362 0x102c3728b7a8a83 0x351c2b5859708ba)) (q (w 0x1a2c3358341045a 0x227447d87b11c26 0x191432485411202 0x4ca44ec2f9021a) (w 0x20f417d82e305d2 0x20fc41d83071aae 0x1c1436586450c92 0x26dc3c985350aba)))) (q (q (q (w 0x22762a9889d1072 0x20a4731c4e91529 0x2274747c8770f2e 0xaf450387d0913b) (w 0x24741e389530c5e 0x157438286ff0d96 0x1e2c27483590a6a 0x22743dd87b70faa)) (q (w 0x6ec59f83ad0406 0xbe402f8557006a 0x23fc2e988fa967f 0x3a4e32289009d23) (w 0x3a563af85d30eb9 0x2dda733ce6710cd 0x15bc6888e9781ee 0x10f446785cf058a))) (q (q (w 0x1fd432188cd0ba6 0xe54674836d0a1a 0x232418481bb0756 0xc2c46984e911a2) (w 0x10f42e54e99806a 0x1fd432188cd1d37 0xeac1ca8ce90a1a 0xc2446488d11d32)) (q (w 0x14341084e998616 0x172c1f18ce7087a 0x36346884e9d8b92 0x173c382856f128e) (w 0x594142843d0aba 0x36363d786fb0a6a 0x33a41b6850d0c8a 0x3a4c27483090756)))))) (q (q (q (q (q (w 0x3a7274fc57d0616 0x3a1c1d58e9f072a 0xc0c18481bb1d32 0xc2c1d68e670616) (w 0xc2c63f805f167e 0x38da59fc557167e 0x38de3d6883d0a6a 0x5dc22e80051785)) (q (w 0x3a1e2a9856b165e 0x387a71bce370fa1 0x2b643168e998636 0x1b1403f890b123a) (w 0xb144a989e90d82 0xf1a74ec359021a 0x390636589471c82 0x131c31783f9164d))) (q (q (w 0x232c72086f50e5e 0x38346a7822d045e 0x219c08684e906b2 0x2c9e3e288d31066) (w 0x33642c385671699 0xb8c17488f51a8e 0x25d417d8e870b32 0x23ec6ab8e371d22)) (q (w 0x242c3248a510d82 0x1ec47498e130d16 0xd42ab88410faa 0x26b470e8e9c9c1b) (w 0x27a43608541010a 0xd6427482c512a6 0x174c71b4541821a 0x191432485410f56)))) (q (q (q (w 0x20f2709c4e9152a 0x20ec36585d31aae 0x14d42ae86490e0a 0x384e2748e130f26) (w 0x2bac32285410f59 0x15062748359152a 0x38dc720ca8705f5 0x1c1441d86cb1aae)) (q (w 0x1e4c29a855d0c92 0x13a42ab8e130a82 0xaf45038e368a83 0x24741e389530c5e) (w 0x157438286ff0d96 0x1edc3c583590a6a 0xe2c70684e90a82 0x1eea2a0c0350aae))) (q (q (w 0x80c59385411d1e 0x155c01a81bb075a 0x2dda706cb3f00be 0x2bbc07b87f5087a) (w 0x155c3e289fd069a 0xdb41b18e0e9c27 0x384c747c1471c6f 0x176c2e988cf058a)) (q (w 0x13a446480350376 0x3a761d386ee9c27 0x5dc3fa85730482 0x154c4fe834b15de) (w 0x190c4688e8f1192 0x384c747c8cd0756 0xa1474d4e139192 0x27f457787f49d37))))) (q (q (q (q (w 0xd8c1d58e0e9d43 0x3a840a38ea386da 0x384c74788c91d36 0x17c46988671192) (w 0xe6a0a3ce0d167e 0x15ac39c834d0d02 0x182c6b7836d0b82 0x23bc1d3865319ae)) (q (w 0x192447d46818756 0x1c92340ce930d02 0x335c1b6850d13fa 0x192447d8e9b0756) (w 0x1a064778681074e 0x2a5a392ce370699 0x19243d547398a6a 0x384e2748739152f))) (q (q (w 0xb145bb4c85990a 0x1ce438387ad087a 0x39ac3c54b778ba6 0x45464285d316ee) (w 0xeac39280f7023a 0x13a401a85570afa 0x47408a870696ef 0x1dfa383c7a70e4a)) (q (w 0xd8c1d58c858c92 0x384c07b834d06da 0x15fc55788ea9c27 0x3dc32287250af2) (w 0x3a6c1d587070e72 0x86271bc4e91c26 0x304c735c11d022a 0x1f3c74d83ab0e4a)))) (q (q (q (w 0x1f2c3df83a70c92 0x6ec3408b771c6e 0xeac39246818aae 0x13a439c80f71c6f) (w 0x21b43dd88770f2e 0x51c1d682030d02 0x155c0dd8b3f1c1a 0x192446c414780be)) (q (w 0x236c15e82fb0d03 0x242c3608953078e 0x7bc3d187e7167f 0x26ec0868d650eae) (w 0x383643481bb106a 0x236a747c2e905f5 0x174c1e28e93858a 0x242c32486c111b2))) (q (q (w 0xeac39280f7034a 0x298a750c8d5006a 0x3a6c1d587251cd6 0x3a841d3864911b2) (w 0x38341d689ef1ab6 0x221c3e38869118a 0xd40dd814711aa 0x11d20a3c05f0aae)) (q (w 0x15740b884f109ea 0x4144858701034e 0x359436086c90212 0x80a23ac079145a) (w 0xe0d875a 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,487303293079916755378264737578398718771210),(26,1425454),(47,616561847047834636593772372121),(56,7564029863616033464461),(69,1582191371073917348503010435743750),(79,5866722219609308217422),(87,927837191354318991),(88,963870386419859607),(101,846853145309220565352855535686),(115,73450914556265487358607560),(116,85837127803393394184757267),(128,9187573055373639614641),(137,5903674262249740066958),(152,1062978719843991756),(153,1026919683100868776),(159,5866758253904959512715),(160,487339850825477463171564712908468257021966),(163,554659706595407413317702197335),(179,1121529913046163639),(180,711654509138894875),(186,1099011912292032595),(187,1094498968627724434),(188,6715331001493094449206),(205,14832279698),(209,12654610566797003505678),(250,136905372819687),(261,194621209395299),(262,873790146729820294),(263,873792345753075846),(264,873796743799586950),(265,124804368777350),(267,122105197422654854925770786),(268,873791246241448070),(269,873793445264703622),(270,873797843311214726),(277,107214464712872),(281,136903694680245),(282,10847144907794660253702),(283,10847144912192706764806),(294,819750800968704134),(295,1035923583082487942),(296,1035927981128999046),(298,1349335297463591631180592896369165423851356191),(309,7416487435123968778406),(313,10994736881380184383498),(315,72844938756707060769087634),(323,837765199746654346),(324,1053937981860438154),(325,1053944578930204810),(335,1067448230181216398),(338,3288653839),(355,6862837375892594237487),(357,1040455772629557383),(376,72542670448848202592682128),(377,1080969475564880016),(378,102815746965555),(381,16175161520),(382,73451135935210970546651310),(384,11289920815357093109778),(392,837769598330101906),(393,1089971177462849682),(394,1089973376486105234),(399,113652751966364216383438932),(404,134704335896755),(450,1116998273120780440),(451,11806208971939372072977),(485,16712081601),(487,8892141388229699272872),(498,14499591248083033849922),(511,12027736550504451858438),(512,1094503917570736158),(515,914332989542064274),(519,1035945575865450695),(520,963883583378350214),(521,1035941177416278150),(522,69520872489724782211874950),(523,1035945575865442438),(530,1974445),(537,8560329705972183711912),(538,1099011915513651410),(539,12175328519691929477130),(540,36573216069575573701394463),(543,128656686547147),(544,113263389532298),(545,128656552321162),(550,129207784546474),(554,1067447680156934282),(565,9150422813659485626426),(570,90552084902868796892862835542071662937939965211041809),(574,247617025176151133020431597584),(579,1589801458478759958),(581,12470512453668838203410),(583,1008923974476701785),(585,117661972979858),(586,133055135768722),(590,113652751966364216383176756),(600,133605831155925),(605,1544765462205054998),(615,14564352151),(626,122408203798455938494070850),(627,186342831002842550997039770829800334123353175885357088),(630,1094498417932353582),(638,136905507045596),(641,1121529913650462902),(643,8412692696941886718105),(646,100616656593031),(648,123157853044832),(649,134156593627341),(662,1044962121035997319),(670,247616118703174372530829410332),(672,22655583760318497156118101097781979329053504053280),(675,1026942224498704541),(692,102266796662930),(694,68613440138143526198296711),(695,16242229475),(696,16242262243),(697,15705358563),(708,122406174417886809864421391),(710,71335294376443485393354919),(720,132506654941360),(722,1121523314298642585),(729,837771247530205330),(730,1117024664621465768),(731,1080992019110232232),(732,1117020816129196200),(733,1117024664621220008),(737,130305752514731),(742,927843787484307514),(753,1080994218401956012),(755,299616552525258930575983132742),(756,1042470036902331519248535846944),(765,222109201236019),(768,1099011914909532372),(777,1675403390463148084),(783,240188176272918695816242397215),(786,1117025764669882573),(793,963870386016215063),(807,1837531327244222522),(813,117570471175457090184601610),(814,4464580488031405129753),(815,14499438098204019736582),(816,108211921663782136115421222),(817,4316799350066922192914),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,3449143),(822,3023169),(823,3514655),(824,3547439),(825,157784281120800),(826,3318029),(827,837768498281513018),(829,3449113),(830,26599578080273431238426646),(831,3547417),(832,128657893621851),(833,10588976081698453446681),(834,3416349),(835,2398328948755641090070),(839,8966176081197418266670),(840,106691061284777037918363670),(841,1783488131715776570),(842,963869287847886934),(843,3187043),(844,136905506881720),(845,3186983),(848,534854176828936409132123234440),(850,1445681871819456550),(851,1616818657659502606),(852,3481903),(853,9150548936445525671993),(854,14315123807345938333762),(855,2312358120432819174024336059219974),(856,3055923),(857,3514711),(858,74962256293719262833090758),(861,3547447),(862,3416379),(863,80273610948675),(869,3547457),(870,3252563),(871,1035941177416278159),(872,7564079388915934544008),(873,14942313105852063088706),(874,9003074082841747325122),(875,15052993570294320398402),(879,3383631),(881,3481935),(882,73450914385104509913620614),(883,2028466291749516060052333485178886),(884,711649014735487006),(886,950360688727310483),(887,1026923531458642059),(889,824256049930616982),(891,123155839189050),(892,1445708812874612768),(893,1089951383434608754),(896,3514721),(897,1121523315976634537),(899,463044889616795187245699121180),(901,226503757856816),(902,11437373169657520209951),(903,2941263),(904,1400676665629884454),(909,299615645646426766220542205984),(910,1121520015226888345),(914,68915671624574030218207382),(916,1121523315305160857),(917,1053922586415644778),(920,3579060201952221806617),(921,1090003616747077833),(922,132505983885488),(923,1062978719844114637),(924,29319808829410534100279318),(925,12618090910408166268950),(929,8633918497494601515146),(948,810742502202212376),(949,12618090910408166268998),(954,106115020226720),(959,1053941280395296874),(967,1117015867252736089),(968,614091408168631960482851913922),(985,1896081970556502072),(986,16926990841650492131713038),(1003,74055672586944836514726059),(1004,136905372827879),(1006,716156463526002742),(1008,837749804301860922),(1010,864771402066083904),(1011,86441553801710807428620317),(1012,9150670554529273585864),(1014,927840490828922958),(1016,9187573042176412975271),(1018,80273610948698),(1019,1008886590141939808),(1021,133605831188693),(1024,1008923973939544143),(1026,23879015370781403396653070),(1027,1950089428668301334),(1028,1121528809910419486),(1031,4949509608749678336012163389587478),(1036,1099010266179010764),(1037,73753441172575774621614166),(1038,53199119357155448965939336),(1039,132506923630797),(1042,614091710584585833374241325254),(1046,1040432131183337622),(1092,9003092100538791796940),(1102,1520403212149062513154432663924638907196685076216567562271),(1153,8264925050529462878257),(1154,8855301942176215605295),(1155,3383655),(1156,2941249),(1157,3383583),(1158,2629919),(1159,1445673074652561430),(1160,9150621011627119288416),(1161,8633913992245169733770),(1162,157784281055264),(1163,2398292919958622126102),(1164,9150666047626010296409),(1165,1292568830941724704),(1166,3449209),(1167,4464580488581832179760),(1168,36574286156377732283760672),(1169,3088753),(1170,1094503917638443206),(1171,3383599),(1172,3088671),(1173,8966176068551893532811),(1174,36574286124867380446691360),(1175,13872496542763753201752),(1176,2765597333179099147058343545027152129365901343),(1177,15839617219),(1178,238048629948448),(1179,3579082729848245256224),(1180,36574286196931022469922886),(1181,3481959),(1182,824256599686439062),(1183,100617260703894),(1184,74962256293719262832951494),(1185,1661885444017373222),(1186,34155733486843122430631968),(1187,3547423),(1188,1058448728514674830),(1189,11142297321521979711530),(1190,75264598451603160558043323),(1191,828762948495417479),(1192,34156139369243293977493518),(1193,11806425149669892284448),(1194,1080949679992873053),(1195,1292559484488859662),(1196,828762948696744083),(1197,1523819),(1198,10551947470165694996494),(1199,11142315338119512449038),(1200,747772005199160331514836926478),(1201,1008911880251637793),(1202,8965991420966902775942),(1203,932354531118497878),(1204,11437526296992653131814),(1205,36574175493949131160223792),(1206,1062978716488294539),(1207,226503757856800),(1208,10551974489564368805902),(1209,31435871654542306642878486),(1210,16175161576),(1211,8412728726838417309849),(1212,1121523864993988761),(1213,136905506832562),(1214,2398328948755641057294),(1215,2398292919958622093326),(1216,136129065361742300486356083748802127847430),(1217,10536615994),(1218,963850593868234838),(1219,55314591967526261657600136),(1220,2892097),(1221,1085473625417785504),(1222,3514703),(1223,707150362641645626),(1224,1026944424931295426),(1225,15100231758),(1226,716150961873731630),(1227,1445681871819423758),(1228,3383607),(1229,4464634531777360625696),(1230,279794095952431733781381193750),(1231,19647073926779507122053142),(1232,36573216146123571549315086),(1233,1292563883072208918),(1234,1876188),(1235,3449175),(1236,2810143),(1237,26599578080260235488083990),(1238,3383639),(1239,8296213655892576140887563882962958),(1240,26296202859679909463449626),(1241,1292563332980850710),(1242,7896026205551691227270),(1243,9150593984536427307062),(1244,133606032556210),(1245,9150593972441799458873),(1246,2089306092920087586909012038434833),(1247,16309330098),(1248,194068164771872),(1249,842260551895662682),(1250,1058448728581857446),(1251,1062978718233223343),(1252,136905506963634),(1253,1855549574715473976),(1254,1094504467595583658),(1255,2398292928205429145614),(1256,136905507012824),(1257,1022417731398590602),(1258,16174915760),(1259,1085494517078286505),(1260,1035947225669755014),(1261,101167352160422),(1262,26599578080260235488075790),(1263,1917114),(1264,869296444452053046),(1265,1044962120432017583),(1266,15503745190),(1267,13208413754460270542886),(1268,19647110820264355939139598),(1269,1026923531660058792),(1270,116560246309013),(1271,1008892084880662555),(1272,16309330130),(1273,842269899086766219),(1274,14508844000472858901004302),(1275,132502963691687),(1276,869295345141883022),(1277,16711983288),(1278,842274297670213779),(1279,132505715417264),(1280,3481969),(1281,7626800096939443895885715120914528),(1282,15772237997),(1283,16174678121),(1284,6494024117452704669832),(1285,7084382987553988771984),(1286,131951059804250),(1287,1035927975893524519),(1288,2028448957264014187361744988487686),(1289,1896143544348737592),(1290,6899798441129872670736),(1291,13872496542762679066649),(1292,455616342022563348727372857480),(1293,54710092195759845534777488),(1294,226503757791264),(1295,2398292928205697581070),(1296,1116998270905163831),(1297,1085494518957400233),(1298,13872496542762075086873),(1299,13208332681418425950255),(1300,8006792252681929171110),(1301,129207784038539),(1302,96718529974000387191210001),(1303,131955220938849),(1304,132506923581610),(1305,1058448728581857422),(1306,134156593750236),(1307,1080987066475610142),(1308,7084261359569871495198),(1309,2398328961401299927062),(1310,15839494325),(1311,11745468558),(1312,96218677321870),(1313,16175136817),(1314,1026942225639629000),(1315,1044940678478299200),(1316,1080959577744744497),(1317,1080943079768596527),(1318,1044948375059955809),(1319,1080969468987310097),(1320,3449191),(1321,1026942225236975816),(1322,1080969473349509184),(1323,9150670557827942875336),(1324,864793395117564060),(1325,9187505493132019597506),(1326,1116998273120706712),(1327,1085496714558021774),(1328,13872496542762007986201),(1329,1008905284121591904),(1330,75264635363109006095352008),(1331,1121515066820534441),(1332,69519986937908557633470598),(1333,8486326530506415587462),(1334,8670987639222433071242),(1335,8539496118570289373311757392994342),(1336,131947435778065),(1337,1094477526070509718),(1338,1094477526070542490),(1339,15839469781),(1340,1121528264047395029),(1341,8486186851289478258712),(1342,7822338328240803946633),(1343,3579082729848245190688),(1344,123314123386402266375848002),(1345,950361788171845811),(1346,653100020690649137),(1347,175933739245600),(1348,12986944727638752886809),(1349,1121530462063894697),(1350,136905573990569),(1351,12987052816778924843040),(1352,16107044923),(1353,230284353616495751679690620950),(1354,240187873930778806523334483997),(1355,128653330178076),(1356,10551929440923711389721),(1357,1094498968359362743),(1358,16926990841650492131688462),(1359,133606502310101),(1360,1693488165703065688),(1361,9187505488733838868674),(1362,136905372786864),(1363,10551947470165694996502),(1364,10551803340134145040406),(1365,1445722007819452472),(1366,5756068777307792465944),(1367,1099011914909311159),(1368,108205650081569638412247138),(1369,9187577558973266985127),(1370,133605830877365),(1371,9187582055974079889602),(1372,299615645461891771489036132384),(1373,116009685147786),(1374,1950088878576943126),(1375,26599578080272879938953242),(1376,123159665295391),(1377,4464634531777360429081),(1378,12987052816778924392473),(1379,869295894494970001),(1380,10551893412126692425745),(1381,1585386372356341792),(1382,927841588460920886),(1383,8744815162209313816770),(1384,123709823385689),(1385,1121529911972389045),(1386,8486331036855090659496),(1387,6899901992032109551670),(1388,10551929453568162258970),(1389,1121523315976364201),(1390,4929207435329698817189611755372738),(1391,9187505488733100589209),(1392,13208413754460270772294),(1393,289712427268365160154757873716),(1394,869295345208991904),(1395,128655075008566),(1396,2709856361877761168784204250508149211576606865),(1397,72846488039968136470396960),(1398,96718234826095207838384153),(1399,101167352135815),(1400,1121530462130938039),(1401,134156727500883),(1402,132506923147409),(1403,41210997066852412905024768521708699798),(1404,10551947485558790660121),(1405,1094475876803010707),(1406,1062978718233125003),(1407,299607786041963098112555999249),(1408,26599578134303431016529945),(1409,1058448728715903115),(1410,132506923172013),(1411,1121502421899804825),(1412,12618009843415447429145),(1413,7158129430352400441490),(1414,188570606698528),(1415,616566683747399422821327765698),(1416,10551929440373620023313),(1417,1080963975791370294),(1418,1080987068085690422),(1419,75264487744095128357609640),(1420,3579082729848245190685),(1421,133053122240658),(1422,127008760471591),(1423,16175169709),(1424,73450951463264434129584322),(1425,1441205211435040793),(1426,1085494518957662409),(1427,5030513005692654251656046967119904),(1428,1080977170870960158),(1429,132506990485703),(1430,9150670557277784318166),(1431,1094504467595583690),(1432,133605831139541),(1433,133605830860978),(1434,1040432681274646678),(1435,1094503917638443079),(1436,824256599686324374),(1437,842273746773524627),(1438,127008761258150),(1439,710645285937891422482091860000),(1440,9187518998433074962585),(1441,1121529912375042229),(1442,132506990485673),(1443,1008927826257715356),(1444,1116992773347090489),(1445,1121523865061089449),(1446,133605830910133),(1447,1080950777289359377),(1448,544988887400325145),(1449,1094477526137757862),(1450,1094477526137757735),(1451,1121523315305275561),(1452,1121528814138753193),(1453,65288783422205408773849233),(1454,16175161449),(1455,1058448728716075162),(1456,75264229494205337832972438),(1457,1044962122311344343),(1458,1288114707726852110),(1459,10551785325185745502233),(1460,1121529911972421813),(1461,10551929453568162258958),(1462,8892389114799325806786),(1463,1117015867454570701),(1464,86441553801713007995387935),(1465,16174678189),(1466,1094477525197996179),(1467,177363364943082844597064014971444459305302414867308576),(1468,62476170255734852596722090179832643650),(1469,1094503917571096746),(1470,132506721837201),(1471,1445681871819456526),(1472,117269494144196338226946082),(1473,8670902062582504743057),(1474,3579078226248617820189),(1475,1441187618107940893),(1476,102816485294234),(1477,819754099772031030),(1478,792729753027223687),(1479,1044962120431952041),(1480,1094503917571219669),(1481,37222278560231238344995998789048336520),(1482,1085463729074946190),(1483,119311374639250),(1484,8486322025257252274310),(1485,1044962122311000233),(1486,1058470171071824010),(1487,869287647553724561),(1488,1049465169229701263),(1489,869295894964723857),(1490,1040428282691272873),(1491,106114214731921),(1492,10551947455322220896270),(1493,968374537145409671),(1494,132506990420143),(1495,5829873742162616893457),(1496,455617245211560238652647006222),(1497,571996609764109550677930729494),(1498,132506990272685),(1499,6899906535768877908119),(1500,873796744135131270),(1501,8966135548799832473746),(1502,1080987065535692879),(1503,1040432681274695830),(1504,7158124910807975280774),(1505,8523413684433464967302),(1506,684600475714592801),(1507,1441187618107924497),(1508,69823804979450584575099014),(1509,1040455773166289031),(1510,1040450824424702118),(1511,15369437304),(1512,279794095952418218034696757270),(1513,1950152650117210150),(1514,127008760782983),(1515,8486511180284925698087),(1516,8597079050343285055622),(1517,136905372827849),(1518,1080977173152276544),(1519,1080987069697228864),(1520,927828394320977935),(1521,1008919575893254240),(1522,1080969470195392576),(1523,255042247670909129261354000398),(1524,12617969311018801094687),(1525,927827294809759772),(1526,1080987069696950302),(1527,1008923978100514902),(1528,160949132097932079029763121166),(1529,1121530463204548777),(1530,1085496717980573866),(1531,4685796232026425186603036470329518),(1532,129207784300717),(1533,129207784399021),(1534,1080977170870575134),(1535,1080981572138311766),(1536,911186135677808726171221499951),(1537,7600923336362504347663),(1538,8929034874177625145458),(1539,1121496924677357718),(1540,8412526042313250930856),(1541,837748702038319162),(1542,927843787484176442),(1543,133606032556246),(1544,96768768655499),(1545,810742502202261534),(1546,7121168378860896116766),(1547,864790096045736000),(1548,824256600088977543),(1549,7084337941660231131200),(1550,864778547750445120),(1551,927847086019059776),(1552,102816283992218),(1553,1116998273120755879),(1554,69823103782471361639809159),(1555,8523413693231168536710),(1556,1094503917571063974),(1557,8486466149785069477952),(1558,1094503917638443174),(1559,101716571013289),(1560,72846451146479989051293728),(1561,121510397894802),(1562,16376365229),(1563,927843784329740305),(1564,1008919578712080442),(1565,16174669997),(1566,833262149740863630),(1567,1080966174814773306),(1568,927827292729384988),(1569,131947905630287),(1570,131955220553818),(1571,1116976276981891161),(1572,8264979100320718872634),(1573,132506923630768),(1574,788217355763310608),(1575,131956429406352),(1576,13208337187767973437478),(1577,6862891406993494630427),(1578,1053921484756230223),(1579,79171347497039),(1580,113259362132058),(1581,1090003060883603553),(1582,62568405207193859814269073),(1583,8670987641421523443850),(1584,1058470170803527855),(1585,1080987069696835680),(1586,963883579619418198),(1587,1058448729185837225),(1588,1121502421899878560),(1589,123709286932626),(1590,1040455770549117063),(1591,96768768532615),(1592,8523269561548874842287),(1593,7158165463547868733606),(1594,1013431425616298014),(1595,70729023428980979902275750),(1596,13577348635934797389872),(1597,111225640025577860217970735),(1598,8892141388778314014750),(1599,16241639454),(1600,132506923532469),(1601,136905372786861),(1602,1053941280395296859),(1603,15704768542),(1604,132507057242142),(1605,1085497268139139241),(1606,10603683870),(1607,711647912471945246),(1608,12483543070),(1609,1094503917571219657),(1610,136905372475561),(1611,132506721837225),(1612,1080950778497720350),(1613,9187573052624927580329),(1614,8523413671788208767118),(1615,1040455770481959054),(1616,8929061902373466046630),(1617,6511163561824520717731884454518798),(1618,8892199937224012447774),(1619,1058472916629209118),(1620,128104850071694),(1621,70730536080009972552138919),(1622,1121522216330772632),(1623,7121262966551994310710),(1624,136126905203972540194209550650157849239558),(1625,101167352160406),(1626,614088687900872197106937569428),(1627,1008925627905581208),(1628,1058471821681737932),(1629,129207986045134),(1630,15772459214),(1631,16175112368),(1632,75264635363083714307678358),(1633,1094475325906346131),(1634,7084252339176946802713),(1635,9150666051479267508390),(1636,1116971880479072335),(1637,871584748658430950584980529184),(1638,1099011914909589718),(1639,8707921672960638042284),(1640,73450951463264431780536494),(1641,136904768422069),(1642,4624869764775942602002249773301894),(1643,9150611980242568675448),(1644,1116991675178483832),(1645,133057014005851),(1646,711654513434615946),(1647,8412584595155787833512),(1648,968375087236792473),(1649,1089984369185931377),(1650,1090003065044598898),(1651,124806650757288),(1652,8412557571359201657000),(1653,564559297457987292910505246854),(1654,68915893003520062289993895),(1655,13872496542763753201720),(1656,123615100178952994481725446),(1657,75263602106724256297721946),(1658,1085463728873529489),(1659,576948973978616288482086330518),(1660,8670811983992216232071),(1661,1094477526137757831),(1662,68915671629080378624761991),(1663,103367622207080622914215958),(1664,842274846419435550),(1665,101167351849095),(1666,932356187030143111),(1667,842270998598623371),(1668,828762948696760467),(1669,8670987630975357599883),(1670,968375087236792467),(1671,1040432681274720431),(1672,69823878640316744065187990),(1673,69823804974949733793865862),(1674,132506654736553),(1675,7600770183740147687454),(1676,1094501713648107550),(1677,1013416030842986649),(1678,1022418831984132266),(1679,1121521114201645228),(1680,1094498966815826101),(1681,616567892008974100318041473176),(1682,2398328957552807952398),(1683,824254950418882710),(1684,1026919682631098536),(1685,14429143118),(1686,1121528813937164464),(1687,85765866643483),(1688,10552240204141474078734),(1689,1053944579467083944),(1690,75264524642109965081100456),(1691,136905372475576),(1692,1974501),(1693,136905507012792),(1694,7896044219949998620695),(1695,1008885483583037465),(1696,264946673646399610962649014289),(1697,564555065922452710034360025104),(1698,8929251051358054056050),(1699,9150620988537844391975),(1700,107214867251355),(1701,12322780866295170981919),(1702,100949106358957323512569887),(1703,11437373169657520111647),(1704,797233352721899662),(1705,26296534901072136723750938),(1706,96218878656678),(1707,1441214007527989280),(1708,839222144170857889023337159071029067994660131674466659708540767436831),(1709,1008909133150576736),(1710,1441187618577702937),(1711,68915671629080378624622727),(1712,8265069139324829949967),(1713,15033172027),(1714,19647110815760756311769105),(1715,16711983320),(1716,8855301948225745174700),(1717,594269253716565678909459382412),(1718,9187406391946964574286),(1719,1099011913835569335),(1720,14362820694),(1721,1860004240370647062),(1722,792729753027199111),(1723,86441553675605619815735313),(1724,1950111969327906841),(1725,1441218407722131481),(1726,14362239062),(1727,601697498894834647785387901073),(1728,8486466160789045043374),(1729,7896017208799139078230),(1730,1040432681274515591),(1731,74962256293718159898493070),(1732,606664070238193087282589221030),(1733,13208337187768711438383),(1734,99564828066986338652785468044997550347046249562367215363590193183),(1735,1058442681200525451),(1736,932341891634380939),(1737,8523413693231168536719),(1738,932345739992227975),(1739,1121530463808970936),(1740,1121530462734844057),(1741,8892294512816187367510),(1742,129206509478058),(1743,1085496716705767594),(1744,1121520017038639257),(1745,8892366571509669814442),(1746,96768768655375),(1747,1121529912375124149),(1748,8892398121998244970690),(1749,1008923978100768854),(1750,1085496718316142761),(1751,8523413689380864647334),(1752,16175177914),(1753,1693488165703065656),(1754,132504641470601),(1755,16175046832),(1756,68917073743771113484451993),(1757,1010195645752699359689353789506),(1758,1121528812863422640),(1759,1860004240370647054),(1760,15237276345301798739990),(1761,1292586423731814425),(1762,1855518784295788569),(1763,11843075435739241242646),(1764,1121528814138876080),(1765,75264524669132663162216601),(1766,136905372541104),(1767,16617317549040808164838399025969692706),(1768,864793395117514908),(1769,1121529913381683369),(1770,117658415185998),(1771,8892357585753643434160),(1772,1121529913650503862),(1773,7896026205551489368087),(1774,1121530462734917785),(1775,73450914551752541345202310),(1776,129206173704365),(1777,8892294512816187121750),(1778,6494033124652764766350),(1779,41210956514422278397079176358285213728),(1780,132506923180201),(1781,1094503917570941109),(1782,132506923622569),(1783,16175161517),(1784,16175161393),(1785,7464543301732411287757424284794912),(1786,136905506619481),(1787,12282405030),(1788,1085497264984948905),(1789,72846377841457033391915177),(1790,73146875104243433854066857),(1791,594269253827255150550971433100),(1792,29319845722916824535007249),(1793,6715317470896962609180),(1794,36573216069575572493426702),(1795,26296534901071586967937041),(1796,238048629882912),(1797,1950094375933706257),(1798,8265006138965477277840),(1799,68915671624575129729958038),(1800,8265105211560008229007),(1801,2609441749848240828303288366304136743107166239),(1802,4888573274855399165251401295134855),(1803,14508844000472858901004305),(1804,1445673074652561422),(1805,75264229273503114548084790),(1806,188022327369750),(1807,282270278373146871828672757766),(1808,648567827518971919),(1809,2398288416358994722833),(1810,1090003058870198351),(1811,1080992560543703119),(1812,108202661326189092844003375),(1813,136905372278929),(1814,26296534905579584641818650),(1815,9187573052623585460403),(1816,75264635309051514633781401),(1817,932341341542989959),(1818,133051510906910),(1819,8412557571359134392470),(1820,5801155427461321985286155127750687),(1821,1049431081818857606),(1822,1089951383434608731),(1823,1121523314097201318),(1824,1441284387680821280),(1825,1116946039942357079),(1826,106394622148047674742071328),(1827,9187528000681574269025),(1828,3210026233041166532633),(1829,8597191663976556691608),(1830,75264635291046463315312792),(1831,9187577528179021889626),(1832,132506721788049),(1833,788225053955334286),(1834,842269349196734606),(1835,6715326495140123959319),(1836,10551893420373096783894),(1837,86441406191725022686732313),(1838,824254950418817166),(1839,824254950418858126),(1840,136903694655641),(1841,299610809315886946104511815709),(1842,616559428273799648607244329105),(1843,16241918016),(1844,1026923531458732200),(1846,1121529913046384852),(1847,16174653585),(1848,1982698),(1849,186341004070039940318683298591427061137781478410944543),(1850,616567589814480239901418004633),(1851,9187320822455002669145),(1852,133055940132955),(1853,133051376689180),(1854,1089956878240948315),(1855,1445717610041507888),(1856,186344384071353279856917240209399378455327852859154464),(1857,9187573042176144588972),(1858,68915413320611903885770907),(1859,601710194387062236691362627758),(1860,16242180192),(1861,128657222492246),(1862,1744450650320982378149293051691014),(1863,132506923114641),(1864,1117023007769755754),(1865,8855446014478036377647),(1866,1067432284041068560),(1867,4198958961371963780646269419257887),(1868,289712426013869455805281026054),(1869,1062978718568767627),(1870,125356876300427),(1871,185597283015351038642882259238326534942963410443436063),(1873,8412557572458981564566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083950,get4 s2083950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28044b48b1d0bd5 0x1b04363856b1332 0xb1438d89531176 0x2c762e885d3117e) (w 0x13c427a84731421 0x6942ae807f020a 0x1b2448587011752 0x59429a89530d82)) (q (w 0x22fc6f18e149cd7 0x3a6c4b280171cd6 0xc1c099803b163a 0x22e445b887d05f2) (w 0x1f0c459887f0fde 0xeac2a9879f0aae 0x194c38d881a802f 0x154c2e885d3117e))) (q (q (w 0x1b040848d729037 0x2c760b289531cd6 0xfac1f6854b1901 0x22fc17d8a571bc6) (w 0x5c40d8e87163a 0x19144608649117a 0x1aac70681ef0f3e 0x22dc43e81bb1062)) (q (w 0x230c43287ef1172 0x51c45a88b30f86 0x154c2ab803500be 0x17e2ab8e0c802f) (w 0x62c1e280631509 0x242c04886850d82 0x4540d289850d12 0x6ec07b8145023a)))) (q (q (q (w 0x7bc3cf81650a6a 0x154c2ab87c31166 0x1914460830b1c6e 0x2194459801700be) (w 0x154c0a388b9116a 0x17e6e98572802f 0x5162d682e90be1 0x17220a3c8eb1a89)) (q (w 0x326240dcce71a52 0x5c2ac49859012 0x2b7a64cc4bd150b 0x15cc6a2c3e30bb2) (w 0x34ec28785a70c02 0xc1c099837f151a 0x28ba6b9c57d0c2a 0xc4c09980131b96))) (q (q (w 0x35cc1d5857d074e 0x22aa6e9c4bd0756 0x2a3270ac8a10c92 0x4cc700ce0109c2) (w 0x1dfa735c8c90eaa 0x2a32700c75d1c02 0x15e4673844b15be 0x185428185cb07c6)) (q (w 0x19247004e8789fa 0x14bc7438c1f1cd6 0xe9c30a84fd072a 0x39ec29a8a7e9c03) (w 0x1ca43ec84e1120a 0xe542e4856f19ce 0xeac7008e7118b2 0x307c01a8dd3074e))))) (q (q (q (q (w 0x53c723863a9ba7 0x18544e48e8319ce 0xb0c03e8a1e829f 0x391e45087551c03) (w 0x1d82735c645115d 0x391c7358e010c8a 0x9b40a78c1f006a 0x374c1d3839b0756)) (q (w 0x6b40f280170376 0x1a020a7cc9903ce 0xc1c6b983951d0e 0x231425e8e79118a) (w 0xe6c1368e009ae7 0x228c3ab83ab1ae6 0x6b40f3814f10d2 0xd400b81bb1932))) (q (q (w 0x35ce6e58144829f 0x2fae665853517d5 0x332e3b183590e8d 0x1d445f589891459) (w 0x372e41788b11142 0xf141e182c31995 0x315c5f587050d96 0x307e60f80351b96)) (q (w 0x2dec2268b3d17ed 0x8b411788d70ad6 0xaac46e88d904da 0x249c32286490552) (w 0xe1c161807d0d82 0x228c41a89bb0eae 0x79c60f8869118a 0x5c0dd855903ca)))) (q (q (q (w 0x53e0a78035097a 0x2daa5fbc46d11fd 0xba45034c1f8112 0x17d460f8c7c940f) (w 0x242c48e862f0b32 0xd641e186c10d8a 0x190c3954c1f89d2 0x8341a54dd38df6)) (q (w 0x3a86003800d1c8f 0xdc44fd811d1abd 0x3a961628bb09abf 0x2932753ce6b1141) (w 0xeac099825704ba 0x3a24181837113f6 0x79c1a6834f0616 0x5c1b88c99035e))) (q (q (w 0x26245f54a4d829e 0xd44828a0d078a 0x34442b749898ba6 0x39c44c485c90af2) (w 0xd3418583ab072a 0xfd42a589a49313 0xc2c7334c9987e6 0xd346ad834d1312)) (q (w 0x6bc0f38c991d46 0x5c0dd855903ca 0x53e526814f097a 0x231238dc71b1151) (w 0x12e44f649898d02 0x1eb40b288ce949b 0x4cc694839a9ab7 0x3aa620984de9d47)))))) (q (q (q (q (q (w 0x319223ac35908e9 0x3832632c14f002e 0x31966328e0d8aaa 0x22d2755c8c70a79) (w 0x31960a78c651c1a 0x35b2756ce6b1a55 0x3ab46b6c6990756 0x192447b4ead8a12)) (q (w 0x3ac62368eaf919e 0xe6a759ccdb119d 0x3aca75acd291d0a 0xdfc4bc85ad08da) (w 0xeac7328e831d6a 0x142464c8e611d5a 0x3ace0f381ef0ab2 0x14441e28d731d25))) (q (q (w 0x242c360888711aa 0x3a4e3e389ef034e 0x3a4a75bce6f14c5 0x21a445187c70112) (w 0x79c0f781bb1d66 0x33c42328dba9d27 0x1c040d384690aba 0x36ee36086c91216)) (q (w 0x3ace29d85390dad 0x1fb417482fb1c29 0x2c7445683ab074e 0x1fac452879d06b2) (w 0x20bc43188b110f2 0x6ec69588a30f82 0x1e823f5c1e703de 0x24a45d44eb9952e)))) (q (q (q (w 0x15dc2ba88c70c56 0x2204324888e9253 0xafc2348dce9d77 0xf142ae831d093e) (w 0x1b0437e81890786 0x94c344890b0d0a 0x62629a81651752 0x200c3d888d319b2)) (q (w 0xc76044889b11da 0x157423284f10d59 0x1e840b885250cb6 0x11a43cc87a50f1a) (w 0x199c7598dba893f 0x2ea40b087f31102 0x324084849f1252 0x1c040d381a908d2))) (q (q (w 0xf0c36086c91216 0x6245c5449f86b2 0x1f6c41588330f26 0x22418e849f106e) (w 0xc7617d87ce8313 0x1f4463e865b8c92 0x6260c487c508da 0x21c42368e8f10e5)) (q (w 0x6244338c170c92 0x62601a83ab074e 0x5940448b3f034d 0x1e8c3e389bb118a) (w 0x15643f5818910d2 0x31940f781e71d26 0x1e3600b81bb006a 0x4844bc8cf70405))))) (q (q (q (q (w 0x5c44f855519c2 0x1e341b889fb029e 0x1e9470688008f4b 0x79c54247a5829e) (w 0x125426f47eb8f4a 0xdc1278b410b1e 0xd3c12e8a4d02ae 0x4844bc830b0c7a)) (q (w 0x7bc3f58ce10a12 0x1e341b889fd0f4a 0x53c00b8daa892b 0x249c00d82aa829f) (w 0xf144bf86c11b76 0x199c759458f8112 0x3240b0801b0f4b 0x249c0d382ab08d2))) (q (q (w 0xf144bf86c11216 0x79c2ac41618112 0x38da0a7c017029e 0x191445787eb8616) (w 0x326409088019a56 0xba466c480383de 0x3a442f983a705c6 0x234c324846d11fe)) (q (w 0x4843f548ed91be 0x27de4fb834e9253 0x2a163928ce906da 0xb144678c991cde) (w 0x22043d0858f057a 0x163a59fc8c70fe6 0x23a447e88f91be2 0x192423687ff112e)))) (q (q (q (w 0x163e59f8e7b0c8a 0xb1446783ab1509 0x22043d08161057a 0x24a42c788c70fe6) (w 0x163c73e81211932 0x58664c89290242 0x326447689291d12 0xba44fb458f806a)) (q (w 0x33a439247ff86da 0x1f443ff83ab112f 0x200c2c787c708da 0x125400b81bb1932) (w 0x1e340a781210aaa 0x2c1224acc6503de 0xaac4388873057a 0x1c94116864908da))) (q (q (w 0x1a341858a730d52 0x219c3228ba910ea 0x218c3cb87bb1806 0x7bc24a886d10d2) (w 0x53c2aa812118ca 0x6ec00b878d006a 0x20cc7038754802f 0x35941a9863e829f)) (q (w 0x21543a4810d0b3e 0x269c39d4495904e 0x376434584e110b6 0x215c0868b6b092a) (w 0x1256413885910aa 0xd403c864d0e91 0x8bc23d84948b1f 0x43416189f512b6))))))) (q (q (q (q (q (q (w 0x163c32688270e92 0x53e6b88035029e 0x231424ac64d109d 0x5c0dd814f0b1f) (w 0x1cee2ab80171922 0x1e362b385991b15 0x140c528863910aa 0x13844ef86151bb2)) (q (w 0x1f9c54a885b0d16 0x209c42687950c8a 0x23a617d88ce9007 0x1b041e282bd058a) (w 0x434554890b13be 0x200c32688330f42 0x23b66b8858f006a 0x155c39d81ef1922))) (q (q (w 0x38a239dc0170376 0x1b044658567120e 0x23445e38dd90a06 0x191c4ef88a10f42) (w 0x1d52542c2c30c9a 0xd45428b3f8c9a 0x30e42ac81e5159a 0x358c00b8d710e76)) (q (w 0x2a1600b873b1872 0x3acc2ae84e31501 0xafc16083550cd2 0x1b0437e897f0786) (w 0x4345b584691216 0x211442887950112 0x209c42487b90fbe 0x18ec3c688a889c7)))) (q (q (q (w 0x18546ec850306a6 0x1b0445588af0786 0x242c325864714a2 0x1e363ce8aa90d16) (w 0x1ebc0a08dd90f51 0x23e2540c0890f56 0xfec0a08abf1bea 0x1b8c354868b14a2)) (q (w 0x5060448b6b0d1a 0x23e647b8aa511e1 0x23f2566c2fb11e5 0x23e45668dd91b92) (w 0xd4c54081630282 0x25fc1e182bd058a 0x294435486e30d82 0x191c345868d1216))) (q (q (w 0x1e340448b6b0c96 0x2dcc4044141821a 0x1e3615e82c50fa2 0x140c3e685671c51) (w 0x1b043e989071bb2 0x192c1e286470f9e 0x5060a087c10f1a 0x192c47cc2fb1075)) (q (w 0xf1415e82c5107a 0x58c0d3890b0d82 0x20bc3db87930112 0xd40dd84e30282) (w 0x213a271c1e703de 0x6ec27188350282 0x2a140f381ef006a 0x50600b8d710e76))))) (q (q (q (q (w 0x1d22271c3591ac9 0x209c3dc885d15fe 0x234c27187548e77 0x3234086864d09c7) (w 0x24546bb4a818aae 0x20cc3db87470586 0x155c39d85571502 0x35c40a080350376)) (q (w 0x328c516473b802e 0x2f843ea87410f8e 0x217451687489503 0x2fac38286cb0c9a) (w 0x7942c78dcb18ae 0x20ca516c1bb1502 0x7941618793170a 0x20d43db8747136e))) (q (q (w 0xd439d8ac1145a 0x1cee0a080171ae2 0x26de42e8e630f29 0x163c01a8b270c9a) (w 0x2a163268832945b 0x35c45168ac1904e 0x13a41ac8936945b 0x1edc3e28535159b)) (q (w 0x28b43c587d50f8e 0x33c3314a2d9ae2 0x7bc0f38a2c8cc7 0x5c0dd81410e76) (w 0x210c32688668283 0x50600b81410e77 0x97418283bb19cd 0x143c1a7834d0c02)))) (q (q (q (w 0x185434c8d3b0292 0x21341b8864510b6 0x1d2461b85570406 0x2aca516c0170282) (w 0xef41488adf1b3e 0xd341f18b61060a 0x5242878601069e 0x216c34c86151a76)) (q (w 0x27ec426864513be 0x1b241e2414986e2 0x79c0a4855895ff 0x50400b8a2d03de) (w 0x28b63268e208293 0x28b459f82c31761 0x2cfa516c371006a 0x6ec5164b618586))) (q (q (w 0x1eaa516c1490282 0x166400e41f583ea 0x185469d8df31c9e 0xa9c138864711a2) (w 0x3dc083834f045a 0x249c4838a011552 0xf1436086c71216 0x277a00ec8810fe6)) (q (w 0xb14467827185f6 0x30e601a8c37857a 0x30e45d8807f0039 0x7632680350f42) (w 0x35c40dd8a2d03de 0x5240a08371002e 0x30e62ab8c8c945b 0x28b461c864d18b1)))))) (q (q (q (q (q (w 0x39bc4044c658292 0x79c3e0846d0fa2 0x5245168c3918ca 0xbf20a4c0170b1e) (w 0x98c17642fd8ba6 0xbec4ba83bb05db 0x80c23d89df10b2 0x2ac2516c1a10e92)) (q (w 0x2bac42a859906a6 0x216417e85d312ea 0x16243848d570416 0x1b2c4a38907034e) (w 0x256c4ef87050dfa 0x157442d80f7020e 0x312432281650e72 0x13a451681ef0f2a))) (q (q (w 0x21743ef8845109a 0x5c6b880350376 0x32820a0c1490282 0x13a45c2420b8482) (w 0x1b041c88dbe85fb 0x193471083c5143e 0x1064065458996c2 0x1fc33386eb1d66)) (q (w 0x2aa40d3810b020e 0x191c360890b135a 0x58c58c83c50a72 0x231c3f9888109d2) (w 0x32e32688d30f42 0x32c384c64d186d 0x6ec0a0858903de 0x52400b8d71006a)))) (q (q (q (w 0x22aa0a0c0170b1e 0x3a442f94a2d85f6 0x28b651688ac9563 0x2d863d682fb0f55) (w 0x15d62bb85750c51 0x50400b85571921 0x1d441618b848aef 0x7940f3879d1142)) (q (w 0x2e1645887c109d2 0x2e143dc81e71815 0x2e140f28c8e9873 0xbf43aa4c65806a) (w 0x319423787630e7e 0x5240a08577170a 0xbf600b80351ae2 0x11a43e88b5d16f1))) (q (q (w 0x14ec29c891d08da 0x29fc3e786470d8a 0x1f2432584e9078a 0x79c3c587d50f7a) (w 0x2e140dd82fd03de 0x5240a085771872 0xbf600b80351ae2 0x79c3e8864b0639)) (q (w 0xaf416282c3167e 0xd42bb8c3905fa 0x5040a480171ae2 0x17c20a0c0170b1e) (w 0x11742cb414984ae 0x1cea0f3c56b16f6 0x30320a0c0170282 0x193469542fd8aa6))))) (q (q (q (q (w 0xc742378b3e863b 0x8b41a9834e88bb 0xbf229cc2ab078e 0x163c0a0801708ba) (w 0x390442c42fd802e 0x1b04324846d10ae 0x1e540448ba91216 0xc7222ec849109a)) (q (w 0x1a6446845778112 0x1b041e183530c8e 0x15dc698890b0a12 0x1923e4c0350c9a) (w 0xe4c0c5826f08ca 0x19a417c86751d66 0xd4c1ae8ce1042e 0xf0c41982bf0582))) (q (q (w 0x11a40b1849f078a 0x231c3f988810f42 0x1af434288d31a56 0x34c448586c10d12) (w 0x11743e4864d0aee 0x154c00b80350376 0xbf40f780b50282 0x14e2032c0170b1e)) (q (w 0x1a3448586a90d82 0x5c0328c9084df 0x5c39d81410aaa 0x22cc0868832802f) (w 0xb0c0e78bb080cb 0x9045a9414180f2 0x20cc03284e285fb 0x19471144e3839e)))) (q (q (q (w 0x19bc5d44577839e 0x73c3c9867595fe 0x1e42bb8e070f93 0xeb40e780350586) (w 0xeac5ac881a8aef 0x19243ae8e951cc2 0x13843608d570ebe 0x1cfc71c8a951216)) (q (w 0x15dc3aa87590e8e 0x15de1d681cf006a 0x1e7c16180790ce9 0xd42bb87531166) (w 0x24c22bbc3ad039e 0x381a498c7930a6a 0x14d423a4aff839e 0x22dc3f788c30f3e))) (q (q (w 0x11d60e78aff10fa 0x1d4c3b18e630e7d 0x15dc271893108ea 0x11d61d681cf006a) (w 0x138e1b881410069 0x7d63d681f50f51 0x15de45986750f3d 0x11e47598915135d)) (q (w 0x1fcc44087a11c8a 0x1e416181cf118e 0x3a6c3834479806a 0xc2c5bb8e130756) (w 0x19140e787b10f5e 0x1c1416184790cea 0x73c01a80791c16 0xb0c03c84e30aee)))))))) (q (q (q (q (q (q (q (w 0x35ba23cc1cf006a 0x138e30a8699172e 0xdc44fe86450ec2 0x1fac3b045778eaa) (w 0x13a439c80f70c8a 0x1d6439f85770ec6 0x73c23c87530eaa 0x6841d684750ab2)) (q (w 0xf8c1ee859088eb 0xbec171881a88f3 0xb144bf45778ba6 0x37924d7c1cf0e0f) (w 0x14945494aff85c6 0x2e160e78d5296ef 0x3a025d8ca011be5 0x3562606c4e11cca))) (q (q (w 0xeac1d38c0d1ce6 0x3ad261cc8c9039e 0x39bc6068e73074e 0x38ac46481cf0342) (w 0x303430f4c65919e 0x245456c85250756 0x138454a4915839e 0xd4162891498fb)) (q (w 0x139c549861e9947 0x1a2c335834105f2 0x139e08681cf15b2 0x59430fc64916c1) (w 0x328c48a82bd09ce 0xddc3118d96922b 0x1f6414f8ce71527 0x356c3d48e2b1a6a)))) (q (q (q (w 0xa941178b8502ca 0x5c61c8ca3122a 0x15da14fc077006a 0x251441e8e2b074e) (w 0x192441d83ab181a 0x20e441987930a6a 0xa7e0e78035053e 0x319241dc3a71d09)) (q (w 0x24560868035135e 0x1c1e0e7810d0e0d 0xd04136815d05e9 0x43401a82ad09ce) (w 0x1a34354868b0cd6 0x303217ac1cf16d6 0x8bc0fa8a950756 0x2454324870705ea))) (q (q (w 0xeb40e7829f006a 0x23e441e41f588ea 0x1f2415e82c50c92 0xd414f81f51066) (w 0x1a520fac475075a 0x206a14fce61151a 0x176445f83a7028a 0xa7c2708adf128a)) (q (w 0x230445e86150756 0x22e40e786450c92 0x22cc3cf853510fe 0x11d401a83ad03ea) (w 0x1a445bb855c83eb 0x2c9c44e8540853f 0xbd60e781a1006a 0x22f417d83a71bc5))))) (q (q (q (q (w 0x1e7c58e88bf0c92 0x22cc41888c30d56 0xbd443e88b70fde 0x73c01a81f5075a) (w 0x7d60d0855908ea 0xc2c67d821302ed 0x139e03680bc85eb 0x245a2a0ce770735)) (q (w 0x3984742469181ee 0x17642b78adf16ae 0x27ec1d58e9b0b9e 0x60c02d800f00ba) (w 0x684738837113fa 0xe6c56f8cf280bb 0x3c74d82850bb2 0xdc44fd89fd0fea))) (q (q (w 0x1502383c3ab1abe 0x191437d8d8d050a 0x39c41d58d5f0e0e 0x27ec4fe81cf00ba) (w 0x35f4460405d86e2 0xeb4271805c8a83 0x1760fa837113fa 0x138e00180050305)) (q (w 0x20ea383c03b0179 0x1c1c64c81a10756 0x27f40c1809100a2 0xeac74247078342) (w 0x3264383836d06c6 0x11d40fa83ad0342 0x12cc4f64707802e 0x2bbc3e4c15902a2)))) (q (q (q (w 0x34a23f7c037023a 0xe6c1d385730482 0xc2c5a981771256 0x38f43fa483b8756) (w 0xb1474b489d85ea 0x234c4678d1109d2 0xe6c2e78e9f0ade 0x3a6c142843d0ba6)) (q (w 0xeac41d85411ce2 0xd44fe87ef113a 0x1fbe1d68c99039e 0xeac41dc1331d69) (w 0x1fbc1b68363113b 0x1741d687071932 0x7d423a81a1002e 0x350a02ec1a10ab2))) (q (q (w 0x3a8a0fac0070022 0x1f2223ac3a70756 0x474577834f0046 0xc00281848e0f) (w 0x4400681848fdf 0x245e6f089de922b 0x2bfc0368dff0181 0x14bc14e8456935f)) (q (w 0x5542708adf0aba 0x61448580eb0dfa 0x1dc048845f034e 0x5740e7806d135e) (w 0x6843f789b51a92 0x2446b5406d93f6 0x544075818f030a 0x1b448a8e2b0076)))))) (q (q (q (q (q (w 0x27ec0d087ef136a 0x214c32688c880db 0x1fd432687e0831f 0x6560ca89a4935f) (w 0x684036837f1229 0x53c0ca83b90776 0x3c4d7406d839e 0x26d600981958012)) (q (w 0x16c40ac80070269 0x18f431083f7007a 0x1f8257fcadf0c7e 0x24404b86fb0c8e) (w 0x1bc2498d6b12f6 0x6841888aff07e2 0x151c037819e95ff 0xec0ad851715be))) (q (q (w 0x2bfe57f80eb0022 0x3c1ef8a6d13bd 0x15dc4ef4b1d87c6 0x2c741dc8aff1c56) (w 0x1bee32386fa95ff 0x4cc00680071392 0xdfc33b8ce70022 0x1b41dd83b915fe)) (q (w 0x15640c781cf029e 0x1b602e81a1002e 0x2b7c1fb85ab0c7d 0x2bfe2d6863e829f) (w 0xec0378adf02b5 0x2c760758011033e 0xfda4acc0df12b1 0xbb42f74b2781e2)))) (q (q (q (w 0x4cc56a42ed8be6 0xdc44fd85a50b62 0x2d8607781508b4b 0x1fd444882c31a81) (w 0xf7c53680150fc2 0xf8c004800f0026 0x18f42d28ab68fc3 0x27ec56f8e610c7e)) (q (w 0x97465045a586e2 0x1052536c63f0d32 0x29b473a8ca10482 0x101c3f789fb122a) (w 0x25640c2805500b6 0x83202dc1a106e2 0x29b4650800d000e 0x3a820c2c9fb0d32))) (q (q (w 0x97469d44078266 0x50c1a6834f062a 0x143410c806b033e 0xdc44fd8185080e) (w 0x96c0a8406b8a92 0x3ac08a8011069e 0xee402d814380d6 0x1f841dd85a507d6)) (q (w 0x6161b889fb039e 0x152402d8b1d00d5 0x27ec1dc85a507d6 0x6141dd89b506e2) (w 0x68400b8559006a 0x391a02dc06d00ba 0x96c1a7406b8422 0xdc44fd814280db))))) (q (q (q (q (w 0x16c0e788ec8287 0x37c442c418580ba 0x13844a28a7f062b 0x277c322885b0d32) (w 0x740e7884d1892 0x6141b881cf006a 0x7602e8d7100b6 0x217408684e9053d)) (q (w 0x16e0e78827109a 0xd641e38dc71475 0x6160e7864d11a6 0x1f864ef864d11d1) (w 0x2a1408687090309 0x16e6b8803500b6 0x15720c2c64d11a5 0x69c70585250e0a))) (q (q (w 0x1e414f80f704de 0x2ea384c4e9039e 0x11dc65847ef80ce 0x42c083890b034e) (w 0x1b0429885330a4a 0xd41e28a7f053e 0x214442287df039e 0xa7a083c4e9109a)) (q (w 0x32042bb410b839e 0x1ffc53f89df0a5e 0x1c243a4810710b2 0x3dc42981cf006a) (w 0x41e42684e90216 0xaf4162827110b1 0xd442e81070217 0x166459b88ca820f)))) (q (q (q (w 0x126c314892f0986 0x11cc23b8eab0942 0x1b0436289ad123a 0x191c46883c514fe) (w 0x13a40e7864b119a 0x3bc65a47099102 0xba466883531036 0x25d44688aeb05c6)) (q (w 0x277c32385d305f6 0x32c0c38709119e 0x13a40e780350b12 0x193401a8c371192) (w 0x35c400b8107030a 0x7602e801d00b6 0x28b202dc2e905d9 0x35b4457405d8c96))) (q (q (w 0x154c75640cb8c8a 0x16b44bc40ef803a 0x11b441d88cf06fe 0x68473083ad0756) (w 0x28c2083c5091ace 0x174c2b7881b0522 0x23f473885ad0b3e 0x19146b38e610d32)) (q (w 0xffc117811085db 0x199c32f86db0cf2 0x29fc22d841b07aa 0x5b4292852b0036) (w 0x1b7c0d382ab02e2 0x1b04103890b124e 0x41c1e28a1f12fe 0x22425e81cf026e))))))) (q (q (q (q (q (q (w 0x1a5c3304107806a 0xd544bc8b810b32 0x294436083c306a6 0x446117868b1216) (w 0x110426f80030825 0xd562848dbc840f 0xd541bf83ad1139 0x359c0d088cf1cc2)) (q (w 0x41c16282bd0a12 0xd5601a801d01de 0x339c1f585db1299 0x140c5468a6514f2) (w 0x23dc73086151bb2 0x25e220dcd6711fa 0x11d2176c50905da 0x1b0448581a702ba))) (q (q (w 0xbb41a9837f0786 0x73c08382c506aa 0x22400e85091ace 0xaaa077c03501de) (w 0x9b449389cd1a8e 0xf1450f8e910d82 0x22c404481cf08da 0x192447d80350aa6)) (q (w 0x7446986451202 0xbec47f410781de 0x23ec08382bd058a 0x3bc46980350c92) (w 0x225c1b68d10820f 0xd5600d8e8c85db 0x41c32289291201 0x7407788ef11a6)))) (q (q (q (w 0xec03180bc81df 0x20ec0b285350316 0xeb41d583a70f3a 0x229c0d0807717c2) (w 0xd641e386c30d0a 0xeb43ce4063839e 0x242c0318ba9020f 0xd640e783c70d82)) (q (w 0xaf41628a2c80c7 0x2002031c64900c6 0x62e0908553114e 0x20ba292c36d16b5) (w 0x154c69580630316 0xf94278862e80c7 0x232c2ca86d90b32 0x8bc1fc83ff08ca))) (q (q (w 0x134156845b045a 0x32408480010096 0x24740d381a908d2 0x1b1448589270dbe) (w 0x127c1e181870d82 0x1fcc440883306b2 0xe2c25e81cf118e 0x7407780630112)) (q (w 0x23e2000c035002e 0xeb424f404d8c92 0xd520c5c089039e 0x69c155817102da) (w 0x25fc360890b124e 0xaf4026416d878a 0x1f6c415883d02da 0x4dc000846d0316))))) (q (q (q (q (w 0x18c04484bd039e 0xd400b801d01de 0x13618587248003 0x154c1d6816118b1) (w 0x5c07780630002 0x5c60e78035003a 0x24a43b0836d0281 0xeac64c8161112e)) (q (w 0x4840b88645075a 0x5c07780630002 0x600e81cf006a 0x349408883bb1a61) (w 0xd4c1bf8ce7045e 0x1a6473085031196 0x277c32388d11bb2 0x21340e7883312b6))) (q (q (w 0x34ac04487f3118e 0x137a031c509006a 0xca412e802317b2 0x338431e834f02b2) (w 0x484077c37112f2 0x18e469850900c6 0x398454683bb0ced 0x217442d85090c2a)) (q (w 0x73c326864508ba 0x142407741118aa6 0xc1467040ef8242 0x444031414186c6) (w 0x400e8035002e 0x15ac1dd8cce80c7 0x127c46788cb0ba6 0xd64468846d04aa)))) (q (q (q (w 0x220441986470112 0x213469588c70fe6 0x44601a89df039e 0x11b433b8e8f10b1) (w 0x11bc3a483bb0772 0x444326884908ba 0x154c0e7803513be 0x11b418a816c8223)) (q (w 0x2114424884d0112 0x12f40e781370fbe 0x5864ef83370aa6 0x9bc50f8391034d) (w 0x22423688cf1be2 0x277c0b0864d1a56 0x403181110242 0x601a81cf003a))) (q (q (w 0x2cd200ec2e91a29 0xd8c56a406386da 0x236a088c2210606 0x58615e82c505f6) (w 0x20d407b830b1671 0x1b0448587e7034a 0x27bc0b08511078a 0x237446c83ad0f46)) (q (w 0xd446286450c92 0x1e8a0b6c001116a 0x40b681c1075a 0x3ada0b6c0010b1e) (w 0x221c46a8d731cc2 0x1854546851082e3 0x2ea43d1418b8a12 0xf1c36083ad1216)))))) (q (q (q (q (q (w 0x224462818b1376 0x164a0c5c5531146 0x2f2a12ac26704b2 0x1e8a137c56b0486) (w 0xd40c581c10dee 0x231432288dd109e 0x584494800102da 0x191432488dd11b2)) (q (w 0x231446a8035109e 0x2314326800102da 0x155c3e240018002 0x1cfa0b6c8a102c3) (w 0x21620c5c1db03c6 0x145c522430388da 0xca61bf8afe862b 0xd561bb86190c79))) (q (q (w 0x18ba1c8c22f18a1 0x20ca1f2c35909d2 0x3a2c45943ff95ce 0xe441f288f488bb) (w 0x18f425c8154893f 0x53e1b88adf029e 0x2e72295cc4302d9 0x155c694800d19ce)) (q (w 0x198670187b08b13 0x19e6419835911a5 0x1a5e41783591161 0x1b665c5835919b1) (w 0x1f4c3ea837f0d31 0x29fc32284e109d2 0x20ec3c581db0a6a 0x155c0b08c990f86)))) (q (q (q (w 0x76c27089448db7 0x32e456879d0196 0x1914324846d0835 0x1c2623687ac8837) (w 0x106c2708a7f03b6 0x351432c40cb8196 0x1ebc20d86150a06 0x14bc29a879d0f56)) (q (w 0x326432486450196 0xe9c1d586db0a56 0x13a453f40cb875a 0x1e7445881db0fbf) (w 0x29fc2748bf68fff 0x1c263ff870903b6 0x1ffe4aa85351881 0x32c2958bff0e12))) (q (q (w 0xeac1d683a70db6 0x14d43ef87d48197 0x1f0c3c5880903b6 0x270a295c55702c2) (w 0xeac1d38475000e 0x1c246b98c568e13 0xeac404816d1106 0x444e48dd28fbf)) (q (w 0x339c099800d000e 0x34ec73d48018b12 0xe9c40085ad06fe 0x2002476c3ab075a) (w 0x14d453f84e10652 0xeac1d388ed03b6 0xeac4048c990fbe 0x307c5404329875a))))) (q (q (q (q (w 0x1e2c3e087d503b6 0x1eaa3efc7c30f6e 0x247c2cc864912ea 0x1e843d8866109d2) (w 0x315c50383e48cc3 0x5b441988d30e12 0x19241748ab08e13 0x2fac53f84e919ae)) (q (w 0x247438087090a6a 0x76c1e286c50d92 0xeac1d683a70cc2 0x16c2f946618bca) (w 0x1a5432488bd0ba6 0x1f7c64c86611166 0xd4065852b0652 0xeac1d683a70002))) (q (q (w 0x39947418cda80b7 0x38a447940cb89c2 0x241c2818dd90ace 0x191475786fd11fa) (w 0x76c41e80cb0aba 0x32e4aa88cf0f5a 0x23fa194c4e9126d 0x22b44aa80cb159a)) (q (w 0x22fc3d6855703b6 0xb1452487d1107a 0x16b41bf8d2c8197 0xaf465f878d1002) (w 0x1f7c32d81608a57 0x14d40ed83288cb7 0x22843ce88b10d2e 0x1b1448e87088653)))) (q (q (q (w 0x1e8433c81db0786 0xb1430f4661875a 0x13c22a461f857a 0x11562f980c50186) (w 0x312c6d68599093d 0x1c2601d8454893f 0x1f7e2748cd70ec6 0x127e1ac849f11f5)) (q (w 0x16643918497063d 0x2cb462586690d42 0x1d1c1ff835d0076 0x127c41b87db1082) (w 0x24741e183530db2 0x192432286cb120e 0x157438286fd0dfe 0x187c0ed85350fbe))) (q (q (w 0xafc1d583290cc2 0x196c2ab8cbf0582 0xe9c1d682bd0586 0x1a543848752857f) (w 0xb0c065852b057e 0xeb41d5805b057a 0x5c0008035074e 0x1b1c5d8885a80b7)) (q (w 0x2122065c3c50c8a 0x312458c42bf8606 0xee427082c18f2a 0x214c6b988011cc2) (w 0xc7e4268425108e 0x247c2cc897513bd 0xc7c42e835909d2 0x209c15f846f0e92))))))))) (q (q (q (q (q (q (q (q (w 0x24da15fc5571092 0xc7e3ca8c4903b6 0x35c43dc810b057d 0x16e000803500b6) (w 0x1f1428488090835 0x42e2aa85530f82 0x76c0858189191d 0x1f041d683ab0f16)) (q (w 0x1ee400085550aa6 0x16e000805b0aaa 0x2ff2085ca2b1739 0x6263c688090db6) (w 0x1d043e882e90e11 0x14d40b6846f08da 0xafe3c581db14fe 0xb0c3e887090e81))) (q (q (w 0x13a415f82bd058a 0x1f0c60981890faa 0x6261d583ad074e 0xdb41a7825b0f91) (w 0x46c64c8e0f0e4a 0xe9c1d683ab0312 0x16c00b8001006a 0x21640ed80ca8313)) (q (w 0xdc41dd84250f2a 0x50c0da80ba8197 0x169412b803b00e2 0x1d2406583bd0266) (w 0x2134423885308de 0xd3c00b85571092 0x46c1b8834d064a 0x16c00081890f72)))) (q (q (q (w 0x21644ea814e80e3 0x214c03882bd058a 0x16c3dc811b108e 0x62400b8001006a) (w 0xeec1dc867680e3 0x64409f82188177 0xec1a6815101aa 0xb0405d836d0a1a)) (q (w 0x46c423846f0e92 0x32e42685571092 0x93c2e9858d1895 0xd4c1a7870713be) (w 0x4fe42680bb063e 0xef40a889ff164d 0x87c1b6803b0a4a 0x1d244ea813f0442))) (q (q (w 0xaf416282c310b2 0x1c442e84e90196 0x1ee442385570236 0xd40c48d7110a6) (w 0x1c602d80170002 0xeac392830b1c69 0x4843dc87cb0f8a 0x16c00080710aaa)) (q (w 0x16c0008c8c80b7 0x32e0ed879c80e3 0x27ec32985d91c61 0x172c18a84fc827f) (w 0xd4c136813f0d32 0x1b2c33883c1054e 0x232c1178e290e2a 0x23442818dd90ace))))) (q (q (q (q (w 0x5b441988831192 0xd4326864713be 0x281409941438716 0x13f412e8517148a) (w 0x234409f8d3b0d32 0x191c4ef83251106 0xd3c1a689fb0c9a 0xe2c0a1811b06e2)) (q (w 0x17241488cce8287 0xaf41c587e0829f 0x35c40a18189858a 0x182a0a1c0350716) (w 0xd20c8c6091506 0x38a20c4c05b0312 0x19e441983c11212 0x66c51a424f82da))) (q (q (w 0x2bec1a681550c06 0xa542c4419b8236 0x66c1b683630be6 0x159c2b588cb049e) (w 0x23242e98b2d029e 0x277c0b688d11886 0x50c0c4864d0c8e 0x401a8d7100e2)) (q (w 0x1c602d838b002e 0x403885551919 0x2b7c0b8405b80b6 0x50e02d8d6280e3) (w 0x236c3ab89d500e1 0x235415e82c50586 0x2f4c7434071910e 0x8bc714813f0e2a)))) (q (q (q (w 0xeac46b856706fe 0xe9c6ec85030a22 0x1c4744864911b2 0x23142aa88b5110e) (w 0x205c41a85571146 0x5c63ec856e80e3 0x1f1c0a18071109d 0x2622038c05b0002)) (q (w 0xaf416288db05f6 0x4c41f58a568313 0x93e36583c08337 0x236c0cdc5d30335) (w 0x38a41c885671222 0x235446b824f0e2a 0x155c0c488b51146 0x37b469441898aaa))) (q (q (w 0x15ac5a68a3104f6 0x9a412a86a0849f 0x34a41d683f116de 0x23544e681310756) (w 0x56215fc56b169a 0x9a412a8c270232 0x176c56e8a6304ba 0x221c46a82bf0bb2)) (q (w 0x15ac5a685570aaa 0x4c43298600857f 0xafc07383eb07da 0x155432288dd0ad6) (w 0x20d40c488c50aae 0x26ec4c48817109e 0x43e3801700e2 0x562038c05b0286)))))) (q (q (q (q (q (w 0x39e2036c36d00da 0x46c46288d50fd6 0x1f1c0a1884f00e2 0x562000c00100b6) (w 0x1924438405b84b6 0x40a1c86700e3 0xafe32688428313 0x1d2a160c0010e75)) (q (w 0x98c27e8453018a 0x4fc56f846f04d2 0x339c1bf8a8d1a76 0xe9c28186150756) (w 0x2184436864510ea 0x4fe433855710c6 0x116c23280830dcd 0x131c293810f08d2))) (q (q (w 0x1c4c4c686b30986 0x21cc0cd85671c52 0x4fc43b8c1d08da 0x20a43f1886b10da) (w 0x30ac437886710ca 0xb042aa855710c6 0x44058869002e 0x260c3cb40838312)) (q (w 0x21d41278be4821f 0x21a4436873b0c8a 0x4433855710c6 0x1e5a041c0830312) (w 0x13a414f81c3075a 0x31f4546413f90ee 0xeac3cb8c170386 0x20a41d386151306)))) (q (q (q (w 0x21d409f884310ce 0x219c32686451086 0x20a43dd8869021a 0x140c0cd8be4827f) (w 0x191443a886310da 0x1a9c2c3419b90ce 0x25d417d8599057a 0x159c117846d10e6)) (q (w 0x154c4318c030336 0x21bc434813f10ca 0x202c04181431052 0xb8c3a5413f8002) (w 0x66e2ef846f0be6 0x219a127c2f90681 0x1b9422642c18c8a 0x135c1fb860f0587))) (q (q (w 0x305c1378bc3080a 0x210c5988bfb169a 0x2184436864d0ab2 0xb0443a88670ad6) (w 0x62409f80010106 0xa7c0e1810e84df 0x376443b84e9062b 0x219c322864d10ea)) (q (w 0x20a42a98865021a 0x1eec434818904de 0x20e09f80010106 0x2aca09fc4831421) (w 0xd2c31d8ad50b5a 0x4160426f86e2 0x18ea160c00110ea 0x1fac421431f8c06))))) (q (q (q (q (w 0x46c194c8670c9a 0xb0425e855910da 0xca21c8c0010106 0xb041c888650242) (w 0xca6000808310da 0xe461b683ab182d 0x1e5a137c61504dd 0x3dc18a441b8386)) (q (w 0x210c1858865069a 0xe4418ac8670c9a 0xc2c137887709d2 0x399c32688430222) (w 0x155c43288670f76 0x20c43483290aa6 0xeec07a41118002 0x39840aa8d1113fa))) (q (q (w 0x2d04284812101de 0x14d43cb40ef86e2 0x1854287860084df 0xdc4733856b0d32) (w 0x5c0c4886d01de 0x5e08880830002 0x3be236819b10e5 0x154c18a419b982e)) (q (w 0xafa18ac5570f76 0xc541b68c1717f6 0x219427488671bd6 0xca4160856b0aa6) (w 0x44400b88770312 0x600088690106 0x98c00bc28f1a51 0x4cc00881768107)))) (q (q (q (w 0x2240e18d308223 0x34ca0c4c7c50f42 0xf441da83b105ce 0xdcc1da8d32851f) (w 0x2282147c28f06f2 0x302a0c4c84d0312 0x22aa160cc550c96 0xb0418ac8490c96)) (q (w 0xc0a147c28f03f2 0xa3c18a8e270c96 0xec4673428f8002 0xc5617382c1876a) (w 0xde4160432987a2 0x95c2c943298652 0xe461bc83d104c6 0x120e0e181cd0e7d))) (q (q (w 0x127e47d864911a5 0x232a288c02d02a5 0xa3a295c8f10c92 0x5da147c0010746) (w 0x1554088458d8266 0x16961928b328223 0x187e26c84cb02a9 0x22aa0c4cba90311)) (q (w 0x44232dc84912be 0x192c427411199ce 0x2e7c5f1466191b2 0xa3e14789888cd3) (w 0x101e1158011080d 0x120e2418baf0e81 0x19e642480890f71 0x53a163c2c710b1))))))) (q (q (q (q (q (q (w 0x162467386d98afa 0x174c194814e8db7 0x1bea194c001051e 0x1c008800d0322) (w 0x19dc0a7857d0ca6 0xa545cf86e58582 0x28bc00083b107a2 0x236a373c329051e)) (q (w 0xec43738a630cd2 0x419483d1052a 0x19a60e18aa88653 0xca4373c3cd05f5) (w 0x1e5237dc001051e 0x28ba0c4cd310312 0x419481f90df6 0x1bec3738c628df7))) (q (q (w 0x4147832903f2 0xa3c1da86e48653 0x4194837306f2 0x16246738cba8653) (w 0x32ec41d4373873a 0x32ec69446fb99ce 0xdca383cce7173a 0xe8c0004373873e)) (q (w 0xc9436d43298652 0x46c1e8834d052a 0x101a36dc36903d2 0x4ca384ccbf160a) (w 0xa5436ccce70db2 0x1562384c3250e12 0x1b6c1b4870919c2 0x1c26000828f0652)))) (q (q (q (w 0xa3c19486db0ab1 0xc9436c46db8002 0xa3c14a86db19c2 0x1b6e000832906d2) (w 0xd2c57781150419 0x1c245174723869a 0xda436d83d103f2 0x1c2463180010652)) (q (w 0xda436d83d103f2 0x1bea194c0010652 0xe841b9839d073e 0xca6000828f0652) (w 0x313a1b9c2e7189d 0x41478ba705f6 0xca45d383730652 0x70c54a428f8002))) (q (q (w 0xed41d886e48653 0x30fa1b9c9df0002 0xe8c1b946db8c9a 0x193450643738002) (w 0x120c01a8c911006 0xf2c2ab8ba7076e 0x154c6b8800106e6 0xb9c13846e5851e)) (q (w 0x24c2384c00106e6 0x28346b8864d136e 0x154c37287091922 0xdcc5d383b70906) (w 0x120e14785570002 0x5862ab8e3502c1 0x120e00083a30905 0x1982372c2e705f5))))) (q (q (q (q (w 0x2362330c6e50746 0x191432488dd03ce 0x8b4117826d11ae 0x43446289f50552) (w 0x1f1c56c868d0d52 0x240c2a988b50aae 0x6fc03c866111b6 0x1f1c3ab89ef0f46)) (q (w 0x155c1db8483106a 0xdcc5d38035051e 0xec420341e78002 0xedc64c828f876a) (w 0x79e00081e706d2 0x79c17383a304e1 0x1b6c50642718002 0x40f38ba70746))) (q (q (w 0xe8c24a41e784e2 0x79c0008271918a 0x1e140f088728003 0x1914326885a83cf) (w 0x73c0e4877086d3 0x1dec326876e86e7 0x213432388d08907 0x7843b3436986d2)) (q (w 0x19143c34661839e 0x2d8c38146db8ef6 0x3fc275829e8dcb 0x1dc41b98865053f) (w 0xa8400088670f76 0x1632381c5530ab6 0x1fd22c6c01119ce 0x1c26008800d000e)))) (q (q (q (w 0x1e3642a864d1195 0x9042d38d3b1941 0x234c39c87b08f93 0x233c2cd878c8fb7) (w 0x2de42cc8975124a 0x191c2ae849b0a76 0xfe420c836913be 0x1cc4580891d0dfa)) (q (w 0x19a40b1868b1216 0x220446387a1109a 0x14ee24187db053e 0x35c429d80ff0905) (w 0x1e0a29dc55b0f1e 0x1f6e3bd87318c92 0x17aa29dc3a30a75 0x17442c383930546))) (q (q (w 0x19642cc82f90ace 0x34ec4bd8e4d0c12 0x1af45288a010c2a 0x1a2c346836908fe) (w 0x58c3348b010d12 0xa7c3d0884d119e 0x156c15080010906 0x19343bd42a38aa6)) (q (w 0x1e341518d3d01fe 0x154c2ad82a10002 0x29b43e484e11ae2 0x32641d183b1051e) (w 0xedc29d836b1a6e 0x156c15080010aa6 0xe4e1d18c908547 0x70c3b242a38546)))))) (q (q (q (q (q (w 0x7543c5453b8392 0xa8c29dc53b0ece 0x156c1508001076e 0xfec47942a38e06) (w 0x1a262ad85588cd3 0x22c235eceb11c29 0x11b4381c77709ee 0xc7442447c99232)) (q (w 0x1cac32487f4863b 0x3400387070fbf 0xd841b383b50022 0xc721b0c55b1932) (w 0x1364304431d8746 0x168c1a78ca10ae6 0x17d417d865304ba 0x11b44aa82e70be6))) (q (q (w 0x62448586fd0aba 0xec41d1831d0112 0x1a2464c8361051e 0x13dc3c141898ab6) (w 0xb9c2f982fb1d22 0x311c324846d1232 0xd8414781890e06 0x156c64c82a10002)) (q (w 0x97469d83688313 0xa3c53684d3069e 0x6241b583a30762 0x6262ad86891932) (w 0xe4a147cc150fa1 0xa84000853b0312 0x232438441898ab6 0xd8627b885c863b)))) (q (q (q (w 0x291a0c4c3b70311 0x97c133868988da 0x1c24195819a8e13 0x66e151818910c6) (w 0xa8c0c480ef10c5 0x219c4ae89828fc3 0x192429e47e3928e 0x16bc43883f7092e)) (q (w 0xba434482fb13aa 0x11bc23488730e96 0x218c2ae846508da 0x2184435885f10da) (w 0x156c00087bb06e6 0x21dc34c8e668b5f 0x1c142d784e109ee 0x1f841dc8c170fc6))) (q (q (w 0x300c3b881870336 0xa8c0c487bb06e6 0x66e2ad82a10002 0x21c22d7cba910cd) (w 0x21cc64088430c96 0x1574236852f074e 0x1e5c2d7890b0dfa 0x460183730336)) (q (w 0x1eec431855b0542 0x8ca2d7c2a30312 0x13dc43b823386ca 0x6243b885af09c2) (w 0x156c15080010546 0x1a2413484548b5f 0x11bc439874b05d2 0x3bc2d78c1708da))))) (q (q (q (q (w 0x624431819b0402 0x156c15080010546 0x1dfc3218c048313 0xed42c481110022) (w 0xec42ad83b71932 0x66e2ab8a2e8223 0x27da0f5c1eb158d 0x66c17383d1035e)) (q (w 0x446088836703d6 0xafa0cdc75903e9 0x218c0778c17074e 0x62408888670aae) (w 0x155c384886281df 0x7ae07781890222 0xd3c0d781b70185 0xba4344825d04d2))) (q (q (w 0x11b423788730e96 0x3bc0f5855710c6 0x1dba077c1890222 0x110c682411186c2) (w 0x156c3e4855c8313 0x7340ef8766835f 0x1d040e4873c83d7 0xd9c4c541eb83d6)) (q (w 0xa8e09989c883eb 0x1a6425885b10a35 0x174c66742bf9a76 0x11560138a7286c3) (w 0x22822d7c08917cd 0x321418e46438c9a 0x49409582128c97 0x82e110820a8d13)))) (q (q (q (w 0x173a384c57b0b21 0x1c67547c9850a 0x18223f0c00d0456 0xed409947e3899e) (w 0x19e40b988a08fd7 0x20060d481a50112 0x1f8e30a87e30d31 0x11b4321c6431091)) (q (w 0x202e54888589007 0x185455948179006 0x216e1df80ee906f 0x2132435cc491099) (w 0x1b62455c79502ca 0x54236ccad5060a 0x2a9c3d048ed81d6 0x98c2c948ef9552))) (q (q (w 0x212a47ac24111e3 0x241247cc76f09d6 0xcdc72b49038542 0x2ee1d680ba920b) (w 0x1b92089c1e50225 0x88450d41e58b4e 0x24262bf8d888dcb 0x359248ac1cb1c45)) (q (w 0x1f5c304491f8396 0x222630d88888faf 0x1ce2494ccbf1bad 0x48c10747398386) (w 0x31e44694123824e 0x14d439f4931919e 0xa4c69449378eaa 0x19dc32381468527)))))))) (q (q (q (q (q (q (w 0x25361728ae4928b 0x1f324acc3a313bd 0x2cfc3a4495b9a2e 0x257e07f8aa892bb) (w 0x18224c1c3a306d1 0x7143bd498b87c2 0x1cfa4dbc7c50eaa 0x6fc5d449f5838a)) (q (w 0x281e556876693ef 0x27d650381bd13e9 0x28360a386450639 0x1e0a508ce1d10f9) (w 0x23fa50dc8bd09de 0x248c4974a479992 0x5940d1492398f2 0x6160c2885c8347))) (q (q (w 0x331a531c2391389 0x13a44274a6d848e 0x36d4022484b9096 0xb6c3ba83ce9503) (w 0x1e8a1e7c1f5006a 0x9e415b4a83837a 0x2a461108dfc950b 0x31c2105c3670415)) (q (w 0x1f3a54ac36705a6 0x216c2c7496192c2 0x1e2c0e887409553 0xad20e8c9f5140e) (w 0x68c67f49f598ee 0x281e1b38c088347 0xf42556c84b10b9 0x9d46944ab185a6)))) (q (q (q (w 0x2ade11c8c109567 0x363a563c30d1a19 0xd7c55c4acd811e 0xdcc33087ba95bb) (w 0x2fc03382008cc3 0x65c05f4ae58186 0x78c62641978186 0x7843b74aff9836)) (q (w 0x29a45394b059086 0x29a459d4b1d8616 0x30f45a94a698612 0xeac02a8e850472) (w 0xc2c13f839b074e 0xe6c1368a1e964f 0x2cd61d68182965b 0x1eea352c6a50789))) (q (q (w 0x1234306441b8836 0xa04184839a891b 0x2cec11c8d28966f 0x2a6c55780dd0afe) (w 0x9be13788669673 0x106c0ed81cf0f15 0x218c0e787c08837 0x1f940e786e8967f)) (q (w 0x2d060e7873a8dd3 0x2ada3f4c7e907ed 0x8e415a4ab785ae 0x175c5da4b5b85ae) (w 0x38e07186ec8baf 0x109e211842702ad 0x183a376cc2b10c5 0x1cf206fc0df01c2))))) (q (q (q (q (w 0x32425b1c1e303c2 0x7643a54b419682 0x21b20c5c18b0f2e 0x4fa5bbc7cb039e) (w 0x2b743b3413f8912 0x27b40a944898fa2 0xaec12f8ab296f3 0x176436a4ab38572)) (q (w 0x16c45a54b8187d6 0x123630d848c970b 0x10ba5cfc4910c1d 0x46c1c440438086) (w 0x834108806b06a2 0x265a5d7c21d0432 0x1ad24cbc953058a 0xf744a046b58e12))) (q (q (w 0x11c43aa470987ce 0x2ed615e82b49763 0x25a25e1c9051bb5 0x2f2e41e88f3045e) (w 0x20825e9c29700e5 0x9fc5cc48219796 0x239c44a83f69797 0xf840098bba912b)) (q (w 0xcb407a48e787c6 0x4c25ecc15302b2 0x28844144be38ba6 0x72c0e0873e97cf) (w 0x1df469f87c697d7 0x2cfc45141eb83d6 0x2ffe0e78866967f 0x30163aa81e310cd)))) (q (q (q (w 0x1e825ffcbff0f89 0x1eea605c7c50382 0x30363cb8771037a 0x219a60ac1c70ec9) (w 0x11b40f34bc5978a 0x306e236884e83cf 0x243a60ec35b1765 0x32e2487cd5d01fa)) (q (w 0x7743ab4c1f8af2 0x83a5b1cb630efa 0xc7204ac095061a 0x295a171c2e905c6) (w 0x36c7544c3788a2 0x2fdc46f4c39800a 0x30fe248831097ef 0x29922d9c0db0b65))) (q (q (w 0xdd461f4a659ace 0x2bc431e86090c16 0xdec5338c6886eb 0x30560e08c1494cf) (w 0x237a61fcc431189 0xb4c6344c4188da 0x2ac61bc8ab09893 0x1f1a626c38b13bd)) (q (w 0x106c43487a30382 0x339c1488d548837 0x484693824714da 0x5062a680010282) (w 0x1642536c9a30349 0x15e42bd89f109ae 0x3ac08b815293e3 0x1144598854a98a3)))))) (q (q (q (q (w 0x257262acb210ad6 0x15344624c5788e2 0x2d1a631c64d18b3 0x174c52b4b4787d6) (w 0x310a632cb4714af 0x326432688a114ae 0x31c62ad8b4718aa 0xbea63bc64d1889)) (q (w 0xb5c0004c7d85ba 0xeec53f831d188e 0x156c17d82bd0772 0x193445088671886) (w 0x31342978c6318e2 0x219c0ed87a098e3 0x328e16283c0991b 0x31f45f281cf17f9))) (q (q (w 0x258c63186610002 0x31c42a68555167e 0x31dc6b14b3f989a 0x318e2a385ab17fb) (w 0x31c626c85b312f5 0x19b64a9866d1801 0x28142258a53040d 0x29942e9832b1036)) (q (w 0x359c34c8b4718aa 0x318c2a68615151a 0x18e42a68c71189a 0x2cfc30a86991ace) (w 0x2b843e642078716 0x313462a8a5694a7 0x2ff42a68b471932 0x2cfe10383b70a9a)))) (q (q (q (w 0x185454682c106e9 0x81e1c58207167e 0x218a160c4ff1321 0x315461b40cb8196) (w 0x19244714375968e 0x2cfe5a483c689ff 0x2ff65b6854906e9 0xb044628c4d1886)) (q (w 0x81c32688c91142 0x15740f380ca9803 0x29fc15e89288197 0x14bc27087a103aa) (w 0x14243bd8501118a 0x79e43382071802 0xef2621c3cb1885 0x281441b88331bee))) (q (w 0x1b2c591835306ae 0x219c0f380cb0e0a 0x14243bd84e10716 0x152c225864d118a) (w 0x14bc6268c55095e 0x310c1038c010a02 0x140432688a1118a 0x65c2071802)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15033811097),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,1026919682966642856),(14,132506654679185),(26,1425454),(33,574469467639158560255265341574),(38,73450656099160081095139478),(45,65288783422209257534333078),(46,927838287778398267),(47,9187573052074903404713),(49,1040432130579177622),(50,963870381855465495),(53,7158165463545855164550),(54,7969817691493806317718),(56,128655746097216),(65,1049464069583937707),(69,1582191371073917348503010435743750),(74,4929105909737559610537468450955402),(79,5866722219609308217422),(87,927837191354318991),(88,963870386419859607),(93,11275575354),(101,73450397970856484587929659),(111,133605830647955),(113,116010826260627),(115,73450914556265487358607560),(116,85837127803393394184757267),(119,100611824025647),(128,9187573055373639614641),(131,113262247657500),(133,1058470171071824015),(135,105557411708956),(136,9150422813660022513722),(137,716158662683549838),(145,7158160953350030549130),(152,1062978719843991756),(153,1026919683100868776),(159,19109680895795185690677187267669344262),(160,74962367014717750265700505),(161,15705047104),(162,1121528814205477009),(163,1089970077414260850),(164,1085497268139008167),(167,1062978719843827886),(176,16242040862),(179,1121529913046163639),(180,711654509138894875),(182,6040436766),(184,1121529364297384163),(186,1099011912292032595),(187,1094498968627724434),(188,6715331001493094449206),(194,16644522104),(196,70729798318347156907442311),(197,864776900026572833),(199,1876154),(200,9003105606937009897652),(202,13087752338),(203,792719855811936392),(205,810742502202146832),(209,20106906138682654987015912187284865038),(215,871584749913088801011032358944),(232,711654513233231905),(242,1121523315976626345),(245,1008893188151312417),(250,1085473625350676640),(259,73450397975365032823242811),(261,8929264569304701395113),(262,873790146729820294),(263,873792345753075846),(264,873796743799586950),(265,124804368777350),(267,122105197422654854925770786),(268,873791246241448070),(269,873793445264703622),(270,873797843311214726),(277,107214464712872),(281,136903694672053),(282,10847144907794660253702),(283,10847144912192706764806),(294,819750800968704134),(295,1396214294466838550),(296,1035927981128999046),(298,127008761127081),(309,7416487435123968778406),(311,864776896872423488),(312,15033966688),(313,10994736881380184383498),(315,72844938756707060769087634),(323,837765199746654346),(324,1053937981860438154),(325,1053944578930204810),(327,8855306438629957165086),(329,1067478468093370536),(335,3579078225696647274521),(337,75264598415575460902961320),(338,3288653839),(351,616567590146598210915469172888),(352,8412728729038313152706),(353,601709891823448838970495361158),(355,8855274904080005603375),(357,1040455772629557383),(369,1085466478122246234),(374,69823878640316193571020950),(376,72542670448848202592682128),(377,1080969475564880016),(378,73450139590326567721648266),(381,16175161520),(382,8966158054153451397289),(384,11289920815357093109778),(385,1080966171660509242),(392,837769598330101906),(393,1089971177462849682),(394,132506386440369),(398,98967590600794),(399,9187573050975391776947),(404,29319808829440772280672285),(426,1121529912375025817),(432,8892389113697733558444),(436,1982650),(441,864774697848676383),(442,2765623199126204725582730194164728151187931292),(450,1116998273120780440),(451,11806208971939372072977),(456,8523413681683813367961),(457,12953305118),(485,16712081601),(487,8892199938872944361518),(498,113643491624268673533354039),(511,15704965174),(512,1094503917570736158),(515,8412544060560386654376),(519,1035945575865450695),(520,963883583378350214),(521,1035941177416278150),(522,69520872489724782211874950),(523,1035945575865442438),(525,1008911880251736097),(530,1974445),(531,7416487435122425118868),(537,8560329705972183711912),(538,1099011915513651410),(539,12175328519691929477130),(540,36573216069575573701394463),(543,128656686547147),(544,113263389532298),(545,128656552321162),(550,129207784546474),(554,8965959893569615552647),(558,15705227350),(565,9150422813659485626426),(570,125356876300442),(572,15571148995),(574,247617025176151133020431597584),(577,12483493912),(579,1589801458478759958),(580,39880044870635198900265773264640671774),(581,12470512453668838203410),(582,133605092925618),(583,1008923974476701785),(585,117661972979858),(586,123157785346139),(590,113652751966364216383176756),(591,16644915320),(600,133605831155925),(605,1544765462205054998),(615,14564352151),(625,86871888846983),(626,122408203798455938494070850),(627,6383294111765278867592),(630,1094498417932353582),(638,136905507045596),(639,15705350235),(641,1121529913650462902),(643,8412692696941886718105),(646,100616656593031),(648,65288156192370657376403591),(649,134156593627341),(658,65288746528717261354746001),(661,15705358438),(662,1044962121035997319),(668,6491118844266153468700924303376398),(669,711654513232846881),(670,247616118703174372530829410332),(672,16242098262),(675,1026942224498704541),(692,102266796662930),(694,68613440138143526198296711),(695,16242229475),(696,16242262243),(697,15705358563),(698,206716307021912),(699,8892389114796842483857),(708,8670996634326120333471),(710,8966144558197707735208),(711,15033909344),(720,132506654941360),(722,16309305525),(727,255042247670909137507758366745),(729,102266997989527),(730,1117024664621465768),(731,1080992019110232232),(732,1117020816129196200),(733,1117024664621220008),(737,130305752514731),(742,927843787484307514),(747,132506923163821),(753,1080994218401956012),(755,299616552525258930575983132742),(756,1042470036902331519248535846944),(765,222109201236019),(768,1099011914909532372),(777,1675403390463148084),(783,7933050312382290796692),(786,1117025764669882573),(793,963870386016215063),(801,13825949774),(805,128654941454504),(807,1837531327244222522),(813,747786513489713412628992614414),(814,4464580488031405129753),(815,14499438098204019736582),(816,864778000075071521),(817,4316911943906366947368),(818,14942159955973048975366),(819,15089733908562725388294),(820,8855473044873370263623),(821,3449143),(822,34231515393912578560979619022712987680),(823,3514655),(824,3547439),(825,157784281120800),(826,27505460689152772346716174),(827,837768498281513018),(828,7600896314764337471503),(829,3449113),(830,26599578080273431238426646),(831,3547417),(832,128657893621851),(833,10588976081698453446681),(834,3416349),(835,2398328948755641090070),(836,1022435325195247754),(839,8966176081197418266670),(840,5571209470626490474522),(841,1783488131715776570),(842,963869287847886934),(843,9150512902143969075257),(844,136905506881720),(845,3186983),(848,534854176828936409132123234440),(850,2398292928205697630240),(851,1616818657659502606),(852,3481903),(853,9150548936445525671993),(854,14315123807345938333762),(855,2312358120432819174024336059219974),(856,3055923),(857,3514711),(858,9150666051479267909830),(861,3547447),(862,131957100494945),(863,80273610948675),(869,3547457),(870,3252563),(871,1035941177416278159),(872,7564079388915934544008),(873,14942313105852063088706),(874,9003074082841747325122),(875,15052993570294320398402),(876,4929207435025917687147930578157736),(877,16241590296),(879,3383631),(881,3481935),(882,6678473543791827665040),(883,132506923311265),(884,58034269170230913495998497),(886,8486466157489234174016),(887,1026923531458642059),(889,824256049930616982),(891,123155839189050),(892,1445708812874612768),(893,581894085043731908674660319388),(896,3514721),(897,9150512885652569923662),(899,8670897555134318182538),(900,9150666051479402201283),(901,226503757856816),(902,11437373169657520209951),(903,2941263),(904,1400676665629884454),(909,38219483354810329236405962346682769440),(910,1121520015226888345),(913,7158165463548002771082),(914,68915671624574030218207382),(916,1121523315305160857),(917,1053922586415644778),(920,128653061742616),(921,1090003616747077833),(922,132505983885488),(923,1062978719844114637),(924,3579078226246335963158),(925,12886425664),(929,8633918497494601515146),(948,810742502202212376),(949,12618090910408166268998),(954,106115020226720),(959,1053941280395296874),(966,15436562534),(967,1117015867252736089),(968,614091408168631960482851913922),(978,16617317571321613030285861654378921990),(985,1896081970556502072),(986,16926990841650492131713038),(996,1058470170803527819),(1003,8966135548799563972779),(1004,136905372827879),(1005,15704719384),(1006,716156463526002742),(1007,128652659474566),(1008,1026919682631073959),(1009,1121529913046139031),(1010,864771402066083904),(1011,86441553801710807428620317),(1012,74962293182703809685160130),(1013,1026926829993615528),(1014,927840490828922958),(1015,53198639728292136364368008),(1016,9187573042176412975271),(1018,80273610948698),(1019,1008886590141939808),(1021,133605831188693),(1023,8855364982672240386139),(1024,708163969013848060646545154070),(1025,113262180835425),(1026,23879015370781403396653070),(1027,1950089428668301334),(1028,1121528809910419486),(1029,16107651184),(1031,4949509608749678336012163389587478),(1035,131955221282913),(1036,1099010266179010764),(1037,8707921674059747000488),(1038,53199119357155448965939336),(1039,132506923630797),(1040,6288141257870824840332470433357874),(1042,614091710584585833374241325254),(1046,1040432131183337622),(1051,9187573055373639614631),(1053,68915671611059932532818076),(1061,8265105217604838694970),(1069,106115153797167),(1077,1008908581582118970),(1092,8966198612391372693708),(1098,1080980472493310064),(1099,68915671624570731414888598),(1102,8412557569709195903132),(1109,837755296490446875),(1139,133603750527158),(1140,129204428341338),(1142,55616491367525793297227912),(1143,10552240204141474078742),(1144,1040455770616176806),(1146,1040455771018895529),(1148,7896044216647773003834),(1153,1080969473349263407),(1154,711652309847171095),(1155,3383655),(1156,74055672636498179599646886),(1157,3383583),(1158,2629919),(1159,2398324445156013719577),(1160,9150621011627119288416),(1161,8633913992245169733770),(1162,292759816382890001),(1163,111063158104237),(1164,9150666047626010296409),(1165,1292568830941724704),(1166,3449209),(1167,2398328957001978265617),(1168,36574286156377732283760672),(1169,36574286196933771584536624),(1170,1094503917638443206),(1171,3383599),(1172,1085489020795371696),(1173,8966176068551893532811),(1174,36574286124867380446691360),(1175,13872496542763753201752),(1176,111230326070529735120338992),(1177,15839617219),(1178,238048629948448),(1179,702640713217318928),(1180,36574286196931022469922886),(1181,3481959),(1182,824256599686439062),(1183,100617260703894),(1184,74962256293719262832951494),(1185,1661885444017373222),(1186,1089973376486047912),(1187,3547423),(1188,1058448728514674830),(1189,11142297321521979711530),(1190,869295344739156113),(1191,828762948495417479),(1192,34156139369243293977493518),(1193,11806425149669892284448),(1194,1080949679992873053),(1195,1292559484488859662),(1196,1917121),(1197,8486430102296889712670),(1198,12483428368),(1199,86441406101644783734988825),(1200,747786512751789650465547075598),(1201,1008911880251637793),(1202,8965991420966902775942),(1203,932354531118497878),(1204,11437526296992653131814),(1205,36574175493949131160223792),(1206,1062978716488294539),(1207,226503757856800),(1208,10551974489564368805902),(1209,31435871654542306642878486),(1210,16175161576),(1211,8412728726838417309849),(1212,1121523864993988761),(1213,136905506832562),(1214,2398328948755641057294),(1215,2398292919958622093326),(1216,136129065361742300486356083748802127847430),(1217,1982657),(1218,9187253254711193231390),(1219,55314591967526261657600136),(1220,15705309280),(1221,134156727894211),(1222,3514703),(1223,707150362641645626),(1224,1026944424931295426),(1225,15100231758),(1226,716150961873731630),(1227,34154552733070276633559054),(1228,3383607),(1229,4464634531777360625696),(1230,279794095952431733781381193750),(1231,19647073926779507122053142),(1232,36573216146123571549315086),(1233,1292563883072208918),(1234,1876188),(1235,3449175),(1236,2810143),(1237,26599578080260235488083990),(1238,3383639),(1239,102264380407942),(1240,26296202859679909463449626),(1241,1292563332980850710),(1242,1597626),(1243,711652313672663073),(1244,133606032556210),(1245,9150593972441799458873),(1246,2089306092920087586909012038434833),(1247,16309330098),(1248,194068164771872),(1249,842260551895662682),(1250,1058448728581857446),(1251,1062978718233223343),(1252,136905506963634),(1253,1855549574715473976),(1254,1094504467595583658),(1255,2398292928205429145614),(1256,136905507012824),(1257,1022417731398590602),(1258,16174915760),(1259,1085494517078286505),(1260,1035947225669755014),(1261,101167352160422),(1262,26599578080260235488075790),(1263,1917114),(1264,869296444452053046),(1265,1044962120432017583),(1266,15503745190),(1267,13208413754460270542886),(1268,19647110820264355939139598),(1269,1026923531660058792),(1270,116560246309013),(1271,1008892084880662555),(1272,133606166798551),(1273,842269899086766219),(1274,8633913992795529773222),(1275,10551947454772330766350),(1276,869295345141883022),(1277,16711983288),(1278,842274297670213779),(1279,132505715417264),(1280,3481969),(1281,7626800096939443895885715120914528),(1282,15772237997),(1283,564558995411049376183882211500),(1284,6494024117452704669832),(1285,7084382987553988771984),(1286,133052987965608),(1287,1035927975893524519),(1288,188030850195478),(1289,1896143544348737592),(1290,6899798441129872670736),(1291,13872496542762679066649),(1292,455616342022563348727372857480),(1293,8634040080387332194393),(1294,226503757791264),(1295,2398292928205697581070),(1296,1116998270905163831),(1297,1085494518957400233),(1298,13872496542762075086873),(1299,13208332681418425950255),(1300,8006792252681929171110),(1301,129207784038539),(1302,927838287778627662),(1303,131955220938849),(1304,132506923581610),(1305,1058448728581857422),(1306,134156593750236),(1307,1080987066475610142),(1308,7084261359569871495198),(1309,2398328961401299927062),(1310,15839494325),(1311,11745468558),(1312,96218677321870),(1313,16175136817),(1314,1026942225639629000),(1315,1117024658647875663),(1316,1080959577744744497),(1317,1080943079768596527),(1318,134702188167317),(1319,1080969468987310097),(1320,3449191),(1321,886434587192676242981432901662),(1322,1080969473349509184),(1323,9150670557278187061448),(1324,864793395117564060),(1325,9187505493132019597506),(1326,1116998273120706712),(1327,1085496714558021774),(1328,13872496542762007986201),(1329,8670811988390934077609),(1330,9187577558973267247304),(1331,1121515067424448672),(1332,69520134534379144305860742),(1333,8486326530506415587462),(1334,16926990787607296603275286),(1335,8539496118570289373311757392994342),(1336,131947435778065),(1337,1094477526070509718),(1338,1094477526070542490),(1339,15839469781),(1340,1121528264047395029),(1341,8486186851289478258712),(1342,7822338328240803946633),(1343,3579082729848245190688),(1344,8892123369431062618246),(1345,8264843959342521901081),(1346,1058442681200779406),(1347,175933739245600),(1348,12986944727638752886809),(1349,1121530462063894697),(1350,136905573990569),(1351,12987052816778924843040),(1352,8929061902373466005673),(1353,1121528813870031001),(1354,8523269566496677159081),(1355,128653330178076),(1356,10551929440923711389721),(1357,1094498968359362743),(1358,16926990841650492131688462),(1359,133606502310101),(1360,1693488165703065688),(1361,9187505488733838868674),(1362,136905372786864),(1363,10551947470165694996502),(1364,1008912431886819375),(1365,1445722007819452472),(1366,9150593984536695742522),(1367,1099011914909311159),(1368,869290946692645017),(1369,68915671633582329186009230),(1370,133605830877365),(1371,1085468127255666827),(1372,299615645461891771489036132384),(1373,116009685147786),(1374,1950088878576943126),(1375,26599578080272879938953242),(1376,12483739702),(1377,4464634531777360429081),(1378,12987052816778924392473),(1379,1094492919300546707),(1380,10551893412126692425745),(1381,1585386372356341792),(1382,1058442681200550027),(1383,8744815162209313816770),(1384,123709823385689),(1385,1121529911972389045),(1386,8486331036855090659496),(1387,6899901992032109551670),(1388,10551929453568162258970),(1389,1121523315976364201),(1390,299615645461891771488432029721),(1391,9187505488733100589209),(1392,13208413754460270772294),(1393,289712427268365160154757873716),(1394,4543735173391625679787588941078664),(1395,128655075008566),(1396,2709856361877761168784204250508149211576606865),(1397,72846488039968136470396960),(1398,96718234826095207838384153),(1399,101167352135815),(1400,1121530462130938039),(1401,134156727500883),(1402,132506923147409),(1403,41210997066852412905024768521708699798),(1404,10551947485558790660121),(1405,1094475876803010707),(1406,1062978718233125003),(1407,58034896418080613427060769),(1408,26599578134303431016529945),(1409,1058448728715903115),(1410,7084387477404552478753),(1411,1121502421899804825),(1412,12618009843415447429145),(1413,7158129430352400441490),(1414,188570606698528),(1415,616566683747399422821327765698),(1416,10551929440373620023313),(1417,1080963975791370294),(1418,1080987068085690422),(1419,75264487744095128357609640),(1420,3579082729848245190685),(1421,133053122240658),(1422,73450729886136376067539078),(1423,16175169709),(1424,73450951463264434129584322),(1426,1085494518957662409),(1427,601707774764319385980985639051),(1428,1080977170870960158),(1429,132506990485703),(1430,463043377573595008880301309966),(1431,1094504467595583690),(1432,133605831139541),(1433,133605830860978),(1434,842260002139947146),(1435,8670811988390866796691),(1436,4929185139109147290962479818301587),(1437,842273746773524627),(1438,127008761258150),(1439,96723215973969593341706272),(1440,864793393640513569),(1441,1121529912375042229),(1442,132506990485673),(1443,123160135016604),(1444,1116992773347090489),(1445,1121523865061089449),(1446,133605830910133),(1447,1080950777289359377),(1448,544988887400325145),(1449,1094477526137757862),(1450,1094477526137757735),(1451,1121523315305275561),(1452,1121528814138753193),(1453,1085468127255675049),(1454,16175161449),(1455,1058448728716075162),(1456,55617266144289887205113992),(1457,1008889889078911009),(1458,1288114707726852110),(1459,10551785325185745502233),(1460,1121529911972421813),(1461,10551929453568162258958),(1462,8892389114799325806786),(1463,1117015867454570701),(1464,86441553801713007995387935),(1465,16174678189),(1466,1094477525197996179),(1467,1031429878388105249),(1468,534854176644378894203255701640),(1469,1094503917571096746),(1470,132506721837201),(1471,1445681871819456526),(1472,9003069579242119995586),(1473,8670902062582504743057),(1474,1121515067961434281),(1475,1441187618107940893),(1476,102816485294234),(1477,819754099772031030),(1478,792729753027223687),(1479,1044962120431952041),(1480,1094503917571219669),(1481,37222278560231238344995998789048336520),(1482,1085463729074946190),(1483,119311374639250),(1484,8486322025257252274310),(1485,1044962122311000233),(1486,1058470171071824010),(1487,1094498968694833299),(1488,1049465169229701263),(1489,869295894964723857),(1490,1040428282691272873),(1491,106114214731921),(1492,10551947455322220896270),(1493,968374537145409671),(1494,132506990420143),(1495,614076899472173896322188918918),(1496,79172421238863),(1497,571996609764109550677930729494),(1498,96218677297201),(1499,6899906535768877908119),(1500,873796744135131270),(1501,8966135548799832473746),(1502,1080987065535692879),(1503,1040432681274695830),(1504,7158124910807975280774),(1505,7896026205551489114135),(1506,864774697849143329),(1507,1441187618107924497),(1508,69823804979450584575099014),(1509,69520134529876093897367686),(1510,1040450824424702118),(1511,15369437304),(1512,279794095952418218034696757270),(1513,918831641232777354),(1514,127008760782983),(1515,8486511180284925698087),(1516,534854175943384603354314457224),(1517,136905372827849),(1518,1080977173152276544),(1519,1080987069697228864),(1520,927828394320977935),(1521,1085496717980844236),(1522,1080969470195392576),(1523,9150449851754151936057),(1524,12617969311018801094687),(1525,702640711069343775),(1526,1080987069696950302),(1527,1008923978100514902),(1528,160949132097932079029763121166),(1529,1121530463204548777),(1530,1085496717980573866),(1531,1117024664016584783),(1532,129207784300717),(1533,129207784399021),(1534,337600488174585537790860619405974157508802),(1535,864777996384026657),(1536,74962366929140560648749115),(1537,7600923336362504347663),(1538,864770299802632225),(1539,1121496924677357718),(1540,8412526042313250930856),(1541,711654509071835169),(1542,7084261378817700397089),(1543,133606032556246),(1544,96768768655499),(1545,810742502202261534),(1546,702645109115854879),(1547,864790096045736000),(1548,824256600088977543),(1549,1008908578696323130),(1550,571996609764109550677863374870),(1551,129207985881292),(1552,102816283992218),(1553,1116998273120755879),(1554,69823103782471361639809159),(1555,8523413693231168536710),(1556,1094503917571063974),(1557,8486466149785069477952),(1558,1094503917638443174),(1559,101716571013289),(1560,72846451146479989051293728),(1561,121510397894802),(1562,16376365229),(1563,74962293182703810289180872),(1564,569517707998579937309007175827),(1565,16174669997),(1566,833262149740863630),(1567,131956428456015),(1568,1117015860944183375),(1570,131955220553818),(1571,1116976276981891161),(1572,1121502421832769696),(1573,132506923630768),(1574,1916987),(1575,131956429406352),(1576,65289927079803932852248712),(1577,6862891406993494630427),(1578,4929207435329551261251970344173724),(1579,102264245985359),(1580,14429192282),(1581,1090003060883603553),(1582,62568405207193859814269073),(1583,8670987641421523443850),(1584,1058470170803527855),(1586,614091105937186065674885898396),(1587,1058448729185837225),(1588,1121502421899878560),(1589,123709286932626),(1590,1040455770549117063),(1591,96768768532615),(1593,7158165463547868733606),(1594,1013431425616298014),(1596,13577348635934797389872),(1597,111225640025577860217970735),(1598,132506923163793),(1599,16241639454),(1600,132506923532469),(1601,136905372786861),(1602,1053941280395296859),(1603,15704768542),(1604,132507057242142),(1605,1085497268139139241),(1606,864776896872398881),(1607,711647912471945246),(1608,12483543070),(1609,1094503917571219657),(1610,136905372475561),(1611,132506721837225),(1612,15369765020),(1613,9187573052624927580329),(1614,8523413671788208767118),(1615,1040455770481959054),(1616,8929061902373466046630),(1617,1441214007528063023),(1618,8892199937224012447774),(1619,1058472916629209118),(1620,128104850071694),(1621,70730536080009972552138919),(1622,1121522216330772632),(1623,7121262966551994310710),(1625,101167352160406),(1627,1008925627905581208),(1630,15772459214),(1632,75264635363083714307678358),(1633,1094475325906346131),(1634,7084252339176946802713),(1635,9150666051479267508390),(1637,9150404794861318774800),(1638,1099011914909589718),(1639,8707921672960638042284),(1640,73450951463264431780536494),(1641,136904768422069),(1642,4624869764775942602002249773301894),(1644,1116991675178483832),(1646,711654513434615946),(1647,8412584595155787833512),(1648,968375087236792473),(1649,1089984369185931377),(1650,1090003065044598898),(1651,124806650757288),(1652,8412557571359201657000),(1654,68915893003520062289993895),(1655,13872496542763753201720),(1656,123615100178952994481725446),(1658,1085463728873529489),(1660,8670811983992216232071),(1661,1094477526137757831),(1662,68915671629080378624761991),(1664,842274846419435550),(1665,101167351849095),(1666,932356187030143111),(1667,842270998598623371),(1668,828762948696760467),(1669,8670987630975357599883),(1671,1040432681274720431),(1672,69823878640316744065187990),(1673,69823804974949733793865862),(1674,132506654736553),(1676,1094501713648107550),(1677,1013416030842986649),(1678,1022418831984132266),(1679,1121521114201645228),(1680,1094498966815826101),(1681,616567892008974100318041473176),(1683,824254950418882710),(1684,1026919682631098536),(1685,14429143118),(1687,85765866643483),(1688,10552240204141474078734),(1692,1974501),(1693,136905507012792),(1694,7896044219949998620695),(1701,12322780866295170981919),(1702,100949106358957323512569887),(1703,11437373169657520111647),(1704,797233352721899662),(1707,1441214007527989280),(1709,1080949679992332315),(1712,8265069139324829949967),(1713,15033172027),(1715,16711983320),(1716,8855301948225745174700),(1719,1099011913835569335),(1720,14362820694),(1722,792729753027199111),(1724,1950111969327906841),(1725,1441218407722131481),(1726,14362239062),(1727,601697498894834647785387901073),(1728,8486466160789045043374),(1729,7896017208799139078230),(1730,1040432681274515591),(1731,74962256293718159898493070),(1736,932341891634380939),(1737,8523413693231168536719),(1738,932345739992227975),(1740,1121530462734844057),(1741,8892294512816187367510),(1742,129206509478058),(1743,1085496716705767594),(1744,1121520017038639257),(1745,8892366571509669814442),(1746,96768768655375),(1747,1121529912375124149),(1748,8892398121998244970690),(1750,1085496718316142761),(1751,8523413689380864647334),(1752,16175177914),(1753,1693488165703065656),(1755,16175046832),(1756,68917073743771113484451993),(1760,15237276345301798739990),(1761,1292586423731814425),(1762,1855518784295788569),(1766,136905372541104),(1768,864793395117514908),(1770,117658415185998),(1772,1121529913650503862),(1774,1121530462734917785),(1775,73450914551752541345202310),(1776,129206173704365),(1779,41210956514422278397079176358285213728),(1780,132506923180201),(1781,1094503917570941109),(1782,132506923622569),(1783,16175161517),(1784,16175161393),(1788,1085497264984948905),(1789,72846377841457033391915177),(1792,2914878323463230324753),(1794,36573216069575572493426702),(1796,238048629882912),(1799,68915671624575129729958038),(1800,8265105211560008229007),(1802,15705161806),(1803,14508844000472858901004305),(1804,1445673074652561422),(1805,75264229273503114548084790),(1806,188022327369750),(1807,282270278373146871828672757766),(1808,648567827518971919),(1810,1090003058870198351),(1811,1080992560543703119),(1812,108202661326189092844003375),(1814,26296534905579584641818650),(1815,9187573052623585460403),(1817,932341341542989959),(1821,1049431081818857606),(1823,1121523314097201318),(1825,1116946039942357079),(1828,3210026233041166532633),(1829,8597191663976556691608),(1830,75264635291046463315312792),(1832,132506721788049),(1833,788225053955334286),(1834,842269349196734606),(1836,10551893420373096783894),(1837,86441406191725022686732313),(1838,824254950418817166),(1839,824254950418858126),(1840,136903694655641),(1843,16241918016),(1844,1026923531458732200),(1845,133054732132430),(1846,1121529913046384852),(1848,1982698),(1855,1445717610041507888),(1857,9187573042176144588972),(1864,1117023007769755754),(1868,289712426013869455805281026054),(1869,1062978718568767627),(1870,125356876300427),(1874,455617246982524230922429259790),(1875,16242032718),(1879,16108044400),(1880,131957099601999),(1884,15704752156),(1885,1916995)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083950 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32c2a48c1f0a8d 0x81c6008505189a 0x4c1c581948197 0x79e3248890832b) (w 0x1e2a065c1950195 0x303460a876703a6 0x81e0b28b66832b 0x14163ce8ba90f81)) (q (w 0x29ca591c9650e85 0x84a5b3c24b0256 0x13645394c0182f6 0x389a606cd6f0482) (w 0x306c42c4c158c92 0x8f471f4c1b9092 0x10341248596983f 0x78437c8aec9887))) (q (q (w 0x218c456882f0eee 0x5f460046f99146 0x347c120834a9803 0xea40064c4d8616) (w 0x1e1407e8e5898c7 0x1a02638c83d0fa2 0x9fc1074681982a 0x114422589c6982b)) (q (w 0x29be1ac8a6e98ef 0x35ba658cbe10551 0x20f265ac4a9096a 0x348a65cc8f3045e) (w 0x12a425a8b69151a 0x1c141ab8d78896b 0x1384284855d0ede 0x213c3ca81db0a5e)))) (q (q (q (w 0x32fe1e583029977 0x212442983750605 0x15a21bac0cb109e 0x12a424684af1872) (w 0x2d1c62a83750a96 0x21bac9df0a9a 0x11bc088874918fa 0xf1c36487010aba)) (q (w 0x44642782fb057a 0x15543dc81cf0606 0x2124297884306b2 0x213c42e882713be) (w 0xdd22b4c0cb0a9a 0xef21bac569076e 0x1a64532832b1bde 0x210c30a8b471976))) (q (q (w 0x18e42d583028ad3 0x15a42a485471546 0x1854427882710a6 0x32fc42745699bb2) (w 0x15344ef83750ad2 0x23221bac0cb1092 0x268c72c44ff89fe 0x268e33d86c48ad3)) (q (w 0x1c0c61cc0fd0e71 0x4143334cbb8eee 0x69436b8081010e 0x59427884f51752) (w 0x23843e788d91216 0xf1c32486c10ff2 0x114439a8aeb057a 0x260236bc359088a))))) (q (q (q (q (w 0x2ea42348109020a 0x594360890b034a 0x23843e788d90786 0x152c24b86490ff2) (w 0xd6475d85550dae 0x106c038849f152e 0x125e70a854d0aaa 0xc5c23782e30ea9)) (q (w 0x1b14390891d093a 0x13d427883c70da6 0x17bc57582bd0b32 0x220422284510e6a) (w 0x30444b24317918e 0x420682e3093b 0x11bc62384df0eaa 0xcf42ae822d01ee))) (q (q (w 0x1b244cc870112d2 0x234c1ac88c50d82 0x12bc1e1830705f2 0xc5c2a584a9091a) (w 0x234c43388c506b2 0x155420d8e15092e 0x15341ba85f90a5e 0x38543408c3e85c7)) (q (w 0xffc171854d062f 0x1eac0ed887085c7 0x2d1c3f444978c92 0xb8c2b98b3109fe) (w 0xb8e2a683170a9a 0x29ba18bc54d18a9 0x15a2278c6c50b36 0x75c3a044f581fa)))) (q (q (q (w 0x8bc53744ff8f16 0x235c48886c50ad3 0x31041ac846d12a6 0xaf448d85048d03) (w 0xa044a482b500ee 0x8b438889688a0b 0x295c456859b0a0a 0x1fec246856705f2)) (q (w 0x32ec0008c770a96 0x1a5c41788a90f82 0x228c45088b10f3a 0x141664c8555168e) (w 0x137a36bcc9918c9 0x8b407b89490d9e 0x1b044cc8969067a 0xbe45fb83590786))) (q (q (w 0x152c254848d095e 0x1e12367cb4718ee 0x236c3e889191872 0x434088cf0f5a) (w 0x2c542aa86cf006a 0xc5c1ba85050dae 0x106a282c54d05c6 0x14162a685050aaa)) (q (w 0x21a443186d717c9 0x153417183170a0a 0x20d40e787b685c7 0xdd41d682e2862f) (w 0x1416517898885c7 0xb8e1ba83a305c5 0xb7e17282df1075 0x152c22584510b8d)))))) (q (q (q (q (q (w 0x97c08046819662 0x1b3e5178bbc8203 0x34ea25ac4af0969 0x272409985ad1916) (w 0x1b3a36bc7d90ae6 0x35a413286f9018a 0x169c5468d3b09c2 0x1b3e10080350c2a)) (q (w 0x1b3a151cce70545 0x13443048573183e 0x20ec36b8a8d0996 0x195c1d383ab08a6) (w 0x185429784b50a96 0x114e2a68c990aaa 0x398425aca8d1139 0x155464c84530a12))) (q (q (w 0xb8c30a83750a9a 0x1b3e265897a88a7 0x172c41d8395151a 0x195c1d383ab0896) (w 0x15542a686150a96 0x12bc5b484b48daf 0x15e42aa86d70952 0x18541ba84530a06)) (q (w 0xeb41ba83a305c6 0x195455742e386ea 0xcac41d43758ae6 0x86a229c2d11a1e) (w 0x20ec3778389158e 0x168c2298001074e 0x1cd43f485ef16ce 0x15542a68cb50616)))) (q (q (q (w 0x1a244a0445388a2 0x91c5938a7309ba 0x195460644b58aaa 0xc2c57b46d78dde) (w 0x1bbc09281828ddf 0x12d41d386d71646 0x32642aa8b670282 0x114c1ba854d168e)) (q (w 0x153464c8b470a96 0xeb417189df196a 0x214c52b414193be 0x5045a38c550606) (w 0x32c2a6884f1092 0x338430384de86eb 0xd4c1af876f0242 0x4445fe8b2b0262))) (q (q (w 0x214c171852f0ba6 0x1ee40e7885d1092 0x32c2a6884f0aaa 0xdd42a485470606) (w 0x2124421854d109e 0x4460a080cb10a6 0x2c721bac35f0ce5 0x20ec3448a73047e)) (q (w 0x31dc2e583a7050a 0x31542a584510896 0xeac65a8c990d02 0xeb42aa854d05c6) (w 0x2eb2088c1410222 0xd442483030ba6 0x153442783bf01de 0x444426864910ae))))) (q (q (q (q (w 0x137a0a0c0cb05c6 0xe8c0a043038a3e 0x2d0c33b41118222 0xeec2a38aa31516) (w 0x50642986150a92 0x31f457a8d1f0db1 0x315434085d3028a 0xb8c08881410a9a)) (q (w 0x2b4c1de41458196 0x299452284cb140a 0x31542378749028a 0x5042a6884f168e) (w 0x32c429884913be 0x506088861505c6 0x347c34c84cf0699 0x59c1858d6f0756))) (q (q (w 0x25b42b941458c2a 0x2a5416987e30d12 0xed401a86771982 0x213c228885b0762) (w 0xf2c57882c11546 0x514429814106d6 0x32c17181110c2a 0xf8432a86088197)) (q (w 0x13fa065c0cb07c6 0x494107411197d6 0xd320a0c3511756 0x383c67481458656) (w 0x8e4617834e82cf 0x9c15d42c182ce 0x84618483490422 0x262a171cab30069)))) (q (q (q (w 0x2af438a445187c6 0x18cc5e187b688a7 0x186412f858c896b 0x16ac14c86390c7e) (w 0x13fe6b38dcd17b6 0x13222a4c6171519 0x105c02146339352 0x264452d84fe8087)) (q (w 0x14fc2a186010af2 0x264227fc61508a2 0x14046b386390b56 0x13fe30a845109fe) (w 0x215a31cc8070de9 0x94233bc84d0c92 0x158c31e42518052 0xad45d082b68d03))) (q (q (w 0x6945538c528daf 0x1bbe03d81a88db3 0x2ea2033c067033d 0x38645e3419f921a) (w 0x255c0d4471182c6 0x2c097407980f2 0x268c09d47218006 0x12c333473592a6)) (q (w 0xaac15480c90036 0x242c4938e59034e 0x19c429c42ab8112 0xbec47e45398d96) (w 0x1f660c08b028ccf 0x115a3f1c3ad06d1 0x11cc57147fb8326 0x15742ce84a10642))))))) (q (q (q (q (q (q (w 0x2474380862f0c5a 0x254c39a86c50d92 0x2c7c1de447386be 0x78400087868943) (w 0x184c35883008b3b 0x184e3658d568603 0x15ba358c1fb1b71 0xb1433347359b5a)) (q (w 0xda2333ce71057a 0x169c4ba4807874e 0x230414f878690af 0x1e1e46e85530002) (w 0x8e41a58211069d 0xe9c0a342118502 0x25fc0db87d291b3 0x252443a807701ee))) (q (q (w 0x298c11c82bd05a6 0xa0447582c111b2 0x21d40e587d29233 0xb4c4a4809d0ec2) (w 0x8e4617821105aa 0xeac46c891914c6 0xda473888990502 0x157c5c289908423)) (q (w 0x16762ce88dc90eb 0x1f4c0e087e30f5d 0x1676108859d0aa2 0xeb41e2819f0f5d) (w 0x199c45787d30112 0x153c2a888d106d2 0x67e2ce82111046 0x1312108c2451291)))) (q (q (q (w 0xa6c062459d935a 0xc2406c839a8537 0x28fc520800c8fc7 0x18440ba48d984fe) (w 0xd3248cc4c502eb 0x3bc434491b86de 0x255e1b1834c81df 0xb8a4c0c6330355)) (q (w 0x235a171c0770112 0x262e1fc83fb0b2a 0x268e2d68bf30be9 0xbfc0b1c1631361) (w 0x19f61fc867c85ff 0x1fa24d4c1bb0ac9 0xfac1f8881f0b46 0x207e6fd89748fd3))) (q (q (w 0x43a52bcded0add 0x18f2087c17302ca 0xa6a311c6230656 0x98c2f9429b852a) (w 0x109466c8a658bde 0x2a5e2258440952b 0x2a8e006800719a9 0x10940994a5f94be)) (q (w 0x2a341488d28954f 0x34a2563c63d0656 0x1312569c37f06ee 0x18e611781030c72) (w 0x2bae3b881031051 0x1892578cb4917cd 0x71c72d46258a86 0x128651e84a095ef))))) (q (q (q (q (w 0x2132581c3c310d1 0x243a477c8ef0db2 0x21a441a877d13de 0x2c0c1e1826e962b) (w 0x339c1d586429607 0xc2c3214b238656 0x2cae30a860b0a06 0x2d0e07e81c7133d)) (q (w 0x2d9e70a8b2b1d4d 0x1a644e882671645 0x2caa591cb670ade 0x2c8c70a8ea70ad6) (w 0x243e0e3890e9647 0x2cae1b7823918e5 0x18025b3c1ff07a1 0x153c590853f0ca2))) (q (q (w 0x1a82590c56b0a9a 0x1dda5c2c991007a 0x26443ce8ae915f2 0x229c43d855f0a8a) (w 0x1f042a6889f1142 0x1e725d0c5510a9e 0xe8c1d68863170e 0x88413386a0970f)) (q (w 0x2e843bb85b504d2 0x153444f88a115f2 0x15842af85510f82 0x153c2a2879d0a7e) (w 0x2a5c32b85ca9743 0xb144088acd0502 0x2e1c15e83a310c6 0x2e8448586c11c2a)))) (q (q (q (w 0x22844568645115e 0x16042a785510f82 0x22bc5908e149023 0x21ec40888a90c8a) (w 0x153c321854f1142 0x1ddc026882e9023 0x229c07b80ff021a 0xe8c34b8862809b)) (q (w 0x18bc31486111ade 0x13426389ad0e4e 0x107c20c86430756 0x22c42a887c1083a) (w 0x227c24288af08fe 0x10762a788a10a9a 0x241c0d582a50b0d 0x248c3978727128e))) (q (q (w 0x15ac454859b125e 0x35bc54d86110ace 0x251c57c8106883f 0x1844530872f0c53) (w 0x22c43bb882f06b6 0x218c0e38e489247 0x248c30683a305f2 0x3854294841f105e)) (q (w 0x1ddc27780ff0c86 0x11f422284490d62 0x121424088af083a 0x229443d855b08fe) (w 0x227c45088a710f2 0x153445885510f82 0x25ba05ac0b50a9e 0x26b41d18863038e)))))) (q (q (q (q (q (w 0x1076277835b17d2 0x218c4d686971395 0x138430883a317d2 0x7ec35885651702) (w 0x21ec417841d0eee 0x15443e0889f114e 0x3854321854d1162 0x10ec2e5441d8a9e)) (q (w 0x1c8c3f682571412 0x52c0a6861d16a6 0x1c942b28b810bb2 0x229c43d81fb0d62) (w 0x52e18583ab0a9e 0x13bc26286290de9 0x13420e814b0eee 0x385432288af0756))) (q (q (w 0x1f0444f88a10c86 0x153c2a688b10aa2 0x13bc07f84c48297 0x204405a814a829b) (w 0x13205ac54f115a 0x190c32288af0756 0x227c262814b9142 0x153c2a685510f82)) (q (w 0x2e1c1668862883b 0x1b2c321841f8746 0x153c2a887c10dea 0x10762a78751083a) (w 0x69448586c1170d 0x6ec44f814b8296 0x7cc3ce81650a9a 0xb342a887c11142)))) (q (q (q (w 0x190c2a781fd10c6 0x1d4420e84e10aca 0x5940a5441d8a9e 0x227c45085450f3a) (w 0x153c2a685510f82 0x10ee2a2879c8297 0x153c32182cd0295 0x52c1d188628297)) (q (w 0x52e2a786430ea2 0x10740a581bf0875 0x153c3a885510f82 0x10762a786428297) (w 0x69448586c1083d 0x6fc0b283ab009a 0x22bc20e83ad0f3a 0x22b43bb814b090a))) (q (q (w 0x15443e0889f1142 0x153c05a87510a9a 0x15ac49788a8809b 0x52e6b78a9b0c22) (w 0xd6c30682f91361 0x22bc0a5882f1246 0x11fc2428e15123a 0x59457c8b010d16)) (q (w 0x22c427781371142 0x71432181070c86 0x22b405a8751009a 0x15342a887c1113e) (w 0x8f4006404d8a9e 0x1646858a3f0b4a 0x153c2b58b7b173a 0x364c64e40b58502))))) (q (q (q (q (w 0x9e47294107998e 0x7161728b668297 0x296a20ec1c71531 0x18544e8841f9702) (w 0x153c453887b1c2a 0x153c4508e6b009a 0x11260e389348877 0x385430a841f0d31)) (q (w 0x1342a788a710f6 0x18f223ec54f1d4e 0x153c591441f883e 0x10ec026847d0c6e) (w 0xc2c68482f48877 0x6ac260845a88fb 0xc943064481931a 0x1bba260c333090b))) (q (q (w 0x7f439f876501fe 0x1f0a314c1bb03fe 0x1c8e45a86978aa2 0x1c8a392c39d1ae1) (w 0x1e7c3bc81d5037a 0xb941e883a106f2 0x35c41cf87250d2a 0x70439147258376)) (q (w 0x1c8e392886503b6 0x1c8c3cf83ad1ae1 0x1e7c1d08d708e47 0x78c43281d90e4b) (w 0x204639188b50ea6 0x15443e181bf0e49 0x1c9640887230ea6 0x1c9443281cb0d2d)))) (q (q (q (w 0x72e39187531022 0x1a5e01c811d130d 0x17a2171c2e312f9 0x3d22f4c68b1216) (w 0xcac66944b7896e 0x1c96000851a8e47 0x1172408c3a71ae1 0x7f4000489f9bb2)) (q (w 0x254c0448b7e914b 0x15445f748a7858a 0x12d423949238aae 0x22d4000878f0ef2) (w 0x204c461887d116e 0xeb43cf44738396 0x13404488b31752 0x254c360890b08e6))) (q (q (w 0x248c3e183a310ca 0x227c2f285f90396 0xbc2239c8131ae2 0x15441c883d105be) (w 0x1de400088a50742 0x11cc1a986ab06b6 0x230c2f288b91062 0x11742b585a5113e)) (q (w 0x23c45d242df9ae2 0xa7434a82f1847a 0x169416f8281139a 0xb7e6b8845d0ad6) (w 0x28041168bb518f1 0xf0c36286c714de 0x230c43286ab0b36 0x17242e885030746)))))))) (q (q (q (q (q (q (q (w 0x35c441881cb0502 0x22d21c8c2df1176 0x1794238847b009a 0xe461c8845c809b) (w 0x94615b82510569 0x132239c2950d29 0x11cc61782631a76 0xa044088d830ea6)) (q (w 0x35c416f83910ae6 0x230c27883c2809b 0xe8c41b88650d56 0x22ec2f288310396) (w 0x94415a8259045a 0xe442b98281009a 0x2d0a026c2df1ae2 0xe8c4324391858a))) (q (q (w 0x10ec00087790722 0x20c46b887c30112 0x8bc49188130bca 0x35c21c8c8131062) (w 0x2b7c34c44738746 0x20462a8800089e3 0x72c43282c5139d 0x11cc4098831045e)) (q (w 0xb7c2a043918722 0x230216fc3911176 0x3682026c2df009a 0x398431e8621170a) (w 0x35f402642df83f6 0xe461408a30809b 0x1902310c5a11321 0x1664490481395be)))) (q (q (q (w 0x20c62f985ef057a 0x1b1244fca570ae1 0x174c22e48a59426 0x117651a845c916f) (w 0x366c6db804d117e 0x13445f8d71074e 0x17c445283c291e3 0x185432988c30d56)) (q (w 0xe9c6cd88f10c22 0x13445f81cb1ae2 0x229623988650a82 0x20c2478c6531061) (w 0x230c35588b70396 0x13445f86110c2a 0x150623988650a82 0x1de2355c9a31185))) (q (q (w 0x1de645a800116a2 0x195c3bc8b450da9 0x117445c887f0a5e 0x11cc432804d117e) (w 0x150402688bf0d56 0x35c41d388a50d2a 0x36a2026cd710756 0x97c25385f113fe)) (q (w 0x16b469d89d10c1a 0x2dac648445d8c2a 0x219a239c6b90cde 0x15ac5ce45418786) (w 0x31cc1cf8a068d57 0x2aec2b98a9a8dab 0x9fc1408b53048e 0x20c660588668ef3))))) (q (q (q (q (w 0x1dac26380650f89 0x21741ac88428ed7 0x1e84326879490ff 0x15064188540914b) (w 0x22de43b81c10f61 0x2162490c39d1075 0x21a2491c8cf02e6 0xb14153437386e6)) (q (w 0x261e16b8ba492fb 0x1b524e5cced1821 0x4c66f82210472 0x340c3ac89cb002a) (w 0x66c169836713f2 0x23021cec39d073e 0x11b445784e90aa6 0x126424546d59202))) (q (q (w 0x173a245c4c70992 0x157224cc43d0506 0x13c03948af8daa 0xbea4e5c0c3018a) (w 0x25d442c49f99bd2 0x284e2368ea6940f 0x252251ac35717e1 0x295e14082b704ae)) (q (w 0xd4c1ac82df1201 0x23f42af8ce30786 0x23ac44c89910e66 0x242c360854f1ce2) (w 0x7040cf883f0fce 0x154463f85450f5e 0xb7e2a688c111a2 0xf0c16f83570db5)))) (q (q (q (w 0x20fc3f3890b0d82 0x31fc468819f0382 0x1ebc2a688c10aa2 0xe8c73342df8a8a) (w 0xb7e1b482df1203 0xeb46ab81c10f5d 0x31fc1b4890b0d82 0x29be4c18e670aa2)) (q (w 0x70454cc3ad0f5d 0x20fc08683690352 0x23044c18e67033e 0x153c75380890a9a) (w 0x206a57cc55118fe 0x23f42e98c8113f2 0xeac4758af914de 0xb7e1b48e7105be))) (q (q (w 0xaf45d2856f0215 0x70452b807712fe 0xeb41d387af0df6 0x43416f88230502) (w 0x260c733819f107e 0x153463f88c10756 0x39c41b4854f0aa2 0x194c32086d48217)) (q (w 0x172447e855d1596 0x242c2b78c4b0dfa 0x2ea46178ba504ba 0xeac3d7883b0a6a) (w 0x234447582b5075a 0x39c4140810b11ba 0x316a0cfc1a106d2 0x23740a382d705aa)))))) (q (q (q (q (q (w 0xda40cf83ab0216 0xe9c08588dd039e 0xeac551419f86d2 0x67c03b8a57100e) (w 0xda4738889911d6 0x15bc4c38e24833f 0x2740548ea718be 0xa0408588dd14ae)) (q (w 0x283216fc3691ce2 0xe9c1b486d58756 0x67c3e982df0df7 0x155c509419f86d2) (w 0xb7e3e9810b11ba 0xda41d589f9028d 0xb7c47e47af9ce2 0x1e1a16fc8070f5e))) (q (q (w 0xb7c0e788d1033e 0x11b4753810b11ba 0x67e08588dd11fa 0x67c7388c810f5d) (w 0x208a0cfc3691202 0x260c73386671706 0x11ec23687611d4e 0x39c41b482fb11fa)) (q (w 0xb7e15e810b11ba 0x51c2e48ba50add 0xa041d383ab0cae 0x5863c381608ccf) (w 0x1e1e3648701115d 0x23f423681611d4d 0x42c46e88d105f6 0xda4738819f0cce)))) (q (q (q (w 0x13de27b892c82c3 0x34a2333c90106d1 0x23ac1b483a713f2 0x227c67347af9ce2) (w 0xda43d78a31074e 0x1ebe1b483ab1ce2 0x19023e9c3ab06d1 0x237432a8a7f09c2)) (q (w 0xb7c0cf852f0216 0x1f4c17782631ad2 0x58433383bf0f5e 0xbbc3c383c485df) (w 0x42c46e87af11fa 0x199c16f819f0a5e 0x1e1c16b88fc85df 0xeac1d383c5028e))) (q (q (w 0x14bc08588dd06d2 0x199c0b082df033e 0x188c506464185de 0x1d8404d8e5505aa) (w 0x584236847b1d4e 0x1384320836905de 0x237433382df14fe 0x5860cf852f0216)) (q (w 0x23f41c885d302e1 0xbbc738836902c2 0xe9c50641618c82 0x5c61b482d705a2) (w 0xe8c73381db1531 0xda408588dd02c2 0x5861d687a08217 0xeb4605419f83b6))))) (q (q (q (q (w 0x19140cf88c50aa2 0xda448083690216 0x2e942b78c5e833f 0xa0416a809b011e) (w 0x117c62f42df94ae 0x2e942b785cf1456 0xeac5068a570502 0xbbe1b48e71074e)) (q (w 0x174432988131261 0x232c22683918b92 0xa0444188c90ade 0x199e2a980648c83) (w 0x31fc4bf80f7177e 0x190452b80770152 0x399c1e286c71402 0x5c4131819f0746))) (q (q (w 0x283461782ef057a 0x191414083a70756 0x19061b48e710216 0x19043b0c4711d4d) (w 0x1d541778171119e 0xe9c1d58a0d05be 0xda4738810b0c8a 0xbbe37d836882e3)) (q (w 0x312c3aa82cd119d 0xbbc12e8e6705be 0x191415e82b50746 0xda473882810216) (w 0x1f1405484408c83 0x2d0c22685cf1456 0x2e9411688330ade 0x42c32282b514c6)))) (q (q (q (w 0x19040b886db0502 0x2a61b48e7114ae 0x28d40ae8b371065 0x29c63f87f5034e) (w 0xa8475389950142 0x77452b80770c82 0xda473882df0eaa 0x5c436d810b0c8a)) (q (w 0x1d5436084711216 0x233c1b48e7105be 0x42c32280a905ae 0xb7c3aa81dd078a) (w 0xda4738810b0c8a 0xbbc32081710db6 0x1ed2054c3691202 0x199c54e4171838e))) (q (q (w 0x264c46241dd9066 0x2cc22c81dd17fe 0x260c03b80a918fe 0x23120eec10b0c8a) (w 0xb7e2a88811178a 0x40c320c5551165 0x42c32288330db6 0x1b044cc833d1022)) (q (w 0xb1441982df078e 0x77401a89831cce 0x97c1338c4b119e 0x191473880a905de) (w 0xc4c002800b0216 0xc4e17c83530646 0x24c05287610ea9 0x2ec2049c10b0c8a))))))) (q (q (q (q (q (q (w 0x24c5d7809f011a 0x42c32289831106 0x199e62588ce8127 0xdbc12f82670126) (w 0x42c3228e7105de 0x24e18983690612 0x8dc139828d18f5 0x12c332869f0d46)) (q (w 0x242c49381a70552 0x1b0438f80fb01f2 0x254c4cb853913d2 0x234c62588cf058a) (w 0x94c1b7825f04ce 0xd4c3f988810b7a 0xbbc07cc1c7066e 0x19141c58e710db6))) (q (q (w 0x1dc05480350216 0xd141b489831cce 0x24e0498c7f0626 0xc4c049836d0da9) (w 0x233a049c3690646 0x1642e585d31d4a 0xeb46058d030fea 0xd408586451ce2)) (q (w 0x260c73380770152 0x31fc04983690612 0xa14681820e81f7 0x3ec139c3091106) (w 0x39c408586450126 0x174c53840fb86d2 0x23402c87550b96 0x191473887f5013e)))) (q (q (q (w 0x9cc07d8d030216 0x191473883690612 0x5c2046c0930216 0x23458d409f86ae) (w 0x55c05b815481f7 0x234c1ac81dc816f 0x2cc6ce80b715be 0x2c06d80d50156)) (q (w 0x27c36d80fb000a 0x220c4648e7118fe 0x260c73380770152 0x234419809305f2) (w 0x1902049c10b0c8a 0x399c40886db1c92 0xb7c046883305f2 0x42c32280a91306))) (q (q (w 0x2361b483950126 0xda4049c3ad1061 0x2ae4c1810b0c8a 0x2cb207dc467086d) (w 0x1b0448581a702ba 0xb1405581719aae 0x1dc054803506d2 0x31fc04689831cce)) (q (w 0x39c44fc82ee8157 0x191405588cf03bb 0xb140b840ab8216 0x2a440880aa82e3) (w 0xa360e9816084e7 0x270c50a80a50ec1 0x77446782c5165a 0x2ac13986db051a))))) (q (q (q (q (w 0x1dc4c18e67011a 0xd4085864506d2 0x6840b6408d8152 0x2312052c10b0c8a) (w 0x233c23680ab8aa2 0xbbc73880a513f2 0x28c2052c10b0c8a 0xaf416288cf0e6a)) (q (w 0x7764fc8e7082db 0x9ce1b683630639 0x1b042ff89ad1611 0x25ca146caed133a) (w 0x3f44ce42a98b36 0x2ffc2a288c485bf 0x3ec6a543139062 0x16540ee83f9119e))) (q (q (w 0x1b74117804b1196 0xaac4e78a1f034e 0x220473885bd0112 0x31fc05480350fe6) (w 0xbbc12b82631066 0xf1436086df1216 0x19141b483ad1816 0x399c15e80a50216)) (q (w 0x25e4032404b9306 0x17f42e883411262 0x9b451885c90db6 0x252c2b78b430b16) (w 0x2a401a8581045e 0x98c12f883318fe 0x241c4cc892705de 0xf143638a010d82)))) (q (q (q (w 0x19141b483ad1816 0x399c15e80a50216 0x234a07dce711306 0x1c3436d83590e52) (w 0x132427085ff1c92 0x259c204810d0ed6 0x31fc1fc80fb1196 0x26b44cc82ef1066)) (q (w 0xeb460583c50d82 0x294085864506d2 0x3a9c4c18e67057a 0x28c41c840fb8096) (w 0x2d0c13686db1b3a 0x15bc465822f1296 0x12c75380fb0b2a 0x1b0436389271402))) (q (q (w 0x97c1318257078a 0xaf41d682ef1816 0x220c4648e7106d2 0x29463f80a9006a) (w 0x191441989831cce 0x1a9c714404b8216 0x207dc22f0112 0x2a400041dd8a9e)) (q (w 0x16642cd86668557 0x22cc032828c8683 0x11b40008d2b0db6 0x399c63f80a9006a) (w 0x2945ff855b1066 0xa3608586451306 0x7ec061803b05dd 0x11c451a87550db6)))))) (q (q (q (q (q (w 0x31fc046843b0112 0xb142f2804b014a 0x2a401a89831cce 0x191414688c51066) (w 0x39c4474819f0216 0x12e025810b0c8a 0x1c920cfc3ab0639 0x143c28a85090a2e)) (q (w 0x2fec40d428d8152 0x7ec6d088750723 0x17ac23885d10eaa 0x23241628e090e3e) (w 0x2d641c844099106 0x36821c8c2330ba6 0x27aa189c1bb0626 0x10240b8856f16ae))) (q (q (w 0x18fc2cc82331192 0x39c42a78ea70112 0xc4c054803506d2 0x12c1b8828d0556) (w 0x29463f89831cce 0xe42189c10b0c8a 0xc4c467859f0ade 0xda41b8828d0c7e)) (q (w 0x42c32288c91ce2 0x302c4bf428d8096 0xa141d6808902da 0x153c3fa8a0d1d4e) (w 0x46c283a701ee 0x23242b782ed13fa 0x29463f80a9006a 0xeac13989831cce)))) (q (q (q (w 0x42c322804b06d2 0x153c5f1416d9ce2 0x39c40b682ab0c4a 0x10c46a6416d851a) (w 0x1c5c13686df0b9e 0x22cc2e88c7b12a2 0x153c2a680890262 0xaae467859b0876)) (q (w 0x15342a78d850821 0xfc415588cb1282 0x31fc05480350f22 0x234c4c18e67014a) (w 0x12c1b483ab04e6 0x2324441828d02da 0xc4e738810b0c8a 0x9cc6c28d1305dd))) (q (q (w 0x9ce08586450096 0x153413982ab1195 0x234c0528c7f0a9e 0x399c0b683690756) (w 0xa3405480351306 0xfac738810b0c8a 0x9ce05480010626 0x3dc044809312fd)) (q (w 0x15bc17680010876 0x5b446782c504e6 0x42c32288c90756 0x29463f80a9006a) (w 0xda402589831cce 0x22cc2368c588127 0x1914044897f01fe 0x24c36d81c70216))))) (q (q (q (q (w 0x399c16280a518fe 0x5b605480351306 0x3e41328ae51c41 0x15bc0b38d1104be) (w 0x172c3e4854f0bb6 0x23241c58285087a 0x2a401a810b0c8a 0x1b6c1b4804b011a)) (q (w 0x399c0528c7f0126 0x1fd207cce711306 0x344459d8265184a 0x59e464821f0482) (w 0xd3c184823f0fe9 0x383a139c36f1236 0x23241398ce9180e 0x34441958e0e84e7))) (q (q (w 0x234c56e88cb02ce 0xeac0e388c904e6 0x34ac46288b309d6 0x23408586450a9e) (w 0x24c36d83690096 0x260c73380a518fe 0x3a9c07c80a9006a 0x184c37a404b82da)) (q (w 0x111c23b813f098a 0x270427580f71512 0xb143f98881118e 0x19140e3854f118a) (w 0x22cc4bf808500fe 0x3a9c0258d2b01ee 0x42c32282c502da 0x1b6c0e380a9006a)))) (q (q (q (w 0x399c0528c7f0126 0x27e40cf404b9306 0x12c4678369074e 0x12e738810b0c8a) (w 0x1fe086863316d5 0x32c2042c30b0095 0x7243c0408d9206 0xdca049c7cd11ae)) (q (w 0x1df43e380a5838e 0xa7c3c040a98cc2 0x232c3e688bb11ae 0x258c0be806681f3) (w 0x2352033c1bb0836 0x1e43ad410b96ee 0x154c097413f8f9a 0x1a406041678002))) (q (q (w 0x27ec1b88cac80d3 0x9ce14085c882db 0xa2a146c5530195 0x304415a8c731266) (w 0xa2e169823906ce 0xaae60483c9080d 0xedc1d8828b1932 0x31ca145c3a3076a)) (q (w 0x8e41b38a9108a2 0x194c1d882ab05a6 0xa2c1d1857d076a 0xaae2aa8dd48517) (w 0x101a176c32512ad 0xbbe313836b179e 0xc2612b81011941 0xa2c01a885b04e1))))))))) (q (q (q (q (q (q (q (q (w 0xa2c554803484e3 0xbf61b782fc8517 0xc4e4168d0719b9 0x1ec01a8e550e8d) (w 0x34a21b4c0770112 0x131a1b9c2590656 0x102627583918206 0x27d221bc4d513b1)) (q (w 0x385a233cc090472 0xb1c3a487b91a7a 0x21242f2805c858f 0x1fb202ec2710a9e) (w 0x17417082e70762 0xa2a02ec2710a9e 0x1761d1805d0876 0xa2e018802f14e5))) (q (q (w 0x1f8a014c02908a9 0x13bc4cd44558522 0x135627784c688ef 0xdcc287cce71371) (w 0x9641858a750522 0xf8454d45398656 0x1dc22adc20f0426 0x1b041e1887714c2)) (q (w 0x15be345890b123a 0xc2c1a6853906a1 0x5d60ba814c8a73 0x34522cfc5ad192d) (w 0x2240b845fd85ae 0x184e042834a8bff 0x17de16285f711ed 0x189611f836f0c25)))) (q (q (q (w 0x189e45e8a1b0989 0x23343e781650349 0x242c4d686270aaa 0x1eac0e983c30d82) (w 0xd4c1b68783075a 0xbf412088fb16a6 0x14e407b82910efe 0x11fc4388e710732)) (q (w 0x190626c81768c67 0x15cc3a1800b0a72 0xe641d386331ce2 0x197c29b80e88c67) (w 0x1a7434d86850d5a 0x8dc36184f309f2 0x2cb41e3899b0032 0x1eac2fb81d30d4a))) (q (q (w 0x23343c183ad0ca6 0xd4c1b6825f04ce 0xbf412088fb16a6 0x2a6c30885730b02) (w 0x39c443886331ade 0x223c3fc88e1066e 0x1d0c023826d006a 0xa443bf82530732)) (q (w 0x1caa074c3a3074e 0x6943e78181024e 0x1f8c1e186c11216 0x1e0c53981d301ee) (w 0x5741a9836d04b2 0x2a6a17ece7114ea 0x1f8c279c5730c82 0xbf45a9834d0482))))) (q (q (q (q (w 0xeb4438877f0f56 0x39c407483a30756 0xeac3bf40e9874e 0xe9c7388b530472) (w 0x5f459342fd81d2 0x34720bece710302 0x5ec0bf85730626 0x1dfa06fce7101be)) (q (w 0x91461e82b3052a 0x5f406f872b0052 0x238c738839905fa 0x189a06fc0e9074e) (w 0x18444d68d6f08fe 0x286c1e1899b0d82 0x21c447d8783038e 0xdbc1b687cf0282))) (q (q (w 0x48c1a9837306ce 0x9d413f87790efe 0x37c29c8a7501ee 0x22444718e7101d2) (w 0x115414440df874e 0x15cc10982470fc6 0x3a67388abb1536 0x90407485791d39)) (q (w 0x34842bf8d288247 0x2d4c12081230c16 0x39c467d834d0522 0xd34074800b09e6) (w 0x48e7388cfb16a6 0x96c48a80bf0ea9 0x34433803504ae 0xe9c1d183ab164e)))) (q (q (q (w 0x15402887c51192 0x48c53a89c3131e 0x2d4c1a680f701d2 0x19241c58e7119f6) (w 0x20c4343405181be 0xe8c05fc7c510ce 0x5741c589c3131e 0x15bc0ba887681d3)) (q (w 0x305c3b8886506de 0x242c4d386c10786 0x48e1a981a50d16 0x26b448e89190c59) (w 0x1f5436086c509de 0x1f0c3dd836f0786 0x65409187671826 0x39c41a983a30756))) (q (q (w 0x47409383ad00a2 0xcac0ae80e90256 0x37c3248e7114ea 0x3a607b805106a6) (w 0x48e12f850f1565 0x48e091856d02ed 0x3a2093c57d0525 0xa4409141418732)) (q (w 0x4ac0a0832b0e86 0x39c400180050052 0x48e0748051068e 0x99c4f184610ab1) (w 0x15e42b98ce71566 0x9fc2ad8b39024a 0xa44028832b068e 0x48e0748e710246)))))) (q (q (q (q (q (w 0x97c1328a090ea9 0x1f1418e8867123e 0x80409180350e86 0x3dc1a980df0c92) (w 0xa441cc80510656 0x48e1d683a301d2 0x1f1446482e310cd 0x654091854f1c2a)) (q (w 0x3dc1a980df0c92 0xe8c028832b068e 0x143c6944123875a 0x234c0e98476824b) (w 0x1e8445987db10ce 0x4ae1d683a30c22 0xf0c277859d0d81 0x1f6c43388d303a6))) (q (q (w 0x11fc0a0c7a11166 0x48c094812b1ade 0x37c32483a3075a 0xdb41b780f706a6) (w 0x3a41958291024a 0x67a074c0511ce2 0x96406f86490656 0x39c4074805114e6)) (q (w 0x37e58684c480a3 0x277a074c0ff038e 0x6fc3a5405180a2 0x44608887970f76) (w 0x277c1d684971919 0x4a61d689de8247 0x1eac0e085510f9d 0x48c4c488710252)))) (q (q (q (w 0xeb42a888308253 0x48c4c481290c92 0x48e4ef83a313be 0x292094c6150c11) (w 0x9ec5fa40a5826e 0x5d61468ccc826f 0x257a0bec3f11111 0x15e4607419f837a)) (q (w 0xa260028a688403 0x9ca149c1c71469 0x153c0b342b3853a 0xb8e4fc857682cf) (w 0x30da17ec1a11001 0x88c40f431387d6 0xdce111887486cf 0x2a8a22ac3f30fd1))) (q (q (w 0x704388422b8456 0xa7e0e4829e88ef 0x19b20d1c0ff0345 0x24c07c4497877e) (w 0x3e60658ae88127 0x59a21bc02f086d 0xfcc18941678aae 0xfce6268ada8627)) (q (w 0x1152279cd67158d 0xd9458b445587d2 0x68e0de81a289f3 0x1172287c09d11b1) (w 0x198c316445d8446 0x18443064537898a 0x189c3c1847f14c2 0x15be47d84bd1ce2))))) (q (q (q (q (w 0x1c3431680191d31 0x35d200cc0491a9e 0x275c4654577814e 0xfe41fd8eaf0a42) (w 0x2c24204846d0aba 0x1b0436489ad0e02 0x50c27583570786 0x4944c48e150fb6)) (q (w 0xe8c2a8855707fe 0x39c41d3839b0756 0xaea2cec12300a2 0x15cc10982490732) (w 0x5fc0c081b502ee 0x167673884bd0b3a 0xc6c25280c70601 0xd6c512813b067a))) (q (q (w 0x1aec33f84ef0206 0x31e4d687270dea 0x2a32180c6490e55 0x129630a860d172e) (w 0x1b144d6891d0ade 0xd5c1e1877f0d82 0xe8c0a183ab074e 0x40c25e81231ce2)) (q (w 0x19243ed805107fe 0x2bcc0a0456f82fe 0xd5c1d68e710256 0x1441ff87db0286) (w 0xeac1d38007094a 0x15bc46489c30746 0x40c25e8e7102fe 0x4ae3ed805107fe)))) (q (q (q (w 0x7c06783190d5d 0x131409d833f1422 0x26644d6867b098e 0x1b04362820909d6) (w 0xd5c1e18e491312 0x11c1d181430aa2 0xffc081812b0e86 0x39c42fc80510fb6)) (q (w 0x16741c584bd0246 0x5fc18089c2803f 0x28c520864a819f 0x60406783ab074e) (w 0x5061cc812b8736 0x11d40c0c2d71d61 0x28c0bb856d0282 0x262473889bf000a))) (q (q (w 0x4ac2ab8e150aa2 0x17d47574141897a 0xf9423685990603 0xd641e186c5123a) (w 0xf962d385728633 0x127c4e48ad300bd 0xe8c0a181810632 0x38540a080cf08ea)) (q (w 0x15442ab89bf1312 0x39c4095827504fe 0x1441ff801f0246 0x7e4ef801f1022) (w 0x17e117859b0cb9 0x220a067c3eb0a39 0x13bc074412b83ce 0xeac1d38ce681d3))))))) (q (q (q (q (q (q (w 0x272430a8a8d0283 0x138424f89df1ce2 0xc662d381408303 0x1bd436583c30285) (w 0x5041bf84b5098a 0x15cc18c8d3b06a6 0x11fc0c0849f1392 0x12f409180511ce2)) (q (w 0x6064ef8959003e 0x39c40c0897b093d 0x168c16b85f08303 0x12962ee83ab19ce) (w 0x8d225eca390f6d 0x353c264869f07f6 0x26644d68665042a 0x1b0410480cd1c3e))) (q (q (w 0x12404383c31476 0xe2c72c8b6b15b2 0xd643394049821a 0xeb43d540cd8fce) (w 0xffc4ef8123019a 0x6044ac814300a2 0x336324801f190e 0xd640c3810d017d)) (q (w 0x2dac1528d4e8413 0xf0c360890b1332 0x12fc245421586b2 0x266437580190092) (w 0x21c3608cf11216 0x1bd408689e9078e 0xe2c1ac89350e5e 0x17e4104821502be)))) (q (q (q (w 0xffc4ef81231ce2 0x6044ac814300a2 0x22043f9801f190e 0x3344ef8161019a) (w 0x3340b089de8093 0x13a42a78988810f 0xf0c36089990032 0x24d439780491c2a)) (q (w 0x6041ac80cd1102 0x25640a1805107fe 0x277c1c5801f190e 0x381473885f90246) (w 0x50c02883ff0302 0x48c00f8c8712b2 0x3340438187017e 0x50c1ac8c87021a))) (q (q (w 0x7c4ac818107fe 0x48c1e1401980a2 0x14d444087a4803f 0x15344c4855d08d2) (w 0x4242a98e150102 0x1c040d281a7020a 0x7c36086c91216 0x14400c804d0246)) (q (w 0x238432488c6803f 0x7e02883ff003e 0x3ac2024c2bd1b49 0x10144c483f7094a) (w 0x137c3ed854d0002 0x385434380f701fa 0x18741f185730aa6 0x1234091860d0c1e))))) (q (q (q (q (w 0x39c400c804d137e 0x13844ef805107fe 0x32a45c7401f803e 0x20ea040c4d70282) (w 0x2ccc5e08d07193e 0x22401a80811886 0x69c03b85531c2a 0x277c0d089bf0246)) (q (w 0x134738849107c2 0x48c33980510032 0x25ba040c01f030e 0x8ec10640878246) (w 0xadc15c812504fe 0x166c18040bf9876 0x1b1448e862b0b32 0x14ac09182bd0786))) (q (q (w 0x39c42b9860b0c22 0x2fc16b883a819b 0x385404480351876 0x18ac2cd8eaf0aa6) (w 0x3341e386c5123a 0x21c48581a700ee 0x6840c389bf0246 0x7c24883e113be)) (q (w 0x182c3088b330a56 0x6402680810ae6 0x1fca00fce7100a2 0x7e00f87f90c92) (w 0x206028835907fd 0x321a043c46d1c29 0x64026801f0aaa 0x3ae200fc08100a2)))) (q (q (q (w 0x7e00f89df075a 0x277c040c3a30285 0x165200fc01f017f 0x15cc4ef814104b2) (w 0xc644e88d3b099a 0x127c4e4897b0ae6 0x64026801f13be 0x23c200fce7100a2)) (q (w 0x3362b9860b0c22 0x2241ab8dc312e1 0x262470a8c870fb6 0x15342a985550002) (w 0xffc00c804d006a 0x277c1d1814300a2 0x17c4329860c820b 0x275c16b85a309ae))) (q (q (w 0x424066849e8213 0x48c2368eaf08ba 0xe6c09283a30286 0xeac1d3815d020a) (w 0x38542a689891ce2 0x321c0b288830aa6 0x14400c804d0aaa 0x7c4ef83ad1d72)) (q (w 0x1f6c2848e82803f 0x39c41ac8357093e 0x1441ff8019009a 0xe8c0a183a70756) (w 0xbea00cc01f13be 0x9c40f683b1194a 0xa3c13881ed190e 0x7e13881ed00ba)))))) (q (q (q (q (q (w 0x15340fb86290f3d 0xd2066c1bb1752 0x41603b8089150a 0xec44fc83b51035) (w 0x42645c88bf0ba6 0x15f447580cb0cb1 0xec454a40cb8afe 0x11c42de88ff1d22)) (q (w 0x9c40ff805d0ec6 0x7fc1d18c56824b 0x23f20b0c05d04e2 0x1e143d688bf0346) (w 0x7dc0fe86e7119e 0x494138854d003e 0xb842c6418182c2 0x24920d1c2fb13f2))) (q (q (w 0xfe447984351542 0x27744de847f123a 0x13bc07f89a10d16 0x356c3c2875f019a) (w 0x7dc0fe81bb119e 0xec40d140cd83fe 0x5840c08109019a 0x153400f805d024a)) (q (w 0x3361388561134a 0x146028830b13bd 0x3360668e71019a 0x2243a2839d12b9) (w 0x7c02e80cd00f6 0x304a00fc27103fe 0x279a066c19b00f6 0x1f543e887cd12b6)))) (q (q (q (w 0xd8464241098f86 0xec418e8ce70746 0xed41e782a103ea 0x32f40064125803e) (w 0xed42c641618e0e 0x1534100801f129a 0x11c4405401f84e2 0x257402e83a3024a)) (q (w 0xec400f41258746 0xc2200fc04b024a 0x496110801f06d6 0xdac2d38d3b0415) (w 0xbbc00f4181803e 0x4960c081248337 0x1a020fac3b50335 0xec41b58ca10c2a))) (q (q (w 0x191c67241f7803e 0x7b40ff871d058e 0x14040dd822d006a 0x8e412e8b4b106e) (w 0x7dc1d883b50336 0x7c1b583a307a2 0x7d202ec05d08b2 0xe8c00f812509f2)) (q (w 0x6040cd405d80ba 0x1741d883a3076a 0x7e00f83cb04e2 0x258202ecb05109d) (w 0x1840ae8397034e 0xf5c32f4061887e 0x8dc32d869d08b6 0x265c16282050036))))) (q (q (q (q (w 0xbf40d389230192 0x6e48589270dbe 0x32629d8a830ef9 0x4963e38ac50fa9) (w 0x1f4427e85df1011 0x4963e3846d024a 0x60627e829d1309 0x285c3dd801f0f6d)) (q (w 0x66e32c86111af6 0x1f540cd8c8917d9 0x1bfc365891d0302 0x14d43e081250e0a) (w 0xa343e287c70f16 0x15343e385530a76 0x295a092c5550ece 0x5820c0cc5f1456))) (q (q (w 0x17ba0cdc56b17f2 0x11342ea85f30106 0x7b612b8d148107 0x7d63bd80fd1065) (w 0xac0188ab302ad 0x9608f84df004a 0xae3b7835f10b9 0x2e6c13189e50939)) (q (w 0x5242c94031847a 0xeac2ee81330b46 0xfdc0c08bc883ef 0x154c5fd82c302c2) (w 0x7f618589f11662 0x181420286b509bd 0x27c4146881907ee 0x82e2a986bc840b)))) (q (q (q (w 0x82c59281f707ed 0x7de4f88b3103fa 0xf9c1f083dd0605 0x4b4598854d03ee) (w 0x7de2aa830f0616 0x7f6304863109bd 0x7f426586050c79 0x4cc2c8839f0702)) (q (w 0xc2c09689f103ca 0x4a20fec555061e 0x7de0fb81fd09ae 0x401889f11cd1) (w 0x39a2018c54d03ee 0x27c4000827f05e2 0xc3c2a680310fee 0x21a41ab83c283ef))) (q (q (w 0x69448586c1073e 0x4cc63189ef0192 0x3f418787f713e2 0xc2c41a81f70efa) (w 0x15342aa80310f8e 0x39641d180668193 0xa342a68555006a 0x19c13f82f080cf)) (q (w 0xd6c19e86b90cde 0x3f406481e511be 0x1fdc0fb877d01e6 0xc43e388a3106a) (w 0x2cc42a685550aa6 0xc6187830b05f2 0x39643d183b30149 0x1f1c3be80fd040e)))))))) (q (q (q (q (q (w 0xd5c1cf886880cf 0x19c345866b0672 0x228c41a877d01fa 0x3962033c7c7118a) (w 0x3f40e482f91366 0x81c1d4879c814b 0x228412786b90cde 0x8b42a980fd014a)) (q (w 0x1aac57340a58b2e 0x1a3435482ad04da 0xea43c940c99066 0x20cc1b480c91752) (w 0x154c0e480a5105e 0x2962cb822d0616 0xea429d8ba90ec9 0x9b435587308193))) (q (q (w 0x32434686a9055a 0x2943bd87770112 0x90c09980670006 0x10342cb822d13e2) (w 0xc46218001006a 0x15542a682f90616 0x100464340318aa6 0xc62aa803100cf)) (q (w 0x165c12e83ab0fc1 0xc430784d70b22 0x5cc424403193e2 0xe22052c7c11142) (w 0x7c416834d0002 0x66c2ed814e8193 0x165c12e87e10032 0x154c30784d70b22)))) (q (q (q (w 0x2732079c03113e2 0x1ac4ef827d0bb6 0x4cc1f0824b0686 0xc442cb89f10482) (w 0xc407984d70922 0xd24384820480d7 0x177c2f085db198e 0x1420a7c21f13e2)) (q (w 0x18540a78291139a 0xd3c26e8596829f 0x53c09982550482 0x182407989f11662) (w 0xd6c469414f80d6 0x120c3268ac10f6a 0x2b406281bb1836 0x2cbc654844f00ee))) (q (q (w 0x168c1348263199e 0x55c4ef89090802 0x239c17c813304d2 0x331a0f2c5930c2a) (w 0x79410f85e1163e 0x239c59e83f70c2a 0x4cc1da838283cb 0x165c26881e504ce)) (q (w 0x15342aa85530b26 0x2c00289f11662 0x53c5dd80db01aa 0x182430a80f30062) (w 0x1fac61141e580d6 0x168c0a441f784aa 0x2c941fb85dd154e 0xa1c35589de8293))))) (q (q (q (q (w 0x34c20fec21f047a 0x2dc5a483c3121a 0x2b45f681430cee 0xed451f841b00ee) (w 0xeec4a084d103ee 0x9345fc820507d6 0x7940a481fd0266 0x2cc42a685530c2a)) (q (w 0x1554473860913e2 0x36c06a800b000a 0xc4035814f1776 0x2e7c07a403181e6) (w 0x22ac0d3406b949a 0xc3c30740d59a62 0x95c37940f38922 0x154c2a68c4e8293))) (q (q (w 0x1400580ac829f 0x7de0b2879283cb 0x7f600f8389080d 0x153400081211a4d) (w 0x13f414e81328243 0x244450141339392 0x209a102c8db11be 0xd6447f420790fe)) (q (w 0x1f52105c83d10e6 0x22c210ac7cd19de 0x205a11ac8a919de 0x8de2a6858f0aa6) (w 0x8dc041c08317c5 0x154c2fc80cb13be 0x4cc2658a8c8487 0x32c14686150252)))) (q (q (q (w 0x1e22099c5530bf2 0x210447f887705be 0x93e236871a849b 0x20a43b88c030f69) (w 0x1b044cc882084ab 0x93412a83c3049e 0xd45788125162a 0x32c04181810002)) (q (w 0x182c17c85530bf2 0x17440188133155e 0x15541d6841b0cb2 0x1534121828d0746) (w 0xffc044809e849b 0x27e12a87db1c2a 0x1f6c1ff80fd1475 0x2bc40928143049f))) (q (w 0x9562a685550836 0x55c0aa803b0405 0x93412a8001185e 0xbe41d6839501ea) (w 0x15543058aaf0746 0x90c0798b310a9a 0x126c4d90266 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15033811097),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,1026919682966642856),(12,1917106),(13,20741015504555231570047074767758292479684849924373423421767690),(14,132506654679185),(15,1581239),(18,37887379412722183536706387780398383239),(20,1094477526070321287),(21,9150422813657874776121),(24,1094501718212403380),(26,1425454),(33,38552277366826182302005448295809417350),(36,96218407903247),(37,242),(38,14362787926),(40,16309371063),(45,65288783422209257534333078),(46,8265006138415116664865),(47,36574175471421784959868953),(48,1851468645350510080093061857139158747351259143552138215438),(49,1040432130579177622),(50,963870381855465495),(51,133606166216734),(52,6494033124651959435403),(53,606664069832274635219849674901),(54,7969817691493806317718),(56,128655746097216),(60,14508844018487257410486289),(63,26297162157928485549760526),(64,15705006144),(65,8892389114799929802932),(66,12550856883),(67,128656685801569),(69,1582191371073917348503010435743750),(70,747788326878469900157426458666),(73,8486511197881273352294),(74,4929105909737559610537468450955402),(79,318538526953563165219044442611202975334431),(82,927843788423544859),(84,1008911880251703329),(85,10671095898),(87,927837191354318991),(88,963870386419859607),(90,73450914551760239201837231),(91,65288783350142316842197135),(93,11275575354),(95,1916992),(99,849263441162063704976221536281),(100,614088083216596963906486075542),(101,125908511473778),(102,54408008319311277428695055),(103,9150562459341049929880),(106,10552375365456609140750),(111,26599578134321574636158998),(113,116010826260627),(115,73450914556265487358607560),(116,36573216146142265327476761),(119,1008911881928704047),(121,1094498968694907027),(124,330793012924531392673557887477640311546001),(125,255045269985458178479815516191),(128,9187573055373639557289),(130,8670762443290964123663),(131,614090803558139187331616596134),(132,7261716728910819203424703360581662),(133,1031447472856350753),(135,864741160529420315),(136,864778000343892001),(137,716158662683549838),(144,118209782292633),(145,1916961),(146,1094492917421244446),(147,130304208887976),(148,136905506963666),(149,1917123),(152,1062978719843991756),(153,1121529913046393012),(155,1085496717980688557),(159,4665345441417391235791046412861462),(160,15235244200),(161,15705047104),(162,100617462104214),(163,1089970077414260850),(164,100617193595030),(165,1058442131310518414),(166,12618117929806504124441),(167,16107888784),(176,1058459174210732200),(177,215419400557778545337688121373),(179,932340790511943814),(180,711654509138894875),(182,1121522216330772663),(184,463043376060961994285355622414),(186,134156727894237),(187,1094498968627724434),(188,6715331001493094449206),(190,1094506666551681237),(192,8670987641421523443881),(194,16644522104),(196,70729798318347156907442311),(197,864776900026572833),(199,1876154),(200,9003105606937009897652),(202,864778000343957537),(203,792719855811936392),(205,73450914551748141553934504),(207,10551929455767118389273),(209,73451135930703521487790260),(215,871584749913088801011032358944),(226,1013416031379857553),(229,14362001441),(232,711654513233231905),(238,13892960409),(242,927828394523099279),(243,15705071707),(245,1008893188151312417),(246,132506654679207),(250,819738701105192983),(251,6715317454403549782043),(254,74961813355662319786721432),(256,16309330134),(258,7626800101776549316084055187292256),(259,9150449853955188408377),(260,31904676819164051461647941834341851162),(261,9150666030035837517881),(262,873790146729820294),(263,873792345753075846),(264,8670811988390866698375),(265,124804368777350),(266,931005871429635980159749652510),(267,122105197422654854925770786),(268,873791246241448070),(269,873793445264703622),(270,873797843311214726),(277,8412526041763293757582),(281,136903694672053),(282,931005871429852152941863616568),(283,16107888826),(289,1094498968694898868),(294,604188189753708379921026810025),(295,579410950118453397453403324447),(296,8486322025807343861928),(309,7416487435123968778406),(311,864776896872423488),(313,1062978719843836079),(315,72844938756707060769087634),(323,837765199746654346),(324,8486344547653704138899),(325,1094484123408851079),(326,16309264599),(329,2398324453952106733582),(333,95118494408840),(335,436899197472727065),(337,9187573048773214306472),(340,299615645461810701747874029590),(341,10671013966),(345,1058470169796796589),(351,616567590146598210915469172888),(352,68915671624572380950904982),(357,1040455772629557383),(369,1085496718114848913),(374,100617461899414),(376,1040455770481967273),(377,1080969475564880016),(378,73450139590326567721648266),(381,16175161520),(383,284752505349182113926925770781),(392,837769598330101906),(393,1117025214175879373),(394,132506386440369),(395,8264961087019841667105),(396,1121524415823896763),(398,98967590600794),(399,9187573050975391776947),(404,29319808829440772280672285),(416,8670762414705407221850),(426,1121529912375025817),(432,8892389113697733558444),(435,8892389106002360287401),(441,9187491980132570554537),(442,1292599617871151129),(450,1116998273120780440),(451,11806208971939372072977),(456,12617969311017995788313),(457,12953305118),(485,16712081601),(498,1121524965713928361),(505,75264598429064819509657769),(511,15704965174),(512,1094503917570736158),(516,12618009843414642122777),(519,1035945575865450695),(520,963883583378350214),(521,1035941177416278150),(522,69520872489724782211874950),(523,1035945575865442438),(525,1008911880251736097),(526,10551929459065653248025),(527,75264635340589908245364920),(530,1974445),(531,7416487435122425118868),(537,8560329705972183711912),(538,1099011915513651410),(539,126458401448087),(540,36573216069575573701394463),(541,16107970638),(544,113263389532298),(545,128656552321162),(548,1950094376537677849),(552,16376553667),(553,1616822506151526422),(554,1117025214511292585),(563,579424854020289055635369484460),(565,9150422813659485626426),(569,94000845375449411858202638),(570,125356876300442),(571,19647221500728248306376718),(572,15571148995),(574,73450139590326567721721994),(576,8701861847966236941350088009269262),(577,12483493912),(578,134156727763125),(579,1589801458478759958),(580,39880044870635198900265773264640671774),(581,846853145309220564801958363154),(582,133605092925618),(583,1008923974476701785),(585,117661972979858),(586,123157785346139),(587,4178456185445957092522482012119072),(588,1058470171138973835),(591,16644915320),(592,8892393613999228797084),(600,133605831155925),(602,963870386419859479),(603,995394484165582994),(605,1544765462205054998),(606,7084369466306188484638),(608,16309174453),(615,14564352151),(618,12618117929805698768918),(625,86871888846983),(626,122408203798455938494070850),(627,6383294111765278867592),(630,1094498417932353582),(632,75264598415563367214678169),(633,136905573990571),(634,195611453197918226425913270297),(635,36574286124867378299011097),(638,136905507045596),(639,1121529914053107933),(641,1121529913650462902),(642,1080992568463442064),(643,8412692696941886718105),(646,100616656593031),(647,8412557569709665673355),(648,65288156192370657376403591),(649,134156593627341),(658,65288746528717261354746001),(662,1044962121035997319),(667,511841506800300719987525046715560516452374),(668,1094477526070411414),(670,247616118703174372530829410332),(672,11806780985174456483896),(675,1026942224498704541),(676,1121529912375287977),(685,73449143448125039587704966),(692,1042418959786412277015595376687),(696,16242262243),(697,15705358563),(698,206716307021912),(699,932341891634372743),(708,8670996634326120333471),(710,8966144558197707735208),(711,15033909344),(719,136905372328105),(720,132506654941360),(722,16309305525),(727,255042247670909137507758366745),(729,102266997989527),(730,1117024664621465768),(731,1080992019110232232),(732,1117020816129196200),(733,1117024664621220008),(737,130305752514731),(742,927843787484307514),(747,132506923163821),(753,1080994218401956012),(755,299616552525258930575983132742),(756,86744892178370621763682336),(765,222109201236019),(766,132506654728361),(767,463043376061025054576750100511),(768,1099011914909532372),(777,102816686727334),(783,7933050312382290796692),(784,72846304054487886520139952),(785,16711876789),(786,1121499123834757255),(796,255042247670922653255986438169),(801,13825949774),(807,1837531327244222522),(814,4464580488031405129753),(820,8855473044873370263623),(821,3449143),(823,3514655),(824,3547439),(825,157784281120800),(826,27505460689152772346716174),(827,15704997946),(828,7600896314764337471503),(830,60147306544628731920924694),(831,3547417),(833,10588976081698453446681),(836,1022435325195247754),(839,8966176081197418266670),(840,5571209470626490474522),(841,1783488131715776570),(842,963869287847886934),(843,6752269527285920596103),(844,136905506881720),(848,534854176828936409132123234440),(850,2398292928205697630240),(852,3481903),(856,68917073743771113484394641),(857,3514711),(861,3547447),(863,80273610948675),(869,3547457),(870,3252563),(871,1121529912442413234),(872,7564079388915934544008),(873,14942313105852063088706),(875,8597218666330316988586),(876,86445058993852977741291542),(881,3481935),(882,6678473543791827665040),(884,58034269170230913495998497),(886,8486466157489234174016),(887,10551893412126692392977),(891,123155839189050),(892,39881383643388025501506792008601681967),(896,3514721),(897,9150512885652569923662),(900,9150666051479402201283),(901,226503757856816),(902,11437373169657520209951),(903,2941263),(912,963857191877664907),(913,16712007861),(914,8265118743802991411374),(921,1090003616747077833),(923,1062978719844114637),(924,3579078226246335963158),(925,12886425664),(948,810742502202212376),(954,106115020226720),(966,15436562534),(967,1117015867252736089),(985,1896081970556502072),(1003,8966135548799563972779),(1004,1058448728715944075),(1005,15704719384),(1006,716156463526002742),(1007,128652659474566),(1008,1026919682631073959),(1009,842273747041968275),(1010,864771402066083904),(1011,86441553801710807428620317),(1014,927840490828922958),(1015,53198639728292136364368008),(1016,9187573042176412975271),(1019,1008886590141939808),(1021,8707854107422428995739),(1023,8855364982672240386139),(1025,113262180835425),(1026,23879015370781403396653070),(1029,16107651184),(1031,4949509608749678336012163389587478),(1032,11678245017),(1035,131955221282913),(1038,53199119357155448965939336),(1042,614091710584585833374241325254),(1048,864778000343449633),(1051,9187573055373639614631),(1053,68915671611059932532818076),(1061,8265105217604838694970),(1067,1121528814138876073),(1077,1008908581582118970),(1098,1080980472493310064),(1099,68915671624570731414888598),(1102,8412557569709195903132),(1106,12483526684),(1107,279798327561762288056119066655),(1115,9150449837458353037343),(1139,133603750527158),(1142,55616491367525793297227912),(1143,10552375365456609140758),(1146,1040455771018895529),(1148,7896044216647773003834),(1153,1080969473349263407),(1154,711652309847171095),(1155,3383655),(1157,3383583),(1159,292764214429433881),(1161,8633913992245169733770),(1163,111063158104237),(1166,3449209),(1167,2398328957001978265617),(1168,68915893003514014439030940),(1169,1080966172666748955),(1170,1094503917638443206),(1171,3383599),(1172,1085489020795371696),(1173,8966176068551893532811),(1175,13872496542763753201752),(1177,15839617219),(1178,238048629948448),(1179,702640713217318928),(1180,36574286196931022469922886),(1181,3481959),(1182,824256599686439062),(1183,100617260703894),(1185,1661885444017373222),(1186,1089973376486047912),(1187,3547423),(1188,1058448728514674830),(1189,11142297321521979711530),(1191,828762948495417479),(1193,11806425149669892284448),(1194,1080949679992873053),(1197,8486430102296889712670),(1198,12483428368),(1201,1008911880251637793),(1202,8965991420966902775942),(1204,11437526296992653131814),(1205,36574175493949131160223792),(1206,1062978716488294539),(1210,16175161576),(1211,8412728726838417309849),(1213,136905506832562),(1214,11142342363015744405542),(1216,26297162157915291007500302),(1220,15705309280),(1221,70125962426643834552836167),(1222,3514703),(1224,1026944424931295426),(1228,3383607),(1229,4464634531777360625696),(1231,19647073926779507122053142),(1233,136905574195369),(1234,1876188),(1235,3449175),(1236,123709823844385),(1237,26599578080260235488083990),(1238,3383639),(1239,102264380407942),(1240,26296202859679909463449626),(1242,1597626),(1243,711652313672663073),(1245,9150593972441799458873),(1247,16309330098),(1249,842260551895662682),(1250,1058448728581857446),(1251,1062978718233223343),(1253,61661710828967140980301960),(1254,1094504467595583658),(1255,2398292928205429145614),(1256,136905507012824),(1257,1022417731398590602),(1258,16174915760),(1259,1085494517078286505),(1261,101167352160422),(1263,1917114),(1264,869296444452053046),(1266,15503745190),(1270,116560246309013),(1273,842269899086766219),(1274,8633913992795529773222),(1275,10551947454772330766350),(1276,16175161513),(1279,132505715417264),(1280,3481969),(1282,15772237997),(1283,1058473468264054842),(1285,7084382987553988771984),(1287,1035927975893524519),(1288,188030850195478),(1292,455616342022563348727372857480),(1294,226503757791264),(1296,1116998270905163831),(1297,1085494518957400233),(1298,13872496542762075086873),(1299,13208332681418425950255),(1300,8006792252681929171110),(1302,927838287778627662),(1303,131955220938849),(1304,132506923581610),(1305,1058448728581857422),(1307,1080987066475610142),(1309,2398328961401299927062),(1310,15839494325),(1311,11745468558),(1312,96218677321870),(1313,16175136817),(1314,1026942225639629000),(1315,1117024658647875663),(1316,1080959577744744497),(1317,1080943079768596527),(1318,134702188167317),(1319,1080969468987310097),(1320,3449191),(1321,886434587192676242981432901662),(1322,1080969473349509184),(1323,1058448728514699406),(1324,864793395117564060),(1325,9187505493132019597506),(1326,1116998273120706712),(1327,596758131740044746872449204366),(1328,13872496542762007986201),(1329,8670811988390934077609),(1330,16175169705),(1331,1121515067424448672),(1333,8486326530506415587462),(1334,16926990787607296603275286),(1337,1094477526070509718),(1338,1094477526070542490),(1339,15839469781),(1340,1121528264047395029),(1341,8486186851289478258712),(1342,7822338328240803946633),(1343,3579082729848245190688),(1344,8892123369431062618246),(1347,175933739245600),(1348,12986944727638752886809),(1349,1121530462063894697),(1350,136905573990569),(1351,12987052816778924843040),(1353,1121528813870031001),(1355,121509860958346),(1357,1094498968359362743),(1359,133606502310101),(1362,136905372786864),(1365,1445722007819452472),(1366,9150593984536695742522),(1367,1099011914909311159),(1368,869290946692645017),(1369,68915671633582329186009230),(1370,133605830877365),(1371,1085468127255666827),(1372,299615645461891771489036132384),(1374,1950088878576943126),(1375,26599578080272879938953242),(1376,12483739702),(1377,4464634531777360429081),(1380,10551893412126692425745),(1382,1058442681200550027),(1383,8744815162209313816770),(1384,123709823385689),(1386,8486331036855090659496),(1387,6899901992032109551670),(1388,10551929453568162258970),(1390,299615645461891771488432029721),(1391,9187505488733100589209),(1392,13208413754460270772294),(1393,289712427268365160154757873716),(1397,7084369463005371957271),(1399,101167352135815),(1400,1116998272919207993),(1402,132506923147409),(1403,86441406191734919298015257),(1405,1094475876803010707),(1406,1062978718233125003),(1407,58034896418080613427060769),(1408,26599578134303431016529945),(1409,96722330575292252459302944),(1411,1121502421899804825),(1412,12618009843415447429145),(1413,7158129430352400441490),(1415,616566683747399422821327765698),(1416,10551929440373620023313),(1417,1080963975791370294),(1418,554655172754509353296666558495),(1420,3579082729848245190685),(1422,73450729886136376067539078),(1424,8966176092743968465090),(1428,1080977170870960158),(1429,9187352347652193116329),(1431,1094504467595583690),(1432,133605831139541),(1433,133605830860978),(1434,842260002139947146),(1439,96723215973969593341706272),(1440,864793393640513569),(1443,123160135016604),(1444,1116992773347090489),(1445,1121523865061089449),(1446,133605830910133),(1447,1080950777289359377),(1448,544988887400325145),(1449,1094477526137757862),(1450,1094477526137757735),(1451,1121523315305275561),(1453,1085468127255675049),(1454,16175161449),(1455,1058448728716075162),(1456,55617266144289887205113992),(1457,1008889889078911009),(1458,1288114707726852110),(1460,1121529911972421813),(1461,10551929453568162258958),(1462,8892389114799325806786),(1463,1117015867454570701),(1464,86441553801713007995387935),(1465,16174678189),(1466,1094477525197996179),(1468,534854176644378894203255701640),(1470,132506721837201),(1476,102816485294234),(1477,819754099772031030),(1478,792729753027223687),(1480,1094503917571219669),(1481,37222278560231238344995998789048336520),(1482,1085463729074946190),(1483,119311374639250),(1484,8486322025257252274310),(1489,869295894964723857),(1491,106114214731921),(1492,10551947455322220896270),(1497,571996609764109550677930729494),(1498,96218677297201),(1499,6899906535768877908119),(1500,873796744135131270),(1501,8966135548799832473746),(1503,1040432681274695830),(1504,7158124910807975280774),(1506,864774697849143329),(1509,69520134529876093897367686),(1510,1040450824424702118),(1512,279794095952418218034696757270),(1513,918831641232777354),(1514,127008760782983),(1515,8486511180284925698087),(1516,534854175943384603354314457224),(1518,1080977173152276544),(1519,1080987069697228864),(1520,927828394320977935),(1521,1085496717980844236),(1524,12617969311018801094687),(1526,1080987069696950302),(1533,129207784399021),(1535,864777996384026657),(1536,1022419930287661190),(1537,7600923336362504347663),(1538,864770299802632225),(1540,8412526042313250930856),(1544,96768768655499),(1545,810742502202261534),(1546,7158178969948368552070),(1547,864790096045736000),(1548,824256600088977543),(1550,571996609764109550677863374870),(1552,102816283992218),(1555,8523413693231168536710),(1556,1094503917571063974),(1557,8486466149785069477952),(1558,1094503917638443174),(1559,101716571013289),(1560,72846451146479989051293728),(1561,121510397894802),(1562,16376365229),(1565,16174669997),(1570,131955220553818),(1572,1121502421832769696),(1573,132506923630768),(1575,131956429406352),(1576,65289927079803932852248712),(1579,102264245985359),(1582,62568405207193859814269073),(1584,1058470170803527855),(1587,1058448729185837225),(1588,1121502421899878560),(1589,123709286932626),(1590,1040455770549117063),(1591,96768768532615),(1592,5801363412875189371982506428325920),(1593,7158165463547868733606),(1594,1013431425616298014),(1596,13577348635934797389872),(1597,111225640025577860217970735),(1600,132506923532469),(1601,136905372786861),(1603,15704768542),(1607,711647912471945246),(1608,12483543070),(1609,1094503917571219657),(1610,136905372475561),(1613,9187573052624927580329),(1617,1441214007528063023),(1619,1058472916629209118),(1620,128104850071694),(1621,70730536080009972552138919),(1623,7121262966551994310710),(1625,101167352160406),(1627,1008925627905581208),(1628,8855473083357954695207),(1633,1094475325906346131),(1634,7084252339176946802713),(1635,9150666051479267508390),(1637,9150404794861318774800),(1639,8707921672960638042284),(1640,73450951463264431780536494),(1646,711654513434615946),(1651,124806650757288),(1655,13872496542763753201720),(1656,123615100178952994481725446),(1658,1085463728873529489),(1660,8670811983992216232071),(1661,1094477526137757831),(1662,68915671629080378624761991),(1664,842274846419435550),(1666,932356187030143111),(1671,1040432681274720431),(1674,132506654736553),(1676,1094501713648107550),(1677,1013416030842986649),(1678,1022418831984132266),(1679,1121521114201645228),(1683,824254950418882710),(1687,85765866643483),(1692,1974501),(1693,136905507012792),(1694,7896044219949998620695),(1701,12322780866295170981919),(1703,11437373169657520111647),(1704,797233352721899662),(1707,1441214007527989280),(1709,1080949679992332315),(1712,8265069139324829949967),(1713,15033172027),(1715,16711983320),(1716,8855301948225745174700),(1719,1099011913835569335),(1720,14362820694),(1727,601697498894834647785387901073),(1728,8486466160789045043374),(1731,74962256293718159898493070),(1736,932341891634380939),(1737,8523413693231168536719),(1738,932345739992227975),(1740,1121530462734844057),(1743,1085496716705767594),(1744,1121520017038639257),(1745,8892366571509669814442),(1747,1121529912375124149),(1751,8523413689380864647334),(1752,16175177914),(1753,1693488165703065656),(1760,15237276345301798739990),(1762,1855518784295788569),(1768,864793395117514908),(1772,1121529913650503862),(1774,1121530462734917785),(1775,73450914551752541345202310),(1776,129206173704365),(1779,41210956514422278397079176358285213728),(1781,1094503917570941109),(1783,16175161517),(1784,16175161393),(1788,1085497264984948905),(1792,2914878323463230324753),(1800,8265105211560008229007),(1805,75264229273503114548084790),(1806,188022327369750),(1812,108202661326189092844003375),(1814,26296534905579584641818650),(1815,9187573052623585460403),(1817,932341341542989959),(1821,1049431081818857606),(1825,1116946039942357079),(1828,3210026233041166532633),(1829,8597191663976556691608),(1830,75264635291046463315312792),(1832,132506721788049),(1836,10551893420373096783894),(1837,86441406191725022686732313),(1838,824254950418817166),(1839,824254950418858126),(1840,136903694655641),(1844,1026923531458732200),(1846,1121529913046384852),(1848,1982698),(1855,1445717610041507888),(1869,1062978718568767627),(1879,16108044400),(1884,15704752156),(1885,1916995)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2083950 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60c02a8d511615 0x60400c42558736 0x90c2a6800104e3 0x9f612686050aa6) (w 0x6bc4aa88a70469 0x1b14364891d0e02 0x640418bdd0786 0x106c5788611162a)) (q (w 0x9b42e48018835f 0x9c401a8653035e 0x15342aa83a3024a 0x90c2a985f90196) (w 0x9f41d680310266 0x6be12686050486 0x18140d7893d14e5 0x6be12184d9049a))) (q (q (w 0xe541c28c2f0001 0x4cc2a682358746 0x90c0d78a9b0c1e 0x98410186a0849b) (w 0x30441d683a305aa 0x3cc3ef42718002 0x23c101427d8486 0xeb41d182b70d42)) (q (w 0x9fc138825704b6 0x408f818104fa 0x2cc42a685550aa6 0x27a08fc24d0486) (w 0x194c092841b0b92 0x15342a983ad072a 0xd4138c55505f2 0x18241d182b915e2)))) (q (q (q (w 0x9c01681330c1e 0x6bc54d811f025a 0x3ce2aa824301e6 0xd41d18af104e1) (w 0x2a6c304860f025b 0x47c0998243035e 0xb5c16a8504823f 0x1534079811f0302)) (q (w 0x13da079c2430aa6 0x93c43b877104de 0x49420d8af1162a 0x15540c083ad0746) (w 0x183c17c85530a9a 0x90c54d86090c22 0x183c09681af0266 0x4cc1218a9b0c12))) (q (q (w 0x94209411f835e 0x41d6806b084e 0x93407984df023e 0x2cc42a681af0c12) (w 0x154c2fc80cb0062 0x23c5c940258486 0xc615a82b704b6 0x23e13082d51725)) (q (w 0xad4018823b04f9 0xe8c2698555011e 0x172459883ad00d6 0x18243298235072a) (w 0x94265860f1536 0xc62a682430266 0x10a42f7824f17bd 0x154c28f812515e2))))) (q (q (q (q (w 0x1ae2aa854d0836 0x172403580310001 0xeb41d183950ca6 0x18240998b310a9a) (w 0x183c17c82431536 0x1f52012c0250996 0x58400c40318912 0x90c0128e690756)) (q (w 0x962a985f90196 0xa7427e406b8282 0x32e149877c811f 0x154c14a8b73102d) (w 0x47e2b589de81e7 0x1ac01280f319cd 0x1ae035854d0b1e 0x1a241a880950569))) (q (q (w 0x941f182391cba 0x2e3204ac06b05aa 0x9ac20940f385aa 0x137c514851e825b) (w 0x15342a98385025a 0x3943fd8506825b 0xec0f780eb18a2 0x39616a80f3025a)) (q (w 0x2b0439d8dc50905 0x2a464881a91216 0x186c07280f7022e 0x13f432c83bd0c06) (w 0xa042e085c500ee 0xa342a682b50572 0x15ac2aa821f0af2 0x3cc10c8491012a)))) (q (q (q (w 0xb54566802507c6 0x312c11b40e580d6 0x1ac16a80e504ba 0x15743ff8c4481d7) (w 0x242c48e86fd040a 0x13845f681a70d16 0x11041f5841309be 0x33743088653138e)) (q (w 0x2dd4306841b02ba 0xa044b28077075a 0x34ec62580eb1466 0x154c072825904ba) (w 0x2542b585550a9a 0xf8c07982190922 0x1ac16a8acd004a 0x17d42e086d6812b))) (q (q (w 0x13ec2a440e58be6 0x3ac5458ace81d7 0xf8c146861509fa 0x45e03580250af2) (w 0x8e4531825f16a5 0xd2c131831e825b 0x87c1f18d1f1656 0x154c62741338472)) (q (w 0x37e204ac54d012a 0x8e45ad8c730b82 0x3940d7c2d707c6 0x15ac035809505ae) (w 0x2f5c27a4095804a 0x39645188350efa 0x20d20f7c9f900d5 0x21a446d82c50196)))))) (q (q (q (q (q (w 0x35843e340cb8f8e 0x22c43818adc840b 0x8d645488ad0eee 0x8d4236867318e1) (w 0x2bc45ef8bed01ca 0x942b58553022e 0x25400080a9006a 0x3960f785550a9a)) (q (w 0x69c07b815d0a71 0xd7c42c86731cb2 0x233c3c288ff0c9a 0x154c11a846d0112) (w 0x153407785550152 0x8141858170846b 0x154c11a88db0b1e 0x405480250ad6))) (q (q (w 0x153407280ef03de 0x45c2aa8095006a 0x15340f7855317da 0x65c5f040958aaa) (w 0x1b04033801b00ee 0x34542c083bd0786 0xfe42068219008e 0x99c13280ef0b2a)) (q (w 0xc34233803506a6 0x5241a88a73069e 0x87c2bc83e30aa6 0x15cc120833704a6) (w 0x4840548025012a 0x6e2aa854d00d6 0x125c3bb835f1161 0x19642e88eaf08da)))) (q (q (q (w 0xd4301898901de 0x98c1338c110696 0x2d5c2ca85990b46 0x6c26984dd0d12) (w 0x154c09082410152 0x1554035828d0a9a 0x6e01280950ae6 0x62023c09513bd)) (q (w 0x80c50c40679afe 0x11c16a806681cb 0x1ac04a8573047a 0x11e0a7802507c6) (w 0x15542a6846d0195 0x401a80951d5e 0x19e2a6801b008e 0x22b43bb82c50525))) (q (q (w 0x19c3e0882f10c6 0x1534000801b0aa6 0x19e2aa8047006a 0x15542a680870409) (w 0x22445640878aa6 0xd403380870fa2 0x2542aa8553008e 0x154c00e8be0808f)) (q (w 0x15cc02385fd006a 0x15540358095004a 0x34541748c8e80cf 0x942b980470f8e) (w 0x15542a6806b012a 0xe5403a8060810f 0x1b04289890b124e 0x2cfc206860312ca))))) (q (q (q (q (w 0x95c69d85950032 0x2a42d182bd04be 0x6c2a68001075a 0x154c057828d043e) (w 0xf8c02385fd0aaa 0x1ac04a80250ae6 0x15cc02385a30bea 0x186012806b012a)) (q (w 0x123457882f9013d 0x16844ea83f701d6 0x21c0a1806105d2 0xd400d855300ce) (w 0x11c2fe80010152 0x942b983e30af2 0x15542a6806b012a 0x1d42030c09513be))) (q (q (w 0x3f41ab891f1ca2 0x1f0441788630eee 0x17f4000803500c2 0x15cc00d80470b46) (w 0x15342aa8553012a 0x15ca00dc06b004a 0x9403582e71a2a 0x1dc52b40258036)) (q (w 0x92023c1a9006a 0x6c1d1823703de 0x182c0a084948037 0x6c110861d064a) (w 0x188a012c54d118a 0x18600d83250d9e 0x187a033c3b10035 0xc94306832b0662)))) (q (q (q (w 0x6c199806b8036 0x132c26c815680eb 0x256260801a810f 0x6c04a8331010d) (w 0x1d405c801b0656 0x544269815a80eb 0x132c26c8158812b 0x25419a83270c1a)) (q (w 0x80c03540958036 0x19c2aa854d00ea 0x28ba035c01b0666 0x6c11085531502) (w 0x8415c4075804a 0x2a0462740218046 0x8842a980950042 0x80c03580010036))) (q (q (w 0x8e03385550a9a 0x13640a9802100e9 0xc8c196860d0996 0x400d8023065e) (w 0x15542a6820300d6 0xa0c00c402180ce 0x2dc01b82b7043a 0x132c26c8491010e)) (q (w 0xc94306832b0662 0x1ac2a680010036 0x6c19984510042 0x243c697885c8043) (w 0x2b04241873b16a2 0x69432681f48047 0x2c0c69786c11216 0x2bc41d3802310d6))))))) (q (q (q (q (q (q (w 0x155420d80250036 0x84092854d00ce 0x8600d83b900c2 0x6c18284d90289) (w 0x6e00d84c10042 0x862e381270b9d 0x15942e3844b0261 0x9633488ac8047)) (q (w 0x3762030c0410d41 0x88439185b71bd6 0x39841bf82a280cf 0x203a035c3ef0a2e) (w 0x1cec062810316c6 0x6640ce84831582 0xdbc1bd825f077a 0xd4c02586150546))) (q (q (w 0xeec2a540758656 0x75c3ab408780ea 0x2560c587a310d2 0x12c30a811f02e9) (w 0x13c41dd806a813f 0x2b02035c3eb168e 0x2a3409984e10652 0x2de025801b1ae2)) (q (w 0x1ce456080f71965 0x39841bb84e10652 0x1e5450280b70b1a 0x120c000806b0a8e) (w 0x21344278c91053e 0xfec424854f0aae 0x35c404f88550ae6 0x5d442988470036)))) (q (q (q (w 0x29fa04fc04b0c2a 0xaf416e8843012a 0x213c2db89290796 0x14543928d3b0a8e) (w 0xddc27084af0a2e 0x211c00d852f1cc2 0x5d44ef856b10a6 0x2e6110804b0c2a)) (q (w 0x185400d832b1c99 0x1612065c0b90096 0x210c0ca89350e2a 0x27446d383530b32) (w 0x15442af8545083e 0x214c42380b90196 0x277c2b588550ace 0x32e025861502ea))) (q (q (w 0xa7c64885571005 0x12c00d8d710906 0x32440f48b0681d7 0x151c3ca80b7077a) (w 0x213c07585170002 0x268c2af88590202 0x281406582a3151a 0x211c4ef884d0ad6)) (q (w 0x12c30a817510a6 0x704239409f813e 0x153c6488d4f0cf2 0xd40008811045e) (w 0x296456082510f2a 0xdf41b880bb1086 0x2b7c2788a8d06a6 0x211c00d8d710172))))) (q (q (q (q (w 0x21542e2844b10a6 0x18540ba89df0ad6 0x173205bc04b013e 0x188c216858d0536) (w 0x264442c89d1151a 0x153c27f85610abe 0x185442988470036 0x37bc53c40b98096)) (q (w 0x163405d80cb8a96 0x3934195856b151a 0x10ac04340eb8c2a 0x23e407584af148a) (w 0x2dc05c884f1c9a 0x5d404f844b13be 0x6c6b888530c2a 0x1d472640878096))) (q (q (w 0x151c1dd806b0856 0x15e4270801b1ae2 0x12c30a845102ea 0x1cec15e8b1880d7) (w 0x14bc03383b11252 0x277c025861508a2 0x11ec4ae407589c2 0xef44d18ba7119e)) (q (w 0x146c5028075063a 0x152c5a387a10896 0x277c00d84af00d6 0x1934462804b0c2a) (w 0xeec065406b810e 0xcac2e5831d0896 0x277c2b5865709e6 0x2a34043864d02ea)))) (q (q (q (w 0x12c03586990c2a 0x67c1be848280d7 0x1c5436589470a82 0xd4c1fd85990b0a) (w 0x190c64889d10f42 0x15442af8545083e 0x15ac3c6806b0a9e 0x193400d8d7113be)) (q (w 0x15e42b38451010e 0x1ae025861502ea 0x1d60dd8ab112c5 0x21e08c80a30065) (w 0x6421485d300cd 0x13f431183250e46 0x8bc229858680cf 0x120c3c68ac10206))) (q (q (w 0x355c491409f85f2 0x155c64880a9083a 0x1acc26383fb0c86 0x1c5438986cb128e) (w 0x9c23140b78906 0x16141fd864302ce 0x174c270878d016e 0x3dc00f80ef061a)) (q (w 0xd404f834f086e 0x25ec13185c1056a 0x129c15f85670b7e 0x166452d84290a36) (w 0x114427e85d915be 0x97431b801b1ae2 0x19c1518a8d0b4e 0x185403589a5011e)))))) (q (q (q (q (q (w 0x262c451409f8096 0x78405b858b0aae 0x3924081822f0152 0x120c3c68ac10e76) (w 0x6c6b8897b05f2 0x296c56f85d309c2 0x18542288a8d0bb2 0xd42b38c2d06f6)) (q (w 0xdbc28185c1056a 0x34ec12f825909fa 0x23c03382a3013e 0x2de025806b134a) (w 0x120c3c686391581 0xad401a80b708fe 0xdbc61685030b82 0x34ec1a9825f04b2))) (q (q (w 0x13f42ec8adf013e 0x138400d8d7108a2 0x23c03382a3151a 0x12c30a806b134a) (w 0x358c02e406793be 0x17639d848303c2 0x2b02035c0670309 0x31ec56a87190ad2)) (q (w 0x1ac2cd85810542 0xaf473f83c0813f 0x1604560825106b2 0x190a05bc06b0b36) (w 0x31e41fd82bd1b22 0x241c35987170992 0x3dc11685870e26 0x38c1a6834b135e)))) (q (q (q (w 0x27c01a80b715de 0xc9459985670b82 0x15f400d8d710b1a 0x166c23f85db0ba2) (w 0x444d7409f80d6 0x1cea05bc00d000e 0x176c05b83b1013e 0x15ac2d2409f8afa)) (q (w 0x176c05b809f0f1a 0x187440584850afa 0x174c2ed857d016e 0x20a457582a8813f) (w 0x21dc43788730dda 0xd7c3ea40b995e2 0x1d40f540cb8ece 0xb3c16a8c1280eb))) (q (q (w 0xe8c1d6819481c7 0x5441cc8c2e81d7 0x34e01d80d901a6 0xaea07ec3070095) (w 0x1844c841178492 0x884111837912ee 0x4862a1853f0a8a 0x11c43d681bf0fa1)) (q (w 0x20cc17f87c4824b 0x186030858c824f 0x1940ae806d08e9 0x3540d481a701ee) (w 0x157c2b0854500db 0x23242a685510f8a 0x219c4188a868267 0x55e300804a829f))))) (q (q (q (q (w 0xbec2f985730ca2 0x242c360814f0c42 0x1ec23888cf0266 0x22843e2853f0a9a) (w 0x15442a288310a9e 0x219a099c8831192 0x1b20a7c831078a 0xa6c039406d9192)) (q (w 0x30c062804f809e 0x1b040a782bd02e3 0x150c2a6806d1216 0x20c43e2855f0ac2) (w 0x1d5401e85510a8a 0x220c46489910266 0xc144b48ac080db 0x187430683a705f2))) (q (q (w 0x234c11689990096 0x398424982bb0d82 0xc740058053029e 0xa5c5e982bd05aa) (w 0x22405e80c3102a 0x1d5401e806d00ee 0x220c43389910266 0x153c3e288a11192)) (q (w 0x150c29f85450a9a 0x14e2a8855f0ac2 0x1b60ac832d02a5 0x4c2099c5451149) (w 0x16142b386010ca2 0x1bb40c2c599029f 0x153c59080f910de 0x15842a1853f0a8a)))) (q (q (q (w 0x21b44c8854d0abe 0x1924438804b10c2 0x151475c418b80a6 0xa5c12f8010832f) (w 0x30c0ac806d17b2 0x69403b80f7017a 0x6660b281c11752 0x1ea42cc83fb029d)) (q (w 0x65c4c88b2101f2 0x8040cc879b0f3a 0x15142a6854f0096 0x157c2b085430a7e) (w 0x241c0c5890b00a6 0x22e40cc879e829f 0x15142a6818b029e 0x14c2af85610a7e))) (q (q (w 0x1f320a7c9071216 0x2c8407c895b030a 0x15842a1853f0a8a 0x15343e187bf0abe) (w 0x321c2a8854f18ea 0x53c02589070aa2 0x20ec12f806081f3 0x5c414a83a700c3)) (q (w 0x150c29f85450096 0x15343e5855f0ac2 0x1544648855118ea 0x150c2a2804e829f) (w 0x16cc5bc404f8ac2 0xd4c1e0879682e3 0x18340254185857a 0x9c09a80dd0317)))))))) (q (q (q (q (q (q (q (w 0x1b41b18323065e 0x15442af85610a9a 0x6760e083c68333 0x50a0cfc059152d) (w 0x67460b819f1bc2 0xaf412f81850332 0x15142a7804f018a 0x53c07c86c10ac2)) (q (w 0xd8c09a419986a6 0xc005800d17b2 0x30c12f829717a6 0x15342a88199017a) (w 0x15842a1853f0a8a 0x62a0ccc3ef0abe 0xcd44f680ed0926 0x6640dfc15b0d42))) (q (q (w 0x158429f85450a9a 0xabc06241998abe 0xd2c00780730166 0x89411481351322) (w 0x1a844f680ed004e 0x153c2a8815b02b2 0x150c29f85450a9a 0x2182076c55f0ac2)) (q (w 0x15144c88185033a 0xd4c0a780f90d82 0x61615e819901da 0x6143d3819d10d9) (w 0x3e43608545057a 0x6640768353029e 0x3b402780c481db 0x1914475404f8ac2)))) (q (q (q (w 0x2f4c00789910402 0x66402780bd0186 0x15842a185450a9a 0x34e417b404f80a6) (w 0xbca076c223044e 0x211c4488c6117c6 0x5403d84770c92 0x4c1ef886110f6)) (q (w 0xaf41f18009001e 0x1d7452b82f681f3 0xbcc4ae8649052a 0x44415e867500f6) (w 0x13c2a880530a8a 0x13c21d8a550876 0x21bc3768584829f 0x294459085670b32))) (q (q (w 0x1a2c3998be312ea 0x218c03d89f700e2 0x150c2a6854f0e96 0x1a4403641859322) (w 0xd416b82d10456 0x53c0c2867517c2 0x150c2a7816501f2 0x444029855f0ac2)) (q (w 0x3b415e85450aa2 0x3dc036414f809e 0x4cc377829500c2 0x158429f890b0096) (w 0x15342a881110abe 0x1cfc076879b1322 0x15142a7879d009e 0x4440a78797143a))))) (q (q (q (q (w 0x13c15e85450aa2 0x56c19886a080c3 0x3b412f8d0081db 0x15142a880611922) (w 0x1862af85610a7e 0x1d0432b85f3169d 0x1544027854f0f82 0x14fc0df413380c2)) (q (w 0x15342a2855f0ac2 0x9b42e58070829f 0x17cc481808d078e 0x15442a785450222) (w 0x1c4328818a80e3 0x1a3448586a90d82 0x4442a78be101aa 0xada038c5450aa2))) (q (q (w 0x2a5c03880351ba2 0xcb407a80d70016 0x14c29f85450a9e 0x614527407186a6) (w 0x21b43cb874b10c6 0x1b041e1818590c2 0x54c07b86d91216 0x53c1a9817100e2)) (q (w 0x157c2b0853f0a9e 0x1544027811100a6 0x1c609980610a8a 0x53e2a785450309) (w 0x177c19582671075 0x292c3ac85f30bea 0xd4c08883c7070e 0x14e43c94153806a)))) (q (q (q (w 0x3dc086815d0096 0x2ea40d481a70f3e 0x53c0a986c11216 0x15342a7803517c2) (w 0x53e2a285510222 0x3dc03680cd0fd9 0x65c0b28ba9034a 0x28cc088854f1216)) (q (w 0xadc13a82b904b2 0x15842af80ed029e 0x1c42a885450a7e 0x14c02780610266) (w 0xcac1e18c1680db 0x96413a806d0d82 0xd4c0a782b9056e 0x184099807101da))) (q (q (w 0x14c2af85610a7e 0x15142a8804f0222 0x3b41a2839a80c3 0xdb40b089de80db) (w 0x27b40c5407186c6 0x124c0ad86a1066a 0x13c2a7806103ca 0x151429f85610abe)) (q (w 0xad2066c54d0aa2 0x3341a38071122e 0x2b402a805700da 0x67c5ec8027026a) (w 0x13c03080af03ca 0x14fc2a2854d0a9e 0x13e2a8855f0ac2 0x1d2433b8471140d)))))) (q (q (q (q (q (w 0x5940b4879480af 0x1e9c3cd899080c3 0x840f3406d8a8a 0x214c423899080e3) (w 0x10b401e8056815f 0x13c2a78849015e 0x17d407c8990807b 0x31d42a1854f1a72)) (q (w 0xf202bc06d0aa2 0x51a01ec0530c9a 0x8a411382010c8a 0x60c23a406d8a9a) (w 0x1b44c8800f0026 0x13c01e85450076 0x2252057c55100a6 0x54134805708e2))) (q (q (w 0x3c009887b008a 0x150c29f854f0012 0x2644111806c801f 0x13c02980af001e) (w 0xfbc020889c801f 0x1514027803d001e 0x3e01e83a70aa2 0xed4490858d1289)) (q (w 0xec42a2854d0aa2 0x15840078121001e 0x34bc030884c802b 0x5403688c8807b) (w 0x5600785610242 0x12dc0aa837900e1 0x4c1ef8883026a 0x154400a83e30012)))) (q (q (q (w 0xec42af85610a8a 0x3e2a6800f003e 0xe8c23f868311dd 0x5600f804d0c1a) (w 0x49c0b188d105f2 0x19541d1835b109a 0x1dec53381bd11a6 0x1343d08833063a)) (q (w 0x1c32020c01f096a 0x19ac326882706b6 0x23bc00a868b05f2 0x272a00ac01f009a) (w 0x120a022c2e514fa 0x74400f84b5002a 0x299421d8045148e 0x195432b83a308a2))) (q (q (w 0x104100858d14ce 0x3c1da83930762 0x14fc2a185610abe 0x12c2a8854d0a8a) (w 0xd424487cc802b 0x14fc1b3812d1642 0x1f5464884ef0a86 0x1d9c3dd87bf06e6)) (q (w 0x15343e1800f032a 0x321c2a88545002a 0x31c26340418aa2 0x12d43b387c309de) (w 0x16c44e8404f8f6e 0x2c844ad804e80a7 0x104648838b190e 0x6542af80530faa))))) (q (q (q (q (w 0x17e42a2800f002a 0x153c2a687c30f7e 0x3242020c55118ea 0x1042c685510756) (w 0x1062a6804b0402 0x12c10083ab0b19 0x14e4ef804f8a9a 0x240c485870b1855)) (q (w 0x41401a80d5100a 0x16421d896d00d2 0x29642128431152e 0x3c00a8195140a) (w 0x1514020804f007a 0x176c011856b0aa2 0x157c2a682010b1a 0x14c025854f0ac2))) (q (q (w 0xc034804280a7 0x109454b80590b6a 0x15ac4c88a0514b2 0x153c2ed80231266) (w 0x8042c685610a8a 0xd4c34c804f0a9a 0x54007804b0abe 0x8e02789df00a6)) (q (w 0x29ca021c6151519 0x35bc120849301ba 0x1f6c17c8e48809f 0x14e0a1801907fe) (w 0x15440268545032a 0x15cc0278015001e 0x153429f89df0c02 0x15e32a804b0046)))) (q (q (q (w 0x19546b7804f1b01 0x12c29f854d025a 0x15141de80570046 0x13e00a8023043e) (w 0x120c3c684ef0b5d 0x14da030cd7100d6 0x2cfc4d884ef0592 0x2b0403584830c9a)) (q (w 0x269c36085410e76 0x1a2c485880b123a 0x15140ca803d11de 0x15c4fc82530082) (w 0x2bc42a884b5009a 0x15340278015001e 0x157c02580230086 0x26ac1e18c2a80d3))) (q (q (w 0x21da036c6c909de 0x1b24026806d0786 0x2be1e1877080e3 0x804590856b0e11) (w 0x157c02580430a9a 0x336011805713f2 0x172a023ce5b008d 0x295c1408657033e)) (q (w 0xd44a980b881ab 0x2bc0388d5b01aa 0x1c6578804d0d92 0x19bc72c80d50069) (w 0x12d403480cd00e2 0x15c4fc843b009e 0x12c02080230086 0x6542af854d0a9e))))))) (q (q (q (q (q (q (w 0x15140078551002a 0x277c020c3a70047 0x1ac0368482809f 0x324401e88ef0cde) (w 0x35c40ca84b515e2 0x120c2778b0080af 0x11fc648803d00d6 0x35c40ca83050c1a)) (q (w 0x15c32140698c3a 0x13c590862300d2 0x153c2a8861d08a2 0x3c2af85450a9a) (w 0x12c0208023002a 0x562fc804a801f 0x2b82011c66f0901 0x1e341fd845b0e1e))) (q (q (w 0x17244e684310ace 0xa5414e8105140a 0x27a020c06b0522 0xef41108a3d0656) (w 0x35c4007880b0082 0x10621d804b0a9a 0x277a027c1c110c1 0x13c3cd40418082)) (q (w 0x202a027c1110d62 0x36c4020405798ae 0x324400780410942 0x154464840418aa2) (w 0x153464081a280d3 0x277a036c00f134a 0xd40e8806119a2 0x20f40128abe80c3)))) (q (q (q (w 0x30b44ae812508e2 0x18435084e113be 0x95c1308263079a 0x35c41e482d305ca) (w 0x41a030c03d003e 0x1c62b58ccf047a 0xfec0ff8ad11355 0x27e01e878d00ae)) (q (w 0x7442b280cf0089 0x1c44ef40458376 0x346c25a8045013e 0x1634532843b00c2) (w 0x185430d83b50ca6 0x15346b889a50a9e 0x7c473855100d2 0x18600780410762))) (q (q (w 0x2be00f811f0321 0x3c4d28a5b0085 0x4345d38b128173 0x15cc036809f096a) (w 0x15440348d71015e 0x30d42c6801f0322 0xec44d2854d00c2 0x1ca036c00f0082)) (q (w 0x99418880c50016 0x129c17281c50c1a 0x26a44bb804503a2 0x196447385510bb2) (w 0x18461a858d003e 0x1041d889a50a9a 0x277c03681bb001e 0x31a417281d0808b))))) (q (q (q (q (w 0x1b40dd80451bba 0x18461a858d0aa2 0x1041d889a50a9a 0x12c2a78643001e) (w 0xeec1dc831c8083 0xd43aa80771cba 0x71c57b86ef0352 0x5cc419801f10ce)) (q (w 0x15346b8854f014a 0x2e2a022c0410aa2 0x1861dc8c17003e 0x300c3a58e5d0069) (w 0x182036c0771052 0x2c441db806d0776 0x3fc022841d0356 0x15442a68d710a9e))) (q (q (w 0x71c1ba80690082 0x1a439d806b0906 0x102022c041076e 0x176405c40618776) (w 0xd9a034c00f09fa 0x28ea04fc5d3153e 0x1cec0e3890f071e 0x1a45108c910906)) (q (w 0x163419b88e713be 0x3c1dc89a500c2 0x1144828041076e 0x12c2a8854d1ae2) (w 0xdd4294841c808b 0x11ac42e802b01be 0x35c442181c700ce 0x34f442687b90ede)))) (q (q (q (w 0xedc2a8854d008a 0x3ec560402b8082 0x159c2868c910f1a 0xb5401a8ccf0166) (w 0x31405e8059057a 0x1bc21d807108ae 0x3c2a784550bb2 0x7cc2a8854d1ae2)) (q (w 0x1ac4015803b0082 0xac00789a513be 0x1164da80410776 0x25da02bc0570875) (w 0x26942b28a650bba 0x10401581f3001e 0x16344da804500ae 0xeec2a6800f134a))) (q (q (w 0x102022c04b0082 0x368402240578772 0xac0f9800f00ae 0x10c151402b8082) (w 0x269405d883a8083 0x10402540458716 0xac1d389a500af 0x1a40294059801e)) (q (w 0x134075804b08a2 0xe8c2a6863506de 0x14e28a85510056 0x34ec20f83190ae5) (w 0x153430a8e6d08a2 0x12c015800f134a 0x11402c80530a16 0xac0078551074e)))))) (q (q (q (q (q (w 0x2f42b1842e80a7 0x1ac4088403f807e 0xf8c5f14059832a 0x10e2030c54f013e) (w 0xffc24f804d05f2 0x1a664380510032 0x12c030812b00b2 0x1144d283a3075a)) (q (w 0x1544007802b074e 0x1b2037c54d00a6 0x1bc0a1406d9592 0x12c1d3804500c2) (w 0x1544007802b0746 0x1842ee8a6480c3 0x3c01583a7008a 0xa2c20840618aa2))) (q (q (w 0x2d4c133859480df 0x8543e840718482 0x14414084ed1cb2 0x3374485891d14ea) (w 0xf0c39086c10d8a 0x27e07b835306da 0x242c4838e590211 0x85c27289aa814b)) (q (w 0x1ff41ae80251ab6 0x22fc3e8889311ca 0xf0c1e28d5711fe 0x8e427680a50d82) (w 0x1c404f834b045a 0xc2c49f80f700de 0x10ec2a6854f0aa2 0xe6a012c44507d6)))) (q (q (q (w 0x8344b282b101a6 0x7ec4f980f30186 0xb346ab8ccb006a 0xf0c1e2820b15e2) (w 0x1841d1804b00a6 0xe9c022825704b6 0x27e2a8800f0056 0x259403b8b650735)) (q (w 0x8ec4b68a330502 0x7dc0d340af84ae 0x22405cc10d00ca 0x1a405784ed014a) (w 0x1b0448589070212 0xfac21d822d013e 0x18441f48025009a 0x3c1d380450cb2))) (q (q (w 0x14c02583ad0aa2 0x1842a7854d0056 0x13405c8e58815f 0x355c10540b98112) (w 0x33bc3e640bb8786 0x2e43ea87d1097a 0x1b04362890b123a 0xb540f240bd8176)) (q (w 0xa0430182b504aa 0xd4034894904e6 0x10ec2a780af017a 0x196430883e9004a) (w 0xe9c02283a300c2 0x12c1d68551001e 0x2be2a6802b00a6 0x15342a880b500d1))))) (q (q (q (q (w 0x2e42008068819b 0x13b405d86c11216 0x269401280af019a 0x196430883eb0876) (w 0xe9c02283a300c2 0x12c01583ad001e 0x962a8854d00a6 0x15ac12e8d930da1)) (q (w 0x2be1f580e7165e 0x33664381c11d71 0x44401d81bb015e 0x1f5c2e440cf832a) (w 0x24e423f85671536 0x1f444ad87cd0bce 0x14a401140d38faa 0x24bc2f3872d0a4e))) (q (q (w 0x22dc3d687a907f6 0x33406980890382 0x10ec2a784ed019e 0x20c42a681cb07d6) (w 0x271c09140238aa2 0x8c16a80c5089e 0x44401d856509c2 0x14c01281bb032a)) (q (w 0xe9c02283ad0096 0x1842a8802b0746 0x8e00786590c22 0x159c2e483950c1d) (w 0x21bc2f3893908fe 0x13840a180af1856 0x654088803b0aca 0x1534432854f0376)))) (q (q (q (w 0x1b40d340258aa2 0x2602036c7bb0fce 0x30ac6018d4b0a4e 0x24fc03884ed01ee) (w 0x153c185806f025a 0x15443dd854d10ca 0x149c03f406f90ce 0x2094376408988b6)) (q (w 0x295c01a40af87f2 0x224062c0771806 0x1b8c0378829015e 0x940a1806d0d1a) (w 0x21dc439810f0f2e 0x8c43287bb10ce 0x15342a786590c22 0xeb40258053134a))) (q (q (w 0xe8c00783a7008a 0x18421d85510056 0x334034402387d6 0x8c2ec8143004b) (w 0xeb402580530a9a 0x8e2a8802b0746 0x33c437a83fd0915 0xd64104893502be)) (q (w 0x22cc3e2883300ca 0xd2034c8810fe6 0x1a4185812d0bfe 0x1e8432786930d9a) (w 0x1f1446988cf1062 0x1a62de85f90716 0x7ec0528a491439 0x8b412d815b0376))))))))) (q (q (q (q (q (q (q (q (w 0x12b4097836d16a6 0x37453a8c6b09c6 0x170401a80f7099e 0x4b449f8d6f0ad6) (w 0x153c2a8830b155e 0x1f32052c43b0a9a 0x1f543e88d1918f6 0x1b1c4858a010172)) (q (w 0x294a05cc0bb0d82 0x2dac3c940bb92b6 0x2ec3ea40cd9752 0x242c48380cd0fa2) (w 0xf1404f8bb48177 0x159c03b80bb0d82 0x2d4140818114ae 0x17444d280b9006a))) (q (q (w 0x153c03485bd08a2 0x178c052804d0876 0xe8c03086530046 0x154400783a7008a) (w 0xac029804b075a 0x194c22880590a9a 0x3c1d6804b134a 0x8c2a8802b0746)) (q (w 0x13c3df86b0813f 0x4aa027c1950222 0xeb401240a59266 0x1534029804b0056) (w 0x17fc3af40258aa2 0xa4133803f1652 0x2f47008cfb0516 0x2d7c1cd803504da)))) (q (q (q (w 0x153400184e300e6 0x2d62a7843b0aa2 0xfc36089270119 0x153c1a982670786) (w 0xfc524408d8aa2 0x2d4c116825d0d4a 0x1cc059826d011a 0xd409787210fc6)) (q (w 0x15342a7812d127e 0x1dc05d403f8aa2 0xf0c01a86c114ae 0xfc0268af1017a) (w 0x2d420b843b0aa2 0x95201fc54f0a9a 0x1ce1408a5703ca 0x2f841b68b55139d))) (q (q (w 0x1cc01a8a49017a 0x180c034803f0d62 0x9409885670ad6 0x184402780a507ee) (w 0x153c04f8659153e 0x12c02989a50a9a 0x3c1d38045075a 0x10ec2a8802b0746)) (q (w 0x2492012c02300c2 0xfe1fc86ed0b52 0x1ac43b880ff09a9 0x269c01f84710e96) (w 0xfdc0a1806d0d16 0x2194430854f009e 0x43c2a6800f134a 0x1e5c2a887bb10ce))))) (q (q (q (q (w 0xfe01583a3075a 0x1b8c03780891051 0x1534432806d0d1a 0x153c06288670f76) (w 0x5f405780590aa2 0x43c3cb803f07da 0x219c430887710e6 0x10ec01180250f76)) (q (w 0xe8c1d6804500c2 0x15342a78551074e 0x14c015800f134a 0x3e01583ab0096) (w 0xd7c3c9801f0f2d 0xbb4115402386b6 0x8c3b24025947e 0x359c19582a28047))) (q (q (w 0x1dc2015c6990086 0xfe3b2877d03b6 0x2d7a022c1d30f45 0x23c015404f92ca) (w 0x174c39b8be28057 0x16600d804a80a7 0xfda030c2691c75 0x1442034cb911926)) (q (w 0x155c054406d806e 0x153c077406f803e 0x7c39d4073803e 0x23603980348113) (w 0x23404fc0a70421 0x22600f80890fca 0x226044801f0285 0x23600f855712c5)))) (q (q (q (w 0x1d0439e829f0ead 0x12a052c7530eaa 0xcac0fe405180a2 0x15c467d807114ba) (w 0x102c29682cb0af6 0x1c62a78001003e 0x102c057cc290095 0x3372059c0510496)) (q (w 0x12c5398a750752 0x184c1b2800704f6 0x1f8205ac6250006 0x14e41b281830752) (w 0x1894002800319f6 0x5b405a804b005a 0x29403c8030816b 0x17042f88a49027e))) (q (q (w 0xc63c7803504da 0x3dc0188b3514e9 0x5dc0018389127e 0x297450580050616) (w 0x33ec00f8001016a 0x27c0598cfb0656 0x155c2a7808d00a2 0xc600180050112)) (q (w 0x16d42f985bf1a09 0x99c50581770b72 0x33ec185803114ba 0x2cc05a804b0052) (w 0x153c028809f0002 0xa6002801f0aae 0xc6133832b0711 0x6340c98d690181)))))) (q (q (q (q (q (w 0x16fc53a85ef0306 0xc00f84630b8a 0xa2c67d8097000a 0x5dc2b980310aae) (w 0xc2c2a7800114ba 0xa4002801f19f6 0x2bc03840318096 0xc6018824b0816)) (q (w 0xc41228cf900a1 0x33ec02540298052 0x30841d481828063 0x21400180050aae) (w 0x18940188365000e 0x2abc02540318052 0xc601885790afe 0x2d82038c55300ce))) (q (q (w 0x100c28c407986c6 0x1a5c292803301e2 0x1e42738007047e 0x154c2ab841b0216) (w 0x6ec0468097006e 0xce08e8071003e 0xd7c241894f0001 0x379a01bc06b06a6)) (q (w 0x175c57a8001011a 0x14044854f00e2 0xc1457740798006 0x1e405b408d8656) (w 0xdc2e989f9011a 0xc4044818f00d6 0xc025854f0036 0x1e3203cc051000a)))) (q (q (q (w 0x202c2cc859b0a5a 0x1ba044c06b00f2 0x2aac4a940338066 0x3652037c35f09de) (w 0x254c1e38035057a 0x13a4317872f0d96 0xdc019858f1ae2 0x1cec044854f0036)) (q (w 0x7c025880b00d6 0x154c014403380f2 0x14e2014c0710066 0x5dc019c0e101ba) (w 0x8aa01bc30b1536 0x24fc07084c1147e 0x17143f1839b0512 0xa421e845f0426))) (q (q (w 0x6c01b856b137e 0x20ea038c30b0032 0x5ec197893f140a 0xc2c4df847d01b2) (w 0x1f5203cc00b0036 0x1e24044c8d3053e 0x1df2046c8c311be 0xd7c011877b0e72)) (q (w 0x1e3c046899b0196 0x8e05486110c2a 0x8a046c48f1585 0x45401a8073075a) (w 0x1e429c8b5f01ee 0x153c2ab801f1ade 0x6c038830b0032 0xb0458e40238066))))) (q (q (q (q (w 0x124c1f684148067 0x59c0968ce70982 0x24ac14e80550066 0x8c1098e9b050a) (w 0xdc2b5807107c6 0xc2c00d89bf0032 0x42011c04b0052 0xd3411c80338656)) (q (w 0x644df827906a2 0x153c0644055861a 0x8c033802914d6 0x154143821f044a) (w 0x26bc0258023061a 0x4202ac0230052 0x9640194071927e 0x176c4df8351069a))) (q (q (w 0x26bc18680190b96 0xce014802300aa 0x117c19580250711 0xd441a68a6b04b2) (w 0x8c0338029003e 0x644df856b0066 0x8c01489af061a 0x2ad42ed8070804b)) (q (w 0x26fc00c80250b92 0x8c02a89af061a 0x30b2012c04b0052 0x1bc3c685990482) (w 0x2a4241878f15ba 0x153c00d80011ae2 0x14402580670aae 0x7c011873b00d6)))) (q (q (q (w 0x174c4058033806a 0x2ad424c85c70042 0x14421e804b0046 0x30c44054021804a) (w 0x120c1af8add00ab 0x163c27480350002 0x12c00d8d710a9e 0xd4c4b5406f80d6)) (q (w 0x202c182859b069a 0xa642e885d3001a 0xa0c15b85cb057a 0x13a403780a11cbe) (w 0x6c2c78d711682 0x15ac3c685570a9e 0x1cec0c7843d0042 0x94025805100d6))) (q (q (w 0x31e2006c023003e 0x159c15e822d1286 0xa0c24c82b70576 0x232010c59b0142) (w 0x183424180258c22 0x36c038c0dd022a 0xa42e88021135e 0x12c00d806b001a)) (q (w 0x153c2c78b4100de 0x8c028873b0aae 0x2ee40384021803e 0x12c00f873b135e) (w 0x10f457e407180d6 0x84499807100e7 0x12c00d800d0052 0x153c2c78b4100de))))))) (q (q (q (q (q (q (w 0x8c028873b0aae 0x18740084021803e 0x374307860d035e 0x24cc03989af1772) (w 0x844058c3b0ba6 0x34014878d00de 0x144025818f0e76 0x8c2a7858f1682)) (q (w 0xbea008c557003e 0x15ac5188a23002e 0x10f403840219bd6 0x340148933165e) (w 0x153c2c78b410036 0x1440088557003e 0x36ba006c0230096 0x1634019823911ea))) (q (q (w 0x84405800d0bb6 0x6c008856b1bd6 0x1440258023031e 0xc0508bca801b) (w 0x2f541248d868023 0x164c1338cc68043 0x10b413485ba8047 0xfb44f684268053)) (q (w 0x84c05189128067 0x1c6182817680df 0x1ce1fd84e9098d 0x1e601680271291) (w 0x27d2046c4ef0721 0x11a04bc21f04ba 0x46c5df4047928e 0x29614a8d1c813f)))) (q (q (q (w 0x343a054c5ed0dad 0x29612382b5014a 0x184a04bc0970be9 0xeb402e40b3848e) (w 0x2d61df803f807e 0x318205bc5030095 0x1f3205cc3e307be 0x1edc3e887d500be)) (q (w 0xa7c419405f8ece 0x1e14081883c8177 0x2ee05d87b6817b 0x1572060cc2d0095) (w 0x12d2062c47b126e 0xf9409440c98a9a 0x183c02540cb9a76 0x33e23c888c819b))) (q (q (w 0x2af2069c97b0095 0x2e8a06ac71505f2 0x2dd402540d985d6 0x37e1d1887681b7) (w 0x39c2075c9f90281 0x2c002801912ca 0x3b6007841a8017 0x6c077c00d0ab1)) (q (w 0xeac02040f1801e 0xd54433864d1086 0x13a427588770ee2 0x3c434886d09c2) (w 0x219a020c01b10ca 0x3c441480410652 0x1e5c3dd800f10d2 0x4c2020c01b10ca))))) (q (q (q (q (w 0x124c01083f10bda 0x5dc5dd8c2d1c5e 0x6c0028c6d0492 0x168c2c640218ad6) (w 0x15ac00d85a5026e 0x5d4258802a81e3 0x3e600d86151cda 0x1f6c2ca81030cf9)) (q (w 0xdfc270835304b2 0x50402180cb0b4e 0xbe407c860707fe 0x64033830b009a) (w 0x15cc07c401b8036 0x3844000401b8036 0xb54167822a8197 0x3ee4e6804a81f3))) (q (q (w 0x204415581030eed 0x416182804a81ff 0x12a084c6190095 0x1824025410b8c16) (w 0x4462b5804a821f 0x12a08ec9650095 0x185c025411f8c2a 0x48e3f8804a8243)) (q (w 0x12a092ca730095 0x1a3c025412795f6 0x4be258804a8253 0x12a073c0e70095) (w 0x34ec02541319ade 0x4fe5b4804a8267 0x12a0a1cb4d0095 0x3764025414782ee)))) (q (q (q (w 0x54e64d804a829f 0x12a0aac2f50095 0x10d4025415f8b4a 0x58e15f804a82c3) (w 0x12a0b2c8370095 0xfcc02541018202 0x5a653a804a82cf 0x12a0b6c58d0095)) (q (w 0x114402541719cda 0x5de260804a82e7 0x12a0bac1750095 0x23c025417b8ab6) (w 0x5f60cd804a811f 0x12a021c0430095 0x1c4025412d825a 0x1a6034804a80e3))) (q (q (w 0x12a015c02b0095 0xdc025404f809e 0x616661804a806f 0x12a0c6cddf0095) (w 0x8402540418082 0x3c6078804a8043 0x1aa00dc01b0095 0x2e62025cac106b2)) (q (w 0x63e001809d0506 0x6461888cab028d 0xae20c9ce431189 0x65611e82d50132) (w 0x74c41483a31581 0xec465741978f26 0x6661da89e11746 0x76c0cdc00f1069)))))) (q (q (q (q (q (w 0x67e0e1819a833b 0x3c18b83b71051 0xeec1dc8b8a8347 0x1fbc3ee41a58076) (w 0x2641dc81b901f2 0x3e440e8b8a834f 0xcac5b041ab9072 0x5e40d980f30356)) (q (w 0x6940008099034e 0x20e400781bb0346 0x20a40cc87b682f3 0x5e43c9819d033e) (w 0x5e40cb876c82f3 0x7842a88834832f 0x5e43b683b71052 0x7240cd4197832e))) (q (q (w 0x5e43b681970f6e 0x20a40f1819a82f3 0x65e0bc8747076e 0x65c3c981d90335) (w 0x1ee20bcc1790e8e 0x2134427884b0652 0x65e19b804d0f2a 0x666625831506c1)) (q (w 0x1120cdc4231799 0x3314434404583c2 0x33201fc03f008a 0xcd452680f501ae) (w 0xb1473f40d78972 0x155c3db40f59aae 0x28c57f87f6833b 0x654627419f813a)))) (q (q (q (w 0xf9c2dd80ce832b 0x1c1248276819f 0x309a002c0050012 0x28c04e82af0426) (w 0x45a004c5570aaa 0x2a9428c409d8146 0x15fc2bc8156822f 0x1fda0d1c05907ea)) (q (w 0x2464b180910dd2 0x38cc03c85c30cb1 0x118c221854f0002 0xbc01680030162) (w 0x30cc0068135004e 0x37424984ab07e2 0x132001c5570aa6 0x3dc1fc84db0992))) (q (q (w 0xecc604402788fe 0x68c1fb402d8346 0x1e0d18006805f 0x2db203cc1a3161d) (w 0x68c56f40b18346 0x4d60d18cfc81bb 0x20ea0d2c1a3112d 0x68c17141a78346)) (q (w 0x6be0d185888357 0x297a0dcc1a31565 0x68c11541bd8346 0x5b60d1816c837f) (w 0x5a0e0c1a30a1d 0x68c3f040178346 0x15e0d18056838b 0x1a2041c1a30105))))) (q (q (q (q (w 0x68c07840698346 0x3e60d180f881e3 0x2202002c1a30009 0x43450841a38c92) (w 0x193444041cb90fa 0x28fc1d281c483a3 0x1dca0e9c94914ae 0x1e640e981dd053e)) (q (w 0x2dc43f38077108a 0x223c1ec83d500fe 0x1bd44a388810346 0x154c43e810d1c3a) (w 0x7401681dc83a7 0x1e643b983af05d6 0x70c0e4885f0e9a 0x760e981cf039a))) (q (q (w 0x684016c0590ab1 0x760078885003a 0x3020e1c1d11089 0x57c07881af03da) (w 0x44409b801d0f7a 0x760e181a3111e 0x25244228b711101 0xf641ea807f00ee)) (q (w 0x3c64a481c280ff 0x1d340e6854f1109 0x8b403f80f10136 0x1bd44a386bb1a9e) (w 0x155c3de810d1422 0x2df43a640f190fa 0x116c2c2807b0b32 0x284437886e31276)))) (q (q (q (w 0xf6c1eb83d5021a 0x1ee00e888b10fa 0x24ec09bcb5d0b09 0xf5450881af8de2) (w 0x73e00e888b07b6 0x6be1ed83d5035d 0x226c730859f0379 0xf4c2a8888509d2)) (q (w 0x294409b41bd89c2 0x6f403b845b0dc2 0x6bc26183db07ae 0x40c3b983d507b2) (w 0x21e403d87bd039e 0x74445887d01e2 0x37c4153407b80b2 0x4de422838d01e3))) (q (q (w 0xcec09b80eb1461 0x162c38a86710d76 0x20341ea83db045e 0x3ae00e888b00f6) (w 0x19c4075826d01e1 0x2034117858b0e2a 0x222c1ed83d500f6 0x37c44a5407b803a)) (q (w 0x8bc2c587150ce2 0x222c1ed83d501d7 0xcdc6d140f1803a 0x18fa09bc281003a) (w 0x367c1e981af81ba 0x48431e41bd8502 0x3740de85ab005e 0xd641ab889b0ee6)))))))) (q (q (q (q (w 0x367c09b82db10be 0x3c44068281005f 0x37603d835307a6 0xd5c44d81af0ee5) (w 0xb6c2ea885f06b2 0xd4c1e985f50bde 0x11bc44240f180f6 0xccc44d87731b32)) (q (w 0x1d34673835906ae 0xb5c16e827310be 0x1b5c05482d105b6 0xa0400e8353066e) (w 0x2032054c07b01e2 0x37443c80a901d6 0x7444583db07aa 0x2844081877281bb))) (q (q (w 0x3ae02c881110fa 0x1dcc1ab80d910bd 0x1f43de874d1022 0xd4c1eb845b1a96) (w 0x8bc2c58713131a 0x222c1ea83db101a 0x12d4508407d803a 0x21e42ab805903ba)) (q (w 0x162c38986b300fa 0xf6c1ea880d045e 0x1ec00e888b066e 0x2a40178878803b) (w 0xf4c06e826d003a 0x3aec0e1807b06a6 0xf6c1ea8a26803b 0x1c4c35980ea805f)))) (q (q (q (w 0x222a03dc80d005e 0x1ee19b807b029e 0x68c4478337029d 0x1acc02c81ca80fb) (w 0x1f4445802f0e26 0x68c447807b0f7a 0x1b2c651402f901a 0xf6c1ea8ae10e2a)) (q (w 0x1ee1ac801d1126 0x10cc3b9825900b5 0x166427081390182 0x42c308862b0c5a) (w 0xcfc19d80f705f2 0x24740dd8111066e 0x4e43b9405b8cd6 0x9c17c8159067a))) (q (w 0x184427081610216 0x19ac4d3862b0c5e 0x6ec0888337123a 0x30401185990052) (w 0x1b1402d822d015e 0x7444982c50782 0x1ec445811106b2 0x9e447880d1136))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15033811097),(1,14161666199),(2,72846303838287613058605191),(3,98967590600839),(4,8523192995405796360335),(5,128655881101459),(6,1695927),(7,225),(8,8486434621845811880075),(10,115),(11,98967926169768),(12,1917106),(13,2040042),(14,16173785143),(15,1581239),(16,71032915225965307861786759),(17,9150666051479267647654),(18,606658326991625831150218641433),(19,74959820760463058259075105),(21,16711909592),(22,15034073246),(23,136900875149367),(24,963884132261617799),(25,60755865068537200627622038),(26,1425454),(27,124259176767671),(30,837756402578743323),(31,1008911880117485601),(32,105563720745024),(33,16711876777),(34,1008892082800304153),(35,71949232101156084782168396426920534038),(36,96218407903247),(37,102266795728953),(38,14362787926),(39,71031550081329411241623686),(40,1917111),(41,1085496717980967118),(42,581888037979357326838063366176),(43,136903694647468),(44,215),(46,1008911882130751521),(47,5030631862444421202007187568058398),(48,128102769434758),(49,1040432130579177622),(50,963870381855465495),(51,2039994),(52,1058472920589369538),(53,1523832),(54,65288156192370657376477319),(55,579424551788798115483334361226),(56,1017931175812309138),(57,103367622153040725921095702),(58,8264929567876005888033),(60,75264487762129319485833410),(61,4464575973437332709423),(63,5801351031359471189000619332730911),(64,15705006144),(65,1085496717980844212),(66,12550856883),(67,59848285179034902077702279),(68,9150296695278270079001),(69,1582191371073917348503010435743750),(70,12618117929805699014681),(71,16711909549),(72,554659706595276793534137548833),(73,8486511197881273352294),(74,1008911880117420065),(75,8892384588107202551977),(78,1040427732599824519),(79,8523224525002308313241),(82,8523418179786486702250),(85,10671095898),(88,1085496717376848066),(89,1040434330609311919),(90,1008889883777048600),(91,136904970092726),(92,129205704024239),(93,6715326464903554187289),(94,8855256894083166822423),(95,1916992),(96,129208187412646),(98,106391228158818840012849184),(99,849263441162063704976221536281),(100,1013409982320934935),(101,8265105202213823848591),(102,15168323762),(103,1117024662070820966),(105,16711827634),(106,1616890676207992854),(107,134705342283925),(109,102815746965651),(111,136351992184896),(113,6641625099887354978334),(114,304924905965468774488509382595634906923144),(115,8671014676764995207368),(116,36573216146142265327476761),(118,105563720744993),(119,123159665107102),(121,96218610016391),(122,4169450606597081784352),(124,810745251450986638),(125,129758144553130),(126,12550840499),(127,7600842272119907082263),(128,1121528264047075497),(130,12282405043),(131,614090803558139187331616596134),(132,16712114357),(133,16376414386),(135,16376414418),(136,15772475619),(137,716158662683549838),(139,596756922666754781139208569008),(142,873801144060690566),(143,2040053),(145,1121515066820493479),(146,102816619479190),(147,101167351980179),(148,1058461374576181294),(149,1917123),(150,1058448729051619497),(151,15168381141),(152,134154512982199),(153,16712007864),(154,6899911046515666509959),(159,136903292051637),(160,15235244200),(161,15168135349),(162,100617462104214),(163,124259176693906),(164,100617193595030),(165,1058442131310518414),(166,12618117929806504124441),(167,136904970133686),(169,1121525515335098537),(170,7896048737845358248074),(171,134155586945236),(175,1851573),(176,134156191064274),(177,75263971208255959467368600),(178,1121528264047132839),(179,9187518983037898817705),(180,102816619511962),(182,117659825176744),(184,136904366014676),(185,1999043),(186,16376414429),(187,1720501),(188,12214255649),(189,6899906536317224304774),(190,8671010159419190534312),(192,8670987641421523443881),(194,100616455315603),(196,70729798318347156907442311),(197,16376283314),(198,8671010163818981802118),(199,8671005642625087955083),(200,38884259772932678120481605403565940882),(201,1117015858930720855),(202,72544072581559382269304991),(203,554661821994100195746759786551),(204,72846451646437280171016364),(205,127008157278374),(206,113811667730462),(207,67706930236360894014677025),(209,876611),(210,6899906536868456636566),(211,6899893026069574566044),(213,132506923204753),(220,6899915548466227757198),(223,810744151738220686),(224,842272098110136459),(225,1523779),(226,98967590600871),(229,1540348724801626143),(259,9150449853955188408377),(263,873792345753075846),(265,124804368777350),(268,873791246241448070),(269,873793445264703622),(281,136903694672053),(296,8486322025807343861928),(311,864776896872423488),(315,72844938756707060769087634),(335,436899197472727065),(345,1058470169796796589),(376,1040455770481967273),(381,16175161520),(393,1117025214175879373),(416,8670762414705407221850),(457,12953305118),(498,1121524965713928361),(511,15704965174),(516,12618009843414642122777),(519,1035945575865450695),(525,1008911880251736097),(530,1974445),(541,16107970638),(548,1950094376537677849),(577,12483493912),(579,1589801458478759958),(591,16644915320),(602,963870386419859479),(605,1544765462205054998),(646,100616656593031),(670,247616118703174372530829410332),(697,15705358563),(698,206716307021912),(699,932341891634372743),(711,15033909344),(719,136905372328105),(756,86744892178370621763682336),(765,222109201236019),(766,132506654728361),(767,463043376061025054576750100511),(777,102816686727334),(785,16711876789),(786,1121499123834757255),(801,13825949774),(814,4464580488031405129753),(821,3449143),(831,3547417),(842,963869287847886934),(857,3514711),(861,3547447),(863,80273610948675),(869,3547457),(873,14942313105852063088706),(882,6678473543791827665040),(886,8486466157489234174016),(891,123155839189050),(892,39881383643388025501506792008601681967),(896,3514721),(914,8265118743802991411374),(924,3579078226246335963158),(925,12886425664),(948,810742502202212376),(954,106115020226720),(966,15436562534),(967,1117015867252736089),(985,1896081970556502072),(1004,1058448728715944075),(1005,15704719384),(1011,86441553801710807428620317),(1029,16107651184),(1035,131955221282913),(1067,1121528814138876073),(1142,55616491367525793297227912),(1155,3383655),(1157,3383583),(1166,3449209),(1171,3383599),(1181,3481959),(1183,100617260703894),(1187,3547423),(1188,1058448728514674830),(1193,11806425149669892284448),(1210,16175161576),(1214,11142342363015744405542),(1220,15705309280),(1228,3383607),(1231,19647073926779507122053142),(1233,136905574195369),(1235,3449175),(1238,3383639),(1239,102264380407942),(1240,26296202859679909463449626),(1243,711652313672663073),(1245,9150593972441799458873),(1249,842260551895662682),(1250,1058448728581857446),(1251,1062978718233223343),(1257,1022417731398590602),(1259,1085494517078286505),(1261,101167352160422),(1263,1917114),(1266,15503745190),(1279,132505715417264),(1280,3481969),(1282,15772237997),(1287,1035927975893524519),(1298,13872496542762075086873),(1302,927838287778627662),(1305,1058448728581857422),(1307,1080987066475610142),(1309,2398328961401299927062),(1311,11745468558),(1312,96218677321870),(1313,16175136817),(1323,1058448728514699406),(1328,13872496542762007986201),(1331,1121515067424448672),(1334,16926990787607296603275286),(1339,15839469781),(1341,8486186851289478258712),(1344,8892123369431062618246),(1348,12986944727638752886809),(1350,136905573990569),(1351,12987052816778924843040),(1353,1121528813870031001),(1366,9150593984536695742522),(1368,869290946692645017),(1371,1085468127255666827),(1372,299615645461891771489036132384),(1375,26599578080272879938953242),(1376,12483739702),(1387,6899901992032109551670),(1388,10551929453568162258970),(1392,13208413754460270772294),(1393,289712427268365160154757873716),(1397,7084369463005371957271),(1400,1116998272919207993),(1412,12618009843415447429145),(1429,9187352347652193116329),(1440,864793393640513569),(1444,1116992773347090489),(1445,1121523865061089449),(1448,544988887400325145),(1453,1085468127255675049),(1455,1058448728716075162),(1461,10551929453568162258958),(1463,1117015867454570701),(1476,102816485294234),(1482,1085463729074946190),(1483,119311374639250),(1497,571996609764109550677930729494),(1499,6899906535768877908119),(1504,7158124910807975280774),(1506,864774697849143329),(1512,279794095952418218034696757270),(1518,1080977173152276544),(1524,12617969311018801094687),(1533,129207784399021),(1535,864777996384026657),(1536,1022419930287661190),(1538,864770299802632225),(1544,96768768655499),(1546,7158178969948368552070),(1548,824256600088977543),(1550,571996609764109550677863374870),(1559,101716571013289),(1560,72846451146479989051293728),(1562,16376365229),(1565,16174669997),(1572,1121502421832769696),(1582,62568405207193859814269073),(1584,1058470170803527855),(1587,1058448729185837225),(1591,96768768532615),(1600,132506923532469),(1601,136905372786861),(1603,15704768542),(1608,12483543070),(1610,136905372475561),(1619,1058472916629209118),(1620,128104850071694),(1627,1008925627905581208),(1628,8855473083357954695207),(1635,9150666051479267508390),(1651,124806650757288),(1658,1085463728873529489),(1683,824254950418882710),(1720,14362820694),(1753,1693488165703065656),(1760,15237276345301798739990),(1805,75264229273503114548084790),(1812,108202661326189092844003375),(1814,26296534905579584641818650),(1828,3210026233041166532633),(1829,8597191663976556691608),(1879,16108044400),(1885,1916995)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2083950 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1744085839501f5 0x224c31585eb0c22 0xa6088889b003a 0xbe407d86530215) (w 0x8b44be833b04da 0x280401485990182 0x1b1c4938999123a 0x9c1e386c10d8a)) (q (w 0xd6403d888b0222 0x217c162802f1136 0x68c447801d1126 0x11b44424027901a) (w 0x70c1d180268053 0x73404d874c804f 0x6c442807f1292 0x226c11680670a9e))) (q (q (w 0x251c49d8ae10b16 0x1ef40e586f50de2 0xf542a9887d0aae 0x224c445802707b6) (w 0x15443de402f803a 0x1534014405b8396 0xbc43c801d1126 0x11b402d88848053)) (q (w 0x21e400e88930d66 0x13a02dc029005e 0x63c05186bf02fe 0x1b844d381cb0f7a) (w 0xf5c4a4807708b6 0x21e4013833707a6 0x8b401481c3005e 0xf6c02d87130b16)))) (q (q (q (w 0xa675d888b07aa 0x2fec17881c5198d 0x444140814f0286 0x7419b81c3005f) (w 0x760148ebb004e 0x24fa013c2d70571 0xe9c67387d913a6 0x2141d580370ab2)) (q (w 0x34028864d108a 0x3c440801d1056 0x1240d4401d80b2 0xa63658947078e) (w 0x9a024c3a310d1 0x18940034027847a 0x9ec09a820e800f 0x2e240df405b850a))) (q (q (w 0x1ee1408a57147e 0x15cc093805b176d 0xdbc309834d1386 0x2140b38007006e) (w 0x220c10f822100b2 0x1c2ff87c4800f 0x4b443388a1006a 0x19c00f800d010a)) (q (w 0x11c3bd40078036 0x156426385150dea 0x1384459845907f6 0x96409940478342) (w 0x169c060405b84ba 0x1f14064804680fb 0x11e2a8843b0a2a 0x1fe4198a0f17a1))))) (q (q (q (q (w 0x1dec0818c67006a 0xdbc1bf88671066 0x16c03e813306f6 0x16445980670036) (w 0x40c06a818a8153 0x283c3bd84a70b0e 0x22cc01a80010e4a 0x159c41988cb00b2)) (q (w 0x17940238631016e 0x16403e80071196 0x98c4e285b10b32 0x19c00d805b0152) (w 0x1e10f822100ae 0x283c0818a43133d 0x11e3bd88671066 0x22cc023836f0265))) (q (q (w 0x233c64a85ad00b2 0x3c0008815000e 0x11c42b801a808f 0x233c2cf8007119e) (w 0x15443e24007800e 0x1dec5e281c7118a 0x264061404790ce 0x301416a803b8076)) (q (w 0x11c00788c517fe 0x15e00381bb1892 0x2aa02dc00f0001 0xb943aa89b703be) (w 0x1dec023837b07a2 0x1c0dd805700b6 0xf441318132800f 0x19a023c1bb06f6)))) (q (q (q (w 0x11c007803f075a 0x32c04880ac808f 0x304415c8c6f033e 0x564068800f0002) (w 0x18fc134826302b6 0x87c02c8a670246 0x15e023837f0376 0xb403a82d518b9)) (q (w 0xec02dc0010376 0x15c28a81bb0002 0x78c3a7403b808e 0x23b203ac88710c2) (w 0x40dd819f036e 0x2f04141819080fb 0x2904089823b182a 0x87c11080590572))) (q (q (w 0x1f403081328123 0x1d459580910146 0x16c1bf803b012a 0x14540dd80011892) (w 0x52201dc04700ae 0x21c10c40618236 0x6c0a9818f081e 0x1d403e811300c2)) (q (w 0x95c16a8261012a 0x312402d85570076 0x15c28b85150002 0x1640dd804706fe) (w 0x11e0da804e8077 0x167c0b289c500cd 0x400d815306fe 0x15c16b810080af)))))) (q (q (q (q (q (w 0x3c000801b02a6 0x16e1d1806680af 0x1860b183e50265 0x146c25789a300f1) (w 0x5cc0218cb70336 0x3c0308259023e 0x5c2030c05900ae 0x15ca03ac059025e)) (q (w 0x186021807500c2 0x20a413784871511 0x1e6434877115d6 0x266419d8e4914f5) (w 0x157203ec3c30d82 0x1c0403e883515ae 0xeb403c83c30d92 0x30bc026812900ce))) (q (q (w 0xec003835306de 0x5cc03484e100b6 0x15c0078cb7023e 0x29dc2e083ed00b2) (w 0x34c17c807500c2 0x386a03cc043094e 0x88407a87851c92 0x1be203ec599043e)) (q (w 0x104137846d0aae 0x13403e886910e6 0xec03383ad010a 0xbe42e884e100b6) (w 0xad4094813301a6 0x1a4080807902ca 0x15c0078cb70162 0x170408f817300b2)))) (q (q (q (w 0x129c030807514ee 0x28b203cc3ed0086 0x1adc2ab893b1c52 0x2f414f833f0fa2) (w 0x236c4798cb9107a 0xbe4069407d8f0a 0x2664262833d08fe 0x38a407f4091935a)) (q (w 0x12d408185570f02 0xa8402c804d0122 0x6744174091920e 0x20d43b6846d053e) (w 0x1344a986c10122 0x155c5ee409180b2 0x21a43b8829f0f76 0x1342b3807d0122))) (q (q (w 0x319c033407d80b2 0xd4c1b7807d006a 0x1e428d84290266 0x16f405880690202) (w 0x32dc0b9807500c2 0x164021811f09c2 0x3c02b803b000e 0x1f642b9400780b6)) (q (w 0x16401b808502aa 0x32a42ca403b824e 0x2dac263807707f2 0x1c1437e8947135a) (w 0x2b8a021c10d047a 0x15e00e85330a62 0x602023c0a3008d 0xacc0b68a5708be))))) (q (q (q (q (w 0x16e02c815f18c2 0x4440608db30215 0xcfc17c822d0032 0x186335891d067a) (w 0x3202034c1050289 0xea40b6405380a6 0x184a03cc059074a 0x1f61b78b4b04ba)) (q (w 0x1ea029c0530105 0x2dac56c807702ba 0x1ee088801880ef 0x3ba041c2470309) (w 0xc6c02b409180b2 0x247437e862d0aba 0x26c4345890b0832 0x14f204acad9157e))) (q (q (w 0x743694099803a 0x7600e808a8153 0x106a01ec1a10079 0x2e4095408b8a9e) (w 0x84c1ca80cc8157 0x2b64d7820f07c2 0xae2055c0ab135d 0x97c00b40af81f2)) (q (w 0x163a00bc2b90576 0x8c400e40b19682 0x16408f878e803b 0x188c61a8768816f) (w 0x5040ba40b9951a 0x2a3405c8483017b 0x1643c780b709c2 0x2e608f80bc816f)))) (q (q (q (w 0x1f41198695011e 0x1e3c02c804d1ae2 0x2dc275805909c2 0x2e4015407d8b1e) (w 0x1384003807d0057 0x1f600780590f1e 0xe22047c4470131 0xd7c39d406980d2)) (q (w 0x15204cc06b003e 0x14402ac64308da 0x7c04c873b0aae 0x26603e809100d6) (w 0x274c01d893f00d1 0x14401dc7d90222 0x16401b8085003e 0x21400f803a80a3))) (q (q (w 0x26201dc059006e 0x30c2028c09100a2 0x11fc098406986be 0x1cbc0a68a610c22) (w 0x2661af84490dea 0x164041807102f9 0x41c2fe81110aae 0x91c2ab80590222)) (q (w 0x11fc012816080e3 0x1f1a012c35f01d2 0x22d42c780990076 0x7c43488df00b2) (w 0x146028898900a2 0x55a02ec01f00b9 0x16408880e707da 0x17402840998aae))))))) (q (q (q (q (q (q (w 0x7c028803f075a 0x1640128ca680a3 0x5bc0b5801c804b 0x11ec56c8b6b0cba) (w 0x21342f4807f0b36 0x30c414f88cf0fe6 0x940498ac11922 0x5401684b508b2)) (q (w 0x1640268b4900d6 0x15200ec07d00a2 0x2d24035801d0aae 0x12ea00ec05100fa) (w 0xfe456c8409071e 0x4440308c1d0d16 0xcf2012c35b0206 0x1cbc39386bb1b82))) (q (q (w 0x109416d819880ab 0x1862cd880a80bb 0x18bc2cc834100ba 0x2134012809300aa) (w 0x1f402c8393053e 0x2eca012c35b0206 0xfe43c680558222 0xd6c081840900e6)) (q (w 0x17ec23280a880bb 0x15742ba8a250946 0x1bf4393813b067a 0x1bd44d6867f0d76) (w 0x155c321846900ba 0x2b04081835b004a 0x1f400e806b0e76 0x277c02c8051009a)))) (q (q (q (w 0x960888052803b 0x2984190842100ad 0x4ec09e855d0aea 0x26b433f86fd0e4e) (w 0x14e08184090dea 0xd404d80e31465 0xd202bc05f146e 0x233c2f48ab900ee)) (q (w 0x1540498057053e 0x1a420483a707f2 0x12d404480bb018e 0x13400a807d005a) (w 0x2d2400e838b00b2 0xe9c0d5403580a2 0x11bc236876311fe 0x30c441e40579162))) (q (q (w 0x2d4202fc82f08da 0x17c0638b090a42 0x1f402c804d0716 0xfe402a88ca80bf) (w 0x40c063840900e6 0x15c02f88a11066 0x5403e80350aae 0x741c58059009a)) (q (w 0x28ea01ac0511692 0xffc00c810305f2 0x1445a48059009a 0xe8c3dd4019806a) (w 0x15e1d18866806b 0x1440268035053e 0xd600c801d00b2 0x1bb202fc3a31051))))) (q (q (q (q (w 0x14c1fc80550746 0x13402f810306b6 0xd42ab805700b2 0x7400c80df002a) (w 0x20201ac07d00a2 0x6601a801d0032 0x29b434585830f65 0x228c2ab87c715b2)) (q (w 0x14a402a88d707f6 0x31c04684c507f2 0xd6c46289890c9a 0x6446f88350206) (w 0x144026801500fa 0xe84035401980b2 0x7840ea87b110ee 0x1843c6401d8032))) (q (q (w 0x18442cc809912ea 0x26b43938a250c5e 0x32442ab864300ba 0xeb401f403586b6) (w 0x1f400e80350746 0x164028804d02f2 0x78405f80190392 0x1bdc022401d8032)) (q (w 0x23142c7864d0092 0x660078019003a 0x1d9432683ad0edd 0x6403e877b0e72) (w 0xd66188784803b 0x156400e800d0969 0x643b380590efa 0xec241401d801e)))) (q (q (q (w 0xd201dc019003a 0x1df43c4807d08da 0x1ddc3b88551016a 0x2bc400c801d0aae) (w 0xe8c241401d8076 0x643ed8019003a 0x129c725863a8033 0x19c09f86230656)) (q (w 0x3c00c810900b2 0x5b41d58066803b 0x64003801d00b2 0xa4116833e8033) (w 0x281422f8a3e803b 0xd61b880b28053 0x6fa01dc2d7012d 0xb6406587750296))) (q (q (w 0xfe00c8ab100b2 0x64123836313b5 0x1265498018808b 0x146413819710b9) (w 0x2adc5ad81150159 0x14e00c8d270a1a 0x340258e2d1581 0x1646b88041007a)) (q (w 0x1aec00e400d805a 0x9c23089d6803b 0x2fa42918a8e804f 0x25400e86f50e0a) (w 0x21741038aad021a 0x213c413884310a2 0x35c400c8001002a 0xbec01d401580b2)))))) (q (q (q (q (q (w 0x16461d816d05ae 0x24432680148077 0x106424d808e802b 0x1c142638be9151e) (w 0x64c1ac801d0dea 0x2314419806511a6 0x400a8867118e 0x61c02c8d710032)) (q (w 0x5b2006c091001a 0x1c02c80491906 0x2c4033800c802b 0x761d8800d9922) (w 0xecc0f88ab102d9 0x6401d8000807b 0xfa020c01d0077 0x11ec3aa80bf03f2))) (q (q (w 0x64000864d119e 0x7c0288041077e 0xf42c78059001a 0x640008059003a) (w 0x5b2006c067001a 0x14c04189e504ee 0x7602c8247008a 0x342ab802513bd)) (q (w 0x277c088815e803f 0x30440048016804b 0x27c041802300de 0x2600c8071048e) (w 0x5f4010823d0319 0x7c00489df00b2 0x40068557004a 0x12a40bb40098032)))) (q (q (q (w 0x2464083130a96 0x2601d89df0772 0x240068557102d 0x5ea004c0670b1e) (w 0x5c05281150142 0x2140188613024a 0x1641238045006e 0xeac0d3400d8032)) (q (w 0xb401383a7002f 0x7e00c80010012 0x22010c3a70011 0x32c0574017802e) (w 0x8e00c800100b2 0x127c27480430189 0x8c6438eaf07fe 0xbc02c804d047a))) (q (q (w 0x4004802d001a 0x3b400f80210032 0x1ea00bc021002e 0x7e004815f01fa) (w 0x5e00483ad002d 0x5444ff84b3022d 0x2a040d881b702b2 0x9d41688cf5172a)) (q (w 0x1641c1816d000a 0x64000801d0012 0x400f80058bfa 0x36a00ec0170032) (w 0x9d404e821b02fe 0x160402c80cf02da 0x46c03140218382 0x65401040238032))))) (q (q (q (q (w 0x64000801d003e 0x5e00b85570012 0x1600c80050001 0x1c015814100e9) (w 0x54017801a803b 0x640008015806a 0x4200bc0170012 0x3840018183034a)) (q (w 0x15cc1998b5f0316 0x884112815f01fa 0xa42b9401b8032 0x942012c059006e) (w 0x9d40128027852a 0x9600d805902da 0x16401b812d0ae5 0x384329818a8053))) (q (q (w 0x864027811d138e 0x15cc52b80a708be 0x94014801107c6 0x4bc0c485188057) (w 0x43c06b815b16de 0x97c10180e50006 0x15dc05380f30072 0x16c01680590432)) (q (w 0x2c00c80010012 0x44015805b0256 0xb400d80250052 0x5c00480190002) (w 0xcc45cb806c8007 0xaec0c582130dca 0x5fc0da81b3035a 0x1f645af82810666)))) (q (q (q (w 0x1640af80fd0ae6 0x5fc109401b8032 0xdc0428c1902d2 0x9d4013801900b2) (w 0x6c0e0805902da 0x15cc0238a56804b 0x2ac10c402787c6 0x5c012801b0382)) (q (w 0xc00c80010012 0x16c009800a8063 0x6c01281c1004e 0x400480170006) (w 0xcc207400b8032 0x8ec01c81b9010e 0x51c01881190146 0x70401280270016))) (q (q (w 0x16400185570036 0x5c00480190002 0x13a001c009003a 0x15cc52b80a71802) (w 0xeb4001400b87c6 0x744dd40038012 0x2400688690786 0x1b0400180190002)) (q (w 0x1e8c04587e71216 0x1f1c4628059116a 0x24016800d106a 0xeb400180190002) (w 0x16c4c4400d8012 0x64000802b0027 0xc006802d0012 0x7603c8008802f)))))))) (q (q (q (w 0xa4008800b0025 0xb40068017003a 0xc00480190002 0x7c00280208017) (w 0x2c00480190002 0x2400c8001002a 0x140178988801b 0x3411080070046)) (q (w 0x2c00480190002 0x2401280058006 0x1e00580190002 0x70400180270025) (w 0x400480050036 0xe8c003800b0032 0xf0012 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h40 h59 h61 h94 h95 h109 h119 h123 h126 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2083950 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4012,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z826,Z1778,Z2946⟩,⟨⟨Z315,(R Z4083 u109 109),Z315,Z315⟩,Z1064,Z2065,Z3445⟩,⟨⟨Z521,Z4165,Z521,Z521⟩,Z1260,Z2255,Z3762⟩,⟨Z658,Z1441,Z2594,Z3934⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4030,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z907 82),(R u40 (R u34 Z1812 34) 40),(R u126 Z3003 126)⟩,⟨⟨Z342,(R Z4104 u109 109),Z342,Z342⟩,Z1129,(R u34 Z2134 34),Z3506⟩,⟨Z548,(R u18 Z1308 18),(R u61 Z2282 61),Z3848⟩,⟨Z724,(R u94 Z1529 94),Z2679,(R Z3951 u109 109)⟩⟩,⟨⟨⟨Z187,Z4048,Z187,Z187⟩,Z952,(R Z1900 u109 109),(R Z3123 u128 128)⟩,⟨⟨(R Z403 u104 104),Z4121,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1187,Z2185,Z3614⟩,⟨Z594,(R (R Z1367 u31 31) u59 59),Z2368,Z3897⟩,⟨Z780,(R (R (R Z1628 u30 30) u31 31) u64 64),Z2733,Z3969⟩⟩,⟨⟨⟨Z244,Z4066,Z244,Z244⟩,(R u82 Z1008 82),(R u111 Z2002 111),Z3321⟩,⟨⟨(R u65 Z450 65),Z4143,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1223,Z2223,Z3683⟩,⟨Z620,Z1421,(R u111 Z2465 111),Z3915⟩,⟨Z796,(R u98 (R u65 Z1694 65) 98),(R u126 Z2799 126),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4018,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 (R u1 Z838 1) 18),Z1789,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z320,Z4090,Z320,Z320⟩,Z1072,Z2080,Z3462⟩,⟨Z529,Z1273,Z2259,Z3773⟩,⟨(R Z694 u30 30),Z1446,(R (R Z2619 u55 55) u59 59),Z3938⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4035,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z914 82),(R u98 Z1839 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z346,Z4108,Z346,Z346⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),Z3540⟩,⟨Z557,(R u82 Z1323 82),(R u61 Z2295 61),Z3860⟩,⟨(R (R Z749 u31 31) u47 47),(R u94 Z1534 94),Z2683,Z3955⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4053,(R u1 Z205 1),(R u1 Z205 1)⟩,Z962,(R u40 (R u34 Z1917 34) 40),(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨(R u1 Z417 1),(R Z4126 u109 109),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1197,(R (R Z2196 u47 47) u59 59),Z3618⟩,⟨Z598,Z1381,(R u126 Z2375 126),Z3902⟩,⟨Z784,(R u94 Z1643 94),(R (R Z2748 u119 119) u125 125),Z3973⟩⟩,⟨⟨⟨Z276,Z4070,Z276,Z276⟩,(R u82 Z1012 82),(R u40 Z2016 40),Z3328⟩,⟨⟨Z460,Z4147,Z460,Z460⟩,Z1227,Z2229,Z3701⟩,⟨Z628,Z1426,Z2513,Z3921⟩,⟨Z809,(R u98 Z1731 98),(R u40 Z2878 40),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4022,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R u65 Z864 65) 82),Z1794,Z2965⟩,⟨⟨Z330,Z4094,Z330,Z330⟩,(R u94 (R u82 Z1107 82) 94),Z2106,Z3467⟩,⟨Z536,Z1282,Z2266,Z3789⟩,⟨(R u94 Z703 94),(R u61 Z1467 61),(R (R Z2641 u119 119) u123 123),Z3943⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4039,(R u65 Z130 65),(R u65 Z130 65)⟩,Z937,Z1852,Z3111⟩,⟨⟨Z351,Z4112,Z351,Z351⟩,Z1167,(R u98 Z2157 98),Z3561⟩,⟨Z561,(R u94 (R u82 Z1331 82) 94),Z2330,Z3866⟩,⟨(R u111 Z759 111),(R u126 (R u94 Z1539 94) 126),Z2693,Z3959⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4057,(R u65 Z225 65),(R u65 Z225 65)⟩,Z967,(R u98 Z1948 98),(R u126 Z3220 126)⟩,⟨⟨(R u65 Z434 65),(R Z4130 u109 109),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1212,(R u111 Z2201 111),Z3633⟩,⟨Z612,(R (R Z1393 u95 95) u123 123),(R u127 (R u111 Z2418 111) 127),Z3906⟩,⟨Z788,(R (R Z1657 u95 95) u128 128),Z2753,Z3977⟩⟩,⟨⟨⟨Z289,Z4074,Z289,Z289⟩,Z1038,(R u40 Z2021 40),Z3339⟩,⟨⟨Z498,Z4153,Z498,Z498⟩,Z1231,Z2235,Z3721⟩,⟨Z633,Z1430,Z2539,Z3925⟩,⟨Z815,(R u98 Z1739 98),(R (R Z2907 u119 119) u128 128),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4026,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z901 82),(R u40 (R u34 Z1800 34) 40),Z2995⟩,⟨⟨Z334,Z4098,Z334,Z334⟩,(R u82 Z1115 82),(R u34 Z2119 34),Z3496⟩,⟨Z543,(R u18 Z1296 18),Z2270,Z3828⟩,⟨(R u94 Z713 94),(R u94 Z1481 94),Z2647,Z3947⟩⟩,⟨⟨⟨Z175,Z4043,Z175,Z175⟩,Z948,Z1881,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z396,Z4117,Z396,Z396⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2163 98),Z3578⟩,⟨Z572,(R Z1362 u31 31),Z2342,Z3875⟩,⟨(R Z771 u95 95),(R u126 (R u94 Z1545 94) 126),Z2697,Z3965⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4061,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z998 82),Z1958,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4136,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1216,(R u111 Z2209 111),Z3644⟩,⟨Z616,Z1401,(R u111 (R Z2430 u109 109) 111),Z3911⟩,⟨Z792,(R u34 (R u1 Z1668 1) 34),(R u126 Z2787 126),Z3982⟩⟩,⟨⟨⟨Z308,Z4079,Z308,Z308⟩,Z1053,(R u40 Z2029 40),Z3424⟩,⟨⟨Z513,Z4159,Z513,Z513⟩,Z1235,Z2243,Z3745⟩,⟨Z646,Z1437,(R u98 (R u82 Z2577 82) 98),Z3929⟩,⟨Z820,Z1746,Z2912,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4013,(R u65 Z24 65),(R u65 Z24 65)⟩,Z827,Z1779,Z2947⟩,⟨⟨Z316,(R Z4084 u109 109),Z316,Z316⟩,Z1065,Z2067,Z3451⟩,⟨Z522,Z1262,Z2256,Z3763⟩,⟨(R Z666 u109 109),Z1442,Z2604,Z3935⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4031,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z909 82),(R u98 Z1827 98),(R u126 Z3004 126)⟩,⟨⟨Z343,Z4105,Z343,Z343⟩,Z1130,(R u34 Z2135 34),Z3524⟩,⟨Z550,(R u82 Z1316 82),Z2283,Z3849⟩,⟨(R Z746 u47 47),(R u126 (R u94 Z1530 94) 126),Z2680,Z3952⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4050,(R Z188 u66 66),(R Z188 u66 66)⟩,Z953,(R Z1903 u109 109),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨(R Z404 u104 104),Z4122,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1190,(R (R Z2191 u47 47) u59 59),Z3615⟩,⟨Z595,Z1369,(R u126 Z2369 126),Z3899⟩,⟨Z781,(R (R (R Z1629 u30 30) u31 31) u64 64),Z2736,Z3970⟩⟩,⟨⟨⟨Z247,Z4067,Z247,Z247⟩,(R u82 Z1009 82),(R (R Z2007 u104 104) u119 119),Z3324⟩,⟨⟨(R u65 Z452 65),Z4144,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1224,Z2224,Z3684⟩,⟨Z621,Z1423,(R u111 Z2468 111),Z3916⟩,⟨Z797,(R u98 (R u65 Z1695 65) 98),Z2802,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4019,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z840 1) 18),Z1791,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z323,Z4091,Z323,Z323⟩,Z1074,Z2089,Z3463⟩,⟨Z530,Z1274,Z2261,Z3774⟩,⟨(R Z695 u30 30),Z1447,(R (R Z2620 u55 55) u59 59),Z3940⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4036,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1840 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z347,Z4109,Z347,Z347⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),Z3543⟩,⟨Z558,(R u94 (R u82 Z1325 82) 94),(R u61 Z2296 61),Z3861⟩,⟨(R (R Z750 u31 31) u47 47),(R u126 (R u94 Z1535 94) 126),Z2690,Z3956⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4054,(R u1 Z211 1),(R u1 Z211 1)⟩,Z963,(R u98 Z1936 98),(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨(R u1 Z421 1),(R Z4127 u109 109),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1200,(R u111 Z2197 111),Z3619⟩,⟨Z600,(R (R Z1389 u95 95) u123 123),(R Z2377 u109 109),Z3903⟩,⟨Z785,(R u94 Z1644 94),(R (R Z2750 u119 119) u125 125),Z3974⟩⟩,⟨⟨⟨Z282,Z4071,Z282,Z282⟩,Z1021,(R u40 Z2017 40),Z3333⟩,⟨⟨Z486,Z4148,Z486,Z486⟩,Z1228,Z2230,Z3706⟩,⟨Z630,Z1427,Z2525,Z3922⟩,⟨Z811,(R u98 Z1735 98),(R (R Z2881 u55 55) u64 64),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4023,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 (R u65 Z866 65) 82),Z1795,(R Z2990 u62 62)⟩,⟨⟨Z331,Z4095,Z331,Z331⟩,(R u82 Z1109 82),(R Z2112 u109 109),Z3488⟩,⟨Z539,Z1285,Z2267,Z3791⟩,⟨(R u94 Z705 94),(R (R Z1468 u30 30) u31 31),(R (R Z2642 u119 119) u123 123),Z3944⟩⟩,⟨⟨⟨Z139,(R Z4040 u109 109),Z139,Z139⟩,Z938,Z1854,Z3112⟩,⟨⟨Z352,(R Z4114 u109 109),Z352,Z352⟩,(R Z1176 u95 95),(R u98 Z2158 98),Z3572⟩,⟨Z563,(R u94 (R u82 Z1332 82) 94),Z2331,Z3868⟩,⟨(R u111 Z763 111),(R u94 Z1540 94),Z2694,Z3962⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4058,(R u65 Z226 65),(R u65 Z226 65)⟩,Z970,(R u98 Z1949 98),(R u126 (R u94 Z3221 94) 126)⟩,⟨⟨(R u65 Z437 65),(R Z4131 u109 109),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1213,(R u111 Z2203 111),Z3635⟩,⟨Z613,Z1394,(R u127 (R u111 Z2425 111) 127),Z3907⟩,⟨Z789,Z1659,(R u126 Z2781 126),Z3978⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4075,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1048,(R u40 Z2025 40),Z3341⟩,⟨⟨(R Z509 u66 66),Z4154,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1232,Z2239,Z3722⟩,⟨Z634,Z1432,(R u34 (R u18 Z2551 18) 34),Z3926⟩,⟨Z816,(R u98 Z1740 98),(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z3997 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4027,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z902 82),(R u34 Z1801 34),(R u126 Z2997 126)⟩,⟨⟨Z336,Z4099,Z336,Z336⟩,(R u94 (R u82 Z1119 82) 94),(R u34 Z2122 34),Z3498⟩,⟨Z544,(R u18 Z1297 18),Z2271,Z3829⟩,⟨(R u94 Z716 94),(R (R Z1499 u95 95) u125 125),Z2652,Z3948⟩⟩,⟨⟨⟨Z184,Z4045,Z184,Z184⟩,Z949,Z1888,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z400,Z4118,Z400,Z400⟩,(R (R Z1181 u95 95) u119 119),Z2166,Z3579⟩,⟨Z588,(R (R Z1363 u31 31) u59 59),Z2344,Z3881⟩,⟨Z777,(R u126 (R u94 Z1546 94) 126),Z2699,Z3966⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4062,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z999 82),(R (R Z1984 u47 47) u55 55),Z3317⟩,⟨⟨(R u65 Z446 65),Z4137,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1217,Z2211,Z3651⟩,⟨Z617,Z1404,Z2435,Z3912⟩,⟨Z793,(R u34 (R u1 Z1669 1) 34),(R u126 Z2788 126),Z3983⟩⟩,⟨⟨⟨Z309,Z4080,Z309,Z309⟩,Z1058,(R u40 Z2031 40),Z3434⟩,⟨⟨Z517,Z4160,Z517,Z517⟩,Z1236,Z2252,Z3756⟩,⟨Z650,Z1438,(R u98 (R u82 Z2583 82) 98),(R Z3930 u109 109)⟩,⟨Z821,Z1763,(R u61 Z2919 61),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4014,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R u1 Z833 1) 18),Z1780,Z2948⟩,⟨⟨Z317,Z4085,Z317,Z317⟩,Z1069,Z2076,Z3452⟩,⟨Z524,Z1265,Z2257,Z3764⟩,⟨(R Z670 u109 109),Z1443,(R (R Z2615 u55 55) u59 59),Z3936⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4032,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z910 82),(R u98 Z1828 98),Z3015⟩,⟨⟨Z344,Z4106,Z344,Z344⟩,Z1135,(R u34 Z2137 34),Z3536⟩,⟨Z554,(R u94 (R u82 Z1319 82) 94),(R u61 Z2286 61),Z3854⟩,⟨(R (R Z747 u31 31) u47 47),(R u94 Z1532 94),Z2681,Z3953⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4051,(R Z190 u66 66),(R Z190 u66 66)⟩,Z960,Z1905,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨(R Z405 u104 104),(R Z4124 u109 109),(R Z405 u104 104),(R Z405 u104 104)⟩,Z1191,(R (R Z2193 u47 47) u59 59),Z3616⟩,⟨Z596,Z1370,(R u126 Z2371 126),Z3900⟩,⟨Z782,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2745,(R Z3971 u109 109)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4068,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1010 82),(R u40 Z2013 40),Z3325⟩,⟨⟨Z455,Z4145,Z455,Z455⟩,Z1225,Z2226,Z3686⟩,⟨Z622,Z1424,(R (R Z2487 u104 104) u128 128),Z3918⟩,⟨Z804,(R u34 (R Z1729 u2 2) 34),Z2859,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4020,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z859 65) 82),Z1792,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z328,Z4092,Z328,Z328⟩,(R u18 Z1083 18),Z2093,Z3464⟩,⟨Z531,Z1277,Z2262,Z3784⟩,⟨(R u94 Z700 94),(R u61 Z1465 61),Z2624,Z3941⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4037,(R u65 Z128 65),(R u65 Z128 65)⟩,Z917,(R u98 Z1841 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z348,Z4110,Z348,Z348⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2152 98),Z3559⟩,⟨Z559,(R u82 Z1328 82),(R Z2298 u47 47),Z3863⟩,⟨(R u111 Z754 111),(R u126 (R u94 Z1536 94) 126),Z2691,Z3957⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4055 u109 109),(R u1 Z212 1),(R u1 Z212 1)⟩,Z964,(R u98 Z1937 98),(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨(R u1 Z423 1),(R Z4128 u109 109),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1202,Z2198,Z3620⟩,⟨Z601,(R (R Z1390 u95 95) u123 123),(R u127 (R u111 Z2414 111) 127),Z3904⟩,⟨Z786,(R u94 Z1646 94),(R Z2751 u125 125),Z3975⟩⟩,⟨⟨⟨Z287,Z4072,Z287,Z287⟩,Z1023,(R u40 Z2019 40),Z3335⟩,⟨⟨Z488,Z4149,Z488,Z488⟩,Z1229,Z2231,Z3716⟩,⟨Z631,Z1428,Z2537,Z3923⟩,⟨Z813,(R u98 Z1736 98),Z2898,Z3994⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4024 u109 109),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z891 18),Z1796,(R u126 Z2992 126)⟩,⟨⟨Z332,Z4096,Z332,Z332⟩,(R u94 (R u82 Z1113 82) 94),(R Z2115 u109 109),Z3493⟩,⟨Z541,Z1286,Z2268,Z3792⟩,⟨(R u94 Z707 94),(R u94 Z1478 94),(R (R Z2645 u119 119) u123 123),Z3945⟩⟩,⟨⟨⟨Z141,Z4041,Z141,Z141⟩,Z940,Z1867,Z3113⟩,⟨⟨Z353,Z4115,Z353,Z353⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2160 98),Z3575⟩,⟨Z564,(R u82 Z1334 82),Z2333,Z3869⟩,⟨(R u111 Z765 111),(R u126 (R u94 Z1541 94) 126),Z2695,Z3963⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4059,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z983 18),(R u98 Z1950 98),(R u126 (R u94 Z3222 94) 126)⟩,⟨⟨(R u65 Z440 65),Z4134,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1214,Z2205,Z3639⟩,⟨Z614,Z1395,(R u127 (R u111 Z2427 111) 127),(R Z3908 u109 109)⟩,⟨Z790,(R u34 (R u1 Z1663 1) 34),Z2782,Z3979⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4076,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1051,(R u40 Z2026 40),Z3378⟩,⟨⟨(R Z510 u66 66),Z4156,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1233,Z2240,Z3724⟩,⟨Z643,Z1433,(R u34 (R u18 Z2557 18) 34),Z3927⟩,⟨Z818,(R u98 Z1742 98),(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z3998 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4028,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z903 82),(R u40 (R u34 Z1810 34) 40),(R u126 Z2998 126)⟩,⟨⟨Z340,Z4100,Z340,Z340⟩,(R u94 (R u82 Z1120 82) 94),(R u34 Z2131 34),Z3500⟩,⟨Z546,(R u18 Z1302 18),Z2273,Z3830⟩,⟨(R u94 Z717 94),(R u94 Z1527 94),Z2664,Z3949⟩⟩,⟨⟨⟨Z185,Z4046,Z185,Z185⟩,Z950,Z1894,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z401 u104 104),Z4119,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1182,Z2170,Z3591⟩,⟨Z590,(R (R Z1364 u31 31) u59 59),(R Z2354 u62 62),Z3895⟩,⟨Z778,(R u94 Z1547 94),Z2700,Z3967⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4063,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1000 82),(R u111 Z1995 111),Z3318⟩,⟨⟨(R u65 Z447 65),Z4138,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1218,(R u111 Z2214 111),Z3670⟩,⟨Z618,Z1407,(R (R Z2458 u47 47) u64 64),Z3913⟩,⟨Z794,(R u98 (R u65 Z1689 65) 98),(R u126 Z2793 126),Z3984⟩⟩,⟨⟨⟨Z310,Z4081,Z310,Z310⟩,Z1059,(R u40 Z2033 40),Z3437⟩,⟨⟨Z518,Z4162,Z518,Z518⟩,Z1247,Z2253,Z3758⟩,⟨Z652,Z1439,(R u98 (R u82 Z2586 82) 98),Z3931⟩,⟨Z822,Z1764,(R u61 Z2930 61),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4017,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R u1 Z836 1) 18),Z1782,Z2958⟩,⟨⟨Z318,Z4086,Z318,Z318⟩,Z1070,Z2077,Z3460⟩,⟨Z525,Z1268,Z2258,Z3765⟩,⟨Z671,Z1445,(R (R Z2616 u55 55) u59 59),Z3937⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4034,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z912 82),(R u98 Z1829 98),Z3071⟩,⟨⟨Z345,Z4107,Z345,Z345⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2145 98),Z3539⟩,⟨Z555,(R u82 Z1322 82),(R u61 Z2293 61),Z3858⟩,⟨(R (R Z748 u31 31) u47 47),(R u126 (R u94 Z1533 94) 126),Z2682,Z3954⟩⟩,⟨⟨⟨Z194,Z4052,Z194,Z194⟩,Z961,(R u40 (R u34 Z1916 34) 40),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R u1 Z414 1),(R Z4125 u109 109),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1192,(R (R Z2195 u47 47) u59 59),Z3617⟩,⟨Z597,Z1375,(R u126 Z2374 126),Z3901⟩,⟨Z783,(R (R Z1631 u31 31) u64 64),(R (R Z2747 u119 119) u125 125),Z3972⟩⟩,⟨⟨⟨Z275,(R Z4069 u109 109),Z275,Z275⟩,(R u82 Z1011 82),(R u40 Z2014 40),Z3327⟩,⟨⟨Z459,Z4146,Z459,Z459⟩,Z1226,Z2228,Z3691⟩,⟨Z625,Z1425,Z2488,Z3919⟩,⟨Z808,(R u98 Z1730 98),(R u40 Z2875 40),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4021,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 (R u65 Z862 65) 82),Z1793,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z329,Z4093,Z329,Z329⟩,(R u82 Z1103 82),Z2100,Z3465⟩,⟨Z532,Z1280,Z2265,Z3787⟩,⟨Z702,(R u61 Z1466 61),Z2630,Z3942⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4038,(R u65 Z129 65),(R u65 Z129 65)⟩,Z935,(R Z1850 u104 104),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z350,Z4111,Z350,Z350⟩,Z1161,(R u98 Z2154 98),Z3560⟩,⟨Z560,(R u82 Z1329 82),Z2329,Z3864⟩,⟨(R u111 Z757 111),(R u94 Z1538 94),Z2692,Z3958⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4056,(R u65 Z221 65),(R u65 Z221 65)⟩,Z966,(R u98 Z1938 98),(R (R u61 Z3149 61) u62 62)⟩,⟨⟨(R u1 Z426 1),(R Z4129 u109 109),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1211,Z2200,Z3632⟩,⟨Z610,(R (R Z1392 u95 95) u123 123),(R u127 (R u111 Z2416 111) 127),Z3905⟩,⟨Z787,Z1649,(R (R Z2752 u119 119) u125 125),Z3976⟩⟩,⟨⟨⟨Z288,Z4073,Z288,Z288⟩,Z1037,(R u40 Z2020 40),Z3337⟩,⟨⟨Z497,Z4150,Z497,Z497⟩,Z1230,Z2233,Z3719⟩,⟨Z632,Z1429,Z2538,Z3924⟩,⟨Z814,(R u98 Z1737 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3995⟩⟩⟩,⟨⟨⟨⟨Z88,Z4025,Z88,Z88⟩,(R u18 (R Z900 u2 2) 18),Z1798,Z2994⟩,⟨⟨Z333,Z4097,Z333,Z333⟩,(R u82 Z1114 82),Z2117,Z3495⟩,⟨Z542,Z1288,Z2269,Z3826⟩,⟨(R u94 Z711 94),(R u94 Z1479 94),(R (R Z2646 u119 119) u123 123),Z3946⟩⟩,⟨⟨⟨Z172,Z4042,Z172,Z172⟩,Z941,Z1877,Z3117⟩,⟨⟨Z384,Z4116,Z384,Z384⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2161 98),Z3577⟩,⟨Z565,Z1341,Z2338,Z3872⟩,⟨(R u111 Z768 111),(R u126 (R u94 Z1542 94) 126),Z2696,Z3964⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4060,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z997 82),(R Z1955 u104 104),(R u126 (R u94 Z3223 94) 126)⟩,⟨⟨(R u65 Z441 65),Z4135,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1215,(R u111 Z2207 111),Z3641⟩,⟨Z615,Z1400,(R u127 (R u111 Z2428 111) 127),Z3909⟩,⟨Z791,(R u34 (R u1 Z1666 1) 34),Z2783,Z3981⟩⟩,⟨⟨⟨Z300,Z4077,Z300,Z300⟩,Z1052,(R u40 Z2028 40),Z3385⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,Z1234,Z2242,Z3733⟩,⟨Z645,Z1436,(R u34 (R u18 Z2561 18) 34),Z3928⟩,⟨Z819,(R u98 (R Z1745 u66 66) 98),(R (R Z2911 u104 104) u128 128),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4029,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z906 82),(R u40 (R u34 Z1811 34) 40),Z3001⟩,⟨⟨Z341,Z4103,Z341,Z341⟩,(R u82 Z1121 82),(R u34 Z2132 34),Z3505⟩,⟨Z547,(R u18 Z1303 18),Z2275,Z3832⟩,⟨Z719,(R u94 Z1528 94),Z2678,Z3950⟩⟩,⟨⟨⟨Z186,Z4047,Z186,Z186⟩,Z951,(R Z1899 u109 109),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R Z402 u104 104),Z4120,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1184,Z2172,Z3613⟩,⟨Z593,(R (R Z1366 u31 31) u59 59),(R u126 Z2367 126),Z3896⟩,⟨Z779,Z1606,Z2732,Z3968⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4065,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1007 82),(R u111 Z1999 111),Z3319⟩,⟨⟨(R u65 Z449 65),Z4139,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1222,(R Z2220 u123 123),Z3680⟩,⟨Z619,Z1413,(R u111 Z2462 111),Z3914⟩,⟨Z795,(R u98 (R u65 Z1692 65) 98),(R u126 Z2794 126),Z3985⟩⟩,⟨⟨⟨Z314,Z4082,Z314,Z314⟩,Z1063,Z2064,Z3439⟩,⟨⟨Z519,Z4163,Z519,Z519⟩,Z1248,Z2254,Z3760⟩,⟨Z656,Z1440,(R u98 (R u82 Z2587 82) 98),Z3933⟩,⟨Z823,Z1770,(R u61 Z2931 61),Z4011⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
