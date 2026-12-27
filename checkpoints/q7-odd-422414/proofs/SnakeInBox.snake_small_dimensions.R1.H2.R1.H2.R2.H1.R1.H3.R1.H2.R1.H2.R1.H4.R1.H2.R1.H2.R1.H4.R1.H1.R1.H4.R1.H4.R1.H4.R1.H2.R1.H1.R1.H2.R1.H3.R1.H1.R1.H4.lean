import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2574829 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 138554572243056) (lf 90119) (lf 90119)) (lf 7315234859) (lf 136904298930389) (lf 3350935)) (node (lf 96216999387271) (lf 31339772698647) (lf 123709890961569) (lf 3277173)) (node (lf 100615985488019) (lf 598083) (lf 16175194287) (lf 133051511095326)) (node (lf 35736342749201) (lf 122609439662223) (lf 1711436585663037532) (lf 12885729344))) (node (node (lf 9597689991) (lf 1071953480082866342) (lf 122610379350171) (lf 3244363)) (node (lf 1140973581) (lf 66524816023607) (lf 15638225063) (lf 83572547584016)) (node (lf 2080595979) (lf 927851487757353094) (lf 1990771) (lf 100067235512366)) (node (lf 123708011454623) (lf 6510190609) (lf 3260675) (lf 16107044931))) (node (node (lf 1812062219) (lf 62126769446953) (lf 6241869901) (lf 3473755)) (node (lf 3422773267) (lf 1548349) (lf 1925227) (lf 136349106503696)) (node (lf 837756402512576650) (lf 58829979607051) (lf 68727597867123) (lf 105565330604086)) (node (lf 30239724199943) (lf 1744981) (lf 3490077) (lf 138552290541646))) (node (node (lf 17043571204103) (lf 16308953267) (lf 1135030266232520908) (lf 3309929)) (node (lf 1237015) (lf 1441187618913452064) (lf 68727060930667) (lf 133051108442136)) (node (lf 122606352326807) (lf 1679437) (lf 942135) (lf 113262180548666)) (node (lf 58827831877675) (lf 5973401623) (lf 3375405) (lf 15033213024)))) (node (node (node (lf 1138823) (lf 7315365933) (lf 123709622395033) (lf 3506497)) (node (lf 113811198713999) (lf 3691405335) (lf 123709958062240) (lf 3277175)) (node (lf 819742003734659206) (lf 1679555) (lf 1958095) (lf 12214255651)) (node (lf 4362346521) (lf 1071978770998050958) (lf 139104664527069) (lf 136352327729216))) (node (node (lf 11208351879) (lf 1071952929991475342) (lf 999920078253867210) (lf 3408207)) (node (lf 97317584773257) (lf 66524816023577) (lf 15235342503) (lf 102264245534736)) (node (lf 32437673615379) (lf 860233) (lf 64329148424243) (lf 13087653934)) (node (lf 123708011454609) (lf 12396644405983100600336) (lf 3482023) (lf 16643981379))) (node (node (lf 10403045515) (lf 132503030849681) (lf 68725987057741) (lf 3375457)) (node (lf 14161191059) (lf 68723570860077) (lf 1630362445917274154) (lf 100065759117336)) (node (lf 6241624091) (lf 120410416455883) (lf 136905641320661) (lf 12214517814)) (node (lf 11745419399) (lf 5704933397) (lf 3440927) (lf 15704342614))) (node (node (lf 25840603750411) (lf 133603213631667) (lf 15101321423) (lf 3457387)) (node (lf 47830836387863) (lf 12953551024) (lf 110016382146554406048989228) (lf 100066161770526)) (node (lf 999887088878043286) (lf 893005) (lf 8121131113) (lf 12483076154)) (node (lf 58827831861259) (lf 1777753) (lf 3506479) (lf 136354475212896)))) (node (node (node (lf 1597579) (lf 11142049619144025096206) (lf 1117012018828214424) (lf 3195205)) (node (lf 96217938911367) (lf 100617260679318) (lf 16309379299) (lf 3187075)) (node (lf 119307817394327) (lf 1745101) (lf 7584194609) (lf 13825064995)) (node (lf 6510092321) (lf 7583948877) (lf 139104597278908) (lf 704579))) (node (node (lf 13356032135) (lf 35737416622121) (lf 990912328639266970) (lf 3162451)) (node (lf 792721505079378060) (lf 1414163272303001642) (lf 130857051930790) (lf 113259361976336)) (node (lf 50031738740763) (lf 15638143177) (lf 134706483585203) (lf 123156980039726)) (node (lf 319523) (lf 63228026216531) (lf 3211529) (lf 13825130574))) (node (node (lf 13624369291) (lf 131953275027600) (lf 123709890977997) (lf 3514795)) (node (lf 12013756563) (lf 8389140541) (lf 131407411962027) (lf 13087473688)) (node (lf 10478164998020239933452) (lf 120410282221707) (lf 139104933028053) (lf 128655075131446)) (node (lf 3825541159) (lf 7852433429) (lf 3178789) (lf 16912449622))) (node (node (lf 43432789794823) (lf 1466517) (lf 14966972575) (lf 3309933)) (node (lf 30238650327047) (lf 581699) (lf 139104127639757) (lf 13087522846)) (node (lf 1318945) (lf 15906480331) (lf 8120901689) (lf 136351925076026)) (node (lf 129204361715851) (lf 66526963769431) (lf 3326259) (lf 16241279077)))) (node (node (node (lf 1543626759) (lf 1360112928808026126) (lf 1558296054712647706) (lf 3211591)) (node (lf 6420178585566483398790) (lf 12282282134) (lf 893029) (lf 3416479)) (node (lf 972865490711134356) (lf 47834057990151) (lf 1085498367919587504) (lf 15704342563)) (node (lf 106113677910169) (lf 7584096335) (lf 3162371) (lf 15033172035))) (node (node (lf 109960827576454) (lf 62125695688721) (lf 68725987057755) (lf 3424599)) (node (lf 3422724115) (lf 103366643826858) (lf 16175145161) (lf 9664503824)) (node (lf 120407194820747) (lf 50033081294923) (lf 134156727763122) (lf 133052584837166)) (node (lf 368681) (lf 133605361344659) (lf 3490065) (lf 128656685744206))) (node (node (lf 9887797121270329483274) (lf 63225878470707) (lf 139103322218709) (lf 3309923)) (node (lf 1677893651) (lf 16980123837) (lf 8781713157805590528170) (lf 123155503644696)) (node (lf 1288047087694561294) (lf 129207314768011) (lf 991347) (lf 138550679928886)) (node (lf 7046897705) (lf 14832836821) (lf 3326245) (lf 131956025983066))) (node (node (lf 87420906365067) (lf 2007189) (lf 1585320401323098144) (lf 3408241)) (node (lf 100615582834835) (lf 1630403) (lf 138554573168844) (lf 123155906297886)) (node (lf 6509830175) (lf 1695823) (lf 16712106200) (lf 113262583201856)) (node (lf 128655344099466) (lf 53332287332377) (lf 3391803) (lf 136355146301546))))) (node (node (node (node (node (lf 155655) (lf 136355683172466) (lf 155655) (lf 155655)) (lf 4094042157) (lf 123709622493337) (lf 3375425)) (node (lf 113809185431687) (lf 3825655847) (lf 123709958095064) (lf 3309941)) (node (lf 100615985488007) (lf 630851) (lf 1958123) (lf 136350046027806)) (node (lf 53328528793617) (lf 1071978770998051014) (lf 1711436585663037500) (lf 128655746220096))) (node (node (lf 11208302727) (lf 8781442908838841073806) (lf 122610245066955) (lf 3293515)) (node (lf 82208726765350394861289480) (lf 66524279136281) (lf 16040927399) (lf 86871082516496)) (node (lf 3959676955) (lf 1646665) (lf 7852679267) (lf 102266258800686)) (node (lf 106113677861009) (lf 7584096329) (lf 3293443) (lf 16107724912))) (node (node (lf 5033517067) (lf 62126769446929) (lf 8389369947) (lf 3490139)) (node (lf 5570256915) (lf 35738222026797) (lf 59930564976683) (lf 138548129792016)) (node (lf 981871590588432522) (lf 99739700883462732043010058) (lf 68727329415253) (lf 12214362166)) (node (lf 10846928731713944436742) (lf 5973385299) (lf 3522845) (lf 14630469718))) (node (node (lf 25840603766799) (lf 16308986035) (lf 1135028616763703500) (lf 3342697)) (node (lf 17044108140563) (lf 1441187618913386528) (lf 62129722712141) (lf 136349643374616)) (node (lf 122606218076311) (lf 630859) (lf 712759) (lf 12482953274)) (node (lf 32438747488267) (lf 5839151175) (lf 3359023) (lf 128657893703776)))) (node (node (node (lf 1204359) (lf 7315234829) (lf 136904298930329) (lf 3522881)) (node (lf 96217938911371) (lf 3691307031) (lf 123709823844512) (lf 3309943)) (node (lf 1253401) (lf 1745091) (lf 1958063) (lf 12482723875)) (node (lf 6509830169) (lf 1071978770998018190) (lf 139104664527037) (lf 138551351017536))) (node (node (lf 13355835527) (lf 1450033) (lf 8191345281055680184474) (lf 3457359)) (node (lf 6493974569610265067656) (lf 11511308765289750265880) (lf 130857454813382) (lf 105562780467216)) (node (lf 50029859659795) (lf 14564270279) (lf 7718330419) (lf 113261375242286)) (node (lf 864779649745617040) (lf 1728595) (lf 3514795) (lf 16644595832))) (node (node (lf 11476787339) (lf 132504104607889) (lf 6510321741) (lf 3408225)) (node (lf 10403111059) (lf 8389107771) (lf 1630361895557480490) (lf 102264782405656)) (node (lf 6241624097) (lf 129206509478091) (lf 16712114419) (lf 119858981978166)) (node (lf 12282290311) (lf 7852466261) (lf 3473695) (lf 16107044950))) (node (node (lf 43432789794827) (lf 133602945163411) (lf 15101321375) (lf 3506539)) (node (lf 47832447000599) (lf 12953551008) (lf 110016824881924623227781164) (lf 102265185058846)) (node (lf 999887088878043278) (lf 630797) (lf 8121131097) (lf 128655343566906)) (node (lf 90067113590792198824411146) (lf 53332287348821) (lf 3522863) (lf 138553498501216)))) (node (node (node (lf 1597587) (lf 1360113478899417126) (lf 1794139) (lf 3260741)) (node (lf 113810124955783) (lf 12282380454) (lf 133056612294850) (lf 3219847)) (node (lf 119307280507017) (lf 116561924391106) (lf 1657386792527921200) (lf 704547)) (node (lf 53330676293657) (lf 6510207049) (lf 139104060407996) (lf 1597526))) (node (node (lf 7305658333200028598407) (lf 62125695688745) (lf 999919527894007962) (lf 3277139)) (node (lf 792721505079361672) (lf 1414163272303001626) (lf 1908841) (lf 9664380944)) (node (lf 102815008776339) (lf 14564270217) (lf 133605898215603) (lf 11677769774)) (node (lf 352291) (lf 50033618214931) (lf 3178765) (lf 119860592590926))) (node (node (lf 13624500363) (lf 131954281685136) (lf 139103322218715) (lf 3539297)) (node (lf 14161240211) (lf 12953559227) (lf 129207851638955) (lf 113259898847256)) (node (lf 1302559) (lf 129207314800843) (lf 16980582645) (lf 131953610063926)) (node (lf 7046766631) (lf 14564368595) (lf 3195173) (lf 123159932829786))) (node (node (lf 43433863536647) (lf 2007219) (lf 1008928926708908190) (lf 3342701)) (node (lf 47830836371463) (lf 614467) (lf 139104396091597) (lf 113260301500446)) (node (lf 2214846489) (lf 15906611405) (lf 136905641238745) (lf 138550948364346)) (node (lf 129205167022219) (lf 53332287348761) (lf 3359031) (lf 16643981413)))) (node (node (node (lf 2617368583) (lf 97318524510375) (lf 1558296054712582170) (lf 3293511)) (node (lf 7600842263877932630150) (lf 100617260679318) (lf 958565) (lf 3506557)) (node (lf 972861642219094152) (lf 12027628456416746422278) (lf 132507124990128) (lf 16107044899)) (node (lf 123705863954585) (lf 6510206993) (lf 3187075) (lf 15033983072))) (node (node (lf 109961364447366) (lf 35737416605713) (lf 6510321755) (lf 3539287)) (node (lf 1812127763) (lf 103366643826842) (lf 16712016073) (lf 128652524994576)) (node (lf 120409073901723) (lf 58829979623499) (lf 1099011914909499570) (lf 136351119769646)) (node (lf 1315106069726691362) (lf 981901281160872082) (lf 3277077) (lf 131955220676686))) (node (node (lf 112709673787531) (lf 11289920813158002606098) (lf 139103322218701) (lf 3342691)) (node (lf 1243039678253408274) (lf 138551351550138) (lf 1071986469458493610) (lf 10201374744)) (node (lf 1288046537603203086) (lf 8043708269824413548682) (lf 991319) (lf 105565599039546)) (node (lf 1400875) (lf 16443449557) (lf 3162407) (lf 133055537627226))) (node (node (lf 96216999387275) (lf 134153036513428) (lf 123710025212121) (lf 3457393)) (node (lf 87421443301511) (lf 1663171) (lf 16175194347) (lf 10604027934)) (node (lf 18144022437905) (lf 5302214727) (lf 136905574121688) (lf 12885606464)) (node (lf 3288703019) (lf 66526963769417) (lf 3473723) (lf 138554169589866))))) (node (node (node (node (node (lf 548871) (lf 138554706460786) (lf 548871) (lf 548871)) (lf 3288702989) (lf 136903762026649) (lf 3408193)) (node (lf 96217938927759) (lf 3825655831) (lf 1013431976714764448) (lf 3342709)) (node (lf 711652314142883974) (lf 696387) (lf 16040943823) (lf 138549069316126)) (node (lf 53330676293663) (lf 999912930287337614) (lf 1711436585662906428) (lf 131954281152576))) (node (node (lf 13355786375) (lf 1071953480082866318) (lf 122610245066907) (lf 3342667)) (node (lf 97316511015049) (lf 35737953443865) (lf 15637995687) (lf 95667175669776)) (node (lf 6107160603) (lf 598087) (lf 7852679251) (lf 105564793733166)) (node (lf 123705863905425) (lf 6510157841) (lf 3326211) (lf 16241279043))) (node (node (lf 10403029131) (lf 106114751783057) (lf 68725987057749) (lf 3539291)) (node (lf 5570453523) (lf 4362575931) (lf 1630362445917470794) (lf 86871619387416)) (node (lf 981886983751221386) (lf 99740291179273090748661770) (lf 13724918087124272316500) (lf 13087719478)) (node (lf 100617059360903) (lf 6241820755) (lf 3359007) (lf 15033172054))) (node (node (lf 43432789811215) (lf 16308920467) (lf 1135030266232471756) (lf 3359083)) (node (lf 17044108140551) (lf 1441187618644951072) (lf 62129722712109) (lf 138548666662936)) (node (lf 122606218076303) (lf 6241755211) (lf 1684412238985347126) (lf 119859250413626)) (node (lf 58827831894059) (lf 5839151127) (lf 3408175) (lf 131956428636256)))) (node (node (node (lf 1597575) (lf 90673421238059478307651596) (lf 136903761928345) (lf 3547567)) (node (lf 113810124955787) (lf 11437233557518980268054) (lf 1859683) (lf 3342711)) (node (lf 48932092846101) (lf 1679561) (lf 16040714415) (lf 12885426211)) (node (lf 4362346513) (lf 8781650092016033906830) (lf 139104597410012) (lf 13825065027))) (node (node (lf 11208417415) (lf 35737416622125) (lf 999920078253867162) (lf 3490127)) (node (lf 720655664502898824) (lf 1531963) (lf 130857454813350) (lf 9664225296)) (node (lf 32437673615371) (lf 15638012103) (lf 134706483716307) (lf 11677646894)) (node (lf 1008894837821472912) (lf 50033618231379) (lf 3547567) (lf 16912449603))) (node (node (lf 13624270987) (lf 105564995960976) (lf 8389402717) (lf 3473761)) (node (lf 12013723795) (lf 4362575917) (lf 130307900334251) (lf 105563317338136)) (node (lf 10478020867438598586380) (lf 113813212455051) (lf 139104664576213) (lf 123157516910646)) (node (lf 100067236438150) (lf 5973385237) (lf 3490079) (lf 16241279062))) (node (node (lf 43433863536651) (lf 133603213598867) (lf 14967070927) (lf 3539307)) (node (lf 30238650327059) (lf 12953452704) (lf 139104396091627) (lf 105563719991326)) (node (lf 999887088878010510) (lf 6241755149) (lf 8121131065) (lf 131953878499386)) (node (lf 102816082649227) (lf 48934106603545) (lf 3162419) (lf 15704342629)))) (node (node (node (lf 106662426919046) (lf 1360113478899417102) (lf 50033349713947) (lf 3293509)) (node (lf 113811198697607) (lf 12282380438) (lf 827491) (lf 3375485)) (node (lf 119307817394325) (lf 1630279) (lf 132507057856689) (lf 14630469667)) (node (lf 53330676293649) (lf 7583948873) (lf 1958111) (lf 14630469699))) (node (node (lf 9740205152083657170950) (lf 35737416622097) (lf 1810525) (lf 3342675)) (node (lf 1204243) (lf 1414163272302936090) (lf 13282196222757233557544) (lf 119856431841296)) (node (lf 120407194820755) (lf 15638012041) (lf 134156727894226) (lf 128654538260526)) (node (lf 417827) (lf 102158438002440724053245970) (lf 3293453) (lf 123159127523406))) (node (node (lf 1155085) (lf 1466419) (lf 139103053766869) (lf 3162467)) (node (lf 14161436819) (lf 139101174472891) (lf 1071986469458690250) (lf 10201251864)) (node (lf 1288047087694594070) (lf 120410416439435) (lf 16712114389) (lf 133053121708086)) (node (lf 3825606697) (lf 14832804051) (lf 3260709) (lf 14630559834))) (node (node (lf 43433863667727) (lf 1548437) (lf 1843297) (lf 3285391)) (node (lf 47832447049751) (lf 680003) (lf 131957302051020) (lf 10603905054)) (node (lf 2214846481) (lf 14832738445) (lf 136905574121688) (lf 12885450816)) (node (lf 102266259726474) (lf 66526426882073) (lf 3211577) (lf 131957099724906)))) (node (node (node (lf 2617434119) (lf 97318524510351) (lf 1558295504352788506) (lf 3162443)) (node (lf 7600842271574514024582) (lf 35737953558569) (lf 16040927459) (lf 3539325)) (node (lf 1269787) (lf 13893181639) (lf 132507124957360) (lf 16241279011)) (node (lf 106113677910161) (lf 7583948817) (lf 3195139) (lf 15704342595))) (node (node (lf 1138699) (lf 62126769446957) (lf 68725718605909) (lf 3359067)) (node (lf 3422740499) (lf 103366643761306) (lf 136905372803273) (lf 131951059927056)) (node (lf 120409073868947) (lf 58829979639883) (lf 133605831098546) (lf 138550143057966)) (node (lf 1368103) (lf 1089987672217763986) (lf 3375389) (lf 133054732320846))) (node (node (lf 1171471) (lf 12550856883) (lf 1008927827197329612) (lf 3178857)) (node (lf 10268876947) (lf 1581121) (lf 1071985919098699946) (lf 128653061865496)) (node (lf 88521357615255) (lf 8634004080183119200394) (lf 991287) (lf 12482797626)) (node (lf 32438747504683) (lf 16443482325) (lf 3211559) (lf 136354072559706))) (node (node (lf 113809185431691) (lf 1499191) (lf 123710025212065) (lf 3482023)) (node (lf 100615985504407) (lf 1728707) (lf 1974511) (lf 128653464518686)) (node (lf 35736342749209) (lf 5302214671) (lf 16712007896) (lf 119859653066816)) (node (lf 4094009387) (lf 53332287234073) (lf 3506491) (lf 133057014022256))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138555109113976) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315267629) (lf 136904298930377) (lf 3473729)) (node (lf 113810124972175) (lf 3691405351) (lf 123709958095008) (lf 3252619)) (node (lf 819738705199775878) (lf 11953940565911115726914) (lf 16040943791) (lf 11677319203)) (node (lf 2214797329) (lf 1071970524325265550) (lf 1711436585126035516) (lf 133053792796736))) (node (node (lf 10134610055) (lf 1071953480082833550) (lf 120410684874907) (lf 3359055)) (node (lf 97317584773263) (lf 66524816023593) (lf 16040878247) (lf 100065222246416)) (node (lf 6107389979) (lf 729161) (lf 7852679219) (lf 11677491246)) (node (lf 123708011454617) (lf 7584096273) (lf 3350935) (lf 16241942642))) (node (node (lf 11476770955) (lf 132504104607919) (lf 6510321749) (lf 3318163)) (node (lf 10403094675) (lf 68723839311931) (lf 1630362445917470762) (lf 95667712540696)) (node (lf 4093861901) (lf 99740291233316286277107722) (lf 139104933028083) (lf 113261912113206)) (node (lf 12282355879) (lf 7852433491) (lf 3408159) (lf 827478))) (node (node (lf 43433863553039) (lf 102816619585683) (lf 15101321435) (lf 3391851)) (node (lf 30238650343447) (lf 106115557105825) (lf 68726792478765) (lf 95668115193886)) (node (lf 720663361889681550) (lf 7315497035) (lf 2039929) (lf 123157785346106)) (node (lf 58827026554891) (lf 12617969311018801217558) (lf 3457327) (lf 133055940280416)))) (node (node (node (lf 1204363) (lf 1433647) (lf 1008925627771322520) (lf 3178821)) (node (lf 113811198697611) (lf 100617327796375) (lf 13060808269526108487714) (lf 3449251)) (node (lf 88520954929289) (lf 1745097) (lf 1974385) (lf 1597475)) (node (lf 6509830161) (lf 6510207053) (lf 139104597409980) (lf 13826023502))) (node (node (lf 13355901063) (lf 62125695688749) (lf 999920078253801626) (lf 3293521)) (node (lf 792713258540826760) (lf 33539064487963) (lf 130857454583974) (lf 13087408144)) (node (lf 50029859659787) (lf 13490512009) (lf 134706483716275) (lf 119858445107246)) (node (lf 1008911880453079184) (lf 47834460741651) (lf 3383707) (lf 16913031292))) (node (node (lf 11476885643) (lf 131954281685166) (lf 123709890978005) (lf 3490145)) (node (lf 14161207443) (lf 68723839311917) (lf 130307900137643) (lf 10201096216)) (node (lf 10478164998020239933460) (lf 129207314784459) (lf 16980549875) (lf 12214640694)) (node (lf 3288670247) (lf 7852499029) (lf 3522847) (lf 16643981398))) (node (node (lf 25840603750407) (lf 1548467) (lf 14967070879) (lf 3260781)) (node (lf 47830836371475) (lf 1597507) (lf 132507057873101) (lf 10603749406)) (node (lf 999886538786652302) (lf 14832738507) (lf 8121032761) (lf 133053390143546)) (node (lf 129205167055019) (lf 53332287348809) (lf 3309875) (lf 16107044965)))) (node (node (node (lf 1105927) (lf 1360113478899384334) (lf 1558296054712647754) (lf 3342661)) (node (lf 113811198828687) (lf 100617260679318) (lf 860261) (lf 3391869)) (node (lf 720660063086346376) (lf 47834058006599) (lf 132507124990184) (lf 15033172003)) (node (lf 88521357598865) (lf 5302198289) (lf 1949918) (lf 14631329882))) (node (node (lf 84122371432583) (lf 62126769446959) (lf 53332555817045) (lf 3359063)) (node (lf 1543675923) (lf 1414162721943142426) (lf 16712081641) (lf 123154966773776)) (node (lf 102815008776331) (lf 1663051) (lf 134156727894194) (lf 131953073193006)) (node (lf 811043) (lf 133605361361107) (lf 3244303) (lf 13825253454))) (node (node (lf 5167521805) (lf 32439284424723) (lf 139103053766861) (lf 3260771)) (node (lf 1220629) (lf 16980091067) (lf 1071986469458690218) (lf 119856968712216)) (node (lf 1288047087694594062) (lf 129206509461643) (lf 16980549845) (lf 136351656640566)) (node (lf 3825541129) (lf 16443416787) (lf 3309861) (lf 128657491050586))) (node (node (lf 81605370723237347941498886) (lf 2007229) (lf 6510321697) (lf 3375473)) (node (lf 87421443301523) (lf 811075) (lf 138554371817676) (lf 119857371365406)) (node (lf 4362346527) (lf 15906480269) (lf 16712106216) (lf 13087801408)) (node (lf 128654538793098) (lf 66526963769429) (lf 3359035) (lf 133056611369066)))) (node (node (node (lf 4764917767) (lf 97318524477583) (lf 122610379350227) (lf 3195211)) (node (lf 1187857) (lf 35737953558553) (lf 15638225095) (lf 3383707)) (node (lf 2080595987) (lf 13893165191) (lf 132506990739632) (lf 16643981347)) (node (lf 123705863954577) (lf 7584096333) (lf 3227907) (lf 15705071722))) (node (node (lf 1006739467) (lf 35737416572945) (lf 6241869909) (lf 3391835)) (node (lf 5570224147) (lf 102816283967642) (lf 136355549880520) (lf 133050571571216)) (node (lf 120409073868939) (lf 50033081278475) (lf 2007157) (lf 102266795671606)) (node (lf 30239724216359) (lf 1089990970752647314) (lf 3391773) (lf 136353267253326))) (node (node (lf 17043571204107) (lf 12282388627) (lf 1135030266232520916) (lf 3211625)) (node (lf 116558434312338) (lf 1441187618913452080) (lf 1941613) (lf 131951596797976)) (node (lf 122606352326811) (lf 8634058123378647646346) (lf 942167) (lf 13087752250)) (node (lf 58827026571307) (lf 5973401683) (lf 3162411) (lf 138553095848026))) (node (node (lf 87420906365063) (lf 3825655859) (lf 123710025179297) (lf 3539313)) (node (lf 100615582834823) (lf 1859779) (lf 16175194319) (lf 131951999451166)) (node (lf 53328528793625) (lf 1504245711217672206) (lf 2072701) (lf 123158187999296)) (node (lf 3020251149) (lf 66526963769369) (lf 3522875) (lf 136355548954736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202635b82390e61 0x202e11c82430e49 0x202c35282370d55 0x1fa41cc87be901b) (w 0x1a7c2e2480f8ffe 0xe22409c6031023 0x1a7c30148158096 0x206640982e2902f)) (q (w 0xffc36f481b82aa 0x55240ec7ff0fca 0x2241c4481f8262 0x182e2d6860a9043) (w 0x173417285ab0c11 0x209609887669047 0x178a413c4910955 0x204432448298d3e))) (q (q (w 0x17da416c1591057 0x20be32485f78d3e 0x20c637f83a70d45 0x6ec30a86470bad) (w 0x205c2f14833860e 0x20de1d386ba906b 0xe2241cc69f0ced 0xd54217883b8092)) (q (w 0xc4c1a58388907b 0x173e2d685ce907f 0xaf22dcc6510b71 0x85408e884183b6) (w 0x16bc2e285e302ae 0x3fc0e282988bc7 0x211611b82e49087 0x211e2f3867d0b95)))) (q (q (q (w 0x1aaa424c0e10529 0x4c40ab484b874e 0x1cb2427c185109b 0x1d5a428c73b0ab6) (w 0x1d22429c55b0ac6 0x215642987cf0aba 0x1bac42bc1e50429 0x60435b48598dce)) (q (w 0x9b400a485b830a 0x217e0cf816c90bb 0x96c2e886910bd9 0xb1c16f45ed8376) (w 0x218e423815690c3 0xac4432c5f70c05 0x219e0c282c705c2 0x21a623581a102d9))) (q (q (w 0x121a435c4ed0a2d 0x71c256486d88ce 0x21c62a3853890df 0x21ce171881302b1) (w 0x184a43ac4090911 0x192a2ddc5bb0cea 0x1d2243bc6970d32 0x5243cc16901fa)) (q (w 0x16bc34a487b8f26 0x193e328864e90fb 0x19f4315487f8c12 0x18b6328862c8c57) (w 0x181243ec87d0b89 0x18f2440c6970d32 0x221632488838d3e 0x17e2443c5ab0bf9))))) (q (q (q (q (w 0x222e2e388898d32 0x1a52443c8870c85 0x1ddc00a488d9106 0x22463cd8014911f) (w 0x36a449c75f0029 0x121a06dc3070b76 0x1024201831308b6 0xc4a2ddc4690912)) (q (w 0x179a44ac45b08b2 0x181c10b85e78b52 0x440098140912f 0xbec17e84289133) (w 0x17ce34f85f29137 0x18e244ec2550565 0x1a7c31b46398d1e 0x1f442ad88068c6f))) (q (q (w 0x171641c85c48d1f 0x1dec44fc5630e81 0x228e2b186f49143 0x1d1400a48a58dd2) (w 0x17ae2d685ea914f 0x1dec3a482a10f9d 0x22ae2b187589153 0xc4a456c1c70535)) (q (w 0xfc43ab48af88ae 0x1a5a458c74d0e92 0x16ac2e646978d32 0x17d434985d28b57) (w 0x156c3f445cd8376 0x2340b545f58f8a 0x1d1c00a88b3826e 0x183c18348b58e8a)))) (q (q (q (w 0x22e62358596916f 0x22ee3b1855b0ee1 0x22f637a855b0e05 0x176245fc40b10a9) (w 0x5a22d3c1bb0b4e 0x230609985d981ee 0x102c461c5470af1 0x231e2a58578918b)) (q (w 0x232615d804f0571 0x5ba465c87f05c5 0x1e1a466c09708e2 0x1fa2467c7890ab2) (w 0x1e1a468c74d0aba 0x1f9a469c77b0abe 0x235e3e288d58abe 0xba246cc50d0b2d))) (q (q (w 0x151c29b48db848e 0x237e24884d691bb 0x165a470c89705c5 0x71c11348e388d2) (w 0x189e34f862691cb 0x14f2473c6990c7d 0x225424148e98922 0x15d2475c57d097a)) (q (w 0x18ac2e548ed8a8e 0x23c625b87ca91df 0x15e2479c4f30a35 0x69c175840b04ee) (w 0xe0c026809891eb 0xdbc18948f78716 0x23e6243838305f6 0x71c47dc26f0525)))))) (q (q (q (q (q (w 0x23fe0e3822891fb 0x23c286838900a6 0x240e162876e9203 0x12c2482c2d10e79) (w 0x562483c2f905fe 0x173415548239046 0x522e6c7f30557 0x1e3c00a49098e52)) (q (w 0x243609287d29217 0x243e10b884702b1 0x2446169825d0571 0x244e07c82670529) (w 0x19ea48ac3310a39 0xfc439d49178b52 0x110c3e949198e5a 0x1a7c332491b8fd6))) (q (q (w 0x247618f838a8d3f 0xb2c48fc1e50569 0x248e11a82e49243 0x131c28988390cc9) (w 0xbe417d83828ccb 0x249644082e09073 0x1f2a493c69f0d29 0xbc1c54929874e)) (q (w 0x24b643282b29257 0x1744497c6910b31 0x79c498c1bb000e 0x8ac28d41e783be) (w 0x24d60f282189267 0xe2052c0a5022d 0x20d417149378666 0x16640034939842a)))) (q (q (q (w 0x1a5c33c45998b36 0x19e6123851c8b37 0x179249dc53f0b05 0x1b8a2fcc5f90d32) (w 0xad249ec29f0542 0x79439d486590ca 0x16b42ff473b8ee2 0x17fe2fb86948b5b)) (q (w 0x137249fc09302d9 0x135a4a0c04f00a2 0x13426e494389be 0xa8417249458096) (w 0x25261d387ba928f 0x16a633d85a90c0d 0x1bfa33dc4ed0b19 0x24a4359494b874e))) (q (q (w 0x13c025816a9253 0x22be22a88ae929b 0x17ec4a7c67d0cd1 0x164c13b858c92a3) (w 0x255612c82b292a7 0xad24abc1e50991 0x199a4acc4c912a2 0x12e428b46678d32)) (q (w 0x2576115851c92b7 0x257e17d82fd0865 0x18c630786910c61 0x183c30ec6910c39) (w 0x5a24b0c3070686 0x8d435e49638342 0x83c11b89658e6e 0x2596406896492cf))))) (q (q (q (q (w 0x1e224b4c4e10b0d 0x14341c442a38546 0x25b6228831292d7 0x25aa4b7c3d90625) (w 0xe743554971812e 0x25d627f859692e7 0x1d6a4bbc4070625 0x113c4b6497983ca)) (q (w 0x25ee259857c92db 0xe324bec1f10451 0x161a4bfc50d012e 0x2b22d7c5af0d2a) (w 0x260e03c89818076 0xc1c003892f0c1d 0x261613782ea925f 0x5aa4c3c2571261))) (q (q (w 0x123429b498980f2 0x263625985769317 0x263e0b580cb10d1 0x1f0a4c8c269057d) (w 0x67c0b54993824e 0xcac190499580f2 0x232e4658478932f 0x117e22f831108c1)) (q (w 0xa52230c2690535 0xf7429a499984d2 0x11ac0cd88c09337 0x267e1f98478933b) (w 0x1a9a4d0c4530b21 0x237a4d1c72100c6 0x20ac23c48df8a06 0x10b24d3c155134b)))) (q (q (q (w 0x5524d4c43306de 0x9a429e49ab81d2 0x26be12f8294935b 0x55a4d8c6990b8d) (w 0x60415989b39116 0x6a424349b5858e 0xce419f892e936f 0xcfe44582b48673)) (q (w 0xd724dcc1231356 0x26ee216842900a2 0x13da4dec2d105c1 0x4ec15d49bf86e6) (w 0x105c2d7863c9383 0x270e27084c48b5f 0x16544e2c4b70a39 0x27261f08478938f))) (q (q (w 0x207c31fc9b10c7d 0x121a4d8c1310836 0xeb449749cb8b2a 0x100c18943b38766) (w 0x10044bb44038812 0xcf4092841a92ef 0x26fe4df8516939b 0x19a6334867d0c81)) (q (w 0x19f613982770571 0x1a824e7c12302a9 0x8401d49d182ea 0x106a010c0b30162) (w 0x14441d49d38872 0x106444284789077 0x1694300862493ab 0x5b24ebc007068a))))))) (q (q (q (q (q (q (w 0x9a429b49d9832e 0x14d4139853c93b7 0x277e130853693bb 0x59a4f0c3990e61) (w 0xe1a4f1c079032e 0x185c18343878b2a 0x279601884ac8c2f 0x5ba4f3c5050b2d)) (q (w 0x22042c349e9811a 0x27b60d2848893d7 0x26f24f7c82b02a9 0xe0a4f8c6530c16) (w 0xaca4f9c3890056 0x69c17549f58596 0xb2c15c872293ef 0x5c424349f98582))) (q (q (w 0x27f624889dc93f7 0x1a924ffc0f502a9 0x1a443074a01873a 0xa52307c3070caa) (w 0x140c2cb4a03819e 0x281e0fa84dc940b 0x1c844efc54b13bd 0x2826248872d0ac6)) (q (w 0x19d4309839f060d 0x282e2c085450d02 0x12ac25680310641 0x283e18f84b0941b) (w 0x2142508c4bf0955 0x9dc15d4a099412 0x285625b85749427 0x136a50bc5470b19)))) (q (q (q (w 0xcdc26d4a19902a 0x4c415b4a1b83b6 0xd3c2288428943b 0x288629f8584943f) (w 0x288e2a582610a71 0xc1a512c1310835 0x5c44e546158c2a 0x289e27d85969397)) (q (w 0x190a318c631060d 0x4fc21946438ca2 0x18f640b863c9453 0x11542c6481785c2) (w 0x27c64f8847888ab 0x135c26a805306b5 0x28661ab8a189457 0x1222516c4590b19))) (q (q (w 0x120a517c48707b2 0x12dc28b4a3188d2 0x5a4024816c9467 0x6a43524a358b2a) (w 0x1940ab4a378e4a 0xa5401682929473 0xeee17e83ba9477 0xd6a190c2f90641)) (q (w 0xbf41de435b85f6 0xefe17e83be877b 0xd721afc2fb06bd 0x11c44b8435d85f6) (w 0x259616e896492e3 0x265a4bfc47112fd 0xbcc1a3499785f2 0xd161798344868f))))) (q (q (q (q (w 0x12d21a1c2f30685 0x126c2a244b5892e 0x96e0da825a8a8b 0x13a2275c49909d5) (w 0xbd41da44e98932 0x7ae0d981ea876b 0xc6a0e1c1b10385 0x6dc247431b85e2)) (q (w 0x123e2358994836f 0x27ca4cac08b12f9 0x11a42444a3d88d2 0x17b60da85ec947f) (w 0x275a2e6c71f0b99 0x6cc0f349d785e6 0xce6179833883cf 0xeca520c46b090d))) (q (q (w 0xc3447c43b385ea 0x168e2d1800691f3 0x1a2d2c5a5000d 0x167c003459d8b3a) (w 0x1e2d080068b3f 0x6ea2d0c5d10375 0x17540dd45d18ba6 0x6ee2eb81ba8ba7)) (q (w 0xc1a106c5e10419 0x184c18345d58c22 0x175e3448564860f 0x15922f0c68b0ac9) (w 0x1a642df45658d1a 0x170632885c08b7f 0x19522e1c60d0b85 0x1a442ed460d8d22)))) (q (q (q (w 0x177e34885de8bb7 0x1672308c6930c3d 0x1a4c2e8459d8d26 0x175634985d48ba3) (w 0x195a2cfc6870b3d 0x19d433746138cea 0x1e33a80068c3f 0xc1a2e9c6750ba5)) (q (w 0x191c2da43078cea 0x186e323861a8b6b 0x18ba311c6470c45 0x191c2d1462f8c8e) (w 0x185632386148b47 0x16922f8c6010be1 0xbdc0db45a58c02 0xbfc00a41b7892a))) (q (q (w 0x191e28389948c03 0x52328c4ff1479 0x1e9c00a46558de2 0x19be3d180148caf) (w 0x26e233ac7ab0029 0x3541dd468782e6 0x1a2e44482b28d13 0x121a346c12713e9)) (q (w 0xb141704691886a 0x1a6602781f68d27 0x34c4cac1f7057d 0x18fc4d549b9801e) (w 0x27d63638125139a 0x17ba51ec63f02ad 0x10ba2f7c25b0b46 0x3a44e74a4386a2)))))) (q (q (q (q (q (w 0x171a523c171148b 0x4944ff468b8d16 0x266e1ea899a93ff 0x292629b83d70a79) (w 0x292e1bf88ef02ad 0x21442ba849d0b2d 0x293e27e8596949b 0x1341af4a518e6e)) (q (w 0x165a529c38b0706 0x295e3958a558a12 0xf641ee8a4d1335 0x29664bb8850949b) (w 0xc4c52687290906 0x13dc28b4a4d8e52 0x296e31f841c89ef 0x270a516c4f51459))) (q (q (w 0x3bc2d24927924e 0x169a52ec15901e6 0xcdc1c44a5f859e 0x161c446841a94c3) (w 0x298e1658443024e 0x2144532c5491429 0x273433489c294cf 0xcf421a899b091a)) (q (w 0x69422189f494d3 0xe7424586a502e2 0x1ca4189873714d2 0x1cac23586e70e5a) (w 0x2934233872f08d2 0x27324faca090e6a 0x299c4fa4a4d8886 0x28b24fac7290626)))) (q (q (q (w 0x27d439e854d14ce 0x296450487290626 0x67c50049f58e52 0x28da52cc4891403) (w 0x55c2c3806505a2 0x191444185cf0d2a 0x29643738125139a 0x10d4244817109c2)) (q (w 0x282439a848314a2 0x27ae4f582e2946f 0x27e251bca3714ad 0x161c0ed872104d2) (w 0x1a5439184c90ac6 0x19044418a63129e 0x27e619e8443139a 0x1b9c52cc72d09c2))) (q (q (w 0x28dc234872b08d6 0xeea51bca090e6a 0x12dc4284a67819e 0x1cb44fc84df0a2e) (w 0x29ae25b857c94d3 0x28de51b873710a2 0xbaa536c48d1385 0x296439b4a6f8582)) (q (w 0x158c3904a598e6a 0x12c0fb4a7184d2 0x29b2539c16b057e 0xeec320853d129e) (w 0x29cc08e81330836 0x1c8c221841314e2 0x1cb439a84e114c6 0x27d424383110902))))) (q (q (q (q (w 0x28045048737146e 0x1b9c39a833d0e6e 0x160a500ca0914b2 0x280452b459b8b36) (w 0x19a6334841c9403 0x1b9a51bc1d50bd9 0x11ac396872b13f2 0x1cdc2708a0108d2)) (q (w 0xad24fcca090e6a 0x293c4fc49b39366 0x29661d585389403 0x11ac3958a690dcd) (w 0x27e427e8a0108d2 0x17b24fcca090e6a 0x164159814d01b2 0x1314263834103d6))) (q (q (w 0x18342ef85b5036e 0x202c11e85a10376 0xb8c170856303aa 0x16fc44486670c06) (w 0x4940aa85c71022 0xb04383873301d2 0x1caa06cc72502e2 0x1a942cb8509073a)) (q (w 0x364373814d833e 0x121c20586c705b2 0x137c27987370906 0x21442a38a170b22) (w 0x1cd41b085210e5a 0x27e439e845b1412 0x2c0a240d993ea 0x1cac1ce8a5083d7)))) (q (q (q (w 0xd064db86a514aa 0x262a2dac1251355 0x199c15984c504aa 0x5cc4d585c71112) (w 0x177e16082d50e46 0x180c171822b0041 0x26ac1ce88110d4a 0x1b1c2ef872502fa)) (q (w 0xcf4396848b0816 0x282439a84690e56 0x494160837709be 0x11ac37385470b22) (w 0x285c279873701b2 0x1cf44fa845b10a2 0x11fc2bc45df93f2 0x21442a385df0d4b))) (q (q (w 0x3664fc873d01b2 0x177e13581010529 0x202e2bb84a10525 0xa524c5c4b7137d) (w 0x8ac4f549bf84aa 0x12dc28b851d09be 0xa4c0e5890893d7 0xd024fcc269027e)) (q (w 0x20ca1a0c45108ce 0x161c2c181e1079e 0x1c8c18b82c7056a 0x1ccc28489f90e56) (w 0x165c08e87070e4e 0x180c1f389bd054a 0x204444486970c72 0x3a44d585c70b92)))))))) (q (q (q (q (q (q (q (w 0x10bc1d583b9023a 0x14fc29a49f98852 0x241424685831403 0x171c33386971386) (w 0x119c4d4811d1356 0x241639e84e102e2 0x22da528c1f71321 0x161c2c1860d079e)) (q (w 0xf9c0db8317058e 0x199c34b86391386 0x1ccc52385c70b92 0x3a427083610e4e) (w 0xc5c5288722862f 0x1cac48283ab084e 0x27e419b83510692 0x158c390814d0dce))) (q (q (w 0x1cd4290873709c2 0x121c0b8873d06c2 0x119c228848307d2 0x120c20586c7149e) (w 0x114423383410e4a 0x13141bd83a8829b 0x18bc30681b7064a 0xa9411e81bb0b42)) (q (w 0x180c1f382e105c6 0x204404f86670c72 0x26ac0d585c70b92 0xc5e0b8815301d2) (w 0x57448481cb0531 0x1c8418b86e70272 0x1b1c16c87250ac6 0xee408e83e90816)))) (q (q (q (w 0x121c24182c10756 0x164439b8429085e 0x151c26f84f306e2 0x2144396814d142e) (w 0x364397846708a2 0x148423a87070e66 0x27d41b08a090e6a 0x53634b858481b3)) (q (w 0x576270833d0b5d 0xc5e39c855f0e59 0x1062192c63f0831 0xd062c2868d0a52) (w 0xd460aa881305c1 0x19c21b0c2551091 0x5b21bdc4e90c2a 0x94417643a980fe))) (q (q (w 0x13a623489e6884f 0x552294c5510af1 0x13d42c645af823a 0x10ba317c5510c1b) (w 0xd02363c337023a 0x10621a0c443024e 0x164a383c1250886 0x804275490584ee)) (q (w 0x64446549f5898a 0x18c631883b493f3 0xb82523c1db11bd 0x12e42554a518326) (w 0x29b6196851694d3 0x1c8a413c503104d 0x124426a48419082 0x14da539c50314e3))))) (q (q (q (q (w 0xd3c26a4a758a9e 0x92c1764a7789de 0x21ae27d886a94f3 0x11e253dc5a70cc5) (w 0x11e243bc58510ee 0x14da53ec2e110fe 0xcb42564a7f8a7e 0xb144fc4a818962)) (q (w 0x29c41b78a2a93f3 0x34c1de4a2b8922 0x11441a78a1f085e 0xa5250fc4670622) (w 0x3544dc4a8381a2 0x2a1627c84d49373 0xc3427e84b909ed 0x2a261348292950f))) (q (q (w 0x55253fc48d14fd 0x169c3424325864a 0x13541b984f89517 0x2a3e2378a4e951b) (w 0x12b425580310399 0x262e27e898a9523 0x145a549c3e90af1 0x12f41894a9589de)) (q (w 0x2a6625d84aa952f 0x2a6e255832b1419 0x2a7620684050625 0xb8254fc4bd0af9) (w 0xb1c1714aa1858e 0x2a962a985769547 0x2a9e2a982d70b21 0xaea288c5110b0d)))) (q (q (q (w 0x10d42414aa984ba 0x2ab627e851c9557 0x232a557c4a10531 0xbc4cb4ab1858e) (w 0x2ad608e81669567 0x285a492c9250b09 0xcc44134ab7915e 0xb1c40b432b8656)) (q (w 0x2ae616389ea902f 0x55255dc4df0b1d 0x183c0db4abd81ce 0x158c51187208c1f) (w 0x2afe42883170e5a 0x2a6c55f852d0aed 0x278439b84b709fa 0x214418b83790e52))) (q (q (w 0x278613482ba8e53 0x1ca442888c7062d 0x152c13185388e53 0x14d43448536957f) (w 0x1ca425d80d88d13 0x101c2be8851062e 0x214418b872901b2 0xd06165834081b3)) (q (w 0xc4a394c0d914ad 0x14fc2bb4a5789de 0x10e02189609583 0xc4a561c4f31539) (w 0xf5c1894ac58696 0x22dc30e8344958f 0x18be3178312868b 0x29760ab812114b9)))))) (q (q (q (q (q (w 0xe0a564c13102b5 0x3840ac4acb863a 0x2b3e2a08584959b 0x90611e82410b4d) (w 0x144a568c0f502b1 0x15dc17484b30456 0x1854341854495a7 0x25be1b7896e8d07)) (q (w 0x282439a84e11415 0x1cdc29087270e66 0x1cce32586970e7a 0x145a505ca8b0a89) (w 0xc4427b4a8b86e2 0x2b5e2b9868895ab 0x131a27bca8b09ed 0x123408e81311082))) (q (q (w 0xf041e3868913aa 0xb0429f83a30e66 0x1a7c34b85870b02 0x1cbc23c86490c96) (w 0x1cce39e873709c2 0x1ccc39bc3e9118d 0x1b9c2b38a090e6a 0x364395846d08e2)) (q (w 0xfa4535473390a2 0x12340ed84ca9083 0x105413489ad057e 0x207c0aa8723023a) (w 0x194c2e783ab07ca 0x158c39086490d3e 0x19244418707082b 0x282439a873d08f2)))) (q (q (q (w 0x1b9c236872f062e 0x364395872d08e2 0x1ccc42087310e52 0x21443988729062e) (w 0x1cce0b882ea8e47 0x1b9c39881790e45 0x364395872908e2 0x1a241e985288e47)) (q (w 0x21442a384910a6a 0x364395846d062e 0x275239ec7290e46 0x105623c8415024a) (w 0x2462428c2550a6d 0x1cd420a83e91186 0x11c4373872d0e7a 0x364395846d0e5e))) (q (q (w 0x1cc43948723062e 0x1ca423886e702f2 0xc5e39880d90e56 0x12ba20ac1cb141d) (w 0x2a62373c1cb063e 0x2952391c509063a 0x11b42cb472988da 0x1cc421d83168e6b)) (q (w 0x1cac28487350e5e 0x4040b4431781b2 0x1cd644382b48e5f 0xc5c06c88e30e55) (w 0x36606c872b0a12 0x15e218bc2550525 0x101c44a472b8aa6 0x164239ec489090e))))) (q (q (q (q (w 0x28f452648878a9e 0x16342b985169233 0x8ac174451789e6 0x11340c788769413) (w 0x283e07e816c90ef 0x1062288c6970a21 0x12445084a3d824e 0xb406780149517)) (q (w 0x2b660e482269533 0x1a9a56dc39b0e8d 0x10e45584add874e 0x2b7e1cc87469563) (w 0x8141b583cd1065 0x20ce0a8814f03aa 0x1d1c570c39d0d4d 0x2b961d3875295c7))) (q (q (w 0x1d4c573c3990e99 0x27c622689f095d3 0x232a575c3990ea5 0x1a9a576c2d1089a) (w 0xaa43ab4aef8736 0x2bce56d86a695e3 0x137257ac04f0029 0xb2c2c34af78922)) (q (w 0x2bee0ed822495f3 0x1d4a56fcadf0ea5 0x7cc15f4add95ba 0xffc1548a7c95fb) (w 0x4a409685a495ff 0x8b411885a09603 0xb1c4328aa29607 0x2c1e1b484ea960b)))) (q (q (q (w 0x6ea584c43b13f1 0x14d2585c22d0462 0x89a586c3db07a6 0x124458640818102) (w 0xe36047838c961f 0xeea588c46d0711 0x9bc2c84b1387a6 0x2c5e0fc8228962b)) (q (w 0x2c6621780d30851 0x299a54aca9512ed 0x221420b4b1b87a6 0x4cc453488588f2) (w 0xdc41ad4b1d826e 0xaea58fc4dd09ae 0xcd40104b2184da 0x13e453840218166))) (q (q (w 0x29c619883128167 0x12442818b0f1536 0x98c2a585369647 0x2c9e0ce82ec964b) (w 0x2ca615e80d10571 0x1d4a595c1271241 0x4940ab4b2d95c2 0x2cc618e8312965f)) (q (w 0xb2c49085ff12d1 0x10b6457842c9667 0x10aa59ac1bd042d 0x17ac59a442b9076) (w 0x2ce62f58214966f 0x52432c86505c5 0x20ec0a24b3b819a 0x8a40278b169077))))))) (q (q (q (q (q (q (w 0x2cfe1ce86b6967b 0xa6233cc4b70cf1 0xbec4bf4b41838e 0x734258497f85f2) (w 0xb140c682e2839b 0x2476284891c9687 0x5aa5a2c5f90561 0xdcc22e4b478272)) (q (w 0x2d2e2c8858f1693 0x1aa25a6c44d1665 0x166c2894b4f8472 0x15f42bc84b30a7e) (w 0x20d641a82128b37 0x281a5a8c3370995 0xac2584b5389f6 0x40443d402b8052))) (q (q (w 0x14241c44b558206 0xef41ea842e96af 0x6f418b4a299452 0x2d6610982b1062f) (w 0x2cea5adc5eb0b5a 0x2d7614c82930206 0x10b25afc5390fcd 0x2252216c313076e)) (q (w 0x245452b4b61863a 0x29c42bb4a578a36 0x13c4137858e94e3 0x2d8c17e8a7096c7) (w 0x2c342a385370a6a 0x13725b1c5470af2 0x1aa25b2c4d706e2 0x2da63b08b67873a)))) (q (q (q (w 0x1dfc5b5c3990ef1 0x2dbe1cd86bc96db 0x2dc603380750d45 0x2dc437980630d61) (w 0x2dce59f87b496e3 0x1e125bac3990f09 0x60c3554b6d96da 0x1be25bbc77f0dda)) (q (w 0x1f125bcc6f30732 0x2ba43a34b7b8732 0x244cb81cc95d3 0x245c289499783ea) (w 0x48c3794b7d8c9a 0x48c37f4b7f8ec2 0x158c3e24b818eda 0x2e1622684789707))) (q (q (w 0x2df61cc87c116fa 0x2e0c5be856311e1 0x45c0b88ae90966 0x12c4115802f004a) (w 0x5401581c9044e 0x98c138899703e2 0x2a6c26f830d081e 0x11b453980b309ba)) (q (w 0x140c344842308ce 0x35417e8b63140a 0x2c341f485370a6a 0x1a2453b8a70804b) (w 0xbf4586802509f6 0x158c3e140258a6a 0x22ac3e844238e96 0x29c65c1874c932f))))) (q (q (q (q (w 0x15e25bccb790dfd 0xe643794025804a 0x1ec25c3c6ff16fb 0x2e2e3e58b898732) (w 0x2e363bc80750dd9 0x1e1a4bec50712f9 0x5b25c7c6bf048a 0x17625c8c0fb0122)) (q (w 0x142c11245d9826a 0x2e561cc866e9727 0x24fa5cbc39b0d51 0x4dc15e493f88e2) (w 0x2e6e1ce86f29733 0x1de25cec39d0d45 0xa6a5cfc6ab073a 0x1aaa5d0c1c501fe))) (q (q (w 0xc7c0194ba38736 0x2e9654083208067 0x1de25d3c4910961 0x65c1d44ba39746) (w 0x2eae1ea83ba9753 0xa6a5d6c5910a72 0xe6c3b04baf81a2 0x1efc1ce87fe9763)) (q (w 0x25261cd89489767 0x2ed63d983990fb1 0x1d9a27fc4ff0a39 0x196c0db4bb78876) (w 0x1e125ddc5a71773 0xe6435e4b6b96d6 0x10cc4d4835c977b 0x2efe1cd86ba9353)))) (q (q (q (w 0x2f0621d844d0fbd 0x163a5e1c3a70d7d 0xb4c1754bc58a8e 0x13d61b984f4978f) (w 0x59a5e4c4b30959 0x29625e5c13301ee 0x2cfc3f24bcd8a7e 0x1aca5e8c7b5179f)) (q (w 0x2ef43584bd38736 0x2ef65e889499292 0x118e186830f08c5 0x121a48dcbc11235) (w 0x12345e4446388c6 0x2c8406985389793 0x2f5627086fc9643 0x2f5e2c784f50b21))) (q (q (w 0x2b625ecc4670775 0xb41134ad98056 0x22bc22e4bdb804e 0x2f7e4bb857897bb) (w 0x9dc33e804f0575 0x12c0fc4be184e6 0x6a42444be3844e 0x13b4482867a97cb)) (q (w 0x241627e895a8cf7 0x146625b84fd0a31 0x256e2a982d70b1d 0x2f9e379839b0d45) (w 0x1c025f4c5630dd1 0x12dc5524beb8abe 0x2fbe19e841a97db 0x17ba5f8c4b71179)))))) (q (q (q (q (q (w 0xac415a801b0182 0x20a42fb8213042a 0x17be0f282df0c06 0x17dc10a80410569) (w 0x17bc3018bf39052 0x2fca2f7c1e505be 0x7942634bf383ca 0x2fde21c86f697eb)) (q (w 0x2fe6190800b0775 0x2fee1ad80090641 0x22f2057c22b015d 0x9840124bfd8a96) (w 0x2ff42488bff8a6e 0x12445b14bfd917a 0x300e25d857c9803 0x301627784b90625))) (q (q (w 0x301e5b284f909ad 0xe12410c4691041 0x11ac2444385870e 0xfc41fa86d8870f) (w 0x1b8c1f987e89813 0xffc36a4c0b9812 0x2ebc3974c0d8f8a 0x30343e74baf8202)) (q (w 0xcf43fd4c0b9816 0x1b4c1f987b0981f 0x304e13982929823 0x1b7247fc50b11fd) (w 0x1f9a60ac7e307e6 0x1b7a60bc6e107e6 0x12c1104c198732 0x307628385969837)))) (q (q (q (w 0x1c0260dcc1b044d 0x2af260fc55917fa 0x15f46054abd82e6 0x142c2cb4c2187d2) (w 0x175400281c29847 0x12d432e865f0bb6 0x1be2002c49703a6 0x175642d86a3032a)) (q (w 0x9ea32ec0750e8d 0x161406b82550a7e 0x222434b814f0566 0xc4a32fc2cb0b7e) (w 0x3ec453485b8aae 0x67c24340f781ee 0x124e17f8492984b 0x29da54cc2fd1531))) (q (q (w 0x13f45194a7789f6 0x17562ea8b769467 0x25ba5bbcc091819 0x1434410496f85f6) (w 0x3de07e80f69043 0x279a22ac54d08a9 0x3ec5d44c0988da 0x176623785d89753)) (q (w 0x23e22dac1730b69 0x226c4dd48f98622 0x18c617a86309137 0xd12341c49b0d05) (w 0x13ec54a434585e6 0x2a560c88aec9377 0x165a4c1c0091305 0x13f44f54aed8a02))))) (q (q (q (q (w 0x135c029835a93d7 0x9b45904c0d89aa 0x23e623488f884db 0x260a059c5030165) (w 0x140c5154983833a 0x2bfe0c98afe9457 0x2eb2545c5031515 0x5e43f54b2188de)) (q (w 0x263e235898e975b 0x209c24889e50641 0x7ae00481ea93cb 0x11e2613c3531621) (w 0x30ae2268c298c9e 0x1b0a616c2d905d1 0x7e2617c7c10736 0x25c411284cf00a6))) (q (q (w 0x2f8c1104c31812e 0x30ce19e8a6297c7 0xa5261ac101135d 0x9c14c4c3784de) (w 0x30ee34b89689873 0x12fa61ec585185d 0x258a25fc4ad1502 0xe6c3df496388d6)) (q (w 0x1be40d486a2987f 0x310e4b784869883 0x31160808a830e5d 0x1a22623c46f0b2d) (w 0x22bc5214c499336 0x5a2216c011085a 0x14c0fa4a4381fa 0x313626b84d51897)))) (q (q (q (w 0x312e46f8c4b14e5 0x12aa53dca7b0969 0x129c29b4c4f8926 0x123c02280ac98a3) (w 0x1144c14c5380f2 0x2d740e2801498ab 0x404081801498af 0x316e13b857698b3)) (q (w 0x195242fc08510bd 0xa5204ac095011e 0x2b3a62ec57704e6 0x9841494acf8596) (w 0x318623e859098bf 0x984631c1c70525 0x2e965d284b098cb 0x2334541c1011505))) (q (q (w 0x23364bf8c5718b2 0x2e924bfc55f0f89 0x137c4824c6792e2 0x31ae19e84ca98d3) (w 0x50a636c4671845 0xcd401d4c6f8196 0xcd6233842e8077 0xaea449c0131125)) (q (w 0x1a6415d4c718196 0x31ce16989110d33 0x1ef263ac4fb0a35 0x31de3fe86bf073a) (w 0xba263cc4430fb9 0x31ee16989110436 0x50a5cdcb9b0d45 0x31f659482bd00a2))))))))) (q (q (q (q (q (q (q (q (w 0x2a1263fc50d11c5 0x2a1617f82fb0612 0x1692640c4a90709 0x1692641c121023e) (w 0x9746394c8581ca 0x1404124822498e7 0x322613482b8990f 0x9a4544802d0529)) (q (w 0x323612e82949917 0xf642bc4c8f805a 0xa461c4c918aa2 0x30e620581048053) (w 0xa520e2c1c50451 0x141c26e4c938196 0x325e11c86a2992b 0x161264cc25d0525))) (q (q (w 0x1a545e6c419179a 0x157c37a4c9b8c86 0x327e5fe86fc993b 0x69c1764ca18e02) (w 0x329628488e29947 0xaea633c05318cd 0x284c4ed4ca785ae 0x32a625b8a909427)) (q (w 0x25c2655cca50641 0x26e429c4cad866e 0x2b662ca8ad8995f 0x37a12fc25f0525) (w 0x3fc0d640df822a 0x32c65ae8299022b 0x15da659c12302ad 0x12cc5604cb5896e)))) (q (q (q (w 0x32de2a385769583 0x1b524acc1e512b1 0x1d42073c0f501ce 0x1a8265cc73f03ca) (w 0x1d8a65dc18f0316 0x32f636586eb01d2 0x39c36480e90e91 0x854423884c81cf)) (q (w 0x330616c82ea997f 0x1ec265fc063197d 0x33163de8cc38abe 0xdfa663c4fd0959) (w 0x8dc1714cc980ea 0xa7c0be82e09997 0x333e6478298999b 0x362668c1d30969))) (q (q (w 0x76c115821b0426 0x31c400a4cd3837a 0xa54016827717c2 0x1f9a66ac2730526) (w 0x1f142fa855f0a96 0x336603a87b499af 0xd1266dc075121d 0x13bc54e434586ca)) (q (w 0x208a66ec57d1466 0x1a1266fc23500c6 0x96e12d85450be2 0x17c62b085630f99) (w 0x66c1c3c40b070d 0x338629f8a928d0b 0x1e12671c58508f2 0x2fd24b3c967101a))))) (q (q (q (q (w 0xbf44ee4ce589c2 0x9a429c4ce785fe 0x33ae60d8b5c99d3 0x134628584d103ed) (w 0x106a676c19b10e9 0x141461347358e6a 0x33be2ad87c2984f 0x312a678c5610e91)) (q (w 0x18c0ab4c4b841e 0x6840b54cf38262 0x79465f4cf588d6 0x28f41e480da997f) (w 0x2d42df88e7029e 0x32cc43d810b0b8e 0x22402e808f0356 0xcec3d8838913e6))) (q (q (w 0x1f1c3c88337067a 0x1bd43e1813102e2 0xdac02c40db8646 0x6aa02cc1711472) (w 0x294c04f832f0236 0x16dc02c87b100ee 0x2dc2cc859f0b66 0x53c0a8801901ae)) (q (w 0x3842e785c3109a 0x36c20d89b10c8a 0x4c40b887130f22 0x7a40f086f50f86) (w 0xc343e481e501b2 0xb74240847d086a 0x11a418e8a5280b3 0x1f243e1833d0f62)))) (q (q (q (w 0x11143414077861a 0x13844b485830892 0x1124222861681af 0xcbe29f885081b7) (w 0xcee2c284390f85 0x1602240cb450425 0x3fc14c45b386d2 0x15045dd45b78396)) (q (w 0x71c25f45418b06 0x85400d81c290a3 0xe8c30749f38426 0x160c22484450a46) (w 0xb8c302869712d2 0x1d437a460f89c2 0x11141cc8960968b 0x25a41d184390892))) (q (q (w 0x258617186050d2e 0xf1c29280c30c61 0x10e44e984170b0a 0xe643d883530f86) (w 0x220c19b87c70746 0xd4e30286970c06 0xf1e2d085db13e5 0x1ec43598089184d)) (q (w 0x17c2292c399074e 0x12443e64bbb8922 0x1f0a613c7cf0ab2 0x2140b54cf7867a) (w 0x291e26f8a4699f3 0x144617085110c09 0x33ee3e181310de9 0x55a5e9c24917a5)))))) (q (q (q (q (q (w 0x33fe37a8cfd80ea 0x249434d85711851 0x15ac53e469b8b0a 0x132a2b5c69b0ada) (w 0x17dc34f82b50d8e 0x1d245dd85368d37 0x4b42cc46c78f92 0x3406205857894fb)) (q (w 0x1b1c681c54b10a9 0x146a363c7490be2 0x23c428e4c05980a 0x32d43e54d058f96) (w 0x1a541d180d69a0f 0x35e27084c70d3e 0x34260ed87911a0e 0x86c0048cab095d))) (q (q (w 0x23c46828a8703f2 0x48c15a44af8f96 0x1384263866d0b5a 0x157468487c5095e) (w 0x14dc285848d10aa 0x1dec163857f0e92 0x1b1c26081db0dea 0x17c468185210ec6)) (q (w 0xd2c26d44af8e92 0x102c24544ef89de 0xc4c1958c028d8f 0x21545dd8b651492) (w 0x1f2428387490f26 0x340e2f887489957 0x137c5194cab9956 0x342612186b29a0b)))) (q (q (q (w 0x342e0c2844d13d5 0x112422284390085 0x25a44e180d70746 0x1e441bc8d0b0f96) (w 0x1472021c5210f8e 0x35e25b850b17a6 0x35c686c3990f95 0x138449d853681af)) (q (w 0x342c02187cb091a 0x1a7c34b80d70f62 0x21542ae86030c0a 0x1d243e2818505c2) (w 0x10d44fd881e8087 0x220c15984190512 0x35e09888110bee 0xb844b481710d21))) (q (q (w 0xb1c06b86030d2a 0x56420580e681af 0x6040328811142a 0x218435986030a96) (w 0x12dc28e822b0492 0x39c0aa41818a16 0xcd4241811d0816 0x270c4b48337086a)) (q (w 0x1814408869f0d2e 0x1f0c0bb82e10c06 0x2154163874901ae 0xcf433484c481af) (w 0x35c23387c30262 0x14dc29c848d0756 0x6043e5854b09c2 0x10c42a8ca50f62))))) (q (q (q (q (w 0x32d2021c6f5058e 0x342443940d78a96 0x1ec4114805d0112 0x14dc2bb84a10732) (w 0x270a0c0c1850a16 0xe641cf81b70686 0x904020865b0c4a 0xb8c40f815902aa)) (q (w 0x1a5430585cf0d3e 0x60429f85830d3a 0xa1406b87cb09c2 0x1c4c3e387c5030a) (w 0x33da020c521058e 0x12243d889c308ce 0x1a7c0d28a3f036e 0x90434a86b30cb6))) (q (q (w 0x13842cd85830486 0x15e42be853f11e2 0xa7c36a80410816 0x1f1c29080431152) (w 0x1dec16387490e26 0x12bc2f88cab0dea 0x1f2a020c7630e92 0x10e4f586051876)) (q (w 0x17f43218cad13a5 0x6063e189930566 0x1aca120c9eb0f95 0x90219ac085031a) (w 0x12be42a82418732 0x19a629e8a490775 0x1ec41638191095d 0x11ac3e2843908e2)))) (q (q (q (w 0x142c62387c31846 0x10e41638240895f 0x104257877a8483 0xe6c3e240418ec6) (w 0x6060c087b0895f 0xd8c1e183270d05 0x27ee20c858508f2 0x239c34b864913a6)) (q (w 0x30ee21c85c71022 0xacc2fe85f71935 0x157461d881f0512 0x326e09885210872) (w 0x2f3634b88e71799 0x328a655c5c70886 0x28e407386b3048a 0x32aa651c131103e))) (q (q (w 0x31fc3d88ca30262 0x1e443a48c9b0f8a 0x31fe37a87c30596 0x2bea64dc2451251) (w 0x2bee0ab82b500ba 0x3432651c1230ec5 0x68c1764cab848e 0x55451c80e70d66)) (q (w 0xc9c1e88682995b 0x161c0a7858506d2 0x15741b4c44d08f2 0x20442df86970c92) (w 0x328c6558cad0b8e 0x119c23687c50f62 0x1bd43a487911846 0x1d8c0208c7f0a42))))))) (q (q (q (q (q (q (w 0x31fc165876298ff 0x173c2d68afa98ff 0x32ae1d387c495f7 0x31fe3a48c7f0be1) (w 0xad4656c88b02b5 0x9140ba86b299ef 0x10437a8d0985da 0x1ec263fcc7f02e2)) (q (w 0x11ac6114d0b873a 0x9143598cab1a1f 0x10463f82470f96 0x344e1cd87b09a23) (w 0x1f2a68ac59708e2 0x34542808d179956 0x6840ce87c50d66 0x1046888c7f05da))) (q (q (w 0x1404618851a8083 0x32ac1cd87cb0f62 0x6840ce87c50d66 0x31fe2368d129863) (w 0x24c225cc4b90a39 0xb8c076829d0476 0x16ac301815505c2 0x17f42fb806100be)) (q (w 0x17e16382b3136a 0x17dc030c1230565 0x8ac17189318c06 0x26d6163804104aa) (w 0x5c43b186f50ef6 0x1f1463f85969957 0x1acc02f81310f86 0x1f1c389874904aa)))) (q (q (q (w 0x76c1114c7f8f22 0xa34158805d037a 0x17cc2fb850b02b2 0xa7c66686031022) (w 0xb1c3a486d501ce 0x69402f86b28447 0xb8415083690f8a 0x170432786030d2a)) (q (w 0x48c15985fd0bee 0x1e440b88cab0446 0x9543a487130f8e 0x1bd43bd82c70082) (w 0x1d8a02fc7630a42 0x1444582428d936a 0x207c3e581db050a 0x22461d89eb044a))) (q (q (w 0x1f0c23981310872 0x1bd423a82c70f22 0x271c68645118aba 0x165c288846d0f62) (w 0x14843a48c7f10aa 0xb82288c6f508ea 0x17ce40f8603050a 0xa34020850b0a21)) (q (w 0x14463bd86f50ec6 0x17f42fb85ab0be5 0x1bd43e181310566 0x15e421a8a208be7) (w 0xb84454840b090a 0xacc2fb86030d2a 0x14443e284670246 0x10412a87490be6))))) (q (q (q (q (w 0x1d8c37a877b058e 0x1bd43bd817700be 0x5f4146822280bf 0x9543b1805f0daa) (w 0x17c437a877b0082 0x9040c0405f8e92 0x21542858c470f86 0x6063bd82c704aa)) (q (w 0x1040c08d0f0f89 0x23c20c0c05f0ec6 0x6443bd42238732 0x2eec26e42418302) (w 0x110c4b487c90a0e 0x4e464387c30f96 0x2e4459d804f00a2 0x17dc34a816d0f26))) (q (q (w 0x11ac0b5811d0566 0x62436a405184aa 0x6343598051051b 0x5c412087c5066a) (w 0xb1c02087490302 0x14602f87630ef6 0x2dc00c8327125d 0x16141b5803f07a2)) (q (w 0x53c0ab815508f2 0x16ac327869502a2 0xacc2fe85f70b82 0x661658123089a) (w 0x1d8c020825502f2 0x1bd43c887c70e26 0x48c345815480bf 0x39c0d38984816f)))) (q (q (q (w 0x17c3e28051016e 0x9543b182cb0dea 0x5c4684405f8082 0x17e02886f500be) (w 0x2de3d884af0d65 0xda20c0c2471a2d 0x17dc2e0864f0d2a 0x60461842418bfa)) (q (w 0x1440d0819d0d66 0x144020898500be 0x1462ae87ce8083 0x185a02fc4030915) (w 0x13b402c418187ee 0x16442c789a1112a 0x1e4c12481af0a9e 0x14202cc77b058a))) (q (q (w 0x153c2c68515196e 0x14423e859680a3 0xad2028c249035e 0x14942d287c903d2) (w 0x111c3e183a30c2e 0x27e40f4cb090896 0x3b4078811b07d2 0x20442fb89cf01c2)) (q (w 0x2a417187c50c06 0x1443e58253034a 0x1f1c3c882750a16 0x48c3bd82c50e26) (w 0x14611587630dea 0x13b43e180770e69 0x163c4d08435112a 0x1640d7854f0b22)))))) (q (q (q (q (q (w 0xb143c985010492 0x16637a81230ef6 0xfc1d183cd125d 0xe7c46580ed01e2) (w 0x1e443e289cf02ae 0x180c40887130f8e 0x16fc091814f02a2 0x1de16282e30c0a)) (q (w 0x207c05f83c90c61 0xc8c3e18057147a 0x69444a84530d66 0x10d40a8814f00ee) (w 0x204444185bf110e 0x1f2c17186030c0a 0x1e4c3e3805100b2 0x1043e885210e92))) (q (q (w 0x1bd4091877b058a 0x24da028c22b0ec6 0x9d408c81170046 0x16fc050815080af) (w 0x16616282e30c0a 0x8a433d800903f1 0x15c21a83330072 0x17402c8119022e)) (q (w 0x20444e7815701c2 0x48c16282e30c06 0x1acc13a822b0ec6 0x232a02cc6f50492) (w 0x3c408c83e903d2 0x1f144e780e101da 0x48c38987c70f22 0xb8c30185f71022)))) (q (q (q (w 0x22fc08c40a1858a 0x204405089cf01c2 0x1643e582e30c06 0x8ac16282750a16) (w 0x1f443bd86f500a2 0x1663b187490082 0x27e41f4857510a9 0x18fc4e640a18f8a)) (q (w 0x26843d887c31472 0x13b43e480a10b76 0x16442c784350a2a 0x1e4c12486b30a9e) (w 0xce2050c22b0246 0x289407680f10792 0xc8c3e189cf147a 0x2254229814f0f62))) (q (q (w 0x204444185bf0b76 0x10d4301860500ee 0x2843e5888705c6 0x1f1c115805100b2) (w 0x1f443a487930e26 0x48c3bd82c50082 0x2f8a028c7630dea 0x237465b84910942)) (q (w 0x1043e8850b10aa 0x1de25b8cb680b3 0x2e22028c05100b1 0x180c66640598a1a) (w 0x48c050cabd1022 0x1d8c02886d5058a 0x14637a877b0e92 0x1462054c43b1479))))) (q (q (q (q (w 0x14468140bf89da 0xc8e0d2848a83d3 0x340c42a85471629 0x7a602081e90fa2) (w 0x95412c80510f99 0x1662028c7490ec6 0x55c07680f1007e 0x8142d08123139e)) (q (w 0x17f42e085ab02a2 0xb8c170829d0566 0x1d2438987c70f22 0x24c409184350ef6) (w 0x7a43bd82c50dea 0x22a201fc76300a2 0x22fc4614051918a 0x1f440be86d510aa))) (q (q (w 0xfc0c287c50082 0x1d242f886f50ef6 0x7a6026887a807f 0x17c2102c5470b21) (w 0x1f443a4885500ee 0x9fc15943398082 0x8142f8436985c2 0xe6419c87ca86d7)) (q (w 0x11c423587b10f8a 0x1f4201fc03f1846 0xce601f804105b2 0x1f4442a874906d6) (w 0x11c43d8436b8082 0x1f145f68c9a879b 0x12bc19c82e8895f 0x1043e8803f10aa)))) (q (q (q (w 0x2254203872a807f 0x1043e8803f0f26 0x339201fc36b10aa 0x10611b82c70c1e) (w 0x32d429f8d050b05 0xac21b5c7cb0673 0x76c257c213050e 0x1f242818bbb180e)) (q (w 0x1a5c1b5850f0082 0x181441485f70d3e 0x1e441158aa30c06 0xb1c39687490f8e) (w 0x1dec37a81850fa2 0x1f2c4788aac8a0f 0x1ec403a89388a23 0x1f0c46f8c0903b6))) (q (q (w 0x16142c1843909be 0x1f245dd80250a7e 0x17c434f86970082 0x8dc55186030c0a) (w 0x61442a85070a22 0x1d243e387910f8a 0x1f443bd82c70e5a 0x1d43d845078dea)) (q (w 0x15d629f8cb48a4b 0x301a2ddc2c706d5 0x7943e485031776 0x16ec28784af03b6) (w 0x181441485f70d2e 0x1cb43a48aa30c06 0x16ee11587d1058e 0x17ce2058a6b0f95)))))))) (q (q (q (q (q (q (q (w 0x1b542f9850f049d 0x1bd43bd85bb02fa 0xfc3b1850710aa 0x9426f893a8a0f) (w 0x1f245dd85bb91be 0x1a5c25781db03ca 0x180c30288290bee 0x17c428882371546)) (q (w 0x141c0bb82c70e92 0x1f4442a86f50ef6 0x141e01f87630e5a 0x17ce11582370a21) (w 0x1e4c3e588f119b9 0x12bc52385828c1f 0x181441485f70d2e 0x20fa498c2c70c06))) (q (q (w 0x140c23880870e46 0x1b54359860f1712 0x24c45518193032a 0x17cc2f88bbb0f26) (w 0x2eec012853f0a92 0x1d2439687d10be2 0x20a42fb84ae8c1f 0x9fc14184808e47)) (q (w 0xb1c391860310c2 0x183c3e481e50be6 0x1d243b187c510aa 0x1dec3e8803f0e5a) (w 0x295c24444818a0e 0x1acc27d819f145e 0x8ac11b82350f96 0x218227dc46b0f26)))) (q (q (q (w 0x6dc5fa460f906a 0x168c2d0865909ce 0xac412c82570b32 0x6fc2fb869f17e6) (w 0x218430786030382 0x9212bc1e5058e 0x1f3424885998a96 0xb1c3a482b104b2)) (q (w 0x96643086030bee 0x17c42ddc4910b75 0x181434b825903b6 0x966163874910c2) (w 0x183e14f86850da9 0x1f443a484fb04b2 0xdd4010851e84b3 0x121c4bb840b06e6))) (q (q (w 0x1f2c359819f0912 0x1e4c1158237046a 0x183c12b44fb88d6 0x215412c87c909f6) (w 0x1e443bd85070902 0x1cb43a487130f8e 0x95e3b187d1007e 0x1f2212cc28102b1)) (q (w 0x2eec2cc428183ca 0x29fc2c144818e92 0x92c288450797ea 0x1acc28384e10f96) (w 0x95414481590306 0x199c34b85ab0562 0x1f442f285e91112 0x6dc67285108307))))) (q (q (q (q (w 0x2c042fd865b129e 0xa2c1438cf70562 0x85410c822b0382 0x1f4438987910306) (w 0x23c427f41838a42 0x188c1a144ff8f96 0xd9421c85998cb2 0x33942648969036e)) (q (w 0x17ec2fb894f0d2a 0x8bc11989870562 0x1e4411584ff09c2 0xd963d887130f8e) (w 0xdb421c8599036d 0x8342c38bf50992 0x29ea106c69509ce 0x1f2c27085130746))) (q (q (w 0xdb638987c70496 0x13846728bc90a25 0x253c106836d09fe 0x12bc0de81bf0bf6) (w 0x142429085670426 0x83639186770f62 0x196c0db8b511621 0xad40988b010f86)) (q (w 0x8342f288890cce 0x1ec4359850906ca 0x1a4037807500c6 0x12043e4818300ba) (w 0xfc39687130f22 0x148412b87630fa2 0x4a453e41838e92 0x83465682b6841b)))) (q (q (q (w 0xa2c14381bf0b42 0xa240ad43658382 0x138428942af855e 0x1f44165818286db) (w 0x12ec54841838ec6 0x140c2a48b650626 0x1f24240cbbb004a 0x1e4c0c181db03ca)) (q (w 0xfc39687490ec6 0x1d2442a85f10f8a 0x179c10c41838dea 0xad467b85fb0516) (w 0x16ac15782b6895f 0x8642f285e91112 0xabe25782c906ca 0xe24243836f12ed))) (q (q (w 0x11a428481a9147e 0x1d403187b10d66 0x1f1c3c882af00ba 0x48c3a487930e26) (w 0x6fc4c342af8dea 0x6fe0ee81e30382 0x1f243a487930901 0x215415781db03ca)) (q (w 0x95c0c187d10e5a 0x1d242f88763007e 0x7062848b8a8307 0x11bc62382af949e) (w 0x1f140c187631326 0x1f242818d14856f 0x1acc16582411242 0x14843c88171033a)))))) (q (q (q (q (q (w 0x11bc29f833a8483 0x1d245dd8a05004a 0x25a429f8d068593 0x1f24226833b8b0a) (w 0xad42fb86950592 0x1f0c44189d28593 0x13742378695066e 0x2eec50285030b76)) (q (w 0xb240ed81e50f92 0x90453787490e5a 0xfc3968763056e 0x1f1412b81830fa2) (w 0x1d242f888550ace 0xade4bb84888483 0xbb2164c86d08a2 0x7940d082130456))) (q (q (w 0x11ac12b8a050f92 0x1cb43b181830482 0x1a4419d4365807e 0xdbe2fb86950677) (w 0xd942f286970675 0x1f441b782b1050e 0x28143e481e50342 0x11ac12b874910aa)) (q (w 0x1cb43b181830482 0x1d8c3e882cb007e 0x9062768c748307 0x95e11582370f96) (w 0x8ac11b85190f95 0x794263821309be 0xcee24684910f92 0xd96391860305bd)))) (q (q (q (w 0x24541e984f30625 0x1f2c27e8a150a32 0x7941b2822b046e 0x237429c8bbb0f92) (w 0x151c3c9825504fe 0x1d245dd8b6286df 0x285427f8a9a8903 0x8dc3e588f109fa)) (q (w 0x253c109833b0456 0x79415885fb0bce 0x1e4c1b784810f92 0x1b5219dc5470e92) (w 0x294450a85191586 0x8ac11b86030f96 0x79415883650bee 0xdbc24082830f92))) (q (q (w 0x1d8c3c985470676 0x60c01f872d0e92 0x21543a485f10f8a 0x1d8c3bd82c50ef6) (w 0x164427a8bc486cb 0xdbe2a38bed05b2 0xc3c188899b0c5d 0x131e4578590895f)) (q (w 0x30041b744dd8976 0x17c442a818306ca 0x1a42d143658e92 0x127c1c2436f80de) (w 0x81224fc1f50096 0x13d66008bc509ea 0x82428983290969 0x39c37a44ff8406))))) (q (q (q (q (w 0x1d24143833a8b33 0x14436a433b858a 0x1463bd8749053e 0x180c66688c50da9) (w 0xb1419d82b30bee 0x1bd43bd87490246 0x1cb43a487630be2 0x21541b28183007e)) (q (w 0x120414087228677 0x1443a482df0c06 0x13ec0c18763058a 0x1dec42a83650676) (w 0x1d242f8803f0e5a 0x14616c8204807f 0x1e4c461897708b6 0xfc42a83650306))) (q (q (w 0x60e0d4873c807f 0xfe3a4803f0be1 0x2f32140c8470429 0x2c1219dc4390262) (w 0x23fc106822b03b6 0x2e94015801715b2 0x71c3b187130f22 0x2c02106c50b007e)) (q (w 0x1c60aa815900e2 0x5c21a81e90861 0x76c08e8b0111fe 0x9ac29988670566) (w 0x1c4070829b04aa 0xe4c06d88b7041a 0x1f0c611846d0f62 0x71c21c8449088a)))) (q (q (q (w 0x180c40885f70ad6 0x1f1c3c8818505c2 0x1d8c16387c50e26 0x2e2a038c03f0f9e) (w 0x283a0f4c5010a1a 0x15ac36a8171066a 0x311c3e1843915fe 0x1d8c16387c50a16)) (q (w 0x1c437a803f0f9e 0xa6e07e8b40841b 0x1f0c21c8aff0daa 0x1c437a820d08de) (w 0x1f3c3b182c70f8a 0x1043e54071807e 0x1e445028a4f0f92 0x1c439687630f8e))) (q (q (w 0x61417086030d3e 0x1f143b187d1058e 0xdfc0f283468083 0x187400e801f0432) (w 0x36c45b812d1602 0x1d41c9815702b2 0x11143e1846d0f62 0x1042b584390892)) (q (w 0x180c40888290c4e 0x1f1c3c8818505c2 0x1d8c16387c50e26 0x1f44038872d0f9e) (w 0x10619e8734803f 0x17bc11b8a4f0f95 0x1c4c3c88a050f92 0x14843b182c704fa))))))) (q (q (q (q (q (q (w 0x1c6038872d007e 0x1f0c21c81910ad5 0x1bd4038812d88de 0x1f4416387c5003e) (w 0x1f3200fc7cf0ec6 0x1f3c00f80718ab2 0x8362488ba4803f 0xb1c19ac44d0ad5)) (q (w 0x1bd40c287cf0ec6 0xabc2cb44fb8f8a 0x16ee1308294855f 0x21ea27dc4fb0fa1) (w 0x5b4359807f0092 0x15ac0b8819510f2 0xb1c3e2827d089a 0x4b401f80fd0ec6))) (q (q (w 0x1f1401f84fb0bbe 0x1b543b187d1058e 0x7e3e7801f0552 0x4b63e685590f9d) (w 0x7e3e7801f00e1 0x13ee098889d0675 0x183e30186050bee 0x194c34e89fb1449)) (q (w 0x2a8c1158afb0c8a 0x1f0c21c81310c1e 0x1e4428688d908da 0x159c3b187d1058e) (w 0x1f140c28521003e 0x165c2808d0c8c3b 0x140630e87b10f8a 0x137c35982490a35)))) (q (q (q (w 0xe642c387cb0736 0x160a311c6050d2e 0xe4c28d84df0d06 0x111422485670f22) (w 0x181434b852117a6 0x189e2ca8d0d0c46 0x8ac32dc50f0a21 0x1ec428086271546)) (q (w 0x1f44163801f0c3a 0x14063b187c5030a 0x3432313cac10b05 0x1bd430e87b10a02) (w 0x10e455c45018f8a 0x1a5c287836a8c3b 0xb1c11582e30c0a 0x1bd43e281850ec6))) (q (q (w 0x143c28887d1003e 0x25842644691803e 0x1a7c0f284e117e6 0xb1c11b82e30c06) (w 0x13244f387c88993 0x1f1c3c886910f96 0x1bd40c287630fa2 0x1a46280872d0f8a)) (q (w 0x1f0c30785f31545 0x1f44163869108da 0x1bd40c2801f0ec6 0x183e280872d0f8a) (w 0x175a062c0c504b5 0x85c094801d000e 0x78c408882902ae 0xb8c49c88730c06))))) (q (q (q (q (w 0x1d438987910456 0x1404396860f0f62 0x159c29086f5030a 0x1f143e882c7003e) (w 0x1e3b1803f04fa 0x3844148b350531 0x4a617188730c06 0x3434003865b003d)) (q (w 0x1e3e2860f0f62 0x1f0a0f1c1e50561 0x1f443e28c470c3a 0x1406003801f0ec6) (w 0xad415880c10bd9 0x140627e85008c1f 0x1b5430ec0fd0b75 0x1f14280865b8326))) (q (q (w 0x165a280c03f000e 0xe643d8869188e2 0x14043e580070f8a 0x1f2c02c87c48e47) (w 0x2e2202cc7230a02 0x20fe26487c90a0a 0x1e4439180590e5a 0x1d8c3e887c50f8e)) (q (w 0x1c32d85010f96 0xdaa003c03f0f8a 0x16617186050d2e 0x1d8c3e882c70456) (w 0x1444287836b803e 0x23fa280c50f003e 0xac432dc05d03b6 0xa4c070825510e6)))) (q (q (q (w 0x180c2fb81c71682 0x1d8c3e882c705c6 0x2f6c43d4723807e 0x71c5a08c1b04be) (w 0x1cb4391822b10c3 0xd5c4664723807e 0xb8c31187b112e2 0x1f0c21c8763058e)) (q (w 0x1f443e2803f188e 0x8ac0e38cea8c47 0x1e4c39186f50c46 0x21ba311c72d007e) (w 0x181c48b85130966 0xfc3b182c705c6 0x138400384930e5a 0x1f2c3e886230f92))) (q (q (w 0x2f6c59d45018a02 0x71c5a082931836 0xfc430872c8c47 0x1dea280c5010456) (w 0x250c2c1436b86d6 0x7c1b585108e47 0xe7c4eb436b8ef6 0xacc0378069017a)) (q (w 0x213440f8a250732 0x17dc40884390262 0x8dc17186031106 0x30242924867858e) (w 0x1d8c3e882c70252 0x130443387c3007e 0x1c4c3b187c50fa2 0x1dec280836b046e)))))) (q (q (q (q (q (w 0xb1c02c436b8dea 0x1446115851080b3 0x1d8c00f87d100b2 0x1e441b587c90992) (w 0x1f443e287630f8e 0xe2202cc77b0a02 0xd4c3598471010e 0xe641cf83a70f62)) (q (w 0x2ae43e5823705c6 0xb1c62387c30872 0x7c3e885010f8a 0x6f466343538ec6) (w 0x180c41488f10426 0x14443e582c705c6 0x1c249801f0fa2 0x1d8c1a987c903ca))) (q (q (w 0xd4c3e484c90a02 0x1f1c3c8850100b2 0x1dec3e887c50ec6 0x7e0f487c4800f) (w 0x20fc02cc4fd0f95 0x1e44003801f0e5a 0x1f443e287630f8e 0x17455a40078ef6)) (q (w 0x20a42fb82170566 0x1dec0c88006803f 0x196c15a40078f8a 0xd4e098884d03d3) (w 0x207c1b0c3610565 0xb8c30188110bee 0xf54533436b8262 0x153c29c8295083e)))) (q (q (q (w 0x3194038450184c2 0x2a92292c7cf007e 0x1496003852511e2 0xfc3968c2710a1) (w 0x3194249465b8a1e 0x196c01f850f10a2 0x2f7232dc72d0a4a 0x163c2c884f11922)) (q (w 0x2a942a9826f0976 0x20fe01f879318c6 0xa4c2a9826f17ad 0x143c32d883f038e) (w 0x1c01f872d0a4a 0x196e1308a748a4b 0x286c20d483f8922 0x180c2fb8883056a))) (q (q (w 0x1f0c4c982c505c6 0x214621a8793115e 0x1c038883f007d 0x18441a148678f9e) (w 0x132c2ee836306fa 0x1a7c5f989f31612 0x180c15385711052 0xb0417189390bde)) (q (w 0xfc13e87130f22 0x11e21b1c76303ca 0x182c32782e50ae2 0x10d45fa866d0cd6) (w 0xd8c2c7859109be 0x1d8c2a7865b091a 0x13aa1b1c521007e 0xd9e5fa84cb06ce))))) (q (q (q (w 0xd8e3e783630f89 0x180c15385f70c1d 0x13ae0f282e30bde 0xd8e3e7836300e1) (w 0x183c2fd894f06cd 0x196c2d3848d0ce6 0xfc13e87130f8e 0x14843b181e50afe)) (q (w 0xd9e3b182c50a1e 0xd8c118822d00e2 0x144a1b1c7c90f9e 0x13ac2f784e50ade) (w 0xb8c3038559122e 0x15be16284e5846e 0xfc13e87cf0f96 0x1e443e387130ec6))) (q (w 0x1dec43387c906c6 0x15921b1c525000e 0x12b42d284930a42 0xac40de801b0182) (w 0x17dc5f98213056a 0xb8c49c86031052 0x56583ca 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648783038509220282407),(3,1135030264286101590),(12,2535548817783202240660741470552095),(15,68624640861643135630788375773324894246),(16,8596975459854200217740),(18,9187577560622870315190),(20,12282093703),(21,130857051480199),(25,7637699726526800527495),(29,128103306305670),(31,12483739734),(32,264946977058585754074440089626),(33,6511270014694630206031352060936224),(40,1139547611231649985),(43,6973621448971180490896),(44,16039936086),(47,8302025737250526199961),(48,1414163272303001631),(56,16241336406),(59,139104933011697),(64,8781442908838572466311),(74,7637740263321761865758),(80,2398346975798534291481),(82,53500871165184144330334351),(84,1558298803491717179),(87,653100020690649137),(89,9298253519816232632522),(91,123159127916630),(95,1139547611097555120),(98,36272091640008665855344691),(107,16712098033),(108,1425454),(109,123315045737123898500644930),(111,977397678177689746),(115,100065758928919),(123,716156463526002742),(138,67706598131916623039299719),(148,453105701636843405805099409422),(150,16644980822),(166,1878069771875614780),(174,309519165923766794971811274812),(192,1010195645752699359689353789506),(193,76473745582605977626615953),(219,23757471843),(221,1819509227992186914),(223,2028404386284037923464322595741730),(224,131957435146326),(225,1324087979945549830),(226,8781474434036232470663),(230,8781668101465398689926),(241,11585037196439035723823),(243,264949393987743655112111964166),(244,94907429136242292008632335),(245,119859250946183),(258,1139547611231649980),(262,8966189605740598313094),(273,1121524406830153807),(288,139104396075184),(299,9335110894492827656239),(300,86440299278989811010232334),(301,36272091640008663909163026),(303,12282282131),(310,1099011912359174291),(320,1292559484488859662),(326,83568655605793),(333,100617059295385),(337,9150449786876590481433),(341,297135834677153674679864803352),(343,14898962518),(347,9187491980682997547168),(356,9187491980684004180128),(387,14794739153262386675778),(395,12281339943),(397,1468216364308684806),(400,113263121064070),(401,1013430876934185105),(402,27808651527870649867649046),(405,133606435135689),(407,133605830336563),(410,4612231007312976248864),(412,1711504763772706876),(413,8458366497383650357368226083987487),(415,1292566082363932698),(416,114860719424487788796141627),(417,12175256455500821782538),(418,262473514905463726972644950026),(419,12175328519691929477130),(424,19647258430245742634549270),(425,6369384772563908768292317687971871),(429,981897982156300426),(430,1053955576194228362),(431,1053962173263995018),(432,11585379470010715684887),(433,74962182475197976708562976),(434,123157786050646),(435,42041764588974969770651867300510400552),(436,792376528217830102324822147098),(437,453113559839192391425502478367),(438,13577366650333239771184),(439,122406174417886809864421391),(445,2271899778577775247328590166507564),(450,113813011087502),(451,1121520013012099225),(454,71939277553795349765021835),(468,8191075032088662122631),(473,2028466291749516060052333485178886),(474,12470512451469814947858),(477,119860996235410),(478,133055135768722),(479,133055538421906),(483,6125535304632931208008994249834530),(486,122606217510990),(513,1013429226861772953),(522,1071980970021150855),(529,14631223386),(531,1080970025119252624),(533,589326562200383418984390279307),(534,76473524208164645364777099),(554,1139544312226996437),(559,138553499295962),(560,1094477526070509718),(561,9298172445126194438304),(576,9335174031210683220054),(583,1013397337668722827),(585,16242262243),(591,70428304746717799586840747),(599,626472924476872042156522119362),(602,1621361843598065704),(604,132507124703408),(607,1117024664956977318),(611,9335151500016058122428),(612,20771479611373918284407259527203119136),(616,131406874632330),(622,76473745668180419538337980),(626,1349348909921403812259743812062564110624374816),(628,15772426447),(629,90553363828316072307453067888850219163371600366288928),(631,8892402629445827535018),(634,1139547611231813820),(635,9298244511517399384267),(637,8458542304514273450104985848602655),(639,111234457600773036735569960),(640,1139544311354597559),(643,63145672633752686771464434882573721647),(648,136896714555441),(651,76473745654672369502593229),(652,136905372827824),(658,8781659090967876780078),(660,139104932790485),(672,63140865400598094615720154376354201634),(674,1675405039932162132),(690,1459110875685603465639118250177789022863169832843217223712),(693,37783396411922745173442592),(695,164715443105640113801238253802069594226720),(698,16712081525),(716,819742003801276439),(717,75263601827462591728287792),(718,14499438098204019736582),(719,14647012050793696149510),(720,1747451633954258978),(721,14942159955973048975366),(722,15089733908562725388294),(723,1842027226129039394),(724,3023169),(725,3514655),(726,3547451),(727,1288114707726852118),(729,1711436585662906445),(730,1288079527045750809),(731,12282175623),(732,3514641),(733,16308953238),(735,3416349),(736,3514653),(737,3547421),(738,3023135),(742,74957828291419567651356696),(743,3547423),(744,1769969632091111458),(745,1805998429110075426),(746,1008911880251637793),(747,1801505829296980022),(748,986376289995923603),(749,3186983),(751,133602944999571),(752,1819520227806462006),(753,1022595298862544476828044877838),(755,3481903),(757,3547439),(758,34458075451054093767082002),(760,1982519),(761,1121443590577725487),(762,16644833376),(763,3383611),(764,2580783),(767,3121467),(768,124804368777350),(773,3547457),(774,9335151511563212128460),(775,6368958896100940945218756199923752),(777,3285347),(778,14942313105852063088706),(779,15052993570294320398402),(781,3318087),(782,133602944999577),(783,3285357),(785,1071963376224436399),(787,14020646961053199835196),(789,3481935),(790,3514703),(791,626472924366164548418442690754),(792,282280555275775397087943393298),(795,3383639),(796,3449175),(798,2842945),(799,2842911),(801,3514715),(803,1058442130840871051),(807,3514721),(808,1085491219147604103),(810,711649014735487006),(811,1089951383434608754),(814,7600878243190485016591),(815,126037453233597341170401306),(818,34156139382775536758947882),(819,3416427),(820,1094498968896159890),(823,1080944184179867760),(826,1116972981198831736),(828,1121528814339891375),(829,139104396075228),(830,16443203754),(833,36272091640008665385730114),(834,136904298455193),(835,3210003717241516056601),(836,1099011914909565140),(837,1292566082363998234),(838,1414199008578461746),(839,16913465468),(840,15973605535),(841,1441187618846343200),(843,3416445),(844,8633923006042299809963),(845,8377184878184582828580199610146858),(847,3383659),(850,1121530462735163553),(867,1121520017038639257),(883,1071984268556034183),(899,1558314196654506015),(913,940906369614143700985382338620),(916,1794255),(917,16980582616),(919,8191178615430451511443),(921,12953550881),(922,27808651491857247890653210),(923,16712097881),(925,9150422825756194070571),(926,9335174021314206253216),(1028,8264925050529462878257),(1029,1121530462869053618),(1030,864786795631353905),(1031,1117024664017289336),(1032,3383583),(1033,2629919),(1034,8781650092016033685643),(1035,12802603372845937917984),(1036,1292568831210160160),(1037,19647258394216945615585302),(1038,9150666047626010296409),(1039,10551947470165694996502),(1040,1013423729169260689),(1041,19647110820264355939139598),(1042,8264979067335235330075),(1043,133606435258566),(1044,3383599),(1045,2892063),(1046,1589788262728384526),(1047,2892091),(1048,1080950781651984414),(1049,3166841946426044125748030028604974470801915930),(1050,1445681871819456550),(1051,1053921485226066017),(1052,130856783569091),(1053,71939277603337693639696530),(1054,8781650099164000411787),(1055,139104530292919),(1056,16712081497),(1057,100617059246215),(1058,11806425149669892284448),(1059,2482463),(1060,12282380311),(1061,864770300876431424),(1062,10551947470165694996494),(1063,86441775180659589822799886),(1064,344405304644094891352942958444798426873888),(1065,16644489303),(1066,2031798),(1067,11142315338119512449038),(1068,747772005199160331514836926478),(1069,1139545409590984898),(1070,8965991420966902775942),(1071,8302034728504513446033),(1072,1071957328440713302),(1073,1364608281359892494),(1074,19647258443765338347929626),(1076,1013416029701980302),(1077,139104396075240),(1079,1071984269831102639),(1080,1139547611231568050),(1081,19647258394216945615552526),(1082,1013431975439237273),(1083,4612208489316382900241),(1084,67101286662872519668318262),(1085,80273610948694),(1086,3121439),(1087,2892097),(1088,3121473),(1089,3383643),(1090,29319845736440270149992480),(1091,139104530170044),(1092,3416379),(1093,2580767),(1094,3121499),(1095,864771402066083904),(1096,1008886590141939808),(1097,878304191180750906),(1098,1139534415615557826),(1099,1445681871819423758),(1100,107214867251355),(1101,70730351792736862400528588),(1102,1414228693312036890),(1103,105565330792512),(1104,12886392896),(1105,10603651102),(1106,12215107614),(1107,819735405792378934),(1108,1116998272918667321),(1109,138550679928919),(1110,100617260753046),(1111,1139532216458084546),(1112,1117015865104736310),(1113,8191286716664982528139),(1114,4503157976597392033060930657566774),(1116,15973752991),(1117,16644522042),(1118,16644292638),(1119,123709622239385),(1120,8191196629828960985235),(1121,139104933011672),(1123,16712098008),(1124,103366643826827),(1125,29319845722916825407553568),(1127,136355683762240),(1128,136354475720800),(1129,16241918016),(1130,133055940132951),(1131,16242180192),(1133,132504104698031),(1134,1139547611231699122),(1135,133606502391978),(1136,19647258394225192422604814),(1137,15973753039),(1138,1071957328440713358),(1139,3416411),(1140,133606435078322),(1141,76473745654665222811222210),(1142,1139547611231748312),(1143,2744607),(1144,136904834941014),(1145,1139543212849471664),(1146,136904298733721),(1147,589326561720673477681269047430),(1148,8781663602815117344928),(1149,12685074598),(1150,12685074607),(1151,100617059385486),(1152,999912929012080779),(1153,1089973372055986237),(1154,16175169737),(1155,15973507238),(1156,783706608773414958),(1157,927821796849270862),(1158,1008926169741123611),(1159,14508844000472858901004302),(1160,106115422937258),(1161,102816619372691),(1163,3481969),(1164,309517351944682983435171741710),(1165,138553499271261),(1166,122059683381383),(1167,11585037196439035699226),(1168,11585118287070851620890),(1169,11806208971939372072977),(1170,37783211921949166198521888),(1171,14056981996249688064074),(1172,131951059804246),(1173,8781650092012610896007),(1174,1445688469694595098),(1175,2028448957264014187361744988487686),(1177,132507124990001),(1178,11142315338119445266446),(1179,119306676412550),(1180,19647258394225192691040270),(1182,1116976274834137143),(1183,932333094467453063),(1184,1071985919098314891),(1186,1071985919098216587),(1187,11806461178466844147744),(1188,131955220938849),(1189,1080950778497318929),(1190,999893136259145867),(1191,3481963),(1192,2974011),(1193,16980476124),(1194,11585073225236054728730),(1195,13355929156954310008879),(1196,32644945066126123295170586),(1197,139104932954299),(1198,132507124957233),(1199,122060489121946),(1201,1013416029702013078),(1202,1080959577744744497),(1203,8855301942176215605295),(1204,14020088508102268911676),(1205,999912930287149198),(1206,1013431426891710658),(1207,121510599155912),(1209,864770300876283968),(1210,16175055055),(1211,1121520016837673154),(1212,7084387452663326171179),(1213,16711876713),(1214,1058442130840731787),(1215,15033327712),(1216,60452194623461913275760774),(1217,60453412140099823989784715),(1218,12953477280),(1220,8191075032088930558091),(1221,1135044011470176477),(1222,16712106089),(1223,8301904115868982468750),(1224,1094477526070542490),(1225,119852539273243),(1226,8633918497494601515146),(1227,16912924796),(1228,133603213631638),(1229,133605831188693),(1230,1013412731167121555),(1231,12986944727638752886809),(1233,6715398548333900587023),(1234,1292586425544015904),(1235,29319845722898681519357974),(1236,70730351788228314701971594),(1237,10551929440923711389721),(1238,1094498968359362743),(1239,12282151059),(1240,27808651491856696322809878),(1241,18136064199188913963876366),(1243,1013431976714576017),(1244,1053958323832209555),(1245,75264524660127665011499202),(1246,1441220604597829664),(1247,12282150963),(1248,986391685037965471),(1249,13356005721448725102666),(1250,136905372844208),(1251,136905372721328),(1252,12986944727638752886807),(1253,131406740815905),(1254,12765628834750780792863),(1255,1288061931168718870),(1256,684626310412361752),(1257,12765709902292852490266),(1258,29319845736440270149648410),(1260,8191070525190499868814),(1261,1099011914909311159),(1262,16309305554),(1263,136905506963639),(1264,1094478076094898330),(1265,5866758253904959512715),(1266,8966189605742343471304),(1268,8191286701271417012363),(1269,75264524164654729448095776),(1270,1013431976445812881),(1271,1589788262728417302),(1272,4612122915974116999200),(1274,7383693401798483610300883088785451),(1275,123708011675801),(1278,16309379282),(1279,10551947485560401297439),(1280,133605831098485),(1281,116010759110803),(1282,1925342),(1283,71939757254709658328088714),(1284,12953550897),(1285,297140974715023048830106271778),(1286,8781695138457936527554),(1287,8191178615430451503246),(1288,9150666055327558467782),(1289,8966135536155247394970),(1290,136905574195416),(1291,1139547611231781084),(1292,8781713157805322133643),(1294,11584965138294637936671),(1295,1090000317541212365),(1297,136905506832567),(1299,16175161566),(1300,599230082477696399194557923467),(1301,73450951463258936370118850),(1302,76473561182725834091962572),(1304,123709823844559),(1305,16712081644),(1306,1076448282543308939),(1307,282280554205729115229970071570),(1308,10551893412126692425745),(1309,12282380423),(1310,1558296054712647739),(1311,123709555335328),(1312,123709823385759),(1313,8191178615430451511449),(1314,10551929455767185514521),(1316,133605831123122),(1317,23879015370781403396653070),(1318,12765709907790410670111),(1319,1974494),(1321,71939720343215909902057670),(1322,1818831),(1324,134156727500883),(1325,1292583126337929242),(1326,1012721393541574235948188950542),(1327,123617277192009961460531234),(1328,1071978770997559371),(1329,563009333156724795),(1330,1121529914053034197),(1332,1085498367248244934),(1333,16712081624),(1334,1085498367919333575),(1336,15033876576),(1337,133606502392010),(1339,1085496717980950733),(1340,132504104468625),(1341,36271648855093902355791906),(1344,130857051955366),(1345,100615985520787),(1346,1135039063466533059),(1347,138554640253129),(1348,133603213631654),(1349,9150679567226556186822),(1350,76171182144862937690120394),(1351,16175030431),(1352,1071984269831094446),(1353,16712106073),(1354,563003285641371696),(1355,9187564044324886380738),(1356,116009685147786),(1357,8781695138458674774210),(1358,1121515617918664857),(1359,136905372664009),(1360,11806479192865622130720),(1361,11806479192865622065184),(1362,16980582632),(1363,139104932823227),(1364,103366643867802),(1365,123709958062173),(1367,128108339847318),(1368,309514329630174497402702397472),(1369,119310837670039),(1371,76473745663678469178458306),(1372,616566986125964337928605229088),(1373,139104597016685),(1374,1288059732078313497),(1375,136905506832571),(1378,8670924591577570017474),(1379,1103497920874348738),(1380,10551947470165627813902),(1381,1071978770998051017),(1382,1288112508703596558),(1383,14020088512500852293691),(1384,10551929453568162258958),(1385,111230362982079015997546604),(1386,9298244511517399384277),(1387,75264598438093461590319316),(1389,927841585306451985),(1390,1080963975791517750),(1391,1080977172481187894),(1392,819734304602578998),(1393,927841588461051958),(1394,1080963972637048849),(1395,1008906379673067574),(1396,1080987069697146934),(1397,1080963972637253686),(1398,16175055023),(1399,819734303528837174),(1400,9150404751430072582169),(1401,927841588460920886),(1402,873792346357121158),(1403,1094505567106973866),(1404,1711436585126035515),(1406,1058448728715903115),(1407,4464548965583463874585),(1409,14315123796898765725730),(1410,37781330205425513064038426),(1411,1639378441600868396),(1412,3579078226248617910320),(1413,14905419607257471377442),(1414,133605831155925),(1415,133606435135701),(1416,1071977121730609294),(1417,119861331779730),(1418,139104597278899),(1419,71939720181062681064751242),(1420,999920078253801619),(1421,119861331779735),(1422,6899902026121131114550),(1423,71939757254718455763255434),(1424,626471413319520937384399331474),(1425,8966176085046111862978),(1426,136905506963643),(1427,106114684543121),(1428,103366643761299),(1429,11585118287072999202863),(1430,1080963975791370294),(1431,1288079523354763278),(1432,954876934147858626),(1433,37783101309053561691562010),(1434,1360178899908419598),(1435,1950150451093954574),(1436,1950085030084952078),(1437,873796744135131270),(1438,71939720181062681064857742),(1439,1008885488952279119),(1440,12282355862),(1441,1441187618846277649),(1442,711616025426518031),(1443,8191340745017036750987),(1444,1067476271821963476),(1445,9335151502766045298876),(1446,37783101309056310470631450),(1447,6862837375892594237487),(1449,72846451619420630209118346),(1450,824246153117778006),(1451,122059683872910),(1452,777517625322378296533493080106),(1453,130872971751863002314694698),(1454,873798944165191818),(1455,9003020029747459407968),(1456,9335065932723119513794),(1458,1071985919098724522),(1459,837748703112060986),(1460,927843787484307514),(1461,1080977173152276544),(1462,1080987069697228864),(1463,1080943082923106383),(1464,927828394320977935),(1465,1008919575893254240),(1466,1080969470195392576),(1467,123155503849561),(1468,1080987069696950302),(1469,123152886317135),(1470,927828392241012766),(1471,927843788423544859),(1472,1080966175754420251),(1473,15033172023),(1474,1585335794821431328),(1475,1080977170870575134),(1476,113257281757270),(1477,131955220553814),(1478,7600923336362504347663),(1479,8929021365024385925136),(1481,96768768688270),(1482,8855094756801476567119),(1483,837748702038319162),(1484,846779545692659851),(1485,927828394321518622),(1486,711647913545687070),(1487,927847086019190848),(1488,824256600088977543),(1489,927847086019059776),(1490,1071980969953902726),(1491,1094505567106941094),(1492,999886538719502471),(1493,121510666330258),(1494,1135030259721445407),(1495,8191178618729053544595),(1496,927843784329740305),(1497,1117024662808625169),(1498,1080983771161567322),(1499,1008908577354244154),(1500,27381350499),(1501,15772442679),(1502,131956429406352),(1503,1053921484756230223),(1504,138553095626845),(1505,1089950282312196193),(1506,1139547611231781052),(1507,12953542816),(1509,6899802946929194852494),(1510,1032515441575152628765896966170),(1511,1080987065535692879),(1512,1080987069696835680),(1514,8633787863964255625246),(1515,1139544862251368636),(1516,1013432525933666450),(1519,1121530462735007938),(1520,16443203723),(1521,8781704123664945242278),(1522,1013431976446140561),(1523,927828394321387550),(1524,100066162040862),(1525,133051510874142),(1526,16980582641),(1527,12765628834750780792858),(1528,132506788806686),(1529,124825538748690652589318155),(1530,13355929156955920621615),(1531,8043492053604476100638),(1532,8043735295270669844679),(1533,8043708269824413597895),(1534,133606434652190),(1535,1121530463943221474),(1536,139104933011691),(1537,16711876809),(1538,72846562340434513287987376),(1539,9298240007917839073450),(1541,136354475475033),(1542,71939794188743398680805580),(1543,9298212923638247186507),(1544,927825092632322126),(1545,16443170982),(1546,8634085116382599127127),(1547,8929233021562488823895),(1548,1080947479962837016),(1549,1071953480082833547),(1550,15772401839),(1551,129203220455454),(1552,127558382452825),(1553,1818799),(1554,1013431976714297489),(1555,136355214286934),(1556,1932097572630626336),(1557,1932112966128959520),(1558,16980123824),(1559,1135020365459718241),(1561,4612172466017123557435),(1562,12282224787),(1563,12685074582),(1564,75263934283211826116313222),(1566,940910599784231871054202241084),(1567,1117005965339402257),(1568,7121168378859754864656),(1569,8302034751597210828960),(1570,999899733328912531),(1571,15973703839),(1572,1099011914909589722),(1573,1094504467595214895),(1574,8781713157805590397102),(1575,1090001967412740294),(1576,1099011915781652647),(1577,8301755496530583838856),(1578,60453412140101473727029387),(1579,7158160955549053763722),(1580,873798943695364234),(1581,16712007869),(1582,136904768413846),(1583,16308953254),(1584,9335151503316136460449),(1585,12282380463),(1586,16308953263),(1587,589327769465779870005114003590),(1588,16174882925),(1589,13355924648408021327914),(1590,15101288623),(1591,981871590588473482),(1592,846779546229465235),(1593,1053948428227633326),(1595,1090003065044598898),(1596,1117012562744901725),(1597,869297544702058663),(1598,8043694750228364476574),(1600,1022430928423936142),(1601,15089733908563597942790),(1602,1012654900665982928595003260938),(1604,1094478076094898346),(1605,133603213631623),(1606,12550856854),(1607,102816619487367),(1608,139104932831445),(1609,100617260589203),(1610,1058470170803429546),(1611,5829819707764255350814),(1612,12550856870),(1614,10604142622),(1615,133601266843678),(1616,86869069873182),(1617,102260352999451),(1618,1843407),(1619,139100771729562),(1620,9187564047074604794030),(1622,1418650926796947470),(1623,73753441168057331587858579),(1624,554655777254357689705971138695),(1625,1288061931168718862),(1626,16712106225),(1627,139104933011688),(1628,8633913996085943459883),(1629,83572548182049),(1630,837756402310529047),(1631,264946673646399610962649014289),(1632,16980123808),(1633,13825368142),(1634,16242032718),(1636,12322780866295170981919),(1637,11806425149670160719904),(1639,102816619348103),(1640,1621361843598065703),(1641,166038135464103),(1642,134703195054263),(1643,16443506784),(1644,8265069139324829949967),(1645,23878056036510077672480790),(1647,19647110815760756311769105),(1648,16711065689),(1649,940940824516056648283975024672),(1650,109412398870107956040917039),(1651,1990851),(1652,1099011913835569335),(1654,1013431975439229081),(1655,14630723674),(1656,12214755414),(1657,86441553675605619815735313),(1658,1013416029702013070),(1660,8191142586633432547473),(1661,981871585957208091),(1662,10551893420373096783898),(1663,86444025660926280027340826),(1664,136905574064281),(1665,16241836118),(1667,136905573138518),(1669,113257281667089),(1670,131947905597519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574829,get4 s2574829 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574829 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154c25d88510b19 0x2fb43e58237154a 0x1d8c3bd80070a4a 0x2634289457186c6) (w 0x245c2b884df0b16 0x8dc16082e30c0e 0x1c1b18bed0f96 0x163a2b8c77b0a4a)) (q (w 0x12cc552458b8aa6 0x245c2c584df0a26 0xb14171458b8c0e 0x15c43b1858b0bdf) (w 0xd8c5f687cb046e 0x15c6292877b000e 0x138c1cc81270685 0x12cc29585130996))) (q (q (w 0x167c31085650bc2 0xac400d80c10b46 0x2fcc48b8213056a 0x181c41485f70d3e) (w 0xb0417189390c06 0x159c13e87130f22 0x1f240f28237007e 0x17dc5ac401b8ec6)) (q (w 0x8dc17186031052 0x154c5eb434383ca 0x2fb43e5801b09c7 0x14941b185710f8a) (w 0x1f12003c0070ef6 0x10342be401b8322 0x6c00343638976 0x13f40e040078ef6)))) (q (q (q (w 0x289a003c7c5000e 0x8ac311401b88ce 0x1f0a292caa30383 0x11ac23386f506a6) (w 0x165c1a9c03f0ec6 0x149430188110bee 0x1f4416380070f26 0x1cb401f877b0ec6)) (q (w 0x76c2b687228a57 0x1a5c30182b505c2 0x55c2e388111112 0x1f0c37a813100ea) (w 0x13a400d846b0f62 0x1d8c1638007149e 0x144a00dc4910ef6 0x312c26f85830ad2))) (q (q (w 0x18143038697122e 0x6c3e582371546 0x1f3c3bd8763058e 0x11ac2338cfa8037) (w 0x139c49984ea8acb 0x1c4c3e3879109be 0x1d8c163803f04fa 0x15942cb44e78ef6)) (q (w 0x2fd2275c0070ec6 0x8b44a786950a82 0x2c142fd85f70462 0x13ac0f282c7056a) (w 0x1f2427287cb09ce 0x1f1c3c885210036 0xb1c01f827d0e26 0x14ac3e7877b0ec6))))) (q (q (q (q (w 0x6e3e780710fa2 0x20442fb83531409 0x1c3c985250c06 0x1dec3b187d1058e) (w 0x1d44264353807e 0x13ae4dd857c89cf 0x1c295c793096e 0x33fc3d8401b8036)) (q (w 0x165c23584690aca 0x8dc55186031022 0x1dec3b1801b0f96 0xd4c39687d1000e) (w 0x17dc0f481568037 0x7a601f87631022 0x1e4c0f486030a49 0xd4e3b182c7007e))) (q (q (w 0x1cb40f280751365 0x159437a87b106a6 0x1c2cb846b08d2 0x1dec3b187d1058e) (w 0xb8a00dc01b0f92 0x25dc47541c18382 0x1cb21a9c79309e6 0x207c03a80e11682)) (q (w 0x1ec401f8811109a 0xfa292c7630f86 0xd9c3e6454190c2 0x8b42ac87c90f96) (w 0x15043968257046e 0xb8c170822b054e 0x1f3c29286030036 0x11a423586f50ef6)))) (q (q (q (w 0x95e2cb800708ce 0x95c3bd82c50ec5 0xd9e19e895684af 0x1e4c0f486030381) (w 0x1bd42b2877b007e 0x1d8c003859708d6 0x15f42a88a968383 0x1e4c27989770af2)) (q (w 0x1d8c16281c083d3 0x8dc2f741c18ef6 0x180c3bd8a330f96 0x1ec403a81571022) (w 0x159423586f508d2 0x1cb412b8763000e 0x25ea292c5970382 0x8dc278851312ee))) (q (q (w 0x7a41b387cb0f92 0x199c48b852509be 0x1d40ab85c70b96 0x1ec412b81c10e5a) (w 0x11a42b286f50f86 0x1e4c2cb846b08ce 0x6c003877b0ec6 0x1cb427287c88037)) (q (w 0x1f1c3c8850b0a06 0xb1c01f827d0e26 0x6c27e87cb0ec6 0x7063e887cf0ef6) (w 0x5640de80e10531 0x95e27e801a83d3 0xb26359819f0591 0xacc05e852704b5)))))) (q (q (q (q (q (w 0x67c37a8123139e 0xf3c1ce84870d66 0x1a5c4b48583086a 0x180c30288110bee) (w 0x165401f827d1546 0x14243d88567058e 0x70428187c909c2 0x1d8c3bd80070036)) (q (w 0x2f612b87cb0fa2 0x70611b850b0e59 0x1f2c3bd80bd0036 0x15bc3e440bd84ae) (w 0x1f2c285872d0a06 0x1f1c3c887cf09fa 0x1dec01f827d0e26 0xad212bc7630036))) (q (q (w 0xb8c30185f71326 0x140c3e481e5058a 0x1dec3b1850b0e5a 0x142c00d44e58036) (w 0x1cb411b80588a4b 0x139400d877b0a4a 0x13960d2848680b3 0x1bd22a0c5030035)) (q (w 0x1e4c03a80670592 0x159616289388593 0x79428487b10592 0x149439685410f92) (w 0x1654003877b0ec6 0xb2612b80590036 0x147c2c685730905 0x1f2a1a9c59506a6)))) (q (q (q (w 0xb2411583530382 0x1dec02c845304ae 0x6e05e801b000e 0x79442b85f90569) (w 0x62467686d480b3 0x1e4c22784510626 0x1bd205ec1770dea 0x1c2cb846b02ee)) (q (w 0x272c0e0c01b0ef6 0x51212bc0070036 0x3f443c8a351506 0x1bd40b8803f04fa) (w 0x7042ca80bd02ee 0xa343bd80070036 0x1e00d877b04ae 0x6e13780570521))) (q (q (w 0x200a05ec3f1187d 0x9a40e0c55b0abe 0x214c146c29504af 0x1f72148c1af02c2) (w 0x251a164c8070872 0x11b456d4353846a 0x384646444f8e96 0x76c0de82108a3f)) (q (w 0x47407082bd0532 0xb8c0ab81590582 0x84630585eb0b9e 0x157c32b4525846a) (w 0x15a62ad87dc8a83 0x1e222b6c55b0f7d 0x156c360456f8ab6 0x162e1d388008ae3))))) (q (q (q (q (w 0x16ba05ec0bd08f1 0xa5415f881101c2 0x8ac171825d0c06 0xb440f6807b044a) (w 0x156c40387030cea 0x86203dc9131086 0x76c112c159108e 0xa5415f81bd01c2)) (q (w 0xe143df458d8526 0x14c02580750952 0xafc2c680151426 0x7041348a891916) (w 0x1eac03d80d91226 0x5c40cb855b0e06 0x1f745e685c680f7 0x54070813f02aa))) (q (q (w 0x1eac1348c8b052a 0xb4403d81c1023a 0x156c4038703089a 0x15bc489819702e2) (w 0x243a03dc29110a6 0x204c0ab429180c6 0x1ee03d85f48953 0x338a227c44f0d4d)) (q (w 0x204432485c70d2e 0x168e11380d88b3f 0x18c5b8846d0d69 0x17be1de84308bc3) (w 0xfbc1f583a10c2d 0x36c2d986168c0f 0x27ba2d9c3ef07d6 0x18464ea847907ca)))) (q (q (q (w 0x18441ef83e10649 0x113a310c439064b 0x195a227c5630826 0x26b432dc55f0b6e) (w 0x18c43946738c02 0x1cb64f58aea8e47 0x1d52401c3990ff9 0x552428c5630abe)) (q (w 0x184416883e10b3e 0x169c2d948618846 0x167c2c082cf0932 0x15e429f85c70d2e) (w 0x2044324847907d2 0x1d2c09288608b67 0x14fc0a64861889a 0x11b43968746829b))) (q (q (w 0x1cb6168844d10c2 0x14c629885330049 0x5c4299c5630e59 0xfa443b486180f6) (w 0x15dc2be88678a7e 0x11c40cb8af290db 0x22ac43085630dd2 0xa5408888c690c3)) (q (w 0x27ac3fe487784d2 0x5541f0861090f3 0x157c3ed8701024a 0x11c448d82d10b3e) (w 0x22de43b817108da 0x157c3de839910f1 0x22dc168844d02e2 0x157c402487990ee))))))) (q (q (q (q (q (q (w 0x1ec430887910ee 0x234a43cc89f10c3 0x2f84447489f84d2 0xa5408880ff0af2) (w 0x21e403d889f1226 0x8d4391486190c2 0x21e62b1874c8e47 0xec43f3489f90c2)) (q (w 0x171c4738bcd0e0e 0x231665a87e4916f 0x2352466c26911a9 0x218444f807b10ee) (w 0xf7c473870680f7 0x20ac59748618b8e 0x22c44d1874b08f2 0x11e41f886c090ef))) (q (q (w 0x1134617489f817a 0x1cdc308489f913e 0x246c4288423024a 0x12dc3a9473782e2) (w 0x68c22787369163 0x113e429819917d2 0xaea39bc55f0ff9 0x2f840a188d985a6)) (q (w 0x66414a81110af2 0x196a475c25d1226 0x4442bc88c717c2 0x113c489825d052a) (w 0x1ef41cd86be8cb7 0x196e32d807a922b 0x1f74092886102a9 0x47446c486187e2)))) (q (q (q (w 0x11e432985cf02aa 0x246c14a80e110c2 0x31ec06c486184ae 0x194c2e7815916e2) (w 0xa540708293113e 0x24c609289a691b3 0x218440387df07e2 0x38446c846d1236)) (q (w 0x5c432d8257052a 0x1ec22781990346 0xae407f8af48cb7 0x1bc412e82950576) (w 0x244c0cc865b05a6 0x21e4227c07b089e 0x224416988c88cb7 0x2334489829501fe))) (q (q (w 0x1ee03d844f0cb6 0x24ba227c5630d4d 0x11b43ee465b8742 0x2f623c80bd07e2) (w 0x103a430c5630ea5 0x15e42bb83d90662 0x23662b186c887b3 0x24ce40083990f81)) (q (w 0x1b4a32ec65d0dd1 0x2bc4364493b9832 0xa8c3664943927a 0x3ac36242a3927a) (w 0x1d40ac40eb81ce 0x21424a3c0e9127b 0x165403d83e91186 0x25862a3868892af))))) (q (q (q (q (w 0x25c61028b491789 0x25ee4ff843b1349 0x1ba421d81250c21 0x5c44ab85630846) (w 0x184643c847108da 0x494192495784ba 0x1caa4c6c43b130f 0x255c4d0c2950222)) (q (w 0x18462ca807b0c22 0x24924abc2731969 0x55414289f119c2 0x4943e2843b0b3e) (w 0x98c2f8492585a2 0x16a428949a38e92 0x184412e89a28b53 0x1dec0b88924934f))) (q (q (w 0x11c437a846d0f86 0x272e66a8578936b 0x26d43a482950222 0x269c30887930fa2) (w 0x14e46578b12936b 0x17c424085471186 0x2684240c74908da 0x184630889a7136a)) (q (w 0xb8c15382cd0375 0x269e1f8897a9343 0x26d63ff84ed0ff1 0x275e308846d0ad1) (w 0x11c40b8898d0e05 0x24c621d893093cf 0x18444eb855b13cd 0x196a4ebc6110bea)))) (q (q (q (w 0x11e409783f707f6 0x3b4408864f02ae 0x337c301860901e2 0x1c21a9c06306a6) (w 0xb442b5407184d2 0x196e1cf892e8ad7 0x6ba4f3c61110a9 0x15405749ef88e2)) (q (w 0x180c160815105c6 0x2044464807d0b7e 0x3e40aa887b0b8e 0x5c4070810f01fe) (w 0x11b43e181250876 0x9a414a84710dea 0x279c4f785590f9a 0x275c3e2877b0f9e))) (q (q (w 0xb0410240558c22 0x1e3c30588af05c6 0x103428983990cfe 0x137c2bb88c30966) (w 0x138a057c2370a8e 0xbe40e6410f85ae 0x13cc3958a9d001a 0x1ec1318493021e)) (q (w 0x2e543c7410f8b2a 0x2a7400680110026 0x43c27684f10e56 0x2a72087c59500f6) (w 0x1cac278c53505fe 0x151c50b841f08ae 0x1ec239810f10a2 0x329a087c0550b2a)))))) (q (q (q (q (q (w 0x18462a38539084a 0x214234cc6990571 0x165403d84730c22 0xaea087c10f00aa) (w 0x21e2308c5930842 0x2a74395410f821e 0x7dc279801113af 0x252215ec2bd09c6)) (q (w 0x256c16b82bd09da 0x8d40338938857b 0x1ec02a82bc93cf 0x43c0cb815f0b2a) (w 0x1034457410f90f2 0x1ffa0afcaa70e56 0x43c42942bd8732 0x10362af87bc821f))) (q (q (w 0xb5c5548421154d 0x16541ac84da8843 0x27ce07f8cce93df 0x27cc44888cd1191) (w 0x108408749f39226 0x1542ca807b08e6 0x1de403386aa8843 0x10840b08c8c93f3)) (q (w 0x5841464421821e 0x1084087805508e6 0x3fc2ad8674851b 0x27ee489813f191a) (w 0x95e4fd82570575 0x95a2c6c0750b19 0x10842ca807b05ae 0x552087c10f051a)))) (q (q (q (w 0x167c0ab4257850a 0x1b0c21c86b4851b 0x43c02a80b68843 0x27fe168859e93f7) (w 0x85a50dcbf70e09 0xa2e30188290516 0x1f62510c2d11001 0x96410b4a25824a)) (q (w 0x182c2f585cf1246 0x88c2be4259846a 0xfa42f98a948447 0x1dec3d887d10446) (w 0x43c02a87c50447 0xa841a945f381b2 0x3c41c7892e86a7 0x55c0ac811f0242))) (q (q (w 0x180c1fb83fb1022 0x22a403a89bd13e2 0x1d243e886f50f9e 0x1f1c389877b0f62) (w 0x2dc0cb88d10f22 0x43c02a81710be6 0x178c30140f181b2 0x57e3c9815e8bc7)) (q (w 0x22a60cb85f388e6 0x6022f1c5e305c9 0x11e46418181871e 0x204432781570726) (w 0x146a468c6030c12 0x111c30b4a2f8b2a 0x60423c444b8896 0x28d61c9844a8303))))) (q (q (q (q (w 0x3c44fd88a910a9 0x2a52078c10f00aa 0xe643e585111082 0x11cc0af877b0fa2) (w 0x43c02a87c50f62 0xa620afc9fb032e 0xcd2288c653166e 0xcd63e787d105a2)) (q (w 0x169c32983930301 0xb342f182a70422 0x85a0c0c0750582 0x180c4688829003a) (w 0x1d40c082e310e6 0x13b403886988303 0x1f2c1158a2f00e3 0x60416b80d9046e))) (q (q (w 0x1c4c3e3879102e2 0x60606c81970dea 0x178c15385a71469 0x84603a82c1059a) (w 0x48400e85a50895 0x55c10b83930176 0x21cc30188111052 0x7603a821105c6)) (q (w 0xb5c3e780710b25 0x10d400e82370f96 0x65c37a83350302 0x1dec3d887cf13f6) (w 0x1e443e387130f8a 0x364078805502e2 0x2cba00ec15f021e 0x15ac3ef40558b9e)))) (q (q (q (w 0x3c6098832480e3 0x22aa087c5630e7d 0x57e08780f10872 0x27aa0c0c46d0845) (w 0x8463b9876d05a2 0x108c19ac43b01e1 0x1c43c846d021e 0x5c42388be90ad7)) (q (w 0x2bca454c01d000e 0x22a400388790ac6 0x1cb43ac48ab803a 0x1fd2396c5630dd2) (w 0x2fc3fe48d1938e 0x1bfa05fc8d11802 0x27ee11b88d197da 0xad42af81e5017d))) (q (q (w 0x180c171822b046e 0x55c2e388111112 0x1ba403a82c50246 0x1cb408785630e8e) (w 0x21e40cb80d902e2 0x7400388a91156 0x1ad41508cde817f 0x214c00348a98fba)) (q (w 0x1c05f88529157 0x16ca05fc8a1003a 0x337c0ac890f03a2 0x27222d9c063046a) (w 0x10e42d980e10a22 0x1a22288c063046a 0x32dc0888405155e 0x14443b985471186)))))))) (q (q (q (q (q (q (q (w 0x1d94375855f0ede 0x1c0b8846d08e2 0x2ec4354875d0e16 0x7405f80d90d52) (w 0x1d945db89868a23 0x1c0b8846d0b67 0x291e1f4872a945f 0x193c52e8a3508f1)) (q (w 0x7441554a358b56 0xb9410b82cd0557 0x29462f4860905c6 0x1dcc22683990421) (w 0x294411b876c8423 0x291c2a38a35196a 0x1d42af876f0422 0x65c3758a2f0ec2))) (q (q (w 0x1c2c3ae87690a22 0x1c06c81710216 0x2fc2b3827d003a 0x1ad421080f08423) (w 0x157c03b86be8843 0x95442489ce80ef 0x1f7c00c85118b3e 0x3c43ea87150f2a)) (q (w 0x273a517c91b058a 0xd8640885f706c2 0x295e16282e30c06 0x271c3ec4a678246) (w 0x11b406c822b046e 0x5c4533c33514ce 0x84405f801d000e 0x11344e489ce94df)))) (q (q (q (w 0x18243e088110c9e 0x4a417180750c06 0x113455c49c9858a 0x29d62ca87c10f76) (w 0x20045c0844d0519 0x8ac16289c702a6 0x272411b8a7500ea 0x272606c8171051b)) (q (w 0x295e0a98b7f14ad 0x151c20f845709e1 0xb0448182051186 0x295c03a81290abe) (w 0x1d44e387ba883f 0x2372278c2370456 0x9543fe87f50922 0xad4159855f03ca))) (q (q (w 0xb140ab85c71112 0x3644e381531702 0x107c115823709e2 0x29bc23989c9083f) (w 0x1c06c817102a6 0x13c610880bf003a 0x2ff437f84c90df9 0x286c2af87011572)) (q (w 0x1bec37785950e0a 0x23424e4c47108da 0x1c0252bc6a3074e 0x2c241f4855f1186) (w 0x11c437b89c913f6 0x30f24e4c17108da 0x18142bc86970a7e 0xb1446582e307d2))))) (q (q (q (q (w 0x32824fdc1711236 0xb1c49c855f03ca 0x27ea537c70516e2 0x27ee0b88a6f08de) (w 0x1a8c237891b1571 0x27ec4b282350d86 0x1bfa4fdc1710b2a 0x1c1422683991572)) (q (w 0x16544fd81970de6 0x49c3d949fb82e2 0x19c09386b494df 0x17dc10b82b314de) (w 0xb1417186031052 0x259411a807694eb 0xa540de825514ea 0x295c23781610532))) (q (q (w 0x13c44e489fb02e2 0x36400380bf0422 0xe644684077803a 0x27ec03b81970de6) (w 0x36410884f11392 0x1f9203bc01d000e 0x8461158237138e 0x1fac16384f186d6)) (q (w 0x234623687d302e2 0x1f9428d84f313ad 0xb141b5822b046e 0x165423687d311a2) (w 0x1e6c05f80d902e2 0x146e00e80770ece 0x234616282110251 0x5c428d87b500ea)))) (q (q (q (w 0x1dc3b380bf01b2 0x17e4159451b803a 0x95411a8067042e 0x1adc1628127037a) (w 0x1ed43e98299052a 0x11c42378161032e 0x1dc3b3851b0df2 0x1de05f801d01b2)) (q (w 0x146e03b801d1175 0x2c22038c0710fb9 0xcd42b445f987e2 0x7400381710a36) (w 0x1dc2fa846d00ee 0x38441684788a37 0x6f42d382990896 0xb9410b82cd054e))) (q (q (w 0x204465942a785c6 0x15b2416c2e30c06 0xb1441689c980ea 0x180c2e682e0905b) (w 0x27ee09181571022 0x8c416289c90ab6 0x42c45d882d045a 0x7400380d902e2)) (q (w 0x146c03b80bf04fa 0x272623888bc8a37 0x2c2252bc51b00ee 0x65c3d986b1046a) (w 0x1bcc3b083f108de 0x65c5cb4a758f7e 0x1ad253eca750dd6 0x11bc1cd86c10bf2)))))) (q (q (q (q (q (w 0x295c53e8a75035e 0x36400380770a36 0x65c45e439b803a 0x1dc28d839b0bf3) (w 0x8d42fc85708737 0x7400380d90736 0x1dc2fa851b00ee 0xa540888a6a80ef)) (q (w 0x146e00c878a8737 0x5c423683350ef9 0x954461851a8bf3 0x6f414c82930222) (w 0x1e042af82170f0e 0x172c2f387750e1a 0x146e0b8812302ae 0x8ac1cc89c70f09))) (q (q (w 0x17e43bc8b8d0a36 0x1dfc05f800701b2 0x54c00e80770eb6 0x7403b80070ade) (w 0x11c40cb8ba2803b 0x1dc3bf801d0dda 0x19a44648600803b 0x1d2a03bc2691916)) (q (w 0x1aca05fc7c301ea 0x614094451b889e 0x17e603182350253 0x6143a580bf1151) (w 0x15c62b886b28e1b 0x248c3018811165d 0x11e23c0c063030a 0xe94225861507d6)))) (q (q (q (w 0xa742d381bb0742 0x337c32988a9859a 0x1d2c05f82590e46 0x6143ea87150f2a) (w 0x16ac59740bf80c6 0x1d3c384825994a2 0x18c05f8563030a 0x159c06c810b046a)) (q (w 0x120205fc44f08da 0xb8c16887d11346 0x18c59788110c06 0x2fc35987c3046a) (w 0x2fe0c280d908da 0x1c8c66f86491151 0x1d1c56880f51022 0x1c443db8b710d62))) (q (q (w 0x6140a987b10f1a 0x120621d8876889f 0xb344bd85a70c0d 0x1c8c3d487f30e3e) (w 0x1e0407a82a1053a 0x10ec1a9429d830a 0x1e443e387130f9e 0x1b0214ec185053a)) (q (w 0x120414e86b3134e 0x113c23680bf0e1a 0xd205fc18501b2 0x28c2d883a503ae) (w 0x51c09080f30b3a 0x55c0ac85e3023e 0x17e42dc85ab0582 0x1c543ca803594a2))))) (q (q (q (q (w 0x9f40c2810b0faa 0x364031823508da 0x1fc412c40a38ace 0xb0403b855f0e3a) (w 0x9f408580a30bf2 0x364031823508da 0x28e4898567030a 0x1f1c38982590f85)) (q (w 0x9f408585670146 0x364031823508da 0x180c15340a3830a 0x29742e588110bce) (w 0x2f41f883a50896 0x1c543ca87dd01e7 0x18c11a81850faa 0x1c7c528411f81b2))) (q (q (w 0x11e42d583f10fe6 0x42c08f843b165e 0x194c11a846d04fa 0x61406c80630a4a) (w 0x18544d08922823f 0xfec1fb83a10c06 0x10ec59784791022 0x1f1c38987c30f9e)) (q (w 0x194c051811f0f22 0x36411a80630a4a 0x33a2051c46d030a 0x47e2a388c31626) (w 0x28c359898d0d69 0xd2051c18508da 0x1ec413e810b0ace 0x8d43db87110f1a)))) (q (q (q (w 0x1efa01ac18501b2 0x1494329803501e6 0x2dc43588413046a 0x1ec43c687110f6e) (w 0x54c05f80a308e6 0x12aa01ac18501b2 0xf9a051c2ff05f2 0x98c34c40bf8766)) (q (w 0x230c202897081e7 0x8dc46582c10243 0x6144c68422828f 0x2a4c0a341d788da) (w 0x341c2a387c30876 0x24943e885f10a8e 0x3640eb87c30e92 0x51e42a846d030a))) (q (q (w 0x1ec40ebc5630e8d 0x18043344147828e 0x206a12cc2691916 0x1dc14a82c101c2) (w 0x2c214ec18504d2 0x15da14ec29d0456 0x19a417f8cd50942 0x1f6a150c2691512)) (q (w 0xa84153c55f130e 0x51c5e08913030a 0x147c0aa42a188da 0x1f0c3e8812513fe) (w 0x11b40c28bc10542 0x11b415342a1828e 0xd4e21d87da854f 0x11b40c282a70abe))))))) (q (q (q (q (q (q (w 0x3845238930854f 0x47c15387c3191a 0x51c0c289130542 0x72c01942a188da) (w 0xce01b80ff0106 0x50a041c1c10259 0x2322153c0090016 0x1c21d2c25d05ae)) (q (w 0xc9409640719782 0xc965e0818500e2 0x50c03e80450539 0x47423681531226) (w 0xa76236811d064a 0x54c48983a50285 0x51c150846d053a 0x21ea14ec01d006a))) (q (q (w 0xe9648986750ab6 0x28ec1d9c271022d 0x320201bc03701fe 0x2a2433482bf00a6) (w 0x1f4489846d04d2 0x1c21d2c037074a 0x6141d28325024a 0xd40a382a108da)) (q (w 0x329a038c29d003a 0xa74038808304d2 0x242a038c1470542 0x2aa14ec13f027a) (w 0x323465a8113049e 0xafc023804b0af2 0xa743c7825d19aa 0x11cc01b89131216)))) (q (q (q (w 0x740a98035028e 0x1c43d8856d00e2 0x11e1bc8948806b 0x14ca038c0750251) (w 0xe644584129830a 0x158c4288759196e 0x4a601a8129028f 0x54c09485f30445)) (q (w 0x215406c803506f2 0xa6401183b28253 0x1632011c0ff1476 0x4fc339422384ba) (w 0x8c1118913084a 0x6140a9837908e6 0x4a401a80d9003a 0x21ec09f82228543))) (q (q (w 0xa840c289130046 0xd41bc84730252 0xd606c8153003a 0x1d62094c15f0301) (w 0x57e2b184230c42 0x108c0af81310e7d 0x54c396415f8ac6 0x15aa0c0c007030a)) (q (w 0x75a111c035030a 0x6042bf8223028e 0x1d920a3c035000e 0x28bc5e08185130e) (w 0xa343b04181830a 0x8ac4e24223830a 0xb441cc80710eda 0xa3406c85950ee6))))) (q (q (q (q (w 0x3640c0846d0446 0x6142d94071830a 0x6060c2846d14ce 0x275c22b84f312a5) (w 0x88c00888928447 0x28d452882370eda 0x1da43b08075148e 0x614085870b0eba)) (q (w 0x107c06c827d0ace 0x8c038818108e6 0x3640a9801d028e 0x8e01a8007030a) (w 0x1f72038c73b0ff1 0x156c0c2846d066a 0xd401180071176 0x3640c2882c828f))) (q (q (w 0x8c416289fa8303 0x1efc03a8181045a 0x22ec13e81850216 0x22ac0a3855b01b2) (w 0x8e01a80070046 0xd6141828519b5 0xd4172828b1045 0x51e2ac87bc806b)) (q (w 0x2044444860306d1 0xe4c06d41818b8e 0x88e2ca88f281b7 0x27cc141c02314e1) (w 0xa2e01187c50582 0xa3646688490e45 0xa5407088b702a9 0x1f4c3f5891b119a)))) (q (q (q (w 0x47c46a42a1921a 0x244c14587c50542 0x47e14180230fd2 0x224409f88cd0b19) (w 0x1f1414686b7006e 0x36423687b51226 0x8c00e8283023e 0x5201bc1770516)) (q (w 0xda08fc8c91476 0xde01187c50ab6 0x1f4c16384f10be9 0x3e4334428b88da) (w 0x12444ef428d852a 0xc960118b828543 0x17d4236812111a9 0xc943a6828b0fd6))) (q (q (w 0x1d9c3e280d902ee 0x2312145c023006e 0x1f9c1b58547046e 0xb6c0bb85f50abe) (w 0x1f4c14582c10506 0x1d9c3e280d908da 0x17d2141c023006e 0x1ed443c807511a2)) (q (w 0x1f1401b87670506 0x862011c0d90046 0x8a01bc2b1062e 0x11c437b402382ee) (w 0x11bc3d9428388da 0x2292145c2830de6 0xac6011842308de 0xb8a18bc0231149)))))) (q (q (q (q (q (w 0x1f240c882d10086 0x53401240438872 0xb8c2f88bbb0c0a 0x158c021819105a2) (w 0x158c3e840438872 0x29ac57540438086 0x1d1c3ac8a9507d2 0x1a021c4710086)) (q (w 0x10c158410f821e 0x2c7a021c855062e 0x11bc3a5414d8b2a 0x98c59042b18dd2) (w 0xc962a3801d1796 0x5941b4c2630575 0x228c2f88165864a 0x133462443258046))) (q (q (w 0x1ef21b5c58f0b22 0xc9442a43a59006 0x1d240b28850864b 0x215401183250dd2) (w 0xc961cc876c82cb 0x10e0218165021d 0x157c08f82690e01 0x323208fc6f50de2)) (q (w 0x244c08f816581fa 0xece07c8654823f 0x18021fbc023023d 0x232409986690396) (w 0x11bc13484610576 0x18742af876e87f7 0xfdc01186eb000e 0x158c3e540438086)))) (q (q (q (w 0x8dc20fc75307ef 0x10c06c822b138e 0x47c375444f90aa 0x1f2c1fd8736823f) (w 0xfee07e82370eda 0x8ac0b289c71175 0x10c227811f07f6 0x1eea021c02301b2)) (q (w 0x2b7a08fc7b909c2 0x113e5c583fb8ac6 0x2154160819113d5 0x265c21c844f132e) (w 0x11bc23880430846 0xc943b04317862e 0xc5c16b810e864b 0x278c337410f8086))) (q (q (w 0xfa42cd431792ca 0x1bfc11b84e11196 0x1bf4226819113d6 0x22f42af870117fa) (w 0x59416086f50e0a 0x10c01182d701b2 0x3f461b4165821e 0x10c08781650dd6)) (q (w 0x12dc62e40438046 0x5962ca8c4c821f 0x177c5578b130a69 0x3f42a38cb71186) (w 0x4417d8b5288af 0x114058446185fe 0x16dc337831700f2 0x1d4c3fe80fd0bbe))))) (q (q (q (q (w 0x157c2b189c712ca 0xab400382370456 0x2c600e80d90086 0xc5e42a861d0105) (w 0x271c37f40b18162 0x8ac11b80b1117a 0x2aa058c02301b2 0x2ae0898a9d00b6)) (q (w 0x2142240c3990f79 0x158c3a38aeb01ae 0x149607e810e89e3 0x1a22299c4710749) (w 0x15e42bb84050942 0x15cc13881188ad7 0x14cc2b5852f0956 0x14941b185b70642))) (q (q (w 0x13c407e8299052a 0x11bc238855f0b2a 0x10c1568007062e 0x15ac62f4271803a) (w 0xc5e45e8547114a 0x11b455b8191015d 0x151c65a86ff062e 0x2be45e83630de2)) (q (w 0x132218bc3391179 0xc5c37f896908ee 0x1c141638b5b0d3a 0x2ff437e81e5015e) (w 0x1bbc37d88a50e02 0x1c2af80b104e2 0x10c156802301b2 0x2be2798a328087)))) (q (q (q (w 0x1f9a058ccd70b1d 0x158c2af874d08ae 0x1be43e2846f0bea 0x1612138c0430046) (w 0x7c29f86951236 0xa6412a81bd0ad6 0x1f9c07e8211052a 0x17d42b1855f0e9a)) (q (w 0x7413887eb058e 0x8c37c846f0f8a 0x163a00ec0430e62 0x76c26f82b90a5e) (w 0x123424984cb098a 0x8460218a70803f 0x1d9c07e88cd0529 0x1be400e82110f8a))) (q (q (w 0x228400ec0230086 0x2c4c53584ae8047 0x237429a868901aa 0x152c2bb40438a8e) (w 0x9c61868a8a8423 0x287218bc55f0ef5 0x35c5ba433983ca 0x743bc877f11a6)) (q (w 0x11de0bc893088af 0x2abc255cb1b1445 0x234c4618cb70086 0x28042c040438eee) (w 0x1e1420c84e10756 0x17dc06b86430d2a 0x1d6c09883390bfa 0x1bb4146825504d2))))))))) (q (q (q (q (q (q (q (q (w 0x1df43bf843908e2 0x254467244af88da 0xa4c3ad82550672 0x152c2b544f19512) (w 0x123406b878509e2 0x10c3c588d3095e 0x1c9423886ed0046 0x115c236877d0f06)) (q (w 0xa844694043803a 0x8e011801d0086 0x10e3c4855b0ef5 0x32ca00ec01d0046) (w 0x2efc3dc402382f2 0x115e4288cf08543 0x115e22b85f10ea9 0x8a02ac0550c89))) (q (q (w 0x1ee437e802380ea 0x8c37b44af8ed6 0x2152011c7650f66 0xb6400e44f197da) (w 0x14ce16c8bd68a4b 0x14da2b5cc970dfd 0x1f722b9c26f04ee 0x1dc43fc88071656)) (q (w 0x115c06b88548b1b 0x1c0c09189208b37 0x8a2d8c771100e 0xfec1b24023965e) (w 0x215c3dc459b8b36 0x2eb438245b38ec2 0x2dfc1cc8b808b73 0x1db40f287f48bc7)))) (q (q (q (w 0x7416980f28be7 0x17e6538859b08ae 0x164202ac0551499 0x20c280c54f0a02) (w 0x18760d18a788c0f 0xbb4174826f0735 0x15ca310c01d0bf2 0x165428e88fb0942)) (q (w 0x17e417486210106 0x63c3514621803a 0x243c5f3467382f2 0x38407e8b710ce6) (w 0xb9c47d801b037a 0x188430e822b01b2 0xe6a33ac01d0bf2 0x16ac56646fb92ae))) (q (q (w 0x215c13085e9052a 0x1bec45d8083117a 0x3645b881710542 0x8ac33a82eb0332) (w 0x742fc861d0c42 0x1bf40bc8cda8543 0x1d437546218f72 0x178c15a46758ec2)) (q (w 0x79410985e51112 0x56c37546fb8cea 0x17a42d585e300b2 0x3f431086fb042e) (w 0x23ec0de8c3701c2 0xbac17682c10456 0x742fc80d90346 0x79401b45e38542))))) (q (q (q (q (w 0x172c2f385c71112 0x18865a7876c806f 0xa8615085e31291 0xa8400e8c730bf1) (w 0x178e0d18bc68543 0x179c1608a0910ad 0x28e237dc5cb006e 0x5c40cc86f90246)) (q (w 0x3f409186f88e17 0xb0411580590036 0x1bec38582eb05da 0x19e30e86b700ce) (w 0x3640338c730ecd 0x1c2a033c7e3003a 0xb0435b8b71006e 0xbb417481a30332))) (q (q (w 0x148c3f340378f6a 0x1a745fa85070b06 0x1fac5ad84e10cda 0xbac66082c104de) (w 0xdc11581e50346 0x745b987e30ece 0x17e43da80670fca 0x2cfa01bc2a101b2)) (q (w 0x19c3f280370bc6 0x742fc82a10f6a 0x9dc65a8852806f 0xa86248857280cf) (w 0xdc283c36510a2 0x273a291c01d05d6 0x241445745f982f2 0xb9c05846fb8b26)))) (q (q (q (w 0xba2058c4ed0482 0x1f9c10b822b0542 0xad41598955037e 0x1f8405887eb0596) (w 0x1d9c3a687990e2e 0x172c44485e717a2 0x1be438581230b8e 0x166c3da87670d6e)) (q (w 0x148c0d1819916e2 0x2c600e80d9006e 0xba20dfc39d0d85 0x6645e3424185a6) (w 0xbac03d80b68a47 0x194c23c459b85a6 0xe408d83e91672 0x11740a1830d18e2))) (q (q (w 0x76c15d8611054e 0x155c13c827302e2 0x10d466b867d17c2 0x13b42c9858f05d6) (w 0x148c5b8822b05aa 0x36405885e30482 0x16542cd801d006e 0xe600e80b10bc6)) (q (w 0xbac17481a304a1 0x2c400e82d30237 0x30dc17540398072 0x20a058c19901fa) (w 0x124404142a78ae6 0xbb41cd82a70aaf 0x7401b803904de 0xe6e5fe8bea854f)))))) (q (q (q (q (q (w 0x19cc2cdc90f0dea 0x336a2f1c61d16e2 0x1ed437c86b702ea 0x6f4153822b0bc6) (w 0x9bc14a829301c2 0xe405880d90c3a 0x2e1a153c01d006e 0x167c2b645e382f2)) (q (w 0x336c3e089cf089a 0x2e2c2cd8675170e 0x8ac06c80370bc6 0x211c0ad45e381c2) (w 0x1be403a8123042e 0x3842f187b50ece 0x23ec13781bd052a 0x7401c80b105b2))) (q (q (w 0x8ac06c82a70582 0x184607c80148bc7 0x2cea33ec2951476 0x1aa2385c2991962) (w 0x1c365c082390246 0xbb40d182a71291 0xa9c5e8801d0bc6 0x742f182ed0346)) (q (w 0xe40588472854f 0x13b437d45e3803a 0x336c37c46fb88c2 0x3840de859a8e23) (w 0x8ac0b882950526 0xbac0d18b7105d2 0xe405882a701b2 0x20a2cdc01d006e)))) (q (q (q (w 0x27bc28a82610afa 0x179c115821503b6 0x5c45f381590b96 0x1a2a391c1a316e2) (w 0x1fac16581590246 0x44439187670df2 0x5c414c870b01c2 0x1a2e12a81a316e2)) (q (w 0x193c0ab889f1945 0x17a410b470b8b56 0x17d45b88be70e16 0x166c34581bd12ae) (w 0x8ac0b884610df6 0xa9c17581a305d2 0x7401b80390162 0x68c12885e301b2))) (q (q (w 0x7415382eb05d2 0x242466d8654806f 0x232407081bd053a 0xa541498a3b0576) (w 0x8ac239825d0163 0xb4c17582e902e2 0xe401b89130a46 0x19c1b24037803a)) (q (w 0x1aa421086a28073 0x19e0b881a3074e 0x1bac14ec1271665 0xa9e23882830dfa) (w 0x246c23885b902f2 0xa9c382442188da 0x10840af82a788e2 0xd9416c891b10c2))))) (q (q (q (q (w 0x36401c887908da 0x57e01b8365003a 0x4a2210c4711149 0x92c21084710ce6) (w 0x21e4094c36505d2 0xdc1b2801d09e2 0x484428442182be 0xd9401b846d10a6)) (q (w 0x5c4660412182be 0x218403382ea88c3 0x21e4236836508e2 0x57c210812100cf) (w 0x48601b8365003a 0x11741a5849f09dd 0x163c1ee886b189a 0x165427682d90b26))) (q (q (w 0x74090812908da 0xd9443c8039006e 0x74292811a8073 0x141c09041298072) (w 0x48403383648243 0x7401b80390252 0xe416a811a8073 0x2f5a033c4f1003a)) (q (w 0x3cc68141218a9e 0xb4c2ca82eb00f6 0x3ce00e803900ce 0x4a60d1807b1251) (w 0x1d242ca8bbb1951 0x19c2ca8bc700f6 0x3cc42a801d0072 0x2f1c2ca812881e7)))) (q (q (q (w 0x3cc01c801d0253 0x181a01cca7100ce 0xe45f6806785b2 0x23240a140f3803a) (w 0x94417441438576 0xbac0d180f302bf 0x32ca079c01d05b2 0x2fc4436434b9056)) (q (w 0x1ec5e343658596 0x27221eec59500f7 0x1a8c1ee86eb06ca 0x3cc38286f50c3a) (w 0xd9601b8471003a 0x11b450d839b054d 0x1ec23886ff0dea 0x11c42ca86f506ca))) (q (q (w 0xd96079801d006e 0x1d8c67982cb0b3d 0x19cc4c387d10d66 0x32ca1cdc4710c3a) (w 0x1f7c2f082cb0b3e 0x19cc236839b0eca 0x2f1a1cdc4710c3a 0xe6e236839b11d6)) (q (w 0x33cc12a833b0b8d 0x1d8c09680190596 0x1c4c3c887c70d66 0x2f219dc9870fa2) (w 0x1f0c35a85e10696 0x2f6339833b0eca 0x9a403b82c11799 0x4940ab85c7025a))))))) (q (q (q (q (q (q (w 0x1acc3e180630fa2 0xe6c05e891307ba 0x246c1b2861d0ce6 0x3cc00e803908e2) (w 0xd9205ec03708da 0x3842fc433b82f2 0x6416585108697 0x1f5438a87950737)) (q (w 0x1d8a1eec7650fbe 0x1c4c3c887c70736 0xcec1ee89870fa2 0x3cc01c891b06ca) (w 0x3cc094803708da 0x15a219dc0bd003a 0x309c146439b930e 0x643e4812d04aa))) (q (q (w 0x1f2c3b18ca3169a 0x1f4438987910f8e 0x246c1b281790736 0xdc23680f30072) (w 0x2f4094833b017a 0x13ea05ec0f3003a 0xf2412d41299112 0x1c1c1a085850172)) (q (w 0x239c34b814f0d1a 0x2cbc2e385bf1112 0x4b6165806302ea 0x129403e83570709) (w 0x9dc13785770cfa 0x1f9459987e311f6 0x1adc0d1861d05d6 0x246c3cd827d025a)))) (q (q (q (w 0x11b43e987eb121a 0x36405e80390df2 0x7401b847101e6 0x1ec3b340378ace) (w 0x2f43e28595006e 0x17d400e80f301b2 0x164200ec0d9017a 0x1b3201bc55307b2)) (q (w 0x1b1201cc18502fe 0x1ffa03dc1850326 0x24c205ec7530aba 0x3ce3bd80e907e6) (w 0x1df437686cd0072 0x11b423a820f003a 0x5fe2af86e0825b 0x156c371425b8daa))) (q (q (w 0xda19dc6d5051b 0x74033847505b2 0xa5201bc475041e 0xaec464806798de) (w 0x62c362436584ba 0x92c0d6439b82f2 0x4b21e4c2eb05d2 0x156c3ff412d806e)) (q (w 0x11766518cfc8843 0x97414a8c710161 0x1efa058c2e90456 0x20741cc86d307fe) (w 0x1efc2ad87b0893f 0x173c0f4821689df 0x2fb430341e98bd6 0x251c3bd44f184a2))))) (q (q (q (q (w 0x154c2a788ce89f7 0x141e23c84350b22 0xfa41ff872b0f11 0x1e0c091891e87ff) (w 0xb5c3c2867b0eb6 0x141c1cc84350582 0x19242e3888908f2 0x1b3401c84fb1022)) (q (w 0x1de423a820f003a 0xffc09680370dda 0x83c00e80370d9a 0x674278403788ea) (w 0x83c16c82e905d6 0xffe09382b2825b 0x234a278c6530b5a 0x296446944fb8a02))) (q (q (w 0x1d6c21d812713aa 0x62c16b826f04ee 0xfcc237877d09f6 0x11d4107801d0d9a) (w 0xde01b812d0ef6 0x1de23785df00ed 0x2fbc3818c1f095d 0x194c2e7812709ce)) (q (w 0x8a096c6491106 0x173c011c6eb0cea 0x4b62098653025a 0x11d4107801d1815) (w 0x22f44a386e289f7 0x140632985cf0ab6 0x1bd2283c4751815 0x1f4222ec7b108ba)))) (q (q (q (w 0x11b43e14511889a 0x194c2e7845d88ba 0x26aa292c51108f2 0x17e22aec6d316fe) (w 0x11b436b876501d2 0x173c280828b0aba 0x7428385250ca6 0x1a3a145c475041e)) (q (w 0x11343e04525889a 0x149629284788ad3 0xe642cdc44d1001 0x5fa2dcc4790ad2) (w 0x16e41f483f3118e 0x302c23a820f003a 0x11d4107801d0b72 0x2e0432f876c82ff))) (q (q (w 0x1ec41cc85c71002 0x5fe0bf851108ba 0x1b5c48d899f0f85 0x83c00e817f08da) (w 0x1d42ae417f88ea 0x745c385cf03d2 0x16e61158475041e 0xa0c1eec91b07b9)) (q (w 0x173c22e85b908da 0x11d40bf86530516 0xb2c2cf881e82ff 0x243c66d86750f82) (w 0x1b1222ec43b170e 0x1bd22cfc98707e6 0xcdc2cf87631362 0x1294070845d070a)))))) (q (q (q (q (q (w 0x9cc1498295037a 0xfa427d857d0af2 0x11d4107801d08f2 0x328c32f445d8876) (w 0x10ec4c387630fa2 0x1bac093865e89f7 0x117432584fb0e0a 0x6b4053817f0876)) (q (w 0xba40b8822b0792 0x11d4107801d05d6 0x2c6058836482ff 0x6b637283f30fa1) (w 0x2c21e4ccef0fb9 0x28ec08240b1841e 0x18c350445d852a 0xd9227dc1571356))) (q (q (w 0x1efa058c0b108da 0x2c40bf4147828e 0x31341ae40b18e66 0x3c06584f90862) (w 0x4141ec831107a6 0x32d425d840f08e6 0x28ec2bc85770942 0x9bc13b88fb052a)) (q (w 0xfcc686417f8b2a 0x11d41ee435d9832 0x1bfc4b484ae86cb 0x83c00e817e87bb) (w 0x14920bfc0b108ea 0x11d4107801d0a0e 0x207c09686f28863 0x173c209843b0046)))) (q (q (q (w 0x38421886530516 0x5fc058826f052a 0x11b41b282828047 0x24c415386fe825b) (w 0xfa42508c07025a 0x16542bc8577196a 0x20c23684751236 0x3c06781f50a72)) (q (w 0xa5451d80e1020a 0x74137827711f6 0x8c0588475041e 0x741cd80b105a6) (w 0x11e2011c475041e 0x1612058c475093e 0x1f7c165812d8aea 0x11e432586970eca))) (q (q (w 0x43a0bfc4751236 0x4b2141c2eb02c2 0x2bdc402428b8582 0xec40ed83370ff6) (w 0x28f415a841b17de 0x1dcc3e887c1024e 0x5fc14182c10516 0x192c2d688830d2e)) (q (w 0x165423c86530c92 0x11bc23a891b08e2 0x12dc610417f8046 0x11d4107801d02fe) (w 0xb4c0b082ea82ff 0x8c0bf825d052a 0xbac0b085ba82ff 0x128456a83ba8507))))) (q (q (q (q (w 0x15cc13b84910a72 0x11bc2ca826f11f6 0x5fc04182830bbe 0xb4c03b417f8046) (w 0xa0e59587c880ef 0xbac174819d04a1 0x288a153c20f0517 0xd9623788c71626)) (q (w 0x47c3e044318bbe 0x301c2f985130732 0xbb41158cd30426 0x15dc0b084b30942) (w 0x23ec13b8c37037a 0xa9c01184710b2a 0x194c32685eb122e 0x5fc23a891b08f2))) (q (q (w 0x3042153c02308de 0x83c00e82a706ba 0x8c238817f08ea 0xa9c169828a854f) (w 0xa2e0bf8023041e 0xa54153c2550d19 0x16321aec2eb02c2 0x2f3424889930ab6)) (q (w 0xb0427882550cd2 0x16b432585df06ba 0xf2434788bb0ca6 0x156c141435d88de) (w 0xf2434788bb0b1a 0x2c41ae80828507 0x11c4237891b0516 0x83c00e817f0046)))) (q (q (q (w 0xa2c041807708ea 0x62c12d40778046 0x83c00e8c3506ca 0x2c6011807708ea) (w 0xe642f385f30425 0x8ac27782830bf6 0x7465d824b08de 0x23ec0de847108ea)) (q (w 0xbac17685730922 0x8c107807702e2 0x5fe0c586d28047 0x8e05880230105) (w 0x1b7a058c4210f95 0xb4c399425b8316 0x161a011c0770046 0x1e2203bc7c1023e))) (q (q (w 0xa2e469855b0862 0xf6c2c08c69081d 0x12dc65a857d0a7e 0xfcc4d2894686bb) (w 0x1b34236877b0ef2 0x83c00e86ed0072 0x3cc3be436588ea 0x1b343c5844d06ca)) (q (w 0xdc01186ed0072 0x3ce23a820f003a 0xd960ab863f17dd 0x8c079828b0ef5) (w 0x293c15e4023806e 0x3ce2b6855b006f 0x42c145c55d0de5 0x10862aa840e87b7)))))))) (q (q (q (q (q (q (w 0xf721edc94707b5 0x1c041658bfd06ba 0x1bac37985010abe 0x173c085847507b6) (w 0x11e432586970ca6 0x42c1cd8a55089a 0x13f4284893286bb 0x3ca1aec35d0b2e)) (q (w 0x293a079c2dd0046 0x24721edc2dd0046 0xf6402843dd804e 0x2fb41d284318a8e) (w 0x157c085847501e6 0xb7401185970a12 0xb7401183f306ba 0xde01b84ee81e7))) (q (q (w 0xd7616e802314a9 0x127e54484a713bd 0x165c24f8a4f0749 0x3cc2af82dd0046) (w 0x156c16e8023006e 0x3ce24f8596806f 0x281201bc35d006d 0x2e2a24fc2dd0046)) (q (w 0xb740118037149e 0x128429d403786ba 0x4c43ef435d8aee 0x1f41c544af8ee6) (w 0x1ad409886a889e3 0x14060ac815500c6 0x2cca283c0750449 0x165a29dc44d0246)))) (q (q (q (w 0xe642b445558946 0x7943fd456988f2 0x30a42fe456d8ee6 0x163661585fc8aeb) (w 0x1b9436e853b0dbd 0x16e601b859f8d96 0x1af4165806300b1 0x20043b687f51702)) (q (w 0xe9c29d86a88b77 0x17841d386c28bc3 0x8ac0d185bb106e 0x24822f0c2e905d6) (w 0x1db43fa8b810b1a 0x173c1a5458d9002 0x11e412a8653052a 0x1c643f6844d0032))) (q (q (w 0x663b587fb0f3a 0x23ec1a5c5550aed 0x16e42f085558a96 0xb740118a4f140a) (w 0x15562aa82ea8b73 0xdc5278a551275 0x2e2a2f1c2dd0046 0x194c2d685b10ab6)) (q (w 0x293c52a858d0ad2 0x8c50285b90032 0x29544a4401985ba 0x660bc80188ad3) (w 0x16363ff853b0ff1 0x32cc2d8c1250ec9 0x9dc1a545b982ae 0x8c2f0834b91f6))))) (q (q (q (q (w 0x127c1ed859f05ba 0x64041859f806e 0x178607c89ae8033 0x17e62e388891241) (w 0x17ee128827705d1 0xf6c16e80230ad1 0x201c2c687708c0f 0x1f4429d87628b1b)) (q (w 0x16341f887c90f96 0x167c24f83db0032 0x29ac4338cb48033 0x155224fc6a31296) (w 0x1bac165849f0346 0xb7401188bd0e0a 0xde00c80370d8a 0xdc24fcc9d0e01))) (q (q (w 0x22bc02840198032 0x101429a868905fa 0x230c2a384bb093a 0xb6408d4037996e) (w 0x642f183db041e 0xde01b85968033 0x64028ca0518e5 0x6610782dd0046)) (q (w 0x15d208dc8630429 0x11d448d82831816 0xbec1ab80148507 0x15562ad87c88a77) (w 0x15d636f83f30f95 0x1d8a2c6cc150f91 0x7d22cfc6cb07e6 0x17ec2bb45e3929a)))) (q (q (q (w 0xf4c25d840e8bf7 0x984463857706ba 0x18766288c4686bb 0x21c284883b02d5) (w 0xa0c12d839902fe 0x9dc502835d0c3a 0xbb4125826111f6 0x177c0ce847505d6)) (q (w 0xb7401180190c0e 0xa0e03c8b4684b7 0xd7600a81cb16b9 0xbaa1d4c1030751) (w 0x96c041819d0696 0xb7401180190c0e 0x66400d82ea84b7 0x1194214401b81fa))) (q (q (w 0xbf418582fb0612 0xbee2ef8015028a 0x124622854110f5 0x2ea417d816902da) (w 0x5a40b680490036 0x11d412d819901fa 0x6e00c82dd0046 0x25209ac1350e5d)) (q (w 0x83c4b34095812e 0xbee2818af684b7 0x21ba075c27d01d5 0x13f425c43098a16) (w 0xd2e2358c248617 0x2792141c46f0505 0x33463844658a06 0x12e612e8a12819b)))))) (q (q (q (q (q (w 0x29ea2a0c50b0c45 0x12641bd4607892e 0x1876386856a86f7 0x2aa0dcc1b909fd) (w 0x130400f40ab8022 0x13fe0d0898e803f 0x28b2311c46b10bd 0x6444f8467d8a9a)) (q (w 0x2ae08880aa8d17 0x1f2a372c4fd1571 0x6742b446fb8e6e 0xb74011801907b6) (w 0x645e3801a8033 0x57e16c815e8037 0x33021edc5550ff1 0x1f8a00cc01b0032))) (q (q (w 0x642fa401b89c2 0x293c6528bb28ad3 0x342c3e5470b8ab6 0x1c2c5278ca50e1b) (w 0x1c2e2b481a90ae2 0x2dca386c70d0d65 0x67452787e514aa 0x48c2fc81568e2b)) (q (w 0x1f8c0b886b700c6 0x83c0288767140a 0xb2c34345f98fd6 0x17e40d186d90e33) (w 0x7943f587150df2 0x1443b38a050fc6 0xdc2184051841e 0x1f142af87e700a2)))) (q (q (q (w 0x257201bc70b0032 0x14d2028c4b709fa 0x1714289443185fa 0x18c270823902b2) (w 0x1afc3fb87fd01d2 0x17162af86e1100a 0x8e428981e90cfd 0x1f243e5806309c2)) (q (w 0x12cc2e287d10d66 0x5c4527820f0bf6 0x127c38588f50352 0x171650280370342) (w 0x17142fccbed02bd 0xdc38581a9041e 0x1a7431385128b8b 0x15ac2708b5b0cfe))) (q (q (w 0x1bf406b81e50dfe 0x1c1437582cb140a 0xb2c02c456b81e6 0x1d8c65180630472) (w 0x16cc014891c80b3 0xa64135839d020a 0x172c0de85e70526 0x1aa40318159121e)) (q (w 0x46a2d9c0f3197a 0x1a8208dc1e50246 0x79408d80630e32 0x222444e82928bf7) (w 0x273c48785c7037a 0x3a409182cb00c6 0x17ee2fd86dd0d76 0x1b0c3fd80630235))))) (q (w 0x3cc2dd85b30bf6 0x17cc11c86ba8237 0x222415a85b383ca 0xba427d82c10b8e) (w 0x46c115861d0c42 0x11b81e6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,36271648783038509220282407),(3,12886425686),(12,106115153797167),(13,8634085101539662078048),(14,123160269013145),(15,109417121750045719400374346),(16,8596975459854200217740),(17,1004403328727646255),(18,9187577560622870315190),(20,12282093703),(21,130857051480199),(25,932345738448478343),(26,195614173281016867888986054670),(27,8265141250254309695535),(28,864774697848676383),(29,128103306305670),(31,12483739734),(32,264946977058585754074440089626),(33,16644571200),(35,131951059804239),(40,16712081457),(42,37782879876059934501363726),(43,6973621448971180490896),(44,460551477715470512524825452561),(47,8302025737250526199961),(48,1414163272303001631),(51,8043604672736312647818),(56,9150639005139001606187),(59,940910601039015841510602686524),(61,711652310518341665),(64,8781442908838572466311),(65,2031858),(74,932341339932188702),(80,2398346975798534291481),(81,15973810371),(82,53500871165184144330334351),(84,1558298803491717179),(85,616559730283776518244101374091),(87,139104932995277),(88,16644964464),(89,9298253519816232632522),(91,123159127916630),(94,136355549462640),(95,3813563557017258452111071658619218261641871366),(98,36272091640008665855344691),(102,103366643605651),(107,16712098033),(108,1425454),(109,123315045737123898500702274),(111,977397678177689746),(115,100065758928919),(117,711652309847171095),(120,29319845736439718850330655),(121,1121529912777728183),(123,716156463526002742),(135,136905372393622),(138,67706598131916623039299719),(141,1544941851312788536304546929574533208169452842023062339615),(143,8855491110951476633678),(144,1139544312495554748),(148,1032515439619671655611281924127),(150,14020647024826014990396),(154,8191340757661487718547),(161,8043627195683594027154),(163,136355683876942),(166,71032730835103358228185226),(174,309519165923766794971811274812),(175,1139542660073504912),(178,8707921672963121168558),(191,927825092632231969),(192,86742825904327642453377050),(193,76473745582605977626615953),(214,1134990677303369817),(219,23757471843),(220,13578425000094364835885),(221,1819509227992186914),(223,1134986279256989775),(224,16644980823),(225,1324087979945549830),(226,8781474434036232470663),(230,8781668101465398689926),(235,113261912186958),(241,11585037196439035723823),(243,264949393987743655112111964166),(244,130872971697813208642609166),(245,119859250946183),(258,1139547611231649980),(262,8966189605740598313094),(264,16712098024),(273,1139543211842838704),(274,14206428078128464511811598),(288,12953542832),(299,10551794345579341144090),(300,8966099507358228168842),(301,1080969473349263407),(303,12282282131),(310,1099011912359174291),(312,9150679567226556227782),(320,1292559484488859662),(321,986376289995858059),(325,708163969013848118374596984864),(326,136349643104280),(328,14508844000472858901004305),(333,100617059295385),(334,37783101309053563839143983),(336,16309379261),(337,1116998270905163831),(339,1414228697674375227),(341,297135834677153674679797694488),(343,14898962518),(344,1004402778501988382),(347,9187491980682997547168),(350,1117024657037074511),(356,9298276025712023183453),(381,133606435012778),(387,14794739153262386675778),(388,127558516924591),(389,16174882992),(395,12885844032),(397,1468216364308684806),(400,113263121064070),(401,1013430876934185105),(402,1080977172749623354),(405,133606435135689),(407,133605830336563),(410,3579078225698459222047),(412,94904624852840169098043423),(413,16644243480),(415,1292566082363932698),(416,114860719424487788796141627),(417,453120210480749292626196684832),(418,262473514905463726972644950026),(419,12175328519691929477130),(421,123709823377553),(424,19647258430245742634549270),(425,1089990964242292829),(429,981897982156300426),(430,873798943695323274),(431,1053962173263995018),(432,124828342653789855367290906),(433,16711753881),(434,264946977058585738679398121486),(435,109411771653779054783848495),(436,133603280773274),(437,76473561196237182259921067),(438,13577366650333239771184),(439,122406174417886809864421391),(445,277331515939597768003812868140),(450,113813011087502),(451,1121520013012099225),(454,71939277553795349765021835),(461,86871619936289),(466,1090003065044353121),(468,8191178615430451437703),(473,55314186107630342338822174),(474,12470512451469814947858),(477,119860996235410),(478,133055135768722),(479,133055538421906),(483,6125535304632931208008994249834530),(484,16644784218),(486,122606217510990),(492,1121530462668038296),(493,16644915306),(494,122059683455111),(507,16107044919),(509,1080977172481187927),(511,1414180314800414770),(513,1013429226861772953),(518,133054732099662),(522,1071980970021150855),(527,16107618416),(528,9187582053775929049240),(529,14631223386),(531,1080970025119252624),(533,589326562200383418984390279307),(534,76473524208164645364777099),(536,134156727894211),(549,15052993577442286829634),(551,131955221250145),(554,1139544312226996437),(555,1982646),(558,824256598948118674),(559,138553499295962),(560,16980123681),(561,9298172445126194438304),(562,1094503917638238408),(571,436899197539835926),(576,1089984367172657249),(583,1013397337668722827),(585,16242262243),(591,16241639454),(596,1445673074652561422),(597,9187573043278139285655),(599,9298140900131283918875),(602,1621361843598065704),(604,1094498966815826074),(607,1117024664956977318),(611,9335151500016058122428),(612,20771479611373918284407259527203119136),(616,131406874632330),(622,76473745668180419538337980),(625,1139547611030438076),(626,1013431976714248337),(627,86441553765684210439553055),(628,15772426447),(629,9187564045425740357826),(631,16644685902),(632,8781650092015765037195),(634,1139547611231813820),(635,9298244511517399384267),(639,1013416029701955726),(640,708167595791243854139286085654),(643,23878019120503932116525078),(648,138544975421526),(651,76473745654672369502593229),(652,136905372827824),(653,12214992912),(655,12550856727),(657,106115422740633),(658,12987642871343573827616),(660,139104932790485),(661,1121528814138826838),(664,9187573052623585460403),(665,1139544862251368641),(669,1058459725509836934),(672,106664910258351),(674,1675405039932162132),(682,15704465514),(683,16644923619),(686,5801279234161443785724698500005919),(690,19647221500737045271937038),(692,1117015865843703855),(693,5111783787710219786414659383713822),(694,9298212957725321977899),(695,136352327458880),(696,16644177936),(697,16309305533),(698,1080947480969617497),(709,1135039055814991889),(710,1053965468308422745),(716,819742003801276439),(717,1135039055009685597),(718,14499438098204019736582),(719,837753100084912186),(720,1747451633954258978),(721,1071953479478657070),(722,15089733908562725388294),(723,1842027226129039394),(724,1445717610041507888),(725,3514655),(726,3547451),(727,1288114707726852118),(728,981886977240719387),(729,594281947880267333963476230187),(730,1288079527045750809),(731,12282175623),(732,10552519497137359413262),(735,3416349),(736,3514653),(737,3547421),(738,8929224036907853553711),(742,74957828291419567651356696),(743,3547423),(744,1769969632091111458),(745,1805998429110075426),(746,1008911880251637793),(747,1801505829296980022),(748,986376289995923603),(749,3186983),(751,133602944999571),(752,12282175635),(753,8191192133926720372895),(755,3481903),(757,3547439),(758,34458075451054093767082002),(759,73148129640482377456369810),(760,1982519),(761,8855491099955487432747),(762,16644833376),(763,3383611),(764,1139547607875829904),(767,3121467),(768,124804368777350),(771,4427691495236538007586),(773,3547457),(774,9335151511563212128460),(775,6368958896100940945218756199923752),(776,7158160943453888921734),(777,3285347),(778,14942313105852063088706),(779,15052993570294320398402),(781,3318087),(783,3285357),(784,8855274904080005603375),(785,1013406134097330321),(789,3481935),(790,3514703),(791,626472924366164548418442690754),(792,282280555275775397087943393298),(795,3383639),(796,3449175),(798,2842945),(799,2842911),(801,3514715),(803,1058442130840871051),(807,3514721),(808,1085491219147604103),(810,711649014735487006),(811,1089951383434608754),(813,18777373921608059592012752877174996998),(814,7600878300365559554063),(815,126037453233597341170401306),(818,34156139382775536758947882),(819,3416427),(820,1094498968896159890),(823,1080944184179867760),(825,86871083065377),(826,7600896314764337471503),(828,1121528814339891375),(829,139104396075228),(830,76473524289237686672859340),(833,36272091640008665385730114),(834,136904298455193),(835,3210003717241516056601),(836,1099011914909565140),(837,563003285641371704),(838,1414199008578461746),(839,16913465468),(840,15973605535),(841,1441187618846343200),(843,3416445),(844,1053945679448522926),(845,8377184878184582828580199610146858),(847,3383659),(850,1121530462735163553),(867,1121520017038639257),(882,75264524164654729448087584),(883,1071984268556034183),(893,16242311280),(899,1558314196654506015),(901,9150584965792368173103),(902,131955220938838),(904,4543650969287522827644421900861462),(916,1794255),(917,16980582616),(919,8191178615430451511443),(921,12953550881),(922,27808651491857247890653210),(926,9335174021314206253216),(1025,1090003058870198351),(1028,8264925050529462878257),(1029,1121530462869053618),(1030,864786795631353905),(1031,1117024664017289336),(1032,3383583),(1033,2629919),(1034,8781650092016033685643),(1035,12802603372845937917984),(1036,1292568831210160160),(1039,10551947470165694996502),(1040,1013423729169260689),(1041,19647110820264355939139598),(1042,8264979067335235330075),(1043,133606435258566),(1044,3383599),(1047,2892091),(1048,1080950781651984414),(1049,3166841946426044125748030028604974470801915930),(1050,1445681871819456550),(1052,130856783569091),(1054,8781650099164000411787),(1055,139104530292919),(1056,16712081497),(1057,100617059246215),(1058,11806425149669892284448),(1060,12282380311),(1061,864770300876431424),(1062,10551947470165694996494),(1063,86441775180659589822799886),(1065,16644489303),(1066,2031798),(1067,11142315338119512449038),(1068,747772005199160331514836926478),(1069,1139545409590984898),(1070,8965991420966902775942),(1072,131953610063959),(1074,19647258443765338347929626),(1076,1013416029701980302),(1080,1139547611231568050),(1081,19647258394216945615552526),(1082,1013431975439237273),(1084,123157516910679),(1085,80273610948694),(1086,3121439),(1087,2892097),(1088,3121473),(1089,3383643),(1090,29319845736440270149992480),(1091,139104530170044),(1092,3416379),(1093,2580767),(1094,3121499),(1095,864771402066083904),(1096,1008886590141939808),(1098,1139534415615557826),(1099,1445681871819423758),(1100,107214867251355),(1101,70730351792736862400528588),(1104,12886392896),(1106,12215107614),(1107,819735405792378934),(1110,100617260753046),(1111,1139532216458084546),(1112,1121524412534620214),(1113,8191286716664982528139),(1114,4503157976597392033060930657566774),(1116,15973752991),(1117,16644522042),(1118,16644292638),(1119,123709622239385),(1120,8191196629828960985235),(1121,139104933011672),(1123,16712098008),(1124,103366643826827),(1125,29319845722916825407553568),(1129,16241918016),(1131,16242180192),(1132,100065759387672),(1133,132504104698031),(1134,1139547611231699122),(1135,133606502391978),(1136,19647258394225192422604814),(1137,15973753039),(1138,1071957328440713358),(1139,3416411),(1140,133606435078322),(1142,1139547611231748312),(1143,2744607),(1144,136904834941014),(1146,136904298733721),(1147,589326561720673477681269047430),(1148,8781663602815117344928),(1149,12685074598),(1150,12685074607),(1151,100617059385486),(1152,999912929012080779),(1153,1089973372055986237),(1155,15973507238),(1156,783706608773414958),(1159,14508844000472858901004302),(1160,106115422937258),(1162,1089984369185931361),(1163,3481969),(1164,309517351944682983435171741710),(1165,138553499271261),(1166,122059683381383),(1168,11585118287070851620890),(1171,14056981996249688064074),(1173,8781650092012610896007),(1174,1445688469694595098),(1175,2028448957264014187361744988487686),(1178,11142315338119445266446),(1179,119306676412550),(1180,19647258394225192691040270),(1182,10551893420373096783894),(1183,932333094467453063),(1184,1071985919098314891),(1185,1116992773347090489),(1186,1071985919098216587),(1187,86441406191725022686732313),(1188,131955220938849),(1189,1080950778497318929),(1191,3481963),(1193,16980476124),(1195,16712081587),(1196,32644945066126123295170586),(1197,139104932954299),(1198,132507124957233),(1199,122060489121946),(1200,9335174031210079535316),(1201,1013416029702013078),(1202,1080959577744744497),(1204,14020088508102268911676),(1205,999912930287149198),(1206,1013431426891710658),(1207,121510599155912),(1209,864770300876283968),(1210,16175055055),(1211,1121520016837673154),(1212,7084387452663326171179),(1214,1058442130840731787),(1215,15033327712),(1216,60452194623461913275760774),(1217,60453412140099823989784715),(1218,12953477280),(1220,8191075032088930558091),(1221,1135044011470176477),(1224,1094477526070542490),(1226,8633918497494601515146),(1227,16912924796),(1228,133603213631638),(1229,133605831188693),(1230,1013412731167121555),(1236,70730351788228314701971594),(1237,10551929440923711389721),(1238,1094498968359362743),(1241,18136064199188913963876366),(1242,9335169524304802873450),(1243,1013431976714576017),(1244,1053958323832209555),(1245,75264524660127665011499202),(1246,1441220604597829664),(1247,12282150963),(1248,986391685037965471),(1249,13356005721448725102666),(1250,136905372844208),(1251,136905372721328),(1253,1121515067491705015),(1254,12765628834750780792863),(1255,1288061931168718870),(1256,684626310412361752),(1257,12765709902292852490266),(1260,8191070525190499868814),(1261,1099011914909311159),(1262,16309305554),(1263,136905506963639),(1264,1094478076094898330),(1267,23878683284360327426474001),(1268,8191286701271417012363),(1270,1013431976445812881),(1274,7383693401798483610300883088785451),(1275,123708011675801),(1276,7600923328665922953231),(1278,16309379282),(1281,116010759110803),(1282,1925342),(1283,71939757254709658328088714),(1284,12953550897),(1285,297140974715023048830106271778),(1286,8781695138457936527554),(1287,8191178615430451503246),(1288,9150666055327558467782),(1290,136905574195416),(1291,1139547611231781084),(1292,8781713157805322133643),(1295,1090000317541212365),(1296,1135039055009423421),(1297,136905506832567),(1298,1080983764852793371),(1299,16175161566),(1300,599230082477696399194557923467),(1301,73450951463258936370118850),(1304,123709823844559),(1305,16712081644),(1307,282280554205729115229970071570),(1308,10551893412126692425745),(1309,12282380423),(1310,1558296054712647739),(1311,123709555335328),(1312,123709823385759),(1313,8191178615430451511449),(1314,10551929455767185514521),(1316,133605831123122),(1317,23879015370781403396653070),(1318,12765709907790410670111),(1319,1974494),(1321,71939720343215909902057670),(1322,1818831),(1325,1292583126337929242),(1327,123617277192009961460531234),(1328,1071978770997559371),(1329,563009333156724795),(1330,1121529914053034197),(1332,1085498367248244934),(1333,16712081624),(1334,1085498367919333575),(1335,981897973699403803),(1336,15033876576),(1337,133606502392010),(1339,1085496717980950733),(1340,132504104468625),(1344,130857051955366),(1346,1135039063466533059),(1347,138554640253129),(1348,133603213631654),(1350,76171182144862937690120394),(1351,16175030431),(1352,1071984269831094446),(1354,563003285641371696),(1356,116009685147786),(1357,8781695138458674774210),(1358,1121515617918664857),(1359,136905372664009),(1360,11806479192865622130720),(1361,11806479192865622065184),(1362,16980582632),(1363,139104932823227),(1365,123709958062173),(1368,309514329630174497402702397472),(1369,119310837670039),(1371,76473745663678469178458306),(1373,139104597016685),(1374,1288059732078313497),(1375,136905506832571),(1378,8670924591577570017474),(1379,1103497920874348738),(1380,10551947470165627813902),(1381,1071978770998051017),(1383,14020088512500852293691),(1385,111230362982079015997546604),(1387,75264598438093461590319316),(1390,1080963975791517750),(1391,1080977172481187894),(1392,819734304602578998),(1393,927841588461051958),(1394,1080963972637048849),(1395,1008906379673067574),(1396,1080987069697146934),(1397,1080963972637253686),(1398,16175055023),(1399,819734303528837174),(1404,1711436585126035515),(1406,1058448728715903115),(1407,4464548965583463874585),(1409,14315123796898765725730),(1410,37781330205425513064038426),(1411,1639378441600868396),(1413,14905419607257471377442),(1414,133605831155925),(1415,133606435135701),(1416,1071977121730609294),(1417,119861331779730),(1418,139104597278899),(1419,71939720181062681064751242),(1420,999920078253801619),(1421,119861331779735),(1422,6899902026121131114550),(1425,8966176085046111862978),(1426,136905506963643),(1427,106114684543121),(1428,103366643761299),(1430,1080963975791370294),(1431,1288079523354763278),(1432,954876934147858626),(1433,37783101309053561691562010),(1434,1360178899908419598),(1437,873796744135131270),(1438,71939720181062681064857742),(1439,1008885488952279119),(1440,12282355862),(1441,1441187618846277649),(1442,711616025426518031),(1445,9335151502766045298876),(1450,824246153117778006),(1451,122059683872910),(1453,130872971751863002314694698),(1454,873798944165191818),(1455,9003020029747459407968),(1456,9335065932723119513794),(1458,1071985919098724522),(1459,837748703112060986),(1460,927843787484307514),(1461,1080977173152276544),(1462,1080987069697228864),(1463,1080943082923106383),(1464,927828394320977935),(1467,123155503849561),(1468,1080987069696950302),(1469,123152886317135),(1470,927828392241012766),(1472,1080966175754420251),(1474,1585335794821431328),(1476,113257281757270),(1478,7600923336362504347663),(1479,8929021365024385925136),(1481,96768768688270),(1484,846779545692659851),(1485,927828394321518622),(1486,711647913545687070),(1487,927847086019190848),(1488,824256600088977543),(1490,1071980969953902726),(1491,1094505567106941094),(1492,999886538719502471),(1493,121510666330258),(1495,8191178618729053544595),(1498,1080983771161567322),(1500,27381350499),(1501,15772442679),(1502,131956429406352),(1505,1089950282312196193),(1506,1139547611231781052),(1507,12953542816),(1509,6899802946929194852494),(1510,1032515441575152628765896966170),(1511,1080987065535692879),(1512,1080987069696835680),(1514,8633787863964255625246),(1515,1139544862251368636),(1516,1013432525933666450),(1519,1121530462735007938),(1521,8781704123664945242278),(1522,1013431976446140561),(1526,16980582641),(1527,12765628834750780792858),(1530,13355929156955920621615),(1532,8043735295270669844679),(1533,8043708269824413597895),(1534,133606434652190),(1535,1121530463943221474),(1536,139104933011691),(1537,16711876809),(1538,72846562340434513287987376),(1541,136354475475033),(1542,71939794188743398680805580),(1543,9298212923638247186507),(1544,927825092632322126),(1545,16443170982),(1547,8929233021562488823895),(1549,1071953480082833547),(1550,15772401839),(1552,127558382452825),(1553,1818799),(1558,16980123824),(1561,4612172466017123557435),(1563,12685074582),(1564,75263934283211826116313222),(1568,7121168378859754864656),(1569,8302034751597210828960),(1570,999899733328912531),(1571,15973703839),(1575,1090001967412740294),(1576,1099011915781652647),(1577,8301755496530583838856),(1578,60453412140101473727029387),(1579,7158160955549053763722),(1580,873798943695364234),(1581,16712007869),(1582,136904768413846),(1583,16308953254),(1584,9335151503316136460449),(1585,12282380463),(1586,16308953263),(1587,589327769465779870005114003590),(1589,13355924648408021327914),(1590,15101288623),(1591,981871590588473482),(1593,1053948428227633326),(1595,1090003065044598898),(1596,1117012562744901725),(1598,8043694750228364476574),(1602,1012654900665982928595003260938),(1604,1094478076094898346),(1605,133603213631623),(1606,12550856854),(1607,102816619487367),(1608,139104932831445),(1609,100617260589203),(1610,1058470170803429546),(1612,12550856870),(1614,10604142622),(1615,133601266843678),(1616,86869069873182),(1618,1843407),(1619,139100771729562),(1622,1418650926796947470),(1625,1288061931168718862),(1626,16712106225),(1627,139104933011688),(1628,8633913996085943459883),(1629,83572548182049),(1630,837756402310529047),(1631,264946673646399610962649014289),(1632,16980123808),(1633,13825368142),(1634,16242032718),(1636,12322780866295170981919),(1637,11806425149670160719904),(1640,1621361843598065703),(1642,134703195054263),(1643,16443506784),(1644,8265069139324829949967),(1645,23878056036510077672480790),(1651,1990851),(1652,1099011913835569335),(1658,1013416029702013070),(1660,8191142586633432547473),(1664,136905574064281),(1670,131947905597519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574829 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1acc3e480590f95 0x293c079811b0fa2 0x6a42b58a0502e2 0xdc47a81a10b8a) (w 0xdc0d485f90e16 0xd7201bc20f0e16 0x5d45974059988a 0x1c0435f87db00c6)) (q (w 0x46e4e886c481e7 0x273a27dc1730dfd 0x5cc08d456b82e6 0x171600c88d68b77) (w 0x2d545ef805b1305 0x17142af88f50f26 0x9dc2bb84bb052a 0xdc175842704de))) (q (q (w 0x2b22fcc083041e 0x26dc1ba88f9013a 0x1174009800f17be 0x27647a85770076) (w 0x17e432b8c55091d 0x129425d809d188a 0x23ec2bb84a30396 0x23d4213826f04ee)) (q (w 0xdc175820f0b8a 0x9dc65a409d8106 0x20c175809d06eb 0xdc175409d806e) (w 0x11761ce84ee806f 0x9dc47d8c510b2d 0x27401b82610b8b 0x27622e8570806f)))) (q (q (q (w 0x12fa22ec39d0ae1 0x1d9a25fc1c70a16 0x1bfa1f8c76307e2 0x15022fcc6df148a) (w 0x17ee0e3850b120e 0x19cc35b81750df1 0x71c28582208c3b 0x36412382ec8443)) (q (w 0x19ce28580d88c4f 0xde01b86dd8b2e 0x17e63e585f90ed9 0x1b7a385c43908f1) (w 0xe7435d44fb89f6 0xe9c3f147158f72 0x28e435e47198d76 0x6840d486ff1702))) (q (q (w 0xb2c030472382e2 0x1bdc221829c8e5b 0x1b8214ec6eb0dfa 0xa7437f473182e6) (w 0x1cde1158b34853b 0x70a39dc443159d 0x17442f685dd0006 0x12645fa4003836a)) (q (w 0x80c0e78003092a 0x215c19c82b50432 0x222433385e703ca 0x6d609885c70b96) (w 0x1bf20e7c55f0f95 0x61c351420390b2 0x1dc208dc5bb0236 0x48c37b433987e2))))) (q (q (q (q (w 0x6d427343f1824e 0x86c15c449580ea 0x1bb22ddc25d0526 0x276203dc03900f6) (w 0x3f41d945d1810a 0x177641a82e28767 0x1da60c881790dd9 0x45e08c8937022d)) (q (w 0x195644781850ca9 0x20523c0c0710569 0x35450147d580a6 0x1fb61398b1481ab) (w 0x14f240ac2c50569 0x1aaa068c0d101a6 0xaca40dc191031e 0x27a22fec5fd137e))) (q (q (w 0x47c2c1481d8272 0x20b60f682be9057 0x20d6007813f1451 0x1ecc3b0844315f1) (w 0x10ae1aa842a906f 0x20ee4228237112d 0x26400783bd0855 0x26628484930612)) (q (w 0x20da1dec2370a25 0xd5441a442b823e 0x3ae0758598906b 0x1a822cccae30ea5) (w 0xedc44d4837831a 0x3ec49f48478622 0x2166168896890a3 0x217e3a889210e7d)))) (q (q (q (w 0x1f42431c4b71535 0x219e3e487cb10b2 0x21a2435c19b0909 0x123a083c4ff020e) (w 0x23fc06c44ff826e 0x20de0c4883690db 0x1d02437c1890d95 0x2ccc3ff42a38546)) (q (w 0x1d4a43bc7f9100e 0x224e3ac87511666 0x30ca44bc39d0d41 0x1e0c3bc878b09c2) (w 0x1bfa44dc7850efa 0x4c420c489d973a 0x228e40f863f113f 0x1b5a01dc03b0159))) (q (q (w 0x49c39a48a98312 0x1bb245bc33d1157 0x1cd2462c6cd02e6 0xcf4466c1270596) (w 0x23460be8776919f 0x285245bc1e5116d 0x204427348d58a96 0x1612475c0d90c06)) (q (w 0x2fba197c2b3065e 0x171a446c969111a 0x2f5437f48f38252 0x6e00d87e491f3) (w 0x1be2482c33d1385 0x279a485c7d309ce 0xb1439a490d858a 0x5dc37c4735824e)))))) (q (q (q (q (q (w 0x89a489c7690efe 0xb7a48fc1c70492 0xb143c242df8456 0x24962a080d89247) (w 0x23140bb81890d89 0x23160b986d28d8b 0x1bca494c1251579 0x220466549318e0e)) (q (w 0x1bfc51289189103 0x72404049198fea 0x24ce42e89948103 0x2416320894f1209) (w 0x25a200dc01b0fd5 0x7b400a48819102 0x24ee0cf8488926f 0x2baa49fc18d0d45))) (q (q (w 0x25363a3874d149e 0x25463f481850e05 0x25563a681850dd1 0x7e324869f003d) (w 0x1a7e4f0804f1911 0x24fa409c8131995 0x17fc346493f82ee 0x9c0e245ff8e76)) (q (w 0x10c617f8430838b 0x39e07380eb0dd1 0x2a7a075c4431199 0x10c422d889512ee) (w 0x22644af473b8a8e 0x1ecc1d889309133 0x552466c7b10f82 0x31f464a4931824a)))) (q (q (q (w 0x13f433c41ef83de 0x257e16885848cf3 0xff61fc83fd0c2d 0x16ac0d0809901e5) (w 0x85c05385e9049a 0xe240de848700ba 0x8ac328873908d2 0x13dc1848863095a)) (q (w 0x1004249851d1316 0x1d543d38a6b1376 0x2a9425b84fd0be2 0x180c5514099896e) (w 0x2492079c811014f 0x9361718ccb0456 0x3294184c09918ed 0x70c00b8104895b))) (q (q (w 0x176c0ed82991652 0x240c2f385a1078e 0x6f40e882c1059a 0x336c43988230b96) (w 0x69437080e9128e 0x1c743f88171095a 0x1ef403a85f10eaa 0x1ff411b8701194a)) (q (w 0xd1a00bc7cd0132 0xfb426183e7075a 0xe4425a86170a26 0x418c837f072a) (w 0x189433185db0386 0x8540fe85a70b42 0x18e448b85e70c56 0x208c2e485cb03a2))))) (q (q (q (q (w 0x3a44a38cdb10e6 0xaaa000c23700ea 0x85c17182e50412 0x245c2f386030a26) (w 0x82611b85cb1022 0x24f407082790231 0x34042be84b30412 0x1fc400086e10816)) (q (w 0x159c2f8871d0f4a 0x1ef403a80990ffa 0x5c3e68701194a 0x15e2000c70102ee) (w 0x2c1440240179826 0x13343ed858f0262 0x7e40ed84b1143e 0x1dbc00481c5005e))) (q (q (w 0x8ac12e8273020a 0x1504149840b12ee 0x97c47d80171682 0x71c28587010f4e) (w 0x17c43aa800101b2 0x1b8420580168233 0x3640e3811902fa 0x1c042f887550002)) (q (w 0x15041ce8b8e8003 0x4662f887550f4e 0x336a0fcc39d0ff9 0x6f461b80e10e62) (w 0xbac17688fb0456 0x1ce40fc86bf0352 0x1d543c388f50232 0x2643fe80010be2)))) (q (q (q (w 0x63808ca50f7a 0x24ea08cc2e7084d 0x418481f988d6 0x21a4024805884f3) (w 0xaae23581a112c6 0xb445d781bd11c1 0x8dc40281890cae 0x1ce439e805d00f2)) (q (w 0x67c31183a902da 0x1b8415587870612 0x1d543d382790816 0x11ac04c87fd0be2) (w 0x28143fb42798002 0x180c2fb82b503ca 0x240c47f87391996 0x4dc02781890ede))) (q (q (w 0x1ff42478079023a 0x40432b846b0132 0x1d5407e86e10206 0x9e418480010be2) (w 0xb6423189828557 0x4642478283008a 0x68417582ed11fa 0x3f432b82ab0f0e)) (q (w 0x26413c81030202 0x423585f10eaa 0x26624984b08003 0x60418ca50001) (w 0x46609184a91685 0x1d5400c82370f0d 0x9e600087e70be2 0xaae1e183df0c61))))))) (q (q (q (q (q (q (w 0xe2448e83550cad 0x1f9a166c46d0a12 0x29ac3fe80011786 0x2e940f8849285cf) (w 0x2d0414980ff1676 0x36428581c711fe 0x1d543d387bd00ea 0x1cac40243098be2)) (q (w 0xc6600087e70872 0x15f41c284a5002d 0x9e41b68804868f 0x190439c8551122e) (w 0x105c3fb88ff0626 0xcdc29d8053069a 0x195c2f887550f4e 0x15e41b184b3068e))) (q (q (w 0xc6453587fd0afa 0x1f6c2f887550066 0x305c17383df059a 0xce1f480010382) (w 0xc6600081790fcd 0xbac00c88fd01b1 0x2a8c40243478346 0x8ac12e872b0ede)) (q (w 0x1e9c0e385410526 0x43f383470f0e 0x121a6c5f10eaa 0x9e44878209073e) (w 0x2044301834d0e72 0x1ff438e87f102b2 0xd1c3c3831914d6 0x17c43aa80010fce)))) (q (q (q (w 0x17401983088413 0x1c041f482e70412 0xfac1f983ef0ab6 0x460b83e10fce) (w 0x1a432d40338382 0x1e943f8820900de 0x29ac3fe80b50e3a 0x1d5407c8b410e72)) (q (w 0x2f0c00087e70be2 0xf8453587fd0066 0x70460b83f307d6 0x43f3855b07de) (w 0x2b1a019c70107d2 0x7062be8579097a 0x1e9c2a083a7171d 0x43f3801901b2))) (q (q (w 0x8262f887550f0e 0x8243fe82470a81 0x1e9c3c3801901b2 0x43f385f10eaa) (w 0x424087e68413 0x1d543d3854085cf 0x2d043aa43098be2 0x124c63343198be2)) (q (w 0x71c04586470452 0x40408186570a16 0xc662f887550632 0x2f5c3ed8ab11009) (w 0x32d4019890108da 0x1dbc47d82730f9a 0x23fc14981ed03e2 0x8ac2f88755038e))))) (q (q (q (q (w 0xc6438081850612 0x23c00087e70412 0x124c26983848633 0xc7c0e283478962) (w 0x71c1498b3b0052 0x1d543d3850d0632 0xb9e17383198be2 0xb9c3fe82491229)) (q (w 0x43f383090632 0x20c2f887551682 0xa06140815885cf 0x304c65a430980c6) (w 0xc662f887550106 0xb9c10482dd049e 0xdb659d8292869b 0x1d543d3804b004e))) (q (q (w 0xc643fe43c38be2 0x172c2f3821504f2 0x384173873902b2 0x743ea421583b6) (w 0x240078319820a 0xdb21efc2e70002 0x1d543d38347005e 0x1d43de83df0be2)) (q (w 0x1ce438083c3042a 0x11c43ea421585ce 0x133428c880286db 0x1f9c3de8ba50926) (w 0x31641b680830002 0x1e9c1a682150206 0x108210ac5f10eaa 0x1ff465a8a6b0616)))) (q (q (q (w 0x1ce4000822b04f2 0x20121a6c08305ce 0xe6422687fd17da 0x84c2f4864f08f2) (w 0x305c1b687bd069a 0x316407e87cd0106 0x1ce400087e70f4e 0x8540de81db05ce)) (q (w 0x7d21b6c5f10eaa 0x521e1c00f019a 0x177416083c30632 0xb410480010f4e) (w 0x1c0411280750f7a 0xb9c39c8215037a 0xc661b681db01c2 0xc641a683df0c21))) (q (q (w 0x1c0411280750f7a 0x8540de802d06da 0x1ce42f887550f4e 0x8560ed80e105ce) (w 0xc66004800f0209 0x64c38080fd0dc1 0x1f9c2f88755030a 0xe921a6c2090002)) (q (w 0x1f9c10a850909fa 0xd4a10ac34d0002 0xe6403c87bd059a 0x1f9c1d384790d7e) (w 0x2e6448143538002 0xb8c1b6c2c10412 0x9e41a986530c16 0xd3417387390412)))))) (q (q (q (q (q (w 0x4040818657042a 0x3f400087cd182e 0xd4e2f887550e02 0x232c21d8c470fb5) (w 0xd3410487e706da 0x4040818657042a 0x3f400087cd182e 0x1c041a987fd09fa)) (q (w 0x12dc4ae85f10eaa 0x20c1a987fd09fa 0x2a9454a8804842b 0x13f425b851d0456) (w 0x20c10480010fce 0x8540a987cd0066 0xc6c1d783e686a7 0x1bc30d861506de))) (q (q (w 0xc5405f87da86db 0x7407c838b059a 0x6e40dd82a50dc2 0xe8c1cf836d0cc2) (w 0x56402e806f00d2 0x18dc48b82e505c6 0x1924326860b0b9e 0x1c743d287f10ca6)) (q (w 0x156c10485f10eaa 0xe643de850904f2 0xd3410a81530066 0x1f9c173873901c2) (w 0x30c49740bf8002 0x4ac3ed40c3878a 0xe2c30c846d0b3a 0x1c743d283150636)))) (q (q (q (w 0x744109412b8f7a 0x182c0a482e28637 0x30c09583e70c76 0x56402e806f00d2) (w 0x1c743d287f102aa 0x1ef428482790412 0xb9c39c80e10732 0x2fc1cf83a308f2)) (q (w 0xd3410a81530066 0x1f6a034c0010fce 0x1b8407c82cd08ee 0x19840dc81bb054a) (w 0x1e943f8805d06da 0x156c2f887550e3a 0xe8c07083990f7a 0x8540a98033073e))) (q (q (w 0x172431c80010fce 0xb8c17285cb122e 0x9e403488110c06 0x8241a682e70e72) (w 0x7f42d3844a80df 0x1bc487828103a2 0x204430182e505c6 0x2fc23c83a300d2)) (q (w 0x1f9c38e87a50fe2 0xd3407082090002 0x9e410a81530066 0xd4c3fe82e70e72) (w 0x13f44e240338f9a 0x1d54019810e80d3 0x2952037c0830be2 0x76430340bf88e2))))) (q (q (q (q (w 0x1d540198c8c8187 0xc6c1e3410f8be2 0x82408789028257 0x1c042da87da821f) (w 0x11c423687cd0dc2 0xb9c0008a55003a 0x43c66586031022 0x43f383990f7a)) (q (w 0x1ce403787fd0412 0x1f9c104819105ce 0x4dc57e40018002 0x17e0d2805e80df) (w 0x5a2087c2d11995 0x86c1a341498332 0x32c15f41b9843a 0x99c14a81bb84ce))) (q (q (w 0x766473841c83a3 0x29320e2c1c50209 0x71c25841fd920a 0x8e011877e8413) (w 0x7be233846b03dd 0x8561d583b116bd 0x294a133caa7000d 0x28a13cc83916c2)) (q (w 0xa8a15fc4b709fa 0x5f44a342a39286 0x28e0518a0c859b 0x296c42642e7896e) (w 0x2aac1b2431b8262 0x273c4988764868f 0x11642c48688869b 0x124423384691456)))) (q (q (q (w 0xdb623484ee86a7 0x7be248857303dd 0x1f021b7c4691989 0xb8455082c1040a) (w 0x157443e842a874b 0xb6424887c1118a 0x1a9420082eb0d12 0x1ec4233854b118e)) (q (w 0xdb423584690de6 0x3402085c10b06de 0x42c36943af8a96 0xdbc1b68469075e) (w 0x1244163882a8217 0x32dc54d853f0f82 0xec63c7857d0aee 0xa7c2508c5f0e8d))) (q (q (w 0x11ec20083a50d12 0x180c1d8854b0af2 0x26ac2e388110d2e 0xdb43d8859502fa) (w 0x11ac37987610262 0x1de41b784670f66 0x1b4a085c4690216 0xdbc1b6810b075e)) (q (w 0x5f44d5410b88d2 0x414065893286df 0x322c63182950632 0x1ef40eb84650a5e) (w 0x102c2038a9b0abe 0x1e3c2ca857d0aee 0xdb423584690f62 0x128454440cb8216)))))))) (q (q (q (q (q (q (q (w 0x42c06585630e8e 0x2b5a1d2c4690f62 0x2f621d8c4670802 0x158c3a389ad01aa) (w 0xe941d885790a92 0x42c1b684690f62 0x11a43d8840d0196 0x9a464982588197)) (q (w 0x9661f281548217 0xe9613b826f0a71 0xec616985bb05d1 0x179c1608a09042d) (w 0x56c2e385cb179a 0x49463180d900ea 0xa4c0de829501c2 0x33021e1c44304c2))) (q (q (w 0x1f4416c854f18c2 0x104c0a984730786 0x1cac04143c386f2 0xf1e660847f078b) (w 0xaec2e3865f0ec5 0xc640b88c6f02aa 0x54c23989f705d6 0xf7e14a80e106f2)) (q (w 0x336c1f0c1c701b1 0x1b5417681730456 0x15643e788f50d4a 0x3840de83df04ee) (w 0x54c23982950526 0x1a943e743df86f2 0x9cc3b182eb0bfe 0xf7c12a825d04de)))) (q (q (q (w 0x1f341e387d10886 0x54c23981250786 0x1dea1e1c3790826 0xf7e16983c7831a) (w 0x1a1f2c2ed000d 0x29e21f5c17114f2 0x13fc43d43ed82e2 0x1bd4235899d1752)) (q (w 0x6440bb840d8f8a 0x1b541f6877b07d6 0xfae1f6877b0312 0x119c06583c30f85) (w 0xfc0bc87c5006e 0x36412283e48787 0xf960b8803f0032 0xf943e2846b006d))) (q (q (w 0xfac01f83c30dea 0x1b521e1c171178e 0x6240c88177081a 0xf0e1e1877b000e) (w 0x1aca1f2c97710a9 0xfae1e187c5031e 0xdc01f83df0e65 0x1bd21efc3c30d66)) (q (w 0x1acc1ef846b02ea 0x1acc1e383eb0786 0x158c3a843c38786 0x34c00a43c78f92) (w 0x1d401a43df957e 0x180c4088928806b 0x1b54211829f05ca 0x14242cb801d08da))))) (q (q (q (q (w 0xf0c01a87b1194a 0x17c201ac20f0e92 0xfae3a4803f06d2 0xe6423c88f11841) (w 0x11c421187b10876 0x1f14157801d08de 0xd437a820f10aa 0xb0417186090c9e)) (q (w 0x10d443343ed8786 0x1acc0cf84870e7a 0x1f2c2358793073a 0x11ac3d88a4f140a) (w 0x181434b83ed194a 0x21541e182c105c6 0x2f7a1f6c0350dea 0x1e4c102854708b6))) (q (q (w 0xb442218880881b 0xf1c20689970843 0x11ac5278a050f96 0x1d242f888550786) (w 0xfb41f5813b0846 0x103601a86f5007e 0x18243278c2108f1 0xa7c1cc82e511e2)) (q (w 0x7423886d50f62 0x10343e2843b055e 0xfb41f5813b0846 0xfc10780350dea) (w 0xd63a488550786 0x220c324884108f1 0xfae2488b24855f 0x105c1f6c3ab157d)))) (q (q (q (w 0x1f22206c7b1067a 0xabc20683eb87d6 0x1ec421d8d0d0786 0x215462384710846) (w 0xd406c8c230a16 0xabe3a485f1007e 0xda408e83ed0831 0xfc42a87490be2)) (q (w 0x173c12b82e4881b 0x47420686450c16 0x17c41e1803f06d2 0x95e15786f50e92) (w 0x10640aa80ed0555 0x220c1d1839f024a 0xb8c46586031022 0xf0c3e382570582))) (q (q (w 0xabc37a87490ac2 0x11b45c440ed8f8a 0x36461180ed0f86 0xda2076c7c5006a) (w 0x235212bc2e30582 0xaae1e1847907d2 0xb9412b82850b5d 0x194c12bc60b0b9e)) (q (w 0xfc07687cb0556 0x1d242f888550786 0x3b63e282af0dea 0x3b425b8cb70a21) (w 0x1d242f888550f8a 0x1f0c23687b11a1a 0x308c3e280ed0876 0x1f42076c03501b2)))))) (q (q (q (q (q (w 0xaae26f84e112b6 0x23c412b867f0a26 0x95e2f883c30966 0x14fc4cb843d0b01) (w 0x19642bc88ed0c2a 0xe4424681b71536 0x1f1c15584c5072a 0x142c2b087910f26)) (q (w 0x108c65287b1067a 0x7bc1e3825708ce 0x308c076846b0dea 0x215401a80d90be2) (w 0x1a74336803f0e92 0x316c1368b128557 0xabe55f854b11aa 0x95c15782ab0f95))) (q (q (w 0x11ac37a81ef078e 0x3640768c2308ce 0x21543a485f1006a 0x102c36a42ab807e) (w 0xaaa157c29f0afa 0x95c15782e50c16 0x11ac0f786f5078e 0xd406c8c2301da)) (q (w 0x1d242f888550786 0x10945894035807e 0xda455f88c701a6 0x37a076c2d31846) (w 0x9ec17589b907a6 0x2afc2a58263118e 0x215426082d301da 0x1dec01f87490be2)))) (q (q (q (w 0x17c442a83eb006a 0x5201ac03f0e92 0x98c62d826d1192 0x90c35980810a96) (w 0x142c01a822b0f26 0x1d242f880ed0ef6 0x108a06fc03f10aa 0x1ec437a899703fa)) (q (w 0x2240428ca70772 0x306c11383df002a 0x12345dd84a1078e 0x1e4c55f8263164a) (w 0x90c359808101be 0x1dec61189c70f96 0x21543a485f101da 0x142c01a822b007e))) (q (q (w 0x23c462d86988103 0x9043bd40df84c6 0x2c945dd80df046e 0xd4115808101b2) (w 0x1d2401f88550be2 0x34c21283ba806b 0x15cc15d853d1492 0x11ac5a2403f84c6)) (q (w 0x2a7446140818196 0xe2c1a48b3081a7 0x10244f640df8712 0x7be272889501db) (w 0x12120fec43b0835 0x16cc310424392da 0xe0a12bc2170432 0xcba155c46d0a12))))) (q (q (q (q (w 0x7f2157c2cb0922 0x12440a641fd824e 0xb962038c028577 0x2a22197c1770d25) (w 0x110c3fd4349838e 0xe0e14e870486d3 0x156c1c4c1770f11 0xe43bf438b8786)) (q (w 0x84e11b82128073 0x32b21efc88b0e59 0x1e721f5c72d0246 0x102617982f7098a) (w 0x3c09e89b91351 0x10362af887a827b 0xe220cc9190fb1 0x1ec36c86f902fa))) (q (q (w 0x1ee1af83848073 0x157c000435f8622 0x10ae2ba87e4884b 0x1f4421ec2d11101) (w 0xf0c47887c90ef6 0x7b60f688fe8897 0x12063c28a2105c5 0x121640082370f15)) (q (w 0x14a2254c01d0209 0x23bc66444ad8802 0xafc54244b5927a 0x31cc0f980cd002a) (w 0xec42ca891105a6 0x224400c890883e7 0x28ec14a88c9019a 0xec61d882d304ba)))) (q (q (q (w 0x58461682450229 0x252208accc10532 0x5425ec97d011e 0x97c6168245022a) (w 0xb6446d82730a66 0x71c2ca89070526 0x10ac1cc8c10822b 0x76c19b80ea8987)) (q (w 0x13362ca84d709aa 0x12fa269cc6511ad 0x5c4be82610926 0xbaa26ac1c718c6) (w 0xdcc2f744d791fa 0x11cc26d84f90622 0x874047804d0926 0x13540248115097e))) (q (q (w 0x210c0888015002e 0x97c5a0816109a6 0x16544838541048e 0x1366318261038e) (w 0x71401781b91291 0x91c12f84d3020a 0x5840268c6304c2 0x241c2a082451682)) (q (w 0x13626b81c70b2a 0x446026856901b1 0x6466b8cb50be9 0x1c1a08ac04d01b2) (w 0x220c408812504b2 0x5845fe88f882c3 0x180c30286970b0e 0x19a0dcc443084a))))))) (q (q (q (q (q (q (w 0x27846448269009e 0xb4409681b880cf 0x58434b87030dda 0x110c2ad86030c0a) (w 0x93403486fe825b 0xb8c11588a50de2 0x1c6c12687088373 0x32d434085d30e1e)) (q (w 0xf4424d853f0a8a 0x53c4af85870416 0x5842de869502a2 0x157c2b181b9024a) (w 0xb8c0ea84430ab6 0x282a0dcc9bd05a2 0x53c4af822d07a2 0x15042de869501b2))) (q (q (w 0x1c7c3d5812502c2 0x6e438187570fe6 0x110c2ad855f0ac6 0xb4417181d50456) (w 0x3ac3ad41b9937a 0x12440ed833713b6 0x1e12075c8df14e6 0x3ac3c184e1196a)) (q (w 0x161c2c284df0a7e 0x1d6a075c7890886 0x3ac16082cb00ce 0x1d0437681610d2a) (w 0x10942b1812d0372 0x55a075c4130ab6 0x30a096c131036a 0x19a2061c5130652)))) (q (q (q (w 0x58613489ad01aa 0x15e20dcc4a10421 0x102c2be41c58a5e 0x1fe428c87f48417) (w 0x914176421d91be 0x97e15f87a284b3 0x15043a988b10a39 0x150212fc50b04be)) (q (w 0x36412f87570f56 0x8f6115823d045a 0x202212fc0690ea5 0xca61768b270342) (w 0x6741e8c8fb05d5 0xf7e1ef89ce897f 0x15b436183090e09 0x1bac65e829089a7))) (q (q (w 0x3841ef42918d52 0x1356149829904aa 0x32ca26dc5530a65 0x13fe10b85e90b56) (w 0x1ef21bac37505d5 0x15742ac85c7179a 0x69c16084430f7e 0x9dc3e081710d4a)) (q (w 0x30b417682e904de 0x119c3d981310f62 0x11a423586f30ec2 0xba601b8115006e) (w 0x454660847d0cf5 0x1ef41538bcc8a23 0x1f0446682cb0886 0x1ee444488e70a22))))) (q (q (q (q (w 0x5d46598cbf0b8e 0x92c06c86b116e2 0x4c4174822b048e 0x119c37987610f66) (w 0xdc08a846b08d2 0x228c12a8214854f 0x1f4c48d817307be 0x17d210ac7eb01d2)) (q (w 0xb645a585911922 0x11b437c87c5042a 0x1ed436c8cd708e2 0x36400e80190ece) (w 0xdc15380cb009a 0x318a153c3b1042b 0x32c01b42e984ba 0x236c63942a7854e))) (q (q (w 0xa540f982d3144e 0x2fb464c825d191e 0xec20f9c2a7042a 0x7cc10a803706da) (w 0x180417e89ac83e7 0x3360668215802a 0x6ec06784d11359 0x17120ddc999001e)) (q (w 0x322c06642a784d2 0x3364cc82a70d3e 0x14e2049c09302dd 0x23da153c54d076e) (w 0x5d4355436d89e2 0x4d2268c93f0dda 0x3fc1d9413588de 0x13c62a385348767)))) (q (q (q (w 0xe32294c3110cf9 0x11b440e438d8a1a 0x24e23880928a1b 0x20d2297c46d1079) (w 0x110c467453388da 0x12a623484a88a6b 0x70229dc4fb0bf1 0x5dc08c41c185fa)) (q (w 0xdb6004836c8233 0x13fa194c22b0651 0x11c45ab44ff8236 0x11c42544087810e) (w 0x14f615f88628953 0x18c11a881902ad 0x15162848b108a83 0x20b22a4c2350611))) (q (q (w 0x44401b413f827e 0x44423380368223 0x4440d088bc8a9b 0x15760b88b2e8aa3) (w 0x124415789ad1175 0x1c1c1d583db0106 0x1a3c2218125149a 0x171c44488e70d2e)) (q (w 0xf242b880650aba 0x15440d4854d03e6 0x10fc30a42af8222 0x80458343db8882) (w 0x14445134201898a 0xe5c1ed44c58f96 0x1ffa1cbc12506ca 0x7cc360839d0a22)))))) (q (q (q (q (q (w 0xdc15781110352 0x57c3f68c6287b7 0x11f415781a90a1e 0x131223ec111006e) (w 0xabc1ed847d0ab6 0x11f607486d687b7 0x199c0db820118d5 0xe5c2e386590ce2)) (q (w 0x1f1c3e4855d067a 0x156c3c887c30d66 0x6a40b8854d03e6 0x444157857f0aa2) (w 0x806287852107b6 0x171c52583e303b1 0x494597833d03b3 0xabe3ee87cf0ff2))) (q (q (w 0x6a41cbc45d0161 0x131616c888688bb 0xf6c157820108b9 0x15340b881110aa2) (w 0x15c2100c08303e6 0x15440f9820100ca 0x362100c1110352 0xde42358b7109ae)) (q (w 0x804088803703e6 0x17412288e4855f 0xabe15780370b2a 0xabc06c80751179) (w 0x44401b846b03e6 0xf6e1008a78855f 0x6f414884ff1179 0xabc17683d10456)))) (q (q (q (w 0x11ac08d82010c4e 0x46e1ed8111006e 0xa46169820105d5 0x48c0ad411b8236) (w 0x17a42d588bd1176 0x15c0de80e1042e 0xbb41158bc707a2 0xdc235811b13ee)) (q (w 0x189c1ed82af0222 0x7cc1cb80578402 0xf4208dc20104b2 0xabc10082ed0e6e) (w 0xabe2aa887682b7 0x161c34e85eb02b5 0xabc24884cd09be 0x48c1658443116e))) (q (q (w 0x7cc45e83c91176 0x15fc02b811108d6 0xa4408d80d90a9a 0x330434740578106) (w 0xde01b80570402 0x26202bcb3f03e5 0x1cac1308ab30a16 0xa6414981f306f2)) (q (w 0x315402c4099806e 0x20437a879302d6 0x23d402e8075084a 0x109c06c833103e6) (w 0xf4425089df038e 0xbac13b857918b6 0xd6426c4081806e 0x1f0c23585e300b2))))) (q (q (q (q (w 0x13841a0849f0f92 0x1f443c987630ad6 0xcc21284df0daa 0x1a5c2d586770a26) (w 0x17a4414888911ce 0x23d404082170bca 0x36425089df0946 0x71c137829501c2)) (q (w 0xf440de8c5b0966 0x2f1c176822b05d6 0x12844ef86fb006e 0xdc17583d118b6) (w 0x109406a88e88067 0x17cc14a87cb020a 0x36439682b504aa 0x171c0e581c71112))) (q (q (w 0x1bfc5c082cb09aa 0x7cc3b687231002 0x6840b8803711ea 0x2060f9839d0066) (w 0x1acc18c82bb0849 0x76c14a8a0508ce 0x1cb415a825704aa 0x171c2e588890bce)) (q (w 0x71c06c8b711966 0x48c16584d5037a 0x20435486c31882 0x23d423a81f306f2) (w 0x6a40d08171006e 0x2a1466a40818066 0x20450285030d4a 0x31ca019c033006e)))) (q (q (q (w 0x2040198c99038e 0x33040d482508067 0x1a9450240818066 0x71c66085530132) (w 0x30b401980370102 0x307404c40338066 0x20601981c7009a 0x172c48b8abb15a5)) (q (w 0x5c40ce84c71216 0x330416c815f0976 0x7cc01b8553154a 0x643b3879b0fca) (w 0x206019808101b2 0x20404cc0330761 0x1be403a83ea8103 0x2d7412a876701c2))) (q (q (w 0x7cc1498c990532 0x36400c87eb0f36 0x235a088c0810066 0xcc06c801904d6) (w 0x56e2f6872c8237 0x148412088890ece 0x8ac11782330b8e 0x5cc66d815911ae)) (q (w 0x40436c86f900ea 0x46c14a80e101f2 0x6f40e58891016a 0x1f943f087eb0222) (w 0x7cc13e80d90032 0x308a088c0810066 0x1360198111009a 0xcc5e8804703e5))))))))) (q (q (q (q (q (q (q (q (w 0x3102023c1f306f2 0x12fc12a80e107be 0x27c149829907a2 0x32641e881710ece) (w 0x44402b87e48223 0x20406c80190fd6 0x12f45e740578066 0x5c55984b10926)) (q (w 0x17ec285824504c2 0xde4149829900ae 0x134019803703e6 0x5c40ce8710802f) (w 0x9dc62e82eb01c2 0x6f401b81f30aee 0x5c0e380d90032 0x277c46b40578066))) (q (q (w 0x5c0e380d90032 0x15c25080370066 0xa5202bc017008e 0x222439682550632) (w 0x68c03a8cb30b8e 0xca417686f902e2 0x1f940f980570456 0x13402387670fd6)) (q (w 0x5c0e380d90032 0x5e04c80330102 0x6600b8115144d 0x29ac06b8ab3189d) (w 0xde414a84b709fa 0xce00b803703e6 0xdc00b801912ae 0xcc15f84ea8033)))) (q (q (q (w 0x5c00c8037096e 0x5e00b803712ae 0x6616388f3109d 0x1dca019c4f91819) (w 0x1c143fd87df092a 0xaa43b840378f82 0xcf418d40478d96 0x1c143ef87730ff6)) (q (w 0x303c3ef404d8f82 0x2064a8878880af 0x266204cccd90df1 0x1d43dd411181c2) (w 0x153c40341158dfe 0x9b40a1411b8a96 0x1dca0a1c26305a6 0xd320afc2c505a2))) (q (q (w 0x310c51f41f38b9e 0x21e2388463010e 0x1e00380170069 0x206c3bf818d0d6d) (w 0x8be2a58bfe8403 0x20ca06dc0db08f1 0x7dc6444233864e 0x3b44b741f78d3e)) (q (w 0x11a44108a3f09ca 0x5741f686ea8483 0xcf427082d114c6 0x25b444a86f70e0a) (w 0x5c37684350de2 0x1b120aecc9f05ca 0x3640b8893f0482 0x1bdc382829d01d6))))) (q (q (q (q (w 0x334172896d112a 0x1bb40ae86f30196 0x229445e8bfd002e 0x57637f86f10dea) (w 0x21aa120c63f0b69 0xdac15c425188d6 0x95e16b82630242 0x9be3c38bc50add)) (q (w 0x215213bc425000d 0x48c2d84291802e 0xabe23d83c4853b 0x14e41dd80c904f5) (w 0x98442a40c98a9e 0x119c090873b0192 0x35442a40c988b2 0x3241d288c30776))) (q (q (w 0xd4c22c846708f6 0x326157854f0862 0x17b451d80b50029 0xffc0fd831904aa) (w 0xb1434385fd05c6 0x11c3f987ab0fba 0x171c44485ab0546 0x1c4d588110c06)) (q (w 0xa9414f86c5053a 0x1fc42f640478552 0x41454c80b510e2 0xc6412a8a3b0526) (w 0x17f417183ff03f6 0x22242d582c50d0e 0x26ac40886030b8e 0x128447d4121800e)))) (q (q (q (w 0x1dbc1028cb712c2 0x7ee25680c908ce 0xa7c362829d0242 0x11ac2338047054a) (w 0x8ac01085988243 0x25dc171851706ee 0x230c65b82c508fe 0x1d5439f8745142e)) (q (w 0x1b1406484690b2a 0x86408860308d6 0xb1446184ab0bf9 0x840fd81210fb6) (w 0x26ac2d5829f008e 0x1b14233829d000e 0xcbc3b8402188d6 0xb0448182050ab6))) (q (q (w 0x180c064802105c2 0xa7400389ab1022 0x157c23586c508ce 0x157c0034021800e) (w 0x15cc0dc88fa808f 0x22843c48121840a 0x8402387870ab6 0x1b22010c0070192)) (q (w 0x156c2b186e30242 0x3240108425000e 0xb143bc4021800e 0x9ee0f287b883f7) (w 0x9da14fc40b14d5 0x4b43fc42a18542 0x22ec2ad85630712 0x2152151c0070792)))))) (q (q (q (q (q (w 0xe941dd8d010bc2 0x14a423380210a9e 0x1eaa150c2a104ee 0xa8444342af8ab6) (w 0xa8a150c2770192 0x318c42a42a396e2 0x70402f82a301b2 0x153c21885390806)) (q (w 0x11a427684f30fda 0x8423584670192 0x254c15082770a42 0x48445e40218192) (w 0x324010849f114a 0x109406484c508d6 0x3245534021800e 0x48604180c98042))) (q (q (w 0x820e0c2af0f25 0x32442a427785ae 0x11ac090827700ce 0x2814010c02108ce) (w 0x109464c800680cf 0xb8411984788193 0x16fc301864905c6 0x48616285c71022)) (q (w 0x1fa2119c0e11681 0x64437186c103de 0x9de3d58189031a 0xb8c0ff80b9146d) (w 0x182c0a8814f05c2 0x5c28d40b98b86 0x80468086a082a3 0x1ae413e80b90312)))) (q (q (q (w 0xb7c28c40b98d56 0x15c405c86a704fe 0x1a342c2853f0a4e 0x1af430585ad0d2a) (w 0x223426f86451106 0x14d40938a6317de 0x1aac1688443067a 0xa1c3a640b982a2)) (q (w 0x179c00b872d042e 0x171c2e5877f1112 0x8e40318cb30232 0x18743f587e50df2) (w 0x2e144004151813e 0x32cc40883a70c92 0x18740a8894b00c6 0xc9c1bd41ff813e))) (q (q (w 0x7743d083cb0742 0xad41d38af90b0a 0x48c165844d1242 0x32cc2e386971112) (w 0x7fc4a5858b00c6 0x27e04f861d02a2 0xd82068c49101a1 0x54642a88bb0246)) (q (w 0x201a0eec36f0b99 0x7fe26f89b50b06 0x14fc0ff81db0439 0x1c412a84910a6e) (w 0x222415a82b303ca 0x8c411681dd0b8e 0xb8c1708ccb0456 0x48c0a886030d2a))))) (q (q (q (q (w 0x5c3c4827d0106 0x22ec06c87cf10aa 0x1b640c886cc82a3 0x7fe2ac878883bb) (w 0x25b210ec503174d 0x25dc1ec427f81da 0x34e2a380d31186 0xa1e587832b0625)) (q (w 0x1072150c5090dcd 0x142420a42a38262 0xaee013892a8573 0x1c0a15fc1cb1931) (w 0xf720bec6e302fa 0x98414b42d988da 0xb7e48e80270396 0x16dc014835f081d))) (q (q (w 0xa8425d82df08d2 0x72c10e80090e52 0x7141494029863e 0x109401482b90396) (w 0x2862014c2bf000e 0x142456541c58a0a 0x5c65289128397 0x119c07682428543)) (q (w 0x7be01081ee81db 0x121a121c92d1541 0x1c402042b98042 0xd2020c7710ff2) (w 0xc6e13e82df8ac6 0x60218fc87f1541 0xa141214181858e 0xb1c0c0881f0512)))) (q (q (q (w 0x2e605c86b48487 0x33e2104c50b0411 0x66c5214289833e 0xcae13086688653) (w 0x24407d81eb02cd 0x3444a0814482cf 0x22c5ae40d18922 0xc6c3ab88ff043e)) (q (w 0x1d5a045c7030f56 0x76c045831b0442 0x119c00e408b80e2 0x87e4b68486828b) (w 0x234a110c46710ea 0x3194392432f802e 0x2b22197c017065e 0x140c10641b5836a))) (q (q (w 0x27e412d8856841b 0xd0612a8c628663 0xd4e2488a771645 0x77210ec21d0001) (w 0x4a400042dd85ba 0x1a9c03287468253 0xd8600b845686bf 0xd845f682d509e9)) (q (w 0x9e216ac01710aa 0x32e213cc4530042 0x21b0c0350ac6 0x842cb411b8236) (w 0x8e40bd830886d7 0x60e010818282f7 0x211cca2b0001 0x116c13c436f90e2))))))) (q (q (q (q (q (q (w 0x156c1d7838884f3 0x1b1437682ad000e 0xdde18b80011226 0x22f2076c40b01d9) (w 0x5dc0b8815d0d8e 0x23521bdc9130d8a 0xe2648986c50816 0xe241c5c38b1179)) (q (w 0x5842508c988713 0xe2c07688a10416 0xdec3bb83770eb6 0x1b1426881710712) (w 0x3ac3c540ed9226 0x1dec23380210efa 0x8e011832e8417 0x3b4105832f9142))) (q (q (w 0x1ecc07587b08417 0x247c359437b8f82 0x1d403287cb01b2 0x1f241b2888d00ba) (w 0x3ac1688443006a 0x319406c4065824a 0x764597436580ea 0x265c02b87d106ca)) (q (w 0x119c2ca812500ca 0x1a420c40658042 0xb44171824d0456 0x16e40888158824b) (w 0xd9409286031022 0x108c3cb83c90fbe 0x841bd820b00ca 0x196076846908ce)))) (q (q (q (w 0x1bd437b80eb0e09 0x119c07680650223 0x3b408840658042 0x55a088c02108ce) (w 0x3ac3ec412586ca 0x1a40a841d9890a 0x17ec06c8ccb03b2 0x204430182e30456)) (q (w 0x3b41bd855b024a 0x82c0af800708d2 0x12440b0829d0042 0x446088846700ca) (w 0x284460685151725 0xc3c18881f1128a 0x9cc1328689002a 0x83425284910b2a))) (q (q (w 0x16541388032824b 0x124401f40338922 0x265c075842282a3 0x119c0108111006a) (w 0x64c197411181da 0x21410041d983ba 0x16546238b131796 0x2afc463876902e2)) (q (w 0x9c60b88bc708ea 0xdee0b882591975 0x9c41bd818b03b9 0x740ec427188ea) (w 0xb4c34c437b88ea 0x98e131827106f6 0x265c1b085350e7d 0x5fc2b183c70846))))) (q (q (q (q (w 0x5c1cd8471188e 0x98c06c83c30b2a 0x740ec8475003a 0x91456e417f88ea) (w 0x5c400b82ed048e 0x1a20ecc3c30ac6 0x91e1cc87530492 0x255435384710e8e)) (q (w 0xcbc0ca83c30ac6 0x319423a817f03b2 0xddc3ad417f82fe 0x92644d875a83b3) (w 0x98e00381610069 0x9c609882c70565 0x21b0c2c70569 0x1244117437791be))) (q (q (w 0x9861308000845f 0x2132c2650001 0x153c000437b8a96 0xe2e24880008713) (w 0x124a1cbc85d0001 0x14b4000439b8a42 0xe9e2a380008743 0xefa1d7c3b70001)) (q (w 0xee400043b18a42 0x9a61348000876f 0x2135c26b0001 0x277400043b9935a) (w 0xf1650b8000877f 0x21e5ca230001 0x27f400043d18a52 0xf6e532800087b3)))) (q (q (q (w 0x21eec8270001 0x266c00043df8bbe 0xfb6524800087d7 0x21ffc4550001) (w 0x1a24000441594e6 0x109646380008833 0x2213cb0d0001 0x2cc0004025804a)) (q (w 0x9b613680008167 0x222ac8dd0001 0x10b4000445788ca 0x11665448000885b) (w 0x222ecbc50001 0x33a4000446599ce 0x11fe65b800088f7 0x2242cabf0001))) (q (q (w 0x12e40004487956e 0x81610280008923 0x2249c8c30001 0x277c000449f907e) (w 0x129633480008947 0x2255cc010001 0x148404142fb85f6 0x51e29081468107)) (q (w 0x2256c5210a65 0x1a7c00044b9908e 0x12fe2988000897b 0x2262c9330001) (w 0x258400044c79322 0x13462788000899b 0x2218c4310001 0x42c000403f807e)))))) (q (q (q (q (q (w 0xd261a480008217 0x2108c2110001 0xe9400044d593c2 0x3360668000874b) (w 0x206bc0d70001 0x85400041b98372 0x135e4cc8000842b 0x20ddc1bb0001)) (q (w 0x148406442a7854e 0x5760ae80008193 0x212bc2570001 0x50c00041f783ee) (w 0x6600c80008287 0x2069c0d30001 0xa1c000432b8656 0x3460688000850f))) (q (q (w 0x20b0c1610001 0x83400044d998ca 0xd4e1a98000841b 0x2275c8d50001) (w 0x82c00040ed81da 0xd961b280008417 0x2032c0650001 0xcc0004125824a)) (q (w 0x5460a880008067 0x2088c1110001 0x98c000417f82fe 0x6117800084c7) (w 0x1db2117c27f09c9 0x40414c427f9246 0x1644279885a89e3 0x2b9c45844f38b26)))) (q (q (q (w 0x14d43bc44f58e8e 0x2a43f444f98f06 0xb760c982dc8153 0x229a12fc22b04bd) (w 0x2ea427fc5d90506 0x1ba415886c90d4e 0x7be0f786a68563 0x1ba2282c55f0069)) (q (w 0x2152285cb2702f2 0x61c3a086a70306 0x1b240c5874d0312 0x7bc3a6450f8e8a) (w 0x6363a28191031a 0x143c0c684610e81 0x7be1a5874c831b 0x122a230c1711481))) (q (q (w 0x1ba40b986c9117e 0x72230c17108c2 0x294593448b84b2 0x229c0a4816d018e) (w 0x5c42458ba901ee 0x63c353818b0d92 0x2963a681790dd2 0x2154089855f0849)) (q (w 0x16c0b680ad006a 0x1ba424580a500f2 0x1b240c786a702f2 0x5c4230874d0316) (w 0x49c502889280b7 0x1c8417582d30e7e 0x1d2c0c6824b048a 0x142c0b88ba909fe))))) (q (q (q (q (w 0x1d64272874d089a 0x11ac24540a5831a 0x7ba052c171014a 0x29605286c90316) (w 0x1b243a6840304a1 0x2943538187031e 0x1a9a052c05b0e8a 0x5d4364874d00be)) (q (w 0x294374817302f2 0xac202dc74500b6 0x62c0c781790826 0x6340b8874d08be) (w 0x8e444940a580b6 0x2f1c390873f024e 0x10d43a2824b048a 0x21c282874b06e6))) (q (q (w 0x5c40c6805b08a2 0x16e0b882ed014a 0x1d1402d82b710a9 0x16e052846b02e2) (w 0x1b2423588bf0911 0x16c3538187010f 0x215202dc171014a 0x22fc01a855f084a)) (q (w 0x1ba40b986c9015b 0x21a02dc0a500b6 0x5c40bb86e90312 0x16c3a081910e9a) (w 0x1e403f88a680b7 0x2962058424810f 0x1e22063c0211845 0x6443b340f784ee)))) (q (q (q (w 0x62436841138eb6 0x29b453441498eee 0x5ce093877c82db 0x1e6a0bac1270fb9) (w 0x3600680110caa 0xf0a0bcc55f0785 0x62c3bf418d8ac6 0x223a0c5c1dd0312)) (q (w 0x83c11b880d1752 0x332c11b85a8831f 0x1d141178ae083bb 0xffc0b6831283df) (w 0x5b61c58a7709da 0x1d141a98a6b10a9 0x8e61cc875306f2 0x1d62122c4530cf5))) (q (q (w 0x8fc444824502b6 0x28e408c85c70476 0x69c353835f0e82 0x16c3a78221045e) (w 0x54c07383790e8a 0x48c233803501de 0x7bc3a940ef8e7e 0x8e43a6846701de)) (q (w 0x14f2077c15301ce 0x5c282411989fa 0x69e2af86d482b7 0x545d281f10735) (w 0x157c05b41ef920e 0x130a05bc46b08e2 0x1f420f8c3e914d6 0x88621a843904ce)))))))) (q (q (q (q (q (q (w 0x3234147806f16a9 0x1be00385050192 0x1a64653844b18b5 0x1bc14781630442) (w 0x14140ad80c9191a 0x1f1423787c3041e 0x157c041800708d6 0x315c00481ee80df)) (q (w 0x8a4238890709e2 0x2142ca8505038e 0x1bc06c40b7816e 0xe74357406f816e) (w 0x58e0cb8bbc816f 0x65e173853d153d 0x7be0af82cb0f15 0x328437581e50ac9))) (q (q (w 0x65411a8c9d019a 0x17400b86ed0d46 0x9c04a84a901b2 0x12b41d84095819e) (w 0xa445e4195819a 0x22f2014c0cf020a 0x2c4c1dd83d70af2 0xeca110c0cf08da)) (q (w 0x19fa114c2211202 0xb1c11b851316b6 0x1c1437f84b309c2 0x22f424983db0af6) (w 0x5c37680d903ca 0xec41eb82291942 0x6543758b130776 0x8a606782210766)))) (q (q (q (w 0x2c4211ac50906d9 0x1be41aa8509012a 0x25601483b30452 0xebc04a807d01bd) (w 0x88428482fd0452 0x25664e80290766 0xa7c61c815d0905 0x3fc64e88bd012a)) (q (w 0xa606782210052 0x25640f813114b5 0xc4403dc21d00f5 0xaea06fc3bb0762) (w 0xb6406f40ff88da 0x14242588601004e 0xe1206fca99019e 0x11a418c801d011e))) (q (q (w 0x14c47f422181be 0x11a400e808f0442 0x2404029c0df0632 0x79440a422181be) (w 0x10743be87d70eca 0xa742e3888911ce 0xd5c11080d9069a 0x5c1d580e1066e)) (q (w 0x14c0ca80290542 0x1df2110c0cf01be 0x18c0f28549036a 0xe3411a406381b2) (w 0x37c0298221036b 0xd5423681b480a7 0x1522029c0df00a6 0x15c43c482fb00e2))))) (q (q (q (q (w 0x1d6a06fc0070ab6 0x120408786ab013e 0xc7412d896d09a6 0x37c24982fb1316) (w 0x18e430183e707d2 0x56406c85c91022 0x17403e808f0096 0xc5400b83ab05fa)) (q (w 0xd542a2800706aa 0x1424297404b8542 0x654003855f0096 0x33c01480e108da) (w 0x24dc00e404b80a6 0xd3406684c7194a 0x7204fc155023a 0x17c06680df83da))) (q (q (w 0x329406f405f800e 0x2a445d40df819a 0x2a623485790fba 0x1f7445d8a610129) (w 0x1f41eb83ab0af2 0x6d63c088ba832b 0x2a42bc80810329 0x37c28483d7002e)) (q (w 0xeac58983230ab6 0xeec188807d00be 0x2a617e8bab0762 0x173c04f85790101) (w 0xf5c00b80a90c8a 0x17c58983230ab6 0xec41dd831100fa 0x28c202fc2fd1756)))) (q (q (q (w 0xd12040cbab1626 0x1fcc04a806307de 0xf242b885f5113e 0x18e41f383390ab6) (w 0x14042e385c911ce 0xde426c800701b2 0xf418a827d0756 0xf600b85d50782)) (q (w 0x18e066838101bd 0x20403185790079 0xeec1d883d700be 0xa4070804b1626) (w 0x14c067802f020a 0xa417e80148053 0xa60678053005e 0xa406780ff0211))) (q (q (w 0x7bc0af875a807b 0xf6284803c8097 0xbc016800900f5 0xec40148109004e) (w 0x33c01e83bb0622 0xa623888b2804f 0x1b3c36d84c90d99 0xfcc2c6859f035a)) (q (w 0x2fc013402d8856 0xbe00b8a70804f 0x11741b9879b01a5 0x158c3c8403d840a) (w 0xbd417982a280a7 0x18e1cc879880bf 0x128c03dc55b0f51 0x1e4402987430716)))))) (q (q (q (q (q (w 0x1e8449388588103 0x25b422987ad150e 0xbdc17782f3086a 0x14c3a180170eea) (w 0x3343a140958f3a 0xf143d6409f80a6 0x1433284df09c2 0x132c33685eb0426)) (q (w 0x8dc04f875d03ca 0xc0418182f705e6 0x1d0c00b8775060a 0x1ea43ce872700a6) (w 0x2a406b87a08153 0x20404a855b0f52 0x119c611879108ce 0x256394878c8103))) (q (q (w 0x1e8404a808100c5 0x252054ca8f012b 0x3a425a4095949e 0xbc439381450d9e) (w 0x1364236878d05e6 0x1bbc0c28791012a 0x1d0c00b87750152 0x206040879900a6)) (q (w 0x2563d4855b0f21 0x252054c2610529 0x12dc23f409581ae 0x33e2138418817f) (w 0x34e04a80630f41 0x2040b084a708b1 0x1bba06fc0530e86 0xdfc3cc83651172)))) (q (q (q (w 0x270c335862d0732 0xbcc178838b0f3a 0x1e84029874305ee 0xdac06940ff812a) (w 0x58406f80ff0f5a 0x34e04080530e86 0x9a41b780270529 0x34c02987430f1a)) (q (w 0x37c07587ac81bf 0x11c43cc86ef030a 0x27c069878d0196 0x1e5400b87750f22) (w 0x14c3a180950102 0x128a03dc79100f6 0x13643a1409f8716 0x1a4437740d380a6))) (q (q (w 0x132c335864300be 0x1d7417b82f303ca 0x1424040879500f6 0x37c04f879c81bf) (w 0x156c3d480d30e4e 0x1e3402987430f22 0x137c22e87ac81a7 0xbcc3ce84091386)) (q (w 0x37e04a87a105ee 0x23fc3d681db06c1 0x4c400b8775018e 0xe643cc86450b5a) (w 0x332439380950f42 0x1e5402f86410c56 0x34c03d875d0102 0x14c3a182f305e2))))) (q (q (q (q (w 0x1e8403180d280bf 0x49c3ca4063812a 0x31e03d875d0102 0x281439e82db01bd) (w 0xe743d486ad033e 0x1074320894f0ab6 0x18c2358791018e 0xbbc179805f0dde)) (q (w 0x14c3a1801705ea 0x34c040879500f6 0x1072029c0950f42 0x18a447382f5024e) (w 0x34c029805d06fe 0x2043ca82f305e2 0x1e42029c07b0eba 0x182029c0530abe))) (q (q (w 0x544503405f858a 0x9cc20c831106b6 0x140c2748597094a 0x2c10e81c90716) (w 0x30740e640618012 0x18e03085030716 0xefc25284bf0249 0xca03dc4650716)) (q (w 0x99400083ed180a 0x1ec007814d0436 0x18c234802108ca 0xf741c58503039a) (w 0x592019c061043a 0x584503814d099e 0x184007832a80c3 0x71c1c5850308d2)))) (w 0xce502821d0066 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16712032370),(1,34458075451054093767082023),(2,36271648783038509220282407),(3,1523798),(6,8265019652512937033761),(11,1581239),(12,309519467786282299260091490318),(13,9298240005718076661856),(14,123160269013145),(15,106697038655912803757285450),(16,16980386015),(17,1008928924963889216),(18,9187577556224219463794),(19,14161666199),(20,932347937941610635),(21,130857051480199),(22,2810220604971565228643628343033351068277137440),(23,15033966688),(25,1058469622121545842),(26,1491030),(27,343043510197258061073494111458073199894560),(28,1008911880251703329),(29,70425832635282603967086726),(30,9335174020762168082528),(31,124259780747378),(32,41210814413745933865844880046157168666),(33,16644571200),(35,1523827),(37,138551351525437),(38,41875428490876228158385511650449162254),(40,16712081457),(41,67),(42,37782879876059934501363726),(43,9298212975317508284491),(44,8191228167670803456138),(45,12214255649),(47,1414166021082071071),(50,8634089659020661211250),(51,16980467937),(52,16712081584),(55,14966579315),(56,9150639005139001606187),(59,940910601039015841510602686524),(65,2031731),(67,6715330995445109481526),(69,9150639005135377096734),(73,932332544376094855),(76,8265069173412978876431),(78,136353267449969),(79,136904969740402),(80,2398346975798534291481),(81,1071984269831291080),(82,136904298406002),(83,15200680102428179562528),(84,12282151026),(85,616559730283776518244101374091),(86,15100985497),(87,139104932995277),(88,16644964464),(89,9298240006266491060338),(91,107212048310351),(92,65891770394299300967833616),(94,136355549462640),(95,139104932995186),(97,911160140858078901958414270498),(98,36272091640008665855344691),(100,12282282099),(101,131956496654414),(102,122058341539954),(103,1099002568523849842),(104,8781708644857429581938),(106,14161469587),(107,16712081522),(108,1425454),(109,8276094665860160089353458796740640),(115,100066162573335),(117,7084261361771176714272),(118,105563720400929),(119,4766908530817115286564888622915607),(120,29319845736439718850330655),(121,10588994084000791658528),(123,9335169516063297568801),(131,68009198616277896521695366),(133,8043622689883399733362),(135,11806479219254303776800),(136,1013432524591054962),(137,1008911882129981473),(138,8855364983772758269967),(139,5903647236803349577862),(140,1121528813534781646),(141,134698496884850),(143,8855491110951476633678),(144,47688082829932397457944366957449183258),(148,1032479775902164654429017956383),(149,6125535305539846938154099674529826),(150,2312459641489936854962547059843086),(154,986388934446801043),(158,70730351788226114403811475),(159,986391134678147211),(161,9002992998804450689138),(163,136353267212366),(164,107215269855265),(168,129207583072370),(173,1581171),(174,8855450586803382140958),(176,1017933375104016498),(177,8855446074957619257497),(179,65893320146010616366309511),(182,76473450493254741932916850),(185,981890276178485275),(186,1117012562408857627),(188,942113),(189,34153888587224431340994577),(190,9150296712871999447073),(191,76171514168235261365592097),(192,86745039536134485736423450),(193,9335174021312327196817),(197,123158188458017),(198,450593),(199,4503170349046203111111335348674607),(203,1121528814340161742),(211,10201489432),(218,777501306705948911337808035866),(219,23757471843),(220,136904432738418),(221,1076463127560872050),(223,1134986279256989775),(224,2031811),(225,1324087979945549830),(226,1062978719575564427),(229,122059683872969),(231,16107069552),(232,102816619511955),(235,113261912186958),(236,864793393640243233),(238,34156139369243294849949728),(241,11585037196439035723823),(243,264949393987743655112111964166),(244,130872971697813208642609166),(245,119859250946183),(248,9187487468283786698841),(249,15975862254807967588374),(251,8633923006042635354226),(252,123709554942097),(253,927847081589579835),(254,1558298803491651643),(255,136352327688256),(256,123158188392481),(257,747786512751789650465547075598),(258,1139547609687883890),(260,124258102993071),(261,1004408280624021568),(262,1058459173270896754),(264,16712007794),(265,11142342363015744405542),(266,6899906522572792053874),(271,8302034752696521080992),(273,1139543211842838704),(274,14206428078128464511811598),(279,8302034752696118091921),(281,12282355735),(286,540467693036642349),(288,1562799104315351065),(289,309512515282083773737479692314),(291,75262347674063152295305270),(292,623994323983066660777061990464),(294,96721223730091791860858912),(299,9335151511562138116210),(300,106114617442449),(301,1080969473349263407),(303,1121496370290016305),(304,12282388594),(305,124259444605014),(308,102816619585650),(309,100617327632498),(310,1098981675721973874),(311,76473265818622576407797824),(312,94905288935630121780789279),(316,9335124486666309050575),(317,8634004010904221769771),(319,1080969476168351805),(320,14508844018487257410486286),(321,986376289995858059),(323,1058465223135477874),(324,8302034728504513478801),(325,708163969013848118374596984864),(326,136349643104280),(328,2031809),(333,100617059295385),(334,119859249930267),(339,1139531116543623282),(341,120410416431302),(343,16644595799),(348,139103322210464),(350,1117024657037074511),(351,12550856839),(356,9298276025712023183453),(358,86441406191734919298015257),(362,16980123835),(366,1008889885924794401),(367,1490999),(370,16711950537),(371,9187564047074604990664),(372,12550856879),(381,129206173646962),(387,14794739153262386675778),(388,14508844018487257410486289),(389,16174882992),(395,12885844032),(397,55),(399,13023964301730452537376),(400,113263121064070),(402,1080977172749623354),(404,8302034732902559989913),(407,123160269160512),(408,6125881973788425359018902942081071),(410,3579078225698459222047),(413,16644243480),(415,1292566082363932698),(416,12282355763),(417,453120210480749292626196684832),(419,37389040611205208690875883326982537230),(420,102816619552882),(421,123709823377553),(424,19647258430245742634549270),(429,981897982156300426),(430,873798943695323274),(433,16711753881),(435,109411771653779054783848495),(436,1135035756072116315),(438,71939277553793149131014283),(439,1139547609016713330),(442,136905372475552),(443,129758144053362),(445,16712114290),(449,623994323983066649779662872606),(451,1121520013012099225),(452,16980549746),(453,15772442738),(459,7158178972145177116786),(461,15705333875),(464,134705409843314),(466,14094409842),(467,139104933027954),(468,8191178615430451437703),(471,120410819158130),(474,12470512451469814947858),(475,120410684416114),(476,1017928977057505394),(477,119860996235410),(478,13577312604388730609711),(479,15168323698),(481,704545),(482,1139547610761887858),(483,15704965226),(484,16644784218),(485,136903292018802),(486,122606217510990),(488,9335133493865563725938),(492,15772303474),(495,100615985455218),(496,12282290222),(498,1013429226861772982),(501,124259646742642),(504,119857371111451),(507,16107044919),(509,1080977172481187927),(510,123314123386405014953541657),(518,80273610948723),(522,129758144315506),(524,1099002568523808882),(527,16107618416),(528,37783101309053012338401312),(529,14631223386),(530,16711876722),(531,124259378307186),(533,1080987066072694873),(534,76472749431392302233903218),(536,16376160370),(542,37783101309053562094215200),(551,131955221250145),(554,1139547610090455154),(555,1058473469606953074),(556,102816619479154),(561,9298172445126194438304),(562,1597554),(571,436899197539835926),(573,1098993770350174322),(574,8043465012764586795031),(575,139104932921458),(578,136903292051570),(579,76473745632143924662911090),(581,8265145753852393496721),(583,1013397337668722827),(584,1017916332405112946),(585,139104932790386),(586,2312459641490674747247342876098591),(591,139103992995954),(593,136904365760626),(594,1017933374499733618),(597,139104932946034),(598,986402130398109811),(599,9298140900131283918875),(604,70730351792736862601855090),(606,846779546564911218),(610,579414578187675272741955616882),(612,20771479611373918284407259527203119136),(614,9335174021863693779058),(616,1139547610090717298),(618,846779546565034098),(619,102816619348082),(620,12282355826),(621,1139547611030438081),(622,76473745668180419538337980),(625,1139547611030438076),(627,86441553765684210439553055),(629,136905372663922),(631,16644685902),(633,9335137989766931824828),(634,9187528010579662258230),(635,9298244511517399384267),(636,579418205149380846345251151914),(637,1080950782188978209),(642,1491059),(643,23878019120503932116525078),(646,986402128519151755),(655,12550856727),(657,106115422740633),(658,12987642871343573827616),(661,1121528814138826838),(666,4612167953620597694506),(669,10552618576337618272368),(672,19647258389713345988214801),(674,120410416431246),(683,16644923619),(694,9298212957725321977899),(717,1135039055009685597),(721,1071953479478657070),(722,15089733908562725388294),(723,1842027226129039394),(726,3547451),(736,3514653),(743,3547423),(744,8191142586083274047633),(747,1801505829296980022),(749,3186983),(755,3481903),(757,3547439),(758,34458075451054093767082002),(761,8855491099955487432747),(762,16644833376),(763,3383611),(765,12282364079),(766,15791237168294584082458),(768,124804368777350),(773,3547457),(774,9335151511563212128460),(775,6368958896100940945218756199923752),(777,3285347),(778,14942313105852063088706),(779,15052993570294320398402),(782,123155906691105),(783,3285357),(785,1013406134097330321),(791,626472924366164548418442690754),(798,2842945),(801,3514715),(803,1058442130840871051),(807,3514721),(814,7600878300365559554063),(823,1080944184179867760),(825,1957934),(826,7600896314764337471503),(828,136905372475567),(833,36272091640008665385730114),(834,136904298455193),(835,3210003717241516056601),(837,563003285641371704),(838,1414199008578461746),(839,16913465468),(841,1441187618846343200),(843,3416445),(844,1053945679448522926),(845,8377184878184582828580199610146858),(866,105563720712225),(878,1818670),(882,75264524164654729448087584),(901,12987070831177367224352),(902,131955220938838),(906,1053955572166959210),(908,1053965467771609194),(919,8191178615430451511443),(922,3394610777814940999722),(1014,16980345011),(1029,1121530462869053618),(1031,1117024664017289336),(1032,3383583),(1033,10588940040805330313248),(1035,12802603372845937917984),(1039,10551947470165694996502),(1041,19647110820264355939139598),(1042,8264979067335235330075),(1044,3383599),(1047,2892091),(1048,1080950781651984414),(1051,83572547919905),(1053,34154552733070276633559054),(1058,11806425149669892284448),(1060,12282380311),(1061,864770300876431424),(1062,10551947470165694996494),(1063,86441775180659589822799886),(1064,932333094467477639),(1065,16644489303),(1066,2031798),(1071,777497073694674787718605955098),(1072,131953610063959),(1074,19647258443765338347929626),(1078,100616723611694),(1079,837753097937174561),(1081,19647258394216945615552526),(1084,123157516910679),(1088,309519165923766780676683456544),(1089,3383643),(1090,29319845736440270149992480),(1092,3416379),(1093,2580767),(1097,5111761502067953406028900836171802),(1098,1139534415615557826),(1099,684626315781464088),(1100,999919526887243934),(1102,1080950781651836958),(1104,12886392896),(1106,12215107614),(1108,981868287690809377),(1109,3394610777814605455402),(1110,100617260753046),(1111,1139532216458084546),(1114,4503157976597392033060930657566774),(1116,15973752991),(1117,16644522042),(1118,16644292638),(1120,8191196629828960985235),(1125,29319845722916825407553568),(1128,878307482668359705),(1132,100065759387672),(1136,19647258394225192422604814),(1137,15973753039),(1141,97022716900882642953830431),(1146,136904298733721),(1148,8855491084563197567006),(1149,12685074598),(1152,999912929012080779),(1158,23878683279856727799103505),(1161,123158188507169),(1163,3481969),(1165,138553499271261),(1169,1080969471201878075),(1172,1288079524898267161),(1178,11142315338119445266446),(1180,19647258394225192691040270),(1182,10551893420373096783894),(1187,86441406191725022686732313),(1190,1008928376147591222),(1196,32644945066126123295170586),(1202,1080959577744744497),(1204,14020088508102268911676),(1205,999912930287149198),(1206,1013431426891710658),(1209,864770300876283968),(1210,16175055055),(1212,7084387452663326171179),(1215,15033327712),(1216,60452194623461913275760774),(1218,12953477280),(1220,8191075032088930558091),(1221,1135044011470176477),(1227,16912924796),(1241,18136064199188913963876366),(1243,1013431976714576017),(1248,986391685037965471),(1253,1121515067491705015),(1254,12765628834750780792863),(1257,12765709902292852490266),(1267,23878683284360327426474001),(1274,7383693401798483610300883088785451),(1282,1925342),(1283,71939757254709658328088714),(1287,8191178615430451503246),(1296,1135039055009423421),(1298,1080983764852793371),(1299,16175161566),(1304,123709823844559),(1305,16712081644),(1310,1558296054712647739),(1311,123709555335328),(1313,8191178615430451511449),(1317,23879015370781403396653070),(1318,12765709907790410670111),(1319,1974494),(1322,1818831),(1327,123617277192009961460531234),(1335,981897973699403803),(1344,130857051955366),(1347,138554640253129),(1350,76171182144862937690120394),(1352,1071984269831094446),(1354,563003285641371696),(1360,11806479192865622130720),(1361,11806479192865622065184),(1362,16980582632),(1378,8670924591577570017474),(1391,1080977172481187894),(1392,819734304602578998),(1393,927841588461051958),(1394,1080963972637048849),(1396,1080987069697146934),(1397,1080963972637253686),(1398,16175055023),(1399,819734303528837174),(1407,4464548965583463874585),(1409,14315123796898765725730),(1413,14905419607257471377442),(1416,1071977121730609294),(1417,119861331779730),(1419,71939720181062681064751242),(1420,999920078253801619),(1421,119861331779735),(1422,6899902026121131114550),(1430,1080963975791370294),(1431,1288079523354763278),(1438,71939720181062681064857742),(1451,122059683872910),(1458,1071985919098724522),(1459,837748703112060986),(1460,927843787484307514),(1461,1080977173152276544),(1462,1080987069697228864),(1463,1080943082923106383),(1464,927828394320977935),(1467,123155503849561),(1468,1080987069696950302),(1469,123152886317135),(1470,927828392241012766),(1472,1080966175754420251),(1474,1585335794821431328),(1478,7600923336362504347663),(1485,927828394321518622),(1487,927847086019190848),(1488,824256600088977543),(1492,999886538719502471),(1495,8191178618729053544595),(1498,1080983771161567322),(1500,27381350499),(1502,131956429406352),(1507,12953542816),(1521,8781704123664945242278),(1522,1013431976446140561),(1526,16980582641),(1532,8043735295270669844679),(1533,8043708269824413597895),(1541,136354475475033),(1542,71939794188743398680805580),(1549,1071953480082833547),(1553,1818799),(1561,4612172466017123557435),(1570,999899733328912531),(1577,8301755496530583838856),(1580,873798943695364234),(1581,16712007869),(1585,12282380463),(1589,13355924648408021327914),(1590,15101288623),(1596,1117012562744901725),(1602,1012654900665982928595003260938),(1606,12550856854),(1612,12550856870),(1614,10604142622),(1618,1843407),(1625,1288061931168718862),(1626,16712106225),(1628,8633913996085943459883),(1633,13825368142),(1637,11806425149670160719904),(1640,1621361843598065703),(1642,134703195054263),(1645,23878056036510077672480790),(1658,1013416029702013070),(1670,131947905597519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574829 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6c00783bb077d 0x2d9417d8313063a 0xcc17c838b0a06 0xbec5188bfa80c3) (w 0xbe42818b65050e 0x1841f5830f0066 0xc7456240618716 0x2fe41ec406385f2)) (q (w 0x1ea040c03300f7 0x140c0318c0d061a 0x18e20a80330716 0x109c1f58a311819) (w 0xe2c28180630622 0x5441138a0680c7 0x2401580310a2a 0x140c241832108ae))) (q (q (w 0x2cc518830f0066 0x18c26780670622 0xe2c21383eb00c2 0x7d2018c0810057) (w 0x2a442528161001e 0x147420c821b04e6 0xc34540832d0166 0x19c019838b0a06)) (q (w 0xac0308063099e 0xac47180308057 0x4bc0ab402b8a06 0x38c642403180d6) (w 0x156c003403380a6 0xab41e280618f12 0x13040f284f90f16 0xb04137406386f2)))) (q (q (q (w 0x18c21a88ab0ef6 0x79427c878b067a 0xcc2031c3790982 0x139c376834b149e) (w 0x1dfc21a814b0042 0x173c32181fd0836 0x2564336866b0bd6 0xcf403184df06ce)) (q (w 0x13e43c5841302e6 0x18e1bc84c103ca 0x19e2178b190281 0x193c0a7810d08f1) (w 0x5d416285fd0b82 0x552035c0170f12 0x158c02d407b867e 0x1bc446886d08103))) (q (q (w 0x36009800c812b 0x2ce1e1817f10f1 0x2b7a063c1890d25 0xd41f4856309d6) (w 0x21e4282885508e2 0x1c2a069c03508d6 0xb43f7860f105e 0x17ec06c8ccb0be6)) (q (w 0x2a8c11581d5047a 0x11d400b827d1542 0x7c2016c2c7055a 0x161c23c88f908e2) (w 0x181430486970c9e 0xb1c07886e5005a 0xcbc0bf84390ace 0x183a016c01708ea))))) (q (q (q (q (w 0x15fc078802d0116 0x1c2ad85ad04fa 0x81c0ea85850936 0x10e432586970b0e) (w 0x194c30582e105c6 0x11d400b802305ba 0x22ec65a876c805b 0x14fc218824d005a)) (q (w 0x8c16e84390b0a 0x194c3058475002e 0xf2a016c64b0d2e 0x1d8419e84170756) (w 0x1dac07588bb08e2 0x10e4003802d058e 0x11d400b802305ba 0x1352016c6491106))) (q (q (w 0x104c16084bd0216 0x6e428e80b08117 0x93411584590942 0x58417f808b05c6) (w 0x1654329860b005a 0x5c01182dd0826 0xfe4183402d88ea 0x2ddc3e385d70daa)) (q (w 0x9f4075805308ea 0xe7c0f88471064e 0x302c1f484eb0856 0x8c16e802d08f2) (w 0xb621c8475002e 0x2f2045c1a304b1 0x22b406c40bd840a 0x38e233822e81bf)))) (q (q (q (w 0xf2a078c017083d 0x1f2c058855f076e 0x183a07fc3f70ea6 0x16b417182e103aa) (w 0x157c1ef41098c16 0x42e1fb87530f96 0x2c2086c1bb0b2d 0x124c40041258816)) (q (w 0x3b409280b101d6 0x1f2c08580ff0fb2 0x5c4304125839e 0x31aa092c7cb024a) (w 0xca097c33d13ea 0x19b42e781550062 0x184c30f81b7025e 0xdba018c6330c6a))) (q (q (w 0x158c058875304d6 0x11041d58031076a 0x273420e8801087e 0x289438d80b5149a) (w 0x42c27d86df0dfe 0x73c01587f5067a 0xc63dd80ff0fb2 0x1d4070826b01bd)) (q (w 0x24a459781550ea6 0x1f6401886450b9e 0x73c07f86ff144a 0x1eec08584fb0dbe) (w 0x9e405e4031824a 0x1d4c05082c11442 0xac2848785144a 0xa942f6805e8067)))))) (q (q (q (q (q (w 0x171c1a881e11112 0x1f2c29d80e90d0e 0x9f4086876d04fe 0xc401587f50066) (w 0x13ec07887850222 0x1fbc05a81250dbe 0x3fc08586ff144a 0x128423f4031839e)) (q (w 0x14c0f3403388aa 0x28602985a480bf 0x185a05ac0530c29 0x14c34140bd80a6) (w 0x3c602984c881bf 0x36a07fc05307f9 0x14c09040db80a6 0x436235832880a7))) (q (q (w 0x442090c46b0511 0x5c011411188d6 0x4965f684da8047 0x342097c4fd05cd) (w 0x5c08340d18a06 0x5061c48256820f 0x4e428680270865 0x25d20a2c35508da)) (q (w 0x1f4425414b88da 0xd543bf85091622 0x5360a580170f0a 0x25b42ad82e50f11) (w 0xd54003842f0022 0x53400b846d019a 0x53e1aa8544829b 0x54623683550395)))) (q (q (q (w 0x17cc2b688810e31 0x17403e89651272 0x11b41aa842f086a 0xdcc0e2854501b2) (w 0x10b418989010096 0x52c066801102a2 0x10cc1d7814d01da 0x5142368355085e)) (q (w 0xc741b6414b802e 0x53c0478509029b 0x44217814b12da 0x5160a2846d06aa) (w 0x1db43b988810ed5 0x15043c1414b8eb6 0x2d5a0a8c6fd0d76 0x11b40a281558092))) (q (q (w 0x57e023814586aa 0xd54236808f12d5 0x514256815e811f 0x11b40a6896c828b) (w 0x23e284808f0022 0x23c1aa846d085d 0x2b92046c14f011a 0x1a9c1b988551466)) (q (w 0xc742b183130e9a 0x53c03e80110556 0xf540a28035011a 0xd542368433085e) (w 0x1f6236835502aa 0x2004347855f01ad 0xab400387c10732 0x23e66a8cb4811b))))) (q (q (q (q (w 0x2343b983991002 0x11b43e087af132e 0x23634784670fd6 0x15e02b84af1495) (w 0x10941e580d51625 0x1bac16686ca81ab 0x25e43c141458ec2 0x53e2338898829b)) (q (w 0x2a420aac823065d 0x1aaa0afc5030716 0x1e0a0b2c837030e 0x5f43c4406380c6) (w 0x5f60c8878282e7 0x5f60be8017078d 0xd400387931395 0x3ae00b80ea82ff))) (q (q (w 0x69c0c2c3e90849 0x5fc60541879816 0x25fc0c383f307d2 0x61c0c28c0a830f) (w 0x20c1f4817e830f 0x5c088417f8abe 0x61c0bf8189806a 0x201c23580ea8323)) (q (w 0x119c1fa87dd0042 0x6140c3819110a6 0xfa4212833b02fe 0x5c42940eb82fe) (w 0x61c2358173030b 0x5ce07583c307ea 0x5cc0bfc17f0849 0xa341e1417387d2)))) (q (q (q (w 0x5fa075c17301d6 0x135a075c0eb07d2 0x1bd423b817381c2 0x20c00387c301d6) (w 0x11e4160801e82ff 0x1f4419e843b15fe 0x3ac2ab802d0f92 0x1c00b877b0f9e)) (q (w 0x98c3e1817f079a 0x11dc1e4401f8106 0x22f400f80e901d6 0x2c2c16182e282ff) (w 0x10dc05e80b50b4e 0x192423c838f0726 0x7f205ec2a50c06 0x136406c80bd1106))) (q (q (w 0x1c7c3f987f9067a 0xb24147806a817b 0x155c106849f094a 0xf7c1ae8009017a) (w 0x22ec23884ef0792 0x31a004c55b0f56 0x1fe419e81fd0c7a 0x13bc1e4855b093e)) (q (w 0xcbc00488bb08e2 0x20c00f817f002e 0xc7c385406b81d6 0xcbc004806b100e) (w 0x3ac2ad83c91176 0x5fc00f80170106 0xeac08d847a8013 0xb419e843b110a))))))) (q (q (q (q (q (q (w 0xf2427785570ff2 0x58423880eb0ab6 0x20c00f817f0012 0x16540b682bc8013) (w 0x7e23687bf0f56 0xc2c45788fb09e5 0x89414081bd0456 0x136406c807100ea)) (q (w 0x11b43df801f0f56 0x1f3c237870301d2 0x242368083101e 0x19242d380da805b) (w 0x21cc408822d0462 0xb1c0748075128e 0x1c626c80d880d7 0x1dc4016808d00d6))) (q (q (w 0x1c7c3f9808301d6 0x11b43df80170f12 0x1f3c004846f0e06 0x1ae5858872805b) (w 0x2d403582c103ed 0xe4c3248479088e 0x1d44a38811071e 0x1fcc00f834901b2)) (q (w 0x1efc00b87890e3e 0x11bc38180e908da 0x1924292401f8f9e 0xd2406c89471022) (w 0x1efc381802d003e 0x11b404180eb0f9e 0xc4a00fc00908de 0x55411582230616)))) (q (q (q (w 0xe6405888490f26 0xa9c63180d900ea 0x1ec423786f5002e 0xb6003826908da) (w 0x3ac016868b0119 0x5c3bd82a90012 0x7c2ad8083003e 0x64c2fa40098bea)) (q (w 0x2642a80090046 0x2423380830055 0x5c2ac8064803f 0x8e23580350f9e) (w 0xb6004801f0abe 0x7c016846b00c9 0x7c01181850012 0x336a004c33b0012))) (q (q (w 0x318c0de80d9046e 0x14ac00fc7cb1932 0x8e003803504ba 0x8c1cd8197003d) (w 0x16541bc847304ba 0x7e003803502a6 0x11a4016c4770f89 0x3ac209801f0f62)) (q (w 0x15f2032c55f0012 0xd2035c4b70232 0x157c3c98007011e 0x1f142af80091a1a) (w 0x1f0c23684670f62 0xd2032c55f00ca 0x1940708007191a 0xb2032c55f062e))))) (q (q (q (q (w 0xb607587c30312 0x76c1a4850701b1 0xa540de810503a2 0x9a40a982bf1932) (w 0x11b43d88035000e 0xd40038173005a 0x354004402d80ca 0x1341f18056811b)) (q (w 0x984405404d82a6 0x2402bc37b0946 0x1d3205ac065011f 0x158c3a580eb08ee) (w 0x2465a8aea817b 0x2f423687470e9a 0xb407485630222 0x2d4004806506f6))) (q (q (w 0xb40378c9c805b 0x2406a88a480cb 0x2f6032802d016b 0x31e00480570069) (w 0x158c3a68cb515bd 0x31c00480d586f6 0x19405e846b011a 0x11bc04788a4811b)) (q (w 0x236032802d011a 0x11c4032846d0169 0x5e4016c02d011a 0xf0c02b808080cb) (w 0xb6032802d0012 0x11e432981f31149 0xf4c242802f1236 0x425d8125081e)))) (q (q (q (w 0x157c00484250422 0x3ac00b803501ce 0x56c016402f805a 0x5c27a821080cb) (w 0x5c01a80090ac6 0x194236802d011b 0x11c4046402f805e 0xbe017802d00de)) (q (w 0xf1c3a382411499 0x22942118563132e 0x11a4010802b006a 0x194016801708d6) (w 0xd4040802f08ce 0x69c010c02d002e 0x1b5446c800900ae 0x71c06440098042))) (q (q (w 0x1f4a010c009003a 0x84282402d904a 0x20c28f80228043 0x1c3bd87b10dea) (w 0x157c010846908d6 0x16540cb80828047 0x8c1cd802108d2 0x7c28f80068047)) (q (w 0x20c2af8c9d062e 0x32c010846b08ce 0x5e428280210046 0x984149401f82b6) (w 0x8e00f84d88043 0x108c3a683350e7d 0x8c017c0070ac6 0x35a02bc009003a)))))) (q (q (q (q (q (w 0x8c00e4065803e 0x214c003406f8012 0x15a037c06f0103 0x229202bc01f01da) (w 0x15c004801d0046 0x5c412c861c80af 0x202046c009003a 0xba047c057002e)) (q (w 0xbe02b808d002e 0xbc37c86791061 0x7402b808f0116 0xa6c004402f8012) (w 0x2400e802f0102 0x21e4465824880af 0x138c059891b0096 0x2c5c00783bb074a))) (q (q (w 0x2f8c1158253010a 0x10142bb80cf0942 0xdec000806501a6 0x7c2ca8023084a) (w 0x11c40038009003a 0x1a000c057005e 0x2c6c08b408187f6 0xbac21283a504ea)) (q (w 0x40cc848b02ce 0x7400f802f00ae 0x7c1a440018012 0x740008855005f) (w 0x6bc08b40578012 0x232c11582270112 0x9b406e84a10582 0x2c4c2bb891b0016)))) (q (q (q (w 0xdec0a0802707d2 0x1654242803f084a 0x19410580ed0002 0x7402b801f08e6) (w 0x7c06a400b8012 0x41748471006a 0x15c0058009003a 0x7401788788017)) (q (w 0x2c3e280010012 0x50c1bd80568017 0x148c0058001003e 0x600480010016) (w 0x7401180d500dd 0x7c004800708da 0x158c003400b8002 0x3d407787468047))) (q (q (w 0xbe00f8214804f 0x2e8401780f909ad 0x7400f8269027e 0x2154017c0010012) (w 0x158c577403f8016 0x15e005802f006a 0x2400e8563048d 0x2c02b802f006a)) (q (w 0x423681d7007e 0x21e4005802f006a 0x6005802f006a 0x2b2005c22d0211) (w 0x4004801d802e 0x7c08880008013 0x2657680018012 0x9c200fc001149d))))) (q (q (q (q (w 0x207c2e388890682 0x3d4003402f8466 0x15e0008a04807f 0x308a032c00114a9) (w 0x137c1bb406f8002 0x4ac06181db0113 0x180c12688450586 0x172c40889170bce)) (q (w 0x144a045c23704fa 0x36a046c4970932 0x23e1c785a701fe 0xf62056c0010b2d) (w 0x82406c40b3875e 0x32cc44581b4816b 0x2f63b88123058a 0x1c6a063c06f01b1))) (q (q (w 0x2daa064c1b10426 0x120a065c77f003e 0x1d405e40cf8002 0x36400384ef0ab6) (w 0x186030805700de 0x1840a9817703b1 0x10ec39a406180ca 0x34e0008a26817b)) (q (w 0x932029c05302ad 0x1f94163802f11d6 0x1e6c3da87d30fd6 0xcd400340d58ece) (w 0x1f8a06dcbb5064a 0x1f9427384950116 0x1c5c3f087b50fa6 0x36406d827d0ece)))) (q (q (q (w 0xe9c218856700de 0x204011874c8117 0x45400c40818116 0x54c400802f01b2) (w 0x93409486048033 0xe643c787c1058e 0x3545da83250032 0x18400f80470102)) (q (w 0xa1440b89d28033 0x604427881f06fa 0xbe09883991002 0x4c40c0803f103d) (w 0x2ed4192802f0f82 0x7c023808115be 0x1d32017c01900c2 0x1f4c01687eb0486))) (q (q (w 0x20400c802f0ece 0x66030801f008e 0x65a016c4f70851 0x34c03084fd0736) (w 0xbe192806101ae 0x54c21a8b8100a5 0x10ba01fc7ef0e36 0x166c0294081951a)) (q (w 0x1fbc38d81531702 0xb6000802c80a7 0xb405183a11969 0x13f425b80bf1316) (w 0x27c05f8a87013e 0xa5c02480aa805b 0xcc217806716de 0x103c12787ed06e2)))))))) (q (q (q (q (q (q (q (w 0x22bc25c862f0732 0x124c04f8153090e 0xce000806100de 0xc343068399007d) (w 0x1bc06c80750066 0xce030809f074e 0xe6406c807500a5 0x184016803300de)) (q (w 0xb600c802f008e 0x29a019c0011131 0x1234034869b0456 0x2a1c00082c7025e) (w 0x36437281e5086a 0x1ee405f8aed0f82 0x232a01fc001013e 0x772029c43503f6))) (q (q (w 0xb0426f8aa50966 0x8dc0298205078a 0x124c03783e901b2 0x112422280de80a7) (w 0x1a5c03b85830746 0xb1c08f824d0c0a 0xfc3dd80530f82 0x11c019809f005a)) (q (w 0x1842b38153005e 0x14449c402d8032 0x364163809903ca 0x54c05f80090fd6) (w 0x1372004c09f0fc6 0x79449c847f0582 0x1bc06c8099046e 0x1e6c04f87e3074e)))) (q (q (q (w 0xe541c880de805f 0x1a5c4b48583079e 0x6c163824d0c0a 0x243f2802f0fd6) (w 0x159c0a9809f0fc6 0x11c3da879b0ece 0x2600c8061005a 0x7c00cc56315d1)) (q (w 0x1b7200dc009000e 0x1d1c39f8751092a 0x45f2402d8e96 0xac011802c805f) (w 0x8e0008017008e 0x14fc0ed80890b05 0xe2c013802500f6 0x2224091885f0596))) (q (q (w 0x197465985c70d2e 0x1b22012c73f02a6 0x1d4c65c80e702f6 0x2fb4255840b0d4e) (w 0x943ac84930306 0x53c06c80070ac6 0xa440a9801718da 0xc6c4a680470046)) (q (w 0x452a8001002e 0x960508bb88047 0x25b2013c001043d 0x401789b7080e) (w 0xbe0be87e2805b 0x202019c18d00b5 0xcc011403f8002 0x261422a4023802e))))) (q (q (q (q (w 0x19e093889280a3 0x1441d3849d0aed 0x2ba2028c0010b2e 0xc6c0008a4f002e) (w 0x4244406980ca 0x1de000816e80df 0x5aa03dc00102d1 0x446040818002)) (q (w 0x22e00088b48113 0x2ea204cc0010e5d 0x423140a18002 0x29e0008bae8147) (w 0x3112055c0010859 0x434d40bf8002 0x166000805881a7 0x262206ac0010751))) (q (q (w 0x452140d78002 0x376000834681b7 0x33206fc0010279 0x42e840cd8002) (w 0x3ae0008a0e81c3 0x63a077c00101ed 0x102c03740018002 0x28fc203802681eb)) (q (w 0x1fec34687d6804f 0x33d40f5810681ef 0x2de05b878e81f3 0x26a048c09101b1) (w 0x21406c409b841e 0x25e04b80d8810b 0x281a07fc64701b1 0x306c06c4105841e)))) (q (q (q (w 0x42631180d8820f 0x1312088c20f0405 0x83c34c4117841e 0x37e10780de8233) (w 0x102070c0e101b1 0x48406c4041841e 0x36659e80d88237 0xb7a08fc20f02bd)) (q (w 0x25c07c4121802e 0xb4570409780d2 0x19a07cc745005b 0x9c04b874b0886) (w 0x1443ac874511ea 0xa441ba873f02b6 0x1ba403481a100ae 0x9e00b831b0046))) (q (q (w 0x1d2a04bc01701f1 0x9c3a380971866 0x56c028875909c2 0xdd43a980570ea2) (w 0x1cfc37481a10522 0x5c01180690636 0x2daa013cb6d0047 0x4e401f40518046)) (q (w 0x12ec08f403f86b2 0xfc082834f0626 0xe2c25585030166 0x6cc064403f88ca) (w 0x138416780c280d3 0x564426847c812f 0x30e011814c8167 0x44a005c00b0ca5)))))) (q (q (q (q (q (w 0x5e401540c98046 0x16141d680c481f3 0x1f5c07b8369147a 0x9e0328026818b) (w 0x1ba2004c00916f1 0xc6c01187410036 0x24013401b80ca 0x2603280230036)) (q (w 0x113a00dc06500a1 0x3f4070402780ca 0x19413d876080a3 0x3840fd886481c3) (w 0x194011876114de 0x1941cc84ee81ef 0x11c0388026820b 0x1c603c8076804f))) (q (q (w 0x1ee407880530f81 0x8c3b087b700ae 0x9c00d804700ca 0x2c400dc399020a) (w 0x14e0328bbc804f 0x1e8c1ae813900e1 0xc6c00d87530216 0x2f2029c0530012)) (q (w 0x1fd42f98071867a 0x1e1402987d900ae 0x1943dd876d0046 0x2a92029c0c70036) (w 0x11c01380ab0976 0x14c081866f0272 0x24085831b0ea6 0x2c5c240ab8036)))) (q (q (q (w 0x248c0558801152a 0x1db401187850fde 0x27c2f980fd0856 0x1d4c004802700a6) (w 0x31c00d80470636 0x2403887d88013 0x9c04f87f50be6 0x1e143b687bb018e)) (q (w 0xc6c011801b0ea6 0x17d4004c04700ca 0xb1c01e87ea8017 0x27c3f183430582) (w 0x1dfc3f280c70016 0x11c004874d0ece 0x2e7a004c31b0046 0x2da2005c0650046))) (q (q (w 0x244337401b80ca 0x9e08581070b46 0x5201ec39d0171 0x67c09a828301aa) (w 0x1df4015806280a7 0x1c64b9806380a6 0x434075804900b1 0x18445e40918336)) (q (w 0x7fc03840ab8046 0x194011875b0ef2 0x2406380ab10aa 0x1fe4162834280e3) (w 0x22ec42a80070ab6 0x2c402b80c700e2 0xb144098cb280e3 0x1d0439f86e90cba))))) (q (q (q (q (w 0x2e6032831b0046 0x1d943b5829d01b9 0x2f603286eb0cea 0x204437e84e70fad) (w 0x332c432860303ca 0x30c34340dd846e 0x8c3ad86ed0d9a 0x3c603a8cb28187)) (q (w 0x514078815d019d 0x332c30188110516 0x8c249804b0186 0x11c04f800700ca) (w 0x2403880c70172 0xb04102804a820b 0x30401241078046 0x7940f1886501a6))) (q (q (w 0x44437e806d00e6 0xa2c0a2806901e2 0x180c40888290bee 0x41c06182371996) (w 0x38c082840712da 0x2e404f800700ca 0x11c0048071018e 0x25b41b181aa804b)) (q (w 0x1c4011806f019e 0xc22034c0250012 0x38436986b101d2 0x1be5b3806d80ca) (w 0x6fa039c947112d 0x93455182c1040a 0x1bc03988110c06 0x25b45cd807380da)))) (q (q (q (w 0x2c03484070816 0x194011802504b6 0x2e4023809f000e 0x960048071018e) (w 0x1e0a034c1a501e9 0x1bb45c6877d025a 0x19418d80230eb6 0x12c44a81068183)) (q (w 0xfc406e40c38046 0x332c3018811028a 0x41420380f70186 0x8dc003806500d2) (w 0x2e404f80250182 0x31c023800900e2 0xf414e815080d3 0x3dc1c1804b017a))) (q (q (w 0x1a406082370046 0xc6c0328493006e 0x1c405c8047013e 0xde01280c70012) (w 0x8dc03780f30165 0x2e6a01ec06516e2 0x2254026406f80ca 0x1bc0368073007a)) (q (w 0x2dc401b84070816 0x94060823700d2 0x2e40238007013e 0x1c40048065018e) (w 0xb1c5c089b2804b 0x27c24985f31002 0xc6c3a98071008e 0x1bfc3b680230f0a))))))) (q (q (q (q (q (q (w 0x19401280c7022a 0xc13f81e2806f 0xa04112822d0462 0x171c2f987f51112) (w 0x157c07482cd013e 0x2420580070dbe 0x1fbc18d875300e2 0x1eec3b680230f0a)) (q (w 0x9406381150dfe 0x2b8a001c03700ca 0xd2a012c0650636 0xde0fc840712da) (w 0xf600481f90005 0x1fea026c0670e95 0x1a5c0268343018a 0x180c30285f71106))) (q (q (w 0x22540a582491996 0x1c1a580c3086a 0xdc015803d080e 0x19418d8023018e) (w 0xc00480710ace 0x96012803d808e 0x2c00d83430e29 0x12c012804d813e)) (q (w 0x1c406380650926 0x9601e8023008e 0x1a9c01f8cb913cd 0xc6c01187410e8e) (w 0x30c063803d00ca 0x11c0018025080e 0x30c026800900e2 0x1940638025080e)))) (q (q (q (w 0xf4023800900e2 0x1a9c65c890c807f 0x8c3a0873f0e8e 0x23ea026c0650636) (w 0x2b444a8205094e 0xb1c1a14067899a 0x1943b087b90f82 0x6fc1a180c480d3)) (q (w 0x17dc44186970036 0x12c66586030c0a 0x1c005806700d2 0x1340128401080e) (w 0xf401f802b018e 0x2418d8023008e 0xae2005c0710ace 0x14d44558801086a))) (q (q (w 0x1fd443681e5067a 0x1e4247809f009e 0x1f64003866f0abe 0x67c01b80d504fe) (w 0xc43b680710046 0x1d4c03287bb0012 0x26001831b0016 0x19cc1f08253004d)) (q (w 0xc6c00587530046 0x279a001c0090006 0x11c04f85f304fe 0x1eec00486bd0006) (w 0x1c400587530f0a 0xe032831b0046 0xb1c3d740098382 0x157c1a1800b89a2))))) (q (q (q (q (w 0x2400380570f3e 0x1ddc3af87a3016a 0xbfc17e82f90e8a 0xe18d80230006) (w 0xa003c0510315 0x3bc025400982f2 0x179444482b50ab6 0x34401781e5126a)) (q (w 0x29c09a81bd0012 0x47402e8049002a 0x1c0c580db01d6 0x3541e180230192) (w 0xc02d80ab02e2 0x3fc06c40078636 0x46c1f0808518b2 0x3e200dc6730212))) (q (q (w 0x16c055800700a6 0x1a012c31b0006 0xc02d80ab0122 0x18c3bc40278636) (w 0x6c03280230eb6 0xccc62980588057 0xbe0fc83d10822 0x1a3c0ba8c790081)) (q (w 0xbc025855b09de 0x9c015886f1152 0x14c00d80250012 0x5c40328023000e) (w 0xc02d80ab0786 0x19404e40078636 0x1b12003c0b1000e 0x8c489400981ea)))) (q (q (q (w 0x5c401180090006 0x52004c003000e 0x36c07580bf0092 0x5c406a818b0037) (w 0xc6c02d80230402 0x9e01d8576804b 0x9c1d380a31301 0x5403c80d7008a)) (q (w 0x35400d8037017e 0xc6c02d817102f2 0xc0038009004a 0x20dc0b286cc802b) (w 0x240128015070e 0xc0b88023000e 0x25407a8060800f 0x5c4011800d0de2))) (q (q (w 0xf0a004c0070006 0x360018007055e 0x2224159855f0015 0x6f412a82170bca) (w 0xa6414a811d00ba 0x14406d80eb0002 0x4417e82ff01fa 0x340a487770026)) (q (w 0x1d7c3d18009016e 0x5c41e1805b000e 0x19418d80230006 0xe16b8001803e) (w 0x2003c3970001 0x4dc00040098276 0x3609980008017 0x2008c0890001)))))) (q (q (q (q (q (w 0xee400040138116 0x6e58e8000802b 0x2011c25d0001 0x45c00040258922) (w 0xae08c8000804f 0x2017c0df0001 0x27040004031819a 0xf60b080008077)) (q (w 0x201fc2d50001 0xa40004041978e 0x1d6416882e28003 0x17c10c40298e82) (w 0x330c2af8b7a808b 0x25c41d4047839e 0xaa024c23711c2 0xc5a011c0230006))) (q (q (w 0x160a015c505002e 0x14331854314be 0xe541c88cd103a6 0x162708049077a) (w 0x2343e487d10e26 0x157c0f4867f0d3a 0x9f403a802b046e 0x141402b80230ace)) (q (w 0x7fa015ccc3018e 0x126282802b002e 0x1fcc0118005100d 0x19fc34e87f90e3e) (w 0x9f403a81e90ab2 0x14140248147046e 0x160158057018e 0x73a001c00309c5)))) (q (q (q (w 0x1600f8c9d000a 0x19241168231011d 0x176c0e180448047 0x2ec07282311606) (w 0x8c4088157127a 0x8e011882900ea 0x160bc80650009 0x11a015c44d0879)) (q (w 0x202022c01f00ca 0x26c03b404780fe 0x157c3864049833e 0x1361cd804b80d6) (w 0x15c206848f0106 0x122027c005008a 0x13c00780990202 0x11400280c70a0a))) (q (q (w 0x1266528044801f 0x67c023400f801e 0x11c02b804c808f 0x141404181030126) (w 0x3e0028045001e 0x67c28280d50819 0x3c006800b008a 0x15c1cd804b000a)) (q (w 0xc4002c0490106 0x1d345f68ade8017 0x3601a88550ac6 0x192415281df011d) (w 0x8c40888230502 0x1d1c364874d02b2 0x158c384874f0cba 0xd40738997078e))))) (q (q (q (q (w 0xe40638057001a 0x332a006c8a50196 0x2bc10287530582 0x31c24983e508b6) (w 0x43c12f400f800a 0x180c00789970052 0x158c32e81591022 0xd407388a110aa)) (q (w 0x2294019800d018e 0x92006c0050062 0x2401d8c5b093a 0x129c010400f84c2) (w 0x1445c800f007a 0x3445080cb0086 0x7c00c8034801f 0x1d1c01b8b2c8033))) (q (q (w 0x3400c82df003e 0xd2c570402190aa 0x142498407112a 0x10843ac40238ea6) (w 0x1d443a9874b0046 0x3c16f805b0e8e 0x6401080c700ae 0x2c42a801f001a)) (q (w 0x3e01f800d80ca 0x10200cc1210019 0x2df437c889d0352 0x2b427e86f30dfe) (w 0xb43a54021801a 0x1d4c1cc874d00aa 0x19743a387590ea2 0x5c27e80210032)))) (q (q (q (w 0x2b40638057001e 0x1940068291001a 0x660ce8040801f 0x2b400f850915bd) (w 0xc6c00680170e9a 0x1d1c00c8ae08043 0xc6c00f8ca50ea6 0x840068017001e)) (q (w 0x3600680170066 0x1d4c001802b0eb1 0x1d0400f80c70ea2 0x215402b82df0e9a) (w 0xe00280ed0016 0xc00680050149 0x24a001c00b10aa 0xe64009400b81f6))) (q (q (w 0x3403d80fb0ac6 0x21e40b180350012 0x31c0178035001a 0x1f40058026801f) (w 0x2401a8861001e 0x15c0068005018e 0x21c04040098006 0x4405085630036)) (q (w 0xc01a8bbd001a 0x1c30084a48017 0x44005800110a2 0x240028003001a) (w 0x194001800d02c6 0x1a140064001803e 0x642a80030002 0xc00080fd0151))))))))) (q (w 0x102000c00d000a 0x2ef400680010346 0x3400e8065003e 0xe17f80018002) (w 0x52003c2fd0001 0x418d8745000a 0x70006 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h14 h40 h59 h90 h92 h95 h107 h115 h125 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574829 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4164,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1083 18),Z2261,Z3613⟩,⟨Z332,Z1349,Z2474,Z3847⟩,⟨Z550,(R u34 Z1714 34),(R u127 Z2841 127),Z3978⟩,⟨Z785,Z2002,(R (R Z3198 u61 61) u64 64),Z4071⟩⟩,⟨⟨(R u65 Z115 65),(R Z1177 u95 95),Z2306,Z3665⟩,⟨(R u40 Z357 40),Z1401,(R u115 Z2624 115),Z3895⟩,⟨(R u14 Z620 14),(R Z1794 u107 107),Z2912,Z4017⟩,⟨Z813,(R u40 Z2026 40),Z3323,Z4095⟩⟩,⟨⟨(R u1 Z205 1),Z1200,(R u14 Z2338 14),Z3738⟩,⟨(R u1 Z423 1),Z1500,Z2700,Z3916⟩,⟨(R Z665 u78 78),Z1872,Z2966,Z4035⟩,⟨Z934,Z2117,Z3456,Z4113⟩⟩,⟨⟨Z305,(R u90 Z1265 90),(R Z2379 u78 78),Z3799⟩,⟨Z512,(R (R Z1629 u31 31) u64 64),Z2755,Z3937⟩,⟨Z757,Z1905,(R u63 (R u59 Z3031 59) 63),Z4053⟩,⟨Z1032,(R u59 Z2180 59),Z3527,Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u18 Z1094 18),Z2267,Z3618⟩,⟨Z336,(R u59 Z1357 59),(R (R Z2486 u104 104) u128 128),Z3855⟩,⟨(R Z564 u107 107),(R u98 Z1731 98),(R u127 (R u115 Z2849 115) 127),Z3983⟩,⟨(R u14 Z789 14),(R Z2008 u104 104),Z3220,Z4077⟩⟩,⟨⟨(R u65 Z126 65),(R Z1181 u95 95),(R Z2323 u125 125),Z3682⟩,⟨Z396,Z1413,(R u115 Z2636 115),Z3902⟩,⟨Z630,(R u40 (R u34 Z1811 34) 40),Z2922,Z4021⟩,⟨Z823,(R u40 Z2033 40),Z3335,Z4099⟩⟩,⟨⟨(R u65 Z231 65),Z1218,Z2343,Z3758⟩,⟨(R u65 Z441 65),Z1509,(R (R Z2724 u55 55) u61 61),Z3923⟩,⟨(R u14 Z681 14),Z1880,Z2994,(R Z4039 u107 107)⟩,⟨(R u115 Z962 115),(R u34 Z2126 34),Z3463,(R Z4119 u107 107)⟩⟩,⟨⟨Z314,Z1274,(R u127 Z2416 127),Z3806⟩,⟨Z519,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2776,Z3964⟩,⟨(R Z773 u95 95),(R u40 (R u34 Z1917 34) 40),(R u59 Z3073 59),Z4057⟩,⟨Z1043,Z2223,Z3542,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1150 u31 31),(R Z2273 u107 107),Z3633⟩,⟨Z343,(R (R Z1388 u92 92) u95 95),(R u115 Z2525 115),Z3866⟩,⟨Z598,(R u98 Z1739 98),(R u40 Z2875 40),Z3993⟩,⟨(R u14 Z793 14),(R u40 Z2014 40),(R (R Z3226 u125 125) u128 128),(R Z4081 u107 107)⟩⟩,⟨⟨(R u65 Z130 65),Z1187,(R Z2327 u125 125),Z3697⟩,⟨(R Z403 u104 104),(R (R Z1469 u31 31) u61 61),(R (R u115 Z2646 115) u123 123),Z3906⟩,⟨Z634,(R u98 Z1839 98),Z2948,Z4025⟩,⟨(R u18 (R u1 Z833 1) 18),Z2076,Z3352,(R Z4103 u107 107)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1231 u84 84) u86 86),Z2357,Z3763⟩,⟨(R u65 Z449 65),(R u14 Z1516 14),Z2739,Z3927⟩,⟨(R u14 Z695 14),Z1887,Z3003,Z4045⟩,⟨(R u18 Z972 18),(R u34 Z2137 34),Z3488,(R Z4123 u107 107)⟩⟩,⟨⟨Z318,(R u90 (R u82 Z1322 82) 90),(R u127 Z2428 127),Z3816⟩,⟨Z529,(R u34 (R u1 Z1663 1) 34),Z2787,Z3968⟩,⟨Z777,(R u98 Z1937 98),(R u59 Z3081 59),Z4063⟩,⟨Z1065,Z2229,Z3561,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1155 u31 31) u55 55),(R (R Z2299 u47 47) u61 61),Z3644⟩,⟨Z347,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨(R Z614 u92 92),Z1764,(R Z2907 u128 128),Z4007⟩,⟨Z809,(R u40 Z2019 40),Z3317,Z4085⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1192,Z2332,Z3719⟩,⟨(R u1 Z414 1),(R (R Z1495 u95 95) u125 125),(R u115 Z2679 115),Z3910⟩,⟨Z659,Z1854,(R (R Z2961 u123 123) u125 125),Z4031⟩,⟨(R u18 Z890 18),Z2109,Z3397,Z4109⟩⟩,⟨⟨(R Z270 u2 2),Z1248,Z2367,Z3773⟩,⟨(R u14 Z460 14),(R u90 Z1539 90),Z2749,Z3931⟩,⟨(R (R Z749 u31 31) u47 47),Z1898,(R u63 (R u59 Z3019 59) 63),Z4049⟩,⟨(R u18 Z985 18),(R u98 Z2154 98),Z3496,Z4129⟩⟩,⟨⟨Z328,(R u90 (R u82 Z1334 82) 90),(R (R Z2458 u47 47) u64 64),Z3827⟩,⟨Z541,(R u98 (R u65 Z1689 65) 98),(R (R Z2805 u86 86) u114 114),Z3972⟩,⟨(R u14 Z781 14),Z1958,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4067⟩,⟨(R (R Z1074 u81 81) u86 86),Z2236,Z3591,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4165,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1087 18),Z2262,Z3614⟩,⟨Z333,(R u59 Z1350 59),(R (R Z2482 u104 104) u128 128),Z3848⟩,⟨Z555,(R u34 Z1715 34),(R u127 (R u115 Z2843 115) 127),Z3979⟩,⟨Z786,(R Z2005 u104 104),(R (R Z3199 u61 61) u64 64),Z4074⟩⟩,⟨⟨(R u65 Z117 65),Z1178,Z2313,Z3668⟩,⟨Z374,Z1404,(R u115 Z2627 115),Z3897⟩,⟨(R u14 Z621 14),Z1799,(R u59 Z2914 59),Z4018⟩,⟨Z820,(R u40 Z2028 40),Z3325,Z4096⟩⟩,⟨⟨(R u1 Z213 1),Z1202,(R u14 Z2339 14),Z3739⟩,⟨(R u1 Z424 1),Z1502,Z2710,Z3917⟩,⟨(R Z666 u78 78),Z1874,Z2971,Z4036⟩,⟨(R Z941 u51 51),(R u34 Z2119 34),Z3458,(R Z4114 u107 107)⟩⟩,⟨⟨Z308,(R u90 Z1268 90),(R Z2380 u78 78),Z3800⟩,⟨Z513,(R (R Z1630 u31 31) u64 64),Z2756,Z3938⟩,⟨Z763,(R u40 (R u34 Z1906 34) 40),(R u63 (R u59 Z3037 59) 63),(R Z4054 u107 107)⟩,⟨Z1037,(R u59 Z2184 59),Z3536,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u18 Z1095 18),Z2268,Z3619⟩,⟨Z340,(R u59 Z1361 59),(R (R Z2487 u104 104) u128 128),Z3856⟩,⟨Z565,(R u98 Z1732 98),(R u127 (R u115 Z2850 115) 127),Z3985⟩,⟨(R u14 Z790 14),(R Z2009 u104 104),Z3221,Z4078⟩⟩,⟨⟨(R u65 Z127 65),Z1182,Z2324,Z3684⟩,⟨Z400,(R Z1418 u26 26),(R (R u115 Z2641 115) u123 123),Z3903⟩,⟨Z631,(R u98 Z1827 98),(R u59 Z2927 59),Z4022⟩,⟨(R Z824 u78 78),Z2064,Z3337,Z4100⟩⟩,⟨⟨(R u65 Z232 65),Z1228,(R u14 Z2344 14),Z3759⟩,⟨(R u65 Z443 65),(R u14 Z1510 14),(R (R Z2726 u55 55) u61 61),Z3924⟩,⟨(R u14 Z687 14),Z1881,(R u90 Z2995 90),Z4040⟩,⟨(R u115 Z963 115),(R u34 Z2131 34),Z3464,(R Z4120 u107 107)⟩⟩,⟨⟨Z315,Z1277,(R u127 Z2418 127),Z3808⟩,⟨Z522,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2779,Z3965⟩,⟨(R Z774 u95 95),(R u40 (R u34 Z1918 34) 40),(R u59 Z3074 59),Z4060⟩,⟨Z1044,Z2224,Z3543,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1151 u31 31) u55 55),Z2276,Z3637⟩,⟨Z344,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2539 u81 81) u114 114),Z3868⟩,⟨Z600,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2881 u55 55) u64 64),(R Z3995 u107 107)⟩,⟨Z796,(R u40 Z2016 40),(R (R Z3227 u125 125) u128 128),(R Z4082 u107 107)⟩⟩,⟨⟨Z139,Z1189,(R Z2328 u125 125),Z3703⟩,⟨(R Z405 u104 104),(R (R Z1470 u31 31) u61 61),Z2647,(R Z3907 u107 107)⟩,⟨Z656,(R u98 Z1840 98),Z2958,Z4026⟩,⟨(R u18 (R u1 Z836 1) 18),Z2077,Z3372,Z4104⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1234 u84 84) u86 86),Z2358,Z3764⟩,⟨(R u65 Z450 65),(R u90 Z1527 90),Z2745,Z3928⟩,⟨Z724,Z1892,(R u90 Z3004 90),Z4046⟩,⟨(R u18 Z974 18),(R u98 Z2145 98),Z3489,Z4124⟩⟩,⟨⟨Z319,(R u90 (R u82 Z1323 82) 90),(R Z2430 u107 107),Z3817⟩,⟨Z530,(R u34 (R u1 Z1666 1) 34),Z2793,Z3969⟩,⟨(R u14 Z778 14),(R u98 Z1948 98),Z3111,Z4064⟩,⟨Z1069,Z2230,Z3572,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1156,(R (R Z2300 u47 47) u61 61),Z3649⟩,⟨Z349,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3878⟩,⟨(R Z615 u92 92),(R Z1769 u51 51),(R (R Z2909 u104 104) u128 128),Z4009⟩,⟨Z810,(R u40 Z2020 40),Z3318,Z4086⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1196,(R u14 Z2333 14),Z3724⟩,⟨(R u1 Z417 1),(R (R Z1496 u95 95) u125 125),(R u115 Z2681 115),Z3913⟩,⟨Z660,Z1860,(R Z2962 u123 123),Z4032⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R Z2112 u107 107),Z3417,Z4110⟩⟩,⟨⟨Z277,(R Z1259 u26 26),Z2369,Z3774⟩,⟨(R (R Z483 u2 2) u26 26),(R (R Z1550 u78 78) u86 86),(R Z2750 u125 125),Z3932⟩,⟨(R (R Z750 u31 31) u47 47),Z1900,(R u63 (R u59 Z3024 59) 63),Z4050⟩,⟨Z1023,(R u98 Z2157 98),Z3498,Z4130⟩⟩,⟨⟨Z329,(R (R u90 Z1337 90) u92 92),Z2462,Z3829⟩,⟨Z543,(R u98 (R u65 Z1692 65) 98),(R u127 Z2834 127),Z3973⟩,⟨Z782,(R u40 Z1959 40),(R (R Z3121 u92 92) u123 123),(R Z4068 u107 107)⟩,⟨(R u18 Z1077 18),Z2240,Z3594,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4166,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1088 18),Z2265,Z3615⟩,⟨Z334,(R u59 Z1351 59),(R Z2484 u128 128),Z3849⟩,⟨(R Z560 u107 107),(R u34 Z1716 34),(R u127 Z2846 127),Z3980⟩,⟨Z787,(R Z2006 u104 104),(R (R Z3200 u61 61) u64 64),Z4075⟩⟩,⟨⟨(R u65 Z118 65),(R Z1179 u95 95),Z2315,Z3670⟩,⟨Z385,Z1411,(R u115 Z2630 115),Z3900⟩,⟨(R u14 Z622 14),(R u40 (R u34 Z1800 34) 40),(R u59 Z2915 59),Z4019⟩,⟨Z821,(R u40 Z2029 40),Z3327,Z4097⟩⟩,⟨⟨(R u65 Z225 65),Z1216,Z2341,Z3741⟩,⟨(R u1 Z426 1),(R u14 Z1503 14),(R (R Z2721 u55 55) u61 61),Z3919⟩,⟨(R Z669 u78 78),Z1875,(R Z2989 u26 26),Z4037⟩,⟨Z960,(R u34 Z2122 34),Z3460,(R Z4115 u107 107)⟩⟩,⟨⟨Z309,(R u90 Z1271 90),(R Z2381 u78 78),Z3801⟩,⟨Z517,(R (R Z1631 u31 31) u64 64),Z2757,Z3939⟩,⟨Z765,(R u34 Z1910 34),(R u59 (R Z3042 u51 51) 59),Z4055⟩,⟨Z1038,(R u59 Z2186 59),Z3538,Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1100,Z2269,Z3620⟩,⟨Z341,(R Z1362 u31 31),Z2488,Z3857⟩,⟨Z581,(R u98 Z1735 98),(R u127 Z2852 127),Z3987⟩,⟨(R u14 Z791 14),Z2010,(R (R Z3224 u125 125) u128 128),Z4079⟩⟩,⟨⟨(R u65 Z128 65),Z1184,(R Z2325 u125 125),Z3686⟩,⟨(R Z401 u104 104),Z1447,(R (R u115 Z2642 115) u123 123),Z3904⟩,⟨Z632,(R u98 Z1828 98),Z2946,(R Z4023 u107 107)⟩,⟨(R Z825 u78 78),Z2065,Z3339,Z4101⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1229 u84 84) u86 86),(R u14 Z2345 14),Z3761⟩,⟨(R u65 Z446 65),(R u14 Z1514 14),Z2733,Z3925⟩,⟨(R u14 Z692 14),Z1882,Z2997,Z4041⟩,⟨(R (R Z964 u81 81) u84 84),(R u34 Z2132 34),Z3465,(R Z4121 u107 107)⟩⟩,⟨⟨Z316,Z1280,(R u127 Z2422 127),Z3809⟩,⟨Z524,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2781,Z3966⟩,⟨(R Z775 u95 95),(R u34 Z1923 34),(R u59 Z3075 59),Z4061⟩,⟨Z1063,Z2227,Z3553,Z4143⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z1153 u31 31) u55 55),Z2294,Z3639⟩,⟨Z345,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3873⟩,⟨Z604,Z1746,Z2898,Z3997⟩,⟨Z797,(R u40 Z2017 40),(R u127 Z3260 127),Z4083⟩⟩,⟨⟨(R Z165 u2 2),Z1190,Z2329,Z3706⟩,⟨Z406,(R (R Z1471 u31 31) u61 61),(R Z2671 u51 51),Z3908⟩,⟨Z657,(R u98 Z1841 98),(R (R Z2959 u123 123) u125 125),Z4029⟩,⟨(R u18 (R u1 Z838 1) 18),Z2088,Z3378,Z4105⟩⟩,⟨⟨Z247,Z1235,Z2361,Z3765⟩,⟨(R u65 Z452 65),Z1530,(R Z2747 u125 125),(R Z3929 u107 107)⟩,⟨(R (R Z747 u31 31) u47 47),Z1893,(R u90 Z3007 90),Z4047⟩,⟨(R u18 Z981 18),(R u98 Z2148 98),Z3493,Z4125⟩⟩,⟨⟨Z320,(R u90 (R u82 Z1331 82) 90),Z2435,Z3823⟩,⟨Z531,(R u34 (R u1 Z1668 1) 34),(R (R Z2802 u86 86) u114 114),(R Z3970 u107 107)⟩,⟨(R u14 Z779 14),(R u98 Z1949 98),(R (R Z3118 u123 123) u128 128),Z4065⟩,⟨(R (R Z1070 u81 81) u86 86),Z2233,Z3582,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1158,(R (R Z2302 u47 47) u61 61),Z3661⟩,⟨Z352,Z1399,(R u115 Z2621 115),Z3879⟩,⟨Z618,(R u115 Z1778 115),(R (R Z2910 u104 104) u128 128),Z4011⟩,⟨Z811,(R u40 Z2021 40),Z3319,Z4093⟩⟩,⟨⟨Z194,Z1197,Z2335,Z3733⟩,⟨(R u1 Z420 1),(R (R Z1497 u95 95) u125 125),Z2690,Z3914⟩,⟨Z663,Z1866,(R (R Z2964 u123 123) u125 125),Z4033⟩,⟨Z917,(R Z2114 u107 107),Z3451,Z4111⟩⟩,⟨⟨Z300,(R u90 Z1262 90),(R Z2377 u78 78),Z3793⟩,⟨(R u90 Z488 90),Z1606,(R Z2752 u125 125),Z3935⟩,⟨Z751,Z1901,(R u63 (R u59 Z3025 59) 63),Z4051⟩,⟨Z1025,(R u98 Z2160 98),Z3500,Z4131⟩⟩,⟨⟨Z330,Z1341,Z2465,Z3830⟩,⟨Z544,(R u98 (R u65 Z1694 65) 98),(R u127 (R u115 Z2837 115) 127),Z3976⟩,⟨Z783,(R u40 Z1962 40),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4069⟩,⟨(R u18 Z1081 18),Z2241,Z3595,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4167,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1089 18),Z2266,Z3617⟩,⟨Z335,(R u59 Z1356 59),(R (R Z2485 u104 104) u128 128),Z3854⟩,⟨(R Z562 u107 107),(R u34 (R Z1729 u2 2) 34),(R u127 Z2847 127),Z3981⟩,⟨(R u14 Z788 14),(R Z2007 u104 104),(R (R Z3201 u61 61) u64 64),Z4076⟩⟩,⟨⟨(R u65 Z125 65),(R Z1180 u95 95),Z2320,Z3680⟩,⟨Z387,Z1412,(R u115 Z2633 115),Z3901⟩,⟨(R u14 Z628 14),(R u40 (R u34 Z1810 34) 40),(R u59 Z2916 59),Z4020⟩,⟨Z822,(R u40 Z2031 40),Z3328,Z4098⟩⟩,⟨⟨(R u65 Z226 65),Z1217,(R u14 Z2342 14),Z3756⟩,⟨(R u65 Z437 65),Z1504,(R (R Z2722 u55 55) u61 61),Z3922⟩,⟨(R u14 Z679 14),Z1877,Z2992,Z4038⟩,⟨(R u115 Z961 115),(R u34 Z2125 34),Z3462,(R Z4116 u107 107)⟩⟩,⟨⟨Z310,Z1273,(R u127 Z2411 127),Z3803⟩,⟨Z518,Z1646,Z2762,Z3963⟩,⟨(R Z771 u95 95),(R u34 Z1911 34),Z3071,Z4056⟩,⟨Z1039,(R Z2192 u47 47),Z3540,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1129,(R Z2271 u107 107),Z3632⟩,⟨Z342,Z1381,(R Z2512 u51 51),Z3861⟩,⟨Z596,(R u98 Z1736 98),Z2859,Z3990⟩,⟨(R u14 Z792 14),(R u40 Z2013 40),(R (R Z3225 u125 125) u128 128),Z4080⟩⟩,⟨⟨(R u65 Z129 65),Z1186,(R Z2326 u125 125),Z3694⟩,⟨(R Z402 u104 104),Z1453,(R (R u115 Z2645 115) u123 123),Z3905⟩,⟨Z633,(R u98 Z1829 98),Z2947,Z4024⟩,⟨(R Z827 u78 78),Z2068,Z3341,Z4102⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1230 u84 84) u86 86),Z2356,Z3762⟩,⟨(R u65 Z447 65),Z1515,Z2736,Z3926⟩,⟨(R u14 Z694 14),Z1886,(R u90 Z2998 90),Z4042⟩,⟨(R u18 Z971 18),(R u34 Z2134 34),Z3467,(R Z4122 u107 107)⟩⟩,⟨⟨Z317,(R u90 (R u82 Z1319 82) 90),(R u127 Z2424 127),Z3814⟩,⟨Z525,Z1659,Z2782,Z3967⟩,⟨(R Z776 u95 95),(R u98 Z1936 98),(R u59 Z3080 59),Z4062⟩,⟨Z1064,Z2228,Z3560,Z4145⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1154 u31 31) u55 55),(R (R Z2297 u47 47) u61 61),Z3641⟩,⟨Z346,(R (R Z1391 u92 92) u123 123),(R u34 (R u18 Z2557 18) 34),Z3874⟩,⟨(R Z612 u92 92),Z1751,(R (R Z2906 u104 104) u128 128),Z3999⟩,⟨Z808,(R u40 Z2018 40),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4084⟩⟩,⟨⟨Z172,Z1191,Z2330,Z3716⟩,⟨(R u1 Z408 1),(R (R Z1473 u31 31) u61 61),(R u115 Z2678 115),Z3909⟩,⟨Z658,Z1852,(R (R Z2960 u123 123) u125 125),Z4030⟩,⟨(R u18 (R u1 Z840 1) 18),Z2096,Z3385,Z4106⟩⟩,⟨⟨(R u14 Z262 14),Z1247,Z2363,Z3771⟩,⟨Z459,(R u90 Z1533 90),(R Z2748 u125 125),Z3930⟩,⟨(R (R Z748 u31 31) u47 47),Z1894,(R u90 Z3010 90),Z4048⟩,⟨(R u18 Z984 18),(R u98 Z2151 98),Z3495,Z4128⟩⟩,⟨⟨Z323,(R u90 (R u82 Z1332 82) 90),(R u40 Z2450 40),Z3826⟩,⟨Z539,(R u34 (R u1 Z1669 1) 34),(R (R Z2804 u86 86) u114 114),Z3971⟩,⟨(R u14 Z780 14),(R u98 Z1950 98),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4066⟩,⟨(R (R Z1072 u81 81) u86 86),Z2235,Z3589,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1161,Z2303,Z3663⟩,⟨Z353,Z1400,(R u115 Z2623 115),Z3881⟩,⟨(R u14 Z619 14),(R u115 Z1791 115),(R (R Z2911 u104 104) u128 128),Z4013⟩,⟨Z812,(R u40 Z2025 40),Z3321,Z4094⟩⟩,⟨⟨(R u1 Z195 1),Z1199,(R u14 Z2336 14),Z3735⟩,⟨(R u1 Z421 1),(R (R Z1499 u95 95) u125 125),(R (R Z2699 u84 84) u114 114),Z3915⟩,⟨Z664,Z1867,Z2965,Z4034⟩,⟨Z922,(R Z2116 u107 107),Z3452,Z4112⟩⟩,⟨⟨Z302,(R u90 Z1264 90),(R Z2378 u78 78),Z3794⟩,⟨(R (R Z507 u66 66) u78 78),(R (R Z1628 u31 31) u64 64),Z2753,Z3936⟩,⟨Z754,Z1903,(R u63 (R u59 Z3030 59) 63),Z4052⟩,⟨Z1027,(R u59 Z2173 59),Z3517,Z4132⟩⟩,⟨⟨Z331,(R u59 Z1345 59),Z2468,Z3832⟩,⟨Z546,(R u98 (R u65 Z1695 65) 98),(R u127 Z2840 127),Z3977⟩,⟨Z784,(R (R Z1984 u47 47) u55 55),Z3177,Z4070⟩,⟨(R u18 Z1082 18),Z2242,Z3596,Z4163⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
