import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2577049 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 1597518) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400875) (lf 53331750412305) (lf 3277107)) (node (node (lf 43432789794823) (lf 15436054630) (lf 43432789794823) (lf 43432789794823)) (lf 63225878470707) (lf 66526426882121) (lf 3309929)) (node (lf 100615985488019) (lf 101717040857240) (lf 7047274535) (lf 128653061865496)) (node (lf 157232243326990) (lf 127008023060679) (lf 133605831098546) (lf 16241680498))) (node (node (node (lf 2617368583) (lf 1015875) (lf 2617368583) (lf 2617368583)) (lf 3020251149) (lf 133605092925651) (lf 3408193)) (node (lf 11879456905) (lf 8929043885775664726162) (lf 121510733439179) (lf 3375481)) (node (lf 119309428007061) (lf 103366643761306) (lf 1049465172316979368) (lf 10469769244)) (node (lf 1400995) (lf 14027399367) (lf 1693419987324829752) (lf 126455514972206))) (node (node (node (lf 92919001391241) (lf 126458199326806) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 5704933397) (lf 3391821)) (node (lf 14161207443) (lf 12416622741) (lf 105180088500219139439820828) (lf 85771570872336)) (node (lf 102815008792731) (lf 35738222010417) (lf 68726792478765) (lf 117658348077086)) (node (lf 1026919682631073954) (lf 129207314768011) (lf 3178765) (lf 128655075131446))) (node (node (node (lf 13624500363) (lf 16241279072) (lf 13624500363) (lf 13624500363)) (lf 96218677297294) (lf 1540279456911474758) (lf 3539291)) (node (lf 30238247673863) (lf 101167352037526) (lf 133606435250403) (lf 9664659472)) (node (lf 8043618171440365453450) (lf 696397) (lf 1941681) (lf 1335360)) (node (lf 8486322021408760414342) (lf 15906480331) (lf 3490079) (lf 12483231802)))) (node (node (node (node (lf 1597575) (lf 14631329882) (lf 1597575) (lf 1597575)) (lf 129204361732267) (lf 14027399313) (lf 3408183)) (node (node (lf 87420906365063) (lf 16241328242) (lf 87420906365063) (lf 87420906365063)) (lf 92487031319405306755432466) (lf 66526963769417) (lf 3342701)) (node (lf 118208171532423) (lf 32439015923739) (lf 128108608643239) (lf 86871887822876)) (node (lf 10671595673) (lf 963880284776317062) (lf 66528306159669) (lf 1335420))) (node (node (node (lf 9597689991) (lf 786510) (lf 9597689991) (lf 9597689991)) (lf 7315267629) (lf 133604958691475) (lf 3522881)) (node (lf 1812111379) (lf 7852171315) (lf 120960977551514) (lf 3506553)) (node (lf 1269787) (lf 35738222026797) (lf 7315742763) (lf 128653330300956)) (node (lf 368681) (lf 14564335817) (lf 1711436585662906428) (lf 11677958190))) (node (node (node (lf 1006739467) (lf 14362312790) (lf 1006739467) (lf 1006739467)) (lf 3288719375) (lf 6241820693) (lf 3277139)) (node (lf 7748434236364146507923) (lf 9002857885867424759956) (lf 121510666338460) (lf 100065222246416)) (node (lf 102814874558603) (lf 175926223011888) (lf 15906726061) (lf 126454441230366)) (node (lf 100617059377319) (lf 1053962173196812426) (lf 3375385) (lf 12482773050))) (node (node (node (lf 9887797121271134789642) (lf 15436914790) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 35737416622097) (lf 119311441748167) (lf 3408225)) (node (lf 30238650327047) (lf 35737953558569) (lf 827491) (lf 10939990040)) (node (lf 12684861595) (lf 1679561) (lf 129757943038128) (lf 1335374)) (node (lf 3288670217) (lf 15906611405) (lf 3227941) (lf 639040)))) (node (node (node (node (lf 1335443) (lf 15435874371) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 63227757764691) (lf 3359035)) (node (lf 96217938911367) (lf 102816485367955) (lf 119311441666201) (lf 3482023)) (node (lf 7895918115861830975622) (lf 1414162721943142426) (lf 127558852821158) (lf 100066027552796)) (node (lf 10604478608) (lf 7047028807) (lf 112434528969722038816768052) (lf 11677491246))) (node (node (node (lf 11208351879) (lf 15704342606) (lf 11208351879) (lf 11208351879)) (lf 11879686315) (lf 133605361344659) (lf 3227973)) (node (lf 3422740499) (lf 4094074901) (lf 53332555817037) (lf 3375485)) (node (lf 32437673615379) (lf 68723839311925) (lf 130307900137643) (lf 10940039198)) (node (lf 1417379) (lf 1663051) (lf 3227907) (lf 13087719478))) (node (node (node (lf 9597722763) (lf 126458467762266) (lf 9597722763) (lf 9597722763)) (lf 11142049619144025096206) (lf 16443416787) (lf 3408215)) (node (lf 99516339658901) (lf 1396146674501730326) (lf 1585320401323098192) (lf 9664315408)) (node (lf 120407194820755) (lf 614467) (lf 876591) (lf 10604216350)) (node (lf 127005875314855) (lf 7315529805) (lf 3375389) (lf 117660227125306))) (node (node (node (lf 17043571204107) (lf 16242221170) (lf 17043571204107) (lf 17043571204107)) (lf 97318524526737) (lf 118761685926038) (lf 3539297)) (node (lf 100615582834835) (lf 66524816023605) (lf 1876195) (lf 10201071640)) (node (lf 14832345229) (lf 1876173) (lf 1666395641519816754) (lf 14631067738)) (node (lf 11879653543) (lf 5436465167) (lf 3162407) (lf 827456)))) (node (node (node (node (lf 1006706695) (lf 16241279043) (lf 1006706695) (lf 1006706695)) (lf 8633859947400709554314) (lf 63228026183699) (lf 3506491)) (node (lf 10035389090457605750796) (lf 133603213631667) (lf 1558296054712647754) (lf 3506547)) (node (lf 48932092846101) (lf 102816351084699) (lf 1908841) (lf 13087506460)) (node (lf 352291) (lf 5436416009) (lf 66528305946681) (lf 119858445107246))) (node (node (node (lf 13356032135) (lf 119861129461846) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 8929206034056095482002) (lf 3162439)) (node (lf 5570453523) (lf 12685058227) (lf 68725718605853) (lf 3506557)) (node (lf 50031738740763) (lf 103916399665309) (lf 1062978719843958954) (lf 10603724830)) (node (lf 1876137) (lf 99740291179273090748661770) (lf 3449251) (lf 12214599734))) (node (node (node (lf 11476787339) (lf 14630748250) (lf 11476787339) (lf 11476787339)) (lf 96768768688294) (lf 16443482325) (lf 3359067)) (node (lf 17044108140563) (lf 100617327796375) (lf 1585320401323098192) (lf 9664503824)) (node (lf 120409073868947) (lf 1663171) (lf 1648375744579616814) (lf 12215148598)) (node (lf 127005338427527) (lf 7315496973) (lf 3359007) (lf 15369453626))) (node (node (node (lf 43433863553039) (lf 1876092) (lf 43433863553039) (lf 43433863553039)) (lf 11879686289) (lf 53332287348821) (lf 3342691)) (node (lf 118208171548823) (lf 66524279021593) (lf 1892455) (lf 119856968712216)) (node (lf 17044242358287) (lf 43435608825863) (lf 133605898215603) (lf 15436374118)) (node (lf 12416589993) (lf 12322785372643846045710) (lf 3359023) (lf 16241279040))))) (node (node (node (node (node (lf 1138823) (lf 14362001475) (lf 1138823) (lf 1138823)) (lf 90068884478223274941366282) (lf 53331750395921) (lf 3309875)) (node (node (lf 43433863667727) (lf 133056611369066) (lf 43433863667727) (lf 43433863667727)) (lf 63225610002451) (lf 66526426882073) (lf 3342697)) (node (lf 118208171532435) (lf 101717040758936) (lf 57731273252903) (lf 133051108442136)) (node (lf 10671579287) (lf 118210990497927) (lf 2007157) (lf 983075))) (node (node (node (lf 2617434119) (lf 1597564) (lf 2617434119) (lf 2617434119)) (lf 7315234859) (lf 118211795902611) (lf 3440961)) (node (lf 7674638247921714299016) (lf 8929061900174174208146) (lf 120410684874907) (lf 3408249)) (node (lf 14563877001) (lf 102816283967642) (lf 1925227) (lf 10469810204)) (node (lf 1466531) (lf 14564270279) (lf 68727329235005) (lf 128654538260526))) (node (node (node (lf 900812294652502150) (lf 128657222615126) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288719403) (lf 6241853525) (lf 3359055)) (node (lf 12013756563) (lf 16443187381) (lf 121510733455517) (lf 86871082516496)) (node (lf 120407194837147) (lf 1441187618913452080) (lf 68726792233005) (lf 119857371365406)) (node (lf 1368103) (lf 1053962173263995074) (lf 3457297) (lf 133053121708086))) (node (node (node (lf 7453250302387237781643) (lf 983136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1450033) (lf 1540279456911474710) (lf 3244381)) (node (lf 47832447000599) (lf 100617260679318) (lf 8634112179769926238370) (lf 9664692240)) (node (lf 1286173) (lf 11953940565911115726914) (lf 1908945) (lf 1335363)) (node (lf 1384489) (lf 13758980237) (lf 3522847) (lf 12483264570)))) (node (node (node (node (lf 1204363) (lf 786499) (lf 1204363) (lf 1204363)) (lf 129205167038635) (lf 114912656949392) (lf 3424567)) (node (node (lf 96216999387271) (lf 16241361010) (lf 96216999387271) (lf 96216999387271)) (lf 102816619602099) (lf 66526963769369) (lf 3244399)) (node (lf 118209782210711) (lf 1414163272303001642) (lf 128108608413863) (lf 10469269532)) (node (lf 10671595665) (lf 1035937878814244998) (lf 68727329415221) (lf 100067235512366))) (node (node (node (lf 11208302727) (lf 827470) (lf 11208302727) (lf 11208302727)) (lf 4094009357) (lf 133605361377491) (lf 3547567)) (node (lf 3422724115) (lf 4094107701) (lf 120410617757850) (lf 3539321)) (node (lf 32437673631771) (lf 35738222026781) (lf 59930565173323) (lf 133051376877596)) (node (lf 434221) (lf 15638077641) (lf 1711436585126035516) (lf 102266795671606))) (node (node (node (lf 1812062219) (lf 14630518874) (lf 1812062219) (lf 1812062219)) (lf 3154468903) (lf 7852433429) (lf 3293523)) (node (lf 10182981059645284720658) (lf 1499191) (lf 121510666272924) (lf 102264245534736)) (node (lf 120407060603019) (lf 175926222979120) (lf 1067481769849749676) (lf 128653464518686)) (node (lf 96218610196615) (lf 1679437) (lf 3490073) (lf 12482797626))) (node (node (node (lf 95118293082253) (lf 15704342629) (lf 95118293082253) (lf 95118293082253)) (lf 35737416605713) (lf 119311441649815) (lf 3440993)) (node (lf 47830836371463) (lf 35737953558553) (lf 860261) (lf 95667712540696)) (node (lf 14832345243) (lf 1745097) (lf 1990771) (lf 14362001443)) (node (lf 7046832169) (lf 8707854109071898132620) (lf 3260709) (lf 14362001472)))) (node (node (node (node (lf 1597587) (lf 15436636262) (lf 1597587) (lf 1597587)) (lf 129204361715851) (lf 63228026216531) (lf 3391803)) (node (lf 711647915559436422) (lf 133603213615283) (lf 119311374647496) (lf 3359091)) (node (lf 7896026202252887867526) (lf 103916399648939) (lf 1044962122311188646) (lf 102265050841116)) (node (lf 10604445840) (lf 4899528713) (lf 112434676543674628493180980) (lf 13087653934))) (node (node (node (lf 13355835527) (lf 16241279054) (lf 13355835527) (lf 13355835527)) (lf 12684992683) (lf 8043744303020015894674) (lf 3260741)) (node (lf 5570224147) (lf 7852236853) (lf 68725987057755) (lf 3391869)) (node (lf 50029859659795) (lf 35738221912093) (lf 129207851638955) (lf 95668115193886)) (node (lf 1482915) (lf 50033081294923) (lf 3293443) (lf 12214452278))) (node (node (node (lf 11476770955) (lf 128657491050586) (lf 11476770955) (lf 11476770955)) (lf 97318524510351) (lf 14832836821) (lf 3424599)) (node (lf 117108525703317) (lf 1396146124410372118) (lf 193520556802136) (lf 117657408552976)) (node (lf 102815008776331) (lf 680003) (lf 843855) (lf 11677319203)) (node (lf 127004935774343) (lf 5436448781) (lf 3391773) (lf 119859250413626))) (node (node (node (lf 17043571204103) (lf 983141) (lf 17043571204103) (lf 17043571204103)) (lf 11879702701) (lf 118761685827734) (lf 3162467)) (node (lf 118207768879251) (lf 35737953443865) (lf 1908965) (lf 13087473688)) (node (lf 14832607389) (lf 1026937276964864194) (lf 1666395641519685682) (lf 786467)) (node (lf 12416524455) (lf 5302214727) (lf 3309863) (lf 1876032)))) (node (node (node (node (lf 1543577607) (lf 16241942642) (lf 1543577607) (lf 1543577607)) (lf 8633913990596238000266) (lf 102157552558725185994768402) (lf 3522875)) (node (lf 10035389090457605750792) (lf 133602945163411) (lf 1558296054712647706) (lf 3539315)) (node (lf 10330573028832560988180) (lf 846779546229620890) (lf 13282128667113555558440) (lf 10469621788)) (node (lf 417827) (lf 7047159881) (lf 1693419988130267224) (lf 11677728814))) (node (node (node (lf 7305658333200028598407) (lf 14362083414) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992653) (lf 1744981) (lf 3342663)) (node (lf 14161191059) (lf 12148170901) (lf 68725987057749) (lf 3539325)) (node (lf 85232590957988797898440714) (lf 103916399599773) (lf 129758144315562) (lf 10603749406)) (node (lf 1482925) (lf 129207314784459) (lf 3514795) (lf 12214640694))) (node (node (node (lf 13624270987) (lf 827488) (lf 13624270987) (lf 13624270987)) (lf 792729753094504590) (lf 14832803989) (lf 3391835)) (node (lf 17044108140551) (lf 828762948696850582) (lf 1859683) (lf 126453501706256)) (node (lf 120409073868939) (lf 1728707) (lf 1941737) (lf 12482723875)) (node (lf 127005875298439) (lf 100344827939109294114947084) (lf 3408159) (lf 126456320278586))) (node (node (node (lf 25840603750411) (lf 128658296356966) (lf 25840603750411) (lf 25840603750411)) (lf 11879653521) (lf 53332287348809) (lf 3178857)) (node (lf 100615582834823) (lf 101717107974297) (lf 7047274595) (lf 10201333784)) (node (lf 1288046537603203086) (lf 56630687899719) (lf 134156727894226) (lf 15704342563)) (node (lf 15637815465) (lf 1712209) (lf 3211569) (lf 983104))))) (node (node (node (node (node (lf 1204359) (lf 14362894422) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 53331750363153) (lf 3326259)) (node (node (lf 87420906365067) (lf 15704457322) (lf 87420906365067) (lf 87420906365067)) (lf 92484965266054652776169490) (lf 66526963769429) (lf 3244397)) (node (lf 118209782145171) (lf 101716906541208) (lf 6913024071) (lf 10201530392)) (node (lf 10671579279) (lf 127007083520135) (lf 68727597867123) (lf 1335416))) (node (node (node (lf 4764917767) (lf 14362001486) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 133605361361107) (lf 3473729)) (node (lf 1204243) (lf 1482805) (lf 120960977617098) (lf 3424633)) (node (lf 14564139161) (lf 1548349) (lf 7315742819) (lf 15369207836)) (node (lf 1859747) (lf 15638012103) (lf 1711436585663037532) (lf 133052584837166))) (node (node (node (lf 900812294652559497) (lf 133055269191766) (lf 900812294652559497) (lf 900812294652559497)) (lf 26941189316623) (lf 7852466261) (lf 3457359)) (node (lf 14161240211) (lf 12685058197) (lf 121510733389981) (lf 9663963152)) (node (lf 102814874558611) (lf 1441187618913452080) (lf 13429720636300764741676) (lf 10603986974)) (node (lf 30239724216359) (lf 981896882577490058) (lf 3178773) (lf 12214796342))) (node (node (node (lf 15944059559947) (lf 1015904) (lf 15944059559947) (lf 15944059559947)) (lf 35737416622125) (lf 1540279456911376406) (lf 3318163)) (node (lf 30238650327059) (lf 1515577) (lf 8929260084949279064226) (lf 85772107743256)) (node (lf 10478164998020038606868) (lf 1646787) (lf 1908913) (lf 1597603)) (node (lf 3288670247) (lf 14832771277) (lf 3178789) (lf 548928)))) (node (node (node (node (lf 1335435) (lf 1597536) (lf 1335435) (lf 1335435)) (lf 129204227498123) (lf 1728595) (lf 3506487)) (node (node (lf 96217938927759) (lf 1015928) (lf 96217938927759) (lf 96217938927759)) (lf 100617462112403) (lf 66526426767385) (lf 3285391)) (node (lf 118209782145159) (lf 1414163272303001626) (lf 127008828350631) (lf 10940022812)) (node (lf 10671562897) (lf 1646665) (lf 68727597867093) (lf 102266258800686))) (node (node (node (lf 13355786375) (lf 1876046) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 120410953375891) (lf 3178821)) (node (lf 5570207763) (lf 3825639445) (lf 1810525) (lf 3187075)) (node (lf 50029859676187) (lf 68723839311931) (lf 130307900334283) (lf 10469965852)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 3162371) (lf 12214337590))) (node (node (node (lf 2885902347) (lf 14630559834) (lf 2885902347) (lf 2885902347)) (lf 3154468879) (lf 14564368595) (lf 3342675)) (node (lf 10182981059645553156114) (lf 1396146674501828646) (lf 121510263619740) (lf 9664200720)) (node (lf 120409073885339) (lf 1597507) (lf 876647) (lf 133051511095326)) (node (lf 127005338443943) (lf 7315497035) (lf 3522841) (lf 13087752250))) (node (node (node (lf 774704907479523466) (lf 15705350250) (lf 774704907479523466) (lf 774704907479523466)) (lf 35737416572945) (lf 118211661586583) (lf 3490145)) (node (lf 47832447049751) (lf 66524816023607) (lf 893029) (lf 100065759117336)) (node (lf 12684861589) (lf 1876169) (lf 64329148424243) (lf 14362632278)) (node (lf 3825541129) (lf 5436465227) (lf 3309861) (lf 14630469696)))) (node (node (node (node (lf 873787397950750854) (lf 15704342595) (lf 873787397950750854) (lf 873787397950750854)) (lf 129205167022219) (lf 50033618214931) (lf 3440955)) (node (lf 783705509597364358) (lf 133602810945683) (lf 119311240331416) (lf 3391859)) (node (lf 1253401) (lf 103916399648923) (lf 127558852591782) (lf 10469507100)) (node (lf 10470228112) (lf 5973352521) (lf 134706483601589) (lf 11677581358))) (node (node (node (lf 11208417415) (lf 983118) (lf 11208417415) (lf 11208417415)) (lf 15906218155) (lf 8929188018558074372242) (lf 3293509)) (node (lf 3422773267) (lf 7852171285) (lf 53332555816989) (lf 3416479)) (node (lf 32437673615371) (lf 68723839311917) (lf 129758144512202) (lf 100066161770526)) (node (lf 1417385) (lf 50032947060747) (lf 3326211) (lf 117659958689846))) (node (node (node (lf 13624254603) (lf 133055537627226) (lf 13624254603) (lf 13624254603)) (lf 97318524477583) (lf 16443449557) (lf 3490135)) (node (lf 954862087519273109) (lf 101717107957927) (lf 193520556802128) (lf 119856431841296)) (node (lf 120407194820747) (lf 811075) (lf 843823) (lf 11678277678)) (node (lf 100617059360903) (lf 7315628109) (lf 3490077) (lf 12483035194))) (node (node (node (lf 25840603766799) (lf 1876088) (lf 25840603766799) (lf 25840603766799)) (lf 11879702697) (lf 118211594469526) (lf 3228003)) (node (lf 87421443301511) (lf 66524816023593) (lf 1941733) (lf 10201186328)) (node (lf 8117414155484147122316) (lf 1630279) (lf 1666395090623021106) (lf 1335392)) (node (lf 11342766217) (lf 5302214671) (lf 3244331) (lf 15435874368)))) (node (node (node (node (lf 2617319431) (lf 983107) (lf 2617319431) (lf 2617319431)) (lf 8633913991695749628042) (lf 102158438020455122562727954) (lf 3350935)) (node (lf 114908697059465) (lf 133603213598867) (lf 1558296054712582170) (lf 3309941)) (node (lf 10330573028832560988168) (lf 103366643826858) (lf 15638257865) (lf 117658213859356)) (node (lf 811043) (lf 5973286921) (lf 1693419988130267192) (lf 11677769774))) (node (node (node (lf 22541666230281) (lf 14362124374) (lf 22541666230281) (lf 22541666230281)) (lf 15906349229) (lf 5973385299) (lf 3162443)) (node (lf 10403111059) (lf 16443154611) (lf 68725987057741) (lf 3383707)) (node (lf 87421711769747) (lf 103916332482716) (lf 129207784521898) (lf 13087522846)) (node (lf 1876141) (lf 120410282221707) (lf 3547567) (lf 15369420854))) (node (node (node (lf 11476885643) (lf 15435874400) (lf 11476885643) (lf 11476885643)) (lf 96768768688270) (lf 1761367) (lf 3440987)) (node (lf 30238650343447) (lf 101167352135846) (lf 106993846205060452603936802) (lf 128652524994576)) (node (lf 6862900449933387776138) (lf 1859779) (lf 15906709681) (lf 12483584058)) (node (lf 6715398561535624495238) (lf 14027432139) (lf 3440927) (lf 128655343566906))) (node (node (node (lf 43432789794827) (lf 133056342933606) (lf 43432789794827) (lf 43432789794827)) (lf 1466419) (lf 66526963769431) (lf 3211625)) (node (lf 118207768879239) (lf 101717107875993) (lf 57731273482279) (lf 15369175064)) (node (lf 157232243359766) (lf 56630687948871) (lf 134156727894194) (lf 15704809578)) (node (lf 15637881001) (lf 53331750412365) (lf 3244337) (lf 1015872))))) (node (node (node (node (node (lf 1335431) (lf 14630469699) (lf 1335431) (lf 1335431)) (lf 96218878664843) (lf 14027432081) (lf 3359031)) (node (node (lf 96216999387275) (lf 15704490090) (lf 96216999387275) (lf 96216999387275)) (lf 92487031301390908245950482) (lf 66526426865689) (lf 3309933)) (node (lf 100615985488007) (lf 1531963) (lf 128108608643271) (lf 10201563160)) (node (lf 87421510402190) (lf 127008023044231) (lf 66528306159701) (lf 1015843))) (node (node (node (lf 4765048839) (lf 14630469710) (lf 4765048839) (lf 4765048839)) (lf 3288702989) (lf 120410819158163) (lf 3506497)) (node (lf 1543675923) (lf 3825639475) (lf 120960977617050) (lf 3449251)) (node (lf 7969822186296669536392) (lf 35738222026805) (lf 7315742795) (lf 126454307012636)) (node (lf 368675) (lf 13490512009) (lf 1711436585663037500) (lf 11677925422))) (node (node (node (lf 1138699) (lf 14362280022) (lf 1138699) (lf 1138699)) (lf 3288719399) (lf 5973385237) (lf 3162451)) (node (lf 14161436819) (lf 16443220149) (lf 121510666338508) (lf 95667175669776)) (node (lf 120407060603027) (lf 175926223011896) (lf 15906726093) (lf 15369224222)) (node (lf 88859811084653856798556166) (lf 1053954476615417994) (lf 3277077) (lf 12214829110))) (node (node (node (lf 42332338626571) (lf 15435874405) (lf 42332338626571) (lf 42332338626571)) (lf 35737416622121) (lf 1540278906820018198) (lf 3375457)) (node (lf 47830836371475) (lf 35737953558581) (lf 8929278099347788546210) (lf 86871619387416)) (node (lf 10478164998020038606860) (lf 1745091) (lf 1712305) (lf 639011)) (node (lf 3825606697) (lf 15906513101) (lf 3195173) (lf 1597504)))) (node (node (node (node (lf 1597579) (lf 1876163) (lf 1597579) (lf 1597579)) (lf 102816082649227) (lf 50033618231379) (lf 3522871)) (node (lf 96217938911371) (lf 133602945179827) (lf 119311441764505) (lf 3309935)) (node (lf 6715326495144419672198) (lf 1414163272302936090) (lf 127558852821190) (lf 95667980976156)) (node (lf 10537345169) (lf 5436416071) (lf 68727597867061) (lf 11677466670))) (node (node (node (lf 10134610055) (lf 15435874382) (lf 10134610055) (lf 10134610055)) (lf 7315234829) (lf 133605092909203) (lf 3195205)) (node (lf 1812127763) (lf 7852204085) (lf 53332555817045) (lf 3219847)) (node (lf 50031738724379) (lf 68723570860061) (lf 130307900334251) (lf 10469998620)) (node (lf 1384611) (lf 15638012041) (lf 3187075) (lf 12214362166))) (node (node (node (lf 5033385995) (lf 15369715802) (lf 5033385995) (lf 5033385995)) (lf 3154436111) (lf 14832804051) (lf 3359063)) (node (lf 99516071190675) (lf 1396146674501828630) (lf 53332555800657) (lf 9664225296)) (node (lf 102815008776339) (lf 581699) (lf 876623) (lf 10604183582)) (node (lf 100616656707719) (lf 6241787981) (lf 3244315) (lf 12482887738))) (node (node (node (lf 1171471) (lf 16241279077) (lf 1171471) (lf 1171471)) (lf 11215841098488869093392) (lf 118761685926086) (lf 3514795)) (node (lf 87421443301523) (lf 66524279136281) (lf 958565) (lf 102264782405656)) (node (lf 12684861581) (lf 1745101) (lf 1666395641519816786) (lf 14630469667)) (node (lf 7046897705) (lf 5436465223) (lf 3326245) (lf 786496)))) (node (node (node (node (lf 1105927) (lf 15705071722) (lf 1105927) (lf 1105927)) (lf 6862972516324592599178) (lf 63227757748243) (lf 3473723)) (node (lf 1187857) (lf 102816619585683) (lf 1794139) (lf 3424627)) (node (lf 48929945346057) (lf 103916399583387) (lf 127008761233574) (lf 10469531676)) (node (lf 319523) (lf 7047094345) (lf 134705476960436) (lf 117659421818926))) (node (node (node (lf 13355901063) (lf 1015886) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 8929206032956583854226) (lf 3342661)) (node (lf 5570256915) (lf 12416622771) (lf 68725718605901) (lf 3441021)) (node (lf 50029859659787) (lf 68723839311901) (lf 129758144512170) (lf 102265185058846)) (node (lf 1482921) (lf 50033081278475) (lf 3350935) (lf 119858981978166))) (node (node (node (lf 10403045515) (lf 14630715482) (lf 10403045515) (lf 10403045515)) (lf 96218744414351) (lf 14564368533) (lf 3539287)) (node (lf 1237015) (lf 101717107957911) (lf 193520556769360) (lf 9664462864)) (node (lf 120409073901723) (lf 1630403) (lf 647215) (lf 12214255651)) (node (lf 127005875364007) (lf 6241755149) (lf 3522845) (lf 12483076154))) (node (node (node (lf 43432789811215) (lf 1015909) (lf 43432789811215) (lf 43432789811215)) (lf 11879702673) (lf 1777753) (lf 3309923)) (node (lf 100615985504407) (lf 66524816023577) (lf 2007269) (lf 117657945423896)) (node (lf 1302559) (lf 47834058006599) (lf 134706483716307) (lf 15435874339)) (node (lf 15637749927) (lf 5302181903) (lf 3309867) (lf 15704342592)))) (node (node (node (node (lf 1543626759) (lf 1597560) (lf 1543626759) (lf 1543626759)) (lf 3288703019) (lf 120410953392339) (lf 3375425)) (node (lf 11879456911) (lf 6863008549520194945170) (lf 1558295504352788506) (lf 3252619)) (node (lf 14563877013) (lf 103366643826842) (lf 15638257833) (lf 119857237147676)) (node (lf 1368227) (lf 7047028745) (lf 1693419988130136120) (lf 15369355310))) (node (node (node (lf 92918464454791) (lf 15369683030) (lf 92918464454791) (lf 92918464454791)) (lf 8707709976289488486540) (lf 6241820755) (lf 3342667)) (node (lf 12013723795) (lf 12685090997) (lf 68725987057693) (lf 83572547584016)) (node (lf 87421711769739) (lf 103915929829532) (lf 1941613) (lf 10603839518)) (node (lf 1876149) (lf 129206375243915) (lf 3383707) (lf 126456051843126))) (node (node (node (lf 13624369291) (lf 15704342624) (lf 13624369291) (lf 13624369291)) (lf 96768768655502) (lf 48934106587159) (lf 3490139)) (node (lf 47830836387863) (lf 101167352135830) (lf 106994141370980030466244642) (lf 133050571571216)) (node (lf 8043492070650799079562) (lf 630857) (lf 1941713) (lf 524323)) (node (lf 8486285992611741450374) (lf 14832738507) (lf 3473695) (lf 133053390143546))) (node (node (node (lf 25840603750407) (lf 15436021862) (lf 25840603750407) (lf 25840603750407)) (lf 63225878454323) (lf 53332287348761) (lf 3228009)) (node (lf 118209782161559) (lf 101717040857256) (lf 7047274567) (lf 126454038577176)) (node (lf 157232243359758) (lf 98531217785703672605851654) (lf 134156727763122) (lf 16241279011)) (node (lf 8560118009301034123400) (lf 53331750412361) (lf 3162419) (lf 639043))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1762447c3a906e5 0x224630f85d98d7a 0x122c37f489382fa 0x225e4488348912b) (w 0xc7a44cc13902f9 0x16f4314489b817a 0x217244ec34b0c53 0x189a44ac87f112a)) (q (w 0x227e2f0834b0b76 0x188c450c6a70d49 0x2296270850e9147 0x17e2453c49106e5) (w 0x1a9c33545f98d7a 0x135c455c6a51153 0x199a457c59f115b 0x1af435048b18bb2))) (q (q (w 0x22d617b859e9167 0x184245bc8b109ad 0x22e633386118d7a 0x6b431a86650bd9) (w 0xd2a45ec3631177 0x5f245fc59f1146 0x22cc30348c1916e 0x230e17282de9167)) (q (w 0xb8a462c42b0949 0x231e14d85810a1a 0x5fc2f1c5bd0bc5 0x232e10085369193) (w 0xb7a466c21104c1 0x75417048cf8532 0xa6418e48d181f6 0x23561ba846091a7)))) (q (q (q (w 0x235e14e814f063d 0x236639982110e6d 0x129a46dc0fd08e5 0x4e40bf48dd82a2) (w 0x14540fe82dc91bf 0x76428a48e183a2 0x68c14e801491c7 0x17fe35685fe91cb)) (q (w 0xa1e0d682870bca 0xb32473c10b030d 0x11542bd48e985da 0x1482475c42108e2) (w 0x165a476c3a50a16 0xac02148ef8586 0x23c61d0838a8087 0x23ce12e805b0a75))) (q (q (w 0x23d610482730a92 0xa7a47bc0dd0301 0x184430f48f9856e 0xd1c47ec30b11f7) (w 0x17740c048ff865a 0x198c34f86309203 0x1442260c4c106c6 0x22440c0466383ae)) (q (w 0x1ad433449038692 0x241e26a89058d66 0x2426402876d0029 0x1d64485c08f0029) (w 0x1ea2486c78b0f62 0x242e3c488231216 0x19b22dfc5bf0d61 0x2446313890f8cde))))) (q (q (q (q (w 0x1a44322491389aa 0x16e62dc860a8c8b 0x22c426a491585a2 0x1acc35a8620922f) (w 0x5248dc3491233 0x196248ec1470296 0x247e33386598d7a 0x184a490c5bb0c31)) (q (w 0x248e2ed86138d6a 0x1f4a490c9210cbd 0x24763e6875d123a 0x1dc640487710029) (w 0x24740a681450292 0x249632c86b0923b 0x52493c9130691 0x52494c7891046))) (q (q (w 0x523b0c7e70ec2 0x523bac775101a 0x17aa3aec7cd0eba 0x32c0d685c70d1a) (w 0x229e24788a69257 0xd22496c42b08dd 0x4c0ae492f9222 0xd6c2524931801e)) (q (w 0x1af4303493386b2 0x24d645982d08c0f 0x187a49bc8a30b3d 0x9f418649398c0e) (w 0x24f62dd860c9277 0x194a49fc5e105a2 0x250e2ee89418d4e 0x1af4327494588ca)))) (q (q (q (w 0x17724a3c6a10c9f 0x24f416949498b72 0x1d6400a494b8bc2 0xbb442347598f62) (w 0xb8a4a6c7eb0f6a 0x11f43e2494f83ae 0x199a4a8c7b90f6a 0x1ad435949538c9e)) (q (w 0x17862dd85e092ab 0x1ee43f782ed10c5 0x16ec33684d492af 0x20fc3b681c08b77) (w 0x1db631683628cdb 0x1e2643c87890381 0x16de0d685b70bdd 0x17be1b182ad1175))) (q (q (w 0x13c445dc4f70af9 0xc7c02e831c92b3 0x2576216847092b7 0x257e0cf81a305c5) (w 0x61a4b0c21104b1 0x25960a98963811e 0x259e1ab835b08e9 0x524b4c2110a75)) (q (w 0x138429b496b8186 0x190e35e864292db 0x160232dc6b50cb5 0x178c0bd496f89c2) (w 0x104c24d417b8cae 0x73428f851492e3 0x182c353890092e7 0x24064a281808c17)))))) (q (q (q (q (q (w 0x9824bac1d70a29 0x154c39f497783ae 0x153c3a549798e92 0xcac397497b8e7e) (w 0xcdc3d4497d865a 0xcdc443497f8e1e 0x155c3f449818e52 0x145a4c2c78f1307)) (q (w 0x6024c3c35706ba 0x1e4c00a4989913e 0x257c00a498b8eaa 0x154c420495f92ce) (w 0x1da400a498d904a 0x4b442547699002 0x13dc2bd498f8e42 0x83c12e499189e2))) (q (q (w 0x123c21184709327 0x77e0cf81de891f 0x2656078829705bd 0x265e3cb847d0f4d) (w 0x1c8443284b91095 0x266e11e853a9333 0x6dc180499d8466 0x1a9c34b43018606)) (q (w 0x1a4a34bc6150607 0x267e30f86bd8d7a 0xd1a4d0c173067d 0x24642d449a39232) (w 0x1a5435a8608934b 0x16fe2df8692934f 0x22ac26c46938b52 0x152e27a854a89b3)))) (q (q (q (w 0x26a615b82bf063d 0x26ae1a388fb0619 0x17944d6c6ad0b59 0x16724d7c1ad0002) (w 0x161c2cf49b18a32 0x26ce245859e8b0f 0x1a524dac5850e9d 0x1af435046958d6a)) (q (w 0x221417687f6936f 0x26d64da87509373 0x16b62d785ad0001 0x16822d7c5850ae5) (w 0x86a4ddc2d11166 0x26f6130825f0462 0x9824dfc44f0999 0x26f64de819f0342))) (q (q (w 0x270617582ed0e09 0xd1c4e1c8fb061d 0x1e2c176878e938b 0x27260ab84a6938f) (w 0x26ca2dec5bd0c35 0x122c26c861b85de 0x69427884e489b3 0x26ce30886b089cb)) (q (w 0x17c29e49cb861a 0x272c2d449cd80ba 0x16402d853c9397 0x274601c825e939f) (w 0x1ce24e9c21104b9 0xbb440f49d585da 0x56425349d78fce 0x8cc11b825c93b3))))) (q (q (q (q (w 0x27760f8825c93b7 0xc8a4efc2810619 0xd6c25549e182ae 0x1ab432349e386b2) (w 0x18f24f2c62d0c8f 0x161441b463d8d5a 0x144e28c851293cf 0x1fea4f4c27d05bd)) (q (w 0x10ac25549eb85de 0x27be197871493db 0x11d249ac9350b39 0xdca4f8c0350072) (w 0xf7c25349f388a6 0xbbc17087ac93eb 0x114c25349f785ca 0xa043d649f986e6))) (q (q (w 0x27f60da830493f7 0x15ca4ffc44f06e5 0x84c13046938d26 0xb7c0f981de9403) (w 0x52501c2e303bf 0x18b2374c6f30dd2 0x18b61b18001135a 0x524d6c2c70b2d)) (q (w 0xa6417141af835e 0x281e14c8322940b 0xe22271c4f109c5 0x24bc2694a098746) (w 0x13241b784ca925f 0x132e21584708993 0x15ea505c8a711b5 0x10942538a0d88b2)))) (q (q (q (w 0x11d41d18470941f 0xf6411788bc9423 0x16ac17882f50896 0xd1c0b281670b52) (w 0x8be30f85d10d62 0x12aa509c8b109a5 0xa642c049f593ea 0x285e28684e4942b)) (q (w 0x5fa50cc28d05bd 0x286e196830d1246 0xf601e82f90239 0xbe61d983b70c59) (w 0xece19b812d045d 0xeae1d583a10a29 0xc3a1dbc4e10af5 0x182c1674a1d9246))) (q (q (w 0x287e19b83468c17 0xc7a49bc937068d 0x14cc1914a2182ae 0x135a511c1570956) (w 0xc72512c46512a6 0x5fa513c2bd058e 0x1dc2008a29916e 0x28b6095817c9457)) (q (w 0xd641b9841f0789 0x28c6259849c945f 0x134a4eec9dd04c1 0x28ce24d891f923e) (w 0x197c2b7866f0d31 0x16d430e863e8cbf 0x15f231fc0010772 0x15240e04a358532))))))) (q (q (q (q (q (q (w 0x24f432a4a378b2a 0x28e62a987a0927b 0x25260be8949059d 0x28ee3d085530f29) (w 0x194e32988a909a5 0x22a623189430301 0x2516076894502f9 0x144251ec215140d)) (q (w 0x29060e88a3f8a3e 0x134a521c3ff09ad 0x1acc35a8a458cd2 0xb82524c5a5148f) (w 0xd8a525c1cf05fa 0x74c51f46378c6e 0xe42884a4d8382 0x28de0da8a36949f))) (q (q (w 0x13842bd8595149a 0x294e07f86ea94a3 0x195252ac9190b55 0x85447246558cde) (w 0x29661c5846e94af 0x296e3388629143d 0x11c2307c62b0c1d 0x287a52ec46f006e)) (q (w 0x296c2694a5f8c4e 0x2986197830c94b7 0x70c0e882d30f15 0x15240e0851f0a22) (w 0x169435986b50c12 0x14fc3cf87550966 0x160c238879b01ae 0x160413e84550b2a)))) (q (q (q (w 0x28ec270857b0f52 0x147c1c4850e8d67 0x1e643598a370382 0x1d543cf8a510f26) (w 0x28ec270857b0b2a 0x129402f896a8d67 0x160422c86b3141e 0x28ec2708a510af6)) (q (w 0x1ace3c9879f0eaa 0x5fa4b5ca5d14b1 0xdca458c4d51162 0x1e7c3c986b30a8e) (w 0x160415e85968d67 0x29462708a378af6 0x5f252cc9070b55 0x199434e4a6381da))) (q (q (w 0x164e1b185930c6a 0x118a532c1f905c1 0xb7a533c66b1282 0x85c29e4a698182) (w 0x29b60e8851094d7 0x1262318c63106c5 0xe41c44a6f923e 0xc7a538c50f0a22)) (q (w 0xf145354a73858e 0xe240ee851694d7 0xa3c1498a6b0006 0x1384538851f0382) (w 0x109421084510afa 0x1d542a4854706e6 0x138435987930f3e 0x160c2d446b39476))))) (q (q (q (q (w 0x29d609c849c94d7 0x11bc23a80ff0929 0x18d631a836294ef 0x1baa53cc2f7068d) (w 0x11dc245847101e6 0x27964f2836294f7 0xb3a53ec15b0955 0x1841e24a7f81da)) (q (w 0x294a540c5370a6a 0x294e3c789c705ee 0x1684451c8a3068d 0xc64188878c9507) (w 0x9f41008a0f0252 0x265c28c859a950b 0x2a1e3d3879314e2 0x1a9435386151509))) (q (q (w 0x30c00a8a5d150e 0x160c3c98755141e 0xf142bd84550b02 0x1e6c1b780610f26) (w 0x1acc270853512da 0x26cc2d446a59476 0x1e7c3528a368d4f 0x24da352ca3b09c2)) (q (w 0x1dc0bf475585ee 0x2a1601c82e29477 0x10a272c35d09c9 0xd5c50b404383ea) (w 0x138e0d284e283eb 0x772151c1a30545 0xd6c21941dd833e 0x139e0d284e68867)))) (q (q (q (w 0xa821c4c3570711 0xd6c21b42a18346 0x85e0d08216886f 0x86210dc1a10435) (w 0xd641e242198342 0x10d61ad8434878b 0x78221cc35b0871 0x13cc47641e1833e)) (q (w 0xe2e1ab838a91db 0x23ba14fc1a3053d 0x13dc2cb48ef89ee 0x8760d0821c8b2f) (w 0xf0a1e3c359078d 0xd641e443c386b2 0x148627985208793 0x282247cc1a311f1))) (q (q (w 0x11644d64a0986ae 0x80e0cc8202935b 0xee228dc4eb0a35 0x13bc2c843b986a2) (w 0xa260cd82888b23 0x1512142c19b0509 0xd4c20e454589da 0x106e1a9841a883b)) (q (w 0xdfa0e3c197038d 0x67426e437f869e 0x6760ce84de89bb 0x2802247c0f3091d) (w 0x3ec52544df811e 0x23c61ab88f09403 0x27da143c19b050d 0xd4431f49f785ee)))))) (q (q (q (q (q (w 0xbe61a882f88c7f 0x250bc0071499 0x16d400045b38b66 0x62d880008b6b) (w 0x6b22d8c5e50359 0x17a40d645e58bce 0x17a62f581ac8bcf 0xd8a0d6c5ed0359)) (q (w 0x18cc1b145eb8c5e 0xf6e32083da86c7 0x15622f6c68b0ab1 0x1ad42e945598d1e) (w 0xf6e35a83da8ba7 0x172a2e1c6910b85 0x19bc2ea45cb8cde 0x173631585cc8bab))) (q (q (w 0x19ca2ebc62b0bad 0x1ab431c462b8d5a 0x17c635685f08c5f 0x17aa2f2c6af0bc9) (w 0x1a7c33a45eb8d5e 0x18e634f867e8c67 0x179a000c69f0001 0x1a7c31845e78d3e)) (q (w 0x17a634685e88c63 0x192a1b1c68d06c5 0x19942d946418cca 0x18d633286348b67) (w 0x16d2302c61d0c09 0x67c00a45b58c3a 0x6ce0d98014833f 0x520d2c1a50029)))) (q (q (q (w 0x68c00a41a18342 0x6c60d880148347 0x5230ec7630029 0x1de400a464b8e62) (w 0x19be3c080148ccb 0x52339c70d0029 0x1df400a46758f0a 0x1e00381c0802b)) (q (w 0x702006c00d0381 0x1d940e040118022 0x13761aa84dc8383 0x13720cec3550339) (w 0x13a40ce44dd89d2 0x13a61ae84e2833b 0x23b2273c4f109cd 0x13dc4d6467f83ee))) (q (q (w 0x6961ae81a48d17 0x70230ec34d0c39 0x1cf432541c1901e 0x199640986648c97) (w 0x19ca337c81b0cdd 0x207c33a46738e32 0x5640b80148ceb 0xa7a346c4f5142d)) (q (w 0xe1c219468f83b6 0x2982348c0c70346 0xb5c47c469f825e 0x3400381a285af) (w 0x1abe19583468d5b 0x1ad621980c70af9 0x1c3600280c11405 0xc8c18f82330431))))) (q (q (q (q (w 0x180e2d986028e63 0x1d8e2cf894708c5 0x16023b2c44f1419 0x1e8a228c57d08a2) (w 0x39c2da47798a9e 0x16da3bec18101d6 0x249424e4781866a 0xcbc25c812f0b56)) (q (w 0x86602c82188f0b 0xd2246ac40d11a9 0x1c4c548ed84c6 0x15fa47cc00d0022) (w 0x40416f4925881a 0x76c4c549ad8536 0x285e2c1857a941b 0xbe2525c38708e9))) (q (q (w 0xbe624d849d0832 0x16923b1c0e30ec5 0x255424c856f0a56 0x1a7c2b6849a8a57) (w 0x246c2d44a4d8b52 0x246e2c284b9066e 0x67a530c0e308c5 0xbbc3b14a898062)) (q (w 0x151431a86868ec7 0x602546c22d1517 0x19f428d4a8f80ee 0x12e44d24a918bca) (w 0x14142b749a5943e 0x2a560ab84a89527 0x11c452e80bd1315 0x1294253805f152f)))) (q (q (q (w 0x167a54dc41f1533 0x18fa54ec2cf0ada 0x25542d343cd879a 0x12e40978a4c953f) (w 0x1c36063870c949b 0x11d232fc65f0931 0x1e7c47c4aa18066 0x11841f784d091f3)) (q (w 0x197432d89410cd2 0x13444a984609547 0x2a8c24c83ed07e6 0x2a960f7851a9547) (w 0x11c2553c4131545 0xfd40bf4aa981f2 0x2ab626d85749557 0x103429a83b10931))) (q (q (w 0x1512557c6a509c2 0x2ac62d285a9045a 0xbe60bf801f05f1 0x143a559c6850a89) (w 0x226255ac3810a3a 0x28c217cc13905f2 0xbf447c4aab9556 0xc7c16f82a50676)) (q (w 0x16d4074878b050a 0x35c3c6827d0e1e 0x15c4094812d026e 0x1af40bf818105f2) (w 0x1aec35885e30cb2 0x106455487331562 0x19dc26e865f081a 0x18d431b86850c02)))))))) (q (q (q (q (q (q (q (w 0xfc41fe863106c6 0x1d4c3c8879d07da 0xa162a984770a9e 0x103452e8a7b1315) (w 0xc8413e82150ae6 0x1cca17cc477063e 0xbe409481411556 0xc944bf832d0f1a)) (q (w 0x196435e89550b52 0x19c433386690bc6 0x1ea42c2828509aa 0x121424586eb0f1e) (w 0x1e8c3d389970912 0xd7c55842858a9e 0x16dc34186890a36 0x167c11681ef0556))) (q (q (w 0x22842d285a90b36 0x1344334866b12aa 0x9f426e857085f3 0x294c2db82df0cf2) (w 0xcc40f782e5138e 0x16a42cd859f045a 0x1af44aa88a10b4a 0x134c33386690cd6)) (q (w 0x1e5c3c787a90b0a 0x154c2a78285154e 0xa163d387530f3a 0xa1420cc4b30f51) (w 0x18062708ab4850b 0x1e94359865f9472 0x236a344c54f0f46 0xefc4c588db870e)))) (q (q (q (w 0x154c3d084e10a6a 0x1a94210842f06e6 0x1e8c3d2879f0f26 0x11dc24586eb0a9e) (w 0x153c3d1865f0d12 0xa143d389970f4a 0x1e8448f8aae877f 0x1e941df86890aa6)) (q (w 0xa143d2865f050a 0x294451c465f8ef2 0x1e943cf86b306d6 0x1e5c551840d050a) (w 0x1a263bc83bf0cbe 0x2a042a984e10f41 0x125c3c986a506d2 0x1de4551840d0f4a))) (q (q (w 0xa1432f87970d12 0x138429a4285877e 0xa1620c8284877f 0x107220cc3810a29) (w 0x2ce23084650166 0x197e359851d1149 0x52c344c3c10951 0x28dc218898b11f3)) (q (w 0x1acc32f836b070a 0x153c3d184e10f3e 0xffc4f280b28d67 0x1094352491f87de) (w 0x25fe3cf879306e6 0x229421883851315 0x25fc1b5851d146e 0x25b41df80610776))))) (q (q (q (q (w 0x1ea425f870f0d66 0x1e8c256879f09c2 0x2a942cf46b38a9e 0x19f445689e58b36) (w 0x23243994a538bd6 0x279409481430d56 0x17ac206867d094e 0xfbc1f883ff08c2)) (q (w 0x232625687910f3a 0xb841e081471419 0x103406b84a5094e 0x2792506c46108ca) (w 0xddc2f5c5eb0cfa 0x167c17289c7141a 0x22b43d087910f3a 0x265c3cb84ad1192))) (q (q (w 0x1e9c3d28585097a 0x1acc3d484bf0e1e 0x1e842a787a30f32 0x17aa33ec2850aa6) (w 0x193c33586a11486 0x12f42c2867d1282 0x1e7435987a50f52 0x1e844cb87a70f22)) (q (w 0x19f614287990aa6 0x19f633e84bb0f51 0x15c42b780b90835 0x17ac35086bd0d67) (w 0x23263b686470b0a 0x271e21586010d49 0x18d4464867709b9 0xeec4538a969193)))) (q (q (q (w 0x1e4c25284a70782 0xeec29a4a0d8f3e 0x27c428a4a978a8e 0xf040a3898b070e) (w 0x15a2551c4a5094e 0x28ac11886c7080e 0x50c0a68733042e 0x14ec254805d0252)) (q (w 0x107c1b985470776 0x22b42cd85191546 0x1c3c464838d07fe 0x1e4c25f84bd0b0a) (w 0x12b43c8879d0f3e 0x1e8c4e387a508ba 0x1e642a987a10a9e 0xa143d387a90976))) (q (q (w 0x52c4c546c78cfa 0x22b625284a9085a 0x282a464c10d1495 0xf041b9898b0702) (w 0x2a8e3cf87930776 0x10b455188db1159 0x1e843d18a0d1536 0x12fc38785530a9e)) (q (w 0x1bac23b84ad0f32 0xa1433e87a90916 0x2a6233ec7a70d8e 0x255455846c78856) (w 0x18c42f586850d46 0x18e434246318b0a 0x1a8431ccab113ca 0x1184328864f12aa)))))) (q (q (q (q (q (w 0xffc1fe86310822 0x16142a7855307de 0x153c2a9858505f2 0x1d4c3c8879d0f52) (w 0xbe633e87970f4e 0x154c2f58947123d 0x1a0a208c3fd07fe 0x8b415581ef0b6e)) (q (w 0x16a42cd859f13ca 0x193c4aa86a10b4a 0x294420684610ca2 0xfbc2a984110876) (w 0x194c48f441187fe 0x1e7c1fe84110b1a 0x1e9c3a987910f3a 0x153c3d187a90f2e))) (q (q (w 0x1e8417c87a50cfa 0x2a42208c2850aa6 0x8b415581ef071a 0x16a42cd859f150e) (w 0x1e9c3a9879d0b4a 0xeec4bf46318f42 0x229432f851d077e 0x18c42068a168ca3)) (q (w 0x193c4aa88a108c2 0x134433386690cd6 0x13843cb84110f52 0x153c3d1865106ea) (w 0xbe43d285530f42 0xbe614287990cfa 0x19ac4aa88a10c71 0xff426985850cd2)))) (q (q (q (w 0xd84359441187fe 0x18ac34284dd1562 0x6b42d885e70c82 0x167c11681ef0556) (w 0x22842d485a50b36 0x19a433586bd12aa 0x161420884d10cce 0x1e9422e87530f3a)) (q (w 0x1e842a787a3138e 0x1e9c3d487990aa6 0x27b40a584cc83df 0xbe433e81ee8557) (w 0x291c2d441ef850a 0xd1c48884d285f3 0xcbc14089ca86c3 0x52c0ad870f0f1a))) (q (q (w 0xf043c584ab0252 0x11c452e898b01fe 0x122c375847714f6 0x16fc35944118b0a) (w 0x1a1c32384dd1562 0x134631a876d0cee 0x136c2b785bb0d31 0xf2c1fe8373156a)) (q (w 0x1044206841f09a2 0x1e743cf87930a46 0x121423e84890f22 0x1de427c85850f32) (w 0x1a1c55844118f4a 0x104451c44d18c6a 0xda41b582aa8823 0x1de421586a50782))))) (q (q (q (q (w 0x1b1c53d8a5d1316 0x11dc33e84110856 0x7bc1428799132e 0x118a0f7c7a90f4e) (w 0x1040ff428581ae 0x76c1c285168083 0x145c1d285108557 0x16ee53384d28823)) (q (w 0x165a2dfc32b125d 0x12fc2694631858e 0xefc1ef8a808c73 0xe1c239464189c2) (w 0xc8415c82a08ca3 0xc8233ec3230cbf 0x524190468780c2 0xb7a363c2150d4b))) (q (q (w 0x4a449d46eb8186 0x10ca3a9c4a70afe 0xeca3bcc3c50016 0x7bc3cd43b38972) (w 0x1e361e384a883df 0x13523c9c29905b9 0xb941a3479b897e 0x131426183728f3b)) (q (w 0x179c2fa82028987 0x1e8608486508f3f 0x1e8e25f832f14b1 0x1444287803903b9) (w 0xb8415b82a28f4f 0x41c0ed88ad85c6 0x105c0738466923f 0x251e0868650882f)))) (q (q (q (w 0x223e22983e5111d 0x129a4bfc32d068d 0xcb41a4498b828e 0xc8406182a0932f) (w 0x103455449c7863a 0x283614b82e29397 0x16a250bc32d125d 0x82c18e4a399346)) (q (w 0x10c42c04a598532 0x29ee14c831e94cf 0xd1a543c1570641 0x1ad42bd4a998662) (w 0x67431585b08d6b 0x29361978a4c833b 0x18fc31d835f06fd 0x9402780af0b6a))) (q (q (w 0x118c23084990936 0x18ee11a821686bf 0x179613785e50bf5 0x17ee3b6863d0771) (w 0x12a2530c47f14c1 0x941bf4a9b8986 0xd7a012c46308c2 0xf4426a435f8826)) (q (w 0x27a64f4857086ff 0x16a2482c9050b51 0x22ac2694aa38b0a 0x2aae48e84a6954b) (w 0x602557c12902fd 0xa9c1434ab181da 0x18d434e8590956f 0xace15984450b23))))))) (q (q (q (q (q (q (w 0x1a76217810508e1 0xace2d582b30b49 0x19c255cc42f08e1 0xdbc249489d913a) (w 0x14fc2b44abb86d2 0xa741914abd8b56 0x27fe1ef89fe957f 0xd7a560caa50b41)) (q (w 0x134c333864f0cb2 0x7be0f7879486bf 0x17aa3cac47d09ad 0x1a8426b859b072e) (w 0x10c44c545eb8cce 0x2b1622684369587 0x1452563c1890929 0x18bc0124ac983e2))) (q (q (w 0x2b3649d857e9597 0x1182567c41308c5 0x161449b4ad18826 0x2b56472831e95a7) (w 0x182a490c921061d 0x1440364ad781ba 0x2b6625f82f880a3 0x2b6e01a80c1033d)) (q (w 0x84412f81d909c5 0x135425f87c689c7 0x189c48787b30802 0xd240c686c90f72) (w 0x2b7e25987c695bb 0x2b861908325125e 0x2b8e29d856104b9 0x153c3c587c10426)))) (q (q (q (w 0x1eca572c7b30aae 0xf04573c7c10a9e 0x1eca572cae515d3 0x2bb64868aeb8aae) (w 0x24bc570832d0f55 0x1f1c29d84b300be 0x84c12e82630ac2 0x155c2a7878b0f82)) (q (w 0x2bc62598a1695df 0x1eca579c2130a75 0x2bb457287b715de 0x227426b4ae58eb2) (w 0xc8257ac2f715db 0x2b44954af7841e 0x89c08c8447055a 0x59c0b2849b03ce))) (q (q (w 0x175c32c83470692 0xcac33886670c52 0x1bb44e5849a8233 0x2544117848b0cb2) (w 0x13541ca87c70f8a 0x12d457284770232 0x1c443d587b70656 0x4a409f815302aa)) (q (w 0x1d643dd87570f5e 0x10345548950855b 0x24ae23b86590936 0x89c1e984470bdd) (w 0xd240b3816503ce 0x24ac30f85d1068e 0x1eec3ab87af025e 0x87c1874447872a))))) (q (q (q (q (w 0x15c09e87588ba3 0x24ae13487ac8bdf 0x12b425984a90f6d 0x2be62ab878a9397) (w 0x2bf60488afb8f66 0x24ba52dc4bf14b5 0x1eaa57fc337097e 0x25b410082110616)) (q (w 0x9ac29f87c3050e 0x16ac2c7858503ce 0x12fc56c8a1f0692 0x2afa580c7bb066e) (w 0x16143d587c30422 0xbdc1a3859f065a 0x1c442f781890dda 0x16f44aa88a11602))) (q (q (w 0x19c4334866b0c52 0x1f144a8840109ae 0x1f043df87b90f8e 0x29422e854f0aa6) (w 0x1b243d98afd121a 0x17be575878b011a 0x235e3e188d70f55 0x235a2f7c5ef0f59)) (q (w 0xd1c2c28325065a 0x62437682f70b3e 0x25544508b010e22 0x19a433586290b7a) (w 0x1f143e384d70ce2 0x1efc2a787c10f5a 0x23436484010aa6 0x1d6405287b30f72)))) (q (q (q (w 0x235e3c58091011e 0x1614259890709a1 0xdcc3e187b70796 0xe04211842f085a) (w 0x1224242847308e2 0x100408188d708ee 0x154c36487590f7e 0x23404780910a9e)) (q (w 0x1ef43d8878b0f66 0x17bc3da87bb0f5e 0xf2e3dc87c50f8e 0xc94196831f0f55) (w 0xf2e57583ca89a3 0x287c2f7c2f70f89 0x12fc26986710c52 0x62c37687110f5a))) (q (q (w 0x3e437648d7831a 0x24361088322920f 0x241a50fc32b0691 0x241e3e289510916) (w 0x1ee257ec4e10a79 0xcbc2d54b01896a 0xc3c100825c9607 0xd1a583c78b160b)) (q (w 0x235a584c6290bde 0x1bb43e387c50916 0x1b243dc88d7831a 0x24ac2de8b069617) (w 0x134c2df867104c6 0x46426a45bf8656 0x2c0419585bf088e 0x1c440ca87b70f56)))))) (q (q (q (q (q (w 0x1d5c09e8151029e 0x25c09483cb0f76 0x10043d941199616 0x1efa2dfc4d5088f) (w 0x2c1e3d98b018aa6 0x60c23b89510ca2 0xa1a586c119055a 0xc34135826d0552)) (q (w 0x1f1c1968a170b52 0x1eac51984150826 0x2c2c09487bb0282 0x19a44aa86710b7a) (w 0x32a50bcb0d09a6 0x2b6415a85ad0b8a 0x5945198415081e 0x19c42eb816700ca))) (q (q (w 0x4543e3833709a6 0x1ed450b8711032a 0x25c09487570f5e 0x46415680171616) (w 0x103452540cb961a 0x1ecc2a98a330f7e 0x60c0948b0d0196 0x32e56f8119055a)) (q (w 0x12fc18788b90b7d 0x1e2c12e82010f8e 0xcac56e82631256 0x50c3d58711032a) (w 0xf2c06587b702ae 0x1eb458580970252 0x29544cb40cb8f72 0x19c2a183da8233)))) (q (q (q (w 0x17a420e84b7076a 0x171c32385ad06c6 0x2b42c280cd0b8a 0x167c1c982b50882) (w 0xf408e811b08c6 0x19ac2e6864f1142 0x289433886670cd2 0xbdc223847f09ae)) (q (w 0x6540b187c70f8a 0x1eec3ab87af012e 0x1ed400b87ad01ae 0x61c07a86ed0212) (w 0x1b2201ec3cb0196 0xf63dc803d11ae 0x1eda033c2150645 0x1ee425684b311ba))) (q (q (w 0xf2c06581870182 0x1eb406584d0815b 0x1bb423f87b4855b 0x19c215ac0ef0206) (w 0x2b415684d31612 0x2fc15a86ed0f8e 0xf2c065818701de 0x2b92056c7b90f5a)) (q (w 0x1ee41e58187120e 0xf43d680cb015a 0x2b62a787c0807b 0x1f0410785510f15) (w 0x1eac0a486c70642 0xc9419b832d0e22 0x1f0429f8af28197 0x155c2a785ab0f16))))) (q (q (q (q (w 0x135433489550196 0x184411742ad8f66 0x15a2117c12b061e 0x10c1b483af0a96) (w 0x1eac1178711031e 0x83c10382130146 0x97c3e2820100a6 0x1b24043827704ba)) (q (w 0x1ebc3d9840107fe 0xf439a87bb0eae 0x10e15683fb0196 0x14e24582f706c1) (w 0x1ecc4e5804315f1 0xcec19c800c845f 0x4e438887ab0642 0x2ba43db8a31025a))) (q (q (w 0x7c41a4861f0cb2 0x1e2c12e826104c6 0xec402d806115d6 0xf439a87bd045e) (w 0x52c3db40cb8196 0x8be25f84b30e22 0x17c117804315f5 0x4d42da40438196)) (q (w 0xbc454c40cb8262 0xd1c15785a8845f 0x99c2d842ad8662 0x270c4cb42af84ca) (w 0x5c47242b5865a 0x8a42d887c30b5a 0x16a42d581e70b0a 0xc841918325068e)))) (q (q (q (w 0x1eec3ab87af0f62 0x18a43348955055a 0x14cc13043938ce2 0x16ca1d7c1d90a2e) (w 0x6b21dac133026e 0xc8a1e5c26504ce 0x103e19083db8572 0x1ef4008800d0eb1)) (q (w 0x11062c2856e882b 0x111e3e384b30f71 0xcd434182f50b6d 0x8bc2d489e50b3e) (w 0x19ac31489551142 0x1eb426986710cd2 0x11dc3dd87570b0a 0x1efc45287c3071a))) (q (q (w 0x1f043e383a30aa6 0x1f143dc83ad0a9e 0x12ec2008a52896f 0x1b243dc8553097a) (w 0x11dc3dd87af04ee 0x12dc2ab878b071a 0x1f0c3e387c50b0a 0x1efc2a787c1114a)) (q (w 0x13461d683a30aa6 0x1c4402b81470365 0x12fc12e89cb082a 0x1ee4297852d039a) (w 0x238c2a4850f0a2a 0x111c3db84d10ad2 0x1efc3c587c7096e 0x153c2a985570f82))))))))) (q (q (q (q (q (q (q (q (w 0xea41d183ad0f62 0x1c20a44478f66 0x1154226857a896f 0x138454b837309a3) (w 0x16fe259835e8a87 0x155c3c5808715dd 0x2b822f4c7ad0f72 0x4cc09b82110726)) (q (w 0x237c0bf87ab0252 0x155c3c5803d0e6a 0x134c33885e30f8a 0x1ee43d687c70966) (w 0x29d410887aa8267 0x4cc03783f504ba 0x134c33386590bd2 0x1f1c01e87350966))) (q (q (w 0x155c3c582770f72 0x12fc1728a388727 0x1c4419e897d0592 0x51c06184150f56) (w 0x1d641048211039a 0x1f1c1d7825d04be 0x134a2f4cae90f5a 0x176433385eb097a)) (q (w 0x16142f4806f02fe 0x129425387c30252 0x9dc1c987b70a86 0x1eec3d787bd0f62) (w 0x1cd4573844708ee 0x115c229843b007a 0x154c3df844d08aa 0x1f1c3e285570f16)))) (q (q (q (w 0x4ca21dc7b30f72 0x4a425387b70086 0x10ec36480771456 0x1ecc3e387ad0f72) (w 0x2b9c23b8453089a 0x1d6221dc03d0e6a 0x17a607980fd0086 0x8543d980770265)) (q (w 0x4e41d887ab0a76 0x11d42068a330932 0x124c24a87ad0bd2 0x10ec1b98ae70a8e) (w 0x19643d887bd088e 0x1cd425984d30cce 0x11022f5c477007a 0x150c54b87c309b6))) (q (q (w 0x199c35e85eb0f6e 0x1efc23b840109ae 0x11d420687c50aa6 0x1f1c24a87ad0bd2) (w 0x1ef41b987b30926 0x10ec2238ae70f62 0x17ae045825e8a87 0x10b428480430eb2)) (q (w 0xe4c2b487b7152e 0x11d42a186c904ee 0x11dc24984950bd2 0x155c3c585530f7e) (w 0x1ecc3d687c70a8e 0x1ef4223843b06e6 0x10e3dc8ae70f62 0x4cc23a842d0f6d))))) (q (q (q (q (w 0x84c03b85e90eb2 0x12543e387ad11c6 0x158c29d87350926 0x1efc2238477007a) (w 0xdbc2ab878b0aa6 0x101c36483dd07ce 0x28aa21dc0430f72 0x1edc39a84938272)) (q (w 0x17a61968aa28a87 0x1eda46bc4b3154d 0x11dc252840b0726 0xdcc2268043111e) (w 0x1ec43de84470876 0x129c0378aae920f 0x19c43db825d0bc6 0x143c26b83930a66))) (q (q (w 0x158c39a87b90816 0xfec23b803d0ace 0x154c3df8043111e 0xdcc22685570f16) (w 0x1ec43de84470876 0x8441904043920e 0x10e02187b28877 0x972483c4e109a1)) (q (w 0x10c573492b84e6 0xf9e1f3853a8087 0x84c4ee81e104c1 0x285e19680529397) (w 0x7d2529c4b309a5 0x14a42d34a558ad6 0x24162c2890494eb 0x2a6625480c50949)))) (q (q (q (w 0x240603780df1201 0x1cd2553c27704bd 0xc8409481411456 0xcdc3d587110422) (w 0x18a41a48997064a 0x1b2420084d70ce2 0x2abe13182770f5a 0x25543db84b30b49)) (q (w 0x135c0948669094e 0xb2256ec4011456 0x51c0ac80c3067a 0x7343ac84150602) (w 0x29c42888387114e 0x12942538ae90a5a 0x2b7436483930f6e 0x241c39a87c30b0a))) (q (q (w 0x15a401e853f0a92 0x10c23b87c7155e 0x154c3df854f0f82 0x1f143d985570f16) (w 0x113422a845708a6 0x1ec43de844706e6 0xe2401989d0867b 0x167c17b86ed114e)) (q (w 0x11dc48387c30b0a 0x1efc2a787c10086 0x111c1b987c50aa6 0x1e2c13b87b10f7a) (w 0x135c45587b30aae 0x102c1fd87c708ee 0xcf619e87ad088e 0x1f0c1c9c32d15a5)))))) (q (q (q (q (q (w 0x1bb447587ad13ee 0x28243d588a708d6 0x97c12c80330422 0xcf4557850b0a0e) (w 0x1ef43d883730f8e 0x1f04021844708ee 0x1e2c2a987bf0a9e 0xcf63e287b30aae)) (q (w 0x1edc109806f0265 0x141c54b853704be 0x154c3df85690a16 0x1f042a385570f16) (w 0x2abc3e341338a9e 0x1f042ab878b0266 0x12942a141338a9e 0x25a436487ab007a))) (q (q (w 0x4cc44783dd080e 0xcf42a38abb08d2 0x10c23b87bd0f62 0x155c3c5854f0f82) (w 0xf12021c7b90f66 0x14f4099c53707c2 0x10563de84b6867b 0x299a223c29d063d)) (q (w 0x11563d8875911ca 0xc72234c1cd04b1 0x5fa235c3210186 0x2b6c23944b7825a) (w 0x70c4dd450788de 0x14b628785170a32 0x15ba2a1c1c304c1 0xf74205478b936e)))) (q (q (q (w 0x26de4fa89f8911f 0xcfa4ddc9c30691 0x2aee11b8aaf8572 0x68a56ecac508e5) (w 0xaf414f4adf817e 0xe2a570c5810af6 0x11d42388ae58746 0x1602577c42d15d3)) (q (w 0xaf42c04af38856 0x160257cc42b0af6 0x2bee2158af9053e 0xb82584c20f0cf9) (w 0x67c1304b0b83ae 0x7dc0ee4b0d8342 0x13320eec50f0a2e 0x18ec29a4b0f87d2))) (q (q (w 0x1a5c2b9463b8a7a 0x2c4614085728d2f 0x2c4e1d8853f0a75 0x18a58ac2810599) (w 0xe942394b1782e2 0x181c1664b19875a 0xcc5724b1b8c3e 0x145a572c47508e2)) (q (w 0x26da58ec0310066 0x259c23a84710702 0x2c7e1c08472936f 0x11c2590c47708e5) (w 0x265a591c42308a6 0x4044844b2584d2 0x113c2544b27820e 0x44a594ca7d086a))))) (q (q (q (q (w 0x22d2089c0030016 0x2b7a45ac5830906 0x2cae17082dd020e 0x15fa596c44f0869) (w 0x161442c4b2f8182 0x14dc1f0853c9663 0x1e404186c287c3 0x1cfc03a86d080f3)) (q (w 0x3b4231407980f2 0x1cfc095871a9667 0x152429b4b358f9e 0xc1c481dc966f) (w 0x3b43054b39878a 0x1fa404187389677 0x2cfe2d985f6967b 0x21c400680070cdd))) (q (q (w 0x34003875c9683 0x67c12c4b438fb2 0x70400680070342 0x96402b8a88968b) (w 0x445a14a8984ba 0x2d1e0a983209687 0x2d125a4c46b1511 0x2d241904b458022)) (q (w 0x1c006864a9693 0x2d2e3a380110e8e 0x1c00680110ec1 0x11444774b4d8fe6) (w 0x2443b04b4f8afa 0x3bc0a7818696a3 0x23c04881b296a7 0x2d460478b5096ab)))) (q (q (q (w 0x1d82552caa50b3d 0xbfa5abc14f02a6 0xb560f982b705aa 0x145a17fc4110711) (w 0x13842884b5989c2 0x2d7615f831c96b7 0x2d7e0fc81f304b1 0x2d8625589f5078d)) (q (w 0x2d8e10289db0641 0x1cba5aec2b716b9 0x1b925b2c4b3096a 0x1be25b3c72d0916) (w 0x2ba25b4c8570916 0x2440c34b6b885e 0x2d825b7c10916db 0x278c5b781a1085a))) (q (q (w 0x2dc6108820f02ae 0x257a5b9c5851549 0x7541714b758216 0x2de620084d696ef) (w 0x257a5bdc4b31465 0x2df608580850112 0x21625bfc095030d 0x2d965b2871f097e)) (q (w 0x20ca5c0c4010dc1 0x194c5674b8393ce 0x2e16108833c8ca7 0x24925c3c2110a79) (w 0x2d944cc4b898b06 0x111c062857e9333 0x2c740ec825e9717 0x2c6e58d8344971b))))))) (q (q (q (q (q (q (w 0x2e3e017803504bd 0xb8416e8b9195be 0x9d41398b4a9727 0x2e5e2a4853a972b) (w 0x14d25ccc209166d 0x102a5cdc53700c2 0x16410d4b9d86de 0x7cc0da8b5f04be)) (q (w 0x155c3994b9f83f2 0x2e8e2ab873e9743 0x129a5d2c40906e5 0x12cc3a14ba7829a) (w 0xeb41d188a49753 0xa7c005863a9757 0x147c28881d1039a 0x14f411a8a571696))) (q (q (w 0x295e270873d077e 0x85c51fc1cd147d 0x2eb603084e11696 0x26dc1e2836f146d) (w 0x8243d383a50712 0x30c05f8bad036a 0x1406382950536 0xe9603084e10e8e)) (q (w 0x28da5d6c1fd05c1 0x1d1c1e2836f0d22 0x1a46270873d00c2 0x2eb45a582091741) (w 0x10942bd8595053e 0x29c434883bb06e6 0xe1c1c28039006e 0x1d1c39e83a50c96)))) (q (q (q (w 0xe96030873f09c2 0xe94183855711b1 0x1421943a58e7e 0x10bc32546918712) (w 0xeec34848d9870e 0x10c43254bad86e6 0x2eb41b483851502 0xe942c0845111b2)) (q (w 0x1d1c39e853100c2 0xf0432543a589c2 0x28dc3bc85318862 0x1d1c1b58381070a) (w 0x1de627083a507c2 0x30c05f89b70711 0x2cdc3464a81800a 0x15ec2ca8a810c96))) (q (q (w 0x114429b83c1084a 0xe941f0877906e6 0x2a06270873d0e8e 0x2eb62708b371695) (w 0x147c28881cd1741 0x10842bd8595175a 0x2a041e280030712 0xe941f0877906e6)) (q (w 0x1cfc27087470e7a 0x15ec2ca8a56874b 0x1de627084510842 0x14f439f82131741) (w 0x28da52bc4e1074a 0x1d1c1c388d90ef2 0x28da3bcc3a509c2 0x85a348c4e10d22))))) (q (q (q (q (w 0x1a342ae829304be 0x2c7429e83bf046a 0x142c34884e108a2 0x295c3bc8a710712) (w 0xe9427087470e7a 0x15ec2ca868c8a17 0x2a5c1b9468d884a 0x1d1c39e83890d1a)) (q (w 0xe9429e83bf046a 0x1de2346c50b09c2 0x142c34689ed00ba 0xe9627083a50a7a) (w 0x1d8a285c431146d 0xb7c39a468d8906 0x49c37384830ec6 0x10340638adb0176))) (q (q (w 0x1ad42c18a3711de 0x1d0452b864b0a16 0xe041c283a70822 0x1d3c1d2836b0746) (w 0x2ee27087470e7a 0xdca1d2c36f0789 0x1144285c5470a3a 0xefc0ee8b4b051e)) (q (w 0xc0308213041a 0x145c0fb87470e7a 0x83605d88a509c2 0xa4c32581d9042d) (w 0x1a462bd857d018e 0x2d2c34885950a15 0x7dc3a3873d046a 0x2ec45284e10a2e)))) (q (q (q (w 0x2e8c3994763841a 0x126425987448e67 0x166c23e87448ef3 0x1d043bc865d1142) (w 0x192c298842f0e86 0x1d44206873303b2 0x1d3c2c18595146e 0x145c3a381bb0d22)) (q (w 0x2ec452851909c2 0x1d8c1df83b1041a 0x1976347864a8a63 0x11442cb468f818e) (w 0x83434786918afa 0x7dc2988b4b0416 0x2ec45284e10a2e 0x1414d81dc8d1f))) (q (q (w 0x160232ec5170cba 0x824105865d0d1e 0x7dc10685311696 0x2ec45284e10a2e) (w 0x15402f8174841b 0x1c2459c81d90c96 0x108421287430f0a 0xae415d857b0e6e)) (q (w 0x11442ca828f0526 0x2cdc2858b4b0eca 0x1d1c39e87510a3a 0x2ec452851703ee) (w 0x14fc29e83b107c2 0x156270820d0a6e 0x142c5a5829508a1 0x7dc3a3873d166e)))))) (q (q (q (q (q (w 0x14dc05d88a50a2e 0x15602a84e1041a 0x2ee23e84830df5 0x2ec382847f10c5) (w 0x20ec24586f682eb 0x142e24586e6841b 0x5d60ba820d108d 0x2182298c95f1211)) (q (w 0x96232ec70308fe 0x2fc151468f80b2 0x23ca151c2e105ba 0x1a3c12f47338426) (w 0x1d1e02a874c8d1f 0x2b7a3b1c08f1325 0x1de618f8321041e 0x1e1625684a71331))) (q (q (w 0x1eca46cc211144d 0x34424a48f38106 0xcac49340d188ae 0x3bc07a8758924f) (w 0x139e1ae84e69327 0x2c9a52bc35b15b5 0x2ec1064a818216 0x8361ad89fe8177)) (q (w 0x1ab24c9c0f71325 0x8245cb46ad8022 0x2b6e0868b7693ff 0x28da505c0091415) (w 0x1448f4a379322 0x16462778590923f 0x27e22fdc3510bf5 0x1841e249f986b2)))) (q (q (q (w 0x1ab2593c5350a6e 0xa745c546ad8382 0x2c260058b089673 0xf12271c00909c5) (w 0x1f645a149f993f2 0x2a860178aa09687 0x5725a5c1d51159 0x28e25bbc003000a)) (q (w 0x12b42534b8b866e 0x138452783889743 0x10043714a4f914a 0x100438d4bad906e) (w 0x4c3b04baf8d82 0xf741e24bb1801e 0xdc427a8b269767 0x2ba25dbc4f1176b))) (q (q (w 0xdf44404bb9818e 0xae416f4bbb906e 0x2efe1c58472977b 0xb8a5e0c02f05c1) (w 0x6c25e1c1010536 0xa3c14d8b4d040e 0x17454442079762 0x2f162c28ad89763)) (q (w 0x15e42724bc7865e 0x2f2e01b8ade9793 0x2c325e6c32f1545 0x4433a4bcf8022) (w 0x2f4643a8007001a 0x1baa17fc2ff0a2d 0x161442446eb8202 0x2f40af4bd3908a))))) (q (q (q (q (w 0x1a3c017809297ab 0x82412c4bd784be 0x2f6e02b809297b3 0x2d3a5eec0ff05bd) (w 0x7442744bdf8532 0x2f8614c87930d22 0x21d4438858510f1 0x24a42c28b4097c7)) (q (w 0x1c00680110cea 0x440d24be397c6 0x2f962788007001a 0x67a5f3c28b0d59) (w 0x12e442b4be98022 0x12e442a4beb8e5a 0x16143e24bed8e56 0x2fc61088b4897df))) (q (q (w 0x29725f9c42b0af5 0x1940b34bf58856 0xf0453e4065809e 0x2f9c19d832097ef) (w 0x2fee13b825c97f3 0x9825fccbf90645 0x2f41914bfd8116 0x1e4c01a82de97ff)) (q (w 0xe8c4f94c018532 0x27ce238847512ce 0x300e13e83250639 0x144a602c3870a29) (w 0xc45e0451386ea 0xc8c02b89da9783 0x8e429b4c07863a 0x302e08282de9813)))) (q (q (q (w 0x2e82606c1d705b9 0x7445f34c0f881a 0x16a2608c2df05c2 0x134a5c4c49b1712) (w 0x5645444905920a 0x1d3402a874a9827 0x30560858b0a8e97 0x2f9260bc281059d)) (q (w 0xb7260ccb5d16be 0x29cc51a4bcb9796 0x17403089ec94e7 0x103434b83109837) (w 0x1a5e25484a50252 0x520f6c1ed1179 0x21b4008800d000e 0x4400381a0917b))) (q (q (w 0x340038768983b 0xb7260fc82d0022 0x154443d4c21851a 0x4ac38f4c238aaa) (w 0x309e2a688bc984b 0x30a62b883030bb9 0x3092615c54f105d 0x15343ed4c258272)) (q (w 0x30be2aa8664985b 0x30c60e1820104b1 0x30ce07680dd0ded 0x30d609781390e11) (w 0x1ed261bc12d0e25 0x30ce61986ed01be 0x3400880070cc9 0x445a04c3990d2)))))))) (q (q (q (q (q (q (q (w 0x27d44f984a69683 0xea44964c3b8856 0x3b416843a98742 0x252e076894a925b) (w 0xc8a61ecadf08e1 0x56c10a853d1792 0x27c44664a7d94fa 0x14da5e4c42b1542)) (q (w 0x1341014c3f8ac2 0xb7a620c30b061a 0x2cba621c29b165e 0x3f40d04b2f95be) (w 0x155c4144c4581e6 0x31260418828988f 0x20c2588c4131621 0x31362ab8c4b8aa2))) (q (q (w 0xd741ad8367146d 0x314614c857e989f 0x314e06380bf08e1 0x27f262ac08d17f5) (w 0x5d457a49fd8376 0x2bd637b883b108e 0x209262bc07502fd 0x316e4218c598a9e)) (q (w 0x67262ec4f91319 0x1f420cec5850b1e 0x2014192832d17e2 0x18d262fc7eb1092) (w 0x2c41684c618976 0x2c6c30f82890c0e 0xa943484c63868a 0x2c6e58d8c6304fa)))) (q (q (q (w 0x2d223c0c3310f01 0xcb43e88211187e 0x2f4a631c805064a 0x299a632c583146a) (w 0x12ec31b4c67853a 0xf0429e4c69897a 0x295c10a8a2698d7 0x285446787930d22)) (q (w 0x233e5ef8a350532 0x3182521c4891485 0x163431a4c61897a 0x13542d585a907a2) (w 0x200c2f68a4318c2 0x31b6196883b107a 0x31b4637c5571049 0x189c4aa890f108e))) (q (q (w 0x137431986770c42 0x1f444cb8c6d98ba 0x2f4c2c28b1a98e3 0x75c2d387b5129a) (w 0x964423853f0386 0x136c1088537187e 0x19e430288431082 0x31c41838c5d09ba)) (q (w 0x2c6e63787968c0b 0x181631089550c0a 0x318431a837f0b49 0x200c2cf84850912) (w 0xdfe423883b107a 0x1ed413e81c511d1 0x160c5e98c650afa 0x19dc42382f506fe))))) (q (q (q (q (w 0x18844aa861f0c0e 0x189c48786231142 0x31c426d8c630f2e 0x20f419a85b71086) (w 0x1dac62e84dd0cf2 0xb820e2c6050662 0x24241bfc1db01f6 0xbcc3da86f7132a)) (q (w 0x1c742db86c705d2 0xc941988337066a 0x20f41a582e50692 0x210463881c50ed6) (w 0x317426e86791086 0x16ac5218c60838b 0x84429b853f0bda 0x136c41e88030f2e))) (q (q (w 0x137431986771086 0x146a179c84718ba 0xbc449b859d0912 0x99c13282af033a) (w 0x19ec3b5883d05e6 0x255462e84dd0c56 0x243c31188a10c42 0x71441d88470c4e)) (q (w 0x1e5a0cecc6d0fa2 0x67462f8331055e 0x18ac421876b107a 0x7141318c5d09ba) (w 0x145c3478bca833b 0xb944a681d71616 0x136c4028797068e 0x67419682631082)))) (q (q (q (w 0xaba179cc5d038a 0x20f442382f3045e 0x317426e862b0ed6 0x2532179c19d038a) (w 0x317c12c834703ae 0x8bc15787970422 0x67417987d1108e 0x210c420876b107a)) (q (w 0x98c62e84dd0c56 0x15ac151419d838a 0x67662c819c838b 0xd1c1728c0d1299) (w 0x2e3c347890885e7 0x21222f6cb0b03ae 0x8c0e3419d833a 0x6760ce87ea838f))) (q (q (w 0x2422302c20f180d 0x10342b7462b828a 0x1e5e05e890c8cf7 0x9724d1c9a30b4d) (w 0x301e4e78bcb8426 0x12fc41c8ac30e39 0x16ac561c4ad0966 0x31960ec890898bb)) (q (w 0x31a2636cb1d05fd 0x290c1b14c6f8b6a 0x12ec20d8649104a 0x16a405c84b3097a) (w 0x21145e9856f0ae2 0x20ec0ce883d1006 0xdca05cc8471092 0x2a5c58e83af070a)))))) (q (q (q (q (q (w 0x12cc56188391212 0x11442be85830b52 0x2e6c100830b04fa 0x201441f896d0a6a) (w 0x21243f5832d1076 0x14445618c64833b 0x15842ad85ab180e 0xcb441d819d0a7e)) (q (w 0x26340cec8490fd6 0x18844aa861f0c22 0xe163f58849132e 0xe141d7c4e11319) (w 0x1af44aa890f0172 0x265c30f86210c4e 0xe163f58849065a 0x2422402c3c114f9))) (q (q (w 0x1884018895518ba 0x301c12c825d0a7e 0x30fc29b894d0686 0x21241d788cf18c6) (w 0x1f4410887eb1076 0x3bc0934343870a 0x242404983a7019e 0x16c01983891412)) (q (w 0x2e2067c8cd0a2a 0x255448788e91806 0x188431386070d7a 0x1ed44a6834b0c3e) (w 0x1fac42381c303ae 0xd0c1c287d10422 0x10040678af481df 0x1b4c336853b1832)))) (q (q (q (w 0x9dc13a856104e6 0x209407782590aca 0x8443f5883b09ca 0x33e1a183850fa2) (w 0xd2429f8a9f0c41 0x2f4c0678c630a6e 0xe143e882110686 0x33e42387eb1092)) (q (w 0x2c6a077c5551081 0x243c05c40cf819e 0x188431386bd12aa 0x153442040b98c3e) (w 0x33c62d43439086 0xe160ea825e819f 0x188430889550339 0x25320cec4e10c3e))) (q (q (w 0x6741a382f3051e 0x13845cc8a3f0cda 0x20944c6854f1086 0x1fac42487d1065a) (w 0xe165e08384833b 0x21243f5832d0171 0x2c2c05f85ec874f 0xb944a6898d05e6)) (q (w 0x33c13183a7068e 0x6743f58849065a 0x24220cecb1b0fa2 0x13846038b8518ce) (w 0x96412e8031131a 0x33c13188430422 0xbce58d8c59033a 0x33c13185ed1319))))) (q (q (q (q (w 0xd1c172894d132a 0xbcc05c8a790dee 0x2c6c42387eb033a 0x2e462f8b1a8173) (w 0x3164067884304c6 0x33e13e88fe8173 0x16b20cec5330955 0x179c55942f3826a)) (q (w 0xebe2568a38874f 0x14ea20dc41b0ae9 0x10ca2f6c5470776 0x2262336c58108a2) (w 0x2e22369c4b31426 0x97a37bc9550cb6 0x70c47447b580de 0x20fe07485ac9077))) (q (q (w 0x18b212dc20104b5 0x112c053801f072a 0x13542d483d30092 0x5940bf817d09a6) (w 0x178448786b102ce 0xc3430c86110baa 0x7e197812b097e 0x16c2024c06f04b5)) (q (w 0x30c418540a78be2 0x26f20b2c281162a 0x18444ef425b80c2 0x4c417943d38c3e) (w 0x1756072883e85e7 0xd122f8c4b30b51 0x16242b8483f91fa 0x210e33b81ad09ba)))) (q (q (q (w 0x16ca251c4a30a79 0xa7a467c07f00f6 0x30cc3a048fd818e 0x12cc09c86f6929b) (w 0x28265a782de937b 0xbfa53ec32d1471 0x24ec4de4a9f89c2 0x8e429d493b8272)) (q (w 0x101c5d249bd8462 0xc2c05a8ab69567 0x1a3c5c84ab7861e 0x2b0e0eb8b0b05ba) (w 0x242257ac68f1725 0x7f45364b1b81e2 0xae415f82dc94db 0x299e14d8a669713))) (q (q (w 0x26f25c8c1c90545 0x161439749bd80b6 0x153c41a4b938e56 0xbb41a34ba5910a) (w 0x220c2a7883297a7 0x1fa42a787f69807 0x316617687109863 0xa2262dc5571069)) (q (w 0x12cc42b46038c06 0x1dc5584c5d911a 0x168c2cf4c5f8fd2 0x3196350834718c7) (w 0x20d2015c02b024d 0x12cc5094c678802 0x31c620985729427 0x52639c0771069))))))) (q (q (q (q (q (q (w 0x7ba63ac6650a9a 0x83c3524c778aae 0x135423e8c668d4b 0x8cc19f4c7989a6) (w 0x4ea63dc31f0646 0x296a000c0010b9e 0x155c38d413b85da 0x5fa63ec1ef0b9f)) (q (w 0x22440bf4c7f8492 0xd3c1a984669903 0x321612f81ee9907 0x98c03781c3048a) (w 0x66c05a8602848b 0x66e54481ee816b 0xd2a301c25903dd 0x15540f74c8784da))) (q (q (w 0x322e2a881ee9913 0x240a646c5551101 0x153c40b4c8f80ea 0x324619b871a902f) (w 0x153c44084e1110d 0x8443d44c938aa6 0x1ea62a78557110e 0x1564bd805512f1)) (q (w 0xc8a64acc8b0e51 0x325e1088321155e 0x1c9a64cc3f109ad 0x8445fe4c9b8a2e) (w 0x32760e188cc97fb 0xddc23d83ff1449 0x261410887f686ef 0x323a64fc7e90a9e)))) (q (q (q (w 0x11f42694c8f84d2 0x134c23e86e09943 0x2ebc3ca4c7998f2 0x2eb43ca4ca38e5a) (w 0x31e465184bf111a 0x155c2aa882e98f3 0x21a2652c1ef1947 0x203c4168a710aa6)) (q (w 0x203e278836d09e6 0x209a653c5531051 0x134c26b84b30802 0x32ae62681ee9953) (w 0x1bb2479c8f30e69 0x1bc22f7c9c10bde 0x1c024f5c9c113d6 0x32be37a8cad8a9e))) (q (q (w 0x117461980e30dcd 0x32ce1058b369963 0x7ba65ac2490301 0x203c5f34cb792ee) (w 0x7040068c1c9973 0x32ee05f8126983b 0x32f613c827b0d59 0x2ac265fc99110e1)) (q (w 0x21c45a04cc19286 0x330e1e0853a9683 0x1da2662c19f05b9 0x12cc36a4cc78aae) (w 0x2ea43a846d58dc6 0xc3c12183489753 0x176c2ec86130c3e 0x332e2ab87ce9993))))) (q (q (q (q (w 0xd8623e82ed06c1 0x1c6a666ccc902fd 0xa8a667c827025e 0x93415a4cd183a2) (w 0x4e466488df0492 0x13ac2cd4cc9865a 0xa3c2724cd389de 0x335e13e8bdc99ab)) (q (w 0x16942d483d11519 0xd741ab850e951b 0x336e49c892c99b3 0x91c48a4cdd8696) (w 0x52431549158bba 0xc002815e8c57 0x56c0ac876899bf 0x338e3c08c6899c3))) (q (q (w 0x8fa15ec2bd0d59 0x51c3b44ce5864a 0x68c6624ce78296 0x33a60658c68998b) (w 0x2f72675c33b0d59 0x8fa676c2fb051e 0x1ae035820b0a92 0x8fe176847d0b41)) (q (w 0x20d262ccc590e59 0x2f42677c7b305da 0x19ca20ac41505da 0x33c600680070022) (w 0x33ce44384b310a5 0xd7400783590c75 0x18fc1bd841699eb 0x127c25784b10bf6)))) (q (q (q (w 0x30721bdc4130936 0x4ac0bf42318462 0x127e356866c882f 0x2f9419e8bb51839) (w 0xd641e081ae867b 0x445f2849e8bf7 0x340038770893f 0x122c41a463f8022)) (q (w 0x213c31f4bb58dea 0x213e24587e08c7f 0x1004370848b0d7d 0x1afe26984d5176a) (w 0x8d657e8235077d 0x223267bc4b3106d 0x1bba67cc7070916 0x12fc396484f909e))) (q (q (w 0x1c6c25f883699f7 0x134c2598bac99fb 0x12cc67c4cff89ae 0x33ec4464d018d7e) (w 0x34066808cfe99f7 0x1b4e3e786d3104d 0x2812681c9431131 0x16fc43e4d05805e)) (q (w 0x214444087771022 0x341e2688a368b7f 0x1b5442c8b691951 0x1b4a35fc6bf1a02) (w 0x1b7a369c837176a 0x334236ac8330802 0x85429e4ca9836e 0x7040038be899a3)))))) (q (q (q (q (q (w 0xe8c24a4be9801a 0x2f7a1d1c47108ea 0x1f4a52cca5909d2 0x3c450c4d09825a) (w 0x342e19789049433 0x28b651688990e3d 0x2b62678c72519e1 0x16fa686c58508fa)) (q (w 0x2caa687c5550aae 0x30ea688ccc503b6 0x264621581551322 0x32c2689c6670d7d) (w 0x2fc44d4cb18596 0x29ce1458a729137 0x1aa597c005165d 0xafc5de406b84f2))) (q (q (w 0x2a2e2768a8a84f3 0x2a6a1d3c4ed074d 0x6dc5f04a9b93c6 0x2cbe0098b2e977b) (w 0x2e72035c33b00d5 0x4040d04b9d86d6 0xdbc3c64be1820e 0x10d65b08435089e)) (q (w 0x1e36550803315b9 0x14ae32d86950a55 0x2b76393812f10a1 0x68a4b0c1c912c1) (w 0x11f43ea4d15852e 0x261c56147d18fa2 0x15344404d1783ae 0x153443e4d19910e)))) (q (q (q (w 0x329c42e48839106 0x329e2a9883690bb 0x16ac2d384bf1725 0x1dc2a986da9a37) (w 0x329e65388809a3b 0x2126432847d1091 0x1ca2616cc2d0fb9 0x214a68fc7270a9a)) (q (w 0x1f52690c8510a9a 0x29da560c7e11582 0x214253bc35706ce 0x2d9c3904d238966) (w 0x2e460db8b909a4b 0xcbc693c12b0619 0x217c2a788289a53 0x34b661181ee9a57))) (q (q (w 0x1f825e6c4b91799 0xa5c60547d18fa2 0xd941ad8a769a5f 0x29de29f873286cb) (w 0x302a698c1c90d1d 0x21c5e54d338536 0x2576082895c9797 0x34d62748a730d21)) (q (w 0x281251ec299147a 0x280a0efc29903be 0x34de14b8a03820a 0x3312298c0ff0a61) (w 0x34e662781a517be 0x291e2598a470be1 0x34ee17180c71159 0x68269ec08d0329))))) (q (q (q (q (w 0x34fe190831f052e 0x1c2258dc0ff1635 0x19ca6a0c1530292 0x16ea6a1c14f0282) (w 0x12ac254840d095a 0x11f423880b88b77 0x2a044af4d4588ee 0x2c6c374495f82a2)) (q (w 0x22645b44a81817a 0x35c07f86e7109e 0x35261098c6a9a8f 0xc8a298c5310dd1) (w 0x35361088d4b852e 0x6bc0d981150609 0x11741b28531198a 0x2c162de8b049a9f))) (q (q (w 0x239a6a8c3251a7d 0x4841824d53811e 0xb8c06481c90582 0xa6c2178d330d3a) (w 0x54c33a4121820a 0x15343fb42c1829e 0x34ce07b81948d3b 0x1e626aac37d1065)) (q (w 0x11345df47998aaa 0x1fd221bc43706d6 0x1534417444d8d3a 0x2b4424c83f31062) (w 0x134c333864f0cb2 0x154c41343f38826 0x15342a988308d3b 0x2efc615887a977f)))) (q (q (q (w 0x30ae0438bfa977f 0x273c61f825d1949 0x28f42728bbf042a 0x1a7634e88509aaf) (w 0x16fa6accd371a9d 0x155c2a8884108fa 0x355c0f78d590aaa 0x14f41ac81a29ab7)) (q (w 0x35766a682110646 0x2b442b7850510f5 0x19a432786bd0a56 0x161420984d30cce) (w 0xd0c68c88830966 0x357e23e83428a0b 0x13946ae85058a0a 0x2dca6b0cd5b1aae))) (q (q (w 0x2dce68c88830966 0x2a326a8cd51068d 0x14ac26a886b102a 0x346444184b30b0a) (w 0x18843138955121e 0x11c4206844d1aa2 0x2dcc23b84850912 0x353c69782e5020a)) (q (w 0x356c6ae8d6106ca 0x34d2295cd5709ca 0x34d614c83230422 0x160c23e8a471919) (w 0x7bc69c8b2f0172 0xc9469a81df1ab2 0x355c2958299063e 0x77c3cc885083bf)))))))))) (q (w 0x14ac6ae8d208a57 0x14ae0ef8d5709ca 0x21442958d350f31 0x355443e41df83be) (w 0x1bd2295cacf08ca 0x42c6a347998312 0x10de21b8ae89a6b 0x643c2f5190d)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(15,2535548817783202240660741470543901),(18,846849518089030855946956030024),(21,65288783413194361027068039),(30,12215115830),(32,70124486732194071539032209),(33,14564114486),(36,792729752825061391),(40,774704907479539853),(41,4464548965583463874585),(42,16308748318),(50,85837127731351193309552651),(51,1058448728715903115),(53,1058448728380383377),(60,86871082655759),(83,10884029392041627942946),(86,128655074910262),(89,846853145309220565352855535686),(90,282270278373146871828672757766),(92,1753174),(93,117657945710681),(101,123615100291544634567647238),(103,6604497364079528575018),(104,977391082450165909),(119,126458199195695),(137,963870386017198219),(140,37782916774043986845720624),(144,8966085994359785996435),(153,8670987648019666911370),(157,37783396411920546150146077),(178,6369444191570174390306302847287351),(186,14362542169),(189,1544751716363321358),(205,7158129427602614665262),(206,8670992152169519866010),(207,873790146729820294),(208,873792345753075846),(209,873796743799586950),(210,124804368777350),(214,14905419600110310195234),(215,873791246241448070),(216,873793445264703622),(217,873797843311214726),(224,107214464712872),(226,6863017558368784269427),(227,10847144907794660253719),(238,8523413684433464967302),(239,569518311428350450714188652641),(240,1035927981128999046),(246,16617053857906804222971016431100248073),(247,1425454),(250,133056142303399),(257,10994736874783114616842),(259,601694174053664785228046057536),(262,1026942225236975816),(267,837765199746654346),(268,1053937981860438159),(269,1053944578930204810),(270,1053944579064422538),(279,1441220608355999797),(280,1026919682966642856),(282,1094503917571096749),(287,113643491624268673533354039),(290,3288653839),(301,70729650663315482233585806),(316,103916131229846),(322,1540314091594899538),(323,282280554095039643588122443794),(324,11289920815357093109778),(335,837769598330101906),(336,1089971177462849682),(337,8929061902373466046630),(341,1040455772226904199),(342,14020966716625669070901),(343,117269494144196338226946082),(345,517249969341432039186687935647780430217282),(346,4611978784841981575194),(350,1103507265045233832),(352,842260551895662712),(362,12416606375),(363,837771247530205330),(377,117570471193471488694116358),(380,4612208489316651565116),(383,1040455773099180166),(384,12416630936),(385,3449203),(414,8670951598329846628490),(417,128658297241686),(431,156547503123621811077211596800599509188642),(432,36573585126071831024336951),(433,14794739153262386675778),(434,14430003383),(443,436896997912944662),(445,2121229753846818468416880760213483324064971360622711226374),(447,1040432681274515591),(450,828762948562706567),(452,117661167575174),(453,126457260597382),(457,37783396492985339442847800),(465,968390482211307670),(466,119861063278730),(467,32947139636544433371283490),(468,1094495120404390089),(469,127007620407462),(471,8154023894309080105016),(473,560806112327559904653583697038207839625245),(474,122407096840658888262115334),(475,1099011915513651410),(476,12175328513094859710474),(479,1094504467595583690),(481,128657491853515),(482,119860459298954),(483,128656552321162),(484,128657491845258),(485,122105197422654854925770786),(486,269902967976462551764787347462),(489,11843327642267988451354),(493,851283146058317978),(496,129207784546474),(499,1058460825156141226),(505,579425455863373846531030057047),(519,102816485294234),(520,127008761258150),(522,6715425585332478287929),(523,1288061931101593614),(524,1044962121573015718),(525,7505328435577908255056601729613842),(526,12470512453668838203410),(537,981902380739747986),(538,73148646149317537614151818),(539,73148498570861897797746822),(540,1089990970954113170),(541,1058449279075868826),(544,13651153631026661310546),(547,1094478076094660755),(550,15705358400),(552,133605831123122),(554,601707171482019217629267410998),(564,1040428282691272873),(565,103366643761299),(583,118211795427475),(585,29319808829436374502596625),(591,73450656238788712510881960),(593,8670987648569959596187),(603,1288079523287638030),(608,2028478672963555933725056765018140),(609,8412710713539151020189),(612,14832844956),(613,1094495120471548054),(616,133605831155925),(620,36574286124867379909812249),(622,194620672491619),(623,1058442130840871051),(625,68613440138143526198296711),(626,16242229475),(627,16242262243),(628,15705358563),(642,73148646198857131300233307),(643,7969961822627082592394),(645,5829855740962542395422),(649,1040455769877454919),(653,1621353597059530792),(656,128108541313192),(661,103372086837060417840930838),(662,571996609764109550677930729494),(664,64986514970218716728049688),(673,96218677100583),(674,1639370194860736556),(677,130307833036972),(684,1819512530419695662),(707,13872496542212319518776),(712,297140974714950986839901093940),(713,2515308503280075497729613917339700),(715,16443408564),(726,14351864145614343323654),(727,13651153631026661179442),(728,14315123789751604543522),(729,14942159955973048975366),(730,15089733908562725388294),(731,15089887040847405711394),(732,3449143),(733,66196141802114400809312278),(734,3547451),(735,4908912642392143855683099066818638),(737,3481873),(741,3514649),(742,3547417),(743,10469367836),(744,11584825526706122367002),(745,3416349),(746,117570471175457090184601610),(747,3547421),(748,3383583),(752,3514655),(753,3547423),(754,247603725700719154157431570448),(755,14647165183078376472610),(756,114852565094406981989965883),(757,792729752825897095),(758,129207314784426),(759,100065759207481),(760,14020088509750865256508),(764,3383599),(765,8670956114573656211590),(767,3186995),(768,1094503917571203273),(769,96768433111086),(770,842270998598623371),(771,3383607),(773,2066283061724846407694),(775,3547447),(776,3383611),(777,3416379),(781,13872496542762679066649),(782,80273610948675),(788,3547457),(789,7896048723000072126550),(790,2028448957264014187361744988487686),(791,3187015),(792,16443408573),(793,3252579),(794,14942313105852063088706),(795,15052993570294320398402),(796,1585335794821431325),(797,8670987639222433071242),(798,3187019),(799,981883686357368922),(800,73450951463264434129682626),(801,3383631),(802,3481935),(803,3187027),(805,711649014735487006),(807,3383639),(808,1040450275608019079),(809,34760196396652087829258262),(810,3514711),(812,3383643),(813,3416411),(814,1089954680358510679),(815,73146911988722182323912850),(817,1044962122311065775),(818,1035908187906162790),(822,8966135553199758000274),(823,1089951383434608754),(825,702641815480746012),(826,80273610948728),(829,1666447868389384290),(830,8929066404872709161106),(831,15637995687),(835,914334090999840907),(836,1058466873409224843),(837,16443482301),(838,4464634531228745654297),(839,96768768655499),(840,133605830852786),(841,37783212025546802511446066),(842,3416435),(843,544759813427198308464242081834),(846,15436824666),(847,11585118278274758623261),(850,846779546028187787),(851,1418702609883824188),(854,1026919683100868776),(855,1441187618846343197),(857,916177787583101432530488442964),(858,9003105606939157643476),(862,3383667),(863,1585386925803569249),(867,1058449279075721355),(873,65893320042393184883695638),(874,1089950282312065105),(884,684627416971264024),(885,828762947421692051),(891,1032515441575152628765896966170),(902,1035943925054292115),(920,8633918497494601515146),(921,1062978716488294539),(931,1058472916629209118),(933,1040418382992457758),(937,777500098112323837167787278395),(938,4464634531777360658457),(940,819735405792378934),(942,837749804301860922),(944,80273610948672),(945,842269899086880907),(946,133605831188693),(948,80273610948686),(950,14315123807345938333762),(952,981864992377716826),(954,80273610948704),(956,58639839069350577686372486),(958,1012721393541574235948121702410),(960,123617277192009961460531234),(962,115459191160925),(964,98967590600828),(965,1697920838911410258),(966,73148055835457595490033799),(969,1094477526137757862),(970,1585333595798167632),(971,8670811985642087702675),(972,87421711138840),(973,1585335794821365789),(974,175934276116540),(975,2150183021712667094620374800023562),(976,1040450275608092807),(977,4612172460518827057181),(979,8560329705972183711912),(980,102815813828687),(986,96768768655375),(1000,117660227149882),(1026,1058472370967634059),(1031,1876182),(1035,15705071695),(1053,11437733493362508881970),(1055,19647258443769736931442730),(1057,549957784193497929607120731413282958934050),(1060,117656066662489),(1063,837753100084912186),(1070,1884256),(1089,133056612319346),(1095,114912589840528),(1096,2629919),(1097,176473696845846),(1098,126454038577241),(1099,157784281153584),(1100,1288079525166702614),(1101,103366643605651),(1102,194068164837424),(1103,157784281120816),(1104,3449209),(1105,207262304403512),(1106,1094503917638443206),(1107,8412692696941886718105),(1108,3247018815222519611406),(1109,3088737),(1110,8929061901822569136274),(1111,4464634536726706651192),(1112,3579082725447916797966),(1113,3088695),(1114,13873054991864581070873),(1115,157786428866640),(1116,2892091),(1117,133606032556210),(1118,1053941280395296874),(1119,4464634531777360625712),(1120,3579064711049407315990),(1121,100617260548153),(1122,1094495670428688586),(1123,73450766883216111613165715),(1124,1040449725516931207),(1125,129758144512043),(1126,1058448728514674830),(1127,122406174417886809864421391),(1128,828762948495417479),(1129,1094478076094898346),(1130,1540347084392824919),(1131,37783175050993312446734415),(1132,1103511113872875695),(1133,1040450275608043655),(1134,990912328638914707),(1135,1288079525166702606),(1136,1040440377856114857),(1137,1044962120431952007),(1138,8965991420966902775942),(1139,968374535870169230),(1140,11437526296992653131814),(1141,1094498968695120022),(1142,175933739245628),(1143,16443408569),(1144,126457864577158),(1145,819741997224288271),(1146,129204361732235),(1147,1288059732078305294),(1148,1058466873409249419),(1149,2629947),(1150,950361788171845811),(1151,4611978784842518511658),(1152,5276165169681594048537),(1153,2398346971950243561486),(1154,37783396492990289057349692),(1155,1094503917571219669),(1156,963850593868234838),(1157,5866722219609308495918),(1158,1058448728716075162),(1159,3514721),(1160,2892097),(1161,176478126571600),(1162,10588683330128273858582),(1163,157786428899408),(1164,3121473),(1165,37783396492986988710199325),(1166,707150362641645626),(1167,8929264565456209174663),(1168,1562782060006162458),(1169,2580767),(1170,134156727500883),(1171,29319845686888028321480733),(1172,80273610948732),(1173,96218878656654),(1174,11437373169657520111647),(1175,3579082729848245289008),(1176,878304192523108507),(1177,14765744323),(1178,36574286156372784414244886),(1179,4464634531777360658488),(1180,2629943),(1181,8458542304514273450104985848602655),(1182,2810167),(1183,1292563883072208918),(1184,3449175),(1185,2810143),(1186,3247018808627060531226),(1187,1040450275608289415),(1188,2066283061724846440470),(1189,10588822941716789379103),(1190,7896026205551489368087),(1191,1040432131183337622),(1192,117659958714422),(1193,2892119),(1194,3416445),(1195,12214599737),(1196,16309330098),(1197,103366643826827),(1198,986407080079843475),(1199,542282723722025335263817941078),(1200,8670811988390934077609),(1201,788217356300238987),(1202,842269348257251467),(1203,14430003350),(1204,1062978718233223343),(1205,8486475169637500256450),(1206,1094504467595583658),(1207,1094503917571162290),(1208,12765664863547799822362),(1209,127006881996969),(1210,1044962120432017583),(1211,1040432130981970062),(1212,15436333086),(1213,15704768542),(1214,85766269542459),(1215,1441220604597854264),(1216,1053928081825734717),(1217,524335),(1218,1425472),(1219,15503745190),(1220,2398328957551734079502),(1221,990912328638898323),(1222,15436791894),(1223,981870487116439579),(1224,8966104026349407748235),(1225,716156463526002742),(1226,842274297670213779),(1227,1441220604597854256),(1228,14631010397),(1229,1058456975791464618),(1230,129206173802669),(1231,3039553),(1232,121508719919276),(1233,4612208495362153349176),(1234,37783211917445566571151389),(1235,3039543),(1236,102816753819802),(1237,2398346977999235465242),(1238,1094475876803010707),(1239,2028404384168011861222355525255174),(1240,1693481561117065272),(1241,3121467),(1242,86869271273502),(1243,69823878784448976383066262),(1244,128649974456375),(1245,2398346977998698528794),(1246,1058443230822129803),(1247,121510196510876),(1248,83567246254135),(1249,1445688469694529562),(1250,2398346977999235399706),(1251,8929070911221921120426),(1252,990912328639144095),(1253,71032878224384719387189382),(1254,129207784136843),(1255,129207784038539),(1256,896313094615187591),(1257,1058448728581857422),(1258,711635265403674654),(1259,13086695479),(1260,990912328639144083),(1261,103915594293390),(1262,96218677321870),(1263,11585073225236054728730),(1264,986391134678106271),(1265,14698438810),(1266,113652309244507546731610184),(1267,66528306159694),(1268,111832427540413526741770338),(1269,10201014327),(1270,1094495120404332698),(1271,702630265642000443),(1272,118211594215559),(1273,8412710711340798935190),(1274,120410617782426),(1275,747680009636225049),(1276,564566249888398855882576969866),(1277,819718358395478067),(1278,12416557208),(1279,129206173687981),(1280,100616656593031),(1281,69521167552049472674619526),(1282,1094477526070509718),(1283,1094477526070542490),(1284,1094498966547349654),(1285,8412683683694915035271),(1286,842273746773524627),(1287,1094498968963555482),(1288,118211594494102),(1289,1292601819042373720),(1290,1094498968359362743),(1291,37783396411922745173434393),(1292,828762948898070675),(1293,37781330205426611837419534),(1294,1292566082363932698),(1295,1441187618846277661),(1296,986391685037965471),(1297,71032767710572707816292511),(1298,3579064714900986707990),(1299,134702725243050),(1300,3579064711049407315982),(1301,3579064710499651502097),(1302,10552519480646496935958),(1303,68916704768357243251392650),(1304,12765709902292852490266),(1305,3579082731499056414746),(1306,1099011914909311159),(1307,133605831114962),(1308,4612208486566060326968),(1309,1288072926217846801),(1310,8966153550553756680331),(1311,127008761045161),(1312,127008761110697),(1313,1585333595798102089),(1314,228704928890968),(1315,4612208489316584456252),(1316,4612208495364301095000),(1317,1040449725516660871),(1318,940939013525403965817992208413),(1319,8966176093294126874824),(1320,8966176092744169717970),(1321,1585335794821455960),(1322,124807925784691),(1323,116009685147786),(1324,73450729890642175456633005),(1325,4612122915974116999197),(1326,118761685926023),(1327,1927609364353843229),(1328,12618009843415447429145),(1329,1288077325875011610),(1330,824256049930616982),(1331,1094498968963309715),(1332,950360688727310483),(1333,1711502556964552764),(1334,1040455771153162409),(1335,3579082731499056414794),(1336,8560329705974331408578),(1337,8966135536155247419546),(1338,14020088509751536091179),(1339,1058442681200500845),(1340,1441218405574606873),(1341,1094478076094898330),(1342,4612208486566060318776),(1343,11437373169657520209951),(1344,55314075418151553732362264),(1345,4464580488581832212536),(1346,896316943107276935),(1347,986391685037899935),(1348,7158129430352400441490),(1349,32947139672586426409041964),(1350,63140865388218089759925032312006836290),(1351,1288072926217814033),(1352,259998239548003133278107533346),(1353,13651113095330674655303),(1354,990912328102273183),(1355,129207784661197),(1356,120960977551507),(1357,8412701696994047139994),(1358,7626953570371634206016490371997718),(1359,8966176092743229816966),(1360,118211594018951),(1361,14020088512500852293692),(1362,4464634536726975152184),(1363,96218408689806),(1364,972895731106177177),(1365,66499000698551131796357178),(1366,1666456664415027250),(1367,103915862720668),(1368,1288077325875011598),(1369,1026937277300359313),(1370,127008761372873),(1371,52174511276858908223245567086349860904),(1372,1094493471136465043),(1373,103915862761628),(1374,114856513089485460734705724),(1375,1094477525197996179),(1376,6862657220364640665656),(1377,8523269561548874842287),(1378,1089990971155439762),(1379,977397680795017373),(1380,1044962120431968425),(1381,963220717485135060304172531784),(1382,94909679945346522674585626),(1383,12618090910408166268950),(1384,12618090910408166268998),(1385,37783396492985339442855992),(1386,73449401725068866288173190),(1387,2066283061724846432270),(1388,4612208489316382900253),(1389,968374537145409671),(1390,8486484144393913065499),(1391,873796744135131270),(1392,8966135548799832473746),(1393,1058456974851915918),(1394,1035946125889290383),(1395,15704965174),(1396,1035946125889290374),(1397,12214255663),(1398,3579064711051689263152),(1399,8486488680432355401862),(1400,37782510941183410327478320),(1401,1094498968963571890),(1402,7158165463547868733606),(1403,846779546028163211),(1404,1094498968963571893),(1405,73450582456316567458594962),(1406,1094503917571096746),(1407,4612122915974116933661),(1408,126456051654710),(1409,14020088505352482938909),(1410,130872714015405558066536474),(1411,15436529718),(1412,8929066404873044705419),(1413,1040432681274695830),(1414,7158124910807975280774),(1415,130306960687260),(1416,111829918476942290041921591),(1417,129204025663563),(1418,11437499272096421175334),(1419,66800604784012299213062283),(1420,128107534688406),(1421,6752197464743073595478),(1422,127008760782983),(1423,1040450275608436886),(1424,118210788769881),(1425,995413729444282515),(1426,11806479192865622056977),(1427,1062978719844090060),(1428,599229175598864247485581377675),(1429,7158165463547197513866),(1430,1089992620221554834),(1431,1099011909875818634),(1432,981851247072927834),(1433,12617969311018801094687),(1434,837756402579128347),(1435,129207784284330),(1436,1099011912359174291),(1437,3209985700644520189966),(1438,86865713946639),(1439,11031450212346624032774),(1440,1089970077414260850),(1441,837768498281513018),(1442,8412526042313250930856),(1443,846779545692659851),(1444,7158183480145401471146),(1445,73146875099735434166681735),(1446,98967590600768),(1447,133605830893746),(1448,788217355763310656),(1449,842260551761551502),(1450,7158151948349799022735),(1451,842260551895662656),(1452,1094503917571063974),(1453,1094503917638443174),(1454,102816753819818),(1455,101716571013289),(1456,1053962723422060682),(1457,842269349196808334),(1458,119857237205085),(1459,702645111263797276),(1460,981868288160776281),(1461,8966153565944704819334),(1462,788217356300238983),(1463,968370137823658119),(1464,8080642281020750913695),(1465,599233709660618771651623583800),(1466,7932924197847889428614),(1467,837756402579759239),(1468,1585320401054588945),(1469,4612122917624928157722),(1470,7932924197847889485967),(1471,52594139911488624389079174),(1472,648584323549241423),(1473,133049028091982),(1474,8670987648018593210506),(1475,1058470170803527855),(1476,103916131229862),(1477,4612208486566060294173),(1478,1040455770549117063),(1479,96768768532615),(1480,8929061902373466005673),(1481,1089956879851757596),(1482,810745251451093022),(1483,129206173671594),(1484,129207784300717),(1485,129758144512139),(1486,14295900304),(1487,1053944579802652841),(1488,120410617364573),(1489,10603585566),(1490,1917048),(1491,990912328639144093),(1492,981871586695684126),(1493,1094503917571219657),(1494,79173159493713),(1495,702640713217220636),(1496,7158129430351393734795),(1497,119860794843274),(1498,83569393999950),(1499,15772459226),(1500,8486470646242636619910),(1501,126452159406151),(1502,8966171564952333508777),(1503,1917158),(1504,101167351849095),(1505,1094475325906346131),(1506,37783396492990288788684829),(1507,37783396492990288788676637),(1508,73450914497709894297575559),(1509,1058442681200550027),(1510,114852565094406981922807837),(1511,4624869764775942602002249773301894),(1512,98967590600824),(1513,1441218405574606903),(1514,8043492070650799120522),(1515,6494042135150621548688),(1516,1058442681200779430),(1517,711653962940539014),(1518,968375087236792473),(1519,1094498966815842487),(1520,7158160953350030549130),(1521,1089970077414260853),(1522,124806650757288),(1523,8412557571359201657000),(1524,1026919682631073959),(1525,981870489063325789),(1526,8929206002164486258781),(1527,819723859510845494),(1528,8670843516337842946223),(1529,1099011914909573335),(1530,1094495120471548039),(1531,1058466323049701515),(1532,68915671624569631903293594),(1533,96218677125262),(1534,8670811983992216232071),(1535,842270998262898835),(1536,1094477526137757831),(1537,16242262130),(1538,1044962121572728967),(1539,1058470169058599051),(1540,1058470169125691562),(1541,968375087236792467),(1542,1040432681274720431),(1543,120406858768467),(1544,69823878640316744065187990),(1545,66195846802871445708161179),(1546,8523364137141049614495),(1547,11437499272096421175318),(1548,8375664084311025746090),(1549,1094495120404078731),(1550,1026919682631098536),(1551,98967590600782),(1552,828762948898177171),(1553,15705358383),(1554,981870484633411611),(1555,1053941280395296871),(1556,1292596872448065586),(1557,96218677125259),(1558,128658297012282),(1559,1035908187906162735),(1560,1916992),(1561,963870386016215063),(1562,711654509138894875),(1563,6862891406993494630427),(1564,1035926881885814886),(1565,8966144560948835467414),(1566,65289927305004256930644102),(1567,129207784317098),(1568,777516413555760094553181634604),(1569,1099011912090706067),(1570,7932973744041330139274),(1571,786479),(1572,52779712503823),(1573,15704113199),(1574,1916975),(1575,1990851),(1576,1099011913835569335),(1577,118761685672083),(1578,96218677239953),(1579,1288055334031802385),(1580,819740898450939932),(1581,983087),(1582,119854821285981),(1583,10551929458517508087825),(1584,122408351372412926619615298),(1585,113643639274780257918885944),(1586,1020159311048953521966351392824),(1587,65977207889937),(1588,123315045737123898500644930),(1589,1058470171944239243),(1590,1040455773099180175),(1591,20771215915288153484462596383238602758),(1592,13651113095329869389874),(1593,65972778180623),(1594,1053968766440915078),(1595,1425487),(1596,1585352840405852247),(1597,842272098311438490),(1598,11678220316),(1599,1288056434617212954),(1600,176473696845838),(1601,188022327369750),(1602,96768164479022),(1603,1441218405574451217),(1604,1425511),(1605,1425515),(1606,15436054575),(1607,2398346971400487747601),(1608,702630266581557309),(1609,133605897502799),(1610,128654538670108),(1611,8670811983992618975386),(1612,1585320401054588943),(1613,8338820125312871612444),(1614,1058448728514478119),(1615,12550758464),(1616,1585333595798208599),(1617,1884207),(1618,1884334),(1619,1884284),(1620,8929264565456276480169),(1621,1917102),(1622,128653061644312),(1623,15704719384),(1624,711652309847171095),(1625,129207784399021),(1626,1288056434617212950),(1627,1040432130646196270),(1628,7896048737295334211752),(1629,65288783467237556421288072),(1630,1026919683100909713),(1631,15369650290),(1632,1544782504635129870),(1633,1062978719373934731),(1634,7158165463545855164550),(1635,80273610948655),(1636,4612095881731566329887),(1637,12482723887),(1638,19647258443764787853869070),(1639,981870485908709403),(1640,1058470170803527819),(1641,206716307021912),(1642,1035952721147371699),(1643,968375087236587571),(1644,15571148995),(1645,11843201539279130247199),(1646,26296534905579585715617823),(1647,981871590655615111),(1648,986391133134307406),(1649,20771215915288153484462613428554760226),(1650,8707655931444491026493),(1651,986374640459890766),(1652,170157800778040553344717702170278820536326),(1653,68915745429565823547408541),(1654,1094492919233421465),(1655,100060793151545),(1656,810742502202245148),(1657,1053962166686457949),(1658,129205704016046),(1659,53332555817038),(1660,83571206004825),(1661,85769960824925),(1662,85768417288270),(1663,1585346240181919832),(1664,1585350641382596699),(1665,1544784703926820886),(1666,8965959893569615552647),(1667,133605831155922),(1668,8043618117555973234715),(1669,309521584070576447957808668701),(1670,37783396492990288721575965),(1671,599232500292009745258807746607),(1672,69822624248208381566926986),(1673,1855602903445799009),(1674,7158178974346951868550),(1675,1040432681274704047),(1676,15705358460),(1677,940907575624922861466907582524),(1678,1035907084434268175),(1679,128658296766492),(1680,128658297274458),(1681,8486484127351483146333),(1682,85772108242972),(1683,11584825526706189361181),(1684,11585118260681968443421),(1685,1917024),(1686,15705358510),(1687,968376736571383955),(1688,824255500577480843),(1689,824246153453428880),(1690,5801308953488131984372259426607128),(1691,69521167570066619963170950),(1692,8965959893568273334406),(1693,8929174493463661822102),(1694,788217356434473103),(1695,58639839069354975732777094),(1696,842258351797813276),(1697,6899798441129537486876),(1698,945838393240854617),(1700,1058470171944280203),(1701,842273747041992851),(1702,8670811988390866796691),(1703,968374534997622918),(1705,7932924206644854997131),(1708,69521167570066619963097222),(1710,581900129672843494267743715462),(1711,8634112172066230509657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577049,get4 s2577049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20cc3b3813906f5 0x1b6a1bdc5530f9e 0xdec3ed85bf0926 0x35c4b1897901d6) (w 0x19644508cd30a56 0x33fc333866b0c9e 0x148c02380b908fa 0x178c68e818086f7)) (q (w 0x33fc4bc86710da6 0x22542a98bb48a57 0x10dc06b80ff0a56 0x84c615837b1aa6) (w 0x2c0ef8ca5177e 0x22542a6870086f7 0x90c1338ab68b7f 0xcb44cb834704ca))) (q (q (w 0x219c3fa86290b7a 0x12cc26985550ce2 0x1f6c2a987ce8da7 0x98c53b85aa99a7) (w 0x29de2598af1065a 0x220268ec8370fd2 0x34742a987f514ee 0x29de67f866912aa)) (q (w 0x301a67fc2751a61 0x1bd2603c213187e 0x33b444a8d1d8aa6 0x29dc23e848b0172) (w 0x2f941098c2b19a6 0x329467f88f5180e 0xdee0ef837b177e 0x291a44ac47d1a1d)))) (q (q (q (w 0x343e2c28a77865a 0x1f6c43e8d319102 0x351e0f785550fea 0x1994082870d1a89) (w 0x225405c8d470aaa 0x148c0ef81ef06f6 0x1b4c44048959a5a 0x7bc16585550fb6)) (q (w 0x1a42369c56b08fa 0x351e0d281b30346 0x22540ef86d30171 0x33d46a3829b1406) (w 0xdec0ef8d2d112a 0x19bc68789288da7 0x166a44ac7610eba 0x22845688a0389fe))) (q (q (w 0x134c333866b0c9e 0x1f7c3f185850966 0x1fa267ac47d0fb6 0x154c41b8b8314ee) (w 0x2e467a847d14ef 0x34c43fa4d0f83be 0x2e467a847d1a1e 0x154c4194d0f83be)) (q (w 0x343c6a8c87d1a63 0x13ec17289e89a1f 0x1af4450859b0b3e 0x161426986670cd6) (w 0x1f6c3ef87e30966 0x1fd42f4888089f7 0x134c334895514ee 0x22022f4c10509f6))))) (q (q (q (q (w 0x17a425989e994ee 0x77c6a8810509f6 0x13ee687837b1a9e 0x2d0c13985490ad1) (w 0x23c42a682fb0fba 0x29f22a6c7db109e 0x11342f4c4b30b0a 0x2e643c44a779a32)) (q (w 0x1fa42f48cf905f6 0x17a44404a7d85ca 0x29dc53e85530fea 0x2af22f4c2e509ca) (w 0x2d04310827312aa 0x12cc19682fb068e 0x1fe4445870311e2 0x11dc239848b0bd2))) (q (q (w 0x30e22f4c2e5020a 0x17a42a648f1984e 0x34ec60581c90cfe 0x11dc6a28473018e) (w 0x343c6a7810509f6 0x13ee369837b03be 0x3c459788b50ddd 0x160c49284608a9b)) (q (w 0xb94560859f09fe 0x193c450854d05be 0x2e426986670cd6 0x1f8c14d81210966) (w 0x15363e487db0eba 0x1fa22f4cc4f1a8d 0x310a33fc7f50aa6 0x19c42c186290f3a)))) (q (q (q (w 0x12cc19684d3148e 0x19fc2a988370f3b 0x77c1bd854d0bd2 0x220245ac6d309f6) (w 0x17a433f88b50f3a 0xdec36984fb0a9a 0x4846a741df83be 0x2e423e81de8243)) (q (w 0xdec36984fb0242 0x9d40e4825883bf 0x77e0ef869c86f7 0x13ee030800b1651) (w 0x15364f18a871a7e 0x2ca22f4caf71a7d 0x35346ae86d38782 0x1e742aa878e8f3b))) (q (q (w 0x20146ae8d58916b 0x77c22688b5124b 0xc8a45ac7f509ca 0x18467f8b631972) (w 0x29de0058b2900b6 0xa5c06088c315a5 0x22d42538c751106 0x77c4f185e9064a)) (q (w 0xbe42c28882916b 0x17a419288b5095a 0x29dc68c81df13c6 0xc8245ac1df1a5a) (w 0x13ee4f18d3f09f6 0x129a369c00b0da5 0x161417c84ad0e1a 0x1c342aa887c8e1b)))))) (q (q (q (q (q (w 0x1b4c64681ef185e 0x1e740f784fb064a 0x13ee0ef84e5116a 0x3462369cb6311e1) (w 0x1b4a386c883120a 0x83c02d83230516 0x12a42168d4f19fe 0xc9438684ad094e)) (q (w 0x77c4f18d2d0bd2 0x77c27d892509f6 0x161434944fb89ca 0x12a420684ad1106) (w 0xa2c369805b0956 0x33fc107832304fa 0xd0c4ae8d4f1a32 0x278c69685e9064a))) (q (q (w 0x13ec23e847703be 0x3be23e80ee8687 0x7bc07788051ab1 0x3be0ef84fb0686) (w 0x3bc6ae821118d5 0x3be0ef84e50686 0x12ac07f83c10dd1 0x2e44ae848b1a8a)) (q (w 0x29221a1c47708fa 0x14d4254853f095a 0x17a60638a6889f7 0x193c4508a0308c1) (w 0x1b42349c61f0c46 0x1a4c4cb826b031e 0xdcc1c68c690b6e 0x1da421684270172)))) (q (q (q (w 0x33f441687670dea 0x10342a9882b0ffe 0x13743c589e48d27 0xe3463086770d02) (w 0x21a4332842706e6 0x1034349881110ce 0x334c19689050b0a 0xbc417a82f71742)) (q (w 0x334c196890515a6 0x278c2c284fb0782 0x13946a88a970a46 0x3bc653867f177e) (w 0x35245df40ef83be 0x11f405c895d1a9e 0x77c65280ef08ee 0x28f469c40ef89ca))) (q (q (w 0x308c1e08664871b 0x282227dc1ef0aaa 0x187c147864f050a 0x98c1398997001a) (w 0x203c274844d1a32 0x1841e0825d19a6 0x351c05c8cff00b6 0xe3405c847d09f6)) (q (w 0x12a420684310856 0x77c07789e3094e 0x10c43458c50850b 0xe3614c838d063e) (w 0x26b42bf845911dd 0x98c4cb44fb8536 0x334c2268d190d17 0x16c03083c104ba))))) (q (q (q (q (w 0x13fc1fb882e8d27 0x484232898c8da7 0x15406b81810da6 0x11642cd88ef05be) (w 0xa6c27d857f0b06 0x193c45086931a8e 0x199c33586290bc6 0xe344f184d30ce2)) (q (w 0x4860ef84ab095a 0x351405c80ff0b7d 0x48423e848b0686 0xcb4378412183be) (w 0xb7c29f82fb0b56 0x84c5f285790a76 0x37c5df88f5180e 0x118466980551776))) (q (q (w 0x19a44b1864f12aa 0x16ec26980d70cce 0x351c05c8cff08fa 0x1034218842b0942) (w 0x12b41c68ca50242 0x77c07789e3050a 0x113419b8d1e81df 0x5245b2870d1a32)) (q (w 0x1414690412181de 0xb945b98d2083bf 0x4840ef8d4f1a5e 0x349448d86f08243) (w 0x3fc37c8cf90e06 0x2a241318d5f08e2 0x3c005805d0292 0x122c23b8d2d01de)))) (q (q (q (w 0x2a0423842858242 0x11dc077828503be 0x77e090848b08fa 0x220c68c891b1a3d) (w 0x974131844d1a42 0x14c402b805d0292 0x122c0ef80c50872 0x34b4077812108fa)) (q (w 0x12cc1f988828243 0x77e05c869d1a32 0x178c0be852b0e85 0x42c07f86bf0ce2) (w 0x4a40ef843701ae 0x34b4615800b0242 0x344a0efc0ef00ba 0x10dc69a80ff0bb2))) (q (q (w 0x77c23e848b0172 0x3bc005805d1856 0x1dc20efc1211a5a 0xb946054285912a) (w 0x30c6908b730a0a 0x77c09080ef050a 0x2a040628d448243 0x11f424580b90a62)) (q (w 0x3bc0ef81210687 0x5640ad8c748243 0x1ff425f871483bf 0x113457f8d1e871b) (w 0x7bc54482631a32 0x2c02e814b1846 0x25f456c43f3801e 0x30b42268d1f0b0a))))))) (q (q (q (q (q (q (w 0x31d40a388831a32 0x6420efc1df07e6 0x308c1f9c1ef1856 0x31d402e81550296) (w 0x11dc23e80b912ba 0x486077812103be 0x77e4e68b851ab1 0x242421cc41316f5)) (q (w 0x11363b8866f1252 0x214443e835f1081 0x15542ab87771022 0x127468d88588943) (w 0x11ac1d8853f064a 0x7bc108853d0a6e 0x19a432c89550942 0x5145b284d30cce))) (q (q (w 0x27342918129089a 0x1bc25b444d89ca 0xecc108825d0bb2 0x246c3a081ef04c6) (w 0x20f438e814f0aaa 0x2104422876b1006 0x20e4484862b0fd6 0x1134424847d0912)) (q (w 0x139409089cd03be 0x11f448241df81de 0x242419b8d0c8767 0x353c33789290ec2) (w 0x77c0a681590ce6 0x48427280ef139a 0x13944e680ee83bf 0x10e43fe444d8242)))) (q (q (q (w 0x87c14344398ff2 0xd1c186830f05ea 0x163c33886290b7a 0x291c269890509de) (w 0x27a4578832d0966 0x2940948cf50872 0x230c49b44398172 0x21643e98585065a)) (q (w 0xb2c21c87ed10aa 0x113414280bd0186 0x2f457480ef03be 0x77c2268285018a) (w 0x3bc226834301de 0x19942a98768850b 0x1c541c68d0a8687 0x10e63e487f90ffa))) (q (q (w 0x1c6a226c33715b1 0x1134250c7270aa6 0x16f42e88286889b 0x1f7c33882f5003e) (w 0x296c40c877f0e9a 0x161419b863915fe 0x11342778b930b1e 0x5440a38439194e)) (q (w 0x27340948343014a 0x684251434389ca 0x2a041b2895d1a8a 0x11dc23e848b0172) (w 0x77c14289cd0686 0x139407782cb0242 0x11740aa895e8243 0x30c062858083bf))))) (q (q (q (q (w 0x15c02e8ae2850b 0x114c4b5434380be 0x22bc1fd856886cb 0x2f9429082730a92) (w 0xb0c47781c906d6 0xb8c6a2858305ca 0x314142857f05be 0x313c6a380c3017a)) (q (w 0x4845df8ca50686 0x1d9426340ef81de 0x21fc2a988348243 0x239a226c0ef0873) (w 0x128e2a68a8700b2 0x12de309832d1275 0x1e32282cbdf1801 0x83c1914521800a))) (q (q (w 0xd6c1ab846e8a57 0xb8c07b830488df 0x6bc0cf81a3198a 0x41457741af8366) (w 0xef40ad84a88a63 0x153621689d8877b 0x15ba2dfca6d1951 0x35c52545d1933e)) (q (w 0x1a4e658894c8c57 0x2372369c1031571 0x161451c470d8862 0x5543444741866e) (w 0x1dae2c18a388d13 0xd741ad801315c1 0x25ac2708ae086b7 0x1f3c2a787dc8ee3)))) (q (q (q (w 0x1e364f587ac8f17 0x11ca3cec3df0785 0x126a407c033005e 0x1dc37148398272) (w 0x20b42a7886c907b 0x221450b87009083 0x1be23fbc85f0fee 0x212c42b87ed142e)) (q (w 0x220e0848ade90ff 0x22023fac5530fe9 0xdac26348958aa6 0x14c3cc48b586d2) (w 0x20a43f4832d106a 0x13223ccc4c9095a 0x153c3fb48f18312 0x1e663cc84ad11e2))) (q (q (w 0x2b6a3b8c6d30ee1 0x190429a838b0af2 0x113c26383e907be 0x22d4085847108e6) (w 0x1904680885c8fef 0x131c31383e9121e 0x1dc42f7844f12fe 0x12b4478887f0fee)) (q (w 0x2a123fbc8b5060e 0x190429a838b0af2 0x113c26383e907be 0x22d4085847108e6) (w 0x19043fb8ca48717 0x1dc422784c707d2 0x62c18388b50716 0x1fd23fbc7990992)))))) (q (q (q (q (q (w 0x113c26383e90c82 0x1fdc3f4838b0ee2 0x1e6645a83070f32 0x14d23fac54f106d) (w 0x83426383e91926 0x221c1c58771089e 0x21e445a83070fea 0x209a106c799106e)) (q (w 0x25fa1c5c8530a9e 0x33bc25b87718c42 0x176c51d47999052 0x153c42f86dd096e) (w 0xbb43b846dd8272 0x217c3e08885096e 0x27123ccc7990a9e 0x75c17282590402))) (q (q (w 0x7bc5df87991586 0x1e6609c832d189a 0x190427083e90241 0x11642de8acc8243) (w 0x16ac26386bb089e 0x1906256853f07d2 0x1fd609c89211071 0x1b7431084b71051)) (q (w 0x1e641318277132e 0x1546188c4d03de 0x8041ef853a8dbb 0xcb43fa84c70c82) (w 0x25ac33f840d089e 0x15409c86dd0242 0x83610688b5095a 0x154c429812110a1)))) (q (q (q (w 0x83610688270a9e 0x221a320cc4b03dd 0x22523ccc8370a9e 0x1fd641b87990242) (w 0x2fc16b420d841a 0x1fde0c786f485af 0x1b7241cc6131275 0x12dc52246dd8312)) (q (w 0x48436e84c8896f 0x83445a8453092a 0x2b1a36ec1210716 0x12dc4bc485388a6) (w 0x12b4429867f10ba 0x22d4264869d08ee 0x7ba106c6dd041a 0x8343fa44b79616))) (q (q (w 0xe0e1c18a0a841b 0x11c457080bf0b01 0x1fd649f817c8dbb 0x832429c2f10b61) (w 0x324441b420d989e 0x1d74047806290f3 0x83c3c5487f8642 0x1e84655887f0342)) (q (w 0x114c24a46d38da6 0x8340c486d3116a 0x5c40b581730f3a 0x81435641718992) (w 0x194447244958526 0x1a94190831f188a 0x19420c9c1930f16 0x1a9456a46d3971e))))) (q (q (q (q (w 0x9dc369878b0f3b 0x5ac0b9820d0326 0x1a0b8c1710992 0x814149838712e6) (w 0x64e190831f0f3a 0x1e2a0b8c1711955 0x5ac0b9820d0326 0x132422984c706e2)) (q (w 0xc7a0b5ccab02e2 0x17aa0b8c321092a 0x684544419383b2 0x2812229c149028a) (w 0x68224ac1db021a 0x234c53d805d028a 0x5ae0b58bbe8bd7 0x238a43fc1450349))) (q (q (w 0x76428b4885870e 0x68418e4895870e 0x1a943ce88e5028a 0x21fe0a4887e8f3b) (w 0x23c60a481450ed1 0x682484c14116dd 0x4846694921841e 0x2d22106c20d02d6)) (q (w 0x24961a38263064a 0xf7e1f483df12d1 0x32921b2c44f06c9 0xd94263820d07be) (w 0x48645a816b0242 0x1a120b5c9250695 0x34f40c3420d8c66 0x1fa44c4873e86cb)))) (q (q (q (w 0x29ec02e88d287bf 0x4866278120898f 0x1a7a319cb831069 0x22c2342cbcd1366) (w 0x13521fac3f507da 0x178c333817f07e2 0xfd424e86610cb2 0x2b6c08281a087eb)) (q (w 0x9f44d548b185c6 0x75c58582e305ca 0x249612e81ee916b 0x1cd249dcab10e99) (w 0x119a349cc330d26 0xcbc3ed493f9286 0x24c44f1494d8e4e 0x78601881e09263))) (q (q (w 0x257e0be8899186d 0x2a3a290c02f0a41 0x22444bf496b8bc6 0x82427348df91be) (w 0x9c40c9825905fe 0x4ac6408a1e84e3 0xff425884d4933f 0x26ce0a68bf89357)) (q (w 0x1b7a4e2c1f91721 0x2c08849e984ee 0x2dc31641118006 0x2a431640b7887e) (w 0xbf4020443f8892 0x1b52020c1d10a3e 0x2a40be44498316 0x19a054c0d90236)))))))) (q (q (q (q (q (q (q (w 0x2c5d8406782a6 0x18b617d8b4081b3 0xd2c1a381e50f01 0x280e259849893d7) (w 0x2ffa504cacf0fd9 0x3045b04a1f852e 0x26f41304a3d82b2 0x83c16c8be704b2)) (q (w 0x26f6086876085b3 0x67a522c0ef0ff5 0xb8416f81d5052e 0x292e25987ee9493) (w 0x83c5b189dd0019 0x29a624187fa93bb 0x1d8253bc1d70a2d 0x97253ec1090206))) (q (q (w 0x9d40f74a819576 0x24061ba8900950b 0x2ae60068007179d 0x1eb255dcb5d138d) (w 0xc3a55ec6f101c6 0x1e32560c22d0446 0x23340f745ef8bde 0x2b0e66c8a708f1b)) (q (w 0x257e516895f0fa5 0x28b629a83dd164d 0x5aa0e4c1c915e9 0xe842874ac78422) (w 0x82460e450f94e2 0x2b3667787e894e3 0x7ba56acc0d03dd 0xcc1c44ad9958e)))) (q (q (q (w 0x9740f0825895c7 0xa8606382a083c3 0x2a42577c3210572 0xe845714a9183d6) (w 0x20ee13e883a95c7 0x2bc62d585270939 0x364544814f0125 0x25445e240d984ba)) (q (w 0xce45a24af58f72 0x11ec31b4af78676 0xac44d7447b88f2 0x46c0f48019044a) (w 0x60408e834b0152 0x9ac136885283d3 0x1db2112c349068e 0xd1a158c403080a))) (q (q (w 0x224c1a341e983d2 0x221c25c872890a7 0x1f8417687c89127 0x24ee49d87c2935f) (w 0x197a593c3d5074d 0xc2a32fc067042a 0x29d6309895514ea 0x305a594c27508d1)) (q (w 0x24f60718465127a 0x2d0e60b893912fd 0x1194233843d0839 0x21541dd8a9a883b) (w 0xfdc232443d8e56 0x2dce2ab8832968b 0x7ba5c1c2ed1111 0xbb44c94b9184c2))))) (q (q (q (q (w 0x9740f888cc9327 0x3ec58d4ba18422 0x2ec62728b849637 0x2d1a5ddc2eb15ad) (w 0xbec31f4b47842a 0x34c093463f85fa 0x2f1610881ee81a7 0x2f3617d828b05bd)) (q (w 0x24fe076893f1561 0x26fe25489bf0955 0x9645e7c2730d59 0x17c25fcc28b06f6) (w 0x1faa2f8c3491232 0xf9a48cc7f91412 0x83c5fc43e787ba 0x2ea65d487449413))) (q (q (w 0x2ffe0ad81491331 0x14da605c5571059 0x11f431c45378422 0x114447785e89847) (w 0xa6451a8a150cda 0x7cc4d48c1c942b 0x14146708a72946b 0x16ea539c2990d22)) (q (w 0x286406b8cc500c2 0x11f46278bcd057e 0x281c41a8829104a 0x2ef2613cce114f6) (w 0x8cc6138be505fa 0x33842708a0714f6 0x29cc41a882901de 0x1c6c19d8a58977b)))) (q (q (q (w 0xb8c52d8be503b6 0x296607d82e505f6 0x29cc5de8a011802 0x11f441b87e90532) (w 0x29ce41a8829104a 0x28046008a590a09 0x280641b87e90532 0x2f9438d833b0bd5)) (q (w 0x1fa417282fd14b6 0x1e4c0eb8c8a94b3 0x1a44270883114b2 0x280441b8c4f0532) (w 0x20a441a882508fa 0x13840eb8640977b 0x2ef417d8a150f26 0x11f45398a0101de))) (q (q (w 0x190641a8829104a 0x238432788d518a1 0x24dc60f861f0b06 0xc9419d833914f2) (w 0x313c14c80ef0bd6 0x1bd417b8a5b0e36 0x20a4412847d0c82 0x23863f48837106a)) (q (w 0xdc0f785151945 0x7e40fe8a05171e 0x209a0e7cc01039e 0x4a40a6840d16f6) (w 0xc1416189a918a2 0x1c6c4708c01039e 0x190437a82f714b6 0x1fa4414882508fa)))))) (q (q (q (q (q (w 0x20ba0e7c835106e 0xa6424a8adb1912 0x10ac5d34495839e 0x14c25684b3104e) (w 0x296c38d85eb064a 0x17ae3f4848b05ee 0xb8c52c850d1641 0x33b45ee80ff0d22)) (q (w 0x125407785eb0dea 0x20a441b8835039e 0x28120e7cc4f0532 0x322224ac039006e) (w 0xc468245eb83aa 0x28d45f288ba8c83 0x7cc14c8a070466 0xb7c1718a7b057e))) (q (q (w 0xc5c60941f38532 0x5640ad866e8467 0x238644d81869177 0x350a500c00b165d) (w 0xbec50c4a5982a6 0x29ce0028d369433 0x102298c0050a61 0x11bc283404184f6)) (q (w 0xe0e1b4838284f7 0x143a283c00b1479 0x70455c450f99b2 0x1e7e0cc879e8383) (w 0x128a51ec4eb1521 0xd4c05b44a382a6 0x27760a989dc816f 0x27aa32fc00b0cbd)))) (q (q (q (w 0xdb41c149eb832e 0x277604789dc8707 0x5fa548c211166d 0x1d41348897912e) (w 0x152e11e854a80eb 0x2a9207ac0f516d9 0x56c2954ab988fa 0x2c8655c87448a57)) (q (w 0x32824eac9d50e69 0x1ce43a283471222 0x24e649c88e8965f 0x692122c2451259) (w 0x98c3da4b37870e 0x11d40a88b368f6b 0x264621589911876 0x86402c880f0361))) (q (q (w 0xcf45db800c966f 0x2dee6128d08867b 0x1c4a41ec83d0ea1 0x12b425f84a9123a) (w 0x62c36d491d892e 0x2e9e09683f48db7 0xcf65cc8a3f0679 0x1cfc41381390f9d)) (q (w 0x10bc14e8580977b 0x7c60f88a6497bb 0x24a532c05b0791 0x2d2600c0050016) (w 0x27543a74c27854e 0x26be4d787aa9857 0x1d12616c2ed12fd 0xcdc3f14c2f9892))))) (q (q (q (q (w 0x209a619c97d0e26 0x9d45e74c3799ee 0x12a459684aa979f 0x4661968118965b) (w 0x253a116c22d074d 0x23446624c4384fa 0x222a468c2fb1432 0xc3c188832d0502)) (q (w 0x73413a81fe988b 0x2fb65f6888a83ff 0x1d263df80ed0e91 0x2b7c05e81a50b01) (w 0x29741e08471094e 0x31a2624c8c50856 0x312e26984d707fe 0xc2c026821f0f3d))) (q (q (w 0xbdc3a7479f861a 0x9d40e446e78dce 0x31ae5fa80b88393 0x130263ac47708fa) (w 0xa0434244c187aa 0x1a36209868c8d0b 0x1c4a640c54f0e51 0x30943e9812d186a)) (q (w 0x30d6640871a984b 0x320638d832b0fd1 0x22f2644c54f0e7d 0x12541c448bd8a9e) (w 0x1e4c0fe85149917 0xbdc38a4c8d83a2 0x11941f784d69923 0x176433385dd1282)))) (q (q (q (w 0x2dae0028b6a9927 0x14f2648cc910dc9 0x32a6108835d06b2 0x2f44a74cb1958e) (w 0x13841424cb98536 0xcac4e186ae99eb 0x11442688c3c9387 0x1f221b3c42106ce)) (q (w 0xb44268c06f193a 0x178c30788f71132 0x19c452987fc987b 0x17bc3fd848b187a) (w 0x30f637887ad01ba 0x305c010804b0001 0x23dc0be80a905a2 0x1aac2f185cd0c1e))) (q (q (w 0x1ff42c286390b3e 0x374245875f0fca 0xb4460b84d08153 0x3742f1860f11ee) (w 0x134433880a889a3 0x17bc3d687fb187a 0x16143fe40a98de2 0x10fa268c6ab0c36)) (q (w 0x8403d8c3d8732 0x5f408e811b05a2 0x178c2e6860f11ee 0x135c26983cf09a2) (w 0x122c3af87e50fe2 0x93c16844d181ba 0x19c42f1860f11ee 0x37405481ef09a2))))))) (q (q (q (q (q (q (w 0x17bc3d687fb0de2 0x1d8410985ec8153 0x107c216838106e6 0x1fcc23884730ca2) (w 0x3f43b044d18fce 0x1a9c1874c9d81e6 0x9642868b848d4f 0xa4423a8bcf1862)) (q (w 0x2ee43f98323018e 0x26145a889630646 0x61c24b856b0a42 0x82c51a4bb9993e) (w 0x33de5a88984993f 0x2aba680c8e71a96 0x2a54251832302e6 0x16c018810b03e6))) (q (q (w 0x283467b4a9591ce 0x1fb2557c10b11ce 0x7cc3fc8cf79772 0x266c5a34d058216) (w 0x239c02c805b152a 0xc8a4cdcd05155e 0x1d846978297193e 0x1fcc55780311336)) (q (w 0x4944fe499b91ce 0xa5c3b08b371782 0x1fb45b887310432 0x266c68080591772) (w 0x42c47381f30ff2 0x10ac55041f38fce 0x1cc6472890c8433 0x844594833919d5)))) (q (q (q (w 0x19fc4c2843b121a 0x1614588499b8fe6 0x241c5d58372952b 0x223c1f284a4955f) (w 0xea61d4842b0816 0x29121f2c8e303dd 0x1eb412f81d503ae 0x178c5148a6300de)) (q (w 0x1fec23e84d70ce2 0x75c62f87ac8817 0x135c33885e304be 0x2b8c4ba488f88fa) (w 0x223c0378ab10f5a 0x135c33885e308ba 0x1ce433f83fb08fa 0x1fec3f785630ace))) (q (q (w 0x1ccc618488f8d9a 0x345c4fd87c891c7 0x9f417287ed1446 0x15c4457840d0826) (w 0x13843fc85850ade 0x135c33386bd1862 0x117428784db08fa 0x223c287c67f07f6)) (q (w 0x1fec3f785630ace 0x159c287488f8ffa 0x1ff43fd87ef0ac6 0x109c261898a8a1f) (w 0x30c44cd87c893f7 0x1fcc4fd87ed0272 0x32ea4cdc1290fce 0x9643fc80a905aa))))) (q (q (q (q (w 0x3534486845b013a 0x129c4e982110e62 0x26fc21383c713f2 0x4b409587ed0f92) (w 0x10243b0899b0e2a 0x101c3f387f31566 0x143c39c840b0252 0x157c3f7888f11c6)) (q (w 0x19fa16ac3fb0ace 0x223c16a84098326 0x2a43fc42d58ace 0x2b7c082873912de) (w 0x102e3b087e714fa 0x1ce43fc894f0151 0x26dc46e8aaf0186 0x30c420589f309a2))) (q (q (w 0x1d843f787e70fe6 0x14344fb88ae884f 0x102c3fc84750b0a 0x2ecc6188535077e) (w 0x108c378867f084e 0x238c2048761091e 0x1fbc2af856707f6 0xb543f587fd0ff6)) (q (w 0x101c3f387f31566 0x22c4e88a0a8813 0x109c4718760884f 0x102424586f1091e) (w 0x1f9c3f98ab3080e 0x1fec3f7855f0ace 0x238a203c2d50fd6 0xe32204c55f0ace)))) (q (q (q (w 0x102a213c4ad1316 0x1c540a389b7193a 0xc945f887c9065e 0x135433489550b52) (w 0x22143b0842d084e 0xea43fc85850cfe 0x1ff461887e70fe6 0x51e1fd87ef0ff6)) (q (w 0xa043d68105129d 0x1fe42c2857104fa 0x1af444283bf0ec2 0x13543e486670cfe) (w 0x28b4259896909b6 0x30c40a387ed1766 0xfec3f787fb0ffa 0x157c2b384070812))) (q (q (w 0x261416a87eb0ac6 0xb5655381ee828f 0xea644083370e4d 0x15d42b884131661) (w 0x101e23e846087f7 0xb8417181fd17cd 0x224444c440989e6 0x145a5440b92fe)) (q (w 0xd1c1318ce4884f 0x2ec3aa445b8696 0x134653187088177 0x143e25684a916c9) (w 0xc52c840f13b9 0x131c6194535841e 0x25dc64a455f864a 0x17c02e805715fa)))))) (q (q (q (q (q (w 0xc396872101de 0x1d561e08c348acf 0x12b45b285670952 0x153c38d48818e42) (w 0xfa41df8c34911f 0x159c3aa84a9137e 0xc396872101de 0xa3c676866c87d3)) (q (w 0x138411a8a4119e2 0x14c372888f0e52 0x1cb439080ef0016 0x220438a855f0006) (w 0x2e2419f43e987d2 0x75c504895b0c0a 0x1cb439080ef18fa 0x31f22afc7250006))) (q (q (w 0x143c02b856792ee 0xc396872101de 0x11c40fa8d3a8c0b 0x2e429e80ff08e6) (w 0x11dc23e8b670e52 0x1cb43028905111e 0xfa4395872f0e42 0x181638a855f1866)) (q (w 0x16f405c8cd70615 0x1aec23e8b6705ca 0x143c2d489051472 0x30cc302820100ba) (w 0x1cac5c9855f0e26 0x1cbc390872d07d2 0x16c2b3405d8e2a 0x1c84077805d00c2)))) (q (q (q (w 0x30ca02ec0030e5a 0x2e21f4c3250642 0x277c531872b118a 0x56c0aa87130e12) (w 0x18443aa850f0252 0x1c441a3861f0bb2 0x12b438a805d18b2 0x26fa287c72116ca)) (q (w 0x30cc1de8bff0d0e 0x12b45b2850f064a 0x32521dec7150e42 0x1c54619820f042a) (w 0x1c7c1fa871a8a1f 0xc84094815b1a82 0x1c841928c330a1e 0x1ca2287c3bd0e2a))) (q (q (w 0x153c0438bfb0426 0x173c387871b175e 0xd1c313890f09aa 0x1c5402e8c590a1e) (w 0x1dc202ec721077a 0x1c4c0b080c30dee 0x21e094871f00ba 0x103423b8a5d0171)) (q (w 0x126c47284d31942 0x189c32c86f7121e 0x1c841a3861f0c42 0x4a402e872d0e32) (w 0x1c9a043c71f010e 0x13840f783bd8aaa 0x15f461a87190e62 0x23942238c7b058e))))) (q (q (q (q (w 0x143e02e87190ce6 0x103438d83ed0931 0x135423b80b914ba 0x196448784d31942) (w 0x143c1a3861f0c4e 0x2eba287c72d0e42 0x243c38484d5031a 0xd1c31086271072)) (q (w 0x1cb439080530dca 0x1cbc043850f0e26 0x2e4c51c40878e3e 0x15fa287c72f0e5a) (w 0x157e21880c30ed6 0x134c650847718d5 0x159e1a38627121e 0x19cc218855f0955))) (q (q (w 0x17439687210ace 0x21e287872f010e 0x97c287c5650a21 0x28da2afc1d9163a) (w 0x159e1428431141e 0x17a617285e918b1 0x1c743968ab90e41 0x31c2be8583085e)) (q (w 0x159c4cc87150bd2 0x11f46198a468c0b 0xd9c38e87210e2a 0xa7414a872f0b2e) (w 0x18142bd85810b06 0x1cb400285670e3e 0x285462c429580ba 0x26645238ab91866)))) (q (q (q (w 0x117438a872f0e3e 0x165e396872108fa 0x23a41c789eb18d1 0xc7c206827d08c2) (w 0x1cbc38b87230f0a 0x1816396872108fa 0x1814094815709a1 0x18a42f1860f0c9e)) (q (w 0x22bc35586a1064a 0x316455c859f126e 0x19cc38a85050e22 0x1c8423e805d052a) (w 0x1c9a268c5970e5a 0x3ec1bf82e10bd6 0xb946488c590b2f 0x1c542688c33126e))) (q (q (w 0x11f402e82950ce6 0x3242268c72d0e42 0x165e39682e50b2e 0x1341c780af18dd) (w 0x11842318ca109ae 0x193c487830d0616 0x11f430f86270c22 0x165e2cb8c588bd7)) (q (w 0x1c4c61985eb12fe 0x5c38b870b0e46 0x19cc38a87210e5e 0x9f4396805d052a) (w 0x160c2bd840d0afa 0xdd464d45eb89a2 0x118411f81c30a06 0x181c32788a111d2))))))))) (q (q (q (q (q (q (q (q (w 0x11f438a861f0c46 0x28f2302c72d0e42 0x118411f85030722 0x183c32788a111d2) (w 0x134c33886670cd6 0xd1c1a583350b46 0x14143888c590c0a 0x15ec13e840d0bd6)) (q (w 0x13442c1858f0afa 0x1cbc396870b08fa 0xa5433987150e42 0x13c2d6439180ba) (w 0x26645198a6f015e 0x23ac51b842b0e3e 0xb3c0f280d70b62 0x1c5c385872311d2))) (q (q (w 0x2e439080170e5a 0x1cbc19a83310722 0x30cc2828c590e22 0x1c5402e82950ce6) (w 0x1a8463184d289a3 0x13443068607121e 0x3164390872f0e5a 0xa543398c330a0a)) (q (w 0x1282268c71500ba 0x349407e85038ca2 0x341c52e457b88ee 0x134444e8a528b47) (w 0x1c7c20687210e5e 0xe4405c85a30856 0x19cc619850518b2 0x134638a805d052a)))) (q (q (q (w 0x29bc268804f0169 0x25f4198857b1466 0x1c8400b856b0e2e 0x1c7c4cc840d0e2a) (w 0xa5433985a30856 0x1cbc1c880b900ba 0x12641d88086802f 0x10341a3861f0cb2)) (q (w 0x10ac38f8999002e 0x17414a86730b46 0x165c38a83910172 0x17414a86730e2a) (w 0xd2c1228ab0802f 0x21e31485e30c1e 0x11d2122c0fb0ce5 0x30d214ac42f118e))) (q (q (w 0x5e250801709c2 0x195c327862918c9 0x3cc07e86728723 0xc9418f8c3281fb) (w 0x266438a85e91472 0x314396872f1726 0x19cc6298017085a 0x3f46a2850300ba)) (q (w 0x17423e8b670172 0x16ba07ec4770e5a 0x2d0c30f845f0d7a 0x3f607e872088bf) (w 0x13463888c59010d 0x140e08081070ce5 0x61c171831904c1 0xc8a282c09103aa))))) (q (q (q (q (w 0x296414b8a0d146a 0x29244fe85050ce6 0xa5c10283228af7 0xbf43398a5919e2) (w 0x2f3438c8a490a0a 0x165e63e805d0a06 0x165c2e7857b0e1d 0x17428187190e4a)) (q (w 0x17428183648af7 0x168e07787208b2f 0x1cb42cb80c3129e 0x140c00b84270ce6) (w 0x22ba2cbc05d0af6 0x2ebc58582e51726 0x165c0c6872101de 0x140c07e872d084e))) (q (q (w 0x165e00b857b00ba 0x1cb43978c3315a5 0x17ae00b872b01fa 0x9a43c28c33125d) (w 0x19cc36087210bd2 0xb946488bc1031a 0x3f439681870bd6 0xef2281c05d0a06)) (q (w 0x1c6417286eb1a22 0x165c387850300ba 0x15ec2f587150af6 0x10342d745038e2a) (w 0x55c35e84a704fa 0x1a8425689991442 0x167c55283251866 0x1c843978b9315a6)))) (q (q (q (w 0x3f439680170e56 0x140e38a850318b2 0x19cc268854d0171 0x347c12f855f03ae) (w 0xd2c563826309ce 0x1aac25689990c52 0x2b4c2cf8aa51866 0x1c64390872f1726)) (q (w 0x1cb400b872b00ba 0x140c384871501fa 0x26541228a4889a3 0x109a122c05d0e32) (w 0x2c2c2d1450381f6 0x914281867301e2 0x13441728c9118b2 0x1c5400b805d0e5a))) (q (q (w 0x30cc3c28904848b 0x5c395872d0e5e 0xb7c061872101fa 0x17433985e901e2) (w 0x31643968c9105ca 0xdfc1de44d18e2a 0x3244172870f09a2 0xef638a8c590e5a)) (q (w 0x30d2122c24518f9 0x30cc3558629158e 0x1cbc5c98ad30b3e 0x1cb400b872b0e32) (w 0x1c542e7870f01fa 0xef40eb85a281fb 0x19cc50c89950546 0xb946488c591782)))))) (q (q (q (q (q (w 0x174396824501fa 0x2bea00bc715002e 0x30ec4c8815102ae 0x7742368ae080bb) (w 0x916488897e81fb 0x1de44ee820f07b5 0x299402883ea877b 0xdc282891e80a3)) (q (w 0x13460eb8a7705fe 0x5822bdc28f0cd9 0x5862708cf5139a 0x6040be807305e5) (w 0x244047866e8b2f 0x173e17788888b47 0x1e922f4c65d09ad 0xd0455b45eb96e6))) (q (q (w 0x197601a88cc8c0b 0x19bc56f814f1219 0x1972339c5eb1036 0x300c2f586730122) (w 0x206c43883bc8cbb 0x19740a980030bd6 0x1bc13189028cbb 0xb645d089610ff2)) (q (w 0x10ec486867d064a 0x83c00580d710e2 0x2e9c41942d98bd6 0x52442a872b096a) (w 0x19743a682d91176 0x1fe216ccc030006 0xbc466465d8692 0x2b7c3cb402f806a)))) (q (q (q (w 0xb64601802f0cde 0xb6643085eb1036 0x1c0a339c2ef05a1 0x123c196878500a6) (w 0x2224216886113f6 0x2ad433783730ff2 0x206c438887d112a 0x2a5c2f58d491116)) (q (w 0x21143ef8d310d0f 0x2f840c0874c8d83 0xc2c13e894f01ae 0xd1c30f85d90c22) (w 0x1a3c172806f0402 0x75c68b825f04b2 0x1b962f584e51036 0x1bae6948923082d))) (q (q (w 0x20cc1f8879b10c1 0x18642f0890f082e 0x17ac12e8201061e 0x1f7c445812b065e) (w 0x27a237bc74d0e56 0x187c2ec88331476 0x4ac19785eb0692 0x222c37b87f904c6)) (q (w 0x1bde3ef872b0e9a 0xcbc32ec2630cb9 0x24a385c88b0e56 0x9bc1018097008e) (w 0x17ac12088330a9e 0x179c2fa85fd043e 0xd1c10f82a703ce 0x96401887f90692))))) (q (q (q (q (w 0x187c18782010e16 0x1bac2ed85d90c26 0x4ac37b806f082e 0x17ac437877f0e9a) (w 0x222c3ef872b065e 0x183c2e782d084df 0x1642153c4d50ce2 0x11142458a8b0356)) (q (w 0x16a42d583ff07fa 0x199c35884d50c72 0x14c3fc41ab897e 0x1cac43084bf1112) (w 0x17d624588888bcf 0x18122f3c5e70e05 0x22243088a5f05da 0x199c487825d0402))) (q (q (w 0x1354131826b04da 0x1fe436f86d5124e 0x218425f85e7031a 0x1cac19785eb10de) (w 0xbb4143879e8bcf 0x904437858f190e 0xd1c444826b0bd6 0x25542d487f9124e)) (q (w 0x19c433486290b7a 0x1b7c36a80a509aa 0x179c25f808d0b46 0x9bc601852310c2) (w 0x1f7c2f5872b065e 0x2c459f40a59116 0xc3c1868ac10406 0x6dc0da833e8163)))) (q (q (q (w 0x2ff40c8426f82d2 0x17ac0b488bb03b2 0x3941e642879aa2 0x1f0c038807300ee) (w 0x5f424e85ab0dbe 0x255413b8c0d02fe 0x188415f85d90cb2 0x8dc1a48b410c3e)) (q (w 0xc942f5877f04c6 0xba41d340718ff2 0xd24156822707b2 0x187c0b385ab158e) (w 0x176c2ec85d312aa 0x1bc0eb817f0f86 0x2fb403889d304b2 0x1d346a8828710aa))) (q (q (w 0x4a4291881b0efe 0x1fe40b4872b064a 0x222c18a85eb0422 0x7645d8407184de) (w 0x55c0a982610cde 0x8440388185029e 0x2e0c3e140718bd6 0x21f41a382e51a2e)) (q (w 0xc3c30885530c3e 0x17ac15a832d04c6 0x1ce44588330ff2 0x2d020b3c2fd0c59) (w 0x84448684690572 0x59c58541858bd6 0x37c07687030f86 0x1f7a0b3c5eb01ae))))))) (q (q (q (q (q (q (w 0x11f4444422780e6 0xa1e15b894e84df 0x206c563897f0fbd 0xe1407742ad8bd6) (w 0xb9417687c31a2e 0xad62f587f9055a 0x206c1748a490f85 0xba616c82e50bd6)) (q (w 0x3ba1c2c1d71419 0x1b521d3c1d503ae 0x222a1e6c5eb04ee 0xf343fc8927097e) (w 0x17d426b43d984c6 0x222c4cb8627121e 0x62438183cd0ff2 0xf6613183d90e56))) (q (q (w 0x163e19c81410875 0x2bfc46684770055 0x222c33785a3032a 0x259418e846b0576) (w 0x8445ae87f905b2 0xae2f5858f0e56 0x163c0158071192d 0x9d413982771682)) (q (w 0xae60182630bd6 0xae01583d90fbd 0x1fe2038c5e91089 0x13521ecc62912fe) (w 0x298442244498892 0x129c337840d085a 0x12b4259885511f2 0x1c0c32b86710892)))) (q (q (q (w 0x173c1ec44499806 0xf66381888b0892 0xadc3728a6d1681 0x2f84445894f065a) (w 0x1fe412c868f0412 0x17ac40d81d71a2e 0x154c43e8c030056 0x1b5403844499066)) (q (w 0x97c337808d0206 0x243c16881c30d1e 0x187c31380d70c0e 0x17ac17586af06ca) (w 0xf6439587030056 0x1c63fc84490f86 0x17ac0388b8f16d9 0x175c03240718056))) (q (q (w 0x3843388a310162 0xa9c26a86110cb2 0x2fb419781ab0f46 0x544445872b10aa) (w 0x70c36f86d5027a 0x80412c8c551512 0x1f0c038812900e6 0x206c40c877f0892)) (q (w 0x1c0c01585eb0482 0xd92032c8330a9e 0x24423480d915ee 0x2fc44e98211011a) (w 0x21f403287df05b2 0x21c44198c030aa6 0x19601585eb1036 0x222c4448d450275))))) (q (q (q (q (w 0x24346a680c70f86 0x3d4601866f0ff2 0xb6403281890e56 0x1c62f5802b0ec6) (w 0x53c54482111805 0xac2f5881b00e2 0x1940c480a48057 0x9bc512402b8056)) (q (w 0x1c623e88b680cb 0x20cc1fb83f100c9 0xac3a680ed1276 0x1a1c42a40658f86) (w 0x9ec3ef81f50272 0x1b7c12f89d31796 0x6040be8a8f00de 0x20cc27c802b0e9a))) (q (q (w 0x89a052cc030bd6 0x2c612e89d30402 0x1d342f5806f02f2 0x23e433740f58056) (w 0x1cac42a84c3085a 0x206c438812b0272 0x844577890c8357 0x3d40bf81ab0fbe)) (q (w 0x35c23984710702 0x1d342f586d3014a 0x1944228c030056 0x3d62848568814b) (w 0x9641f083e7047a 0x206c5f88211030a 0x10f20c2cc030bd6 0x6143ef812b0272)))) (q (q (q (w 0x23dc38188a70922 0x1d3440d887102fe 0x21143e18c030056 0xad2032c0a500ca) (w 0x135c338888b0c52 0x194419888907e2 0x19660180a508ee 0x187c44582b51111)) (q (w 0x300c03280a58bb2 0x1b040b3818080cb 0x215430f86e50bb2 0x222c09c82ad065a) (w 0x1fe4015874d00e6 0x97c0378d1705ca 0x8443ef82090402 0x300c03281d704b2))) (q (q (w 0x2512032cd510bd6 0x2940bf407387de 0x2c605885ea814b 0x300c058806f0149) (w 0xac3a680650252 0x8ac1ce81ec80cb 0x26c26a844307ae 0x177c2e18a290132)) (q (w 0x2960bf85d90cce 0x1cac3ef86a505d1 0x222c57f899719c6 0x21bc40c877f099e) (w 0xc9413187f90696 0x9dc36f84050cba 0x2222058c0650bd6 0x98c3fc834b05ea)))))) (q (q (q (q (q (w 0x16642d2416780ca 0x222c43788190566 0x2c42698167045a 0xd2c05284050806) (w 0x255430f86670cba 0x1dfc0bf85db0bb2 0xac3a6886f1032 0x1b7c3fc852304c6)) (q (w 0x9d45a082a504ee 0x29603285eb04e6 0x9dc36f80771065 0x1d3405280650bd6) (w 0xf6c21d40a58056 0x33a2058c7df0422 0x135c26a839d0036 0x240c2e1890f0136))) (q (q (w 0x265c19686250c4e 0x21bc40c877f1116 0x1fe41e680a504c6 0x17ac13b86df00ee) (w 0x20cc015874d00ca 0x9d41398b410162 0x1942f580a50252 0x2b2200dc8611806)) (q (w 0x7645fe402b83f6 0x29611b8c1880cb 0x2d32058cb5703e5 0x2ca41398c0d16ba) (w 0x75c12c87f317f2 0x3034052831c82cf 0x59a052c1d704b2 0x158429d41678422)))) (q (q (q (w 0x25dc02d81d704b2 0x4e40bd41858ec2 0x24a0bdc7ed1232 0x6140058101013e) (w 0x253c0eb897704b2 0x22c40ce82fe813f 0x1d8405e80c103ae 0x253c04f87e70426)) (q (w 0x6ae53487ea830b 0x6140d5896f02f5 0x22c406b81670f92 0x2f8439c80c103ae) (w 0x1d8407886f10fce 0x1bc4a7809f0426 0x1fb4681891882f7 0x1fac37884830e72))) (q (q (w 0xb0c3fd83b7030a 0x5ec12f81f9183a 0x1d845f080c101e2 0x27c10482131162) (w 0x1f240eb87f30fce 0x30344a780d702ce 0x11941fb8180813f 0x1aac35085e30c9e)) (q (w 0x1fa43fd84830b42 0x1ce437887eb0a32 0x41c07d8adb0a2a 0x35c172809f006e) (w 0x27e0eb894f181a 0x2e3c01b85650a29 0x59c0eb88ad0ec2 0x97c480897482f7))))) (q (q (q (q (w 0xa8c18281f103fa 0x59c0eb828d017e 0x5ea0c2c115013e 0x5dc0c288ad0222) (w 0x4543f5816703ae 0xe241d085688223 0x7f45af852f12ea 0xadc1828a6d03e2)) (q (w 0x247c26f8adf1656 0x75c3f381110e72 0x29a408a8167013e 0xa345e741118fd6) (w 0x4563c7809f0fe6 0x16142b8896b0d35 0x1b343fd87fd09b6 0x1ce413b87e905fe))) (q (q (w 0x45445680d701ee 0x6c04f827d03ae 0x59c08886f10a06 0xbf453841158f1e) (w 0x45468b8259056e 0x75c3f981110de2 0x81a088c78f013e 0x345c12c8b8d03fa)) (q (w 0x8e44b6411583ae 0x4540fd8231169a 0x1fcc5ad84e1051e 0x14e208ac09f03ae) (w 0xa340d9805b0aba 0x198c44a8c090d5a 0x271404f87f30fce 0x5ee4bb8167022a)))) (q (q (q (w 0x1ff40c085851851 0x22b439c80d70ff6 0x1f9c356828d16aa 0x27c13e81d70fe6) (w 0x1bc0b381150036 0x25dc0bd84db04e6 0x5ee0b38115138a 0x8c414689bd1159)) (q (w 0x1fcc4e2817b0426 0x45404f816703ae 0x14bc0a3856882cf 0x8243568a6d03fa) (w 0x59c68b8259056e 0x1fcc04f81150222 0x27e618878f03ae 0x86c0d880f113f9))) (q (q (w 0x345c1478bce81e3 0x10ac3a94111981a 0x6a0a3c583022b 0x51c00d4115822a) (w 0x59e68e86fe828f 0x345a0bdc27d1819 0xbc0f7418585ca 0x7b65ac801a8357)) (q (w 0x7c625784b10ed9 0x31220f9caf30035 0x20e400d41f5955e 0x1b2403b87b283f7) (w 0x81e63986e083fb 0x6a104c4f70579 0x3b405c421b8b02 0x8ae4e6843a844f)))))))) (q (q (q (q (q (q (w 0x1ccc29b8bb301e9 0x8f412c8ba5133a 0x2f4407ac321046e 0x103c594822d8872) (w 0x10e211cc2110872 0x15a212ec2111652 0xa844e484cd173a 0xc40eb85090126)) (q (w 0x8f419d83bb04b2 0x2f444ce823713b6 0x8e420783230642 0x974108843909c2) (w 0x2e845b18bd08473 0x2ac212ec211081e 0x1d3c4db88471296 0x23456f87c50542))) (q (q (w 0x8e40e1803103ae 0x2a4402d825912da 0x267411b823d01ea 0x10e440f887517a2) (w 0xc8c13e840f0642 0x2ca412e806f0422 0x2fe207ac2110872 0x28ac431423790ea)) (q (w 0x2eec382812708ee 0x271c55d82bb0ff6 0x20d45ac82370f8a 0x1d3c017827d0422) (w 0xcc01484390dc2 0x19d412a80910116 0x1bc18a80c317e2 0x3d402b8129103e)))) (q (q (q (w 0xbe44b87fa8053 0x218a02bc0910581 0x215c4468beb07ea 0x22c13b8c1308a6) (w 0x84441a8129103e 0x30e07a80570e9e 0x30045448263005d 0x4a440f806f0186)) (q (w 0x844014831d064a 0xa607a80570e9e 0xbe5b080c713c1 0x6a014c0291749) (w 0x2dac00d4057957e 0x114431884468187 0x49e14e82850afa 0x2ac211bcd4509a5))) (q (q (w 0x199c2f1864f168a 0x2bc211cc0ed0ce2 0x7ba12ec65b12aa 0x33243e7426f921a) (w 0xa362ab8837104e 0xa8e09c832d0619 0xeda153c33917c9 0xf12156ca510b2a)) (q (w 0x2e1c11583e1029a 0x2f3c14984e50752 0xc945f8831d0876 0x8ae10888691026) (w 0x9f43df874905a5 0x15344868d4d131a 0x70c1e2819f0466 0x274c12c8031139e))))) (q (q (q (q (w 0x16ac25688ed17e2 0x2e1c1f08ca70a7e 0x189c40984e50a6e 0x8ac10886b90c1a) (w 0x155c0f7854f10f6 0x8cc39842b38aa6 0x2e1c1f089cf078a 0x9644e9803117e2)) (q (w 0x23a421c42b58422 0x2434503827d0f7e 0x21ec10882590386 0x155c0f7854f0aa6) (w 0x236462881e08577 0x2a24062833f036e 0xc45f882bb08a6 0x204c108825913a6))) (q (q (w 0x7bc2a7855310f6 0x287c46142bb8aae 0x78422d81a511ca 0x6d411e823b11ea) (w 0x96401882b50576 0x189c4098bf113a6 0x154c43d82110c1a 0xacc2ab81ef0a9e)) (q (w 0x7bc11588ed02ee 0x153c2a9887b0aae 0xb9c3cf40318c4e 0x2892115c1e70502) (w 0x324c0c083f707e2 0x8f606f847f0477 0x7bc159c1d50899 0x9cc5ec42b58aae)))) (q (q (q (w 0x30e417e81c88577 0x21ec15a82bb11a2 0x8f437f88130a9e 0x7bc2a9898d10ba) (w 0x335416e41c98aae 0xbec1098261139e 0x72447a8cff1872 0x153c43d855703de)) (q (w 0x263442e823d0dfe 0x155c0f782b30aa6 0x245c54741c990ba 0x25b400d42b38802) (w 0x18cc61b8aa4856b 0xb06285874e857b 0x6a16cc42b0035 0xa4c00d428f851e))) (q (q (w 0xb762be801a8527 0x6a174c57f0035 0x239400d42eb89c2 0xc562b584e685eb) (w 0x6a197c5790035 0x108400d43658aee 0xe86212801a873b 0x6a1d4c4290035)) (q (w 0x10bc00d43c58862 0xa6614c801a879b 0x6a14ec29d0035 0x27b400d429b8536) (w 0xf6e2b584e487b3 0x6a1f3ca0f0035 0x281400d4403946e 0x1086528801a880b)))))) (q (q (q (q (q (w 0x6a212c6010035 0x26b400d4429914a 0x10be3b2801a8857 0x6a218c4510035) (w 0x15ac48f43bf877e 0x11263a9801a887b 0x6a228c6b50035 0x2bec00d445b920e)) (q (w 0x138657c801a88d3 0x2c22272c56b1159 0x115400d44e78ad6 0x111e223801a88ab) (w 0x6a27bcb390035 0x2f7c00d4509969e 0x14e6348801a8a17 0x6a2aeca4f0035))) (q (q (w 0x2fcc00d457797ea 0x15f62b58be28af3 0x6a2bfc8d30035 0x313c00d45818f26) (w 0x1656628801a8b1f 0x6a2cccae10035 0x2f2400d45a39836 0x174e61d801a8b9f)) (q (w 0x6a2ebca010035 0x2bf400d45df8cda 0x15602a801a8bcf 0x6a2f4c56b138d) (w 0xedc00d4235846a 0x13ee27d801a876f 0x14822f5ca670035 0x15ac69d45218ad6)))) (q (q (q (w 0x17f66a3801a8beb 0x128a21bc56b086d 0x15ac2df44a38ad6 0xa16142801a8b7f) (w 0x6a090c1210035 0x1b7400d46018f3a 0x18b6462801a8c0b 0x6a263c4c70035)) (q (w 0xd6c00d417182e2 0x18ce2b5863286b7 0x6a31cc70d0035 0x15ac21a465b940e) (w 0x127e24f801a886b 0x6a138c56b04e1 0x29ec00d465d96b6 0x197e2b5865e8cdb))) (q (q (w 0x19f20e7c1cf0035 0x15ac562466f8ad6 0x1906320801a8cfb 0x6a343c9590035) (w 0x15ac5964495892a 0x1a96646801a8d23 0x6a357c56b1889 0x2f7400d46b598ea)) (q (w 0x1b56645801a8d83 0x6a2bdc57b0035 0x33d400d405d80ba 0xa5614a801a8dbb) (w 0x6a36fcaaf0035 0x3f400d416182c2 0x109e2b5842681fb 0x140a268c56b09a1))))) (q (q (q (w 0x1cc400d45038ad6 0xd9e1b3801a8dcb 0x6a265c4cb0035 0x15ac15046f79972) (w 0x159e2b3801a8543 0x6a37fcbc30035 0x44400d42198432 0x1c0e54f801a8223)) (q (w 0x6a385c96f0035 0x49c00d41f583ea 0x6e156801a824f 0x1412156c56b0579) (w 0xbb456342bd8212 0x1fb442b8d210c52 0x21742698a330ce2 0xaf401e81290012))) (w 0x27c4206847703b2 0xe413d8b6f02ae 0x55c48489990006 0x27b96de))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(11,1277980),(13,8671010171515831754866),(15,2535548817783202240660741470543901),(18,846849518089030855946956030024),(20,102816082419832),(21,127006882013353),(23,579422133974029852525640966282),(24,15791448857819310727199),(30,12215115830),(32,1040432130579177617),(33,14564114486),(36,792729752825061391),(40,39216972504261784159046697335961813135),(41,4464548965583463874585),(42,10604134430),(43,842266599142613106),(46,571997215002205999137251573874),(50,8671010148973494280327),(51,1058448728715944075),(53,1058448728380383377),(56,1292599620019085392),(57,26599578129825671523065882),(58,2398346971400487780369),(60,86871082655759),(67,15975272216737939382303),(79,127005874454574),(82,69823841746828046554751146),(83,10884029392041627942946),(84,71031107201812666079772703),(86,128655074910262),(88,7932942225441410826304),(89,846853145309220565352855535686),(90,282270278373146871828672757766),(91,2028471242300489109506482273075206),(92,1753174),(93,64683139704580399499280409),(97,1035946121862733938),(101,123615100291544634567647238),(103,6604497364079528575018),(104,977391082450165909),(105,65289853400914029070958728),(108,480377259018836667924221132934),(119,1035928528602734689),(120,4746564224211610338390597006606470),(122,1058448728514576504),(126,38386042735230309766337391595998986354),(136,8523422683936205430898),(137,963870386017198219),(138,777500097263769103972054827067),(140,4612172457769041354800),(144,121510666362994),(147,124257364500594),(153,8670987648019666911370),(157,37783396411920546150146077),(163,777492843671939859775008243771),(176,71032915280008501645238386),(178,6369444191570174390306302847287351),(179,15436283928),(181,96721223748140282277273656),(184,68915708536074926610923634),(186,14362542169),(189,1040432681274695731),(194,1040432131049119801),(201,1040428282691068039),(205,7158129427602614665262),(206,8670992152169519866010),(207,873790146729820294),(208,873792345753075846),(209,873796743799586950),(210,124804368777350),(213,1058448726903808046),(214,14905419600110310195234),(215,7158160946752088260742),(216,873793445264703622),(217,873797843311214726),(224,8412526041763293757582),(226,6863017558368784269427),(227,10847144907794660253719),(228,1035945574320955423),(231,102816619053134),(238,8523413684433464967302),(239,8080642278820653785222),(240,8486322025807343861928),(244,29233222134314316329596799643072931737703702249482),(246,1058472919313989746),(247,1425454),(248,117269494288334069109948482),(249,1017933926738837618),(250,4766938254073181667147432194490482),(253,1032479775902164654429017956383),(254,819734300642762767),(255,8560329682881969725576),(257,10994736874783114616842),(259,79172890517519),(260,134702188298408),(262,2990435),(267,837765199746654346),(268,986406525491798130),(269,124258908258418),(270,1053944579064422538),(274,960738189015586725194300145681),(275,117651435413527),(277,427413762655321143917864083924467887513646),(278,539798381052108873709928005752),(279,1441220608355999797),(280,1026919682966642856),(281,66195846811884692344004763),(282,1058472919582482546),(283,12987453666284765192284),(284,13023797680640209903647),(285,3579064714900919279638),(286,436896997912600601),(287,113643491624268673533354039),(290,1589839392301080632),(301,70729650663315482233585806),(302,126035128862779262621941786),(311,1058448728715903022),(312,69823362077433436214272115),(316,103916131229846),(317,7932942221043901390983),(322,124255217016946),(323,8523229028602338467990),(324,11289920815357093109778),(326,981886977710612511),(327,100617462112370),(329,102816485367922),(330,8523364136589078978674),(332,102816619585650),(333,100617327632498),(334,102816350888050),(335,837769598330101906),(336,950359589014364275),(337,94905288935630121780789279),(339,8375673092609590755485),(341,1040455772226904199),(342,65890921799030417100750904),(343,117269494144196338226946082),(344,117269494288329120636485649),(345,3579082724898160951313),(346,1062978720179241074),(349,129204361732262),(352,711652310518538270),(362,91269197053998),(363,102266997989527),(364,120410953375858),(366,134155586650226),(372,134154512908402),(373,129208120270962),(377,117570471193471488694116358),(378,7158178972145177116786),(380,4612208489316651565116),(383,1040455773099180166),(384,12416630936),(385,3449203),(394,15705333875),(407,124808731189362),(414,8671010170416856989871),(417,129204361584779),(429,107214867447922),(431,156547503123621811077211596800599509188642),(432,36573585126071831024336951),(433,14794739153262386675778),(434,134705409843314),(435,8338896712343852466290),(443,436896997912944662),(445,100617059385513),(447,1040432681274515591),(449,118210990121095),(450,8523238035801190350995),(452,117661167575174),(453,15705260122),(454,85768417288256),(456,103670001262959567227592760),(457,37783396492985339442847800),(462,118211795902578),(464,120410819158130),(465,968390482211307670),(466,119861063278730),(467,824254950284402785),(468,117112149532786),(469,127007620407462),(471,8154023894309080105016),(473,37783396492990289057341500),(474,122407096840658888262115334),(475,1099007517198532722),(476,12175328513094859710474),(478,4624869766891562727773359695814790),(479,1062978720179503218),(481,128657491853515),(482,120410684416114),(483,128656552321162),(484,128657491845258),(485,122105197422654854925770786),(486,118211661160562),(489,11843327642267988451354),(492,986406529451376754),(493,15436898419),(495,5829522438852700192782),(496,129207784546474),(498,1044962120431624238),(499,1017933926604423282),(500,765697708895248445),(505,765698808541700142),(506,3579082731498452017178),(509,111833681639768119432634418),(513,124259042738290),(514,842273746773524594),(515,12618117935304398225478),(516,8597025012095827361942),(517,37782289463144991978414102),(519,102816485294234),(520,127008761258150),(522,6715425585332478287929),(523,1288061931101593614),(524,1044962121573015718),(525,7505328435577908255056601729613842),(526,846853145309220564801958363154),(528,8671010171515966210162),(530,1058472920455127154),(531,6863013050369096867955),(532,1058473471284658290),(533,828762947421626482),(535,124259646742642),(536,124259109585010),(537,981902380739747986),(538,70730241085215083955568755),(539,69521278376613707965841523),(540,1884280),(541,1058449279075868826),(542,8523233532200489115763),(543,16617236399593237087901235419493253126),(544,13651153631026661310546),(547,846779544618819698),(548,777500097263769101223275757627),(550,126456119214177),(552,9003029041347177382002),(553,58639802126322834567553158),(554,559615093345517799776568885302),(557,1058472920589443186),(559,436943330768375441550184389349291197915186),(564,68312389450507019835555954),(565,103366643761299),(567,14497276099),(573,123314123386405015691821122),(583,118211795427475),(585,29319808829436374502596625),(586,896319142465953906),(591,68916815462319288170643570),(592,15436316700),(593,542274563620424977696712343667),(603,1040432681274490926),(608,2211030263823540322784191168659484),(609,8412710713539151020189),(611,846779546564911218),(612,14832844956),(613,986407080079573106),(616,69823804974937088873193587),(620,36574286124867379909812249),(622,194620672491619),(623,1058442130840871051),(624,1017933926738862194),(625,68613440138143526198296711),(626,6863013045421294633075),(627,6899902034917157068915),(628,15705358563),(635,1098981675721973874),(637,8154406737117355073650),(641,6863013050369298194547),(642,6899906538517120073863),(643,1053962721878532243),(644,124257230536818),(645,1017916332539568242),(647,127008761061542),(649,1040455769877454919),(653,1621353597059530792),(656,981902925864427635),(661,986391134678147211),(662,571996609764109550677930729494),(664,1035948325248360595),(666,8412557566959812698140),(667,1062978719843836079),(668,124256894992498),(673,96218677100583),(674,1639370194860736556),(677,130307833036989),(678,990912328974688403),(684,1819512530419695662),(686,8671014676764995158130),(687,127008761045127),(691,124259511984242),(699,986407080079450226),(700,1099002568590942322),(701,68312352552513623454531698),(702,810742502201925747),(703,846779546565165170),(704,842274297670320242),(707,13872496542212319518776),(711,1597554),(712,297140974714950986839901093940),(713,2515308503280075497729613917339700),(714,1098993770350174322),(715,963203791195364248658964037649),(716,8338874179505261527154),(721,986406527370879090),(726,14351864145614343323654),(727,13651153631026661179442),(728,14315123789751604543522),(729,14942159955973048975366),(730,15089733908562725388294),(731,15089887040847405711394),(732,3449143),(733,66196141802114400809312278),(734,3547451),(735,8523413677836462268531),(737,3481873),(741,3514649),(742,3547417),(743,71032472544640484764606578),(744,1445719259778662482),(745,8412701704137785655410),(746,117570471175457090184601610),(747,134150553231474),(748,3383583),(751,8338910223695174844530),(752,3514655),(753,3547423),(754,247603725700719154157431570448),(755,1058472919582457970),(756,6936818044912748806259),(757,1017933924591100018),(758,129207314784426),(759,12215058489),(760,37783211944481458322112560),(762,7785363769252576936051),(764,3383599),(765,8670956114573656211590),(766,873778601320824946),(767,3186995),(768,58639839069350577887559794),(769,96768433111086),(770,68312278770055771986509938),(771,3383607),(773,2066283061724846407694),(775,3547447),(776,3383611),(777,3416379),(781,13872496542762679066649),(782,80273610948675),(788,3547457),(789,1040449725516537879),(790,990912328974811250),(791,3187015),(792,16443408573),(793,7852679246),(794,14942313105852063088706),(795,15052993570294320398402),(796,990912325216264306),(797,8670987639222433071242),(798,3187019),(799,8043613682685285965914),(800,842273745229897842),(801,3383631),(802,3481935),(803,3187027),(805,711649014735487006),(807,3383639),(808,1040450275608019079),(809,34760196396652087829258262),(810,3514711),(812,3383643),(813,842273747041992818),(814,1058473471284396146),(815,71031291804385585078034547),(817,1044962122311065775),(818,1035908187906162790),(822,846779546565034098),(823,6899902032168378056819),(825,11437526291493953937430),(826,80273610948728),(829,1666447868389384290),(830,981904029939548275),(831,1884224),(834,37783396492986988307603485),(835,15369388146),(836,1058466873409265803),(837,1441249195926757435),(838,36574286205931623916429337),(839,96768768655499),(840,8080637785666051260531),(841,963870386419859479),(842,3416435),(843,544759813427198308464242081834),(846,15436824666),(847,11585118278274758623261),(850,8523287577596651708530),(851,37783211921946417352228890),(854,1026919683100868776),(855,94904919883651758474739738),(857,916177787583101432530488442964),(858,8080281956762583310425),(862,3383667),(863,1585386925803569249),(864,1017931725836279922),(867,1058449279075721355),(873,8523368657782637453447),(874,7896107292887120011378),(877,1035915336006549520),(878,1058472916428152946),(879,71032915325061543570718834),(882,581890458266250536891381235826),(883,711652308370792478),(884,684627416971264024),(885,4611951758295274070030),(891,8523220017003292156018),(895,824250001945419890),(897,8671010163816297185394),(901,1058472920119394418),(928,37783396492987538466078749),(931,1058472916629209118),(933,1040418382992457758),(940,819735405792378934),(942,837749804301860922),(944,80273610948672),(945,842269899086880907),(948,80273610948686),(950,14315123807345938333762),(954,80273610948704),(958,1012721393541574235948121702410),(960,123617277192009961460531234),(962,115459191160925),(964,98967590600828),(965,15704997946),(966,1058448727910498350),(970,1585333595798167632),(972,1917052),(976,1040450275608092807),(979,8560329705972183711912),(980,102815813828687),(986,96218407903247),(1000,117660227149882),(1018,2066283055127776673814),(1019,86321394204696),(1026,1058472370967634059),(1031,118761685377159),(1035,15705071695),(1053,11437787561850562945079),(1054,711647914283884559),(1055,19647258443769736931442730),(1056,1917157),(1057,549957784193497929607120731413282958934050),(1060,117656066662489),(1063,837753100084912186),(1065,2398346976348290105366),(1070,1884256),(1084,85767141990461),(1087,1022419930287661190),(1089,7932973748439779303562),(1090,1044962121572802695),(1095,10469859356),(1096,2629919),(1097,1053928081825964123),(1098,1040455773166362759),(1100,1288079525166702614),(1101,103366643605651),(1103,157784281120816),(1104,3449209),(1105,207262304403512),(1107,8412692696941886718105),(1108,3247018815222519611406),(1109,3088737),(1111,4464634536726706651192),(1112,532372856547274895651708911754),(1113,3088695),(1114,571983612963129057768741756954),(1116,2892091),(1118,1053941280395296847),(1119,4464634531777360625712),(1120,3579064711049407315990),(1124,1040449725516931207),(1125,129758144512043),(1126,1058448728514674830),(1127,122406174417886809864421391),(1130,1540347084392824919),(1131,37783175050993312446734415),(1133,1040450275608043655),(1134,990912328638914707),(1135,37782289463144991978414094),(1136,6936818032266620067982),(1139,968374535870169230),(1140,11437526296992653131814),(1143,16443408569),(1144,842259452384034894),(1145,819741997224288271),(1147,1288059732078305294),(1148,1058466873409249419),(1149,2629947),(1150,950361788171845811),(1151,4611978784842518511658),(1153,2398346971950243561486),(1154,37783396492990289057349692),(1157,5866722219609308495918),(1158,1058448728716075162),(1159,3514721),(1161,176478126571600),(1162,10588683330128273858582),(1165,37783396492986988710199325),(1166,542278794823679445675146977338),(1168,7158178969948368552070),(1170,96768432914478),(1171,29319845686888028321480733),(1172,80273610948732),(1173,96218878656654),(1174,11437373169657520111647),(1175,3579082729848245289008),(1176,986395533261389980),(1177,14765744323),(1178,36574286156372784414244886),(1179,4464634531777360658488),(1180,11843354666614263267366),(1182,284752808613717738307371589657),(1183,3210102802481504575502),(1184,3449175),(1185,2810143),(1186,3247018808627060531226),(1187,1040450275608289415),(1188,2066283061724846440470),(1190,8486340029207381065789),(1191,1040432131183337622),(1192,117659958714422),(1193,2892119),(1194,3416445),(1195,12214599737),(1198,986407080079843475),(1199,10552519497145680912406),(1201,788217356300238987),(1202,842269348257251467),(1203,14430003350),(1208,12765664863547799822362),(1209,127006881996969),(1210,1044962120432017583),(1211,1040432130981970062),(1212,15436333086),(1213,15704768542),(1215,1441220604597854264),(1216,1053928081825734717),(1217,524335),(1218,1425472),(1219,15503745190),(1220,2398328957551734079502),(1223,981870487116439579),(1225,48060446713487482973331513),(1226,842274297670213779),(1227,1441220604597854256),(1228,14631010397),(1230,129206173802669),(1231,2398342468350616248334),(1232,121508719919276),(1233,4612208495362153349176),(1234,37783211917445566571151389),(1235,3039543),(1236,102816753819802),(1237,1585320401255915597),(1239,102266795671609),(1240,1693481561117065272),(1241,68916852234211894783967389),(1242,86869271273502),(1243,69823878784448976383066262),(1244,128649974456375),(1245,2398346977998698528794),(1247,986400482137440410),(1248,83567246254135),(1249,2398342472749400956954),(1253,71032878224384719387189382),(1254,129207784136843),(1255,129207784038539),(1257,1058448728581857422),(1258,819742001720664094),(1259,13086695479),(1260,990912328639144083),(1262,8412557569709665673355),(1263,11585073225236054728730),(1264,986391134678106271),(1265,14698438810),(1266,113652309244507546731610184),(1267,66528306159694),(1271,702630265642000443),(1272,118211594215559),(1273,8412710711340798935190),(1274,120410617782426),(1279,129206173687981),(1281,12765709902292852555850),(1288,118211594494102),(1289,1292601819042373720),(1291,37783396411922745173434393),(1293,37781330205426611837419534),(1294,1292566082363932698),(1296,986391685037965471),(1299,134702725243050),(1301,3579064710499651502097),(1303,68916704768357243251392650),(1305,3579082731499056414746),(1308,4612208486566060326968),(1310,31738066224962816346259490),(1311,127008761045161),(1312,127008761110697),(1313,1585333595798102089),(1315,4612208489316584456252),(1317,68725718605888),(1318,940939013525403965817992208413),(1321,1585335794821455960),(1322,124807925784691),(1323,116009685147786),(1325,4612122915974116999197),(1326,118761685926023),(1329,1288077325875011610),(1333,1711502556964552764),(1335,3579082731499056414794),(1337,8486470650642897944723),(1338,126035128903319903525101618),(1339,1040455772025577647),(1340,1441218405574606873),(1342,968361341193633856),(1343,11437373169657520209951),(1344,6973675500414187045006),(1345,4464580488581832212536),(1346,11879653422),(1347,986391685037899935),(1349,32947139672586426409041964),(1350,63140865388218089759925032312006836290),(1351,1288072926217814033),(1353,13651113095330674655303),(1354,916113412467674390415538610231),(1355,129207784661197),(1356,120960977551507),(1357,8412701696994047139994),(1358,7626953570371634206016490371997718),(1360,118211594018951),(1361,14020088512500852293692),(1362,4464634536726975152184),(1363,96218408689806),(1364,972895731106177177),(1365,66499000698551131796357178),(1366,1666456664415027250),(1368,1288077325875011598),(1370,127008761372873),(1372,4464634536726975143992),(1374,819738700904136727),(1376,1414190210337841178),(1377,1044962122311319752),(1379,96722736412686121257410616),(1381,963220717485135060304172531784),(1382,12214452281),(1383,12618090910408166268950),(1384,12618090910408166268998),(1385,37783396492985339442855992),(1386,1040432681274720302),(1387,2066283061724846432270),(1388,96722736412686113875361838),(1389,968374537145409671),(1390,8486484144393913065499),(1394,1035946125889290383),(1395,15704965174),(1396,1035946125889290374),(1397,12214255663),(1398,3579064711051689263152),(1402,529893347551166240492519604253),(1403,68915745429563624255717533),(1407,4612122915974116933661),(1408,126456051654710),(1409,14020088505352482938909),(1410,130872714015405558066536474),(1411,15436529718),(1413,1040432681274695830),(1414,7158124910807975280774),(1415,130306960687260),(1417,129204025663563),(1418,11437499272096421175334),(1419,66800604784012299213062283),(1420,128107534688406),(1421,824242854582894678),(1423,1040450275608436886),(1424,47757034509311830261170206),(1425,995413729444282515),(1426,11806479192865622056977),(1427,32947139713105627036581922),(1428,127005338452137),(1429,7158165463547197513866),(1431,47757034401222688613269534),(1433,12617969311018801094687),(1434,837756402579128347),(1437,3209985700644520189966),(1438,86865713946639),(1441,37783174906860530037088278),(1443,1058449279075737739),(1444,7158183480145401471146),(1446,98967590600768),(1448,788217355763310656),(1449,842260551761551502),(1450,7158151948349799022735),(1454,102816753819818),(1456,1053962723422060682),(1457,842269349196808334),(1460,981868288160776281),(1463,968370137823658119),(1464,8080642281020750913695),(1466,7932924197847889428614),(1467,837756402579759239),(1468,1585320401054588945),(1469,8043618171432042995739),(1470,7932924197847889485967),(1471,52594139911488624389079174),(1472,648584323549241423),(1474,8670987648018593210506),(1476,103916131229862),(1477,4612208486566060294173),(1479,96768768532615),(1480,93469629595694),(1482,810745251451093022),(1483,129206173671594),(1484,129207784300717),(1485,129758144512139),(1486,14295900304),(1487,1053944579802652841),(1488,1058448728514699406),(1489,10603585566),(1490,1917048),(1491,3579082731498452017181),(1492,119857371389982),(1494,79173159493713),(1498,83569393999950),(1499,15772459226),(1502,981886983951990811),(1503,1917158),(1506,129205167022126),(1507,37783396492990288788676637),(1509,1058442681200550027),(1510,842273747780182166),(1511,1026919683100909743),(1512,98967590600824),(1513,1441218405574606903),(1514,8043492070650799120522),(1515,6494042135150621548688),(1517,711653962940539014),(1522,124806650757288),(1523,8412557571359201657000),(1524,1026919682631073959),(1527,819723859510845494),(1528,8670843516337842946223),(1531,1058466323049701515),(1532,68915671624574580175487142),(1535,102814740209757),(1536,86871284777103),(1538,1044962121572728967),(1539,129207784300683),(1541,1876015),(1542,1040432681274720431),(1543,120406858768467),(1544,69823878640316744065187990),(1545,66195846802871445708161179),(1546,8523364137141049614495),(1547,11437499272096421175318),(1548,8375664084311025746090),(1550,1026919682631098536),(1551,98967590600782),(1552,828762948898177171),(1553,12987070844371909402653),(1554,8043618172539943247899),(1555,282270278373169389826809610246),(1557,100066161795102),(1558,11806479223652350386231),(1559,86867861430287),(1560,1916992),(1561,102265050898493),(1562,15704752156),(1563,119853277749326),(1566,136128400686889749762659555718424179056646),(1567,129207784317098),(1568,777516413555760094553181634604),(1569,1040432130981806131),(1571,786479),(1573,1010265462141132823407404638274),(1574,1916975),(1577,118761685672083),(1579,1288055334031802385),(1581,983087),(1582,119854821285981),(1584,122408351372412926619615298),(1587,65977207889937),(1588,123315045737123898500644930),(1590,1040455773099180175),(1592,13651113095329869389874),(1595,1425487),(1596,1585352840405852247),(1597,842272098311438490),(1599,1288056434617212954),(1600,85767141957691),(1601,188022327369750),(1602,96768164479022),(1603,1441218405574451217),(1604,10604077086),(1607,2398346971400487747601),(1609,10588867995857488306198),(1611,8670811983992618975386),(1612,1585320401054588943),(1614,968358042658750528),(1616,1585333595798208599),(1617,1884207),(1618,1884334),(1619,1884284),(1620,129205704024239),(1621,1917102),(1622,128653061644312),(1623,15704719384),(1624,11806974655902626881592),(1625,129207784399021),(1626,1288056434617212950),(1627,1040432130646196270),(1630,1026919683100909713),(1631,15369650290),(1632,1544782504635129870),(1633,1062978719373934731),(1634,7158165463545855164550),(1635,80273610948655),(1636,4612095881731566329887),(1637,12482723887),(1638,19647258443764787853869070),(1639,981870485908709403),(1640,1058470170803527819),(1641,15436562490),(1644,15571148995),(1645,11843201539279130247199),(1646,26296534905579585715617823),(1647,981871590655615111),(1648,986391133134307406),(1649,20771215915288153484462613428554760226),(1651,986374640459890766),(1655,100060793151545),(1657,1053962166686457949),(1659,539806843791028526754745442368),(1660,83571206004825),(1661,85769960824925),(1662,85768417288270),(1672,69822624248208381566926986),(1674,7158178974346951868550),(1675,1040432681274704047),(1681,8486484127351483146333),(1683,11584825526706189361181),(1685,1917024),(1687,968376736571383955),(1689,824246153453428880),(1695,58639839069354975732777094),(1698,945838393240854617),(1700,1058470171944280203),(1702,8670811988390866796691),(1705,7932924206644854997131),(1710,581900129672843494267743715462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577049 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23345df85651109 0x9ee048827b04be 0x1da215eccf910c9 0x1c3600a856b8a9e) (w 0x53c0d28157170a 0x2d82387c15304f6 0x9ec2b5471785b2 0x32a433786e48ad7)) (q (w 0x9ec2b580150422 0x133200ac2cb0e1e 0x15340b989f51646 0x29545e78258899b) (w 0x13345c28bb708ea 0xb2c19182a108d6 0x54081870f081e 0x217c482822c899b))) (q (q (w 0x11c43c28477110e 0x2efc5948bcf15ee 0xc943878323081e 0xbc436810308d6) (w 0x103c19182a1099a 0xbe00a870f0596 0xa4460e8a3f177d 0xc544368205002a)) (q (w 0x652116c02f0422 0x3240b68471023e 0x234116831f032b 0x1c3c00a8103030e) (w 0x2bdc2648050845b 0x28fc1b9855b0ac6 0xc7c5df8ab50a22 0xc541168423018e)))) (q (q (q (w 0x2dc412b825310da 0x4c01782050422 0x540818187011a 0xf340ca402f8e1e) (w 0x234017829d088e 0x1c3c00a8103030e 0x5b416280d4805f 0x11c4064811f08ae)) (q (w 0x326176874080a3 0x1fa467786330b39 0x95c2888bbe81ab 0xf3406383150646) (w 0x14418f411f8a46 0x181c30f816a82db 0xa467b88e905da 0xc5428881c304ae))) (q (q (w 0x2d840b6827d053a 0x148c009811f15ca 0x540818187005e 0x228406a411f8e1e) (w 0xbb41a3854f0c46 0xc7c19280290596 0x10b41e680c719ee 0x14643878103030e)) (q (w 0x153c1568d2a82d7 0x11c423b802905da 0x1c3c67b8523030e 0x65414e816c832b) (w 0x148c08f816b16c2 0x1c3c00a8103005e 0x111c1e68050802b 0x1d62017c103053a))))) (q (q (q (q (w 0x35345df405196ea 0x144081803d070a 0x56387827b002a 0x9ec16c8cbf0779) (w 0x354c2738965001e 0x301a028c70f002a 0x23c5d08b6317ca 0xf0a08fc20f081e)) (q (w 0x47c028853506e2 0xc840b7806302c6 0x54107808f0e1e 0xc84191808f1502) (w 0x563878015041e 0x1460a8842d136d 0xe8c26c858508b5 0x1fec3f784710de2))) (q (q (w 0x1c54526842080c7 0x25540318189091e 0x199c33485bd0cb2 0x1fbc26984010ce2) (w 0x1fcc3f480150f92 0x23436687fd1496 0x18e2388477030e 0x199c35e85af0ff5)) (q (w 0xa043f7840109aa 0x1b34031840d079a 0x1ff40c3808d1496 0x18e3f480150f92) (w 0x47e38a86850ff5 0x1fb4031813d0dba 0x1f243fe87f300a2 0x112031ca7d002a)))) (q (q (q (w 0xeb401581230142 0x1e8412f803b0a2a 0x1d845a881d9070e 0x1fb2015ca7d00c6) (w 0x258c0aa813f023e 0x2c3a022c0150f92 0x12a4255853b089e 0x1c5434f87ed0782)) (q (w 0x84c00a87c90ffa 0xf0458b84a880c7 0x135420087e88143 0x1fbc05087ed1496) (w 0x60c031818b0d9a 0x184c109808f0ffa 0xb4c3068609121e 0x1ff4140804501ae))) (q (q (w 0x137c0e180150f92 0xbac60340458056 0xae618802b008a 0x116001808f1395) (w 0x19c2031c13f12c5 0x24bc2698263160a 0x259c4b1819e823f 0xc5417f412396de)) (q (w 0x212c23e8856827f 0x2a8c26085a682d7 0x8a42db416d8b0a 0x9cc0f7416f8b4e) (w 0x1aac2d08ba4832b 0x6d410281e0845b 0x786451859c836b 0x94e56688350fd2)))))) (q (q (q (q (q (w 0xb320f0c2ed03c1 0x174a0e3c2cf038e 0x11a40f98285017e 0x10bc16c840284f7) (w 0x11540218576858b 0x9ec16284a702b6 0x2c02162c2d90f7a 0x2b43d982c505d6)) (q (w 0x250c0bf40ad8f66 0x16d4323807d0166 0x3ac31b876d0196 0x12ec3e340e781ce) (w 0x290c26b83cf01ce 0x1ebc3ab87bb1942 0x39e05680b9092e 0x100c28c836b0ab9))) (q (q (w 0x10341db85830b36 0x19ac32788a108c2 0x1f144a880e70cce 0x2c0405680b905d6) (w 0x772073c7b90f56 0x166410480051732 0xdcc1d08431076e 0x10a40fb8a970a3a)) (q (w 0xdf43df82eb03da 0x1ef43d880e706ea 0x2792073c0ad0172 0x1eec6308bef0d02) (w 0x26ba0fbc7c50f5e 0xb1616982d10502 0xdb61b684f31585 0x1d621afc7ff06bd)))) (q (q (q (w 0xc521b8c1b313ae 0x69417f437d919a 0xdb6278836c870b 0xeb6695847d1749) (w 0xf0e04881d904c1 0x218a211c31518d9 0x95c470442998ba 0x307a217c14f08d6)) (q (w 0x1c32227c275117a 0x53c38644558522 0x24342078bce88af 0xbfc18a81a5029e) (w 0x964047809106da 0x11a62c289b088b7 0x24422d8211027d 0x115c22a831a827f))) (q (q (w 0xc6c6548bf08637 0x95412b808f0122 0x32a406c8c968637 0x224c25c888e81b3) (w 0x115c20744558f32 0x2fa418d8af701b2 0x73412b825506da 0x244047808d027e)) (q (w 0x17bc5a9837081b3 0x1e641d68ad2827f 0x4fc5d283251862 0x97c3b189d303b2) (w 0xf0c0a7819e827f 0x8444668067192e 0x115a033c7e71862 0xc5c1e18b0d1952))))) (q (q (q (q (w 0x10d212ac14f02a6 0x11541c5852b0a0e 0xd2431089551546 0x19c4868ba50f32) (w 0xce415c813f04c6 0x2e412a8187064a 0x70405d86fc80cf 0x4fe5a6857d17a2)) (q (w 0x2e840e6844f04bd 0xcfc0c4813f04ab 0x22f2033c32500ce 0x2f940e084f50a6e) (w 0xe2a09fc255183e 0x15bc13e84131442 0xe6c51e42558ae2 0x1a841a280d50b3e))) (q (q (w 0x95434d86bd0c52 0x161461885410a4a 0x2b343b38ba50f32 0xeb42cf40d58a9e) (w 0x169c35b88a10573 0x153c56680d50637 0x3565d287990b0a 0xc6e3cc831b1749)) (q (w 0xae65d285850571 0x8a426e820d0a89 0x18a435e834504aa 0xf5415c86ab0d42) (w 0x28f2106cba50b0a 0x167c2ce82290902 0x1adc31488a1068a 0xc6c1068aa30d76)))) (q (q (q (w 0x3543e0877b1372 0x2e943cc8c310b0a 0x67a06ac2a509f2 0x23345a3842f0786) (w 0x4fa106c2111952 0x19c10680b901aa 0x834217870c81ab 0xeb4329413f83b2)) (q (w 0x6244cc838b1a56 0x25940898a8701ae 0x83405c813f041e 0x119c289859c8227) (w 0x187c311864f1142 0x264c2f7413f8696 0x104c5b0838a84ab 0xc540c1813f081a))) (q (q (w 0x26042a78878827f 0x95406b813e8307 0x16140c18141030e 0x98c5d287991862) (w 0x44c130825f041e 0x19c06a820d0172 0xdf4268406781b2 0x7bc06c806703ae)) (q (w 0x30cc4f787fc80cf 0x36629b81ee81ab 0x7ba089c5531059 0x14dc420413f9816) (w 0x60e09f84f509e2 0x6fc34388fd197d 0x21b4465830a841b 0x2c543048a750c26))))))) (q (q (q (q (q (q (w 0x1054106857d0502 0x70c09f86630f7a 0x13c408988690a22 0x1f6419684f509e6) (w 0x6e43c48b4d0306 0x109a089c1bf037a 0x2124446413f821a 0x35461987c88307)) (q (w 0x2a6054873881ab 0x16742d085850305 0x6e608983728307 0x28ba0dec113114d) (w 0x44c21041bf8226 0x460898010841b 0x1a006c1130019 0x44c26140078226))) (q (q (w 0xa9608986ac84ab 0x2f9a15cc113136d 0x44c4f9431b8226 0xdb60898c10868b) (w 0x30721b8c1130ba5 0x44c54d43738226 0x5c6089817086fb 0x70220ac1131979)) (q (w 0x44c24f41c18226 0x109e08989dc8843 0x8c2217c1131365 0x44c5f442318226) (w 0x115e0898bf8889f 0x17222dc113179d 0x44c36f405d8226 0xef608983bc88cf)))) (q (q (q (w 0x6a0fac11303e9 0x44c088401b8226 0x14608980508223 0x1422089c11304f5) (w 0x38c339427b856e 0x46c61e811c8903 0xd54220449f879e 0x153c3ff444186a6)) (q (w 0x2e6451f82088973 0xb6417583b70e16 0x2b1c4bf87ca8413 0x280c40344c1869a) (w 0x196435e84410412 0x208417684c10c3e 0xd4c1a887e5103a 0x82640584b9102a))) (q (q (w 0x20843f28c2d1039 0x1b3c13b89d30f96 0x195c03780770c52 0x200c0768c83127e) (w 0x20541a9834f0412 0x1ffa104c7ff0972 0x11640fa44c38aae 0x109454b85790372)) (q (w 0x130c3c841f585d6 0xb72104c209084b 0x14642c1865d1076 0x183c350823f0b3e) (w 0x11f423086570c9e 0x1f9440e880b05da 0x20541758353069e 0x109222cc8030972))))) (q (q (q (q (w 0x82439d8459002a 0x19843148c2c8413 0x202c41084b30932 0xd4c1a887e5103a) (w 0x20541758113100e 0x8243e582cb0972 0x13043c8411388b2 0x1a6c31487ff0aae)) (q (w 0x207441082ed0882 0x12e440a81130fca 0x8262a987fe8227 0x44e08983519022) (w 0xd3e1a9834f080d 0x153c40885e71029 0x205202fc05f0aa6 0x17c1ec83c10a9e))) (q (q (w 0xd4202fc7ff0b46 0x28a203c34d03ea 0xf741f186cf082a 0x7cc2708a2b005a) (w 0x11dc23a87ff078e 0x23242bb810d09d2 0x202c08987af0432 0x4a4316873b00be)) (q (w 0x28e20382d9094e 0x7ce08282950a61 0x44c3d780a30c3a 0x7cc3d740a380be) (w 0x13140ae41f38226 0x4341b88405068a 0x44c3d7861d13e2 0x7cc051805f05b2)))) (q (q (q (w 0x77c464835080bf 0xb6402f810b06e2 0x328202fc1130f5e 0x2f92051c34f12a6) (w 0x5764ff853d06f6 0x11f43f283911041 0xd42051c34f0146 0x200c05182e50222)) (q (w 0x44c3d7880b00be 0x97a02fc81d084a 0xa3c28441f384ea 0x1e44175833d0222) (w 0x1ebc2a78557102a 0x17e3ff805f0226 0xd42092c1250609 0x28c40e405f80be))) (q (q (w 0x75c26f8b2b05ca 0x155c40888150f22 0x1ebc1a685530a9e 0x28e3ff88030226) (w 0x1ebc085894f0849 0x204440580a30226 0xd3c40e40a38412 0xb9426042099006)) (q (w 0x1e4458582759042 0x1ffc2a78557102a 0x1ebc3f282090216 0x18a432a83510226) (w 0x9f42ba869b0d32 0x17c1a983550146 0xcac69340a39016 0xeec0df84a6867b)))))) (q (q (q (q (q (w 0xd363638d3e868b 0x35c13b8a8f0d9d 0x28c39d8b0b1a2e 0x9d41a881130f5e) (w 0x205426187910fca 0x18a42f187ff0972 0xd5413e85750d36 0x60202fc05f06a6)) (q (w 0x18a42f1834b0f6a 0x98c037898884eb 0x1874109868f12ee 0x195c1048adb020a) (w 0x303406b82e504ea 0x28c39d805f129e 0x1ebc0eb880b0fca 0xd4426187910226))) (q (q (w 0x310a02fc4b9102a 0x5640cf40a381ae 0x7546a48ca91aba 0xdac219820c8227) (w 0x4ce09985e6833f 0x82603e813702fd 0x5c20f9c1cd03e5 0xbec1b942a7854e)) (q (w 0x5a60b4857e85f7 0x28f21a7c89f02fd 0xd462d0859f0b12 0x295c0df851d0a29) (w 0x6fe52e83870ca2 0x702044c089030d 0x8445d08b63081e 0xd561c181b886a7)))) (q (q (q (w 0x309a1c1ca1d02f9 0x2ac4169892d0096 0x17c2f1860f14c6 0x12c42578592878f) (w 0x62c5bf43dd80be 0x40409e800b000a 0xf8e1758538827b 0x259c0dc8467163d)) (q (w 0x30dc5378826880f 0xefc1d88c470aae 0x103416c81ef0a8e 0x225423b846708ea) (w 0xbac4b38651070e 0xf341b3820c882b 0x11c21b3c2eb0016 0x259c2338407073a))) (q (q (w 0x1842a383be880f 0x10544b383670342 0x186175840707c2 0xefe0c089151311) (w 0xf8613e858305b9 0x712203c47f09ad 0x4a41a941c59842 0x10965588a6300de)) (q (w 0x7b220ccb190831 0xd620a8035070e 0x105619d820b0bd1 0x7ba219c94f03dd) (w 0x1a0c28d44418c02 0x11fe459859e88b3 0xfbc1f88cc108c9 0x12e60eb86fe895f))))) (q (q (q (q (w 0x25fa260c10300c1 0x2ac2261c4b31226 0x7ba262cbd31122 0xe5c1ee44c9884a) (w 0x16842698a530552 0x176445086670b3e 0x5f446089490bba 0x1336079847087bb)) (q (w 0x16d226cc05f0b65 0x17c3be44e180be 0xd8e02f836289e3 0x1db2279c05f0c69) (w 0x17c31b44f580be 0x144e02f85ac8a0f 0xed2292c05f0b21 0x17c06543b580be))) (q (q (w 0x14d602f8a8a8197 0x31a229bc05f18c1 0x17c00f454180be 0x151602f88ce803f) (w 0xbca2a6c05f0ba9 0x17c00042f380be 0x15ae02f8a8c8003 0x10fa05ac05f0169)) (q (w 0x17c0f4443f80be 0x11ee02f847a83d3 0x312a158c05f0561 0x17c2cb457780be) (w 0x164602f8ce28af3 0x5b20f8c05f03e1 0x17c24f416d80be 0xef60a983bc80bf)))) (q (q (q (w 0x111a0b4c1690cb5 0x58c5bd4447829e 0x164e0bb8c24893f 0x1412082c1050529) (w 0x128c2634295820e 0x10560dd84148947 0x28e2001c0030779 0x2cbc3a743bd897e)) (q (w 0xa0c16944c79856 0x165e03e84e08a0b 0x13d22d6c2d9094d 0xb3c2c382830a26) (w 0x13a419788c88507 0x161e1768a9c89d3 0x1f8c39781450699 0x1ff441183290666))) (q (q (w 0x2eb45764333864a 0xa344c245b3812e 0x22e0458aa6851b 0x136185804d0619) (w 0xd22186c06f04c1 0x303c26943d387a6 0x189c327890f08c6 0x12c421f45b58c3e)) (q (w 0x134c26b83990032 0x172c487811d0236 0xb3c4a4804b0c1a 0x17a025c0dd15ae) (w 0x134c26b8019026e 0x243c08e817d11ee 0x6606e85cb0bc2 0x4dc258856d1465)))))))) (q (q (q (q (q (q (q (w 0x17fc28983630512 0x112c06685c50b8e 0x46c1cf801d0156 0x2d200ec2a9023a) (w 0x8425883970506 0x23dc26984d7026e 0x17342ec867102fa 0xb44154801d0b92)) (q (w 0x1aa4306861b0b42 0x122c06e804b0032 0x20d417786f48033 0x861758598803b) (w 0x682025c21103b9 0x61c39e405f86b6 0x2022055c0d701da 0x207c4948a9513c6))) (q (q (w 0x184c34a83110252 0x31e205ac2810c12 0x18640c48775121e 0x1cf43798311031a) (w 0x2ac07680e30252 0x8040e180b505a6 0x145a055c1a10502 0x6840d280ab06ae)) (q (w 0x2ae3ae875900be 0x6840558257130d 0x18ec10e40ab8596 0xb4c459859a816b) (w 0x259c23780d708ee 0x70c40f89290b0a 0x2e466c85170a32 0x69414080b50156)))) (q (q (q (w 0x6843ae835906ae 0x1ec453b80b48157 0xd641ab81a50156 0x8d410b40ab8342) (w 0x2ac02f8a77043a 0x6841ac8357034a 0x29dc66381ee80bf 0x2ae0d081a506ae)) (q (w 0xd5c0d2804b0e19 0x12e055805f0342 0x19942a988010341 0x84c661404b8096) (w 0x146081805080bf 0x22c456d80130095 0x3360ff81ee816b 0x348a08dc4fd0ae1))) (q (q (w 0x47661b8ca70aa6 0x2f4a0ffc2871615 0x7c2108c9df11f6 0x243c1048a430a9a) (w 0x12cc3c388770bc2 0xfc42a6818083e3 0x243c4d584d509ea 0x28f42ce42098bc2)) (q (w 0x82431386a90696 0x85e31784f48413 0x2a8a10ec18f01a9 0xadc17442358966) (w 0x148401a42838586 0xa264f18882850f 0x1e9a154c46d03d9 0xe040dc42c385d6))))) (q (q (q (q (w 0x6940d185388733 0x11cc33e8474873f 0x9840fc8230887f 0x3cc06141f984be) (w 0x8c613b81ee81e7 0x135a12fc28913c1 0x150423d8465071e 0x40c2384261897a)) (q (w 0x243c2034289885a 0x216457f884a880f 0x7ba225c71f0fda 0x2b3c42b4205840a) (w 0x2a605487ee88df 0x12c608e8a17194d 0x8f641a823d0e9d 0x305c1f784070c19))) (q (q (w 0x9145294407927a 0x20dc61b8a16848b 0x12c466944fd8f9e 0x8f611e88468963) (w 0x5c21a9c35303dd 0x2b42153c2a70676 0x104c2c2835f1526 0x199c35e864f0966)) (q (w 0x32640c0441394a6 0x118a290cc930472 0x22842dc89410b0e 0x15b665881ee8a73) (w 0x22a2146c28d03dd 0x24ac0f74587881a 0x8ae1a0822a8b33 0x144c0d683290449)))) (q (q (q (w 0x321c0c080eb09b2 0x4d433886290bc6 0x100451584d70262 0x1d5c3dd81fd0d92) (w 0x14843e741ad8f66 0x1e52112c0ed0fa2 0x32c2257c239095e 0x14e423745139122)) (q (w 0x144c212446f9282 0xd64025853c884b 0x1f8a004c0090026 0x1f4c3e787d111ae) (w 0x9cc0da40138172 0xd660c786ca836b 0x2da289c1f91615 0xb4426b838f004e))) (q (q (w 0x181c48784651666 0x189c1c884bd026a 0x30b41b088530c3e 0x253a013c2ed065a) (w 0x1f12078c0f10536 0x1eb43d58951035a 0x286c3a741ad8172 0x1d9c013429b8fc2)) (q (w 0x1e2c07685211056 0xeb46188ba515ce 0x39c3d9438f80aa 0x11f401340e781da) (w 0x148623e823a804f 0x261ae800f0011 0x3e2008071151d 0x19fa038c0a7038d)))))) (q (q (q (q (q (w 0x7fc28940318062 0xb5c28440a783ae 0xe2216bc2eb00c2 0x29dc20882d70abe) (w 0x142617581d70222 0x1f14446832d13bd 0x35c45a45138ff6 0x14f62c9895f0a73)) (q (w 0x16de0538c0109c9 0x5dc36582b301ae 0x11dc55245b983ae 0x1d7417280b518a6) (w 0x64c5e58d1704b2 0x161425985b904ee 0x1f843ee80130fc6 0x3512009c1d70faa))) (q (q (w 0x10a41fa45c58bea 0x3fc2e2442990c6 0x1afc24988490b8b 0x4e421488650dc6) (w 0xa8c172817a8927 0x22642ed86130816 0xd4405a884882f7 0xd2c188832904fa)) (q (w 0x9641728201068e 0x290c13b8bcb1a2e 0x5ec43287870926 0x184c450861f0cce) (w 0x22642ed85dd0bb2 0x10a40eb809f09f2 0x155c0f780130272 0x25c2f242a38a9e)))) (q (q (q (w 0x1e1c43b81e3069e 0xa9403782e51802 0x13941968329064e 0x253c0ff80a71616) (w 0xaec15180d7116a 0x4e40eb809f02ee 0x153c2ab81ef0026 0x34ac67983f48547)) (q (w 0x4c09c82a30623 0x4e2ab81ef0a9e 0x4dc24484850411 0xfd45528331066a) (w 0x1f8c2c284b31472 0x1f243f087ab135e 0x13e43ea87d70eb6 0x2c540f28070826f))) (q (q (w 0x7c4313860d0696 0x8444a48329064e 0x21dc3e3828105da 0x155c1fa84b30f0e) (w 0xcb410841f18272 0x7c443287b90413 0x12cc1fa41f18272 0x124e3f787fd0547)) (q (w 0x4dc09c842903e2 0xbea009c4f90026 0x10468b825904e2 0x5ea09bc27703ae) (w 0x5ee09c832d0a72 0x27c284878b0f32 0x89405c41f183de 0xacc1ac42258faa))))) (q (q (q (q (w 0x1bbc112806101ae 0xfd45d385930032 0x1eac4d787e30966 0x1f5c3ad87e10fba) (w 0x4c0f8854f0faa 0xa8c3e340198aae 0xaa430242718f72 0x11dc42481c300c2)) (q (w 0x219417583dd0fea 0x18405c42a390ee 0xa8a159c0d701da 0xbb409c82b30816) (w 0xbee2a783108547 0x9c417d82a30925 0x7c400c81390852 0x12a009c5570026))) (q (q (w 0x9644c3850901e2 0x75c088868f0326 0xbdc569401984ee 0x3c642b86f916d2) (w 0x35c109830d1205 0x2c2c0e281a304c6 0x18fc2818c0d1a2e 0x14f20c9c1d71012)) (q (w 0x17644aa816d02c6 0x187c310848d090e 0x3c417b897f126e 0x161419681930df2) (w 0x21340eb82bb10b2 0x5b2078c8570fa6 0x255424f80cb0a82 0x3a4108839b0886)))) (q (q (q (w 0x78449b8a390c42 0x16146168b43065a 0x3c43db82ed10b2 0x215c3e9884d0ede) (w 0x70c154802081e3 0xb44030803506ce 0x187c01386070172 0x1edc5e982ed0566)) (q (w 0x212c42c8509065a 0x1fb41c5885701e2 0x4c3b7884d0fa6 0x20da009c55703de) (w 0x1f3c41a87b3185a 0x17145da40278fd2 0x8443d940f1906a 0x20dc146832d02f6))) (q (q (w 0x1fa43e78bbd106a 0x5ec0f7416382ee 0x4c0b1417b9992 0x1fa40bd883682c7) (w 0x97461b882882f7 0x102c31082b31062 0x5ec3d98acd004e 0x1f3c5de8837065a)) (q (w 0x58c00981770fd2 0x7ba009c013104e 0x75c2db40a7814e 0x80406780b482c7) (w 0x2f2c12c888d05ca 0x33e13b81d71a2e 0x5ee1fe84bd09a9 0x17940ff81e30f11))))))) (q (q (q (q (q (q (w 0x1e1c43b832701ae 0xd2c1a382750666 0x96417280ab12fe 0x345c0458bcb0576) (w 0x25c120827703ae 0x213c26b41938c52 0x23e42ec8b1b0cce 0x35c3898181001e)) (q (w 0x1dc20084ad097e 0x5dc36585b902c6 0x167a0f1c7e10f9e 0x188c2fa88a11a8a) (w 0x7c64c4834b01ae 0x97623b895d0fa1 0x9d406b85f51555 0x2a9406a86ab095a))) (q (q (w 0xb9412e8ad30b3e 0x345c5e582590156 0x16140f182770116 0x155c0f781d70fc6) (w 0x125c3e787e10faa 0x6141a341e38026 0x1764481861f04c6 0x81c4468a8f065a)) (q (w 0x135a0c2c8350dc2 0x2e433380ff057a 0x2eb4547800f0bb2 0x35c41b88650dc6) (w 0x290c0658540801f 0x135436286d902fa 0x20403b85d9121e 0x240c30f862707e2)))) (q (q (q (w 0x67212ec32d132e 0x2c344bb80bd0182 0x25d402f806f006e 0x15942b089030cc6) (w 0x3c1968bd704c6 0x58c4c380d7030a 0x1362007c17703ae 0x137412886770046)) (q (w 0x10342b9856f0612 0x2a8c256805f894e 0x4c42fc86bd12aa 0x187c3108129026a) (w 0xcb45928075191e 0x1b441348633106e 0x155c03c8767106a 0x13e40bb800f03de))) (q (q (w 0x3e0f180130a46 0x33c09b823d0e09 0x16fa03ac17710c6 0x17d42be84ab0a66) (w 0x7c406b812903fe 0x3060eb8989069e 0xd440c1847712b9 0x33e1948327147a)) (q (w 0x18440c080a30615 0x28e1a3861f0bb2 0x1e1c52180cf0181 0x28c196883710ca) (w 0x1bc172820100ea 0x345c5e582590156 0xaec55386710d56 0x75c0c982770116))))) (q (q (q (q (w 0x3c0f1801309f2 0x4d4098805e80eb 0x148c0bf89030252 0x187c35e85f90bb2) (w 0x1374359405f8692 0x19e432682610147 0x93418781790196 0x12b425d805f00fe)) (q (w 0x1af44aa890f0b52 0x188431386110c9e 0x148c24b83490c3e 0x8bc593405f865a) (w 0x255430f85a70b52 0x1fda03fc5db0bb2 0x2c9a060c32d14f2 0xc2c2d385a904fe))) (q (q (w 0x187c310861112aa 0x1fc0bf8b350182 0x99c13282490486 0x18cc41b832d00be) (w 0x20ac3b388351052 0x3c03a81ef0aae 0x148c27c817703c6 0xec448e400f8026)) (q (w 0x243c1ba84d507f2 0x189c32884730c86 0x26241a580d70c3e 0x1354455859c80eb) (w 0x12241988591147a 0x14dc34040c1915e 0x78451c80cf8a36 0x1d4135826d0182)))) (q (q (q (w 0x22bc11284770912 0x4c27c87e30b0a 0x1eac3f0875b0fae 0x1f3c2008077135e) (w 0x1d600786cb0faa 0x1a209bc0e909b1 0x2640bd85c10442 0x170c487854d0616)) (q (w 0x189431381350c22 0x265c14d89030c3e 0xa04200899f065a 0x1f143708207111a) (w 0x1352034c1770f06 0x243c283809907ae 0x122424280cb0b86 0x16cc07486250c4e))) (q (q (w 0xbb41a789890696 0x1e1c43b86e3175a 0x19dc05140998f8e 0x13cc0d3864909e2) (w 0x13b429a83630a0e 0x5ec52181350976 0x243c0bf8aa30b4e 0x189c2ec86bd12aa)) (q (w 0x16144cb861f0c42 0x97204cc099065a 0x7f441e820902f2 0x1a60bb80690132) (w 0x13404cc131026d 0x2d0c19685590c22 0x20dc30f82810412 0x20d401387b3159a)))))) (q (q (q (q (q (w 0x125c27c80690ece 0x15342bc40698026 0xb9c30c85b10bc2 0x4de136826b0456) (w 0x60e10184d90bed 0x2d0c47f818581d2 0xa6c09a8131026e 0x81c446828104d6)) (q (w 0x21cc3c187c50dc2 0x269c0e3413782ee 0x24a20c9c5f31086 0x11dc3288471085a) (w 0x136402381351456 0x35c07280e90326 0x9b459d860b0172 0x1b8c14082ed04d6))) (q (q (w 0x13e43e3878710ee 0x95447c8758833b 0x19442388381085a 0x2b4a0d3c7b108e6) (w 0x69c0d6895105e2 0x2a3c20b80d70e22 0x1b24135826d00fe 0x148c00987570086)) (q (w 0x161403a832d001e 0x87c29b8192835b 0x13ac0f5839b0332 0x78447f8ad31472) (w 0x16140d6828105da 0x4c27c819d065a 0x3c03a8069026e 0x5e45a1419d8a46)))) (q (q (q (w 0x7f441e82ed0412 0x1a409b8177033a 0x5e6291800f00ea 0x2d0c2ac81350131) (w 0x1ecc56688370412 0x1a409b81790ece 0x1d4007852309f2 0xe6c4aa816c80d3)) (q (w 0x78404cc6210886 0x30b43758ad31472 0x1dc19685850502 0x1b5c43287b912ae) (w 0x1de42d88631052 0x18cc41b826900bd 0x155c41587670da2 0x13e403a807700d2))) (q (q (w 0x17e0078013092e 0x13d433b86470145 0x5ec521848509e6 0x1af4450890f0b3e) (w 0x187c311862708ba 0x125c27c834b044a 0x1f543e787d70026 0x33a034c7e10b0a)) (q (w 0x28e40f0848903d6 0x135203ac58515a6 0x87437740778a82 0x7ac0f2893501ba) (w 0x1d6c3eb80970bca 0x155c3f183350662 0x1f8c2c2806900ea 0x1f843d589af0faa))))) (q (q (q (q (w 0x148c27c87d70f9e 0xfe2034c05f001e 0x14dc04083ff06f2 0x15d426e867709b2) (w 0x129c254840d0762 0x14d2067c523095a 0x1354222822307fe 0x33c49785a90232)) (q (w 0x2554487830b02f6 0x4c430886430d7a 0x18843138129026a 0x148c4cb83d30c3e) (w 0x16aa08cc32d0502 0xc0c3588229019e 0x185430885e50c8a 0x79c11582e70c2e))) (q (q (w 0x4a419682810a46 0x612067c131026a 0x33c47f8b43043e 0xa0429181350262) (w 0x137420d40cf8232 0x135433c864d0976 0x2041f880e509c2 0x5fc0be8a6300fa)) (q (w 0x18542f0890f0606 0x125c06785130c32 0x22343c188730a46 0x20d42ab87c50502) (w 0x19dc32480a2819f 0x7dc29b836308fa 0x2a8c0bd8a430976 0x1af44aa88a1121e)))) (q (q (q (w 0x187c31086230c4e 0x1da051c5850f76 0x1de04083f10196 0x2e44a881f71941) (w 0x1dc0c080d7034e 0xc3c521812b0e22 0x178c2de890f1142 0x169c35d86b90d6e)) (q (w 0x79c2f28229043e 0x28c117899712fe 0x10c3e3832d0b0a 0x125c27c87bb0eae) (w 0xd141be40438a46 0x12435740a391f2 0x9540518129069e 0x35c05c872f0832))) (q (q (w 0x305c53f833d0386 0x187c303861111d2 0x208c17682810696 0xd440c78cf88093) (w 0x181c48786a11486 0x17940f28b150c1a 0x25c27c8329064e 0x1cbc43b878705da)) (q (w 0x13640c940a38256 0xc2c01181e5043e 0x181c30888e9182e 0x4c40518bd30c3e) (w 0xa0429184f9026a 0x28e43b878705da 0x5fc357807d0305 0x183430485e10c26))))))))) (q (q (q (q (q (q (q (q (w 0x3a42f281e5162a 0x2524194832701ca 0x21dc02480a30422 0x9dc04b85230f0e) (w 0x126176828103de 0x122427584e10a81 0x4d4098819901d2 0x2d0c56981e11472)) (q (w 0xcb42c2820911fe 0xa04176804900fb 0x1a406785570086 0x4c007805f012e) (w 0x12f405b404389f2 0x4d407485af0912 0x2d0c35e8ad31472 0x187c140832d0412))) (q (q (w 0x1ecc5668633106e 0x10c4158767004e 0x1a404b84f9019e 0x10e009800f00be) (w 0x78451c812b0131 0x16141048c2d15a6 0x21943dc8957065a 0x1a4021885b10c6)) (q (w 0x3e0098497001e 0x71466285030de9 0x2e2021c2e505ee 0x12641a847d01e2) (w 0x1eaa02fc50918ed 0x4c0fa805f044a 0x832034c7cd001e 0xbcc1f380eb0b0e)))) (q (q (q (w 0x17a04bc2eb0252 0x1dc531405f801e 0x187c31385d9121e 0xcb41bb89971206) (w 0x11ec292816e8133 0xd1c0bd81e705ce 0x17644aa861f0cce 0x1072051c4790bb6)) (q (w 0x199c067c64d0c9e 0xfdc09880770196 0x28c0c08a630102 0x223419680990476) (w 0xddc43987830f8a 0x2e402f80e70a42 0x4c24b858f03ea 0x33a02fc069001e))) (q (q (w 0x2041fb81310196 0x30b426288530c3e 0x14243dc895701ce 0x2e4196855703de) (w 0x4c24b81f510ca 0x1dcc4068069001e 0x26ea02fc05f10c6 0xd2412685b50252)) (q (w 0x25c1c140699206 0x1a41248243055e 0xb406981b880d3 0x1da40ed81ed0822) (w 0x24bc38d84ad11f2 0x17ac400846715fe 0x25c666402d85d6 0x35c0168249055e))))) (q (q (q (q (w 0xbdc17886f500d2 0x20dc23e832d05ca 0xb64158767106a 0xe5c1e782170049) (w 0x16843ca8ca1081a 0x193c450890f076e 0x188c31385830b1a 0x13e44bf89370c3e)) (q (w 0x7ba012c47d065a 0x2b3401680698a12 0x7d441b80b9004a 0x20041758013152e) (w 0x20a441a87cf1056 0x1f1a007c00f00be 0xb623e890506c2 0x70c34d860f0589))) (q (q (w 0x11cc28a857101ae 0x124455a838109b6 0x7c38a82550a3a 0x1d7c3f387fd0b0a) (w 0x1f243d682810fe2 0x17b41aa876080bf 0x1a5c38a820111f2 0x107c3fe8585003e)) (q (w 0x4c02f8a99094a 0x1fec3f8875f0fce 0x7e3e487ad0502 0x16ec09480731181) (w 0x7c05c847d01da 0x260c04f87ad0152 0x1fbc3fd801302ee 0x1d8200fc00f0fd2)))) (q (q (q (w 0x32740df8471085a 0x12ba02fc7e7037a 0x17c05c847d01da 0x260c04f87ad0152) (w 0x5dc00f83bb0782 0x1fa43f787fb0026 0x25c4a2401f801e 0x12ec1f783f109ea)) (q (w 0x8e4650879502f6 0x27c3d680e706ee 0x1ff405c847d1306 0x1f9c009801f03ea) (w 0x1fec3e487f10ebe 0x3e00787e90fde 0xf9c1d086dd0041 0x29dc0f7401f85d6))) (q (q (w 0x17e23685f48043 0x14d2039c25b12ed 0x5ec52184bb0452 0x243c4cb8aa30b4e) (w 0x1a8c354862912aa 0x25e2c2832d0d56 0x2c2c38080ff0171 0x166c17282f708fa)) (q (w 0x14642a780970b3a 0x25e2c283150cc6 0x1a8c606827d14e9 0x1241c9859b05ca) (w 0xcb42c280971062 0x198c0eb85190f32 0x7bc3c58ba5062a 0x1f43cc4049989a)))))) (q (q (q (q (q (w 0x124573828105da 0x3c5d28d2b0f16 0x141c24285768093 0x30c203ec17b1486) (w 0x3312024c00f0092 0x2e9204bc1d7038a 0x3c3c54099801e 0xe7c0a583708147)) (q (w 0xc144c3810501fe 0x4440eb8b9f0506 0x1a3a054c2d91192 0x4141cf800d04e6) (w 0x4440eb8b9f0506 0x5dc4988c4d03de 0x4c16c88c9001e 0x2a465540cf8092))) (q (q (w 0x124009800f019e 0x6600c81ee8153 0x12b44ba88d50891 0x243c1168ca10a32) (w 0x18a42c186110c9e 0x25fc49b861f0c4e 0x4441728799065a 0x4c23e8c4d03de)) (q (w 0x2e40518049001e 0x3c69580990152 0x33e07481808153 0x165a03bc0770196) (w 0x214c0bf80e901ca 0x21ac3bd807d00ee 0xcb4176854f1486 0x189c487861f0bb2)))) (q (q (q (w 0x14a44e14077985a 0x1c6c59a8cfd1606 0x150c168407d82ee 0x1c5c06b85a300b6) (w 0x214a065c3d906e2 0x32c0948ce70c56 0x255403b883100fa 0x30b430f86210c0e)) (q (w 0xb641768799065a 0xe3c3cc4077815a 0x5dc05180770172 0x264024800f0026) (w 0x34ac0078cab0152 0x3c6184013801e 0x4fc07740138026 0x12458080268093))) (q (q (w 0xbb423e86290172 0x2a8c51c89050d76 0x10e42c28ca303de 0x1de6698ca7065a) (w 0x72423e804315a5 0x21741d380490172 0x329c1968ca303de 0xbb403a404399a6)) (q (w 0x219c3bb87bf0232 0x23a2024c32d0aa6 0x187c14085010c0e 0x9c41787b304a6) (w 0x352449980430092 0xcb403b84ad023a 0x10e442e81ef0b0a 0xf6c6698ca3194e))))) (q (q (q (q (w 0x10e0098bbf0026 0x10c024c0130cfd 0x134c1ca856a8087 0xe9c170407589aa) (w 0x26608680ee80fb 0xbdc03e80fb0de9 0xa3c0fc40a385ca 0x4340ea8adb05c2)) (q (w 0x1f41d381f88153 0x32c14782e28197 0x86405440cb874e 0x13bc27685a681a7) (w 0x3ee0098cd281e3 0x2b3203ec09900f9 0x329a04cc2ed1602 0x4a42da41058026))) (q (q (w 0x237c17e86f88233 0xb9415b806f054a 0x1f40548adb0576 0x9a03ec0ef074e) (w 0xcb403e81fb0c42 0x12c40218bbf051a 0x1a7409c83f50872 0x414009811d01f6)) (q (w 0x91405180ee80fb 0x2e41b0847d0f66 0xcb408e83f500fa 0x4e4082828d0872) (w 0x217407d80130d3a 0x191c158407d8026 0x193c48780b30f2a 0x13fc30f86270b1a)))) (q (q (q (w 0x1b44541897f126e 0x724417882b0146 0x1ad404580d30172 0x125c19680ef074e) (w 0x12b453540a390ba 0x4a413e85ad05d2 0x34e16c8853059e 0x11dc12a8147126d)) (q (w 0x132c5088ae916ee 0x163c06980d706e2 0xcb40bb82d9015a 0x255430f86110c0e) (w 0x214a056c97f0c42 0x2e4073847d0232 0x28c04c897f015a 0x1f421c832d10ba))) (q (q (w 0x4c02180fb020a 0x4c5df8013194a 0x2c4c2d540138092 0x2040674043893a) (w 0x1f60ed8c048093 0xe62040c4cf0ad5 0x6f42388473083e 0x7c54b81b88147)) (q (w 0x11f420940ad85d6 0xc3c1008042819f 0x21443ed894d15ba 0x5541e086908087) (w 0x11f45e340d38016 0x1d6242807481cf 0x20d45da801d0559 0x3ee21684cc803b))))))) (q (q (q (q (q (q (w 0x12a42068aad1399 0x3ec32583c1094a 0x20d461b8ca081f7 0x3ee46d80fa820b) (w 0x20dc07182ef080d 0x1672071c707111a 0xa042c28b150236 0x46e10981ee8233)) (q (w 0x7ba095c1d503dd 0x72c0f7413183b2 0x24604881ee826b 0x7ba04ac2410129) (w 0x75c0f74137841e 0x23e04781ee8273 0x7ba046c08d03dd 0x7340f7414784ae))) (q (q (w 0x5b626f81ee8297 0x7ba0b7c2410f4d 0x138c0f7417792e6 0x5ee58681ee82f3) (w 0x7720c1c4e703dd 0x2d240f741858482 0x6665ca81ee8327 0x7ba0cecb8503dd)) (q (w 0x2e7c0f741a79732 0x6f634781ee835b 0x7ba0dfcb8f03dd 0x30540f741c596aa) (w 0x72e2e781ee8393 0x7ba0e6cc1903dd 0x304c0f741d5947e 0x7661208a7283af)))) (q (q (q (w 0x7ba0eec37b03dd 0x301c0f741e18686 0x79622981ee83c7 0x7ba0b8c17103dd) (w 0x1b4c0f741e7912a 0x7c644281ee83db 0x7ba05ac0b503dd 0x10ec0f741c18382)) (q (w 0x7ee21381ee83ef 0x7ba101cbf103dd 0x14ac0f742079652 0x84e11981ee841f) (w 0x7ba10bc9d303dd 0x116c0f7421d88ae 0x3f612080fc843f 0x7ba110c4d103dd))) (q (q (w 0xc0f742238dca 0x89637b81ee8007 0x7ba114cc9703dd 0x157c0f7422f852a) (w 0x8e65b781ee8467 0x7ba032c06503dd 0x2940f740f581ea 0xa601481ee814b)) (q (w 0x7ba088c11103dd 0x24840f7423b8576 0x48e09181ee847b 0x7ba0b2c16503dd) (w 0x6d40f7411f823e 0xae01581ee836b 0x7ba022c04503dd 0x540f7424d8786))))) (q (q (q (q (w 0x18e03181ee802b 0x7ba0aec15d03dd 0x44c0f7425184ea 0x7ce0f981ee8227) (w 0x4f2129c2a703dd 0x12e40f7413d8482 0x7e60fc81ee84ab 0x7ba045c08b03dd)) (q (w 0x90416141ff83fe 0x95e21281ee8483 0x7ba0b1c16303dd 0x2f5c0f7407380e6) (w 0x32e06581ee84b3 0x7ba04bc09703dd 0x2a40f7413f827e 0x34c02c85e68153))) (q (q (w 0x4c4bc40598782 0xcb45d48a3883df 0x6244e0425b8ea2 0x9860c485ee84bb) (w 0x12243bb8023016d 0x2c5402685af097a 0x8241c98b430232 0x181c176828100ee)) (q (w 0x228430f86bd0c22 0x18844aa80f10c46 0x17f208cc32d185a 0x2411c83710206) (w 0x17f408482368207 0x40c0a1815119fa 0x8e2138c00905b2 0x14d42fe8ac10252)))) (q (q (q (w 0xf44242848901e6 0x130c52985ab0dea 0x9c44138c370962 0x3ce004832d0a46) (w 0x1c9c33286b514b5 0x40e081814302a2 0x135402184010db5 0x3cc2a98103023a)) (q (w 0x13fc1f7882e8087 0xe5c27a86470166 0x8fc12284bd0976 0x2e423e8ca10f2a) (w 0x243c07881190086 0x193c32c89551142 0x188431186270c22 0x329c616832d0c3e))) (q (q (w 0x334c17682cb008a 0x217465181ef0cfe 0x98c41f40438872 0x2ce5c88c850402) (w 0x3ea079c9b504b5 0x11dc16086bd095a 0xcb41c9861f1472 0x1d444da80f3185a)) (q (w 0x1ce4165874f13aa 0x1d42079c7450502 0x40e23e80fb8726 0x275408180f30171) (w 0x1d1439c82cb0e9e 0x71c0d48c4081e7 0x40e26c85f30bee 0x10c00780f30e6d)))))) (q (q (q (q (q (w 0x22bc20087ce81e7 0x62c3658189109e 0xb2c4d787e10faa 0x3541de87128233) (w 0x26bc3f185850232 0xb2c3ea87e10f92 0x305c0c48abc8233 0x11f42cf86ab0c1e)) (q (w 0xac3fe80b90b0a 0x1fec16582610596 0x1ff407380b88353 0x1fbc0d487150056) (w 0x3cc08c80430ff6 0x242c08d80a08057 0x1ba2050c1431252 0x2d0c24580d700c6))) (q (q (w 0x50c11c80a10726 0x2860c482ed00a2 0x9ac136860f00e1 0x1e1c35f85b30ce2) (w 0x1c667c86e310ee 0x2eb40388589115d 0x1c617684f919f2 0x46e313890f0d7d)) (q (w 0xa040508071185a 0x2dc2d740718312 0x184435e83d5009a 0x268c51c848d01c2) (w 0x8241c98b430c3e 0x21946168585065a 0x1c437d877310b6 0xbb4140818b0312)))) (q (q (q (w 0xe4c0c480e280e3 0xe4a050c2ed08fa 0x2844328c2d08be 0xbb414080710172) (w 0x8c057810280e3 0x2c5460b804d032e 0x84430f86070c22 0xbb403880d517a6)) (q (w 0xa0402184f90a46 0x1c601580f30232 0x15dc04d81170e09 0x138403784010312) (w 0x8c405780b30dc2 0x144c0e1802304c6 0x243c58a8165009a 0x189c30386110b86))) (q (q (w 0x2d0c41a861f0c4a 0x1e0c14082cb12fe 0x974446832d10e6 0x13541188b808047) (w 0x181c308890f02ca 0x25fc41a861f0c4e 0x135445c822a809b 0x6343708c67124e)) (q (w 0x223467d804d1382 0x218c011872d0656 0x464015807110e6 0x260c011c0f30a46) (w 0xc2c12588e88057 0x187c19686070c22 0x155c1658027106e 0x1f3c41a80230502))))) (q (q (q (q (w 0x8e01185570056 0xd403084c101f9 0x51c099402785d6 0x6c17f8a57030e) (w 0x130436e85670022 0x69c11981d50bfa 0xae17581e305d6 0x5bc0db829f07c5)) (q (w 0x2b4106851d078a 0xd6c01582eb003e 0xaa00fc00f0e8e 0xd6c00787471306) (w 0x6dc1d4829e809b 0x14642c1816f076e 0x11f4176823f0b3e 0x3c3a380270172))) (q (q (w 0x10c17584310596 0x91c16640718046 0x1aac314860f0696 0xbac218827d00e2) (w 0x1d1c165835b0056 0xbb40218023001e 0x160c61b8ab880e3 0x2e4175807108a2)) (q (w 0xac2ab801f004e 0x3c3a382cb06b6 0x20a417680430046 0xd6c0158557009a) (w 0x10c011800f0e8e 0xd6c0158c5b0596 0x10c011800f0e8e 0xf842cf400f8596)))) (q (q (q (w 0x19ac30788a1059a 0x4c4da401f8ce2 0x9e0078bbe8047 0x30c2021c78108b1) (w 0x3c3c5404d801e 0x2e94234851080e3 0x181c4508b150386 0x9c4bf861f0c46)) (q (w 0x2e9204dc00f062a 0x1e64007809b05da 0x26e038804d001e 0x25ea050c00f0f31) (w 0xee2056c013001e 0x1264027852707da 0x13d4206863d0936 0x121424483d11552))) (q (q (w 0x294c26185ab08ee 0x3e402e838b0966 0x2ed2027c32d01e2 0x1765d2848b195a) (w 0xe2c2c184ad0229 0x174122893709a6 0x19644aa890f009e 0x187c31086270c22)) (q (w 0x34ac5d282ed185a 0x2b2a027c32d0596 0xe5c23084f507de 0x8b42248795081a) (w 0x13bc2c18611121e 0xe4425d84bd0716 0x187c3138629095a 0x30b41b08245126e)))))))) (q (q (q (q (q (q (w 0x34ac5d283ad05da 0xcb4056804f0172 0x3c02680710142 0x3e013809b09f2) (w 0x13ec31c4027807a 0x77c091404d878a 0x4e421b810b0a62 0x13e09f810b09ca)) (q (w 0x68a038c0910151 0x29c2198091011e 0x2860078b068137 0xb641b888c903bd) (w 0x2140c340a98216 0x41c04880ca810b 0x2160aa8084815b 0x2baa059c531009d))) (q (q (w 0x3ec00c40b7801e 0x1cdc00787350e9e 0x155c00987390dce 0x63c3a282c103de) (w 0x79a065c0130e7e 0x1d1c0de81a309d2 0x10cc0b181991802 0x4e407f81ff014e)) (q (w 0x1d42053c00f0e6a 0x58c31482590d16 0x2e43ca80550ce2 0x1d3c3a28401014e) (w 0x1b0c39f87390e6e 0x4c39a81390196 0x1d42053c1ef001e 0x38639c873712fe)))) (q (q (q (w 0x243c3a282c116f1 0x29c37380e10c4e 0x32c361873f0e72 0x4c39f85570026) (w 0xb9407f84b6814f 0x12fc23e8b8b0172 0x1543a88023178e 0x7bc39c87370e9e)) (q (w 0x4c39a80a70e12 0x8e0098745001e 0x1d143a882c114b5 0x1c2439c80230dce) (w 0x1cfc2ab8013014e 0x27c3d640138026 0x1dc42e4023801e 0x1282053c9990cfe))) (q (q (w 0x10e442e8ca701ce 0x2cc0c480b919a6 0x3bc3ba40cb804e 0x32c0c480a681c3) (w 0xcb42c280ba814f 0x218c43286fb0177 0x59a065c7d50fde 0x334c21c8ca70176)) (q (w 0x29c01380b30cfe 0x217408e8076814f 0x328c00980a70cfe 0x12ac29981dc80ef) (w 0x7fc2fa822117ca 0x6bc080805102a2 0x4c21e823b02da 0x49414440a78272))))) (q (q (q (q (w 0x42c02781c903fe 0x29c18a8a410442 0x13e03b8013004e 0xcac25a812f023d) (w 0x1edc37687110916 0x4e43d587b90f8a 0x2340c6818b05aa 0x8e0118013001e)) (q (w 0x2e741d583a30711 0xbf4520852f0ad2 0x87c0ee81770a3e 0x7fc21985f50022) (w 0x5b404b81af0202 0x4e4009843d0476 0x11c40ff81248023 0x88408581c900be))) (q (q (w 0x4418a8a410a2e 0x13c01180270272 0x2dc008c0770026 0x2f1c0c68bb48047) (w 0x4c6658557106e 0x2145ba40278022 0x316a027c10b00a2 0x5c02780cb004e)) (q (w 0x10f40c6818b0022 0x8e009802300ee 0x33f4344813d035d 0x18844aa8aa3095a) (w 0x20dc368832d164a 0x31342ab87cf106a 0x2dc009843d1306 0x311c03b80110046)))) (q (q (q (w 0x90c2f840238022 0x333c61b8c810d4e 0x1f3c3198837104e 0x8c00889830aae) (w 0x4462380130316 0xcb413485f0804f 0x18cc41b88270da2 0x444c185570f9e)) (q (w 0x4462380270046 0x217405680ee8023 0x440508ca30872 0x1c40d740238026) (w 0x4c085801100c6 0x3c01e8012804f 0x1cc2dd8d2a809f 0x6b418280d7038a))) (q (q (w 0x44409c80690136 0x6240ba804d0172 0x8c02780a90286 0x311a02fc0130022) (w 0xf040c380d70b76 0x6e415585fd00b2 0x2e41758a9707ce 0x50c0c48175009a)) (q (w 0x44011804f0152 0x17c626805f0026 0x64699809a80b3 0x660098011009a) (w 0x17e4e683c1137d 0x6344878c791051 0xd1c18286270aae 0x17c68882e504f6)))))) (q (q (q (w 0x1341758a41152e 0x16400c898301aa 0x8c00880a90172 0x646268013009e) (w 0x66027802300b2 0x34ac3cc82450f15 0xb9407b81750716 0x9c04f80690136)) (q (w 0x8c009811104aa 0x9e02780190022 0x20d437a84fd1051 0x9c0c489830aae) (w 0x912013c0130032 0x1e643c580f700ba 0x26c172838b1a56 0x44412a809f00d2))) (w 0x4c02780230022 0x1664c1804d8032 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,222846737750257574251306500102),(1,7158178961150933295150),(3,98967590600839),(4,1925315),(6,98967590600843),(7,1523767),(8,13020643443),(9,13020643486),(10,118210050646062),(11,1277980),(12,14698430650),(13,1058472920119418994),(14,8043465026509153615927),(15,874053976508912225204654497830),(16,1040455772025577518),(17,15436628154),(18,2620652002506025054252595103034007123984343096),(19,13020643485),(20,102813934747694),(21,8671010152820710981678),(22,450646748549109799296241770556),(23,7932942212246935855218),(24,1927667096901771295),(26,1058472920454586482),(30,12215115830),(32,1040432130579177617),(33,2535561198696006806133832484716578),(34,8671005642624014049326),(36,1288072927828500487),(37,94018043199622),(38,13020643374),(39,13020643510),(40,1040451924875534483),(41,4464548965583463874585),(42,10604134430),(43,842266599142613106),(44,13020643392),(48,1058472920454709362),(50,8671010148971480932398),(51,69823362131476081516896302),(53,1058448728380383377),(58,63145469517485573458430537696293912665),(60,86871082655759),(62,1044962121572868231),(63,47688589949600865666060433056128630818),(64,63140865388218089759947553059124158536),(67,15975272216737939382303),(68,716157013214765191),(69,91269196996654),(71,87420772114478),(72,87420772081710),(74,648596970684858415),(76,1035927977974046777),(81,69823546725035202713952406),(82,69823841746828046554710062),(85,8523220014803664846982),(88,7932942225441410826304),(90,64986515114352048893673518),(92,1753174),(96,93547158688892175056152168895610451115051317031403554),(97,1035946121862733938),(100,37783396492987538466070557),(102,8560329682881566801966),(103,2535600816706494325583344669671458),(104,977391082450165909),(105,8670956120620299018355),(108,1062978719843835950),(112,8486326512911813492857),(122,1058448727105011758),(130,1585386922112114766),(136,1040432681274196014),(137,71032730817071915744944174),(141,1445775337355083873),(144,121510666362994),(147,124257364500594),(149,100616522227758),(152,127004801294382),(154,92919940833326),(155,102815813951534),(156,127005875298350),(157,37783396411920546150146077),(158,824246153520504879),(165,127004935774254),(174,8670879542385613029422),(176,71032915280008501645238386),(180,842273747042017394),(181,119852807954519),(184,6936818037214422122542),(186,14362542169),(187,127006881947694),(188,68613440138141325228826670),(189,7157994304219489812526),(193,6899902023371278147630),(194,8523413684433464639535),(201,7158183480145401430062),(202,11879686190),(205,7158129427602614665262),(206,8670987648018592907310),(207,71032915280023897827852402),(208,873792345753075846),(210,124804368777350),(211,129207784284206),(213,1058448726903808046),(215,7158160946752088260742),(216,873793445264703622),(217,873797843311214726),(218,1035930730847641646),(220,116561924391106),(223,96767157788718),(224,810742502202130478),(229,71032472544640482080079918),(230,8375664084310824402990),(231,102816619053134),(234,127008760995886),(235,66195846802871445372493870),(236,8486470650642897723439),(238,100616723832878),(240,129203019276334),(241,129207784005678),(242,58639802126312938828513326),(243,1040455773166034990),(244,3568508561317665567577431767834423411974782986),(246,8523368657782637125678),(248,1044962121572474926),(249,127004935569454),(250,8671010166568365080690),(251,1058449279075696686),(252,833264898251276334),(253,842272097036230702),(254,819734300642762767),(257,8670843516337842946094),(258,102815948431406),(259,127005002899502),(263,986391134677852206),(265,66195846811884692343840814),(267,1058448728581586990),(268,986406525491798130),(269,124258908258418),(270,6899906540716881657902),(271,98968060436526),(273,581890458266155952502844833838),(274,8523220006007638736942),(275,117651435413527),(276,8670811982342277775406),(278,1945683688864546872),(279,842273746303639598),(280,11879456814),(281,127008760717358),(282,114852565094406982325723196),(283,12987453666284765192284),(285,129204227457070),(286,7158178967747667476526),(288,71032952232041246001872943),(294,1040424983082360878),(296,130872344585080844925001750),(297,68613440102104832433602606),(298,8523220008206661992494),(299,581888338956221946707763904543),(303,542282723869648829649492566154),(311,1058448728715903022),(316,103916131229846),(322,124255217016946),(323,8671010166018608849031),(329,102816485367922),(332,102816619585650),(334,102816350888050),(336,950359589014364275),(338,98968060395688),(342,65890921799030417100750904),(346,1062978720179241074),(348,8523382168583801094294),(362,91269197053998),(363,8671010164367395594354),(364,120410953375858),(366,134155586650226),(372,134154512908402),(373,129208120270962),(378,7158178972145177116786),(380,4612208489316651565116),(383,1040455773099180166),(384,12416630936),(394,15705333875),(397,842273747646120104),(407,124808731189362),(422,581890458303198084178522620038),(423,2398328957551734112270),(425,1058448727105191982),(431,19109802627395240610011181250073182242),(432,36573585126071831024336951),(434,134705409843314),(438,8523238036351483216022),(440,986406526230118514),(441,98967590625448),(446,986399382491603098),(447,1040432681274515591),(450,8523359623643334262918),(452,117661167575174),(453,15705260122),(454,85768417288256),(462,118211795902578),(463,7158147428805843665010),(464,120410819158130),(466,119861063278730),(469,127007620407462),(470,15704203351),(471,8154023894309080105016),(473,37783396492990289057341500),(474,14942272545964605792262),(475,1099007517198532722),(479,19647110851797799667941390),(482,120410684416114),(483,8782565635006407006921443971874822),(484,128657491845258),(485,122105197422654854925770786),(486,118211661160562),(493,15436898419),(495,5829522438852700192782),(498,1044962120431624238),(499,1017933926604423282),(500,765697708895248445),(505,765698808541700142),(509,111833681639768119432634418),(513,124259042738290),(514,842273746773524594),(516,8597025012095827361942),(519,102816485294234),(520,127008761258150),(522,8670811987840976789619),(528,8043744285425212391538),(529,8634116675668878155891),(533,828762947421626482),(535,8080516178031825715357),(538,70730241085215083955568755),(540,1884280),(543,8043748798918967836787),(544,58639839069340680739242030),(547,846779544954364018),(549,981870486714253360),(550,126456119214177),(551,98967590600871),(554,128653330194523),(565,103366643761299),(567,1042411403778606690308607893526),(575,1400686012351053880),(576,11437526309087280939033),(583,118211795427475),(586,896319142465953906),(592,15436316700),(593,66195625441946408410243206),(608,8671010164365583343730),(610,36573216069578322816000014),(611,6715326462154775167006),(612,86446866914381592246206495),(622,194620672491619),(635,1098981675721973874),(642,11437499269896189689875),(645,1017916332539568242),(647,127008761061542),(662,571996609764109550677930729494),(674,14942074387581001416719),(677,130307833036989),(686,8671014676764995158130),(694,11806974655895244832814),(701,68312352552513623454531698),(703,846779546565165170),(704,842274297670320242),(714,1098993770350174322),(716,95119165472814),(727,13651153631026661179442),(730,97024377391585950889074710),(742,3547417),(744,1445719259778662482),(747,134150553231474),(748,3383583),(751,8338910223695174844530),(752,3514655),(753,3547423),(756,6936818044912748806259),(759,12215058489),(760,37783211944481458322112560),(765,8670956114573656211590),(766,873778601320824946),(769,96768433111086),(771,3383607),(775,3547447),(788,3547457),(792,16443408573),(793,7852679246),(800,842273745229897842),(812,3383643),(813,842273747041992818),(814,1058473471284396146),(815,71031291804385585078034547),(822,846779546565034098),(823,6899902032168378056819),(826,80273610948728),(829,1666447868389384290),(831,1884224),(836,1058466873409265803),(838,36574286205931623916429337),(841,963870386419859479),(846,15436824666),(850,8523287577596651708530),(862,3383667),(864,1017931725836279922),(867,1058449279075721355),(874,7896107292887120011378),(878,1058472916428152946),(897,8671010163816297185394),(931,1058472916629209118),(933,1040418382992457758),(948,80273610948686),(962,115459191160925),(966,1058448727910498350),(972,1917052),(976,1040450275608092807),(980,102815813828687),(1026,1058472370967634059),(1031,118761685377159),(1035,15705071695),(1065,2398346976348290105366),(1070,1884256),(1084,85767141990461),(1087,1022419930287661190),(1101,103366643605651),(1104,3449209),(1108,3247018815222519611406),(1119,4464634531777360625712),(1134,990912328638914707),(1139,968374535870169230),(1143,16443408569),(1144,842259452384034894),(1145,819741997224288271),(1153,2398346971950243561486),(1154,37783396492990289057349692),(1159,3514721),(1165,37783396492986988710199325),(1170,96768432914478),(1174,11437373169657520111647),(1180,11843354666614263267366),(1187,1040450275608289415),(1192,117659958714422),(1194,3416445),(1195,12214599737),(1208,12765664863547799822362),(1212,15436333086),(1213,15704768542),(1217,524335),(1223,981870487116439579),(1226,842274297670213779),(1228,14631010397),(1230,129206173802669),(1232,121508719919276),(1233,4612208495362153349176),(1234,37783211917445566571151389),(1236,102816753819802),(1242,86869271273502),(1254,129207784136843),(1255,129207784038539),(1260,990912328639144083),(1267,66528306159694),(1289,1292601819042373720),(1299,134702725243050),(1308,4612208486566060326968),(1312,127008761110697),(1315,4612208489316584456252),(1321,1585335794821455960),(1322,124807925784691),(1325,4612122915974116999197),(1329,1288077325875011610),(1346,11879653422),(1355,129207784661197),(1360,118211594018951),(1361,14020088512500852293692),(1362,4464634536726975152184),(1368,1288077325875011598),(1382,12214452281),(1385,37783396492985339442855992),(1386,1040432681274720302),(1388,96722736412686113875361838),(1395,15704965174),(1397,12214255663),(1402,529893347551166240492519604253),(1407,4612122915974116933661),(1411,15436529718),(1424,47757034509311830261170206),(1438,86865713946639),(1443,1058449279075737739),(1449,842260551761551502),(1454,102816753819818),(1456,1053962723422060682),(1470,7932924197847889485967),(1476,103916131229862),(1480,93469629595694),(1483,129206173671594),(1485,129758144512139),(1489,10603585566),(1490,1917048),(1492,119857371389982),(1498,83569393999950),(1503,1917158),(1506,129205167022126),(1510,842273747780182166),(1513,1441218405574606903),(1514,8043492070650799120522),(1517,711653962940539014),(1522,124806650757288),(1531,1058466323049701515),(1535,102814740209757),(1551,98967590600782),(1553,12987070844371909402653),(1557,100066161795102),(1559,86867861430287),(1560,1916992),(1562,15704752156),(1563,119853277749326),(1567,129207784317098),(1571,786479),(1574,1916975),(1579,1288055334031802385),(1581,983087),(1592,13651113095329869389874),(1596,1585352840405852247),(1597,842272098311438490),(1599,1288056434617212954),(1604,10604077086),(1617,1884207),(1619,1884284),(1623,15704719384),(1625,129207784399021),(1626,1288056434617212950),(1627,1040432130646196270),(1640,1058470170803527819),(1645,11843201539279130247199),(1646,26296534905579585715617823),(1647,981871590655615111),(1648,986391133134307406),(1655,100060793151545),(1662,85768417288270),(1672,69822624248208381566926986),(1674,7158178974346951868550),(1685,1917024),(1687,968376736571383955),(1695,58639839069354975732777094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577049 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x239c2a4857b0841 0x58452089cf1736 0x442158d1105d6 0x9405c40138026) (w 0x20a400982e505ae 0x1f3c41a882b106e 0x13402c8557189a 0x8c0088019004e)) (q (w 0x154c4094011809e 0x1ec41ab835d0042 0x155c0088801001e 0xc1c007c0111002) (w 0x60c1508b608023 0x4e007840f0646 0x3a00cc28b001d 0xa4c00740238522))) (q (q (w 0x9e19c800e804b 0x3a026c20b001d 0x2f14007404f842a 0x17617a800e80b3) (w 0x3a02fc15b001d 0x534007406382b2 0x1c60ab800e80d3 0x3a039c153001d)) (q (w 0x52400740778632 0x2360a0800e810b 0x3a04bc14f001d 0xc74007409b828a) (w 0x286190800e813f 0x3a053c31f001d 0xa6400740a98646 0x2ce102800e815b)))) (q (q (q (w 0x3a05bc137001d 0xa5c00740bb853a 0x356189800e8197 0x3a071c33b001d) (w 0x265400740e7862e 0x3c6202800e81df 0x3a079ca27001d 0x5e400740f78d8e)) (q (w 0x3f64ec800e81f7 0x3a02bc057001d 0x60c007410388d6 0x45e0c9800e822b) (w 0x3a08ccb53001d 0x13dc007411d833a 0x48e3c6800e823f 0x3a092c9a9001d))) (q (q (w 0x142c007412f96ba 0x4de18d800e8267 0x3a09fcbf7001d 0x15fc00741419136) (w 0x5162c0800e8287 0x3a0a3c595001d 0xdb40074149900a 0x53e0e5800e829b)) (q (w 0x3a0a8c1cd001d 0x1ea4007415383ae 0x6008800082ab 0x3a0abcce1001d) (w 0x764007406b80d6 0x56e697800e82b3 0x3a0b0cd3f001d 0x1104007416391e2))))) (q (q (q (q (w 0x59e43f800e82cb 0x3a0b6c1e5001d 0x31ec007416f82e2 0x5e6668800e82e3) (w 0x3a0c1c65b001d 0x7dc007418f8bd2 0x65e137800e8327 0x3a0ccc1fb001d)) (q (w 0x364007419d885e 0x68e101800e81b3 0x3a0d4c66d001d 0x197c00741ad95b2) (w 0x7165a3800e837b 0x3a0e3c1cf001d 0x84c00741c9841e 0x73610b800e8397))) (q (q (w 0x3a0e7c21d001d 0x2ffc00741d78cde 0x77e659800e83b3 0x3a0f2cbcd001d) (w 0x125400741ef8c82 0x7ee352800e83ef 0x3a0ffc56d001d 0x1b5400742018d82)) (q (w 0x816204800e8407 0x3a104c223001d 0x8a400740038006 0x836117800e8417) (w 0x3a0d5c1ab001d 0x19400740b18162 0x3d607a800e80cb 0x3a093c127001d)))) (q (q (q (w 0x103c00740a5814a 0xa6014800e841f 0x3a108c4a3001d 0x6d40074213847a) (w 0xbe017800e836b 0x3a00ac015001d 0x44c007406780ce 0x85668a800e8227)) (q (w 0x3a10bc253001d 0xd4c007416982d2 0x4600883c6843b 0x3a110c34d001d) (w 0x105400742238992 0x8ae223800e8453 0x3a117c25f001d 0xc4007423984ae))) (q (q (w 0xc602c8bbe801f 0x19fc04c85851345 0xc9404cc439194e 0xf6c06c853f013e) (w 0x31c4d080fc847b 0x3f60c981d7041e 0x19fc25083370131 0x8f407e8069194e)) (q (w 0x6d41ed80d90a7e 0x298c39c40998062 0x18a42f183490f5a 0x255c11c87ee81b3) (w 0x19c463c87b90e8a 0x6cc0a780b901b2 0x72c1318231067e 0xc94094806900c6)))))) (q (q (q (q (q (w 0x3f604f80a90392 0x66c09a81490411 0x2ec10f82a50c06 0x6d404c80fd004a) (w 0xbb41a740318062 0xc60188bbe8133 0x60c0e783db0225 0xb6a07ec059032e)) (q (w 0x4bc0d981ab0256 0x65409b809f067e 0x3f402f806302a6 0x2efc02c81dd033a) (w 0x38433a40318062 0x3f64e6811c81c3 0x44e07e81150239 0x203c23980390245))) (q (q (w 0x4a4037821c8073 0x44a08ac17d0302 0x78c08e411387b6 0x6940f08196823b) (w 0x8dc0618039065e 0x45452980d708ee 0x187c31385d9121e 0x12cc33f82ed03fe)) (q (w 0xe634e8439023a 0x1784333800f0209 0xe405c82230bb2 0x25e45838ca70226) (w 0x3e5df885d0062 0xe601883db0239 0xafc47783a502b9 0x2f5406282df028e)))) (q (q (q (w 0x5a466f81e10bfa 0xe405681830286 0x2efc007803100b2 0x23740b9820a801f) (w 0x64c0eb820f0542 0x1c402c81a7032e 0xc600783db177e 0xc60188113177d)) (q (w 0x11410480910439 0x11617681ac8073 0x10e4250847d15fd 0x98c42e8ca70cfe) (w 0xe404680970336 0x3c00a80b900b2 0x61a018cbbf0062 0xe622681070122))) (q (q (w 0x2440958123177d 0xe4039809701c2 0x24404782148073 0x2172047c21d032e) (w 0x3e018800f0072 0x24b400880491599 0xb72008c0ed0c1e 0x7f2018c0d50c62)) (q (w 0x2d8201cc17f14c6 0x199c6114049878a 0x17643fe87150fde 0xeca048cab1098a) (w 0x30e3fe87ef071a 0x30c5e982ed19b5 0x1f1c57a87108227 0x263c42941158f8a))))) (q (q (q (q (w 0x2664061802d05da 0x5ac225402d81da 0x84c0f38434823b 0x16418a80b7001e) (w 0x2e940e181128247 0x25ec08a831505fe 0x7541b98027064a 0x2e40598059062a)) (q (w 0x2d840918005085a 0x44e02c80b7001e 0x2b9c61880c90f31 0x32600b8999174a) (w 0xe2c3cc84551545 0x30c45e9862112aa 0x9c5738ba50257 0xdcc05383250226))) (q (q (w 0x3c02c831503aa 0x8d43cc41138166 0x18844aa8d2b0716 0x2e945738c3117a6) (w 0x1a6c638838a825f 0x2b9c07682ed04a2 0x1e642c28c3112f6 0x2e45d2813104fa)) (q (w 0x8c091821303ce 0x3c18a81d506e6 0x8e02c81130166 0x2e406184c5098d) (w 0x143423a8785022a 0xa94114823b034e 0x1bc06380bf064a 0x65c0c9820f03ae)))) (q (q (q (w 0x3c10380f5043a 0xb408a40bf8046 0x2694384402d8172 0x30ac3a18751136a) (w 0x8c05440c78e72 0xa9407180c881eb 0x4c10380a1041e 0x2fc011800f01ea)) (q (w 0x22c10b81908047 0xcc0bb40bf8262 0xc405f80f583e6 0x2d8402483a10426) (w 0x29c02c80b7001e 0xfac0dc40318046 0x14742ad856300da 0x84c09881f10116))) (q (q (w 0xb1c17483cd073a 0x2dc059800f004e 0x15a404e80cc8093 0xdbc247854b0602) (w 0x84c1e682e90c62 0x147c54280f50126 0x484024837303e6 0x8c05380b3001e)) (q (w 0x12602c80b70792 0x2b9c5d283611a55 0x15a2036c9991862 0xda41d5809d8a96) (w 0x2a140bb80f50712 0x9c1b9814b0a3e 0xc402480b900da 0x16400780a7064a))))))) (q (q (q (q (q (q (w 0x3d40b740318166 0x2dc00780d500ba 0x2f4a018c0230062 0xfcc02e40499272) (w 0x87c07186030262 0x28410780a9054a 0x3c0118031040e 0x18c11982128047)) (q (w 0x3c02c83150046 0x21e419b81548063 0x84c04d8c31002e 0x8c00781e7025e) (w 0x1760188059062a 0x3b42ee83ad08dd 0x2c82036cae714c6 0x16140368c2b1752))) (q (q (w 0x2e46188ba50f32 0x8c094803100ba 0xcdc523403180b2 0x1edc3d689510f72) (w 0x159407d405d8f8e 0x1b6119821903e2 0x1e6469583ad0275 0x2fe5738ba51862)) (q (w 0x5c109806d0172 0x164011806900c6 0x152036c00f0062 0xb9411685e302fe) (w 0x1bc55083650592 0x7b407d847701a2 0xdcc28c851d0aca 0x59411980f503e2)))) (q (q (q (w 0x1dc07380b30252 0x3c01880590046 0x34ac1768aa480ab 0xa44cc8c3115ce) (w 0x11dc286819105aa 0x47c23884750b06 0x57c5ea8285018a 0x8c07380b700aa)) (q (w 0x1b4007803100b2 0x34ac1d68a1280ab 0x1de01c838b0f32 0x22c03b8c890e95) (w 0x39c09481650262 0x3c01880590046 0xc602a80b900da 0xc4036c0bf002d))) (q (q (w 0xc602c80550172 0x15605e80c508e9 0x5ea016c02d018d 0x15941f240778126) (w 0xce5c880330117 0x54c11880770262 0xc4011806300be 0x8c4049405f801e)) (q (w 0x15452a8b910c06 0x3f40b381e102be 0xc94016802880ab 0x3f40b381a3039a) (w 0x8c018805f00aa 0x4744cc8970805b 0x198419280d880c7 0x7840af80630206))))) (q (q (q (q (w 0x15405c802d04c6 0x17c07e812902ce 0x1ce2016c0310046 0x178c01c8735008a) (w 0x9f41fd869b0c52 0x2f9405c8027013e 0x2e4411d8029050e 0xb4032813119be)) (q (w 0x4a402f80fd09b6 0x3c01882070046 0x4ac1928116805b 0xa4573819b0136) (w 0xb40188023124a 0x264573403980be 0x2e44618806f0052 0x26c04280770262))) (q (q (w 0x98c118897b0192 0x3c016805f0072 0xb601880230252 0x1b741758c3f0335) (w 0x24402e4039801e 0x11d44bd85830172 0x5c192850d05d2 0xa1405d80bd018a)) (q (w 0x5b408b806f0052 0x54c30189250336 0xc4016800f0072 0x126c1c540458046) (w 0x30c41a4861f0cb2 0x31403b81c903b2 0x27c1748325081a 0x2f6c0e0802501e6)))) (q (q (q (w 0x1141318231032a 0x3c01c82070252 0xb60118031005a 0x1409880330335) (w 0x8c018802d001e 0xdac31885d6800b 0x7ec0f782030156 0x6a4092837303f2)) (q (w 0x2d4059814501e2 0x8e05b8139015a 0xdc5c481410365 0x14440108373040a) (w 0x2cc05b83151482 0x3c002813900b2 0x2b540a8850e8043 0x8430181cf032a))) (q (q (w 0x8600780050272 0x2ac0fb808b037d 0x29405b8023044a 0x2b408880f10266) (w 0x3c00281390042 0x2cc12681b0800b 0x1404b8073001e 0x9f402480c28043)) (q (w 0x65c114803d064a 0x70c0dd80b9031e 0x19c05981950c06 0x62461a4023802a) (w 0x16143468caf017e 0x4c57387990716 0x166401480b90046 0x8400a80670166)))))) (q (q (q (q (q (w 0x1400a800f00ce 0xeac04e822a8027 0x3d41c4821306d2 0x52c28f8a8502ee) (w 0xac00a80b306e6 0x8e002800f0026 0x9341cf809700ad 0x3c00281990046)) (q (w 0x9c03640238026 0x5405c81b702de 0x3c009802b0046 0x2340364023800a) (w 0x2e4009802b0046 0x4e0028015001e 0x8465b808f0845 0x1400a80670166))) (q (q (w 0x8600780130272 0x3c410680030709 0x4c09c802104aa 0xe0078005002a) (w 0xe6c02140059946 0x1a845e9859d0b3e 0x1412007c2ed0c3e 0x1d4529401381ca)) (q (w 0x199c2ed89550966 0x7ac1a540158bb2 0x3e2c2800e8043 0xa011cc4d0005) (w 0x13c29d40279746 0x2bac00140298782 0xb64c180028057 0xf7c2ec8267001d)))) (q (q (q (w 0xc63b3882b0302 0x187c00780210b39 0x3e2ee85d91142 0xdf42548879075d) (w 0x20dc05183690776 0x10342e8834a8043 0x11dc19884710796 0x20a425982ad1472)) (q (w 0x209c1da867709ba 0x148c27c80030042 0x18cc41b87671056 0x89c0bf8129106a) (w 0x37407486f5001e 0x18cc41a803101ae 0x20ac3b3883719de 0x13e4001802d0aae))) (q (q (w 0x3e0018ba3000a 0x19dc23884dd0cf5 0x167c2a280d708ee 0x1af4450801305a2) (w 0xd2c30f86230c0e 0x148c27c87e9159a 0x4e04188350ece 0xc63f48acd19b9)) (q (w 0x120424182ef08fd 0x4c01880b88067 0x20c319824f0492 0x2e8c001800f000a) (w 0xac0018c4d0006 0xbdc1bf86f4801f 0x582009c7e905ca 0x58c110402b82ae))))) (q (q (q (q (w 0xc9407b88788063 0x744026844e806f 0xb7c17180a9024a 0x16bc20682b88073) (w 0xa01ec03904fa 0x14340ef40438aae 0xb94239814d05c2 0xcc417c8a3908ee)) (q (w 0x121404040458b16 0xd042cf80c10912 0x177403f89551142 0x99c65a80498bb6) (w 0xac413405584ca 0x540098325006e 0x20ac0c083df1206 0xae29188370fd2))) (q (q (w 0xf42cf80ff1769 0x187c31186bd1142 0x15e41a87e90696 0x3fc05185470051) (w 0x4c0ad86f50ed2 0x1fa402b82e505ee 0xa641b883513ce 0x5c00983250441)) (q (w 0x16d457f834b0692 0x1fa4014882508fa 0xea02bc837106a 0x76c1c3810d007e) (w 0x29c1108019054a 0x2e400b832500d6 0x209c067812d0be2 0x148c02a812900ae)))) (q (q (q (w 0x1fa441a89e7106e 0xc27c882b0ece 0x15c00981568077 0x5430f88270696) (w 0x1e401d817d0bb2 0xc02a802b00de 0x1fa43b3882b09f2 0x10c41b883513ce)) (q (w 0x2ed2015c00f0a46 0x8641a859f0042 0x534551806b19f9 0x1ac401082e50682) (w 0x279c01e86bd0d42 0x9a43688837106a 0x2412010c7e90006 0x13403583e919fa))) (q (q (w 0x1bd402081e5183e 0x20dc3f480df08fa 0xbf437a403b81ae 0x1ac06d814d054a) (w 0x4b41e58017076a 0x6461b8827008a 0xec05c80390042 0x20d43b3882b0252)) (q (w 0x9a436880d7106e 0x12463f87e90006 0x13e4001826504ce 0x279c3f487671056) (w 0x862918837106a 0xb9400980ef0ed1 0x2bfc0008047117e 0x3ac06f847d0dea)))))))) (q (q (q (q (q (q (w 0x1d9c24b8029104a 0x20dc41a89e70fd2 0x605781290042 0x1340ed820500f9) (w 0x5c19280a10442 0x33c09685f10172 0x1d9c0948001104e 0x20dc41a89e70fd2)) (q (w 0x601080d70a46 0x4c43c847715a5 0xa40ab8069128e 0xa641b88350fd2) (w 0x1a40a680e30441 0x22fc00b82e50026 0xa4412847d15fe 0x20dc41a89e70fd2))) (q (q (w 0x11dc4a380308077 0x1ac0a682e5055a 0x315c00b83250da2 0x5448d85f10172) (w 0x401d8827019e 0x148c01580d70042 0x1fa43b3882b0006 0x10c41b883513ce)) (q (w 0x20a40018c4d001e 0x2e8c0018ca30086 0x6840eb40018006 0x560848088801f) (w 0x46200bc387087d 0x2e005818d012a 0x3e00081bd001d 0xf04344899d1341)))) (q (q (q (w 0xe40d780190422 0x38200cc10b00a2 0xc00c81590292 0x4f413c81708033) (w 0x6bc10a81610202 0x46c1a340218006 0xb8409b82e505fa 0x16c2868325172e)) (q (w 0x2df44e7804f038a 0xe40658215087e 0x113408588e70162 0x64069402b8002) (w 0x5a00cc0010042 0x5e084809700e2 0x1da400580510039 0x1b4413488be803b))) (q (q (w 0x1e8400a84770043 0x1ecc67781bd003a 0xaa00ac633106a 0x1b441348029050e) (w 0xe447380cb16fa 0x400180150216 0x25c00b8768802b 0x56000801500e6)) (q (w 0x1bd445f82470065 0x33bc007800b0c66 0x54412847d0f66 0x328c6268001106a) (w 0x209a005c0030aae 0x2c00c8837019e 0x209441a87670aa2 0x328c6268829002a))))) (q (q (q (q (w 0x2e00185571306 0x1c6c134818b0da1 0x20dc3198a5b117e 0x82007c83519de) (w 0x41c00986330112 0x209423e800b001e 0x441a8983002a 0x155c4148ca3189a)) (q (w 0x12d41af400b8006 0x1c404688270e36 0x54412847d0016 0x31343b38829106a) (w 0x155400089831946 0x600185570aa2 0xbac0308201021d 0x4447981808017))) (q (q (w 0xdd423286570bc6 0x1d1c38181850386 0x2e4000800305d6 0x2e01a800a801f) (w 0xc008c557038d 0x147c2ae40138002 0x100c00d836b000e 0x1bd2003c2eb03be)) (q (w 0x1734415876703d2 0x1ec04186290bc6 0x103423188a90cae 0x5d4007802d000e) (w 0x2e43a380030bde 0x328c000800b0d26 0xc62680130006 0x424025822e8017)))) (q (q (q (w 0xb640178371027e 0xdc2fe401580e2 0x30dc260803500a6 0x155c65186f5106a) (w 0x311c00080150006 0x2c0018c4d0006 0x17ec0bc4015805a 0x104412081d30bfa)) (q (w 0xf9c54b81b90a3a 0xbac093800300e2 0x67c2ae40178002 0x177c01282a50a3e) (w 0xbac0ef8127002e 0x5465180178002 0xc62680030016 0x40fa400b8026))) (q (q (w 0x22a420680068027 0x1fec23e8007801e 0x1d1c00187ef167a 0x1192007c0b90002) (w 0x14b404383750cae 0x316c07682ed08fa 0x5600082eb0006 0x544ab8c2f077d)) (q (w 0x1d1c00180ed001e 0x3e00980b90002 0x2e400080070e8d 0xc0078aea800f) (w 0x40018011000a 0x20dc61b85a4801f 0x18244aa85571052 0x147c32e81c305a6)))))) (q (q (q (w 0x160c006827d0a7e 0xedc00d821b056a 0x6142fe846d009e 0x18401a820101ae) (w 0x417581df0006 0x1c127801e801b 0x2b3441a847d020a 0x2e407685571052)) (q (w 0xbac0078003001a 0x140018aeb0002 0x40018011004e 0x3e403040078046) (w 0x1c0058001002e 0xc00880050046 0x205c00480018002 0x11002))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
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
  intro h55 h59 h80 h95 h103 h120 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577049 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4080 u103 103),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1023,Z2020,Z3559⟩,⟨⟨Z318,(R Z4157 u126 126),Z318,Z318⟩,Z1248,Z2231,Z3799⟩,⟨Z550,(R (R Z1443 u96 96) u124 124),(R u55 Z2601 55),Z3935⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1780,(R (R Z2964 u123 123) u125 125),Z4012⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4101 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1082 18),Z2093,Z3615⟩,⟨(R u80 Z396 80),Z1285,Z2307,Z3858⟩,⟨Z607,(R (R Z1497 u95 95) u125 125),(R Z2697 u124 124),(R Z3952 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1826 98),(R (R Z3096 u59 59) u64 64),Z4028⟩⟩,⟨⟨⟨Z184,Z4118,Z184,Z184⟩,Z1129,(R u34 Z2126 34),Z3672⟩,⟨(R u65 Z447 65),(R u82 Z1328 82),Z2351,Z3896⟩,⟨Z647,Z1617,Z2762,Z3970⟩,⟨(R u82 (R Z916 u66 66) 82),Z1898,Z3372,Z4045⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4138 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3741⟩,⟨Z520,(R (R Z1392 u95 95) u123 123),Z2525,(R Z3916 u124 124)⟩,⟨Z669,(R u34 Z1723 34),(R u128 (R u120 Z2900 120) 128),(R Z3988 u96 96)⟩,⟨Z967,(R u98 Z1937 98),Z3465,(R Z4063 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4084,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1053,(R u120 Z2056 120),Z3574⟩,⟨⟨Z331,(R Z4165 u124 124),Z331,Z331⟩,Z1260,Z2240,Z3817⟩,⟨Z556,Z1464,Z2624,Z3940⟩,⟨(R u80 Z804 80),(R Z1794 u103 103),Z2969,(R Z4016 u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4105 u103 103) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1089 18),Z2100,Z3619⟩,⟨(R u1 Z411 1),(R u18 Z1297 18),(R (R Z2326 u111 111) u125 125),Z3863⟩,⟨Z618,Z1502,(R u55 Z2704 55),Z3956⟩,⟨(R u18 Z890 18),(R u98 Z1836 98),(R (R Z3200 u61 61) u64 64),(R Z4033 u126 126)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4123 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u55 Z1139 55),(R u34 Z2135 34),Z3703⟩,⟨Z455,Z1337,(R (R Z2378 u112 112) u126 126),Z3901⟩,⟨Z652,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u120 Z2783 120),Z3975⟩,⟨Z948,(R Z1904 u103 103),Z3432,(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4142,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1190,Z2198,Z3759⟩,⟨Z529,Z1399,(R u34 (R u18 Z2551 18) 34),Z3921⟩,⟨(R u80 Z700 80),(R u98 Z1735 98),(R u120 (R Z2908 u119 119) 120),(R Z3994 u103 103)⟩,⟨(R u18 Z982 18),(R u98 Z1948 98),Z3491,(R (R Z4067 u96 96) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4091,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1064,Z2067,Z3589⟩,⟨Z343,Z1267,Z2258,Z3830⟩,⟨Z560,(R (R Z1473 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3944⟩,⟨(R (R (R u80 Z827 80) u96 96) u112 112),(R u34 Z1802 34),Z2989,Z4020⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4109 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1103 82),Z2109,Z3635⟩,⟨(R u1 Z420 1),(R u18 Z1305 18),Z2331,Z3873⟩,⟨Z630,Z1513,Z2736,Z3962⟩,⟨(R u82 Z902 82),Z1852,Z3321,Z4037⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4127,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1150 u31 31),(R u98 Z2151 98),Z3718⟩,⟨Z497,(R (R Z1366 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),(R Z3906 u103 103)⟩,⟨Z657,(R u34 (R u1 Z1666 1) 34),(R u63 (R u55 Z2821 55) 63),(R Z3980 u126 126)⟩,⟨Z952,(R u34 Z1917 34),Z3451,Z4054⟩⟩,⟨⟨⟨Z302,Z4148,Z302,Z302⟩,Z1211,(R (R Z2219 u111 111) u123 123),Z3764⟩,⟨Z541,Z1407,(R u98 (R u82 Z2577 82) 98),(R Z3925 u96 96)⟩,⟨(R u80 Z712 80),(R u98 Z1740 98),(R (R Z2934 u59 59) u61 61),Z3998⟩,⟨(R u82 Z997 82),(R u55 Z1968 55),Z3498,(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4097,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1072,Z2083,Z3595⟩,⟨(R Z377 u16 16),Z1274,(R (R Z2297 u47 47) u61 61),Z3840⟩,⟨Z581,Z1490,Z2647,Z3948⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1812 34),Z3087,Z4024⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4114,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1115 82),Z2116,Z3642⟩,⟨(R u1 Z426 1),(R u82 Z1319 82),Z2339,Z3878⟩,⟨Z634,Z1532,(R Z2749 u119 119),(R Z3966 u96 96)⟩,⟨(R u82 Z909 82),Z1875,Z3333,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4132 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2160 98),Z3733⟩,⟨Z513,Z1381,(R (R Z2461 u16 16) u64 64),Z3910⟩,⟨Z663,(R u98 (R u65 Z1692 65) 98),(R (R u55 Z2829 55) u56 56),Z3984⟩,⟨Z962,(R u34 Z1924 34),Z3460,Z4058⟩⟩,⟨⟨⟨Z310,(R Z4152 u126 126),Z310,Z310⟩,(R u120 Z1224 120),Z2224,Z3774⟩,⟨Z545,Z1414,Z2594,Z3930⟩,⟨Z735,Z1753,Z2958,Z4006⟩,⟨(R u82 Z1007 82),(R Z1980 u47 47),Z3536,(R Z4076 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4081,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1046,Z2026,Z3560⟩,⟨⟨Z320,Z4159,Z320,Z320⟩,Z1251,Z2233,Z3800⟩,⟨Z551,(R (R Z1445 u96 96) u124 124),Z2604,Z3937⟩,⟨(R u80 Z751 80),Z1781,Z2965,(R Z4013 u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4102 u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1083 18),Z2094,Z3616⟩,⟨Z402,Z1286,Z2320,Z3859⟩,⟨(R u80 Z609 80),(R (R Z1499 u95 95) u125 125),Z2700,Z3953⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1827 98),Z3196,Z4029⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4119,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u55 Z1133 55),(R u34 Z2128 34),Z3680⟩,⟨(R u65 Z449 65),(R u82 Z1329 82),Z2362,Z3897⟩,⟨Z648,(R (R Z1627 u16 16) u31 31),Z2773,Z3971⟩,⟨Z917,(R Z1899 u103 103),Z3395,Z4047⟩⟩,⟨⟨⟨Z244,(R (R Z4139 u112 112) u124 124),Z244,Z244⟩,Z1182,(R (R Z2193 u47 47) u59 59),Z3745⟩,⟨Z522,(R (R Z1393 u95 95) u123 123),Z2537,(R Z3917 u126 126)⟩,⟨Z671,(R u34 (R Z1729 u2 2) 34),(R u128 (R u120 Z2902 120) 128),Z3991⟩,⟨Z970,(R u98 Z1938 98),Z3467,(R Z4064 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4085 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1058,(R (R Z2059 u103 103) u112 112),Z3575⟩,⟨⟨Z332,(R Z4166 u126 126),Z332,Z332⟩,Z1262,Z2242,Z3821⟩,⟨Z557,(R (R Z1469 u31 31) u61 61),Z2630,Z3941⟩,⟨(R u80 Z805 80),(R Z1795 u103 103),Z2972,Z4017⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4106 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1093 18),Z2102,Z3620⟩,⟨(R u1 Z414 1),(R u18 Z1299 18),(R (R Z2328 u111 111) u125 125),Z3864⟩,⟨Z621,Z1503,Z2706,Z3958⟩,⟨(R u18 Z894 18),(R u98 Z1837 98),(R (R Z3201 u61 61) u64 64),Z4034⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4124 u112 112),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u55 Z1142 55),(R u34 Z2137 34),Z3704⟩,⟨(R Z483 u2 2),Z1341,(R (R Z2379 u112 112) u126 126),Z3902⟩,⟨Z653,(R (R (R Z1631 u16 16) u31 31) u64 64),(R Z2804 u126 126),Z3976⟩,⟨Z949,Z1905,Z3437,Z4051⟩⟩,⟨⟨⟨Z287,Z4143,Z287,Z287⟩,Z1196,Z2205,Z3760⟩,⟨Z530,Z1400,(R u34 (R u18 Z2557 18) 34),Z3922⟩,⟨(R u80 Z701 80),(R u98 Z1736 98),Z2912,Z3995⟩,⟨(R u18 Z983 18),Z1955,Z3493,(R Z4068 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4092,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1065,Z2076,Z3591⟩,⟨(R Z348 u103 103),Z1268,(R (R Z2270 u112 112) u124 124),Z3833⟩,⟨Z562,Z1478,(R Z2643 u119 119),Z3945⟩,⟨(R (R (R u80 Z828 80) u96 96) u112 112),(R u34 Z1803 34),Z2990,Z4021⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4111 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1107 82),Z2112,Z3637⟩,⟨(R u1 Z421 1),(R u18 Z1306 18),Z2332,Z3874⟩,⟨Z631,Z1514,Z2745,Z3963⟩,⟨(R u82 Z903 82),Z1854,Z3325,(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4128,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1158,(R u98 Z2154 98),Z3719⟩,⟨Z498,(R (R Z1367 u31 31) u59 59),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3907⟩,⟨Z658,(R u34 (R u1 Z1668 1) 34),(R u63 (R u55 Z2823 55) 63),Z3981⟩,⟨Z953,(R u34 Z1918 34),Z3452,Z4055⟩⟩,⟨⟨⟨Z305,(R Z4149 u124 124),Z305,Z305⟩,(R u120 Z1212 120),(R (R Z2221 u111 111) u123 123),Z3765⟩,⟨Z542,Z1411,(R u98 (R u82 Z2583 82) 98),Z3927⟩,⟨(R u80 Z713 80),(R u98 (R Z1745 u66 66) 98),(R (R Z2935 u59 59) u61 61),(R Z3999 u112 112)⟩,⟨(R u82 Z998 82),(R u55 Z1970 55),Z3505,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4098,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1074,Z2086,Z3596⟩,⟨(R Z378 u16 16),Z1277,(R (R Z2299 u47 47) u61 61),Z3841⟩,⟨(R Z588 u16 16),(R Z1494 u95 95),(R Z2670 u56 56),(R Z3949 u103 103)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),(R (R Z3092 u59 59) u64 64),(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z139,(R Z4115 u112 112),Z139,Z139⟩,(R u82 Z1119 82),Z2117,Z3651⟩,⟨(R u65 Z441 65),(R u82 Z1322 82),Z2341,Z3879⟩,⟨Z643,Z1534,(R (R Z2750 u119 119) u125 125),Z3967⟩,⟨(R u82 Z910 82),Z1886,Z3337,Z4042⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4133 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1178 u119 119),(R u98 Z2161 98),Z3735⟩,⟨Z517,(R Z1388 u95 95),Z2488,Z3912⟩,⟨Z664,(R u98 (R u65 Z1694 65) 98),(R u128 (R u120 Z2896 120) 128),Z3985⟩,⟨Z963,Z1929,Z3462,Z4059⟩⟩,⟨⟨⟨Z314,Z4153,Z314,Z314⟩,(R u120 Z1227 120),Z2228,Z3793⟩,⟨Z546,Z1423,(R u55 Z2595 55),(R Z3931 u112 112)⟩,⟨(R (R Z745 u16 16) u31 31),Z1754,(R (R Z2959 u123 123) u125 125),Z4007⟩,⟨(R u82 Z1009 82),Z2011,Z3546,(R (R Z4077 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4082,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1051,Z2029,Z3561⟩,⟨⟨Z328,(R Z4160 u124 124),Z328,Z328⟩,Z1256,Z2235,Z3813⟩,⟨Z554,(R (R Z1446 u96 96) u124 124),(R u55 Z2606 55),(R Z3938 u124 124)⟩,⟨(R u80 Z752 80),Z1782,Z2966,(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4103 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1087 18),Z2096,Z3617⟩,⟨Z406,Z1288,(R (R Z2323 u111 111) u125 125),Z3860⟩,⟨(R u80 Z610 80),Z1500,(R u55 Z2701 55),Z3954⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1828 98),(R (R Z3198 u61 61) u64 64),Z4031⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4121,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1135,(R u34 Z2131 34),Z3684⟩,⟨(R u65 Z450 65),(R u82 Z1331 82),Z2364,Z3898⟩,⟨Z650,(R (R Z1628 u31 31) u64 64),(R Z2776 u56 56),(R Z3972 u112 112)⟩,⟨Z922,(R Z1900 u103 103),Z3412,(R Z4048 u124 124)⟩⟩,⟨⟨⟨Z249,(R (R Z4140 u112 112) u126 126),Z249,Z249⟩,Z1184,(R (R Z2195 u47 47) u59 59),Z3756⟩,⟨Z524,Z1394,Z2538,Z3918⟩,⟨(R Z694 u16 16),(R u98 Z1730 98),(R u128 (R u120 Z2903 120) 128),Z3992⟩,⟨(R u18 Z971 18),(R u98 Z1942 98),Z3488,(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4086 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1059,Z2064,Z3578⟩,⟨⟨Z334,(R (R Z4167 u124 124) u126 126),Z334,Z334⟩,Z1264,Z2243,Z3823⟩,⟨Z558,(R (R Z1470 u31 31) u61 61),Z2636,Z3942⟩,⟨(R u80 Z808 80),Z1799,Z2977,Z4018⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4107 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1094 18),Z2103,Z3632⟩,⟨(R u1 Z415 1),(R u18 Z1302 18),Z2329,Z3866⟩,⟨Z622,Z1504,Z2732,(R Z3959 u124 124)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),Z3317,(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4125,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u55 Z1145 55),(R u98 Z2145 98),Z3706⟩,⟨(R Z484 u2 2),(R (R Z1363 u31 31) u59 59),(R (R Z2381 u112 112) u126 126),(R Z3903 u96 96)⟩,⟨Z654,Z1659,(R u63 (R u55 Z2817 55) 63),Z3978⟩,⟨Z950,(R u34 Z1911 34),Z3439,Z4052⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4144,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1199,Z2211,Z3762⟩,⟨Z531,Z1401,(R u34 (R u18 Z2560 18) 34),Z3923⟩,⟨(R u80 Z709 80),(R u98 Z1737 98),Z2922,Z3996⟩,⟨(R u18 Z984 18),(R u55 Z1961 55),Z3495,(R Z4069 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4093,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1069,Z2077,Z3593⟩,⟨(R Z349 u103 103),Z1271,(R (R Z2275 u112 112) u124 124),Z3835⟩,⟨Z565,Z1479,(R (R Z2645 u119 119) u123 123),(R Z3946 u96 96)⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),(R u34 Z1810 34),Z3001,(R Z4022 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4112 u103 103) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1109 82),Z2114,Z3639⟩,⟨(R u1 Z423 1),(R u18 Z1308 18),Z2333,Z3875⟩,⟨Z632,Z1515,(R (R Z2747 u119 119) u125 125),Z3964⟩,⟨(R u82 Z906 82),Z1861,Z3327,Z4039⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4130,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1161,(R u98 Z2157 98),Z3722⟩,⟨(R Z511 u66 66),Z1369,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3908⟩,⟨Z659,(R u34 (R u1 Z1669 1) 34),(R u63 (R u55 Z2824 55) 63),Z3982⟩,⟨Z960,(R u34 Z1922 34),Z3456,(R Z4056 u112 112)⟩⟩,⟨⟨⟨Z308,(R Z4150 u124 124),Z308,Z308⟩,(R u120 Z1215 120),(R (R Z2222 u111 111) u123 123),Z3769⟩,⟨Z543,Z1412,(R u98 (R u82 Z2586 82) 98),(R Z3928 u103 103)⟩,⟨Z722,Z1746,(R (R Z2938 u59 59) u61 61),(R Z4000 u112 112)⟩,⟨(R u82 Z999 82),(R u55 Z1974 55),Z3521,(R Z4073 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4099 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1075,Z2089,Z3613⟩,⟨Z386,Z1280,(R (R Z2300 u47 47) u61 61),Z3848⟩,⟨(R Z590 u16 16),(R (R Z1495 u95 95) u125 125),(R u120 Z2679 120),Z3950⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1814 34),(R (R Z3093 u59 59) u64 64),Z4026⟩⟩,⟨⟨⟨Z158,Z4116,Z158,Z158⟩,(R u82 Z1120 82),(R u34 Z2119 34),Z3661⟩,⟨(R u65 Z443 65),(R u82 Z1323 82),Z2343,Z3881⟩,⟨Z645,(R (R Z1550 u96 96) u126 126),(R (R Z2752 u119 119) u125 125),Z3968⟩,⟨(R u82 Z912 82),Z1887,Z3339,Z4043⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4135 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1179 u95 95) u119 119),Z2170,Z3737⟩,⟨Z518,(R (R Z1389 u95 95) u123 123),Z2511,Z3913⟩,⟨Z665,(R u98 (R u65 Z1695 65) 98),(R u120 Z2898 120),Z3986⟩,⟨Z964,(R u98 Z1932 98),Z3463,Z4060⟩⟩,⟨⟨⟨Z315,Z4155,Z315,Z315⟩,Z1235,Z2229,Z3794⟩,⟨Z547,Z1428,Z2598,Z3933⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1763,(R (R Z2960 u123 123) u125 125),Z4008⟩,⟨(R u82 Z1011 82),Z2013,Z3547,(R (R Z4078 u96 96) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4083,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1052,(R u120 Z2053 120),Z3572⟩,⟨⟨Z329,(R Z4161 u126 126),Z329,Z329⟩,Z1259,Z2239,Z3816⟩,⟨Z555,Z1447,Z2623,(R Z3939 u126 126)⟩,⟨(R (R Z776 u95 95) u111 111),Z1792,Z2968,(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4104 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1088 18),Z2097,Z3618⟩,⟨(R u1 Z408 1),(R u18 Z1290 18),(R (R Z2325 u111 111) u125 125),Z3861⟩,⟨Z615,Z1501,(R u55 Z2703 55),Z3955⟩,⟨(R u18 Z886 18),(R u98 Z1829 98),(R (R Z3199 u61 61) u64 64),(R Z4032 u124 124)⟩⟩,⟨⟨⟨Z194,(R Z4122 u124 124),Z194,Z194⟩,(R u55 Z1136 55),(R u34 Z2132 34),Z3697⟩,⟨(R u65 Z452 65),(R u82 Z1332 82),(R (R Z2376 u112 112) u126 126),Z3900⟩,⟨Z651,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u120 Z2782 120),Z3974⟩,⟨Z940,(R Z1901 u103 103),Z3417,(R Z4049 u126 126)⟩⟩,⟨⟨⟨Z251,Z4141,Z251,Z251⟩,Z1187,(R (R Z2196 u47 47) u59 59),Z3758⟩,⟨Z525,Z1395,Z2539,Z3919⟩,⟨(R Z695 u16 16),(R u98 Z1732 98),(R u128 (R u120 Z2905 120) 128),(R Z3993 u103 103)⟩,⟨(R u18 Z981 18),(R u98 Z1943 98),Z3489,(R Z4066 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4090,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1063,Z2065,Z3579⟩,⟨Z340,Z1265,Z2253,Z3824⟩,⟨Z559,(R (R Z1471 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3943⟩,⟨(R u80 Z814 80),(R u34 Z1800 34),Z2978,(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4108 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1095 18),Z2106,Z3633⟩,⟨(R u1 Z417 1),(R u18 Z1303 18),Z2330,Z3868⟩,⟨Z628,Z1510,Z2733,(R Z3960 u126 126)⟩,⟨(R u82 Z901 82),(R u98 Z1841 98),Z3318,Z4036⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4126,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u55 Z1148 55),(R u98 Z2148 98),Z3716⟩,⟨Z488,(R (R Z1364 u31 31) u59 59),Z2446,Z3904⟩,⟨Z656,(R u34 (R u1 Z1663 1) 34),(R u63 (R u55 Z2820 55) 63),(R Z3979 u124 124)⟩,⟨Z951,(R u34 Z1916 34),Z3445,(R Z4053 u103 103)⟩⟩,⟨⟨⟨Z300,Z4147,Z300,Z300⟩,(R Z1205 u56 56),(R (R Z2217 u111 111) u123 123),Z3763⟩,⟨Z539,Z1404,(R u34 (R u18 Z2561 18) 34),Z3924⟩,⟨(R u80 Z711 80),(R u98 Z1739 98),(R (R Z2933 u59 59) u61 61),Z3997⟩,⟨(R u18 Z985 18),(R u55 Z1964 55),Z3496,(R (R Z4070 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4094,Z88,Z88⟩,Z1070,Z2080,Z3594⟩,⟨Z353,Z1273,Z2276,Z3837⟩,⟨Z574,Z1481,(R (R Z2646 u119 119) u123 123),Z3947⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1811 34),(R (R Z3017 u124 124) u126 126),Z4023⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4113 u103 103) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1113 82),Z2115,Z3641⟩,⟨(R u1 Z424 1),(R u82 Z1316 82),Z2337,Z3876⟩,⟨Z633,Z1516,(R (R Z2748 u119 119) u125 125),Z3965⟩,⟨(R u82 Z907 82),Z1867,Z3328,Z4040⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4131 u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1167,(R u98 Z2158 98),Z3724⟩,⟨Z512,Z1370,(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z3909 u112 112)⟩,⟨Z660,(R u98 (R u65 Z1689 65) 98),(R u63 (R u55 Z2826 55) 63),Z3983⟩,⟨Z961,(R u34 Z1923 34),Z3458,Z4057⟩⟩,⟨⟨⟨Z309,(R Z4151 u126 126),Z309,Z309⟩,(R u120 Z1218 120),Z2223,Z3773⟩,⟨Z544,Z1413,(R u98 (R u82 Z2587 82) 98),Z3929⟩,⟨Z724,Z1751,Z2946,Z4005⟩,⟨(R u82 Z1000 82),(R u55 Z1977 55),Z3524,(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4100 u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1077 18),Z2091,Z3614⟩,⟨(R u80 Z387 80),Z1282,(R (R Z2302 u47 47) u61 61),Z3854⟩,⟨(R u80 Z604 80),(R (R Z1496 u95 95) u125 125),(R u120 Z2680 120),Z3951⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1815 34),(R (R Z3094 u59 59) u64 64),Z4027⟩⟩,⟨⟨⟨Z173,Z4117,Z173,Z173⟩,Z1126,(R u34 Z2122 34),Z3670⟩,⟨(R u65 Z446 65),(R u82 Z1325 82),Z2345,Z3895⟩,⟨Z646,(R (R Z1552 u96 96) u126 126),Z2753,(R Z3969 u103 103)⟩,⟨(R u82 Z914 82),Z1888,Z3341,Z4044⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4136 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1180 u95 95) u119 119),Z2174,Z3739⟩,⟨Z519,(R (R Z1390 u95 95) u123 123),Z2513,Z3915⟩,⟨Z666,(R u34 Z1719 34),(R u128 (R u120 Z2899 120) 128),(R Z3987 u96 96)⟩,⟨Z966,(R u98 Z1936 98),Z3464,Z4062⟩⟩,⟨⟨⟨Z317,(R Z4156 u124 124),Z317,Z317⟩,Z1242,Z2230,Z3795⟩,⟨Z548,(R (R Z1442 u96 96) u124 124),(R u55 Z2600 55),Z3934⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1769,(R (R Z2961 u123 123) u125 125),Z4011⟩,⟨Z1021,Z2016,Z3553,(R Z4079 u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
