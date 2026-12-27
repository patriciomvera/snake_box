import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (lf 155655) (lf 12416639155) (lf 9298226494919463764140) (lf 13087752250)) (node (lf 46731190542357) (lf 1679555) (lf 1958111) (lf 16108003440)) (node (lf 1400995) (lf 132505178595533) (lf 3408225) (lf 1400995)) (node (lf 1360112928808026126) (lf 995415378645057692) (lf 100066027552796) (lf 1360112928808026126))) (node (node (lf 1122313) (lf 103916399648939) (lf 1085498367919390896) (lf 12885737536)) (node (lf 32437673631771) (lf 13490512009) (lf 3440927) (lf 16241328242)) (node (lf 56628003282983) (lf 5973385299) (lf 3539313) (lf 56628003282983)) (node (lf 62126769446953) (lf 1089996469384528034) (lf 102265185058846) (lf 62126769446953))) (node (node (lf 7453250302387237781643) (lf 106115557187765) (lf 68727597867061) (lf 983107)) (node (lf 8043618172539944263818) (lf 8043708269824413548682) (lf 3162419) (lf 8043618172539944263818)) (node (lf 1400875) (lf 1777753) (lf 10939924496) (lf 1400875)) (node (lf 132504104607913) (lf 66528037642313) (lf 12483584058) (lf 132504104607913))) (node (node (lf 113811198828687) (lf 9298023808193998979228) (lf 8121032761) (lf 128657491050586)) (node (lf 10671595673) (lf 131405666967755) (lf 3178821) (lf 10671595673)) (node (lf 4094042157) (lf 1810525) (lf 86871619387416) (lf 4094042157)) (node (lf 8929061900174174208146) (lf 1071986469458493610) (lf 13087653934) (lf 8929061900174174208146)))) (node (node (node (lf 1335431) (lf 35737953542169) (lf 16175194287) (lf 15369453626)) (node (lf 1499289) (lf 1745101) (lf 3350935) (lf 16912449637)) (node (lf 10773348927599370633250) (lf 132505178595473) (lf 3539297) (lf 10773348927599370633250)) (node (lf 1071953480082866342) (lf 14967070927) (lf 113260167282716) (lf 1071953480082866342))) (node (node (lf 900812294652502150) (lf 103366643761306) (lf 7852679251) (lf 138551351017536)) (node (lf 87421711769739) (lf 15638012041) (lf 3178789) (lf 87421711769739)) (node (lf 783718705347707014) (lf 14564368595) (lf 3449251) (lf 783718705347707014)) (node (lf 97318524526737) (lf 1876195) (lf 113260301500446) (lf 97318524526737))) (node (node (lf 112711552966797) (lf 139100906021045) (lf 1135041812513980596) (lf 13825253454)) (node (lf 12684861595) (lf 7315628109) (lf 3391803) (lf 12684861595)) (node (lf 129204361732267) (lf 119311240331416) (lf 105562780467216) (lf 129204361732267)) (node (lf 8855301943827497320616) (lf 1925227) (lf 14631067738) (lf 8855301943827497320616))) (node (node (lf 3422773267) (lf 175926222979120) (lf 1711436585663037532) (lf 138553095848026)) (node (lf 12953313425) (lf 8781650092566125297806) (lf 3162443) (lf 12953313425)) (node (lf 11611234445) (lf 53332555816989) (lf 13087473688) (lf 11611234445)) (node (lf 3825639445) (lf 68727060930667) (lf 131953073193006) (lf 3825639445)))) (node (node (node (lf 1597579) (lf 106115288719529) (lf 1080995317913600174) (lf 12483231802)) (node (lf 1499295) (lf 1630279) (lf 3383707) (lf 16241279078)) (node (lf 1417385) (lf 941365585509941392) (lf 3539307) (lf 1417385)) (node (lf 1450033) (lf 14966972575) (lf 10469818396) (lf 1450033))) (node (node (lf 11476770955) (lf 35738222026797) (lf 134706483716275) (lf 14631329882)) (node (lf 120409073885339) (lf 58829979639883) (lf 3309861) (lf 120409073885339)) (node (lf 11879653543) (lf 16443449557) (lf 3391869) (lf 11879653543)) (node (lf 132503030849705) (lf 7047274595) (lf 15369224222) (lf 132503030849705))) (node (node (lf 43432789811215) (lf 106115557138589) (lf 991335) (lf 131955220676686)) (node (lf 8117414155484147122316) (lf 14832771277) (lf 3350935) (lf 8117414155484147122316)) (node (lf 129205167055019) (lf 1558296054712582170) (lf 9664462864) (lf 129205167055019)) (node (lf 102816619602099) (lf 1630362445917274154) (lf 15704809578) (lf 102816619602099))) (node (node (lf 1269907) (lf 614467) (lf 14020088509751603462204) (lf 15704342624)) (node (lf 12953264273) (lf 53331750412361) (lf 3162451) (lf 12953264273)) (node (lf 12684992653) (lf 68725987057693) (lf 15369175064) (lf 12684992653)) (node (lf 16443154611) (lf 132507057873101) (lf 13087719478) (lf 16443154611)))) (node (node (node (lf 1171591) (lf 1414163272303001642) (lf 1657386792527724592) (lf 113262583201856)) (node (lf 1261056277933662228) (lf 5973352521) (lf 3391773) (lf 15704457322)) (node (lf 1876141) (lf 133605361361107) (lf 3375473) (lf 1876141)) (node (lf 62126769446959) (lf 193520556769360) (lf 10469965852) (lf 62126769446959))) (node (node (lf 13624270987) (lf 68723570860077) (lf 134156727763122) (lf 1597542)) (node (lf 120409073868939) (lf 129207314800843) (lf 3359023) (lf 120409073868939)) (node (lf 15637815465) (lf 1827033) (lf 3539325) (lf 15637815465)) (node (lf 106114751766673) (lf 6912794663) (lf 10604183582) (lf 106114751766673))) (node (node (lf 96216999387275) (lf 139101174472861) (lf 8121131113) (lf 14630518874)) (node (lf 19193389070) (lf 1695823) (lf 3473729) (lf 19193389070)) (node (lf 8633859947400709554314) (lf 999920078253867210) (lf 131951059927056) (lf 8633859947400709554314)) (node (lf 102816619585683) (lf 131407411962059) (lf 1335416) (lf 102816619585683))) (node (node (lf 14161240211) (lf 1728707) (lf 139104597410012) (lf 16912449632)) (node (lf 319523) (lf 62128917192781) (lf 3490139) (lf 319523)) (node (lf 26941189349391) (lf 139103053766813) (lf 10201530392) (lf 26941189349391)) (node (lf 16443154581) (lf 139104396091597) (lf 12214648886) (lf 16443154581))))) (node (node (node (node (lf 9518817198302440800262) (lf 12282388647) (lf 9298240007367613317292) (lf 113262180548666)) (node (lf 10182981059645284720658) (lf 1745091) (lf 1949918) (lf 16242221170)) (node (lf 1466531) (lf 114912858316945) (lf 3473761) (lf 1466531)) (node (lf 97318524510375) (lf 1135028616763703452) (lf 102265050841116) (lf 97318524510375))) (node (node (lf 13745036271623) (lf 103916399583387) (lf 1085498367650955440) (lf 128655746220096)) (node (lf 50029859676187) (lf 14564335817) (lf 3473695) (lf 16912449656)) (node (lf 88859811120682653817520134) (lf 7852433491) (lf 3309941) (lf 88859811120682653817520134)) (node (lf 62125695639569) (lf 827491) (lf 105563719991326) (lf 62125695639569))) (node (node (lf 86321394720907) (lf 106115557187757) (lf 112434528969722038816768052) (lf 1597560)) (node (lf 8043618172539877081226) (lf 8634004080183119200394) (lf 3326259) (lf 8043618172539877081226)) (node (lf 58827831894059) (lf 53332287332377) (lf 95667175669776) (lf 58827831894059)) (node (lf 132503030800529) (lf 132506789159081) (lf 12886237248) (lf 132503030800529))) (node (node (lf 7600770206283894702214) (lf 1581121) (lf 8120901689) (lf 131956025983066)) (node (lf 10671595665) (lf 131405532717255) (lf 3227973) (lf 10671595665)) (node (lf 3288702989) (lf 53332555817045) (lf 10939990040) (lf 3288702989)) (node (lf 3825639475) (lf 1062978719843958954) (lf 113261375242286) (lf 3825639475)))) (node (node (node (lf 1597575) (lf 66524816023577) (lf 16040943823) (lf 12483084346)) (node (lf 12282224787) (lf 1876173) (lf 3482023) (lf 16913309820)) (node (lf 1384611) (lf 132505178579089) (lf 3359083) (lf 1384611)) (node (lf 1071953480082866318) (lf 14967070879) (lf 119857237147676) (lf 1071953480082866318))) (node (node (lf 1138699) (lf 102816283967642) (lf 64329148424243) (lf 13825065027)) (node (lf 102814874558611) (lf 8560262142083443769480) (lf 3195173) (lf 102814874558611)) (node (lf 819747502366670982) (lf 14832804051) (lf 3187075) (lf 819747502366670982)) (node (lf 132503030849709) (lf 1908965) (lf 119857371365406) (lf 132503030849709))) (node (node (lf 918828891648401546) (lf 103916399599773) (lf 1103514964915290292) (lf 15369617486)) (node (lf 14832345243) (lf 14027432139) (lf 3506491) (lf 14832345243)) (node (lf 102815948431499) (lf 1794139) (lf 13087408144) (lf 102815948431499)) (node (lf 8855234388183685070992) (lf 59930564976683) (lf 1335392) (lf 8855234388183685070992))) (node (node (lf 5570453523) (lf 106115557171377) (lf 1711436585663037500) (lf 827488)) (node (lf 10537345169) (lf 8781650092566125265038) (lf 3359055) (lf 10537345169)) (node (lf 15906218155) (lf 68725718605853) (lf 113259898847256) (lf 15906218155)) (node (lf 7852204085) (lf 110016382146554406048989228) (lf 11677925422) (lf 7852204085)))) (node (node (node (lf 1335443) (lf 106115288719513) (lf 1974385) (lf 138550948364346)) (node (lf 1499271) (lf 13893181639) (lf 3277077) (lf 983142)) (node (lf 1482921) (lf 1728595) (lf 3244397) (lf 1482921)) (node (lf 35737416622125) (lf 1585320401323098192) (lf 128653330300956) (lf 35737416622125))) (node (node (lf 13624254603) (lf 35738222026781) (lf 134706483585203) (lf 1597536)) (node (lf 102815008776331) (lf 99739700883462732043010058) (lf 3326245) (lf 102815008776331)) (node (lf 12416524455) (lf 16443482325) (lf 3416479) (lf 12416524455)) (node (lf 106114751783057) (lf 7047274567) (lf 10604036126) (lf 106114751783057))) (node (node (lf 43433863553039) (lf 139101174472885) (lf 991287) (lf 133054732320846)) (node (lf 1302559) (lf 15906611405) (lf 3375425) (lf 1302559)) (node (lf 129204361715851) (lf 1558295504352788506) (lf 15369109520) (lf 129204361715851)) (node (lf 100617462112403) (lf 1630361895557480490) (lf 16107462768) (lf 100617462112403))) (node (node (lf 1466515) (lf 680003) (lf 139104664527069) (lf 16107044960)) (node (lf 86871888822416) (lf 62128917192783) (lf 3359067) (lf 86871888822416)) (node (lf 15906349229) (lf 139103053766869) (lf 10201382936) (lf 15906349229)) (node (lf 12685090997) (lf 132507057873069) (lf 113261912113206) (lf 12685090997)))) (node (node (node (lf 11208351879) (lf 1414163272303001626) (lf 1657386792259289136) (lf 119859653066816)) (node (lf 1261056277933662216) (lf 7047159881) (lf 3522845) (lf 138554169589866)) (node (lf 1876149) (lf 16309248211) (lf 3457393) (lf 1876149)) (node (lf 62125695688721) (lf 1585320401323098192) (lf 138548935098396) (lf 62125695688721))) (node (node (lf 11476885643) (lf 68723570860061) (lf 133605831098546) (lf 15705071722)) (node (lf 6862900449933387776138) (lf 120410416439435) (lf 3457327) (lf 6862900449933387776138)) (node (lf 12416524425) (lf 1827027) (lf 3383707) (lf 12416524425)) (node (lf 132504104607917) (lf 66528037642343) (lf 138549069316126) (lf 132504104607917))) (node (node (lf 113809185431691) (lf 139100905906333) (lf 8121131097) (lf 14630559834)) (node (lf 14966579355) (lf 1504246261309063182) (lf 3506497) (lf 14966579355)) (node (lf 8633913990596238000266) (lf 999920078253867162) (lf 9664659472) (lf 8633913990596238000266)) (node (lf 133603213631667) (lf 131407411962027) (lf 16912449571) (lf 133603213631667))) (node (node (lf 14161436819) (lf 1859779) (lf 139104597409980) (lf 835685)) (node (lf 352291) (lf 62127843418129) (lf 3539291) (lf 352291)) (node (lf 1360113478899417126) (lf 139103053717661) (lf 138548666662936) (lf 1360113478899417126)) (node (lf 9002857885867424759956) (lf 139104396091565) (lf 131953610063926) (lf 9002857885867424759956))))) (node (node (node (node (lf 1138823) (lf 101167352135846) (lf 16175194347) (lf 119859250413626)) (node (lf 954862087250813074) (lf 1679561) (lf 3162371) (lf 983141)) (node (lf 1859747) (lf 132505178595529) (lf 3490145) (lf 1859747)) (node (lf 131403384971431) (lf 1135028616763637916) (lf 105563585773596) (lf 131403384971431))) (node (node (lf 40133852274697) (lf 103366643826858) (lf 1085497268139327664) (lf 131954281152576)) (node (lf 50031738724379) (lf 15638077641) (lf 3490079) (lf 50031738724379)) (node (lf 100617059377319) (lf 7852466261) (lf 3342709) (lf 100617059377319)) (node (lf 62126769446929) (lf 893029) (lf 10603749406) (lf 62126769446929))) (node (node (lf 95118293049483) (lf 106115557187741) (lf 139104664576213) (lf 119860592590926)) (node (lf 10478164998020038606868) (lf 1679437) (lf 3211577) (lf 10478164998020038606868)) (node (lf 90068884478223274941366282) (lf 53332287234073) (lf 100065222246416) (lf 90068884478223274941366282)) (node (lf 132504104607889) (lf 131957033566376) (lf 1597603) (lf 132504104607889))) (node (node (lf 7674638247921714299016) (lf 175926223011896) (lf 66527500640313) (lf 133055537627226)) (node (lf 12953313437) (lf 8191291231262545068174) (lf 3293509) (lf 12953313437)) (node (lf 11879686315) (lf 53332555817037) (lf 102264782405656) (lf 11879686315)) (node (lf 4094074931) (lf 1071985919098699946) (lf 15369355310) (lf 4094074931)))) (node (node (node (lf 1204363) (lf 94300641405253634983526424) (lf 16040943791) (lf 128655343566906)) (node (lf 1499283) (lf 1876181) (lf 3514795) (lf 15704342630)) (node (lf 1417379) (lf 132505178546321) (lf 3391851) (lf 1417379)) (node (lf 1071953480082833550) (lf 1827023) (lf 10469769244) (lf 1071953480082833550))) (node (node (lf 1812062219) (lf 1548349) (lf 7718199347) (lf 13826023502)) (node (lf 102814874558603) (lf 1663051) (lf 3227941) (lf 102814874558603)) (node (lf 3288670247) (lf 16443416787) (lf 3219847) (lf 3288670247)) (node (lf 106114751783081) (lf 1941733) (lf 10603986974) (lf 106114751783081))) (node (node (lf 1171471) (lf 139100906021037) (lf 1135041811574325428) (lf 13825261646)) (node (lf 14832345237) (lf 14832738507) (lf 3522875) (lf 14832345237)) (node (lf 129205167038635) (lf 1558296054712647754) (lf 113259361976336) (lf 129205167038635)) (node (lf 1466419) (lf 1630362445917470794) (lf 835619) (lf 1466419))) (node (node (lf 1220755) (lf 106115490054320) (lf 1711436585662906428) (lf 1876064)) (node (lf 12953297049) (lf 1712209) (lf 3457359) (lf 12953297049)) (node (lf 12685025453) (lf 68725987057749) (lf 119856968712216) (lf 12685025453)) (node (lf 7852236853) (lf 110016824868412175078228012) (lf 102266795671606) (lf 7852236853)))) (node (node (node (lf 1597587) (lf 864792845361676440) (lf 1657386792527921232) (lf 12885450816)) (node (lf 1253401) (lf 927851487757353094) (lf 3424537) (lf 16912449638)) (node (lf 1876137) (lf 12470512450370236071954) (lf 3309933) (lf 1876137)) (node (lf 35737416622121) (lf 193520556802136) (lf 131951865233436) (lf 35737416622121))) (node (node (lf 10403045515) (lf 68723839311931) (lf 134156727894226) (lf 1876163)) (node (lf 120407194820747) (lf 113813212455051) (lf 3211559) (lf 120407194820747)) (node (lf 15637749927) (lf 16443416725) (lf 3473789) (lf 15637749927)) (node (lf 132504104607919) (lf 7047274535) (lf 128653464518686) (lf 132504104607919))) (node (node (lf 25840603750407) (lf 106115557073053) (lf 942183) (lf 13825409102)) (node (lf 19193389082) (lf 15906480269) (lf 3408193) (lf 19193389082)) (node (lf 129205167022219) (lf 122610379350171) (lf 9664512016) (lf 129205167022219)) (node (lf 133602945179827) (lf 131407546245347) (lf 16241680498) (lf 133602945179827))) (node (node (lf 1728659) (lf 1630403) (lf 139104664527037) (lf 16241279072)) (node (lf 105563720745112) (lf 53331750412305) (lf 3391835) (lf 105563720745112)) (node (lf 15906218125) (lf 121510733455517) (lf 128653061865496) (lf 15906218125)) (node (lf 16443187381) (lf 139104127639757) (lf 119858981978166) (lf 16443187381)))) (node (node (node (lf 1368199) (lf 1414163272302936090) (lf 1085498367919587536) (lf 12885688384)) (node (lf 1253525) (lf 14027399367) (lf 3359007) (lf 16107110512)) (node (lf 1026919682631073954) (lf 16309182611) (lf 3482023) (lf 1026919682631073954)) (node (lf 62126769446957) (lf 1859683) (lf 10940039198) (lf 62126769446957))) (node (node (lf 13624369291) (lf 68723839311901) (lf 2007157) (lf 16107724912)) (node (lf 8043492070650799079562) (lf 129206509461643) (lf 3506479) (lf 8043492070650799079562)) (node (lf 15637881001) (lf 1728711) (lf 83572547584016) (lf 15637881001)) (node (lf 132503030833297) (lf 62129454243913) (lf 11678277678) (lf 132503030833297))) (node (node (lf 113811198713999) (lf 9298023808194401697964) (lf 8121131065) (lf 15369715802)) (node (lf 1826975) (lf 1504246261309030414) (lf 3522881) (lf 1826975)) (node (lf 1417261) (lf 999920078253801626) (lf 138548129792016) (lf 1417261)) (node (lf 133602945163411) (lf 1071986469458690250) (lf 16912769148) (lf 133602945163411))) (node (node (lf 1220629) (lf 11953940565911115726914) (lf 139104597278908) (lf 1876070)) (node (lf 417827) (lf 62128917192777) (lf 3318163) (lf 417827)) (node (lf 1360113478899417102) (lf 139103053652125) (lf 86871887822876) (lf 1360113478899417102)) (node (lf 1499191) (lf 139104127393965) (lf 12214796342) (lf 1499191))))) (node (node (node (node (lf 1204359) (lf 1515577) (lf 16175194319) (lf 12483035194)) (node (lf 12282175635) (lf 1745097) (lf 3326211) (lf 1876088)) (node (lf 434221) (lf 114912858284177) (lf 3514795) (lf 434221)) (node (lf 792729753094504590) (lf 1827035) (lf 13087506460) (lf 792729753094504590))) (node (node (lf 110512261177481) (lf 103366643826842) (lf 1990771) (lf 12885884992)) (node (lf 50031738740763) (lf 15638143177) (lf 3522847) (lf 50031738740763)) (node (lf 100617059360903) (lf 5973385237) (lf 3252619) (lf 100617059360903)) (node (lf 106114751783085) (lf 958565) (lf 13087522846) (lf 106114751783085))) (node (node (lf 95118293082253) (lf 139101174472891) (lf 139104664576181) (lf 13825212494)) (node (lf 10478164998020038606860) (lf 7315529805) (lf 3359035) (lf 10478164998020038606860)) (node (lf 102816082665643) (lf 66526963769369) (lf 102264245534736) (lf 102816082665643)) (node (lf 7084346957107568115856) (lf 128108407095464) (lf 13825761358) (lf 7084346957107568115856))) (node (node (lf 5570207763) (lf 175926223011888) (lf 2072701) (lf 14630715482)) (node (lf 10671562897) (lf 8781587041621250719886) (lf 3342661) (lf 10671562897)) (node (lf 12684992683) (lf 68725987057755) (lf 105563317338136) (lf 12684992683)) (node (lf 7852171315) (lf 1941613) (lf 11677777966) (lf 7852171315)))) (node (node (node (lf 1335435) (lf 106115288719541) (lf 16040714415) (lf 131953878499386)) (node (lf 12282224775) (lf 1026937276964864194) (lf 3547567) (lf 16107044966)) (node (lf 1482915) (lf 1080978823360118984) (lf 3457387) (lf 1482915)) (node (lf 1071952929991475342) (lf 1826975) (lf 15369207836) (lf 1071952929991475342))) (node (node (lf 10403029131) (lf 35738222026805) (lf 134706483716307) (lf 14630469699)) (node (lf 120407060603019) (lf 58829979623499) (lf 3260709) (lf 120407060603019)) (node (lf 3825606697) (lf 14832836821) (lf 3375485) (lf 3825606697)) (node (lf 97318524493969) (lf 2007269) (lf 10604027934) (lf 97318524493969))) (node (node (lf 25840603766799) (lf 139100906021021) (lf 991347) (lf 128656685744206)) (node (lf 14832607389) (lf 15906480331) (lf 3244349) (lf 14832607389)) (node (lf 102816082649227) (lf 1558296054712647706) (lf 119856431841296) (lf 102816082649227)) (node (lf 92487031301390908245950482) (lf 1630362445917470762) (lf 1335398) (lf 92487031301390908245950482))) (node (node (lf 12013707411) (lf 581699) (lf 1711436585126035516) (lf 835680)) (node (lf 12953297041) (lf 53331750412365) (lf 3490127) (lf 12953297041)) (node (lf 15906250925) (lf 68725987057741) (lf 10201333784) (lf 15906250925)) (node (lf 12685058227) (lf 139104396091627) (lf 105565330604086) (lf 12685058227)))) (node (node (node (lf 873787397950750854) (lf 1531963) (lf 1657386792527921200) (lf 13087801408)) (node (lf 48932092846101) (lf 1646665) (lf 3522841) (lf 131957099724906)) (node (lf 1482925) (lf 16309199059) (lf 3285391) (lf 1482925)) (node (lf 35737416622097) (lf 193520556802128) (lf 133051376877596) (lf 35737416622097))) (node (node (lf 11476787339) (lf 68723570860085) (lf 134156727894194) (lf 835651)) (node (lf 120409073868947) (lf 129206375243915) (lf 3244331) (lf 120409073868947)) (node (lf 12416589993) (lf 1777875) (lf 3506557) (lf 12416589993)) (node (lf 132503030849681) (lf 6913024039) (lf 131951999451166) (lf 132503030849681))) (node (node (lf 43433863667727) (lf 139101174472877) (lf 843831) (lf 138552290541646)) (node (lf 157232243359758) (lf 8707854109071898132620) (lf 3440961) (lf 157232243359758)) (node (lf 6862972516324592599178) (lf 121510733439131) (lf 128652524994576) (lf 6862972516324592599178)) (node (lf 133603213615283) (lf 130307900334251) (lf 983075) (lf 133603213615283))) (node (node (lf 12013756563) (lf 1663171) (lf 139104664395965) (lf 983136)) (node (lf 105563720712336) (lf 62127843434513) (lf 3473755) (lf 105563720712336)) (node (lf 1433647) (lf 139103053766861) (lf 131951596797976) (lf 1433647)) (node (lf 16443220149) (lf 139104127639725) (lf 12214599734) (lf 16443220149)))) (node (node (node (lf 1630343) (lf 1414162721943142426) (lf 1085498367919587504) (lf 12885729344)) (node (lf 1269787) (lf 15638012103) (lf 3408159) (lf 138554572243056)) (node (lf 1368103) (lf 133605361344659) (lf 3506545) (lf 1368103)) (node (lf 62125695672337) (lf 1053967672365564066) (lf 100066161770526) (lf 62125695672337))) (node (node (lf 13624500363) (lf 95509714830349899516968988) (lf 68727597867123) (lf 16241942642)) (node (lf 8043618172539944263826) (lf 129207314768011) (lf 3522863) (lf 8043618172539944263826)) (node (lf 8560118009301034123400) (lf 122060287918278) (lf 86871082516496) (lf 8560118009301034123400)) (node (lf 106114751733905) (lf 62129454243881) (lf 12215148598) (lf 106114751733905))) (node (node (lf 113811198697611) (lf 9298010295745849426076) (lf 8121032793) (lf 14630568026)) (node (lf 14966579343) (lf 1504245711217672206) (lf 3547567) (lf 14966579343)) (node (lf 3288703019) (lf 999919527894007962) (lf 85772107743256) (lf 3288703019)) (node (lf 6863008549520194945170) (lf 1071986469458690218) (lf 105564793733166) (lf 6863008549520194945170))) (node (node (lf 15944596496403) (lf 1646787) (lf 139104060407996) (lf 15705350250)) (node (lf 1368227) (lf 62128917192721) (lf 3375457) (lf 1368227)) (node (lf 1360113478899384334) (lf 1135028616763703500) (lf 10940022812) (lf 1360113478899384334)) (node (lf 101717107957927) (lf 8855504637150434525356) (lf 138550679928886) (lf 101717107957927))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x177a352c31b067d 0x15222efc19b034a 0x150e2ef85430332 0x1a742efc4510d1d) (w 0x17f622b85fc8d4f 0x134c354c53b0939 0x1ab61a385728d57 0x99a357c53b09a5)) (q (w 0xd1c2bb46b18d56 0x3522bbc69d0ce6 0x16e430886b3814e 0x11442b946b58cce) (w 0x19bc22886768d6f 0x1aee03882268d73 0x19ba35ec48f09b9 0x136a356c6930d5a))) (q (q (w 0x1afe2528269091a 0x13fa360c53b0971 0x1b1606c86c38d52 0x11442fe46c78732) (w 0x1b26228869c8bfb 0x17e2365c4510b71 0x17e62fe869308a6 0x131a2fec6c30731)) (q (w 0x1b3627f84c78a76 0x1b3e34782ff0aa9 0x42427284fd0961 0x17f406a46d184fa) (w 0x1b56228866e8da7 0xd6225cc6af0971 0x9ec1ee46af8572 0x114434646d784ee)))) (q (q (q (w 0x14ec28c46d98d32 0xc0c183828e8db7 0x1b7624784a68607 0xfb427185270a25) (w 0x50411443ed84fa 0x1b7e36085188a27 0x1652370c19904d1 0x128a371c66306d2)) (q (w 0x1842372c4bb0a3a 0xe62373c60b08a2 0x114431046e985fe 0x35a376c6270dd7) (w 0x50c0be46ef814e 0xe64232841a8de3 0x134c27f851904d2 0x1bce228865e88cb))) (q (q (w 0x73c254852b0981 0x7d422644a98212 0x110411b846a8983 0x62c01c83e08883) (w 0x1bd60a481ab07e6 0x134a37bc6e501ad 0x99410c86f9898e 0xfbc20e46fb846a)) (q (w 0x122c25d817e8dfb 0x1c0606c84a30dff 0x1c0e13386ab01b1 0x1c16248849d01b1) (w 0x1402383c6c5072d 0xe5c384c5310a66 0x1c3628385048e17 0x1c461cb870f89b6))))) (q (q (q (q (w 0x1474276471384ce 0x12f428384ee89db 0x13be0bf82dd097b 0x135238ac6c3072d) (w 0x99a38bc5310a66 0x1c66282848d09b6 0x13fc279c53b09e5 0x1c7624684ca8e37)) (q (w 0x127c264c5330991 0x1c7638e84f88e3f 0x172631885c9002d 0x170e30b85c3002d) (w 0x172e2e58633002d 0x170630085c1002d 0x4242498517095d 0x122c25d40838106))) (q (q (w 0x12be37f84d88927 0x2fe060800d017d 0x30600880150175 0x12ee13b827906b1) (w 0x11e228bc1cd0435 0x127230bc3ad075e 0x123c290449d8db6 0x17ca26ec4dd0836)) (q (w 0x5a318c65508a6 0x12fa2dfc5f10b7e 0xddc14744bf891e 0x17c6299853086ef) (w 0x12aa246c48d0949 0x129608484c50a5a 0x13161d683af08f5 0x177634585dd0239)))) (q (q (q (w 0x18ce2cf84530b71 0x122608484890965 0x90c13681650449 0x89c01d82248967) (w 0x1b6e0a881888d17 0x124624884eb05b9 0x13fa37fc15107c1 0x114c31344918922)) (q (w 0x114c33b45ef8bde 0x103c24145f78bee 0x1c8e0da826c8e43 0x13fc275c53b09d5) (w 0x1c9e29984f48e4b 0xb74394c4ed0945 0x1cb615d83588e57 0x1cbe11a82330b35))) (q (q (w 0x1cc630582330b21 0x83235fc6bf01b1 0x5a106c685094a 0x5a252c5bd0bc2) (w 0x10d22dec62d0b8e 0x4a22e3c3a9075e 0xa941e3412981fe 0x16422f0c421083e)) (q (w 0x1cce30585b30142 0x1cd612081d10449 0x196239bc48b0a35 0x16362c6867906d6) (w 0x1ce60b3817307c1 0x872285c53b0a15 0x71a29dc23b0286 0x1c5c13241c7826e)))))) (q (q (q (q (q (w 0x10061d684008e77 0x99a242c52b0909 0xe6a25cc17d0972 0x10f4235439b868e) (w 0x1cfe37c82668e7b 0x8723a0c22d04c9 0x50c2f546f98df2 0xc1414747438c22)) (q (w 0x123e24784cc8e8b 0xe82266c3e708dd 0x14ba1d0c1050752 0xf41f24747898e) (w 0xa9418847498076 0xf923a5c41f0842 0xf7a01cc0370072 0x122c26c474d87de))) (q (q (w 0x11e2245c2690a36 0xdcc1bb474f87de 0xdde027855086e7 0x2dc1ad47518b5a) (w 0x59c0b6818a8ea7 0x1d5e0a183d08eab 0x9b2286c5330a19 0xf9c23f47598422)) (q (w 0x1b7e36f817c8eb7 0xd7a3aec33308fd 0x13c23afc27704f2 0x13a2278c4e10a56) (w 0x9f415984e10a56 0x17a40cb85588567 0x14ae0bb819909d3 0x11ba274c54309d1)))) (q (q (q (w 0xc6c1af45e987d2 0x1d8e1f484188ec3 0x186030840f05d1 0x10742108139078d) (w 0x1d9e08882148ecb 0x5a3b4c153031d 0x13822b1c5690ac6 0x8c13e8003090a)) (q (w 0x26c040807f004a 0x10341cf40238132 0x11dc0fb844c804b 0x206085801680ff) (w 0x8a2085c1db0455 0x65c2f144778486 0x121627484070a9a 0xa3a1cfc3a9073d))) (q (q (w 0xe52013c115004e 0xa241c244e18e32 0x141c28f43838706 0x13a61998434870b) (w 0xe5218cc31906b6 0x178e06a85698d86 0x127a361c1db0875 0x1c7c06b47198a66)) (q (w 0x1db638f821c8ed7 0xd6c1ac803d0585 0x1dbe0e0841e8587 0x13d21e6c3e90799) (w 0xd4435984f58e32 0x28c1a84719814e 0x147427b47718562 0xf4c1a684f78a1e))))) (q (q (q (q (w 0x7dc112450f8562 0x17f406b477383e2 0x1dde02882f50eeb 0xba23bcc0a101a9) (w 0xe523bdc03d006a 0x1dfe1a7877d8e36 0x10da1c2c3850a09 0xbf420a450583b6)) (q (w 0x5540854781877a 0x17ac22885e68f07 0x1e161a383948bcf 0x14cc3c3c5010729) (w 0x139c13e45318a62 0x1e2604f80d489cf 0x8d4132871708dd 0x1e3617683968f17))) (q (q (w 0x86a00fc01f067d 0xa5419f478f8476 0xbcc1cb4791803e 0x1e5617984188f27) (w 0x1e5e102801d0251 0xd3c3ccc71b072d 0x1c2c237479b814e 0x147428183988e17)) (q (w 0x81228dc4150a36 0x138c13e451d8422 0x1e76035834e89c7 0x87a3cfc40b0905) (w 0x29c1a847a1814e 0xcfc04483488f47 0x1396272827c8f4b 0x10d421d81f10899)))) (q (q (q (w 0x1ea610582648f4f 0x3623d5c4050905 0xe5a253c4df094e 0xbd402882db0e4a) (w 0x1eb61c384828e4b 0xe6213ec4f104f9 0x141c27c44918922 0x13e61b0839689e3)) (q (w 0x1d92283c2ad0e31 0x1b3410d47af880a 0x1d1e3a3846c8d9b 0x8123d8c05101ad) (w 0x1cac06b47b3803a 0x9ec1d0472b80a2 0xe7e082839e8743 0x112a0f0c10303c1))) (q (q (w 0x4040ab444b875e 0x56e080815a82af 0xb020acc10102b1 0x3fc09542c184ee) (w 0xa5613a82948257 0x77a224c3af0891 0xebc26041df8206 0x11361d7844c8983)) (q (w 0xf121ffc3ad07fd 0xeb420143c58756 0xf1e1d583c68807 0x1823b0c3870ec1) (w 0x41401240618722 0x1fe199807e804b 0x110a0a2c0fb0289 0x3f40e74391874e))))))) (q (q (q (q (q (q (w 0xfae1d283ea839f 0x48a18ac2730629 0xe2439640f981f2 0x110e13184848247) (w 0x1bd2242c3890d5d 0x3f425446af8812 0x8362eb820c8953 0x422001c4870005)) (q (w 0x12b408444878956 0x42625881088957 0x125224cc5330931 0x137c24b44958a52) (w 0x126e26f849a892f 0x12aa243c52d090d 0x149c27144ab8a4e 0x12c627e84e4895b))) (q (q (w 0xa261c4d10985 0x3fc00b400389a2 0x43e087801681ff 0x5a082c105002d) (w 0x40c00b41018202 0x43608680168207 0x5a268c59d002d 0x175400b44df8b9e)) (q (w 0x13962e9801689c7 0x5a27ec57f002d 0x174400b45278bb2 0x5e2a080168a53) (w 0x472004c0090239 0x4c08e400f801e 0x4762e2811c8027 0x921cfc27b073d)))) (q (q (q (w 0xebc03f40258752 0x41613d810480ff 0x134208ec6350239 0x18e426f44d18b4e) (w 0x138e31f84e289bf 0x13f2272c63d09c9 0x190c29344fd8b0e 0x14a631d85288a4f)) (q (w 0x108a00bc54b002d 0x10040b78111078e 0x2943c743c78eca 0x3c00481028a5b) (w 0x150616984208a67 0x2f22a5c03b02b1 0x11c22bfc2270076 0x17c410e83510796))) (q (q (w 0x13a21e5c4c90e4e 0xcb421d44718656 0x1ca406b44e9886e 0x100216fc2df0b0f) (w 0x100620e842302de 0x10ea2cec4f506a5 0x1dac10e45c5873a 0x4c00484a48b9f)) (q (w 0xc4c21c45d1801e 0x161e2c382da8ba7 0x17122eac05105ee 0x17522e2c1cd0626) (w 0x91c23f45d9814e 0x18ee09882048c6b 0x18f623783e70841 0x18fe06a86ab04c9))))) (q (q (q (q (w 0x145237ac01b01fd 0x106a1f5c3eb0962 0x1d1c29645158322 0x10a61b5842d0852) (w 0xd3a134c4dd04d1 0x11fa216c0a306d6 0x17942e844dd83ee 0x9f613e83148a5b)) (q (w 0xa3a18ac2b10699 0x10722e8c37b06fa 0x107a14ec29f053a 0x108a152c421054a) (w 0x1c341ca45e5838a 0x111418b84348e53 0x1d1e22384368e5b 0xbcc1cc476b83aa))) (q (q (w 0x1bf620286fc8f1f 0xe52298c53108d9 0x5623dac2650e1e 0x13823dbc22b049a) (w 0x7dc22647b98466 0x1ef61b883948f77 0x35214ec29d067d 0xa9c37e433f8e2a)) (q (w 0x10141f7829d0546 0x90c0a68228853b 0x10b6393842c8547 0x5123dfc1db0409) (w 0x1c2a0a2c4ab096e 0x1082255c3710476 0x28410e44b7838a 0xfdc39c847e8e17)))) (q (q (q (w 0x1f0e11a82648f83 0x3d23e2c23504cd 0x93423f47c78112 0x96c23f47c987ee) (w 0xff423f47cb87ee 0x1f3611a84e087fb 0x89239dc73b08d9 0x10ea3e7c1db029a)) (q (w 0x104424147d1863e 0xb4c16783588fa7 0x1f5e0ed82268fab 0x9b23ecc3fb08f5) (w 0x76c3cb47db8486 0xfcc0de84208fbb 0xccc19684848fbf 0x12160fb8226865b))) (q (q (w 0x11b23f0c3850831 0xa1c1c047e3887e 0x6740d084888fcb 0x6860f184a8833b) (w 0xe423f3c2ad05d1 0xc94291c4b10a46 0x7b6237846903da 0x1d123f4c4070905)) (q (w 0x6ec21043018602 0x1fae0e684368e8b 0x120a3f6c0e10691 0xe1420d47ef871a) (w 0x1fc617f86e9070b 0x81238ec71d0439 0x64413647f3839a 0xbfc3f086e88feb)))))) (q (q (q (q (q (w 0x1fe61c283988fef 0x1f323fdc0a5069d 0x19c04147cd86ce 0x58c04b832703d2) (w 0x31c062834f025e 0x126c279826504ce 0x8cc28484ff0d7a 0x8f41b884e080cf)) (q (w 0xd9c38887c48107 0x31e11d846e812f 0x58e1a3820b0f69 0x7a611a86f90f89) (w 0x992193c3690f71 0x42224dc22f0412 0x1dfa37cc193032a 0xca421a471186d2))) (q (q (w 0x7bc23e43298662 0x1ee603584a88663 0xf941ef82cf0581 0x8a403b82248ffb) (w 0x14ee052853a8fff 0xd6a400c0a301ad 0xf9c20c480386e6 0x4440d585e0900b)) (q (w 0x50425f817c900f 0x1d8c0a186de9013 0x202e03981028dbf 0x10ec21a81f103bd) (w 0x203e18d843a901b 0xc6c21a81f10875 0x40407f818e9023 0x204e25f817a831f)))) (q (q (q (w 0x100a40ac1bb0fb5 0x8b425c481782e6 0x1ede3db82269033 0x1fca3f3c2ed0fcd) (w 0x5ec10c87f3823e 0xf9240dc4bf091e 0x14fa167c3df059e 0x153240ec05300ae)) (q (w 0x207e40e85a9009e 0x1a3a410c2f70835 0x146a2fdc5fb08ae 0xc6c21a451b85e6) (w 0x16a405085889047 0x66424548258c06 0x17fe22b85fe8917 0x205c11448278d2a))) (q (q (w 0x168a40bc2cf07be 0x1da2414c61900ae 0x242714769881a 0x22415c683001e) (w 0x20aa416c1ad034e 0x14ca417c1ad034e 0x1702418c1ad034e 0x1706304800f0012)) (q (w 0x2408080ff0311 0x1bd2419c11d001e 0x1bd60c58189006a 0x20ca2e0c0130b81) (w 0x3c26848338026 0x16c400985b10012 0x11ec199844a906b 0x10dc27484c0906f))))) (q (q (q (q (w 0x8ac0b382269073 0xfdc41b87c89077 0x1d7422547c9849a 0x1d7620488068897) (w 0x4ce09b8133030d 0x19420c3c44b0891 0x166a224c2f505fe 0x10da225c36706d2)) (q (w 0xd1c2af4807804a 0xd1c2b6455f8b32 0xda42c148378cce 0x13ac16d483d8c0e) (w 0x21061f7841e907f 0x112c2c583710cd1 0x2116202839e9087 0xffa266c5f10999))) (q (q (w 0x10f42e9484785a6 0x1636421858c8ba7 0x211e23d884708f9 0x632424c3470fed) (w 0x202c2408019003a 0xdcc1c04019840a 0x212e19985d105a2 0x213615f80af06b9)) (q (w 0x622188c2890621 0x213e240816b02de 0x21460c6803702b5 0x1d3a429c24704d9) (w 0x11fa26ec3ef09ba 0x2ea425c47b1096 0xac41a840bb807a 0xc36186828e90ab)))) (q (q (q (w 0x131c0be802d0439 0xf3a016c1430d82 0xd9c2d546c18286 0x21661b0847e90af) (w 0xb9a061c03d0185 0x782172c2e50902 0x1ee0f8843300f6 0xb9e0d3825704d9)) (q (w 0x782219c0370311 0x120a0f0c20500e6 0x94441a485b881a 0x10cc0c6485d84aa) (w 0x12e16a804a8867 0x217e0e081bb1069 0x7ea430c75b0831 0x11b403e81cd087a))) (q (q (w 0x13242f880c50436 0x1dd2062c23b0932 0x8cc389449985e6 0x9613d80248e27) (w 0x1bfa352c3870d49 0x4c29946ff881a 0x210620288408a67 0xb0a3e4c1170f91)) (q (w 0x171c3d342c38976 0x9f6139827c8f4f 0xb021d3c3a70a45 0x148e1ee83df007e) (w 0x1d72299c11d0a65 0x8ec214475d8232 0x19e05280668853 0x10da2e0c6090b81)))))))) (q (q (q (q (q (q (q (w 0x1572304c4e9089a 0x56a431c65705ea 0x21960c4843302d6 0x20cc433c20f04d9) (w 0x844107883290d3 0x21b616582c090d7 0xa2c437c3ad0a45 0x14b2439c3a910e3)) (q (w 0x107a296c211041e 0x1bd243ac3ab075a 0xfc0ab46f58076 0x8a43bc3df07ba) (w 0x4c0c740238056 0x6b408e882d001e 0x4c293418f834e 0x20b63438009001e))) (q (q (w 0xf4a43cc3e90fed 0x1c405e487b8562 0xaa6154802890fb 0x21fe12182411065) (w 0x1cd42a5c54b044d 0x1d62440c241022e 0x76c41c47598382 0x13de27b83d29107)) (q (w 0x1822442c3fb08fd 0x61c3ec4887873e 0x5ac112488987f6 0x1f7409887be9117) (w 0xea4012886a911b 0x3c009810490d7 0x14ca447c3a90012 0x69c3ed489183a2)))) (q (q (q (w 0x16641b586669127 0x225e0d6826c912b 0x7a44cc38906bd 0x6fc448401f8636) (w 0x76c112489b8372 0x227e4488796913b 0x139a00ec01d0f7d 0x61c23d419d833a)) (q (w 0x53444e87c89143 0x1f541ff47c98486 0x228e1f283fe8fab 0x16ca452c40d07c9) (w 0x174c23646cb8d96 0x1c243f145d3869e 0x121428248a7872a 0xec01f8760890b))) (q (q (w 0x3c00985629153 0x15c62b880090ae2 0x4c00780090a51 0xecc410467f8cfe) (w 0x29c251872b0e6e 0xbde02882f70dde 0x1cae00980090201 0x22ae108888f0c11)) (q (w 0x22b61c3838d0c89 0x4c00780090b79 0x115426f48af8c96 0x74c10244e389c6) (w 0x22ce22a865e9163 0x1bbc45ac0a10b15 0x2842c948b781ae 0x132410c821b0286))))) (q (q (q (q (w 0xb7245cc8b7093e 0x29c45a48bb8772 0x22f61588718916b 0x1d3245fc2470449) (w 0xda42e4474d880a 0x4c00484fd0b96 0x242e548c1801e 0x19da461c00f0026)) (q (w 0x15f2462c675089e 0x1992463c0a5014e 0x28c2c148b39166 0x5f437286ee9193) (w 0x5e00780169197 0x137a336c66d1185 0x230e00780130012 0xb6a415c0131055))) (q (q (w 0x232a25ec17d097a 0x113c2cb48cd809e 0x234602786ee919f 0x1a92469c1431199) (w 0x1b1214fc29f054e 0x1dea153c79300ae 0x66413348d5881e 0x236616a840291af)) (q (w 0x36246dc0570e01 0x13c35f48dd80ae 0x130c29248df832e 0x73e0f381cf0722) (w 0xe4629585430c49 0x6220e4c1370391 0x1e9a261c22503fe 0x149613d82790506)))) (q (q (q (w 0x52e121814b1139 0x562295c1db0871 0x1d9a2a1c02507b6 0xfbc25b4767822e) (w 0x1c741a848e1880a 0x238e1b684b08e3b 0x23961b7836d09cd 0x238a3f5c43d0fd5)) (q (w 0xa6c1cc48e386de 0x11a214dc2fd082a 0xbcc15948e391c6 0xa6c1b3836f06da) (w 0x1cdc38685e90ec6 0x135426c84db0be2 0x1d4a14dc3e904ce 0xb241f642b3863e))) (q (q (w 0xdb60a9818a8593 0x7741f6c0750875 0x1d4e1b3839689b3 0x1cec29b84630e51) (w 0x116c3da472988da 0x1aca22ec72908ba 0x1c9c2e947298ad2 0xbfc3a945d38be2)) (q (w 0x132c24680d48e77 0x1d4e11d80a10436 0x1ed60538367067d 0xfec23f82a50ba1) (w 0x23a627a877091cf 0x10623fdc3690ff5 0x15c25c48eb85fe 0x23be1b3846c91db)))))) (q (q (q (q (q (w 0xfbc478c4050841 0x23d602b85ce91e7 0x174a47bc6e502f9 0x117247cc367014e) (w 0xc4c28748fb86ce 0x29c28b88f88a1f 0x134c26a84c711f3 0x5940b783e091fb)) (q (w 0xb414d83d091ff 0x134c285814307d2 0xb611a819904ce 0x86214dc30b0619) (w 0x79c1f5830d8286 0xb1c19283a7020e 0x131c2f8846f08da 0x1f3426984d50532))) (q (q (w 0xd9c11a8267012e 0x86403481a0820f 0x6f407b4069843a 0x134c35486b28343) (w 0x7cc23d42c784ce 0x10cc00c490183ea 0x240e15884bc8033 0x7ce0f781f30409)) (q (w 0x1bba482c13d083d 0xdac2e9490780ae 0x1f460ee87d09213 0x7823abc2b10ead) (w 0x10fc2cd490b824a 0xd9c333443f8b2e 0x12c06845978d46 0x8ac0b382608097)))) (q (q (q (w 0x1b940c0490d844e 0x47c0a086e581b2 0x8a2487c2050456 0x244e0b9891182d6) (w 0x1a7a48ac4550d25 0x13c381491785fe 0x156248dc1971233 0x1126224854d05e6)) (q (w 0x11de3ed816508ed 0x89a2acc0a30bc5 0x19122f1c0cf0196 0xe541cc836705ea) (w 0x240e02989028fb7 0x1caa48ec44f0d0d 0x2f2395c11d001e 0x1a6248fc013001e))) (q (q (w 0x222a490c69d07de 0xda42ac488b849a 0x248e11e845c8ab3 0x2c008801509c5) (w 0x152e2a5822489c7 0xd5623f8355044d 0x2442415c6831055 0x14c25c4911849a)) (q (w 0x9344424925832e 0x24a61e18422924f 0x8123cac1990f29 0x24007892b81fe) (w 0x76c48888a0925b 0x228626282270a66 0xa2c14683810c2d 0x243e02b890e851b))))) (q (q (q (q (w 0xe1617983850f25 0x24462ae83670a9d 0x16ea1c2c1990709 0xd84068485790ae) (w 0x19401a80bc925f 0x165405186629263 0x1c3e38786e09267 0x15162a284570aa9)) (q (w 0x17d633384530be9 0x15c06b836911d1 0x16dc49986630d2e 0xc2c1c045958b2a) (w 0x23a4400430b8842 0x8aa474c3690d2f 0xc2a499c72b123e 0x1f641fd89270666))) (q (q (w 0x114c2cc430b8902 0x6f60de830a8fb3 0x23e2185c0890bf1 0x155249ac4c9046a) (w 0x182a49bc55b08a2 0x5e410e493988ae 0x5e626d84cb04ce 0x1caa2c0c7d90b01)) (q (w 0x2f23ecc2251116 0x24ca003c005000e 0x2dc2de488b8a66 0x4c00b40b78172) (w 0x7c429940178012 0x96c1be83fc9267 0x24b6299892c87fb 0x11f2495c1031255)))) (q (q (q (w 0x1d0c34c49339266 0x9bc13882de8e87 0x1a2c3d9810084df 0x12043ef4271844a) (w 0x8643f981808fbf 0x1fce24087fc8433 0x13f23fec3670d29 0x13f600780090026)) (q (w 0x139249dc37908fd 0x24f600780090026 0x24fe34d83670cc1 0x12041ef816710ed) (w 0x1e860a187a087bf 0x1e8a3b8c3690ee1 0x1caa27bc14309ee 0x22224a0c13902ca))) (q (q (w 0x15c0c0494384ae 0x8ac121872a928b 0x15c4744947844e 0x252e02b88009293) (w 0x23462d488d10a99 0x19142d58057116d 0x94c447494d8c0a 0x1c54400494f84ae)) (q (w 0x94c416495186d2 0x94c423495384ae 0x1f641aa4955822e 0x7dc21b4355898a) (w 0x166429d866692af 0x14ee30886990d46 0x16ea4acc8011299 0x24b24adc6130dde))))))) (q (q (q (q (q (q (w 0x11fa08ec11d0026 0x15c2d044f989f2 0x50c10c492d8c06 0x128c249849f0992) (w 0x25761c3865e8433 0x1bc24afc3870b19 0x864249822d0fea 0xbcc4a842198946)) (q (w 0x133626684208feb 0x22dc4acc9590b05 0xd8443086e292c3 0x1aa439b84ff072e) (w 0x24e42f648618946 0x1fcc438872a8bdb 0x1c1a438c88f0902 0x236c26847078892))) (q (q (w 0x1a2c08f80b7094a 0x129610287b3044e 0x1ece13b82bf0101 0x236e08b8447108d) (w 0x472429c1c110a5 0x9b249cc25704a6 0x249c49949638376 0x241c2b04933898a)) (q (w 0x25962b5856d0aca 0x4c00780090b91 0x199c2ac859892cf 0x89c345887c92d3) (w 0x25ae13680f31136 0x25b613681c501e5 0x24f24b7c4c50239 0x1aec252493d8d02)))) (q (q (q (w 0x129613681911136 0x226e2c485591159 0x226c02b84990b29 0x6f40794499870e) (w 0x15ac1a38654837b 0xbcc4a888368b2b 0x157c2bb859500ae 0x27c0de849912e3)) (q (w 0xc2c450888b0f92 0x8441078387051a 0xe6417986e2837b 0x258435484ff072a) (w 0x12661c3889b00ae 0xe541b088851181 0x15c4b086a909fe 0xe1c14684991136))) (q (q (w 0x20b449087448933 0x238429e47458902 0x15dc3a283470aea 0x25443c982ed05ea) (w 0x13fc41b83690ee2 0x258424f86a90e4e 0x12642af859500ae 0x83c1c3830b037a)) (q (w 0x23a42e441bd8422 0x2402b88710a52 0x22bc27e8013001e 0x83c10881bd04ae) (w 0xe52004c387051a 0x218427f82f30dc6 0x226c02b89610d52 0x15c3fa4013870e))))) (q (q (q (q (w 0x6444b88012837b 0xc2c4b6826d12d6 0x4e0048387051a 0x126632a84510c99) (w 0x7841cf833b0869 0x108c4798475026a 0xbcc37181c10842 0x13fc1ca839905da)) (q (w 0x126402b89610d52 0x24e412982470902 0xe1c14680090026 0x24841a3857483c3) (w 0x15dc0e0842111e6 0x23a44a882ed05e6 0x157c2ca883700ae 0x24009893903c2))) (q (q (w 0xe1c146830b0902 0x193422a86528013 0x2600486ca8027 0x24cc0f0c0ef0891) (w 0xe641b0847f0fb2 0x35c35484ff072a 0x27c262849900ae 0x1f62211c2591142)) (q (w 0x1e4c1b0847f0402 0x32c4934455898a 0x14cc395822489fb 0x13fc22a857709fa) (w 0x165402b80d70d52 0x1314450809f0846 0x84410782590616 0x7860f083988847)))) (q (q (q (w 0x13fc0f081bb11cd 0x3bc40f80d70d52 0x22bc30188ad014e 0x964240864b0c5a) (w 0x15c36281e088ab 0x13f632e896683c3 0x1d2a0f0c1e108a9 0xff407783fb0376)) (q (w 0x185c46143fd8902 0x114427f839506c2 0x170427e86ef0d52 0x15c0f083fd105a) (w 0x18420f0c38708aa 0x25944838455868e 0x1a62316c8370b2a 0xd843e08575068e))) (q (q (w 0xb6c3c982ad0562 0x3bc1fe84490aee 0x20b2329c5950902 0x13fc3298571068e) (w 0x18b425186a909da 0x7842ca883700ae 0x83c10883870846 0x13e20f0c0090616)) (q (w 0x9641fe816f0892 0x108e12c896e87fb 0x13e623e81f10f2d 0xbd42ad83470a79) (w 0x14f61ca83970b2a 0x108c29e836109f1 0x14241fe81770616 0xff612c826d01de)))))) (q (q (q (q (q (w 0xd8423f88050aed 0x7042248399072e 0x129c284852107fa 0x9b40778191103e) (w 0x2412c830b03c2 0xeec3f840098d96 0x7862dc85b3068e 0x16da1fec75b0fed)) (q (w 0xd1c31341e183c2 0xe3400486ec8847 0x224439588be8013 0x154c00b44f9898a) (w 0x154e0718548802f 0x1b2a004c38f0011 0x194e28486dd11ba 0xe5417a80ef1221))) (q (q (w 0x194c32ec34b0732 0x1d2e1c688d08e8b 0x22ba3adc38d0c05 0xe3432b4771871a) (w 0x13fc1ca83670f93 0x1d6c077874b0d52 0xd1c35147458e8a 0x194c29e47d98af6)) (q (w 0x16543ec836701de 0x194e1858745071a 0x1b743a2c9070d95 0x24b44ac47f18a12) (w 0x226c2d447f58b42 0x1b741a587f50fe2 0x16341c683950a12 0x1b743fa48058696)))) (q (q (q (w 0x1fc61a585090fe2 0x14e436e862d0d95 0x157c1a5823b08de 0x115622a85648c5b) (w 0xf9c17684b70aed 0x18b429e83970f26 0xe342ca84810fe2 0xc2c3ec830b08aa)) (q (w 0x201425bc34b0b1a 0x16aa329c6530c5b 0xe1c28486dd11ba 0xe1c077854e900b) (w 0xbd4402839890c3 0x201632988ad10c2 0x2532430c387106d 0x142436e838d070e))) (q (q (w 0x2184442c95f072a 0xdc42cc489b8616 0x1a6c3ef869e9143 0x16241b886569187) (w 0x2184402888491a3 0x1b2a329c30b0ca6 0x2016284881d094e 0x1b74402874b0eb5)) (q (w 0xe34431474b8a12 0x1d2c1cc839506ce 0x1d2c1b3853c900b 0xc2c40287d9071a) (w 0xe541b388628e97 0xe1c2d548058732 0xbd41c3854e903b 0x12dc1ca4885915a))))) (q (q (q (q (w 0x21841cc44b78896 0x1a02470c30b110a 0x163446884a505e6 0x7140778399072a) (w 0x12944b548d184da 0x238443088d0894b 0x234632981770616 0x201429e83670fb1)) (q (w 0x1a02470c30b100b 0x112c4b5864b0f26 0xd2c47080ef038a 0x9b4329830b11a2) (w 0x22141cc4681871a 0x6e40e2893c910b 0x228645086a291a3 0xe5444280ef12bd))) (q (q (w 0x195a442c30b10c2 0xe5422583670cba 0x1ffc15489308cbb 0x244c0b58175000e) (w 0x179443a84211116 0xe5c2bb88d105da 0x3bc2ca844b0f26 0x22141a588050cba)) (q (w 0x83c329830b0902 0x1292154c38d0d02 0x129a225c0ef0616 0x112c2d8864b00ae) (w 0x202439a444b82ee 0x16c6253885e894b 0x2b42d380930205 0x12cc23b84a703b2)))) (q (q (q (w 0x3cc25285b10396 0x5dc185844b103e 0x72e1c6826d0322 0x16aa225c38709f9) (w 0x2c604f80b101ae 0x89c0ed83871165 0x142436e80b108ef 0x20d2252c6530552)) (q (w 0x12042f045a781b2 0xac41dc868c8b63 0x16c422482db05ba 0x5040b281810026) (w 0x8a448982a303b6 0x8a608c84eb044e 0x8a404f80d70d95 0x1b7425f84a50b4e))) (q (q (w 0x14240e5820f09fe 0x3cc40f86530552 0x22b20e5c0ef0616 0x2074114c0d700ae) (w 0x142436e8477013e 0x233a151c6530552 0x27c2cc822703b6 0x156216dc0d71002)) (q (w 0xb6c02b85890b2a 0x72c15186cb0616 0x194c15485090dba 0x2c428941cb871a) (w 0x142425f86dd02fa 0x2c618588610732 0x129c2b081e10a7d 0x112405888050a12))))))))) (q (q (q (q (q (q (q (q (w 0x3cc1c6830b103e 0x9b40c881bf0382 0x194c18581cb0422 0x72e25b889a8163) (w 0x1fd435987f10b51 0x142444d86dd0696 0x72e05882510396 0x19fc10c86ef0895)) (q (w 0x22bc1d6805707be 0x47441a888f0b82 0x18b444d41e182ee 0x72c0f082550433) (w 0x1a0a0e5c38d0162 0x14141b88347114e 0x223c1d7858f0d0e 0x90c08e85dd0ae2))) (q (q (w 0xc2c0e58241048a 0x241a0e5c0b1045a 0xd1c22583670ad2 0x15c42e0882d115e) (w 0xc2c12a885d0bba 0x20aa0f0c38d0432 0x20b44418219889e 0x83c0f08243111e)) (q (w 0x199a0e5c0b10396 0x1d2c1c381e18de6 0xa8e07780b1048a 0xaa62cd894b0cad) (w 0xe5c3ec82ed0c79 0x1aa42f884ff072a 0x243a16dc481093e 0x1f8c04f866503b6)))) (q (q (q (w 0x199c32286690452 0x25a42ac843e8453 0xf9c3b781350f7e 0x17c4108846d08de) (w 0xaa42c683950a02 0xe5428085f10452 0x97c36582110902 0x70416d81110226)) (q (w 0xa8c1c3858d0396 0xdc618580b1045a 0x21842ca894b0abd 0xc2c0e082db06e2) (w 0x2c40e586cb045a 0xb6e15183870b1a 0x16541b8c2f30aed 0x10fe1ca839707bf))) (q (q (w 0x4c05181db0ba5 0x8a415488dd0b12 0x142428086dd0be2 0xe1c2c682db087e) (w 0x1b2c108822d0616 0x44408982a304be 0xe3c1c680b10396 0x2c624f80d48027)) (q (w 0x186c1b386c50729 0xe3441484230c52 0x4c2b385a3070e 0x261c7830b0012) (w 0x1b1a009c6870a65 0x21e20e5c81f0892 0x244449f86630336 0x3ca114c46706ce))))) (q (q (q (q (w 0x9b40dc816f1276 0xa8e08b89428373 0xaa620283ef10ed 0x25b216dc2430f9d) (w 0x83c44084dd0196 0x224411282270e56 0xa8e12384c50546 0x3cc1bc87d508fd)) (q (w 0x9b442381bf00f6 0xa24161407b8222 0x6ec136844d00fe 0x208c18d83af0a66) (w 0x1eac1cf879703aa 0x112e10088388847 0x108e3d5839f0846 0x35435484ff087d))) (q (q (w 0xd7c1ac809f06c2 0xafc049810c88ef 0x171c299847704ee 0x1e5c0ea81dd0636) (w 0x98c00480950846 0x5dc3e944a582ee 0x12de1318009094f 0x36406a80571049)) (q (w 0x108c25284b689bb 0x12960bb82630012 0xf64260833306b1 0x120c10088390872) (w 0x108c24184110636 0xccc161442382ee 0x1292161c4c10512 0x108e13180090846)))) (q (q (q (w 0x33c252c31b06b5 0x704136825f0192 0x12de10881110226 0x24c04687b308ed) (w 0x2425384c18636 0x2421184b704c6 0x1b7a211c09504c6 0x66e02782ff0336)) (q (w 0x11c435282e306b1 0xe7c3d3831b0652 0xb8e3cf831b0906 0x97c13681bf01e5) (w 0x202a0dfc1110226 0xb8c21141238246 0x253212fc2630012 0x142436e87f50d66))) (q (q (w 0x17041b3871885c7 0x10fa211c4fd0bba 0x19f2171c58d05c6 0x1ed441b44a788a2) (w 0x11240e584550fb2 0x25420282e301de 0x98c004848304be 0x19fc158842285c7)) (q (w 0x1812211c4fd115e 0x127c3098583085a 0x1912216c9611172 0x15c49680410a0e) (w 0x163405f842d009a 0x8b412a817102ce 0x40c21181bb04da 0x1e5c0e681d50126)))))) (q (q (q (q (q (w 0x10618e831302ee 0x244433488370fb5 0x14ea0b8c53d100a 0x1aa426484ff0f0a) (w 0x19a20ddc58d093e 0x112c020431d92b6 0x14942418411073e 0x98c004825f05c6)) (q (w 0xca43c8404182ee 0x1041cf87a7050e 0x98c00482e30a4a 0x207c36281708083) (w 0x6fe07781be85c7 0x254020821105c6 0x8a448b404184be 0x8a61cc83951222))) (q (q (w 0x153c2a387a10aad 0x1b7424780d9009e 0x156a171c2290a12 0xd1c2bb86990336) (w 0x25417184550fb2 0x11543bc855e8337 0xb8c228896885c7 0x3bc0dd80d50e66)) (q (w 0x1fa43cb81cd0336 0x1e7c12f809502ee 0x66e02082630012 0xe6437486c90d9d) (w 0x15dc39d855a8377 0x2543ec8347106e 0xca61cf883885c7 0x342211c2d106fd)))) (q (q (q (w 0xca2022c255008a 0x243cf819b0402 0x1fa20cdc04104c6 0x8a2216c2630012) (w 0x29c2a3422985c6 0x36406a804f0a9e 0x8a428486dd0897 0x243cf825f085a)) (q (w 0x8440df804104c6 0x22aa020c0950336 0x1b743c4419b841e 0x10fc07f85090f06) (w 0x234122858d0a4a 0x1f7444684c104da 0x743df87ab0f3e 0x3fe0ed82db0336))) (q (q (w 0x76c07f8881110d 0x234049810481ff 0x5dc07f80408337 0x10604a82630012) (w 0x20b207fc3610ad1 0x114434841bf8432 0x11442ad4229889e 0xe640dd86cf048b)) (q (w 0x166212fc6a909fe 0x10b630886a30ea6 0x12de30981430d35 0xd9c450884d0ccd) (w 0x1a8227ec6a306c2 0x2512283c229122a 0x10428345138286 0x13fc17a883e8083))))) (q (q (q (q (w 0x36407f847e8a77 0x1954416805707f6 0x95c4b140ff92a6 0x14f425385328a7b) (w 0x1dfa2b4c1770f2e 0x29c12b83fb10b2 0x182c26f865f001e 0x203c18983af08a2)) (q (w 0x234100843b086e 0x1dac07f80930ad2 0x242418407108a 0x1c2c2cc40ff84c6) (w 0x23d22b4c6110e86 0x1a3432687330286 0x13242b484510c16 0x9640bb84dd093e))) (q (q (w 0x8440e0826d045a 0x120c20387ab01fe 0x1a07fc2630012 0x18d4003c0cb06ae) (w 0xec080815907f6 0x22fc113827900ea 0x3fc0ed82470d86 0x1eac0bb8483108a)) (q (w 0x10428382630012 0xa8c108885281ff 0x157c05085ce8547 0x704136822d04b2) (w 0x1d0c22a853d105a 0x21143b587ab02ee 0x120c203859500ae 0x20da0e0c2630012)))) (q (q (q (w 0x10ec1b083b70a1e 0x80423f86e5101e 0x8444a9882d07f6 0x16543b580570382) (w 0x120c20388450d5a 0x1eac0bb87430d32 0x70628382630012 0xc4c06b82b10b39)) (q (w 0x10ec02b809f106e 0x21142ca8227101e 0xa8c24187e903b6 0x1eac34c81c1048e) (w 0x240bb80ff068e 0x3fe020809504c6 0x11dc1ad803d1015 0x19142ac85888383))) (q (q (w 0x1912151c6e305e6 0x35402b892d014e 0x95c460435781b2 0x7043cb450f84b2) (w 0x1044260831b0976 0xa8c0e0c0930906 0x13fc1ca839906c2 0x72c07784dd0d52)) (q (w 0x72e131800902ee 0x48a0dcc2570371 0x14cc03d807f0976 0x203c41185c70372) (w 0x112a03dc79f0636 0x156432f412384be 0x25a422881b98b22 0x1ec091c12301de))))))) (q (q (q (q (q (q (w 0x1e7c1cf876b0126 0x72e13180090396 0xc6c40783d908ed 0x253c1ea847e8547) (w 0xfd4287847e87ab 0xcdc19e82ab051e 0xf5421d84e904f2 0x841b082ed0c2e)) (q (w 0x13fc04d83950732 0xd5c25086a9092a 0x2540bb84110546 0x203c0914021878a) (w 0x804010879f073e 0x72c103820f0422 0x2424180ff012a 0x1662010c04104c6))) (q (q (w 0x195434e8667037a 0x48e228860a8137 0x9641d9851504d9 0x1cdc276809b05ba) (w 0x3641b084a30382 0x165402b82f3054e 0x240bb85770d26 0xfdc42c41bd84c6)) (q (w 0x16544a9882d054e 0x6f410782110aee 0x2424181770822 0x4c413641bd84c6) (w 0x73411682050f2e 0x127c26487a1043a 0x1ec41b80a70d66 0x11543a186990126)))) (q (q (q (w 0x1e7c1cf876b02ee 0xd9425684ce80f7 0x1fec1a781e5047e 0x132439387a1043a) (w 0xc4c05386b3093e 0x203c21d815d106e 0x1a143a18699105a 0x84410084550c82)) (q (w 0x1e7c1cf876b00f6 0x98c0048177037a 0xd0c1a2834708ce 0x3fc02080950042) (w 0x20f430240218a0e 0x84400e810080f7 0x1b0c395827900ea 0x104416d83db0ed6))) (q (q (w 0x76c113803b098a 0x5dc098c247113a 0x6f613180090906 0x1d431a80070201) (w 0x1b0c0b58279000f 0x6f43cf839f02b2 0x76c44e82270076 0x3fc131800902ee)) (q (w 0x141c0208021048e 0x106c1d982dc8043 0x3fe463821a8083 0x1a010c0210d95) (w 0x2274361822702d6 0x1e12381db0296 0x22dc2c180a30c09 0x22ec0bf414b81ae))))) (q (q (q (q (w 0x148428c84bf09d6 0x70635b8578837b 0xd0435240218042 0x13fc16e83990522) (w 0x35c25186a909da 0x195404d805705e6 0x820e5c69d0f3e 0x1acc2c540218112)) (q (w 0x1bdc0be423f8ef2 0x131440a889e8523 0x23ac34e42a3848e 0x24401042a78ab6) (w 0xf16228869485b7 0x1d5c2c443d58d46 0x23621ecc58b0b26 0xe1c00f43db82ea))) (q (q (w 0xe460bb8390803f 0x1212225c0730d75 0x120400c447783a2 0x121643a85e08033) (w 0xfaa256c1171111 0xe9416443eb874a 0x96c08c88e68593 0xc461438310897f)) (q (w 0x19c2260c0a50e21 0x3bc2a844cf87d2 0xd640ee80ba89bb 0x10d205dc43b06b6) (w 0x50c14841dd84f2 0x49420686da89d7 0x10b621685b88a1f 0x14562f382db0d71)))) (q (q (q (w 0x146613a82830f49 0x1efc0c287350c11 0x141c441848303b6 0x148628a885b073e) (w 0x1b4229ec1db0a0d 0x1b421dec3bf077a 0x10f441141218242 0xdac235865f077f)) (q (w 0x19ba1b5c23b018e 0x3bc2b985551092 0x50c40d455981da 0x164e2ac85908b1f) (w 0xfa4228860b06d6 0x8c26f459b8322 0x24c046857305f6 0x179c0d980890aaa))) (q (q (w 0x18dc2e6823b0b1e 0x164c24b81910cf6 0x105c3b1845f08c2 0x166c29c85350e6e) (w 0xfa4305839f0322 0x197a011c4510d1a 0x10f4411866f06ce 0xbee1f485e908d6)) (q (w 0x1ef436780f10d59 0x182c2c8866f0956 0x1554374866e882f 0x105c07680ef0d5a) (w 0x8b417d85370e1a 0x1a341f4802304da 0x14841cf84510d2a 0x1ef2011c5df0a0e)))))) (q (q (q (q (q (w 0x42217dc36b0e12 0x110422c83c111c6 0x140439b85f1082a 0x6ec0cf81a30a06) (w 0x156407785550d9e 0x19bc35682fb0b22 0x114433d86370b9a 0x67e1f484510c16)) (q (w 0x1eb418d840f0585 0x67c34641bb9046 0x14841cf84510d2a 0x177c01182130a0e) (w 0x11ac1df88948047 0x31e2cc823b018e 0x1cec2f581bb0ccd 0x1a8c07286770042))) (q (q (w 0x10fa0cfc0ef0ab6 0xb6c45085eb0e42 0x14dc38680890cee 0x1a7434c83e9018e) (w 0xb8a063c6a30c22 0x20b428f88110e1a 0x69c0d687630fee 0xbfc35183e90322)) (q (w 0x199a161c69d0ab6 0x11ac1b3843d1046 0xb8a17dc3e90bd2 0x14dc38686e9094a) (w 0x8b406780c905f6 0x15e42f582c304da 0x3b433b855b0042 0x1a7435180ef01ca)))) (q (q (q (w 0xd3c19184b08587 0xd9c05382af08d2 0x8dc33383cd0212 0xbec0dd81a30762) (w 0x17ac1538781082a 0x13cc28587370be2 0x140c28082db05fe 0x67c33b85b909fe)) (q (w 0x1a1432085d701ca 0x1a8c34e869907d2 0x20b4077855b02ba 0x31c161820f0422) (w 0x8c34986110d32 0x8e290839f0a0e 0x216c2f382db0da9 0x5240c540c78046))) (q (q (w 0x67e089890a8213 0x179c0d1c2db0ced 0x8e01180c710b6 0x12a425a800101f1) (w 0x1b02000c0fd090e 0x4b400083a3074a 0x8740c0816103ca 0x124c0a186f10f42)) (q (w 0x127c25184c90a1a 0x10242414001814e 0x8c07cc515018f 0x9e404880068047) (w 0x1e7c1cf81590d86 0x227409882270076 0x91c283848303b6 0x83c15140fd8046))))) (q (q (q (q (w 0x91c3ac84ad09f2 0x4040478006825b 0xec0ac827900ea 0x22741cf82270876) (w 0x3f409687ab03b6 0x13e2003c023048e 0x1d1c0c281470a3a 0x120c0ed889d073e)) (q (w 0x91c003850710b6 0x18ec3cb40078046 0x3f60e687a0811f 0x622096c25310cd) (w 0x14406c418590a2 0x164407785550377 0x1b7404886cb0ef2 0x193417983990a12))) (q (q (w 0x1b9c28a8483081e 0x6ec2ad4237800e 0x16e43bc859901de 0xe6428486dd0122) (w 0x8dc228865505e6 0x1b9c28a8483081e 0x8de35386b9000e 0x14ca151c0890d59)) (q (w 0xa7c1508831027e 0x80c14a827505ce 0x7c35285c70402 0x2343b5831b101e) (w 0x1e4c38d8854803f 0x16e209fc0a506d2 0x3bc072855b0bb2 0x199c158813f0b32)))) (q (q (q (w 0x114434c86770caa 0x103c151801f0dce 0xe7c00385070906 0xd04011851510b6) (w 0x2242bb4007846e 0x1e07c8237000e 0x602b8001120d 0x89200fc71f120d)) (q (w 0x1462011c2050306 0x8a07cc27f04f2 0x1641b640239122 0xa5622884de846f) (w 0x1e0c1cf84770c11 0x354365429f83b6 0xa861ca85090dba 0x27c05c80ad1086))) (q (q (w 0x1ab2153c295053e 0x24415382af88a2 0xd6a153c507011a 0x197c2c8831b015e) (w 0x58c3e6808306c2 0x1a3c2b982350332 0x1b9c22886950c42 0x1c2f3808d052a)) (q (w 0x208a041c2a70a0e 0x135432f85f10e7a 0x8d40b187a906ce 0x1a3c2b9868d07d2) (w 0x1b9c22886950c42 0x1c041885b073e 0x20e15782a70a0e 0x149408288831255)))))))) (q (q (q (q (q (q (q (w 0x20e0448082854f 0xb0e2aa80e70b65 0x114411a88fb0cbd 0xb8e37583c50dce) (w 0x247c09281330f7d 0x92412680b9006a 0x76c0a7889d0456 0xdcc18382e48267)) (q (w 0xaec44c835d067a 0x1c375424980b6 0x16cc10588de85f7 0xd7622885730aaa) (w 0x1192124c0110491 0x66417980570e0a 0x1f603e892e86d7 0x2641ca824f0086))) (q (q (w 0x92424a870d0372 0x1b8432684d709b6 0x15cc2d9820b06d6 0x2441ae84510cfa) (w 0xbee17d80830bce 0x89c127808b01e9 0x1c17d829503b2 0x6e42d942fb8106)) (q (w 0x2cc05680b908a2 0xe8e046829486db 0xbee15782fb06da 0x8ac11381411031) (w 0x177c04482fa86db 0x1acc35586e085f7 0x1b2c2b9865f0416 0x19321d2c6e708a2)))) (q (q (q (w 0x19f42d9824906d6 0x1bac1d2835d08a2 0x179c04180070122 0x1b82124c08905f6) (w 0x82c387435d8d7a 0xe961d285e686d7 0x16c15e840b05d1 0xefe07586ce8763)) (q (w 0x1fe4284846106b9 0xefc1aec1990732 0x118c245841a877f 0x13821e0c19908be) (w 0xf161b083790e62 0xe92124c2490745 0xc9c2c880a9077e 0x114430581990cbe))) (q (q (w 0x179c00382490dd6 0xc6c11443a585f6 0x6641d283c506b2 0x9243758451007a) (w 0x20c2f3800705f6 0x137a17dc4510546 0xbec124845100e2 0x14f411542498bbe)) (q (w 0x1f21d2c14f05f7 0x99404c8395045a 0x125426984ff0086 0x1284354825f0416) (w 0x2240dc80d50ae6 0x1f6228865f014e 0xde42b9873102c5 0xc6c1ad808906c2))))) (q (q (q (q (w 0x264151807c8133 0x8a437384510d96 0x2441d280070dd6 0x15ca03ec2490106) (w 0xda40d281630586 0x1644398865f064e 0x1c37586e708a2 0x1b3c03383968107)) (q (w 0x164432f80e706d2 0x173433d860b0d5a 0x2d404186eb08a2 0x1c06980b30152) (w 0xbcc46a864c80cf 0x27c369408385da 0x11442d980830546 0x19e03e824900ce))) (q (q (w 0x158a03ec3170871 0x19c1d140838112 0x43c04a821480cf 0x3e4041892b0102) (w 0x2561bc835a8107 0x141a033c0670bbd 0xda43c640e7853e 0x1664333809b05ca)) (q (w 0x99c26d870d0ec2 0xfc116824f067a 0x89c2dc86c3009a 0x2441cf836d0456) (w 0x39c283878303b6 0x26e34e85eb0332 0x26c073c08d0a4d 0xbfc1d8855a8137)))) (q (q (q (w 0x1e4c1cb865505da 0x136c34c870d09fa 0x190435187c5005a 0x872016c1990d0a) (w 0x195426383b10e86 0xbfc17984d30ab6 0x294389826705da 0x17ac0cc823306d2)) (q (w 0xed427742498c22 0x204c27d425f8766 0xab427b8351076e 0x1744149830705ca) (w 0x3ac04280d106c2 0x232c2ad804d0086 0x1d0c396876b11a6 0x190c343839f0d32))) (q (q (w 0x1a742f581990d26 0x29c283800d0c4e 0x2442dc879f0c22 0x184401682490b32) (w 0x1a742f580070c4e 0x1cdc2768040805b 0xbcc48380570946 0x134c35486b48083)) (q (w 0x1954016822d04ce 0x66404885b90082 0x199c34985eb0c22 0x1a7400386270136) (w 0x15c25e402d80ce 0x19543a185b905e6 0xab415d82bf0122 0x664283802d0ec2)))))) (q (q (q (q (q (w 0x189c04d869d0bd6 0x19c0738067000e 0x19c07383a5005b 0x142436e86b48083) (w 0x1f9c19f409b872a 0x18442dc80a70e32 0x8bc1de42a38cce 0x1cdc133841b0462)) (q (w 0xb6390802c8587 0x128a183c2f3067d 0xb0e35484d30586 0xc9e1a2849b0339) (w 0x156c19380eb0af1 0x1aa426982c3034a 0x1a4c34286410bae 0x1b4c35a865505e6))) (q (q (w 0xbcc0038627064f 0xda42cc836306ca 0xb432a80a7060e 0x10430880910b72) (w 0xb603386670d3a 0x113405083790b31 0x20444118319067e 0xd8432a839f05e6)) (q (w 0x1d841ad82bb057e 0x2442dc802d0636 0x104308869d0a0e 0xb603380e700ce) (w 0x235a020c40d046d 0x4cc27d85eb0d7a 0x1dcc1898609069e 0x76c34385050d86)))) (q (q (q (w 0x1952073c89d045a 0xe7c3cf8237860e 0x199c1b4850701ce 0x2b405c85b90b32) (w 0x1a7400386270166 0xb401d809f00ce 0x62c0c8871281cf 0x1954030840f05da)) (q (w 0x2a42cc8249027e 0xd401e80070c4e 0x1e82030c6110076 0x127c26487270f3a) (w 0xd0c27380030d6a 0xbe417e80eb0af2 0x1a7434286410bae 0x17ac2dc86670c22))) (q (q (w 0x233402a855b067e 0x17ac3a181991196 0x18404d80bf0b72 0x27c30886670d32) (w 0x39c015869d005a 0xe03380070c4e 0xc11b840f0545 0xd434c80610b72)) (q (w 0xb404f80e70cce 0x922001c0670d3a 0x1a74054859910b6 0xa8a02ac0070c4e) (w 0x1542dc82370816 0x39c01a809f0006 0x19c333869d005a 0x8c411781208007))))) (q (q (q (q (w 0x124c0bc82fd02f6 0x664251848d0586 0x1d0c0cc88cb0d6a 0x1a1432085d70bd6) (w 0xd8c308809f0d26 0x166405485b906ca 0x39c333800306d2 0x1a740038627005a)) (q (w 0xb0c35a405580ce 0x16e4193861080c3 0x1c8404dc65505e6 0x189c073809f00aa) (w 0xd941b1869d000e 0xb41b485990152 0x15603386670006 0x102c3bd82ed00c1))) (q (q (w 0x184434286410bae 0xbcc161890680c3 0x175c0cc80610caa 0x199c30886850c82) (w 0x18404d40bf8b72 0x17ac206818b0322 0x16640548055017e 0xc1b1836906ca)) (q (w 0xd404f86930cce 0x189c01680e70076 0xe033869d000e 0x17ac2b481990e7d) (w 0x15630885990466 0x103c044870d087d 0xd8410d84830996 0xc6c40780bb039a)))) (q (q (q (w 0x1a741cf80550a0e 0x18442cc82330b72 0x141a02ac0070c4e 0x216c2f540618396) (w 0x2bc2dc805500c2 0x19c0738003016a 0x149a001c02d013e 0xb4033800300e2)) (q (w 0xb604886ca8007 0x22422886ad0371 0x76c14f8227049e 0x20a016c02d0a0e) (w 0xb60168007011a 0x1b2c00087e90c99 0x621381fd0122 0xd9c02ac23508b9))) (q (q (w 0x1a34000800280c3 0x62f386e708a2 0xc0638507005a 0x622016c0030f56) (w 0x10240d88067824a 0x2a61f9875c8137 0xaa2016c02d0de5 0xcc205dc74d02ce)) (q (w 0xa7c15340bf83e2 0x486252850681cf 0x1fc295413f805a 0x76c0738227063e) (w 0x188402a869482f7 0x5ec373805588a2 0x141c003813f06c2 0x22a43db413f805a))))))) (q (q (q (q (q (q (w 0x6e60ed810b0f56 0x6e422880990c41 0xb4283813f0006 0xb600180c7000e) (w 0x9e1e180270555 0x266073817b0565 0x9c21281c71119 0x9e16b828f0786)) (q (w 0xbb415786d30d95 0x22419b833d004e 0x4cc1268475123e 0x22743b9807f0c12) (w 0xbc01d80b3015a 0x1e41d78083007a 0x1b0c28284e904f2 0x27c001800703b6))) (q (q (w 0x9e1cf8507005a 0x9c28380010de5 0x10ea000c003018e 0xa82013c07700f2) (w 0xd641b08089055e 0x203c0488103007a 0x9c04f80f90636 0xb4283839f0002)) (q (w 0x16a2000c0030f56 0xec2013c5b510aa 0xfbc1f0402d8612 0xafc1cf87a6805f) (w 0x1e61ad835f06f2 0x166204cc1b90131 0x101c12786551292 0x76c2418699044e)))) (q (q (q (w 0x2ce29380e70f06 0x50435182bd005d 0x234c14881070d32 0x1904209804f032e) (w 0x101c2dc80a70d0a 0xa3c39686a2805f 0xe7c15a829306ce 0xb417482eb0546)) (q (w 0xbc2ad830900b6 0x109c3218687080e 0x1ee2016c6110cce 0xd4c0b0819503ca) (w 0xac4378821d0f42 0x29c34286990e86 0xbe2f580570c22 0xee41f082ad05bd))) (q (q (w 0x15c0be817f0282 0x124c3d5802e81cf 0x127c25184c90e4e 0x18440168655120e) (w 0xc0fe86670166 0x1c31380910b72 0x109c00085eb0a4e 0x28416f402d8a0e)) (q (w 0x1e437285990772 0x1d0c32a831900ae 0xab415f82bb073e 0x1a4c2f5831b0ec2) (w 0x141c01680990c22 0x149c04885b90006 0x31c001402d8002 0x1f2016c08d005a))))) (q (q (q (q (w 0xeac1e3402f888a 0xeb420e40798802 0x664257407d8756 0x5440640998dc2) (w 0x148a059c27b04f2 0x12dc48140f987de 0x1a6c2ae86570cd2 0x58615885d4827f)) (q (w 0x1aa433089070c9d 0x99c0f484d30286 0x16f445e85c882f7 0x5f604984d10a52) (w 0x13d40dcc0a7069d 0x58a0e5c6b3038f 0x1f142f741e5846a 0xac41a684fb0d7a))) (q (q (w 0x155c17a8096844f 0x89e11386710c46 0x1582117c3110845 0x7962d185b903ca) (w 0x234c2a642318b5a 0x8de2d4864f0c8a 0x92615888c70e39 0x1b7407781bb0a9d)) (q (w 0x114c2df42938a12 0x50c11a8924853f 0xa86330861b0a9e 0x7a2124c1430491) (w 0x186405381430886 0x195c32285a90c9e 0x29c29f41e98bce 0xac411a871d124a)))) (q (q (q (w 0x13d43d142a38286 0xac415185a30dde 0x8d40cb817a8547 0x16d43118557014e) (w 0x5ee150881f0546 0x174a150c3a910dd 0x65c08342a38a2e 0x38c2b5854d02c6)) (q (w 0x8d4315864901c2 0x186030810681c3 0x41e142828706fd 0x104c213836101c1) (w 0x179c32286470706 0x38630c838f018e 0x1512153c38f0905 0x2492113c227032e))) (q (q (w 0x89c330854f0286 0x38c3c880910626 0x384083838306c2 0x8d41c780c70bce) (w 0xf4c2e2834c844f 0x131c1588143061a 0xe5a154c50b09e6 0x154c17a80530a76)) (q (w 0x31c2f3838306c2 0x188c158861d071e 0x14e07082270c36 0x3940298405054d) (w 0x65c09f40538706 0x38c10b88630aba 0x179c31486790706 0x1eac029838f018e)))))) (q (q (q (q (w 0x14e1c180e5071e 0x10240f4817b0bcd 0x38e169876481c3 0x41c1cf847106fe) (w 0xd8411780e100fa 0xb44071407d80a6 0xe7c238837f0516 0x5e437740e1820e)) (q (w 0x6e427d84f10dba 0x123c03440e3814e 0x134c27d80698f86 0x115c0ca8193069a) (w 0x18415881430552 0x16942d485b50b66 0xc4c07185ad0b5e 0x120420487910bce))) (q (q (w 0x104c213836101c2 0x18611a8053020e 0x179c070c14311d9 0x1bea071c191036e) (w 0xc941d381eb03ce 0xe5c1ca846d05e2 0x4fe11a85090a72 0x115c09f86bd00d1)) (q (w 0x15c25c81950326 0x108420485e70286 0xb1416882d301c6 0xe7c32f847106fe) (w 0x16ac330864508ba 0x18432c862f0cb6 0x14c2138361046a 0x116c0f6406180fa)))) (q (q (w 0x6dc21083e708d2 0xbb417782f10812 0x241c1cb83950bce 0x13cc36e84ff0a5e) (w 0x188c053885509f6 0x186430a861d0b46 0xd84030861f0c36 0x18603e8053084e)) (q (w 0xe5c0c884cd0a01 0x16a429f82f5012e 0x10e2034c2350b5a 0xcac199848f0a2e) (w 0xb4c237837f0a72 0x3ec36107ce 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,999899731583770721),(1,1080985968641622113),(3,14899749047),(4,1004403328727646255),(7,1026919682631073931),(9,810746350761476216),(11,810742502202146832),(12,67404772608979124358602918),(14,1094477526137757831),(15,11621858637437777338399),(16,869295344000442415),(17,4624854911611423452702424729747624),(18,16040878255),(19,856725236946700783730016108570),(22,999899732926054497),(23,139104530112690),(28,1071985919098216587),(32,1058442681200550027),(34,66498041301226114029617291),(37,4807475826508591366795195292188810),(41,41875611089512437483223249263768363067),(42,9298023770805032943675),(48,2810224689523245672123223855806875402914209851),(51,8781474434586324058281),(52,2687563779800355279991014479873412449522114590),(60,76171219038350534145310920),(61,981886983817895994),(62,5111768930616322896549108792123418),(63,16443482301),(64,873791246241448070),(65,8191219160470609019014),(71,828762948696940718),(74,9335052420824926757018),(75,37782510941179012280967216),(76,4169256925423617753102),(77,1085468127255675049),(84,132506923163821),(88,27917541402),(89,133603750527158),(91,8080601748622762098766),(93,76473450479738993235148974),(95,139102986346675),(96,878304192523108507),(97,8043694749126906568850),(98,8458230325794783856397525666996250),(99,16175055023),(112,264943047090355745753311600671),(115,50183184638744970034666555133953040410),(124,626470506440742849764356899020),(126,94907281256061970101428255),(127,94906506713487256108621874),(128,873792345753075846),(129,873796743799586950),(130,124804368777350),(131,138553297944777),(132,8781708621766947348622),(133,1094477526070542490),(134,873793445264703622),(135,873797843311214726),(142,8412544060560386654376),(144,122060556427418),(145,12483239994),(148,95668787273862),(149,100066833784966),(150,1139516820879220912),(152,5132051341127332960464877859037358),(153,5132051337498636936644635561001099),(162,2150183021712667094620374800023562),(165,10552519497145680912398),(171,837765199746654346),(172,1053937981860438154),(173,1053944578930204810),(176,34156102417216046910095377),(177,4464548965583463874585),(184,106394770266998495654314081),(190,4746623651378051235136907747491899),(194,71939720181063231424790694),(195,1103514965451964596),(199,71939498851661743459262606),(205,15235211402),(206,18777373889419200718953653516160606242),(207,8929061902373466005673),(208,8892195431974849200280),(209,106115153985583),(220,12765561280206010277919),(221,157235464626193),(222,111527207249060129654824974),(223,133052987965608),(224,1245208),(227,10588845479508283187231),(228,8855301948225745174700),(229,414381199000559647),(231,36272091640008663909163026),(238,134156727894211),(239,837769598330101906),(240,1785946),(242,475416733263834005107278045214),(249,103916131229862),(262,36269877760486248263516184),(268,1089970077414260857),(276,1982585),(279,9298154428528057761936),(280,58034269197245361615757342),(283,4746623651377128834845438789419055),(287,1288149350664855583),(290,9664520208),(292,3205006987011381251101328037863471),(303,31738103154494604124217358),(308,4169432579004432842800),(311,355821206282387470),(312,58639839069355527435075730),(318,34458075586179676921987090),(326,139103590629532),(328,1771099123350428139534),(329,106695747230688207818055711),(330,80273610948729),(333,8892357580805304238225),(334,9335137998014745559241),(335,819735405792379001),(336,8781708650906891436236),(337,8458542304514273427586987711750170),(338,1085498367919333552),(343,10201538649),(352,981897982156300426),(355,3357600188380226125855),(356,307042076882487431396084695084),(359,1071985919098724522),(365,106115153797167),(369,9298140903433980289121),(370,936862535504150670),(371,1139516820946280621),(379,279805582076014257052965920785),(381,102816619511962),(384,8892357580805304344770),(385,8412670175645416308881),(387,4169401060405050335258),(389,153),(392,117112015798416),(394,12765628834750780817487),(398,86447494243346119557873678),(404,1135040712465129650),(406,1103511116020621519),(415,436899746758778906),(426,626465065573366618506594238632),(427,86446239810705911779287071),(430,36574175444400738629328943),(437,13023946313720624701465),(440,8855121755856232390735),(441,9335079443522806939842),(443,648571126053855247),(449,138553297944732),(450,34155991763780352464134191),(456,1080969473349263407),(461,12987052816778924785689),(463,1917155),(464,1982691),(480,4464621021529241034799),(485,8458074324795364698291946002014234),(490,2064508),(492,7342811698354348181614135569932316),(493,138554573168781),(495,8855364980473217097809),(501,277331515939597768003812868140),(502,133605830836371),(510,626464157734965955508469891089),(511,1080994218401956012),(513,1135039063399170220),(532,4612203982417885093917),(534,9297996769552193486898),(537,1071953480082833547),(543,12987588805061992259676),(548,1080977169931051089),(549,12617998483),(550,138554908508340),(554,837753100084912186),(558,4612231007314788229180),(568,133605831188693),(578,1085498367919128744),(580,15089887040847405711394),(582,3514655),(583,3547451),(584,3579064711052628901902),(585,3481903),(588,1687630),(589,1441187618846318617),(590,3023135),(595,1876089),(600,14942313105852063088706),(601,869297544769192109),(603,9298212957725321977899),(604,2398346971951317467150),(605,122060556427459),(607,76473450493232199058694301),(608,3579078226249758760989),(609,589316285113278448538756702378),(610,16980418748),(611,3383611),(612,3416379),(615,1053911039865626720),(616,711649014735487006),(620,133605830877331),(622,106113408958480),(623,80273610948710),(625,1982659),(626,1080944184179867760),(627,15052993570294320398402),(628,133605831123122),(629,32340942606690650868105230),(630,3481935),(633,3383643),(635,264948790484262715057731133471),(642,1099011914909311159),(643,242),(645,3383659),(646,3416427),(647,8670811988390934077609),(649,91277847339953085844078623),(650,12953510062),(653,4169450606599229603919),(657,71939794188743398680805580),(658,16913424579),(659,80273610948728),(661,1099011913835569335),(662,7121276478999942758446),(664,4612208489316651565116),(670,12550856883),(672,8892402621749313249456),(673,1076485117055426698),(674,12214992912),(677,8633923006042299809964),(687,702645111263797276),(696,810742502202212376),(703,539798683541831705747122258066),(704,12215091228),(707,2951834876848101343246),(710,138553096110173),(714,927825092632322126),(715,1135026960918650973),(734,927821796849270862),(736,837768498281513018),(737,864771402066083904),(739,16309330130),(741,80273610948704),(743,2213875024314985824270),(744,9335079443521531822237),(745,1032515441575152628765896966170),(750,1135006073687965820),(753,121508585685149),(755,1425454),(758,12483739706),(760,3416445),(762,14631223386),(763,1491040),(764,182),(765,16107618416),(766,157786428866640),(767,138550679928935),(772,1135040711928217778),(792,13825917006),(793,12215107614),(799,292766964886265882),(822,98967590600800),(837,103366643826827),(843,32342160285471891861512206),(851,1966192),(852,3383583),(853,2629919),(854,10201383001),(855,1085496714558021771),(856,157784281153584),(857,157236270161951),(858,1288149352678932600),(860,96),(862,3547457),(863,292764765326139406),(865,1094498968359362743),(869,1294366),(870,1589803657770450970),(871,1080943082252017745),(873,436897547735523354),(874,991328),(875,130857723322563),(876,1917034),(878,3547423),(880,1441214007528063023),(883,1523770),(886,1572928),(887,1288079525166702606),(889,14630723674),(890,71938244396500787288752267),(892,122105197422654854925770786),(894,1139543212648366288),(895,1062978718233223343),(896,216198623187427342),(897,292766964349394958),(899,72543149884007797647204366),(902,3514721),(906,157786428899408),(907,3121473),(908,414381198463688735),(910,27808651491857247890653210),(913,1085473625686343855),(914,3579082724901046706193),(915,3416411),(916,3579082731499056226335),(917,1026919682631098536),(918,139104530219221),(919,1134992872366907451),(920,837755299443515453),(921,837756402579324955),(923,3481969),(924,1071985917487980717),(928,175934544551992),(929,1053944579064004651),(930,10552249228936069210159),(932,1071985919098314891),(935,1139544862318485724),(936,711647912404574223),(937,562982392370028573),(938,1071960626908471438),(940,1085473625686335657),(941,122608029384762),(943,122060489121946),(944,133605361270938),(946,8892402629996992659656),(947,105565532823704),(948,1058442130840731787),(950,1292566082363932698),(952,1004401684494221390),(954,3579064711049407315982),(955,3579064710499651502097),(958,190771777732696),(961,8966176068551893532811),(962,1585333595798208537),(963,228704928890968),(965,4612172457769041354808),(967,1585329197751664719),(968,8191327261709099925698),(969,1585329197751697487),(970,111225344855148633803726895),(971,828762948696916136),(972,190771777732688),(973,29319845736436971480768543),(975,15772401871),(977,12765561280205473407007),(978,8191309247310187774135),(979,1135040711928479954),(980,1441218405574606873),(981,16175161566),(982,1949915),(983,8892393622247982104776),(984,1288072926217846801),(989,138554908508349),(991,1094477526137757862),(992,9335124487215729164461),(993,1441220604597854264),(994,1441220604597854256),(995,105565398483100),(996,138553431392334),(997,1139539913106366621),(1000,1094498968963309715),(1003,1094478076094898330),(1004,1134990677303369817),(1006,8965959894120512471208),(1007,8892389112049942503569),(1008,1589832798117167152),(1010,995415378108162204),(1013,133605830336563),(1014,977397680795017373),(1015,1949903),(1017,71032730835103358228185226),(1022,1134963187700703323),(1025,626466576841461225469494444186),(1027,9003105614084372316335),(1031,133605831172274),(1035,623994324130717185555184304282),(1039,927828394320977935),(1040,13577312602188029493265),(1043,16912924796),(1045,1089970077414260850),(1046,98967590600824),(1047,73147133340642768407642226),(1049,71939498793112749145948328),(1050,810742502202261534),(1052,1135040711928258738),(1053,102816283992218),(1056,1139543212648366256),(1058,16175194339),(1060,36574175493945280184918033),(1061,76473265980763713637466300),(1063,1067475718978773158),(1066,12765628834750780792858),(1067,9298140884736309698590),(1069,15772401839),(1072,1004386286297628761),(1073,9298086833846011830353),(1074,71939831077705953421156518),(1076,4827778044664619290737872855204008),(1077,68613661539609205741576364),(1078,981899631557959818),(1080,581899224122280501407271682186),(1081,1071985919300157646),(1082,132507124932784),(1085,13355924648408021327914),(1086,981871590655615114),(1087,589328374592853540312551121064),(1093,564566551271195428713596698780),(1094,8965959894120512495790),(1095,124806650757288),(1097,869297544769167533),(1099,869298094524981417),(1102,1094478076094898346),(1105,594283158688024219005331275946),(1106,1058470170803429546),(1112,828762948898177171),(1114,981870484633411611),(1115,10552519480646496935950),(1118,3948017612972643278879),(1119,1139516821147631786),(1121,623989185088899911247272476778),(1122,1982560),(1123,711654509138894875),(1124,6862891406993494630427),(1131,1441214007528095791),(1133,9335147007963584495797),(1134,157235464757279),(1138,123315045737123898500644930),(1140,32342344752912628957028366),(1143,14020088509750865256508),(1144,1085497268340654256),(1145,1139543212648169648),(1147,1292559484488859662),(1148,8458542304514273450104985848602655),(1149,4612231007314721120316),(1150,794830952076878642830650073119),(1151,1071985917487882413),(1152,139104060121269),(1154,8892402629994106716329),(1155,10551947481162623344671),(1156,1032515441575152628214060523546),(1158,76169411027718040785748122),(1164,2398346971951317377041),(1165,292766964282286097),(1166,1876083),(1169,4612231007314788229149),(1171,1139543211641364653),(1172,8892402614602017669289),(1173,7158165463545855164550),(1178,1032515439619671655611617468447),(1179,1179664),(1182,1080962878159519856),(1183,9298212975316300472413),(1184,1049464069583937707),(1187,68915893003518413156712602),(1191,1139535513248047272),(1193,1139516821281767544),(1194,9335151511563211907253),(1195,1094498966950027442),(1198,14966112346),(1202,708167596529302829302966247448)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134c26a84c70545 0x1f421081910f8a 0xd841178069014e 0x3ac1184069846a) (w 0x1014034838306c2 0x134c354890681c7 0x6440db87c50bce 0x179c00f821a81d7)) (q (w 0x1e4421c8019039a 0x4d41bf832b0666 0x107c24282d1027a 0x12642fc80eb0842) (w 0x1f40538235020e 0x14c03480e3014e 0x7e11a8061080a 0x18617a87150f61))) (q (q (w 0x150200fc01f0dd9 0x1174333406985a2 0x7c32c861b046a 0x14c365401f86c2) (w 0x1b743d884dc80fb 0x191c338885509f6 0x179a071c0a706c2 0x6440e281b5046e)) (q (w 0x115c16d85f281d7 0x3ac03484090bce 0x15c27540eb8c9a 0x7140da85570bce) (w 0x71c483413f8322 0x10243c885e70626 0x18409f80690902 0xe0c1b080e301d6)))) (q (q (q (w 0x11c41bf80a7020e 0x7c029807d073e 0xb4416987ae80a7 0x11c4435872280fb) (w 0x2a4034837f019e 0xe0c16d85e7036a 0x7c35c85f9080a 0x7e1ea81e100a6)) (q (w 0x14e10d87eb08d9 0x85c22882e30cdd 0x24d428087928153 0x189c2fc80910b72) (w 0x2a433b86550d3a 0x191a054c01f06c2 0x1842aa40cf887e 0x156a071c66f01de))) (q (q (w 0x114433b80ef00c2 0xe3c36580a701c6 0xe0c2fc8499000e 0x2a60f083610152) (w 0x127c075c4c911f1 0x123c07e8436827f 0x215427b84fb073a 0x1e8a07ec0a70562)) (q (w 0x69417b41798f32 0x1a5404885fe82f7 0x64c3cd85ba8327 0x19e43c882f30626) (w 0x195c3348361020e 0x64e00f80a90d3e 0x16ec17980a7067d 0xd840c9838f0cf2))))) (q (q (q (q (w 0x195c00f869f0cd2 0x1df43d1401f8152 0x1e1a0c9c2b10153 0x189c33b85b9126a) (w 0x6de2678672832b 0x1fb20e3c15707c1 0x15436a41e7865e 0xd041b081e7032a)) (q (w 0x7c083838303c2 0xe0c076834880ab 0x15400f832f020e 0x15639485a8803f) (w 0x41e32c89070b59 0x166200fc01f07a9 0x656398823308a2 0x1c720f3c0910bf1))) (q (q (w 0xf041ae41e98466 0x1b2c45e86d883d7 0x7840f383610932 0x89e18981ca83db) (w 0xa920cac2170329 0x1f92117c3ef080a 0x72c3654231850a 0x1e4418981e703c2)) (q (w 0x1a1a11bc3610462 0x89c14e4285894e 0x24c00180010cce 0x17e436582850ba2) (w 0x7c1b0823703ce 0x1b32113c6b903da 0xbc1cb822d039a 0x1ebc1c082ed1096)))) (q (q (q (w 0x8c41b083ef00fa 0x58c0448572846f 0xa2e0ca85f908a2 0x8dc14583070d39) (w 0x1bb424c86cb116a 0xe3c00f8361051a 0x39c0a985e6846f 0x128c156849307c2)) (q (w 0x66c35987190d5a 0x1ca405385f90112 0xfbc11785230322 0xcfc1b8872881cf) (w 0x39c117c0a70112 0xd8424c85f90d96 0xa841bd828f071e 0x89c11b837d0902))) (q (q (w 0x78400f81ed0d72 0x191c07e85ac81cf 0x11c207ec6710cb2 0x6d40348381073e) (w 0x212c3b240698902 0x7b6118847300fe 0x179c0f682db01f9 0xe3c240836100d2)) (q (w 0x16b2034c01f051a 0x8fc4b285b90736 0x3f610b848d0e1a 0x132c07f82db0cb1) (w 0x4d400c85e701fa 0x73442080f10422 0xbc0e2822d129e 0x148c17683111096)))))) (q (q (q (q (q (w 0x1f41f787af0702 0xe3c240836100d2 0x1a6118801f051a 0x1ae424c822f0d95) (w 0x39c2fc806906c2 0x1ae2034c227071e 0x1a40f0407d8012 0x21d425f883280d3)) (q (w 0x9643ac81b5025a 0x179c131807c81fb 0x1a424085f901fa 0x7e00f822701ce) (w 0x16b4053845101c5 0x1f61b086770c8e 0x29c07180610489 0x3bc03e84990d96))) (q (q (w 0x39c034838f06c2 0xa4c1c9407d844e 0x198c2d5886105e6 0x7c03e86450cb2) (w 0x89c1c7806901da 0x15200fc0e706c2 0xe5428486dd0e8a 0x2442f3834106c2)) (q (w 0x7c35c80c70bf2 0x24c001405583c2 0x15435c85f900d3 0xdfa00fc01f0672) (w 0x5f202ac2810506 0xf7404880150022 0x15423987a50902 0xa0c13b80b3086a)))) (q (q (q (w 0x9ec13f827904ea 0x7e1b08217003e 0x2ac08040558dce 0x1f644e87d70076) (w 0x2ae05680ab0209 0x402059c1b70cf1 0xb3437f40e3829e 0xccc29540e785a6)) (q (w 0x178c1c140fd8656 0x3fe02a85f903b6 0x22fa0bec09f0521 0x1eba0dbc2470afe) (w 0x71626283ef1096 0xe0416682d307b9 0xdac06741ed8e5a 0x186432a86510ad6))) (q (q (w 0x1f5c01d889c819f 0x24c03f80830077 0x17e402a839f0a0a 0x2f210bc5f9011a) (w 0x141403f87d70076 0x85c1c7839f09b2 0x1f203fc5f900aa 0x1fc03ec24f0126)) (q (w 0x1fe2fc80ff00aa 0x2f606a86ab11ad 0x85e30c85a90ca2 0x89e02b822d0e05) (w 0x19cc2d6803b0332 0x24c00180830c3a 0x2442f3808d019e 0xd841c080e70112))))) (q (q (q (q (w 0x15403f87ab01fa 0x32c3eb40838bf2 0x17e402a8083049e 0x5540cd408381fe) (w 0xe0416982cd07c2 0x3fc2fc80fd03da 0x20c03e80cb8902 0x17e407f807f00aa)) (q (w 0x1f400385f880fb 0x6dc1cf84d880ff 0x1fc1c785e303b6 0x1540ed80ff00fa) (w 0x1eac098407f8bf2 0x76c45f81510906 0x20c2f180ca8107 0x1f402a81db00fe))) (q (q (w 0xa7a02ac5f901fe 0x2c00880150d86 0x1804321827b04f2 0x772005c01f00aa) (w 0x23fc210401584f6 0x9242d0401f87e6 0x1562d485ab0b6a 0x180c30686970b05)) (q (w 0x3043af407d8c0a 0x6e00d812a80ff 0x20e06a86b31191 0x139a060c11f0e01) (w 0x1f0a065c343068a 0x3d2067c6ef0d56 0x9f2023c065008e 0xd941cb40e78642)))) (q (q (q (w 0x22407940f585de 0x13c47b80d881fb 0x4ae20387ee81ff 0x1242098c00d0de9) (w 0x1c4115415185e6 0x2430e41b783b2 0x50c0e6821e8013 0xab404f858683bb)) (q (w 0x18120f6c3591006 0x148a041c23f0106 0x632115c3dd0596 0x10e20c6c481031e) (w 0x225a0c7c1f703de 0x8c13641ef8422 0x904011c89303de 0x1ec03e422f8236))) (q (q (w 0x62c00d818880f7 0x8c617f83968037 0x152a11bc36906a1 0x45c202884512ae) (w 0x29411b41d783ae 0x8fe2408002846f 0x906046809309c9 0x15f42c587a30b05)) (q (w 0x4441fd8484848b 0x120443f8868848f 0x8be107822e8493 0x69c0a382430985) (w 0x22920a3c4811126 0x1d3a0a9c2bd02a6 0xc141808373065a 0x23cc09c86fc84c7))))))) (q (q (q (q (q (q (w 0x9f63f0839684eb 0x23ba13fc51b0b59 0x246a145c2670e2e 0x1a542c88555047a) (w 0x9fc2db423d8c42 0x16b41c285a284ff 0x16b442b85b70b52 0xa4e42b85ac8523)) (q (w 0x16ec2d581990515 0xa2e2db85ad0b46 0xa7e05c80ad0b19 0x12040aa8749102d) (w 0xa8e16d88c48543 0x51c0ed82a58bce 0xa8e0ed82a2854f 0x179c011891d105d))) (q (q (w 0x7440ec81db0546 0x113c009402384da 0x6b403340139056 0x7440ed84810026) (w 0x76c0118221054a 0x8440df4013854e 0xa9c0e881db0026 0x8bc092811c8027)) (q (w 0x4c10284b30a2a 0x19e28282188047 0x45408d83af0752 0x4c01184b30d0e) (w 0x46403386868047 0x84410783a9075e 0x9ac11240678046 0x83c0a382490e56)))) (q (q (q (w 0xb6c29641158422 0x46e108820f0cda 0x35c02b87ef0c8d 0xe741e785110dba) (w 0x2cc22786750c12 0x16b40a0809f0902 0x251c06d80210ce2 0x8940a68211041e)) (q (w 0x19c08a811b0486 0x21f2010c0230026 0x1a2c1aa847f0bc6 0x83c4a380db02d6) (w 0x46c12182250422 0x8c0098067022a 0x2cc24280208167 0x8940b2816b0902))) (q (q (w 0x19c08a811b0486 0x68c01182110026 0x8c03381150bce 0x111c11440138026) (w 0x1fbc005402188f6 0x61c011c4810f5a 0x11ec23f802100cf 0x6436b815a8043)) (q (w 0x49410884330312 0x472059c481035a 0x36e240883304d6 0x2cc06d83870519) (w 0x8412b825904a6 0x5400c40218026 0x6b40928211033e 0x95c23a825301b6))))) (q (q (q (q (w 0x21242b840db875a 0x6cc109893d002e 0x20cc08e8191036a 0x112413e41158902) (w 0x24ac3b4805f0237 0x6cc0c883e70126 0x7c44aa88b1025a 0x4c01080db0e46)) (q (w 0x83c10280bf06c2 0x17c0268706828f 0x51c2db82410ed2 0x255406e812d0366) (w 0x8406d872303e2 0x81405f83610026 0x8140ea84e3041e 0xa04451405f841e))) (q (q (w 0x51e240827b04ee 0x1b40fd84730095 0x22c04380f300e2 0x8a2025c92b03a6) (w 0x83c39183f511b6 0xeb41f381ef022a 0x1b6010801301b6 0x1d2401980d101f9)) (q (w 0x111c0fc83a1114a 0x1c606e848108fa 0x7ec066809d01e5 0x1c606e807108e6) (w 0xe841b081530235 0xffc03881d5017e 0x51c025819100da 0x17c09387230306)))) (q (q (q (w 0x454107812d0366 0x36c1d683e703de 0x1c8c35380210026 0xf9c1d68115041e) (w 0x4c01080db03de 0x11cc04280448097 0x4c4114843709d2 0xe7c08b8011001a)) (q (w 0x62c06f80f307ee 0x11624081a702d6 0x37c022838d00c5 0x12040d3816b0316) (w 0xe7c26c8228808b 0x62c0228059052a 0x5ac10981ff024e 0xb9c0d3884f07ee))) (q (q (w 0x8624080210096 0xbcc06b88610bf9 0x166432a80a111d2 0x11602680ef00ba) (w 0x12e28d83b302a1 0x12c43080a702c1 0x1661c686548097 0x16e4022855b0096)) (q (w 0x1a640c5804d01be 0xfdc0b5869d0d26 0x184424083e707f6 0xb9c10981a70026) (w 0x19c23d40458042 0x95c022847f022e 0x37406a85b8808b 0x156c11885090dba)))))) (q (q (q (q (q (w 0x4b439181b30d3a 0x840f7882d041e 0x36c059404b808a 0x111c283405d92a6) (w 0x20b4025836108fa 0x4c022805d03de 0x3942cc404b8042 0x12c05380a50b72)) (q (w 0x17e01080130c22 0x3b41bc886107f9 0x1664050804a80c7 0x199c1c585b900c6) (w 0x6cc34e855b00be 0x83c09687230322 0x11402e81ef105a 0x8600980210c22))) (q (q (w 0x162022c3870ccd 0x16e4053804b80c2 0xd9c07780e50ab6 0x1a8c0098611008a) (w 0xd9c02540598042 0x11402c8599014a 0x4c30880210d46 0xe3c2dc404b8ab6)) (q (w 0x10ac0e7404b8096 0x1304298806b0646 0x3d202ec23b06ce 0x1a8407385d30a02) (w 0xd9c342806b0852 0x72c0e680a50476 0x1741a2838d0caa 0x3c42dc842d0af2)))) (q (q (q (w 0xd9c0fe804b01d2 0x1a8c02280590b32 0x11600986110042 0x20d405380610ee1) (w 0x149400c4017802e 0x6b40928211033e 0x20cc2e382288097 0x5c0dc81b30626)) (q (w 0x13fc2798481106a 0xe3c2b88347072a 0x84c142811c802f 0x17042ee8367002e) (w 0x1ca436540178096 0xe3c0448045055e 0x1ddc3e4404b8bce 0x1f642dd855d014e))) (q (q (w 0x163407680e501de 0x841a5804b06ce 0xeec305404b8bce 0x644307875b1042) (w 0x3bc13687230a8e 0x1cdc00b820f04a2 0x184c1b383950a06 0x179c01080450096)) (q (w 0x4c04140178026 0x142436e834b002e 0x12c3098367072a 0x5e00985e70042) (w 0x12c00b838f0b41 0x22422a40178026 0x5e009804b002e 0x4c2f381230089))))) (q (q (q (q (w 0x7fc0a483288097 0x45c240818d0316 0x9b411481a70232 0x8402284810eaa) (w 0x11a434a4059834e 0xbb422d842107ce 0x17c427f8397072a 0x1b2c377849f0d52)) (q (w 0x17622881a70902 0xd1c36780f10ae5 0x1aa427f8397072a 0x13402e84510dde) (w 0x84022838f00b2 0x5c202ec38f0d96 0x3b435484ff071a 0xd9c2c6831d01de))) (q (q (w 0xe3c010801300ba 0x12c02c804d0696 0x2572009c5e7002e 0x4c022801788a2) (w 0x191a009c6b902ee 0x4c28a4021871a 0x20cc0928184808b 0x91411d86688097)) (q (w 0x1324393821b06a2 0x16645a88b7093e 0x4c2f382db0041 0x101c24c4013800e) (w 0x59c22540218906 0x24242dd405d836e 0x1aa406b85ab0afa 0x127a02fc4d309aa)))) (q (q (q (w 0x186c31480d71212 0x17c13285a30b0a 0x41413c86c280bf 0x227422580638202) (w 0x1742a186c280cf 0x17600681b700ea 0x1d0405b82070039 0x1aa448484d30c8a)) (q (w 0x195c2d480d5093e 0x27c11686190b12 0x9340ed824b121a 0xdda035c013022e) (w 0xc0c14f828b067e 0xcf402f82e505da 0x43405c803d006a 0x81c13c843d0126))) (q (q (w 0x1e5c361843709d2 0x103c20585e7073e 0x444116805d00d6 0x92c486809f0232) (w 0x4c08b824d03b6 0x201c094405f8122 0x44c0fb81f3002a 0x179c3cf8216802b)) (q (w 0x1872012c025073e 0xe442a885ad1232 0x179c20882e50606 0x11d4001813307c6) (w 0x1b0c21b833d075e 0xd4130802f004a 0x4c00880ad007a 0x244010805f045a)))))))) (q (q (q (q (q (q (q (w 0x27c0ed8483002a 0x2f42f340158446 0x139426885bd081e 0x4c04f80150b86) (w 0x8b4241805d0042 0xc3a840158122 0x3fc2a440038972 0xc0c1c880030b46)) (q (w 0x13a41d7833d05ca 0x179c20886c3086e 0x443c1814f073e 0x5040318037007e) (w 0x17400980150216 0x120c0488021045a 0x19a001c09303b6 0xe001803b0126))) (q (q (w 0x19a008c40903ad 0x101400f40138076 0x7e204823e802b 0x512010c0d306ad) (w 0xdcc0f6402581f6 0xde20280f8806b 0x13c0cb86b101ad 0x1e0228006807f)) (q (w 0x13402b81090bcd 0x1a0c0058478808b 0x812026c3af075a 0x21cc007404f8182) (w 0x16ca007c48110e2 0x1762c886950ea6 0x1c185838f01ed 0xcec101843a80bf)))) (q (q (q (w 0x14c49f867080c7 0x17c410e84b70286 0x14e06b849f0992 0x19e049808d0219) (w 0x14a035c07d0b41 0x1cbc02a88b5073e 0x241c3858d00d6 0xe341c780070bce)) (q (w 0x1a64105857480a7 0x2410e82650286 0xf9c1ec4055800e 0x154116823308fe) (w 0x1aa4264850d09a6 0x1ec45a88b7093e 0x240118387071a 0xda40f44055800e))) (q (q (w 0x168446381430562 0x16ac2d685b50afa 0x154029406b8b52 0x1c2f3800900d6) (w 0x14e1c68387071e 0x1562d687850b71 0xac411b84f309fe 0x15f41b485a90b6a)) (q (w 0x42a035c5ab0b5a 0xf4404f86330282 0x9fc1dd85b280db 0x1c62db85b90b52) (w 0x114c2d180070b3d 0x1ee23f822d0f52 0x9c158806d0b41 0x1c41f785b500d6))))) (q (q (q (q (w 0x16e41a3807b07ce 0x13fc35e84f30a16 0xda42d480550a12 0x9e2d585ad0afa) (w 0x18cc00389230b45 0x9c2dd83690b72 0x16b42be838d0046 0xe3c2b083870b56)) (q (w 0x108443683e0804f 0xfcc0a486af0356 0x8d447e87c480ab 0x8d409f86ee80d7) (w 0x10844a0841c80db 0x1c616783f10456 0x11c21684510479 0x179c00380270052))) (q (q (w 0x62c06881df0616 0x1401c87490542 0x5bc0b9816b0fe6 0x100c18783db0222) (w 0x1cb40e68023071e 0x148c18b8435066a 0x1204144838d070e 0x1614384e900e6)) (q (w 0x10b4228805d0dcd 0xcc061802981a2 0xe3424083e50fe6 0xa201cc387071e) (w 0xe40ab87490062 0xa60bb838f0902 0x16e42d0820b0f15 0xc62b085bb0526)))) (q (q (q (w 0x6c409282010031 0x76c12e80290bce 0x1cb41418023000e 0xc5c21a8335039a) (w 0xfcc00784e900e6 0x12041448523000a 0x162fc8387071a 0xe5c21f82ed00f1)) (q (w 0x1a541b381928053 0xe622880170d5a 0x8d401483cb0a01 0x199c3518367014e) (w 0x126436c86e70072 0x22424086cb0dda 0x17e400381db0d72 0xa24143838f071a))) (q (q (w 0xc5c21a843d09d2 0x163968387000a 0x9c2f3805700a5 0x159410586108053) (w 0x157404b854e8073 0x168a023c5470a92 0x16ac2d085bb012e 0x15ac1b4816280a7)) (q (w 0x191432386550b12 0xc2c2f380290012 0xa60038387071a 0x6a02ec38d0c61) (w 0x6e240800f0292 0x198c307806d0c49 0x15c31840738d3e 0x1ee00b866680f3)))))) (q (q (q (q (q (w 0x1e9a03ec1db0bf1 0x19ca043c0050676 0x1c0d0408b80e6 0xfb204bc30b071e) (w 0x1212042c08500de 0x120408883fb012e 0x29c03d4097810e 0x50c02b85cf013b)) (q (w 0x1b9c24c86d90d96 0x2962f3847f045a 0x1204147829b1251 0x1c10a811c815b) (w 0x18e422886428167 0x2cc02f80ad016f 0x12c18580a507f2 0x13400280230902))) (q (q (w 0xe1c1c68427010e 0x17e2fc8097071e 0xe3c0e1808901ed 0x22405940a5800e) (w 0x13402f80a5015b 0xe341c38427010e 0x38202fc5f9012e 0x126436c86cb0332)) (q (w 0x1c00486a70dce 0x1b2c163807a812f 0x12c0c886ed0dce 0x1c24080970bce) (w 0x5f406840a58222 0x6640ca814300ae 0x1b9c24c86d90d96 0x1c004822d0d4e)))) (q (q (q (w 0x12c0d780f68167 0xffc16a80b30bce 0x1204052822d08fe 0x109c043804d0046) (w 0x1c02f8387071a 0x2240428111071e 0x18c0c4404b800a 0x96c0b681670052)) (q (w 0x25a014c481045a 0x21443285e70166 0x5d40b7808900c6 0x12c056802908fe) (w 0x14011838f0902 0xe1c2138087009a 0xa62fc805f071a 0x1b4a01bc071006d))) (q (q (w 0x114417980a70d5a 0x1b9c24c86cb002e 0x1b4a00bc6b90d4e 0x12743ca404b85e6) (w 0x3d40ce405f920e 0x134c27f84190936 0xbcc25186a90e6e 0x12c1a186b500c7)) (q (w 0x15e414780a7052e 0x1a1433386270d3a 0x16e432a86110c82 0x1ae400b86430bae) (w 0xdc29183e70112 0x1c240838d070e 0x24c0404017871e 0xf740b382b7001e))))) (q (q (q (q (w 0xa0416783f508fe 0x8c2fc84d9002e 0x109c0268029000a 0x12041c68387010e) (w 0x1436185f8800b 0xf443e40058676 0x534112824b0e72 0x20ec1c783870902)) (q (w 0xe7c002888f00fa 0x6c1cf400f800a 0x14447838d034e 0x160200bc387000e) (w 0x174c2a2823b01de 0x29c003836700c2 0x17b4377849f104e 0x15c2fa80070bee))) (q (q (w 0x1c1c78633000e 0x5c2f38631070e 0x6e003800f071a 0xfcc2fd879300b9) (w 0x13fc10f814107c2 0x127c35482ad0992 0xe3c240814b00b2 0x1e41c388b50b1a)) (q (w 0xe7c2fb85ed071a 0x1444780170bce 0x1c007801b039a 0x5c1858026802f) (w 0xb041f0839e802f 0x3440b481750092 0x1dc037801704aa 0x120400d81df001a)))) (q (q (q (w 0x223c0118387071a 0x36003800f000a 0x95c23f83f7073d 0x144478023001a) (w 0x180c49a8618801b 0x15442248046802f 0x16441b480a88037 0xe7c3e087cb055a)) (q (w 0x1ae4240834708a2 0x91c1ef40278046 0xda40b680a902f2 0xfdc156859908fe) (w 0x9c1cf87c10f96 0xe3401186b90902 0x1b2c1c3807b0dce 0x112013c1c1071e))) (q (q (w 0x15ec036806b0322 0x15ac2b3856d0aca 0x6a42ae40298ade 0xde02b80510bce) (w 0xbb443182f31185 0x29c03580370b0e 0x6a42a840378322 0x1aa408387b10bce)) (q (w 0xdc33c87c509a6 0x6a01bc191014e 0xd9c02a81a90e4a 0x2430e86290bce) (w 0x64447f82ad006e 0x1ca00dc3c90902 0x179c1b380550f26 0x1204004861d0c52))))))) (q (q (q (q (q (q (w 0xd0c1648062806f 0x13fc3c78793068a 0x1be40bf40478d52 0xd141a183b90962) (w 0x179c176839905ba 0x22c02a83f311e2 0x176c3448695008e 0xf240ae80f500da)) (q (w 0x13b424980a704de 0x134c24d84ff0946 0x11e02286ef0d52 0xac3cb81770049) (w 0x81c097819b039a 0x1f14067821d0436 0x11c3358679046a 0x134c27f80370936))) (q (q (w 0x1bbc24f86a90992 0xf240ae801b008a 0xe3c013839f0052 0x29c240838d070e) (w 0x195c00b80b08037 0x9c053801b0c8e 0x1f7c2a34017871a 0x1e4c17682f50c1e)) (q (w 0x1b74010401b872e 0x1140d48546804b 0x179c24080d90376 0x6c28486dd004a) (w 0x181c301861306ce 0xe1c013839f002e 0x5e1c381e1071a 0x16ec14981e50b41)))) (q (q (q (w 0x9c1c780170b5a 0x342fc8089070e 0x36002888f001e 0x1042fc819b0009) (w 0x1efa007c00d035e 0x5e092850f026e 0x1544339817b0c0d 0x1964323861d0cde)) (q (w 0x1ab43bb401b8b5a 0xe3424c80a705ee 0x78449b86cb034a 0x1b9c353838f070e) (w 0x22400b801b0dda 0x341c3838d0bf2 0x2412007c38f001e 0x49404d801907ae))) (q (q (w 0x17e40d8827b0902 0x3e002800d001e 0x81412e84310e9d 0x44409a813d0f7e) (w 0x42c04980aa802f 0x107c130825d07ae 0x8c24080171082 0x5e0068111000a)) (q (w 0x66430806d0fb1 0x15c00c809d0ee9 0xc400dc4990dce 0xf9c1eb889d0d72) (w 0x242408841083e 0x1ae400d86ca804b 0x4f41e187bf038a 0x2400b8025026a))))) (q (q (q (q (w 0x9ec1c3838d0bf2 0xc2c2f38005001a 0x14a012c38f001e 0x1ae4218874f0036) (w 0x179c004888d011e 0x17e409b81910616 0x8c1c3838d004a 0xe3c0078005001a)) (q (w 0x218c11a8038804b 0x1ae401886bf0e06 0x4dc0e1888d103e 0x1a52013c30b0322) (w 0x165c22886f300da 0x1b9c02b8019072a 0x8435484ff0932 0x5c44e86b90062))) (q (q (w 0xe341f383d7004e 0x2413a830b070e 0xbb41c7800f0bce 0x5e002800d004a) (w 0x120421081390839 0x6400b85f88033 0x5e006802505da 0x2640f583b50d25)) (q (w 0xbcc0cc805704d2 0xe41f3805e8033 0x13c21881db08f2 0x6640f08019040e) (w 0xe3424c80570d4e 0x1ae40048023070e 0x17e400b830b000a 0xe3c365800f0bce)))) (q (q (q (w 0x16dc1dd85b88033 0xe1c1c685b30522 0xbcc3534021871e 0x2435c801b0932) (w 0x55401e83e08013 0xa2420180090f06 0xcec0cd8439089a 0x4441c3838d0902)) (q (w 0x179c18580190042 0x5c2fc800d001e 0x76c004400d800a 0x17e400c8021001a) (w 0x3c18585e7002e 0x141cf8387071a 0x2600385f8800b 0x1ff43794005800a))) (q (q (w 0x312006c59708a2 0x218422a87d90146 0x1aa427f83950abe 0x3e2c68083093e) (w 0x9cc190823907d5 0x23bc07a88bd08d2 0x16543ec8413069e 0x10fc14c886108aa)) (q (w 0x17c4393833f072a 0x35435484ff093e 0x10c068809f001a 0x66c36580f7001e) (w 0x111c292808d04e2 0x10ec21e81f503f2 0x22419d818f0872 0x1ae42fc800703aa)))))) (q (q (q (q (q (w 0xe1c1c78023000a 0xbc44724005871a 0x16e2006c3950732 0x2272007c5610416) (w 0x120a00bc03b02b2 0x7c33b4019800a 0x141a00cc0930032 0x3ac283401b901e)) (q (w 0x8618d8506803f 0x141a011c42f0a0d 0xc5c2834025888a 0xa63b08506804f) (w 0x141a015c6c30a0d 0x13a428340318f4e 0xe63ee8506806f 0x141a020c8390a0d))) (q (q (w 0x1414283401d803a 0x11644e85068087 0x141a023c7bf0a0d 0x1f4428340498a4a) (w 0xbe01785068097 0x141a026c1330a0d 0xec283400b8016 0x4600885068077)) (q (w 0x141a001c0030a0d 0x5c28340138026 0x160028506802f 0x3da00cc0190a0d) (w 0xc0a027c089000e 0x9e41728027804e 0x11442934051850a 0x1d4028805b09be)))) (q (q (q (w 0x852028c04f0126 0x1d413c8081021e 0x14e0448093000e 0x4ec10a89010081) (w 0x1d9c1ff81c900ca 0x103c20382e1073e 0xaf415a805b000e 0x9c17540338066)) (q (w 0x2241c682790066 0x14c027805b0402 0x1ae2013c28500a2 0xf4049838d005a) (w 0x24c013892b00a2 0x17e419e807504f2 0x1eba013c5f90122 0xa1414d402d850a))) (q (q (w 0xf6142888a8067 0x98a01ac2850069 0xa140264041850a 0x19042288636809b) (w 0x1160648044809f 0x32a028c76d01a9 0x13c0064053809e 0x11602282fa801b)) (q (w 0xe2405a802706bd 0xaec01440278576 0x2bc00387c6809f 0x1e2fc8027009e) (w 0x9e0de825f0835 0xa009c01d0025 0xde403f4003800a 0xe7c018401d8976))))) (q (q (q (q (w 0xbbc1b783968063 0x1224029800c809f 0x36106804f0412 0x31c0208015038d) (w 0x1400382b907de 0x19542898698802b 0x1400e80488083 0x1060208610803b)) (q (w 0x12637380a703c1 0x1a8c2cc83790241 0x13e00280a1013e 0x8434a80950e65) (w 0x13c002809f08a2 0x12606980490dce 0x14027c0930001 0x11fc01180ba80a7))) (q (q (w 0x156a011c3ef0e9e 0xb401f80338066 0x11fc14e8025045a 0x190c1f780230e9e) (w 0x21ea011c0050bce 0x1b643a18041076e 0x128c28684930046 0x19540058907093e)) (q (w 0x4ac2f386670d26 0x9a011c005018e 0x195434e819900ae 0x9400c85e6804b) (w 0x195434e869305e6 0x1403440198cee 0x1a8c2fc80230cee 0x19ba011c6e70092)))) (q (q (q (w 0x962288005009e 0xb2011c5f90046 0x9e00283ef053a 0xa7401382ed0069) (w 0x77400d4027800a 0x1324013839f0db2 0x8402b80d7093e 0x179c069801d0932)) (q (w 0x6a013c005018e 0x12c00380930206 0x101c00a839f005b 0x56069801d004e) (w 0x5600a80250031 0x1e003819b0059 0xf54069801d002a 0x17e401180490dce))) (q (q (w 0x127c00f8676802b 0x184433382350d66 0x23ec36a4019802a 0x6437386f3046a) (w 0xafc0184019802a 0x942cc852706ea 0x23401481210126 0x284002809f0042)) (q (w 0x54373801908ce 0x4bc0af800c803f 0x13fc10d87c503c6 0x127c35484c909a6) (w 0x8d406a863f00a2 0x360fe85d70d0a 0x7400680070ca9 0x7c012867701a6))))))))) (q (q (q (q (w 0x17e400c80150dce 0x1424140078dda 0x5600287aa801b 0x662f3800510b5) (w 0xe2000c0050001 0x5dc00b400582ee 0x7602685e6802f 0x1b2a00fc0e30bcd)) (q (w 0x17e40488009000e 0x600085ca800f 0x1a010c24f000d 0xac00340238a7a) (w 0x160028006804b 0x1a013c043000d 0xec0034029808e 0xb601e80068057))) (q (q (w 0x1a008c011000d 0x5c00340038006 0xc64938006802f 0x1a00ec01d000d) (w 0x114003401f803e 0x1e0098006806b 0x1eea000c0010a4d 0x7c0158035003a)) (q (w 0xdc049808d0002 0x641cf8023004e 0x1a000c1e70bf2 0x3e103800f044e) (w 0x4e00188dd0001 0x1b8426986a90d96 0x1bb40cc800f0002 0x5400080030d4e)))) (q (q (q (w 0x50401a400f8bf2 0x44408f82610302 0x1401480070226 0x47c01440058002) (w 0x664370817f040e 0xcc21240078002 0x65c014813500a6 0x99c01682070322)) (q (w 0x8b4010847504ca 0x6c0058031002e 0x211400886b9004e 0x401786a7001a) (w 0x134c37680070046 0x15c25186a90926 0xc000800f0026 0xc52003c6cb0bf2))) (q (q (w 0x6c189861b06ce 0xe7c0018023004a 0xf54007861d0c46 0x4c24f8727000e) (w 0x19c00b400b8bf2 0x81c132822d0056 0xc0008057000a 0x1aa426984a30926)) (q (w 0x1c007800b0026 0x17e404886cb0bf2 0xb6400185f88003 0x17e404480090002) (w 0x16e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h75 h80 h95 h107 h112 h115 h124 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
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
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u75 Z1370 75),Z2804,Z4052⟩,⟨Z472,(R u98 Z1731 98),(R u127 Z3260 127),Z4146⟩,⟨(R u82 (R u65 Z862 65) 82),Z2040,Z3759,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2377 u112 112),Z3944,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z141,Z1478,(R Z2909 u128 128),(R Z4073 u115 115)⟩,⟨Z621,(R u98 Z1829 98),Z3463,(R Z4165 u124 124)⟩,⟨Z924,(R u34 Z2119 34),Z3832,Z924⟩,⟨Z1200,(R Z2538 u115 115),Z3965,Z1200⟩⟩,⟨⟨Z244,Z1527,Z2978,(R Z4099 u124 124)⟩,⟨Z668,Z1900,Z3553,Z668⟩,⟨Z1023,Z2223,Z3899,Z1023⟩,⟨Z1226,Z2664,Z3986,Z1226⟩⟩,⟨⟨Z346,Z1552,(R u59 Z3080 59),Z4128⟩,⟨(R u80 Z804 80),Z1987,Z3632,(R u80 Z804 80)⟩,⟨(R u18 Z1087 18),Z2329,Z3919,(R u18 Z1087 18)⟩,⟨Z1286,(R Z2750 u125 125),Z4021,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1406,(R u127 Z2841 127),Z4058⟩,⟨(R u107 (R u75 Z548 75) 107),(R u98 Z1739 98),Z3328,Z4151⟩,⟨(R u18 (R Z900 u2 2) 18),Z2047,Z3764,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1177 u95 95),(R u127 Z2422 127),Z3949,(R Z1177 u95 95)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1497 u95 95) u125 125),(R u59 Z2915 59),Z4078⟩,⟨Z646,(R u98 Z1841 98),Z3488,Z646⟩,⟨(R Z966 u115 115),(R u98 Z2145 98),Z3861,(R Z966 u115 115)⟩,⟨Z1211,(R u98 (R u82 Z2577 82) 98),Z3969,Z1211⟩⟩,⟨⟨Z293,Z1533,(R Z3013 u124 124),Z4106⟩,⟨(R u80 Z700 80),(R u34 Z1922 34),Z3591,(R u80 Z700 80)⟩,⟨Z1053,(R (R Z2275 u112 112) u124 124),Z3903,Z1053⟩,⟨Z1230,Z2700,Z3998,Z1230⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z3198 u61 61) u64 64),Z4132⟩,⟨(R u80 Z811 80),Z2008,Z3661,(R u80 Z811 80)⟩,⟨(R u82 Z1108 82),Z2333,Z3927,(R u82 Z1108 82)⟩,⟨(R u18 Z1302 18),Z2755,Z4030,(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1425,(R Z2855 u115 115),(R Z4063 u124 124)⟩,⟨(R u107 (R u75 Z557 75) 107),Z1746,Z3341,(R Z4155 u115 115)⟩,⟨(R u82 Z906 82),(R Z2059 u112 112),Z3809,(R u82 Z906 82)⟩,⟨Z1182,(R u127 Z2428 127),(R Z3955 u115 115),Z1182⟩⟩,⟨⟨(R u65 Z226 65),Z1502,Z2947,Z4084⟩,⟨Z654,Z1866,Z3495,Z654⟩,⟨(R u82 Z997 82),(R u98 Z2157 98),Z3874,(R u82 Z997 82)⟩,⟨Z1215,(R u59 Z2596 59),Z3974,Z1215⟩⟩,⟨⟨Z309,Z1538,(R u63 (R u59 Z3023 59) 63),Z4110⟩,⟨Z722,(R u98 Z1942 98),Z3613,Z722⟩,⟨Z1064,(R (R Z2300 u47 47) u61 61),(R Z3909 u112 112),Z1064⟩,⟨Z1262,(R (R Z2724 u55 55) u61 61),Z4008,Z1262⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),(R u34 (R u1 Z1666 1) 34),(R Z3202 u61 61),(R Z4136 u112 112)⟩,⟨(R u80 Z820 80),Z2016,Z3697,(R u80 Z820 80)⟩,⟨(R u82 Z1119 82),Z2345,Z3933,(R u82 Z1119 82)⟩,⟨(R u82 Z1323 82),Z2782,Z4037,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),(R (R Z1469 u31 31) u61 61),(R (R Z2883 u55 55) u64 64),Z4067⟩,⟨(R (R Z588 u11 11) u16 16),(R u34 Z1810 34),Z3452,(R Z4160 u124 124)⟩,⟨(R u82 Z912 82),Z2096,Z3826,(R u82 Z912 82)⟩,⟨Z1191,(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z3959 u124 124),Z1191⟩⟩,⟨⟨(R u65 Z233 65),Z1509,(R (R Z2961 u123 123) u125 125),(R Z4092 u115 115)⟩,⟨Z664,Z1892,Z3536,Z664⟩,⟨(R u82 Z1009 82),(R u107 (R u75 Z2203 75) 107),Z3879,(R u82 Z1009 82)⟩,⟨Z1222,(R u59 Z2614 59),(R Z3979 u124 124),Z1222⟩⟩,⟨⟨Z329,Z1542,(R u59 Z3073 59),(R Z4124 u112 112)⟩,⟨(R (R (R (R Z749 u11 11) u16 16) u31 31) u47 47),Z1958,Z3617,(R (R (R (R Z749 u11 11) u16 16) u31 31) u47 47)⟩,⟨Z1072,(R Z2323 u125 125),Z3914,Z1072⟩,⟨Z1273,Z2738,(R Z4014 u124 124),Z1273⟩⟩,⟨⟨(R u65 Z450 65),(R u98 (R u65 Z1694 65) 98),(R (R Z3224 u125 125) u128 128),(R Z4140 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2025,Z3739,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1132,Z2365,(R Z3938 u124 124),Z1132⟩,⟨(R u82 Z1334 82),Z2793,(R Z4044 u115 115),(R u82 Z1334 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u75 Z1381 75),Z2805,Z4053⟩,⟨(R Z483 u2 2),(R u98 Z1732 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4148⟩,⟨(R u82 (R u65 Z864 65) 82),Z2041,Z3761,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1156,(R Z2378 u112 112),Z3945,Z1156⟩⟩,⟨⟨Z146,Z1481,(R Z2910 u128 128),Z4074⟩,⟨Z622,(R u98 Z1836 98),Z3464,(R Z4167 u124 124)⟩,⟨Z941,(R u34 Z2125 34),Z3848,Z941⟩,⟨Z1201,(R u34 (R u18 Z2551 18) 34),Z3966,Z1201⟩⟩,⟨⟨Z275,Z1528,Z2989,(R Z4100 u124 124)⟩,⟨Z670,Z1901,Z3561,Z670⟩,⟨Z1038,Z2236,Z3900,Z1038⟩,⟨Z1227,Z2692,Z3988,Z1227⟩⟩,⟨⟨Z348,Z1606,(R u59 Z3081 59),Z4129⟩,⟨(R u80 Z805 80),Z1996,Z3635,(R u80 Z805 80)⟩,⟨(R u18 Z1088 18),Z2330,Z3921,(R u18 Z1088 18)⟩,⟨(R u18 Z1290 18),(R Z2751 u125 125),Z4022,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1413,(R u127 Z2846 127),(R Z4059 u115 115)⟩,⟨(R u75 Z550 75),(R u98 Z1740 98),Z3335,Z4152⟩,⟨(R u82 Z901 82),Z2053,Z3801,(R u82 Z901 82)⟩,⟨(R Z1179 u95 95),(R u127 Z2424 127),Z3951,(R Z1179 u95 95)⟩⟩,⟨⟨Z194,(R (R Z1499 u95 95) u125 125),Z2922,Z4079⟩,⟨Z650,Z1850,Z3489,Z650⟩,⟨(R Z967 u115 115),(R u98 Z2148 98),Z3866,(R Z967 u115 115)⟩,⟨Z1212,(R u98 (R u82 Z2583 82) 98),Z3971,Z1212⟩⟩,⟨⟨(R Z296 u66 66),Z1534,(R Z3015 u124 124),Z4107⟩,⟨(R u80 Z701 80),(R u98 Z1932 98),Z3595,(R u80 Z701 80)⟩,⟨Z1057,Z2276,Z3905,Z1057⟩,⟨Z1231,Z2710,(R Z4000 u112 112),Z1231⟩⟩,⟨⟨(R u1 Z426 1),Z1643,(R (R Z3199 u61 61) u64 64),(R Z4133 u112 112)⟩,⟨(R u80 Z814 80),Z2009,Z3680,(R u80 Z814 80)⟩,⟨(R u82 Z1109 82),Z2339,Z3928,(R u82 Z1109 82)⟩,⟨(R u18 Z1303 18),Z2776,(R Z4032 u124 124),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1426,Z2859,Z4064⟩,⟨(R u107 (R u75 Z558 75) 107),(R u107 Z1777 107),Z3417,(R (R Z4156 u115 115) u124 124)⟩,⟨(R u82 Z907 82),Z2064,Z3813,(R u82 Z907 82)⟩,⟨Z1184,(R (R Z2456 u47 47) u64 64),Z3956,Z1184⟩⟩,⟨⟨(R u65 Z227 65),Z1503,Z2948,(R Z4086 u112 112)⟩,⟨Z658,Z1874,Z3496,Z658⟩,⟨(R u82 Z998 82),(R u98 Z2160 98),Z3875,(R u82 Z998 82)⟩,⟨Z1216,(R u59 Z2602 59),(R Z3975 u115 115),Z1216⟩⟩,⟨⟨Z310,Z1539,(R u63 (R u59 Z3025 59) 63),Z4111⟩,⟨Z724,(R u98 Z1948 98),Z3614,Z724⟩,⟨Z1065,(R (R Z2302 u47 47) u61 61),Z3911,Z1065⟩,⟨Z1264,(R (R Z2726 u55 55) u61 61),Z4010,Z1264⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R u34 (R u1 Z1668 1) 34),Z3220,(R Z4137 u112 112)⟩,⟨(R (R u80 Z825 80) u112 112),Z2019,Z3733,(R (R u80 Z825 80) u112 112)⟩,⟨(R u82 Z1120 82),Z2361,(R Z3934 u115 115),(R u82 Z1120 82)⟩,⟨(R u82 Z1325 82),Z2783,Z4038,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1470 u31 31) u61 61),(R (R Z2884 u55 55) u64 64),Z4069⟩,⟨(R (R Z590 u11 11) u16 16),(R u34 Z1813 34),Z3458,Z4161⟩,⟨(R u82 Z914 82),(R u107 Z2102 107),Z3829,(R u82 Z914 82)⟩,⟨Z1192,(R (R Z2461 u16 16) u64 64),Z3960,Z1192⟩⟩,⟨⟨(R u65 Z237 65),Z1510,(R (R Z2964 u123 123) u125 125),Z4094⟩,⟨Z665,Z1893,Z3540,Z665⟩,⟨(R u82 Z1010 82),(R u107 (R u75 Z2209 75) 107),Z3881,(R u82 Z1010 82)⟩,⟨Z1223,Z2652,Z3980,Z1223⟩⟩,⟨⟨Z330,Z1546,(R u59 Z3074 59),Z4125⟩,⟨(R u80 Z754 80),(R (R Z1982 u47 47) u55 55),Z3618,(R u80 Z754 80)⟩,⟨Z1074,(R Z2325 u125 125),(R Z3916 u124 124),Z1074⟩,⟨Z1274,Z2739,Z4015,Z1274⟩⟩,⟨⟨(R u65 Z452 65),(R u98 (R u65 Z1695 65) 98),(R (R Z3225 u125 125) u128 128),(R Z4141 u115 115)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2027,Z3741,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2374,Z3939,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1337,Z2794,Z4046,Z1337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1389 u95 95) u123 123),(R u127 Z2834 127),Z4055⟩,⟨(R Z509 u66 66),(R u98 Z1735 98),Z3317,(R Z4149 u124 124)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2043,Z3762,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1168,(R Z2379 u112 112),Z3946,Z1168⟩⟩,⟨⟨Z159,(R (R Z1495 u95 95) u125 125),(R Z2911 u128 128),Z4075⟩,⟨Z628,(R u98 Z1837 98),Z3465,Z628⟩,⟨Z948,(R u34 Z2131 34),Z3849,Z948⟩,⟨Z1202,(R u34 (R u18 Z2560 18) 34),Z3967,Z1202⟩⟩,⟨⟨Z281,Z1529,Z2997,Z4104⟩,⟨(R Z694 u16 16),Z1905,Z3582,(R Z694 u16 16)⟩,⟨Z1046,Z2241,Z3901,Z1046⟩,⟨Z1228,(R (R Z2695 u115 115) u124 124),Z3992,Z1228⟩⟩,⟨⟨Z402,(R (R (R Z1629 u16 16) u31 31) u64 64),Z3091,Z4130⟩,⟨(R u80 Z806 80),Z2006,Z3639,(R u80 Z806 80)⟩,⟨(R u82 Z1103 82),Z2331,Z3924,(R u82 Z1103 82)⟩,⟨(R u18 Z1293 18),(R Z2752 u125 125),Z4027,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1418,(R u127 Z2847 127),Z4060⟩,⟨(R u107 (R u75 Z554 75) 107),(R u98 Z1742 98),Z3337,(R Z4153 u115 115)⟩,⟨(R u82 Z902 82),Z2056,Z3803,(R u82 Z902 82)⟩,⟨(R Z1180 u95 95),(R u127 (R u107 Z2425 107) 127),(R Z3952 u112 112),(R Z1180 u95 95)⟩⟩,⟨⟨(R u1 Z205 1),Z1500,(R u59 Z2928 59),Z4080⟩,⟨Z652,Z1852,Z3491,Z652⟩,⟨(R u18 Z971 18),(R u98 Z2151 98),Z3868,(R u18 Z971 18)⟩,⟨Z1213,(R u98 (R u82 Z2586 82) 98),(R Z3972 u112 112),Z1213⟩⟩,⟨⟨Z300,Z1535,(R Z3017 u124 124),(R Z4108 u115 115)⟩,⟨(R u80 Z710 80),(R u98 Z1936 98),Z3596,(R u80 Z710 80)⟩,⟨Z1058,(R (R Z2297 u47 47) u61 61),Z3906,Z1058⟩,⟨Z1235,(R (R Z2721 u55 55) u61 61),(R Z4005 u115 115),Z1235⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R (R Z1654 u95 95) u128 128),(R (R Z3200 u61 61) u64 64),(R Z4134 u112 112)⟩,⟨(R u80 Z815 80),Z2011,Z3684,(R u80 Z815 80)⟩,⟨(R u82 Z1113 82),Z2341,Z3930,(R u82 Z1113 82)⟩,⟨(R u18 Z1306 18),Z2778,Z4034,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1446 u124 124),(R (R Z2880 u55 55) u64 64),Z4065⟩,⟨Z565,(R Z1795 u115 115),Z3434,(R Z4157 u115 115)⟩,⟨(R u82 Z909 82),(R Z2088 u43 43),Z3816,(R u82 Z909 82)⟩,⟨Z1187,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3957,Z1187⟩⟩,⟨⟨(R u65 Z231 65),Z1504,(R (R Z2959 u123 123) u125 125),Z4090⟩,⟨Z659,Z1882,Z3500,Z659⟩,⟨(R u82 Z1000 82),(R u98 Z2163 98),Z3877,(R u82 Z1000 82)⟩,⟨Z1217,(R u59 Z2603 59),Z3976,Z1217⟩⟩,⟨⟨Z317,Z1540,(R u63 (R u59 Z3029 59) 63),(R Z4112 u124 124)⟩,⟨(R (R (R (R Z747 u11 11) u16 16) u31 31) u47 47),(R u98 Z1950 98),Z3615,(R (R (R (R Z747 u11 11) u16 16) u31 31) u47 47)⟩,⟨Z1069,Z2306,(R Z3912 u115 115),Z1069⟩,⟨Z1265,Z2727,Z4012,Z1265⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R u98 (R u65 Z1689 65) 98),Z3221,(R Z4138 u112 112)⟩,⟨(R (R u80 Z826 80) u112 112),Z2020,Z3735,(R (R u80 Z826 80) u112 112)⟩,⟨(R u82 Z1121 82),Z2362,Z3935,(R u82 Z1121 82)⟩,⟨(R u82 Z1329 82),Z2787,Z4040,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R (R Z1471 u31 31) u61 61),(R Z2906 u128 128),(R Z4070 u112 112)⟩,⟨(R u80 (R u75 Z592 75) 80),(R u98 Z1826 98),Z3460,(R Z4163 u124 124)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u107 Z2106 107),Z3830,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1197,Z2488,Z3962,Z1197⟩⟩,⟨⟨(R u65 Z238 65),Z1516,Z2965,Z4096⟩,⟨Z666,Z1894,Z3542,Z666⟩,⟨(R u82 Z1011 82),(R u107 (R u75 Z2211 75) 107),Z3895,(R u82 Z1011 82)⟩,⟨Z1224,Z2653,Z3982,Z1224⟩⟩,⟨⟨Z336,Z1548,(R u59 Z3075 59),Z4126⟩,⟨(R u80 (R u75 Z757 75) 80),(R (R Z1983 u47 47) u55 55),Z3619,(R u80 (R u75 Z757 75) 80)⟩,⟨Z1076,(R Z2326 u125 125),Z3917,Z1076⟩,⟨Z1277,(R Z2747 u125 125),Z4016,Z1277⟩⟩,⟨⟨Z459,(R u34 (R Z1729 u2 2) 34),(R (R Z3226 u125 125) u128 128),(R Z4142 u115 115)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2028,Z3756,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2375,Z3940,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1341,Z2799,(R Z4048 u124 124),Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1394,(R u127 Z2840 127),(R Z4056 u112 112)⟩,⟨(R u75 Z541 75),(R u98 Z1736 98),Z3327,(R Z4150 u124 124)⟩,⟨(R u18 Z894 18),Z2044,Z3763,(R u18 Z894 18)⟩,⟨(R Z1176 u95 95),(R u127 (R u107 Z2420 107) 127),Z3948,(R Z1176 u95 95)⟩⟩,⟨⟨Z186,(R (R Z1496 u95 95) u125 125),Z2912,(R Z4077 u124 124)⟩,⟨Z634,(R u98 Z1839 98),Z3467,Z634⟩,⟨Z960,(R u34 Z2132 34),Z3854,Z960⟩,⟨Z1210,(R u34 (R u18 Z2561 18) 34),Z3968,Z1210⟩⟩,⟨⟨Z287,Z1530,Z2998,(R Z4105 u112 112)⟩,⟨(R Z695 u16 16),(R u34 Z1917 34),Z3589,(R Z695 u16 16)⟩,⟨Z1051,Z2242,Z3902,Z1051⟩,⟨Z1229,(R (R Z2697 u115 115) u124 124),Z3994,Z1229⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z1630 u16 16) u31 31) u64 64),Z3177,(R Z4131 u124 124)⟩,⟨(R u80 Z808 80),Z2007,Z3641,(R u80 Z808 80)⟩,⟨(R u82 Z1107 82),Z2332,Z3925,(R u82 Z1107 82)⟩,⟨(R u18 Z1297 18),Z2753,(R Z4028 u115 115),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1421,(R u127 Z2852 127),Z4061⟩,⟨(R u75 Z555 75),(R u98 (R Z1745 u66 66) 98),Z3339,(R Z4154 u115 115)⟩,⟨(R u82 Z903 82),(R Z2058 u112 112),Z3806,(R u82 Z903 82)⟩,⟨(R Z1181 u95 95),(R u127 (R u107 Z2427 107) 127),Z3954,(R Z1181 u95 95)⟩⟩,⟨⟨(R u65 Z225 65),Z1501,Z2946,Z4083⟩,⟨Z653,Z1860,Z3493,Z653⟩,⟨(R u18 Z981 18),(R u98 Z2154 98),Z3873,(R u18 Z981 18)⟩,⟨Z1214,(R u98 (R u82 Z2587 82) 98),Z3973,Z1214⟩⟩,⟨⟨Z308,Z1536,(R u63 (R u59 Z3019 59) 63),Z4109⟩,⟨(R u80 Z713 80),(R u98 Z1937 98),Z3601,(R u80 Z713 80)⟩,⟨Z1063,(R (R Z2299 u47 47) u61 61),Z3908,Z1063⟩,⟨Z1259,(R (R Z2722 u55 55) u61 61),(R Z4006 u115 115),Z1259⟩⟩,⟨⟨(R u65 Z440 65),(R u34 (R u1 Z1663 1) 34),(R (R Z3201 u61 61) u64 64),(R (R Z4135 u112 112) u115 115)⟩,⟨(R u80 Z817 80),Z2013,Z3686,(R u80 Z817 80)⟩,⟨(R u82 Z1115 82),Z2343,(R Z3931 u112 112),(R u82 Z1115 82)⟩,⟨(R u82 Z1319 82),Z2781,Z4035,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1447,(R (R Z2881 u55 55) u64 64),Z4066⟩,⟨Z581,Z1799,Z3439,Z4158⟩,⟨(R u82 Z910 82),(R u107 Z2093 107),Z3823,(R u82 Z910 82)⟩,⟨Z1190,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3958,Z1190⟩⟩,⟨⟨(R u65 Z232 65),Z1507,(R (R Z2960 u123 123) u125 125),(R Z4091 u115 115)⟩,⟨Z663,Z1888,Z3521,Z663⟩,⟨(R u82 Z1007 82),(R u107 (R u75 Z2200 75) 107),Z3878,(R u82 Z1007 82)⟩,⟨Z1218,(R u59 Z2609 59),Z3977,Z1218⟩⟩,⟨⟨Z320,Z1541,(R u63 (R u59 Z3036 59) 63),Z4113⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1955,Z3616,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1070,Z2309,Z3913,Z1070⟩,⟨Z1268,Z2733,(R Z4013 u124 124),Z1268⟩⟩,⟨⟨(R u65 Z449 65),(R u98 (R u65 Z1692 65) 98),Z3222,(R (R Z4139 u112 112) u124 124)⟩,⟨(R (R u80 Z828 80) u112 112),Z2021,Z3738,(R (R u80 Z828 80) u112 112)⟩,⟨Z1129,Z2363,Z3936,Z1129⟩,⟨(R u82 Z1332 82),Z2788,(R Z4041 u112 112),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R (R Z1473 u31 31) u61 61),(R Z2907 u128 128),Z4071⟩,⟨Z618,(R u98 Z1828 98),Z3462,Z4164⟩,⟨Z917,Z2109,Z3831,Z917⟩,⟨Z1198,(R Z2537 u115 115),Z3964,Z1198⟩⟩,⟨⟨(R u65 Z239 65),Z1526,Z2966,Z4098⟩,⟨Z667,Z1898,Z3543,Z667⟩,⟨Z1021,(R (R u107 Z2217 107) u123 123),Z3897,Z1021⟩,⟨Z1225,Z2654,Z3984,Z1225⟩⟩,⟨⟨Z342,Z1551,(R u59 Z3079 59),(R Z4127 u115 115)⟩,⟨(R u80 Z759 80),(R (R Z1984 u47 47) u55 55),Z3620,(R u80 Z759 80)⟩,⟨(R u18 Z1077 18),(R Z2328 u125 125),Z3918,(R u18 Z1077 18)⟩,⟨Z1282,(R Z2748 u125 125),Z4019,Z1282⟩⟩,⟨⟨Z460,(R u98 Z1730 98),(R (R Z3227 u125 125) u128 128),Z4144⟩,⟨(R u82 (R u65 Z859 65) 82),Z2031,Z3758,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2376 u112 112),Z3942,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1369,Z2802,Z4049,Z1369⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
