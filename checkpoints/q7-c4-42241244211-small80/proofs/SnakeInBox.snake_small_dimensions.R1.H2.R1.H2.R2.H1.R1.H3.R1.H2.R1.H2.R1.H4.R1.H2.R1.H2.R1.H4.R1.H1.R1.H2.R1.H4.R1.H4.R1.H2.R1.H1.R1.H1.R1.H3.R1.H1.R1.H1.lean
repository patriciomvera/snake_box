import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2574681 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 123156980039726) (lf 155655) (lf 155655)) (lf 56628540153895) (lf 1071978770998051014) (lf 139104933028083)) (node (node (lf 936845489248239752) (lf 126457662455886) (lf 936845489248239752) (lf 936845489248239752)) (lf 62126769446959) (lf 122609976631495) (lf 3326235)) (node (lf 84628054252200188107210772) (lf 101167352037526) (lf 1008927826794610844) (lf 3309923)) (node (lf 35736342749213) (lf 1679555) (lf 66528037642313) (lf 136349643374616))) (node (node (node (lf 10134560903) (lf 133053121708086) (lf 10134560903) (lf 10134560903)) (lf 1384489) (lf 123709085573265) (lf 136905641238713)) (node (node (lf 14161191059) (lf 827482) (lf 14161191059) (lf 14161191059)) (lf 132504104607917) (lf 66526426882073) (lf 3326251)) (node (lf 7969822190145161560200) (lf 136901614297257) (lf 123710025212121) (lf 3342709)) (node (lf 53330676293657) (lf 127008023060679) (lf 9150666052578913616040) (lf 136349911810076))) (node (node (node (lf 900812294652502150) (lf 13087801408) (lf 900812294652502150) (lf 900812294652502150)) (lf 90068884532266470469812234) (lf 63227757748243) (lf 2072701)) (node (node (lf 17044108140563) (lf 868453) (lf 17044108140563) (lf 17044108140563)) (lf 133602945179827) (lf 136904298930377) (lf 3350935)) (node (lf 711654513434574986) (lf 102816351084699) (lf 1035953273856082082) (lf 95667175669776)) (node (lf 123705863938193) (lf 14564270279) (lf 1080995317645164718) (lf 133051511095326))) (node (node (node (lf 918828892453707914) (lf 15033172035) (lf 918828892453707914) (lf 918828892453707914)) (lf 1433647) (lf 14832836821) (lf 3227907)) (node (node (lf 118209782161559) (lf 16912449642) (lf 118209782161559) (lf 118209782161559)) (lf 12416622771) (lf 53332555816989) (lf 3359063)) (node (lf 990879889489035404) (lf 1441187618644951072) (lf 128108608643271) (lf 85772107743256)) (node (lf 1466531) (lf 14832738507) (lf 1085497268139327664) (lf 1876131)))) (node (node (node (node (lf 1335431) (lf 102266795671606) (lf 1335431) (lf 1335431)) (lf 96218610196615) (lf 62128917192783) (lf 139104933028053)) (node (node (lf 1204243) (lf 136353267253326) (lf 1204243) (lf 1204243)) (lf 62126769446929) (lf 999917878962176198) (lf 3440927)) (node (lf 101715631349911) (lf 35737953558569) (lf 15101321375) (lf 3539303)) (node (lf 53328528793625) (lf 1876169) (lf 132506789404873) (lf 100066027552796))) (node (node (node (lf 13356032135) (lf 13087752250) (lf 13356032135) (lf 13356032135)) (lf 11879653543) (lf 132505178579089) (lf 136905573990584)) (node (node (lf 12013756563) (lf 16107044954) (lf 12013756563) (lf 12013756563)) (lf 132503030800529) (lf 123709622509781) (lf 3522863)) (node (lf 32437673631771) (lf 136901614280857) (lf 123710025179297) (lf 3449251)) (node (lf 106113677910173) (lf 127007486173319) (lf 68727060930667) (lf 100066161770526))) (node (node (node (lf 614411) (lf 123158187999296) (lf 614411) (lf 614411)) (lf 783720904639398026) (lf 963886882651390098) (lf 139104664527069)) (node (node (lf 30238650327059) (lf 16241279077) (lf 30238650327059) (lf 30238650327059)) (lf 133603213631667) (lf 9150593986187843240136) (lf 3506497)) (node (lf 85835946946058649289785356) (lf 102816283967642) (lf 958565) (lf 13087408144)) (node (lf 123708011454617) (lf 15638077641) (lf 1657386792527921200) (lf 12215148598))) (node (node (node (lf 3154370571) (lf 868419) (lf 3154370571) (lf 3154370571)) (lf 131403519221931) (lf 14832803989) (lf 3350935)) (node (node (lf 100615985488007) (lf 138554706460786) (lf 100615985488007) (lf 100615985488007)) (lf 16443187381) (lf 53332555767837) (lf 3539287)) (node (lf 122606352326811) (lf 12953452704) (lf 131407143526567) (lf 102264782405656)) (node (lf 1384611) (lf 14027432077) (lf 64329148424243) (lf 16107044899)))) (node (node (node (node (lf 1597579) (lf 117659958689846) (lf 1597579) (lf 1597579)) (lf 127004935774343) (lf 53331750363153) (lf 9298262528114529304756)) (node (node (lf 3422740499) (lf 15369683030) (lf 3422740499) (lf 3422740499)) (lf 132503030849709) (lf 999917328870719638) (lf 3178789)) (node (lf 101715631349897) (lf 66524816023577) (lf 1008928926440472734) (lf 3285391)) (node (lf 18143888220177) (lf 1026937276964864194) (lf 128108608430249) (lf 113260167282716))) (node (node (node (lf 84122371432583) (lf 123157785346106) (lf 84122371432583) (lf 84122371432583)) (lf 12416589993) (lf 132506252353681) (lf 1024091)) (node (node (lf 86321931657363) (lf 15033213024) (lf 86321931657363) (lf 86321931657363)) (lf 8855301943827497320592) (lf 136904298930391) (lf 3309875)) (node (lf 85232590957988797898440714) (lf 136901614182553) (lf 123709890896033) (lf 3187075)) (node (lf 123705863954585) (lf 8486430125394151096454) (lf 1080994217999302828) (lf 113260301500446))) (node (node (node (lf 13624369291) (lf 131954281152576) (lf 13624369291) (lf 13624369291)) (lf 4094042157) (lf 7852433491) (lf 16980476124)) (node (node (lf 87421443301523) (lf 16913309820) (lf 87421443301523) (lf 87421443301523)) (lf 8929043885775664726162) (lf 6241869907) (lf 3227973)) (node (lf 121506572230805) (lf 35738221912093) (lf 2007269) (lf 123154966773776)) (node (lf 8265006124671624773776) (lf 15638012041) (lf 132507191877809) (lf 1597603))) (node (node (node (lf 5301854215) (lf 16241942642) (lf 5301854215) (lf 5301854215)) (lf 1071953480082866342) (lf 1540279456911474710) (lf 3547567)) (node (lf 6715326495144419672198) (lf 1396146674501828630) (lf 105181121517887267174711324) (lf 3375457)) (node (lf 999887088878043286) (lf 811075) (lf 1071984270166999206) (lf 117657945423896)) (node (lf 1482921) (lf 1695823) (lf 133605898215603) (lf 16644333688)))) (node (node (node (node (lf 73735) (lf 15369420854) (lf 73735) (lf 73735)) (lf 127005875298439) (lf 114912858316945) (lf 1693419988130267192)) (node (node (lf 5570453523) (lf 133055269191766) (lf 5570453523) (lf 5570453523)) (lf 106114751783057) (lf 53332287348809) (lf 3309861)) (node (lf 7969714099905612644488) (lf 106115288719529) (lf 1585320401323098144) (lf 3482023)) (node (lf 53328528777233) (lf 98531217785703672605851654) (lf 136904835670185) (lf 15369207836))) (node (node (node (lf 110511187435657) (lf 131953878499386) (lf 110511187435657) (lf 110511187435657)) (lf 15637881001) (lf 8855446076609772716176) (lf 942139)) (node (node (lf 117108525703317) (lf 131956428636256) (lf 117108525703317) (lf 117108525703317)) (lf 30240126951443) (lf 136903762043033) (lf 3473719)) (node (lf 102814874558611) (lf 9150418326558640242840) (lf 1013431976446263456) (lf 83572547584016)) (node (lf 88521223381137) (lf 4899528713) (lf 16175194287) (lf 15369224222))) (node (node (node (lf 112711552835723) (lf 13826023502) (lf 112711552835723) (lf 112711552835723)) (lf 11879686285) (lf 7852433429) (lf 1949918)) (node (node (lf 100615985504407) (lf 138553901154406) (lf 100615985504407) (lf 100615985504407)) (lf 7852171315) (lf 6107586587) (lf 3342663)) (node (lf 8117288054694580748428) (lf 1581121) (lf 1612345848116297766) (lf 131951059927056)) (node (lf 417827) (lf 112163810721930) (lf 1085498367919587536) (lf 737315))) (node (node (node (lf 114908697043081) (lf 13825163342) (lf 114908697043081) (lf 114908697043081)) (lf 1450033) (lf 119311441748119) (lf 3424537)) (node (lf 7896026205551489900678) (lf 101717107957911) (lf 123709890863261) (lf 3514795)) (node (lf 122056462254230) (lf 1859779) (lf 1908841) (lf 126454038577176)) (node (lf 1876149) (lf 999913480378728646) (lf 1099011914909499570) (lf 105564793733166))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369355310) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628540203047) (lf 1712209) (lf 136905641320629)) (node (node (lf 936845490254913676) (lf 13825294414) (lf 936845490254913676) (lf 936845490254913676)) (lf 62125695688721) (lf 122609976631447) (lf 3391773)) (node (lf 84628054252200188107210760) (lf 100617260679318) (lf 1135028616360984732) (lf 3359079)) (node (lf 53328528793629) (lf 1745091) (lf 108807456308923179341512744) (lf 138548666662936))) (node (node (node (lf 11208302727) (lf 136351656640566) (lf 11208302727) (lf 11208302727)) (lf 3288670247) (lf 132505178595473) (lf 136905641107641)) (node (node (lf 10403111059) (lf 1876058) (lf 10403111059) (lf 10403111059)) (lf 132503030833297) (lf 66526963769429) (lf 3359023)) (node (lf 1269787) (lf 136901614297241) (lf 123710025212113) (lf 3252619)) (node (lf 53330676293649) (lf 118210990497927) (lf 7315742819) (lf 138548935098396))) (node (node (node (lf 900812294652559497) (lf 113262583201856) (lf 900812294652559497) (lf 900812294652559497)) (lf 102816082665643) (lf 102158438020455122562727954) (lf 8389566557)) (node (node (lf 30238650343447) (lf 1876074) (lf 30238650343447) (lf 30238650343447)) (lf 102816485367955) (lf 123709622395033) (lf 3375425)) (node (lf 1286173) (lf 12550815914) (lf 1089996469384528034) (lf 100065222246416)) (node (lf 123708011454621) (lf 15638012103) (lf 1974385) (lf 136350046027806))) (node (node (node (lf 3154370577) (lf 15033983072) (lf 3154370577) (lf 3154370577)) (lf 3288719399) (lf 16443449557) (lf 3285391)) (node (node (lf 100615985488019) (lf 136355548954736) (lf 100615985488019) (lf 100615985488019)) (lf 12148170901) (lf 51133398229021) (lf 3424599)) (node (lf 1302559) (lf 106115288670369) (lf 131407277777063) (lf 86871619387416)) (node (lf 1859747) (lf 15906480331) (lf 1990771) (lf 15435874339)))) (node (node (node (node (lf 1597575) (lf 105565330604086) (lf 1597575) (lf 1597575)) (lf 127005338443943) (lf 53331750412305) (lf 139104933028021)) (node (node (lf 1812111379) (lf 138552290541646) (lf 1812111379) (lf 1812111379)) (lf 91882494582086001678942224) (lf 999917878962176150) (lf 3473695)) (node (lf 119307817394327) (lf 35737953558553) (lf 14967038159) (lf 3211625)) (node (lf 35736342749201) (lf 1745101) (lf 132506789404841) (lf 102265050841116))) (node (node (node (lf 891803995751907463) (lf 113262180548666) (lf 891803995751907463) (lf 891803995751907463)) (lf 12416524455) (lf 132506252353737) (lf 136904768684216)) (node (node (lf 14161240211) (lf 16241279066) (lf 14161240211) (lf 14161240211)) (lf 132504104607889) (lf 136903762043093) (lf 3244337)) (node (lf 50029859676187) (lf 106115288604825) (lf 123710025113761) (lf 3473785)) (node (lf 123705863954589) (lf 127008023044231) (lf 139104396091597) (lf 102265185058846))) (node (node (node (lf 10403029131) (lf 15369502784) (lf 10403029131) (lf 10403029131)) (lf 837765199679471754) (lf 1089987672217763986) (lf 139104597410012)) (node (node (lf 47830836371475) (lf 16242221170) (lf 47830836371475) (lf 47830836371475)) (lf 133602945163411) (lf 8265118743802991411352) (lf 3522881)) (node (lf 88521223397525) (lf 102816283967642) (lf 1876195) (lf 113259361976336)) (node (lf 123708011454609) (lf 14027399305) (lf 1657386792527724592) (lf 12483584058))) (node (node (node (lf 5301854219) (lf 1597546) (lf 5301854219) (lf 5301854219)) (lf 131403519221927) (lf 16443416725) (lf 3449251)) (node (node (lf 118208171532423) (lf 138555109113976) (lf 118208171532423) (lf 118208171532423)) (lf 16443154581) (lf 68725987057741) (lf 3539291)) (node (lf 122606352326807) (lf 106115221553312) (lf 127008828350631) (lf 105563317338136)) (node (lf 1417379) (lf 15906611405) (lf 134706483716307) (lf 16107462768)))) (node (node (node (node (lf 1335443) (lf 12214550582) (lf 1335443) (lf 1335443)) (lf 100617059360903) (lf 62128917192721) (lf 9298276040562678857908)) (node (node (lf 5570224147) (lf 126458199326806) (lf 5570224147) (lf 5570224147)) (lf 106114751783081) (lf 1777753) (lf 3195173)) (node (lf 119309428072601) (lf 106115288719541) (lf 1843297) (lf 3375473)) (node (lf 35736342732825) (lf 1630279) (lf 136905372803273) (lf 117658213859356))) (node (node (node (lf 92919001325703) (lf 15369453626) (lf 92919001325703) (lf 92919001325703)) (lf 11879653513) (lf 8855446076609906966728) (lf 1024059)) (node (node (lf 99516071190675) (lf 15369764960) (lf 99516071190675) (lf 99516071190675)) (lf 8855301943827497287824) (lf 123709622509721) (lf 3326259)) (node (lf 87421711769747) (lf 7084382990303170461848) (lf 1013431976714764496) (lf 3219847)) (node (lf 106113677910161) (lf 8486466154191170060422) (lf 1135037413527748780) (lf 117658348077086))) (node (node (node (lf 1155085) (lf 136352327729216) (lf 1155085) (lf 1155085)) (lf 11879686315) (lf 7852466261) (lf 139104597410012)) (node (node (lf 100615582834835) (lf 15435907174) (lf 100615582834835) (lf 100615582834835)) (lf 8929061900174174208146) (lf 6241869899) (lf 3293509)) (node (lf 121506572230797) (lf 68723839311917) (lf 1892455) (lf 15369109520)) (node (lf 8265006124671624741008) (lf 8560262142083443769480) (lf 132507057856721) (lf 13825064995))) (node (node (node (lf 5301985287) (lf 16644595832) (lf 5301985287) (lf 5301985287)) (lf 130853696299178) (lf 1540279456911376406) (lf 3383707)) (node (lf 7895918115861830975622) (lf 1396146674501730326) (lf 139103322218709) (lf 3440993)) (node (lf 999887088878043286) (lf 1630403) (lf 1044962122311188646) (lf 10201284632)) (node (lf 1876137) (lf 5436465223) (lf 134156727894226) (lf 16912449571)))) (node (node (node (node (lf 4764803079) (lf 126456051843126) (lf 4764803079) (lf 4764803079)) (lf 6715398561535624495238) (lf 123709085573321) (lf 1693419988130136120)) (node (node (lf 10134659219) (lf 136353804124246) (lf 10134659219) (lf 10134659219)) (lf 132504104607919) (lf 66526963769431) (lf 3326245)) (node (lf 7969822190145161576596) (lf 106115288719513) (lf 1585320401323032608) (lf 3506545)) (node (lf 53330676293661) (lf 118211393167559) (lf 9150666052579048063176) (lf 126454307012636))) (node (node (node (lf 110512261177481) (lf 133053390143546) (lf 110512261177481) (lf 110512261177481)) (lf 15637749897) (lf 1728595) (lf 876635)) (node (node (lf 954862087250813074) (lf 133055940280416) (lf 954862087250813074) (lf 954862087250813074)) (lf 63225878470707) (lf 136904298930389) (lf 3506487)) (node (lf 102814874558603) (lf 9150449853405433495704) (lf 1013430876934635680) (lf 85771570872336)) (node (lf 106113677893785) (lf 5436416009) (lf 16040911055) (lf 126454441230366))) (node (node (node (lf 95118293082253) (lf 14362894422) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 14564368595) (lf 3162371)) (node (node (lf 118208171548823) (lf 16107044970) (lf 118208171548823) (lf 118208171548823)) (lf 4094074901) (lf 12765561280206010400794) (lf 3359055)) (node (lf 990879889489084564) (lf 35738222010417) (lf 1612345848116068390) (lf 133050571571216)) (node (lf 811043) (lf 1679437) (lf 1085498367919587504) (lf 1335386))) (node (node (node (lf 114910844559501) (lf 123159127523406) (lf 114910844559501) (lf 114910844559501)) (lf 35737416622125) (lf 122610110881991) (lf 3490073)) (node (lf 7896026205551422750854) (lf 101717107859607) (lf 139103322218653) (lf 3539297)) (node (lf 1318945) (lf 696393) (lf 66528037642343) (lf 10201415704)) (node (lf 1026919682631073954) (lf 1071971074416656582) (lf 133605831098546) (lf 13087653934))))) (node (node (node (node (node (lf 1138823) (lf 11677810734) (lf 1138823) (lf 1138823)) (lf 88859811084653856798556166) (lf 53331750412365) (lf 139104664576213)) (node (node (lf 936845490254913672) (lf 131955220676686) (lf 936845490254913672) (lf 936845490254913672)) (lf 62126769446957) (lf 118211661586583) (lf 3359007)) (node (lf 84122774184073) (lf 1515577) (lf 15101321431) (lf 3424615)) (node (lf 18144022437905) (lf 1679561) (lf 108807751488355205353373736) (lf 86871887822876))) (node (node (node (lf 11208417415) (lf 138550679928886) (lf 11208417415) (lf 11208417415)) (lf 3288670217) (lf 132506252353741) (lf 136905574121688)) (node (node (lf 12013723795) (lf 15435874394) (lf 12013723795) (lf 12013723795)) (lf 106114751733905) (lf 66526963769417) (lf 3440943)) (node (lf 17044376608787) (lf 106115288703129) (lf 123710025212065) (lf 3375481)) (node (lf 88521357631641) (lf 127008023109831) (lf 7181459531) (lf 10940039198))) (node (node (node (lf 221195) (lf 117660629778496) (lf 221195) (lf 221195)) (lf 102815948431499) (lf 133605092925651) (lf 8389566525)) (node (node (lf 47830836387863) (lf 16107044965) (lf 47830836387863) (lf 47830836387863)) (lf 133603213615283) (lf 136904298930329) (lf 3440961)) (node (lf 51131384569883) (lf 12550815898) (lf 827491) (lf 102264245534736)) (node (lf 106113677861009) (lf 13490512009) (lf 62129454063665) (lf 138549069316126))) (node (node (node (lf 5301854225) (lf 1876163) (lf 5301854225) (lf 5301854225)) (lf 1360113478899417126) (lf 14564368533) (lf 3293443)) (node (node (lf 118208171532435) (lf 138554572243056) (lf 118208171532435) (lf 118208171532435)) (lf 16443154611) (lf 68725718605853) (lf 3473751)) (node (lf 1288047087694594070) (lf 12953518256) (lf 128108608413863) (lf 10939990040)) (node (lf 368681) (lf 14832771277) (lf 7852679251) (lf 868387)))) (node (node (node (node (lf 1204363) (lf 13087719478) (lf 1204363) (lf 1204363)) (lf 100616656707719) (lf 62127843434513) (lf 9298276040563618513076)) (node (node (lf 3422724115) (lf 14362034262) (lf 3422724115) (lf 3422724115)) (lf 106114751783085) (lf 972895731106496662) (lf 3490079)) (node (lf 101715094446217) (lf 66524816023607) (lf 14967038111) (lf 3309929)) (node (lf 53328528793617) (lf 1876173) (lf 136904835915977) (lf 105563585773596))) (node (node (node (lf 1122313) (lf 117660227125306) (lf 1122313) (lf 1122313)) (lf 11342766217) (lf 123709085524113) (lf 1024115)) (node (node (lf 14161436819) (lf 16643981402) (lf 14161436819) (lf 14161436819)) (lf 8855301943827497320616) (lf 119311441764505) (lf 3162419)) (node (lf 50031738724379) (lf 136902151184553) (lf 123709890961617) (lf 3506553)) (node (lf 88521357598865) (lf 8486466157489772093634) (lf 139104396091565) (lf 105563719991326))) (node (node (node (lf 11476770955) (lf 126456722931776) (lf 11476770955) (lf 11476770955)) (lf 1417261) (lf 1744981) (lf 16980541676)) (node (node (lf 30238650327047) (lf 16644874360) (lf 30238650327047) (lf 30238650327047)) (lf 133603213598867) (lf 9150562459341049888920) (lf 3547567)) (node (lf 121506840682651) (lf 35738222026781) (lf 1908965) (lf 117657408552976)) (node (lf 8264866511433774596240) (lf 15638143177) (lf 1657386792259289136) (lf 12885426211))) (node (node (node (lf 5301985291) (lf 16107724912) (lf 5301985291) (lf 5301985291)) (lf 131403384971431) (lf 1761367) (lf 3482023)) (node (lf 118209782210711) (lf 1499191) (lf 53332555702301) (lf 3244381)) (node (lf 122606218076311) (lf 581699) (lf 131407143297191) (lf 13087473688)) (node (lf 1482915) (lf 14832738445) (lf 134706483716275) (lf 16241279011)))) (node (node (node (node (lf 1597587) (lf 123157516910646) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 123709085573325) (lf 2039929)) (node (node (lf 3422773267) (lf 14362165334) (lf 3422773267) (lf 3422773267)) (lf 97318524493969) (lf 53332287348821) (lf 3227941)) (node (lf 119309428007049) (lf 101717107974297) (lf 53332555800657) (lf 3441009)) (node (lf 53328528777241) (lf 56630687899719) (lf 136905372803241) (lf 10469720092))) (node (node (node (lf 110511187370119) (lf 126456320278586) (lf 110511187370119) (lf 110511187370119)) (lf 15637815465) (lf 8265082710607389065360) (lf 942187)) (node (node (lf 99516339626131) (lf 126458870415456) (lf 99516339626131) (lf 99516339626131)) (lf 8855301943827363070096) (lf 136903762043081) (lf 3359031)) (node (lf 87421711769739) (lf 9150449853405433594024) (lf 1013431976714764448) (lf 3416479)) (node (lf 123705863954577) (lf 1646665) (lf 16175194343) (lf 10603937822))) (node (node (node (lf 86321394720907) (lf 138551351017536) (lf 86321394720907) (lf 86321394720907)) (lf 11611234445) (lf 7852499029) (lf 139104597410012)) (node (node (lf 118207768879251) (lf 131956831289446) (lf 118207768879251) (lf 118207768879251)) (lf 1482805) (lf 6241869851) (lf 3342661)) (node (lf 121506572181645) (lf 68723839311901) (lf 57731273252903) (lf 126453501706256)) (node (lf 319523) (lf 50033081294923) (lf 132507057856689) (lf 13825761358))) (node (node (node (lf 5301985311) (lf 16912449603) (lf 5301985311) (lf 5301985311)) (lf 130853696299174) (lf 1540278906820018198) (lf 3178761)) (node (lf 7896026205551489900690) (lf 1396146124410372118) (lf 123709890928797) (lf 3473761)) (node (lf 122056529404058) (lf 1663171) (lf 1071984270166769830) (lf 123155503644696)) (node (lf 1482925) (lf 1504246261309063238) (lf 134156727894194) (lf 16912769148)))) (node (node (node (node (lf 188423) (lf 12214681654) (lf 188423) (lf 188423)) (lf 8486285992611741450374) (lf 132505178595529) (lf 1693419987324829752)) (node (node (lf 10403094675) (lf 138552827412566) (lf 10403094675) (lf 10403094675)) (lf 132503030849681) (lf 53332287348761) (lf 3211559)) (node (lf 7969822186296669536392) (lf 136902151184567) (lf 1585320401054597152) (lf 3539313)) (node (lf 35736342700049) (lf 127007486189767) (lf 8855486620552901755048) (lf 10469851164))) (node (node (node (lf 110512261243017) (lf 136351925076026) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034123400) (lf 63228026216531) (lf 876603)) (node (node (lf 954862087519248530) (lf 136354475212896) (lf 954862087519248530) (lf 954862087519248530)) (lf 92487031319405306755432466) (lf 123709622493337) (lf 3522871)) (node (lf 102815008776339) (lf 9150449853405299277976) (lf 1859683) (lf 86871082516496)) (node (lf 123705863938201) (lf 7047159881) (lf 16040911023) (lf 10604068894))) (node (node (node (lf 112710479126669) (lf 737347) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 14832804051) (lf 3187075)) (node (node (lf 100615582834823) (lf 16241279082) (lf 100615582834823) (lf 100615582834823)) (lf 7852236853) (lf 1810525) (lf 3457359)) (node (lf 990879889489084556) (lf 1441187618913452064) (lf 1612345298024710182) (lf 136349106503696)) (node (lf 1368227) (lf 6241787981) (lf 1085498367919390896) (lf 15033172003))) (node (node (node (lf 792721505079361672) (lf 13825253454) (lf 792721505079361672) (lf 792721505079361672)) (lf 35737416622121) (lf 122610110881943) (lf 3522841)) (node (lf 1253401) (lf 101167352135846) (lf 139103053717661) (lf 3162467)) (node (lf 18144022470681) (lf 11953940565911115726914) (lf 66527500755017) (lf 131951596797976)) (node (lf 1368103) (lf 1071978771065200842) (lf 2007157) (lf 117659421818926))))) (node (node (node (node (node (lf 1204359) (lf 131953073193006) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 53331750412361) (lf 139104664576181)) (node (node (lf 7674638256168252833928) (lf 133054732320846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446953) (lf 122609976533143) (lf 3408159)) (node (lf 101715094462613) (lf 35737953558581) (lf 15101321423) (lf 3457383)) (node (lf 35736342749209) (lf 1745097) (lf 136905372803303) (lf 10940022812))) (node (node (node (lf 13355901063) (lf 105565599039546) (lf 13355901063) (lf 13355901063)) (lf 7046832169) (lf 123709085556881) (lf 136905574121656)) (node (node (lf 14161207443) (lf 868442) (lf 14161207443) (lf 14161207443)) (lf 132504104607913) (lf 66526963769369) (lf 3457327)) (node (lf 17044376608779) (lf 136902151184565) (lf 123710025179345) (lf 3424633)) (node (lf 88521357631633) (lf 118211393151111) (lf 1941613) (lf 95668115193886))) (node (node (node (lf 352267) (lf 12885639232) (lf 352267) (lf 352267)) (lf 102816082649227) (lf 133605092909203) (lf 8389369917)) (node (node (lf 47832447000599) (lf 16108003440) (lf 47832447000599) (lf 47832447000599)) (lf 102816619585683) (lf 136903761928345) (lf 3473729)) (node (lf 51131384569877) (lf 12550750362) (lf 860261) (lf 105562780467216)) (node (lf 123705863905425) (lf 14564335817) (lf 1657386792527921232) (lf 11678277678))) (node (node (node (lf 5301985297) (lf 15436636262) (lf 5301985297) (lf 5301985297)) (lf 97318524510375) (lf 16443482325) (lf 3326211)) (node (node (lf 118209782145171) (lf 136355683172466) (lf 118209782145171) (lf 118209782145171)) (lf 12416622741) (lf 68725987057749) (lf 3490135)) (node (lf 88521357615255) (lf 12953518240) (lf 131407143526599) (lf 100065759117336)) (node (lf 10773348927599370633250) (lf 15906513101) (lf 7852679219) (lf 1335402)))) (node (node (node (node (lf 1335435) (lf 113261912113206) (lf 1335435) (lf 1335435)) (lf 127005875314855) (lf 62128917192781) (lf 9150688575524852891828)) (node (node (lf 5570207763) (lf 123159664394326) (lf 5570207763) (lf 5570207763)) (lf 97318524526737) (lf 999917878962077846) (lf 3522847)) (node (lf 119309428007061) (lf 66524279136281) (lf 14966972575) (lf 3342697)) (node (lf 53330676293663) (lf 1876181) (lf 136904835915945) (lf 13087506460))) (node (node (node (lf 9740205152083120300038) (lf 12482986042) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15637749927) (lf 132505178546321) (lf 1024107)) (node (node (lf 29139004497941) (lf 16912449626) (lf 29139004497941) (lf 29139004497941)) (lf 8855234388183685070992) (lf 123709622509769) (lf 3277107)) (node (lf 50031738740763) (lf 136902151184537) (lf 123709890961569) (lf 3539321)) (node (lf 106113677910169) (lf 7896134315035445444742) (lf 139104127393965) (lf 13087522846))) (node (node (node (lf 11476885643) (lf 12885770304) (lf 11476885643) (lf 11476885643)) (lf 4094009387) (lf 6241820755) (lf 16980541660)) (node (node (lf 47832447049751) (lf 16912449637) (lf 47832447049751) (lf 47832447049751)) (lf 6863008549520194945170) (lf 9150593986187708924056) (lf 3178821)) (node (lf 86322065875085) (lf 35738221977629) (lf 1941733) (lf 9664413712)) (node (lf 8265006124671624773784) (lf 14564270217) (lf 132507192107185) (lf 12886237248))) (node (node (node (lf 3154370567) (lf 16241279043) (lf 3154370567) (lf 3154370567)) (lf 96768768688294) (lf 1540279456911474758) (lf 3514795)) (node (lf 118209782145159) (lf 1396146674501828646) (lf 68725987057693) (lf 3318163)) (node (lf 87971601793174) (lf 680003) (lf 1071984270166999238) (lf 113259898847256)) (node (lf 1417385) (lf 15906480269) (lf 134706483585203) (lf 16241680498)))) (node (node (node (node (lf 873787397950750854) (lf 12214640694) (lf 873787397950750854) (lf 873787397950750854)) (lf 127005338427527) (lf 132505178595533) (lf 1693419988130267224)) (node (node (lf 5570256915) (lf 131955757547606) (lf 5570256915) (lf 5570256915)) (lf 132503030849705) (lf 66526426882133) (lf 3260709)) (node (lf 6789122479188201341064) (lf 136901614297269) (lf 1585320401323098192) (lf 3457393)) (node (lf 35736342732817) (lf 56630687948871) (lf 132506789159081) (lf 123155772080156))) (node (node (node (lf 92919001391241) (lf 12483117114) (lf 92919001391241) (lf 92919001391241)) (lf 12416524425) (lf 8855378520966094717072) (lf 942171)) (node (node (lf 99516339658901) (lf 15033253984) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 119311441666201) (lf 3424567)) (node (lf 102815008792731) (lf 9150449853405433594008) (lf 1013431976714698912) (lf 3383707)) (node (lf 123708011454623) (lf 5973286983) (lf 16175194319) (lf 123155906297886))) (node (node (node (lf 95117487743115) (lf 13825065027) (lf 95117487743115) (lf 95117487743115)) (lf 15906218155) (lf 6241820693) (lf 1958111)) (node (node (lf 87421443301511) (lf 136354877866086) (lf 87421443301511) (lf 87421443301511)) (lf 4094074931) (lf 6107586635) (lf 3293511)) (node (lf 720662262378037388) (lf 95509714816837451367415836) (lf 1612345848116297798) (lf 9664544784)) (node (lf 352291) (lf 58829979639883) (lf 132507057660081) (lf 14362632278))) (node (node (node (lf 1187857) (lf 117661569302606) (lf 1187857) (lf 1187857)) (lf 130853629149350) (lf 122610110882003) (lf 3211529)) (node (lf 7896026202252887867526) (lf 101717107957927) (lf 139103322218701) (lf 3490145)) (node (lf 122056529404054) (lf 1728707) (lf 1071983720075411622) (lf 15369175064)) (node (lf 1876141) (lf 8781650092566125297862) (lf 134156727763122) (lf 100067235512366)))) (node (node (node (node (lf 319495) (lf 131953610063926) (lf 319495) (lf 319495)) (lf 8486322021408760414342) (lf 132506252353743) (lf 136905641238745)) (node (node (lf 12013707411) (lf 15033172058) (lf 12013707411) (lf 12013707411)) (lf 106114751766673) (lf 66526426882121) (lf 3309867)) (node (lf 7969822190145161576584) (lf 101717107875993) (lf 12986944727638820388896) (lf 3309941)) (node (lf 53328528744465) (lf 113812943986823) (lf 9150634525732254580904) (lf 131951865233436))) (node (node (node (lf 900812294115631238) (lf 138550948364346) (lf 900812294115631238) (lf 900812294115631238)) (lf 1400875) (lf 50033618214931) (lf 745531)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 102816619602099) (lf 136903762026649) (lf 3277117)) (node (lf 102815008776331) (lf 1531963) (lf 106994141370980030466244642) (lf 10939924496)) (node (lf 106113677893777) (lf 14027399367) (lf 16040714415) (lf 131951999451166))) (node (node (node (lf 918828891648401546) (lf 1597530) (lf 918828891648401546) (lf 918828891648401546)) (lf 1062946280693907596) (lf 16443416787) (lf 3195139)) (node (node (lf 118207768879239) (lf 16643981418) (lf 118207768879239) (lf 118207768879239)) (lf 7852171285) (lf 68725987057755) (lf 3342675)) (node (lf 990878240020267148) (lf 1441187618913386528) (lf 131407277777123) (lf 138548129792016)) (node (lf 1400995) (lf 14027432139) (lf 1085498367650955440) (lf 15033720928))) (node (node (node (lf 936836693155217544) (lf 15369617486) (lf 936836693155217544) (lf 936836693155217544)) (lf 35737416622097) (lf 119311441649815) (lf 3244315)) (node (lf 84626873552489231146975240) (lf 101167352135830) (lf 139103053652125) (lf 3260771)) (node (lf 18144022470673) (lf 1646787) (lf 66527500754985) (lf 133051108442136)) (node (lf 30239724216359) (lf 1071978771065200838) (lf 112434676543674628493180980) (lf 11677679662))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fe614182890ff1 0x1fe43a082810e8d 0x23b620483f48ff3 0xff2477c3c70721) (w 0x1d52478c401077e 0x1cdc38148f380c6 0x1a1639b86848e07 0x23de0b288f58d86)) (q (w 0x22f2352c7290d49 0x59247cc8b50af6 0x19c436548fb825e 0x1b2247ec3610d97) (w 0x23fe34683610cde 0x1c9a480c1230689 0x241636289038e52 0x24261b089078c32))) (q (q (w 0x1c5639387290e29 0xe42485c3c7099d 0x1cdc35144b7896e 0x243634287248d47) (w 0x1c9e39387290de5 0x244630d890f8a3a 0x185a489c18f0a39 0x1a1437846178af6)) (q (w 0x245e39b8724922b 0x1c9248cc7370de1 0x104c3aa491b8e06 0x104c39e491d91aa) (w 0x1bbc34c491f8f7e 0x24861be81e70da6 0x1ad2383c66d0e0d 0x8bc2d04917922e)))) (q (q (q (w 0x24961ef88ee9247 0x1a3a493c7270c35 0x80c13249298ce2 0x24b614083609257) (w 0x24be45484e10f3d 0x123a498c0d702ed 0x18f4417493381be 0x62c3a849358c76)) (q (w 0x6943c94937831e 0x129c446877109c2 0x5ec28e851b0936 0x78416680169273) (w 0x1ab639886ac9277 0xbba49ec0ed02f1 0xba4309493f861a 0xefc1e3848e9283))) (q (q (w 0x251614882729287 0x19324a3c2e1059d 0x18042fb494984ae 0x253619281fa9297) (w 0x5da4a7c4c30a71 0x1f5c00b495181b6 0x1be437b495390b6 0x146c4abc6c912ab)) (q (w 0x1b7638c86dc92b3 0x14e238cc2a706d5 0x19ac35b495b8856 0x257648a851a8cd7) (w 0x20bc4afc631107d 0x217c3ed801692c3 0x20bc09c813b0fb7 0x21043e7801692c7))))) (q (q (q (q (w 0x1f7c43180168f9f 0x20a43e580168fbf 0x13cc20d83908f97 0x259629a853909ee) (w 0x14da4b3c3a507ed 0x12f41c884f7082a 0x25a628389650986 0x25ae27b84f30721)) (q (w 0x25b6328825b06d1 0x12da4a6c32b1299 0x19b435344ad895a 0x1a9e2a8864c896f) (w 0x10541c8496f8a9e 0x1f863f0801692e3 0x186a4b9c7370d69 0x25cc3614975920a))) (q (q (w 0x1aea4bcc2f312ef 0x1a34179897b8cde 0x153c2a8864a92fb 0x1b8e39486e292ff) (w 0x260e23989818d12 0x1c944c2c7370dc1 0x1a224c4c473130f 0x1f2400b498b8cd6)) (q (w 0x19c435447c9901a 0x1aa614683688ce3 0x1bc24c6c2150605 0x19bc346498f930a) (w 0x1a3611781fa8cdf 0x2054424830d1179 0x264e09f81749323 0x1a5c15e86630d5d)))) (q (q (q (w 0x22443eb81fa8cc7 0x77c0f083428faf 0x26544b7894c932b 0x23443fa81fa929b) (w 0xc94195894d0feb 0x79c334869a932b 0x1a6e12382768cd3 0x90c1a182f704ed)) (q (w 0x4f40688172932f 0x266e30086289333 0xd0a4cec5050cb1 0x1a324cfc36504a6) (w 0x18a431585510c06 0x15442fa468d83ba 0xd0a4d1c54b1343 0xd7a4d2c345009e))) (q (q (w 0x78418149a792ae 0x4f43ed49a983ba 0xddc24849ab827e 0x143c0bc49ad86e6) (w 0x26c60768176935f 0x17d24d9c29b06c9 0x141c32c49b58c02 0x26e610a8274936f)) (q (w 0xffa36dc7370db5 0x180431249bb8736 0x26fe2d585dc937b 0xda2352c6a50d6d) (w 0x7241b346b78542 0xeca4e1c31b1383 0x18fc45343b386e6 0x15d249ac935106e)))))) (q (q (q (q (q (w 0x15da4e2c2150b7a 0x156a4e3c37306f2 0x195c34d49c98af6 0x1f1c3fd80168d37) (w 0x26b44d480168f8f 0x11a40a880bc8ff7 0x1f5400b49a9813a 0xb8c05e47d590b2)) (q (w 0x1e5c095889e9397 0x152c2a885f2939b 0x8760ee821c939f 0x167a4e8c22f0bbd) (w 0x274e2ee85db0792 0x2756103829304e9 0x189a4ebc2bf0685 0xbfa4ecc54d0aa2))) (q (q (w 0x177a4edc0d3058e 0x1c5a4eec3c7079a 0x139444f49df8cda 0xcda272c797117e) (w 0xce219bc33b03e2 0xd8219dc1ef03ea 0x6940b949e184fe 0x7d419a49e381b6)) (q (w 0x80c45249e583de 0xadc1a149e79026 0x1c9c28f49e9847e 0x16ce2a785b28a3f) (w 0x9ca4f5c2e10689 0x1cc432d49ed8486 0x79c001869113df 0x27ce253861a93e3)))) (q (q (q (w 0xfa4fac4650179 0x196c00149f7879e 0x6a40ba465b8cba 0x19cc35a82f08cbb) (w 0xbcc48b861c8ce7 0xc2c186878093f3 0x27f6153836493f7 0x186a4ffc41d0721)) (q (w 0xc3c4f94a01861e 0x147e253851f13e7 0x10d2501c2030ab9 0x28162ed85dd0792) (w 0x1872503c30d06c1 0x19b43634a098af6 0x17f4327466d8e2e 0x282e231860e8e2f))) (q (q (w 0xd74506c97705e1 0x28460318750941f 0x137438b4a138f6e 0x285e12d8272942b) (w 0x193250cc22904e5 0xd9250dc5a70bfa 0x175c2d84a1d8632 0x287e14a82748baf)) (q (w 0x1762510c5a70ca1 0x80c1774a238b12 0x289e2338650944b 0x172a514c6090c9d) (w 0x9fc3ac4a2b84f2 0x9841408a2d900e 0x28b63fc8a2c945f 0xffa518c30f10a5))))) (q (q (q (q (w 0x19c3a34a33873a 0x28de2d485ca946b 0x1002382c7290e09 0x259a51cc5bb074a) (w 0xa424849678b76 0x11841c84a3b804a 0x28fe01483f8947b 0x167a520c0671085)) (q (w 0x290e2ec85dd046a 0xe42522c4630721 0x9da523c4a9095e 0x16dc32c4a498b7e) (w 0x29361d384909497 0xe42352c6a504c9 0x7bc19e4a4f8982 0x294e250861a94a3))) (q (q (w 0xac615981ef0561 0xff2159c2b70695 0xb841994a5580a2 0x18a411c859c94af) (w 0x8d43154a598c4a 0x29761e083fe94b7 0x10024b8c41b12e1 0x8ac10e44018b7e)) (q (w 0xc0c530c2ff14bf 0x1db43b2801694c7 0x7d415783688ecb 0x27bc3674a6583e2) (w 0x15024f7c37d0006 0x7a400b4a678b7a 0xd9c118833883d3 0x10ac1c84a6986d2)))) (q (q (q (w 0x14f629e85f494d7 0xd9a536c2c90605 0xf1c29a4a6f8632 0x1a9417a4a718a6e) (w 0x29ce0da81748d4b 0xe422a0c54b0a81 0xeba01dc1f30076 0x269c28c43af8782)) (q (w 0x29d6209851c934f 0xd1253bc6f90e35 0x12b44994a798592 0x29ee23385f29267) (w 0x29f628481b11331 0x189253fc49d0a31 0x18a2540c599096a 0xd82541c6250472))) (q (q (w 0x2a1e1788a8592ee 0x2a263fb80630e85 0x179c331c66303cd 0x18ec4544a8b85b2) (w 0xf941f68080951b 0x5944c08470951f 0x245648a85189303 0x3140b24a9182ca)) (q (w 0x2a5616485fa9527 0x2a5e17285ef0c1d 0x10da54cc97506b9 0xe1c29985350382) (w 0x161c2ef4a9b8716 0x263c28e4a9d8cae 0x6ec1b34a9f88e6 0x130c25e83909543))))))) (q (q (q (q (q (q (w 0x12ee25d8a4e9547 0xd0a212c42514d5 0x4a40b24a4f85ca 0x129c487861c94d7) (w 0xe94248490f8af6 0x286413b4aa58a16 0x5da553c5bf1433 0x29dc37b4aa9835a)) (q (w 0x29de16485f48def 0x1b9a555c13702e9 0x11cc4bdc2f112f6 0x2abe15b82f0955b) (w 0x11c24c5c98b05e1 0x1a3c370816509b2 0x1bec37886cd0e6e 0x171a370c0cf0d1f))) (q (q (w 0x260c0b245c78812 0x101c28e4737819e 0x2ac6152836a9307 0xd0a559c2290439) (w 0x1b8428c4ab58592 0x1b5636a837c8dc3 0x1ad628c89190d69 0x14e2373c6f90dcd)) (q (w 0x1943d34919838e 0x1b3435e4ab78e82 0x1224013848a8d7b 0x2aee4b5864e9573) (w 0x122255ec6bd05e9 0x122255fcab90762 0x10242e54ac18926 0xbfc012821c9587)))) (q (q (q (w 0x33c0b24ac585fa 0x1bf439886ce958f 0x1bbc38f46cf86fa 0x1bf61be85ff0da6) (w 0xc022abc57b0aad 0x1b8c23847318462 0xbf2565c6f31593 0x8ac3154acd8632)) (q (w 0xdf2567c58f0ae2 0x248c2bb46d18da2 0x180432649238ade 0x2b4e300864a95a3) (w 0x18ac56ac22f0b39 0x11cc4c7851695af 0x124407084ce931f 0x1b4c1be4ad98912))) (q (q (w 0x17ec172861286fb 0x17b41a146d38be6 0x33c1784adb8c9a 0x2b7e06c817695bb) (w 0x2b8629b84610a71 0xd92571c1370689 0x25ac3254ae58472 0x23b61cb88ec95cf)) (q (w 0x1762574c3a50911 0xc2c1b04aeb8b0e 0xbfc01282fc95db 0x2bc6287865895df) (w 0x15024e5c09f1395 0x784169454183c6 0x86e0ee821a85a7 0x183a224c3770891))))) (q (q (q (q (w 0x1544308460f8aa2 0x150e0f185428c23 0xb421d6c3730759 0xddc22542d183c2) (w 0x9260ef82488897 0xec210fc1dd043d 0x154430643b186e6 0xb3e0f082ce8c1b)) (q (w 0x184a4a0c5511281 0x77c12546138aa2 0xf661ba83d88497 0x24922d8c54f0b61) (w 0x15342cd492586ea 0x16762a6859c8b37 0x167a2d0c54d0b41 0x7844a3459f8a9a))) (q (q (w 0x259e2858966928f 0x282a516c3591459 0x143c2004a0b8aa2 0x299e0f18a6695e7) (w 0x2a5a1d7c373075d 0x151c2c14a978aa2 0x17fe2a485fe8b07 0x1612120c1d70481)) (q (w 0x76415e45858a8e 0xdbe1b78442857b 0xe62102c1d50409 0x76c29f436d86da) (w 0x110e2858a4c8733 0x5da29fc54f0bad 0x142453945d78a1e 0x25962838964949b)))) (q (q (q (w 0x2a6a539c50d02f1 0x15245454a9b89ea 0x199633280029517 0xa333c6670005) (w 0x1984001465f8cbe 0x198634881e68007 0x79a348c69303cd 0x1a5c0f346938d2a)) (q (w 0x79e34c81e68d2b 0x19e2341c7350d05 0x1be433d46798e52 0x19f6366867c8cf7) (w 0x1a4232fc7330cbd 0x1c8c00146918e66 0x1a4e39186928007 0x1bfa34bc7230da1))) (q (q (w 0x1c4434a46998e22 0x1b3637786d68d2b 0xdf2332c6ef0cc9 0x1b04340437d8dde) (w 0x1a8636086a08d03 0x199a359c6c10d65 0x77400b46678d82 0x7b60f6801683bb)) (q (w 0x5a0f1c1e3002d 0x78400b41df83be 0x7ae0f5801683c3 0x5a360c7a5002d) (w 0x1fac00b46d18fde 0x1bbe3c380168daf 0x5a37cc7f1002d 0x1cfc00b46ff8fce)))))) (q (q (q (q (q (w 0x2600481fa802f 0x7ea007c00f03f5 0x1f440fd40138026 0x15141b8839883f7) (w 0xe6643287e086e3 0x150a2a2c3790a81 0x152c53345438a96 0x1c8e22f8a968e23)) (q (w 0x7ea0f1c37903c5 0xf9c29f41fb90ca 0x1b063d786c08a7f 0x1b5a368c8710da1) (w 0x1e3c37746d790da 0x1be643986f88ddf 0x5a37fc86b0dfd 0x76454540178e92))) (q (q (w 0x127c24b837c8e53 0x1cce31d8804892f 0x78239ac2f9128d 0xd7239fc00f0012) (w 0xfac2ee434d869a 0x1e1e02782488e93 0x1e9600380a714c5 0xd123e8c1410689)) (q (w 0x199435847e18156 0x1fae35e82f08fcf 0x290a3f7c12b158d 0x117453d47f18b56) (w 0x17d422f85fa900b 0x21c62dd865890cb 0x16ca521c5670cb1 0x299e2ec85df04b6)))) (q (q (q (w 0x112253dc13502e9 0x2b42244a8b814e 0x109c0e08536952f 0x241430e4af589f2) (w 0x176413c857906c2 0x16d432c49058bba 0x4c00487c695ef 0x83c19e4af9801e)) (q (w 0x14f257dca6d05fe 0x38c17f453d856e 0x12845644afd8596 0x8a417e4ac98d12) (w 0x2c06062898095ff 0x28aa581c4470921 0x3145644a2b8b4e 0x2c1606384709593))) (q (q (w 0x2c1e39287170c35 0x1c2c2c14b09930a 0x19b42e6470b8d22 0x2b43d24b0b86c2) (w 0x2c3615b83448f4b 0x2be2587c23300fd 0x137432848039006 0x143406d848a95f3)) (q (w 0x13f427f83909623 0x254258ac6511627 0x6841ae49518a1a 0x1224053844a962f) (w 0x16242b74b19891e 0xda258dc3a10b6a 0xe842b74b1d8556 0x17741e485da963f))))) (q (q (q (q (w 0x2c8e06d848e9643 0x278a592c2ab0bbd 0x11142f949e38a1a 0x3842474b278c0a) (w 0x2cae30385f49653 0x101436a806b0ccd 0x12400e8666880b 0x24c1b7401d87ea)) (q (w 0x1b7a024c46f08e6 0x11cc049836f003a 0x1bb4278401d88de 0xaac1b540938d2e) (w 0x1a5e1d0848889e3 0x1bb61ae89570a31 0x2cb62bb83c30ae1 0x1462493c9270a2d))) (q (q (w 0xeac2474acb9596 0x25764ae8164965f 0x17d2598c6bd155d 0xd1a599c607058a) (w 0x109429b4b358276 0x2ce61118668966f 0x1f8259dc39708dd 0x94c3c340ad815a)) (q (w 0x299a59fc345167b 0x299e1c285b50b12 0x2f25a0c2c905f9 0x26e08f81210136) (w 0x2cba5a1c6690e41 0xe8c2474b4581d6 0x2d2618e8364968f 0x15c42b780290435)))) (q (q (q (w 0x249622d89249697 0x32e22080cb08e9 0x12ae25a84ab0721 0x2cba58fc58d163d) (w 0x12fc1c84b2f81de 0xcbc1b54b4d898e 0x11841f288ee969f 0x2d46197862a91df)) (q (w 0x2d4e30583170c4d 0xb425aac60b0c9d 0xd0c5abc3470152 0x2d6e163830296b3) (w 0x15ba5aec17b00fd 0xf1c5334b5f88f6 0x2d864ab851c94cf 0x5925b1c6f70a35))) (q (q (w 0xb142fb4b658186 0x1b3c1b84b678c06 0x2da602d807c8d9f 0x17d25b5c5ad0c99) (w 0x2b1254bc5f3152e 0xb841a14b6d8592 0x2dc611a859c96df 0x2dce2ca85870439)) (q (w 0xe42582c49d1609 0x1bdc2e54a299452 0xe1c1cd8b1896eb 0x2dde2dd83fe9633) (w 0x14025bcc7270a31 0x8042ac4b7b870e 0xc741b3457f8afe 0x2dfe1f08a3c96fb)))))))) (q (q (q (q (q (q (q (w 0x15d25c0c4030a2d 0xc141774b838af2 0x111c073848a970b 0x259c1f185d8970f) (w 0x2e2620b85b70b0e 0x122a4ffc41713fd 0xe2c2644b8b888e 0x16dc52e4b8d870a)) (q (w 0x2e3e0d4836894bb 0x14725c8c2cd0695 0xea45bb4b938936 0x2e5622d844a96ef) (w 0x2e5e2c783310c55 0x19625ccc3e70721 0xe2c2d84b9b8a16 0x2e7e16e8618973b))) (q (q (w 0x17325d0c90d13e5 0x104c53a8ba38dee 0x10f621e8470974b 0x2e12591c4ad1645) (w 0x24ec1a24b858d7a 0x1cce39987fe974f 0x25aa5d4c60b0c51 0x2eae29c85370982)) (q (w 0x12ea5d6c6070c9d 0x96c3264baf882a 0x189c23186109763 0x104c5ba8a749767) (w 0x9405381dc96eb 0x9d410b8540976b 0x2ede1d3848e8a83 0x1f225dcc63b1039)))) (q (q (q (w 0xc444114bbb8266 0x2efe03387f6977b 0x2eea5e0c04f03bd 0x1d43d44bbb826a) (w 0x13e427a83909787 0x26fe21489be978b 0x2f1e13d827d03cd 0x2064009800f0f91)) (q (w 0x116c2f94bc98012 0x1944074bcb88c6 0x2f3e22d8448979b 0x2a9e553821f04ed) (w 0x5d25e8c20b0ae1 0x6ae28481370356 0xf6222dc45b1515 0xb141a143df87be))) (q (q (w 0x2d0e5a185fe97a7 0xdaa5e4c8191791 0xd9a5eac2a50656 0xa7c1b44bd7864a) (w 0x204c31f880897b3 0x2f76166834497b7 0x2f7e05a813902b5 0x246e30e891b0ab5)) (q (w 0x2f860ae809d02c1 0xd0a5f1c20b04e1 0x2f225f2c3470152 0x17fa5f3c3250656) (w 0x1ac438f82bd0c66 0x2fc3f546b185b2 0x2fa60cc87848fd7 0x2fae2448bb5091d))))) (q (q (q (q (w 0x274a5f6c25704e5 0xd825f7c1ef0522 0x2e54247497992f2 0x2fc605281e0972b) (w 0x17ec2f982e5059d 0xf7e1ef83fe859f 0x24942474bf395e6 0x110c579892587fe)) (q (w 0xf041d84443874e 0x27c2579c4910916 0x77413b424f849e 0x3ac2214bf583be) (w 0xc2c4bc44438b7e 0x15dc117821a92f3 0x4d40b84bf78ade 0x2fee1e6857497f3))) (q (q (w 0xbd25fec3a50aed 0xfac2804bff8cd6 0x300e327864d1803 0x99417a823f0565) (w 0x2332159c6a312e6 0xa0457648cd93b2 0x28e44928aa495db 0xa841b24925874a)) (q (w 0xf341e1848e9473 0x1b0c4b982ee980b 0x30260338750980f 0x250c4dd4c0b8366) (w 0x3a407189529377 0x1400680f6981b 0x30462fe8616981f 0x1f6a609c2031169)))) (q (q (q (w 0x2fea60ac0d101ae 0x19425fdc5bb073a 0x2ebc5d54c178b5e 0x30661e083b2975f) (w 0x176260dc60114ed 0x1d439e4c1d8b26 0x18c3a54c1f80ce 0x204610cc1f0f62)) (q (w 0x222c31888789847 0x239431888a8984b 0x30a603a87b6984f 0x11c2609cc131029) (w 0x6343a34c2b819e 0x1cca616c8490f5a 0x18c444f4a25944a 0x18c44124c2f917e))) (q (q (w 0x18c44234c319026 0x30843994c3390aa 0x30de06b802a986b 0x30e642180750f59) (w 0x232c00780090da1 0x2be62d38af89877 0x30f6149828d0011 0x30fe149828d0e7d)) (q (w 0x20cc00780090f95 0x77c0ee82708f97 0x31060fd800f0012 0x310e068813d02dd) (w 0xd1a3e5c0130f95 0x4c6204c45827e 0x311e22e844a9883 0x1ee4004800f0d81)))))) (q (q (q (q (q (w 0x1f3a624c7b90026 0x212c004800f0026 0x25162dc89449897 0x313610980dd0605) (w 0x313e2fa88651281 0x176c2ef83e70b65 0x314e089817698a3 0x1f3a5bccb790c35)) (q (w 0xcd262ac13d027e 0x315e11582e105ee 0x9c262cc3a90055 0x112262dc2310456) (w 0x317e2fb8c5d88ba 0x183a630c50d0c9e 0x16e42d84a27944e 0x193c326824907d6))) (q (q (w 0x16e41244c639292 0x119c32882570b62 0x2fba632cc630716 0xd1a5f7c5ad0b72) (w 0x289c3064c678486 0x102c20988848c1b 0x137c27087a2944f 0x4fc09e87de98d3)) (q (w 0x6c40bb4c6b9062 0x314c5f54c6d8a12 0xd040ef83030052 0x14344d6804f027a) (w 0x1c442fa4c5381b2 0x22b4253877298df 0x31ce602859e98e3 0x243a63ac4250bbd)))) (q (q (q (w 0x19c4154c778826 0x31de0cf8c7698f3 0x58263dc5bd15e5 0xfa627c853707d2) (w 0x2e5651d80291729 0x22109c2130605 0x29ca63ec327065a 0x19c3a14a7381da)) (q (w 0x1e5427788ae98ff 0x19c43c4c6998d2 0x19c3ab4c818e9e 0x321612b86509907) (w 0x45a643c5b50a89 0xcc4fac11f13ea 0xfac2d84c8981ae 0xba4645c64f0c9a))) (q (q (w 0x323e1048274991b 0x7ea648c21704ed 0xfb402f4c938526 0x140a1f6c15702b6) (w 0x1392281c385070e 0x140c53844e598d2 0x325e196836a992b 0x32665ee80ab0bed)) (q (w 0xd9a2d4c5a90f79 0x67c5ba4c9b991a 0x2ae40784c9d894e 0x85c13a4c9f8916) (w 0x109c21683909943 0xf242e98432884f 0x9413a45d387ce 0xf944b585009947))))) (q (q (q (q (w 0x1ef2652c4671626 0xf3456a4ca78c5e 0x2b5a654c6270c52 0x32a43088463070e) (w 0x1e9e61087a695af 0xb94527804f0689 0x95c12d82709957 0x102428d4cad8cae)) (q (w 0x329e65387c4995f 0x32c63dc87af12d6 0x462659c57b0b91 0x28842e54cb58072) (w 0x147437a89df1443 0x1f0431b87b4996f 0x288e2da8a229973 0x32963268ca50ca1))) (q (q (w 0x10bc20e82910f4d 0x2c842dc87a69977 0x16b420e842f1976 0x1e9e31f87b4883b) (w 0x10746524cbb8f56 0x10763d787b90b5a 0x17742f085b50b3d 0x32f6305864c8b3f)) (q (w 0x1ed465fc63b0f79 0x330e31a87c09983 0x31d2662c4250a65 0x28ca662ccc50cae) (w 0xf5c3da4cc78a0e 0x3326217839087af 0x1ed247ec27911f9 0x18fc3d54ccb89be)))) (q (q (q (w 0x15c411a8274999b 0xe142d04ccf8416 0x107620e85dc99a3 0xfe61fc865707f5) (w 0x124c24d862b0f85 0x334e2db85de87f7 0x2040df804d00c1 0x33561c283c5010a)) (q (w 0x9ca66bc31d05f9 0x12843b44cd9851a 0x12843b34cdb907a 0xf242d04cdd9046) (w 0x1d9425086f899bf 0x338e18e862a99c3 0x339624d84a10ee9 0x33943c0849d1179))) (q (q (w 0x223c253877099cb 0x33a618c836a99cf 0x339c44d4ceb8526 0x127443b4ce599ca) (w 0xb9417e4ce78ede 0x33be3fd895299db 0xd92678c5450bf5 0x2941694cf3851a)) (q (w 0x195267ac30105fa 0x19561c584f30b62 0x47a67bc3cb007d 0x256a67cc03301be) (w 0x308267dc3851546 0x9d267ec41f0862 0x33ba67fc235045e 0x3b449e813f027a))))))) (q (q (q (q (q (q (w 0xe141ec88f0927b 0x2d960be8b649a03 0x31f400780130dfd 0x31f619683271186) (w 0x3102681c397153d 0x34162a585450416 0xd141a3824717e1 0x341e2de865897e3)) (q (w 0x1eda684c32f06cd 0x24de49b873d0346 0x2f22685c3cf00fd 0x14e2686c29f054a) (w 0x2f343a14d0f948e 0x3446204851c979b 0x344e06880d70f91 0x34561c2838b0995))) (q (q (w 0x1c422a1c3790a85 0x96c29f471186f2 0x2ed61bb8bb48a7f 0x311a22dc47908b5) (w 0x153456a44798156 0x2bae2da8aea95ab 0x2f9a606c0ed1819 0x24dc6164be78636)) (q (w 0x2f5e0dd8bd6926f 0x2dda5eac1c517a9 0xdd45bf4c2d8a1e 0x311e0dd8d0896ff) (w 0x2ba2684c0d91a25 0x4c39f4ae98a16 0x179e2f386b08e7f 0x2aa2358c5bd17c5)))) (q (q (q (w 0x7dc5f74be381ae 0x2ff62dd8bfc97df 0x2c62109c0ef0425 0xf1c52e4b198a16) (w 0x110e285844294bb 0x24ca63dc65718f5 0x273c36949338016 0x2a9e2df8aa68da7)) (q (w 0x26ea591c50d1645 0x142c49249bb8a16 0x326e0fa8c9a924b 0x3222654c9d91951) (w 0x1c442a04c8983e2 0x2fce2878bf28a83 0x3d607a800701f1 0x2c6207cc1fb0e7d))) (q (q (w 0x16fc63d473f896a 0x31ee1668c989633 0x3222492c5bb1249 0x143449e4c89800e) (w 0x15060058540927b 0xd9264cc2570b61 0x1441ec4d138676 0x1f2e41987ca9a2f)) (q (w 0x184e43286130be9 0x3405a813307d9 0x1d0c2098814816b 0xd921f6c1b3036e) (w 0x102c3c84d198626 0x81c6204d1b8e76 0xc4c4014d1d84ea 0x1c10e48038632))))) (q (q (q (q (w 0x153c2ed421d85a6 0xe5c46c4d1f8a9a 0x85465448d99116 0x3c0fd81dc9a43) (w 0x348669083009a47 0x1682692c1950f19 0x1cf2596c571165a 0x14da693c7b70396)) (q (w 0x201454b4d2996fe 0x34b602d80829a57 0x21ea697c1a906cd 0x2fd2698c751081a) (w 0x30f45fac00f0026 0x34ce146829303f6 0x254c606850d1359 0x10f44474c0d8016))) (q (q (w 0x251221ec8bb113e 0x17f448849458486 0x10762d6841c9a6b 0x50269bc45f0915) (w 0xfbc0304d398146 0x34f61508b489a77 0xd1269fc0a30689 0x7d44eb8d418f0e)) (q (w 0x35161538a1c9a87 0x27426a3c0e105fd 0x9140a049d18a56 0x35261a28343015a) (w 0x17da6a5c2c9189d 0x19426a4c2c91a92 0x83c2a24d4d8b5a 0xb245a08d4f8c26)))) (q (q (q (w 0x16b43068b6a9aa3 0x355612b83429aa7 0x2d026abc5070a6d 0x78a6accb6d0452) (w 0x152c004800f0026 0x357615f80f89ab7 0x3c6afc01303b9 0x99c1b24d6183f6)) (q (w 0x1a5435f4d6393ae 0x359614983648d7f 0x1440a04d67865a 0x2042028cbe5068e) (w 0x15ec30c4cdd99ba 0x35ae2df89b69ad3 0x199a6b6c56b07f1 0x35726b7c127024a))) (q (q (w 0xda26b8c29f054a 0x1c9c30b4d7384a6 0x2d0401282fe9aeb 0x357417f4d778592) (w 0x32326bcc025041a 0x18343264d7b83ea 0x1c8c23c864e9afb 0x26b41e08a3c8e47)) (q (w 0x183a6bfc48b0922 0x2e766458d7d173a 0x151438883ab0ae9 0x360e0a681409b03) (w 0x36161e483c70c55 0x18421cfc39f07f1 0x3082308c2c9057e 0x28c17f4d878a0e)))))) (q (q (q (q (q (w 0x2e7412d8d7c9b13 0x3636141873c9b17 0x1eec6c7c5bb1841 0x364e07382fe9b23) (w 0x338a6cac21505f9 0x36662ca8d979766 0x726cdc3970f61 0x7241b5401d872e)) (q (w 0x128406389f89b3b 0x16ec4db49f9861e 0x95c2de8248936f 0x368619986289b3f) (w 0x1ddc00780130ec9 0x1bfa6d1c7770012 0x230c009800f0012 0xc7c10383009b4b))) (q (q (w 0x36a61218be49b4f 0x36ae009800903bd 0xc7418c8d5b0c25 0x3c00487d49b5b) (w 0x10d26d7c87f0026 0x36c62ed85df0b56 0x36ce4408203101d 0x189a6dac63d1105)) (q (w 0x1e526dbc64d0baa 0x36dc1b24db98252 0x36ee2c38b4a9b6f 0x30ec6dec6351b49) (w 0x18043058dbf8026 0xa844fe8db70aa2 0x6bc61049fd86ca 0x370630086269b6f)))) (q (q (q (w 0x370e31e863911b9 0x370c41b86351075 0x31e663c8744906f 0x19326dcc12f1b71) (w 0x148c32c4dc38c42 0x174429c4dc58bb2 0x17822e8c65706c6 0x37142e883690a62)) (q (w 0x370c32686230ca2 0xd8c29d45d193fa 0x18243248425198a 0x153c2d584bb0c4a) (w 0xcb42e885ad03f6 0x2aea324c9fd064e 0x7ec32486210b26 0xc9c2e8854f0b5a))) (q (q (w 0x36fa2e8c9fd065a 0x356c2a780f9136a 0x27f4193832d0b5a 0x30ec31a8c7c8c93) (w 0x7ec6ad81e1136a 0x2aee4fe8327065a 0xc9c55d86a70011 0x2aee32489fd065a)) (q (w 0x192455d86a7001d 0x2aee4fe8327065a 0x192455d86a70025 0x1a9e4fe832d064e) (w 0x27f42ed862116d5 0x2aee32486a70542 0x2aec63ec5b90e65 0x6fc0d48c209577))))) (q (q (q (q (w 0x182455d85d10a02 0xf942ed85b70d6e 0x27f432686210bc2 0x174632486a70542) (w 0x1a9e06780c30ee1 0x174632485d10ca1 0x3c00980090fbd 0x6640ca87388c93)) (q (w 0x56c025805e9577 0x4bc3c2405f82c2 0x19443c412d825a 0x4ac3c5412f8f6a) (w 0x1d9c0628810998b 0x6243a846a78d4e 0x3c00b4811830a 0x192645986489b87))) (q (q (w 0x1ed2459c0131875 0x80c46b4c3b80c6 0x30ec3a74dc59046 0x1d7403187c29877) (w 0x334e2118cd29b8f 0x93a6e4c0cf05e5 0xda2127c265008e 0x17f429e4dcb8366)) (q (w 0x1c1430c893f0ab2 0x21ea29ec9030cd6 0x23d4563470580ea 0x3026604887a91eb) (w 0x21ea47ac8f506bd 0x35c0bc4dcd9852 0xc2c0c3835c9b9f 0x35406f81de9ba3)))) (q (q (q (w 0x32ac69f81dc81ab 0xba417e82ff004a 0x18fc44f4cab85ca 0x37560d98c089ba7) (w 0x1c826ebc1b91421 0x153431246b38d66 0x1fe44284dd98aa2 0x8cc15647f9945e)) (q (w 0xda2156c08300fe 0xbdc1384a2f8532 0xe0c36942718686 0x2ad26edc37906ee) (w 0xb242fb4ddd848a 0xc2c5068aec9bbf 0x3786052848a941b 0x253a6f1c7110491))) (q (q (w 0x7d4528494f8362 0x379631f888c94a3 0x32b26f3c2211241 0x96c0414de9842a) (w 0x18c3d94deb84ba 0x37be3fe8ded8e9a 0xdf26f8c0d702dd 0x103c3674df389ce)) (q (w 0x5d409a89528d9f 0x37d631b888c826b 0x11e13280470481 0x90614782950fad) (w 0x139e27584e70da9 0x37ca4c1c4a51305 0x33fc59644eb89d6 0x4e44a94df38ae2))))))))) (q (q (q (q (q (q (q (q (w 0x37e60dc80849bef 0x189a32ec1370cb9 0x19443b4dfb8b0e 0x37fe13c82729bfb) (w 0x380628384210a71 0x14e429a84f5084d 0x1e4c701caf51546 0x62c0c0888f0e9a)) (q (w 0x216c448817b031e 0x2fca702c1870ee2 0x9dc55380050052 0x344099816e9c0f) (w 0x17ec43284488267 0x38260dd836890cb 0x9d2705c5b90cb1 0xa343eb4e0d8416))) (q (q (w 0x383e7048bd70526 0x384630183270c51 0x2a8a709c0cd0cb5 0xb844d94415882a) (w 0x25664ac83609c2b 0x16b43288b211625 0x172c57c851a9c2f 0x1b1c36489df12aa)) (q (w 0x37966f2882c9c33 0x31d2682cd0504e9 0x11940b04c758b26 0x14dc25e842688cb) (w 0x18043274e1b8a6a 0x387e19289c09c3b 0x1eca710c2e90c9d 0x37f628485071bfa)))) (q (q (q (w 0x334a711c07510ed 0xfac1c84e258af2 0x1d32713c5dd13ba 0xaac6694e2980c6) (w 0x384e0648e1299a7 0x12ea715c4a50a2d 0x38b629b853909f2 0x199603780690cc9)) (q (w 0x1eca717c6050c9d 0x11847134e318d4e 0x38ce33281e69c4f 0x14d271ac0670e99) (w 0x38d443b4e3792d6 0x33262148cc89c6b 0x19326fcc0311bf1 0x11745454e3985d2))) (q (q (w 0xb0430385f705fe 0x37041e68b709517 0xf345894b719336 0x38ee4cd8dc11c3a) (w 0x182c2ce83cd0c51 0xb045954b5396a6 0x38fe2178a229c7b 0x186430e84530bfd)) (q (w 0x162421785de88a7 0x13742d38ad29c83 0x124c2bc89a70b92 0x2c52721c99b1b82) (w 0x1d43fe4e3f9c7e 0x391e1038cf49c8b 0x386a724c4bb0a69 0x16c0b04e1b838e))))) (q (q (q (q (w 0x3936033888a9c97 0x393e46f862f11d5 0x18c4728c62f114d 0x18c431688aa9ca7) (w 0x22bc31b88e89cab 0x1f9c15e4e559caa 0x395e3218a988fcf 0x2cd2503c27f140d)) (q (w 0x18c43a74e59848e 0x90c1384e5b8ebe 0x3c0ee830284e3 0x35740fd80130012) (w 0x126c20588889cbb 0xd7272fc5190a36 0x1b0c5638519028a 0x1aec4b9866f12aa))) (q (q (w 0x398614789ec828b 0xe001867f0261 0x21ea33fc257068d 0x1a0436f4e6380ca) (w 0x4c604b836f0262 0x7f413182750e65 0x2543f3436f84f2 0x18c3a741d983b2)) (q (w 0x1f9e50c87328d03 0x2b1a732c6810e65 0xd5a733c0cf1316 0x13444c043578d7e) (w 0x22bc31d88e08d7f 0x1cca729ce531cd3 0xe5c5014e6b80ea 0x10ec2498aca9407)))) (q (q (q (w 0x2b2e3018b670c52 0x2ad2736c295191d 0xca45654e6f809e 0x398e73187b69ce3) (w 0x1d62739c12b0e75 0x2b1c5444e7580c6 0x126c48a87ee9cef 0x1cea73cc8e30f3e)) (q (w 0x1d7273dc7ef00c6 0x397c28c8e7d8936 0x1e8468d8b929cbf 0x1d2c20487589a37) (w 0x94c1a34e7f944e 0x3a0e0958a909d03 0x1464209849b11c5 0x163c2ba4e858a36))) (q (q (w 0x3a260a683449d0f 0x2782745c0630eb9 0xf342654e8d8d86 0x3a3e314862708c2) (w 0x108c2ca82a90bbd 0x3a4e0638a0c9d23 0x1d9a74ac0110491 0x1daa5dec9fb177a)) (q (w 0x1d8a4fdc9fb1462 0x28c623686a7018e 0x1e0e3b986310f05 0x1d1a04bc0970005) (w 0x19c3ad4a419482 0x3a6603a876e9d2f 0x36ae0fd800f1b55 0x5345aa8e1d05a1)))))) (q (q (q (q (q (w 0x30ec3994e9b8272 0x252430088dc9877 0x266c031875a9d3b 0x18ec74e80f90662) (w 0x18a274fc7330c6e 0x1efa750c60b0652 0x1b2c496881f1cce 0x204201851b0df6)) (q (w 0x44407c8b6b04b6 0x12c54184dd060a 0x180470e899b15a2 0x25bc16881d10282) (w 0x5ec09180a91d36 0x394c75082b70a1e 0x4467508e9e8097 0x95c74fc00d0491))) (q (q (w 0x3a8e70e865105a2 0xd1c61d8111197d 0x30ee24981b912de 0x3a9645386351155) (w 0x472753c9490c02 0x182416889cb014a 0xdc1988a831336 0x18ec74e4ea99d42)) (q (w 0x3aae7538e9d8c6e 0x3ab64b7834701f2 0x30ea757c0630e8d 0x399a61dc50f1d36) (w 0x1eb4405899b060a 0x48c054804b05a2 0x30ec0e88ea91d5a 0xadc287873302f6)))) (q (q (q (w 0x30ee2498e531d42 0x300a756cbb91025 0x18dc3e08eb18c02 0x3ab439b87b51d67) (w 0x2d3420c83f90726 0x74402884bf0022 0x3a6c025814112de 0x5ec09183410152)) (q (w 0x442025ce530a1e 0x2a5a028c34712de 0x5416881118c02 0x142c7518b1306f2) (w 0x2d5474a8b129d37 0x131c25f8e9b03ea 0x25bc1a3868100a2 0x3e2028c7330372))) (q (q (w 0xb42754cea11d52 0x300465e4e9f9d3e 0x3ac4600ce9f16aa 0xd1c7538ea9097e) (w 0x3a747544cbd9146 0x3a746004e9f92de 0xd1c74f84bf1d62 0x37647544c019ca6)) (q (w 0x3aa62c785449d4f 0x300465e4eb5952e 0x12c729805103a2 0x14628787331876) (w 0x18ac2cc8e9d01f1 0x1bec36589e1060a 0x3a8c26e8b130a32 0x16661a387331d42))))) (q (q (q (q (w 0x12fc5898b551d35 0xd1c39e8599098e 0x1ebc3dc817b0372 0x1f022ccc50f0f6a) (w 0x12fc75947c18c6e 0x7443da83471d3e 0x1ccc02580510b32 0x12e61d8e530a1e)) (q (w 0x2452028c1b91d5d 0x1e342ccc7ef09c2 0x1eb4405884700a2 0x1ccc61d804b02f6) (w 0x224719404b8a1e 0x3a9c4cd82d1049a 0x21843ee88b11d42 0x12fc758843c80a3))) (q (q (w 0xc2437180510926 0x399c3448305060e 0x7443cb89cd0fde 0x227c40a80cf1bae) (w 0xadc02587b71092 0x143c399850b02f6 0x95c124404b9ca6 0xd0c4d280518ca2)) (q (w 0x472168ce89049b 0x36aa21ec0370662 0x28c04e843d1d56 0xd141a189a50282) (w 0x124c6ec8ea10a1e 0x4c0078140887b 0x18dc31d88dc9163 0x278605e811c922b)))) (q (q (q (w 0x2082600ce9d1b55 0x3aac1244c3b8c6e 0x22ea6ebc9a50686 0x375a45dc89f0c6e) (w 0x3992025ce530096 0x32e416481b9122a 0x375e025850f0592 0x18ac12b822f03f5)) (q (w 0x42c5aa865103be 0x2bbc7448343134a 0x394c6eb82ff05fa 0x375e025832313b6) (w 0xb2448a82c91d49 0x3a6e48a8ea49c67 0x12a74ec6370da1 0x26943e84e9f9c66))) (q (q (w 0x276c6eb8e9f0fa3 0x12e287804b0646 0x227644686311139 0x375e4cd84bf1d61) (w 0x22522e4c66d0b91 0x142c336c88d0c76 0x3a8e31b88989d3f 0x1e52025c04b1d3d)) (q (w 0xbc434081450372 0x211c24d830d019e 0x5ec3da88ad1026 0xbc426a86b49d3f) (w 0x33c24d830d1cce 0x5ec5448e8b0d6b 0x1ccc75782b70e66 0x186c50a85189d17))))))) (q (q (q (q (q (q (w 0x1b244818955142b 0xc345038ea78d8a 0x1ea43e1873d0936 0x5ec0dc8e8b0f5a) (w 0x12c15b8e9f1ca6 0x237a745c50f0e66 0x2ee415b863b0d6a 0x202c24d85988d6b)) (q (w 0x1ad4755c8530f1a 0x9e471287be8d6b 0x240c1b0892d0c3a 0x146437d86f30d96) (w 0x1e1424d830d09c2 0x1ad43d687a90f86 0x5ec74f8e8b03a2 0xadc025850f0e66))) (q (q (w 0x239e31b88e68d6b 0x1ad2745c63711b9 0x126c5ba46b59c66 0x169c456874f1152) (w 0x3abe21189049d3f 0x1e7c40f84e11cf1 0x3abe32b8eae9cf3 0xd82759ce790f7d)) (q (w 0x3ade32b86cb06de 0x11cc30e83931705 0x229475b86e90e5e 0x5146e481fd0406) (w 0x1e54067849b061a 0x1ed44568813108e 0x18ec46f41458cae 0x3ae631d879c9707)))) (q (q (q (w 0x3aee5dc849b0b32 0x187413c8e251d65 0x1b2c4818361125a 0x138428c86fb0de6) (w 0x3aec3d48785061a 0x1ccc2878b830936 0x389475587ac9c4b 0x5ec16881d1028a)) (q (w 0x394c025850f0e66 0x6e47324eab8d6a 0x26943ed4e658f6a 0x3972759c9db15de) (w 0x42472ec31f062a 0x3aee4518d551d66 0x1b0c11f86a304c9 0x7f4140892d0686))) (q (q (w 0x42475783031152 0x74475d8eb3060a 0x22b4423849b1cca 0x12c287873302f6) (w 0x1932732ceab0d6a 0x397417f4cab9956 0x3a0e2708e829cbb 0x1bba757c49b1d72)) (q (w 0x1b02759ce83134a 0x3740698eb3134a 0x153c6aa8e5d017e 0x2de272ec49b0a1e) (w 0x193432885fd09ba 0x2fc17f83051d67 0x397465f849b1d5e 0xb44287817b1706))))) (q (q (q (q (w 0x12c35a8eab1cca 0x18ec45b404b9ca6 0x12c35ac89f05a3 0x2d5a025c50b0cda) (w 0x221a5abc1f504ae 0xd0a443c8830c6a 0x232c4594d419a82 0x397603a8dae9167)) (q (w 0x3996236804b0a21 0x2a0c6e084bf1d69 0x180416280f90662 0x19c3a74eab8a9e) (w 0x3a5e31b8e969d5f 0x3aac39988871d5e 0x3a6a75ac46d0cfe 0x18ec4414ebb95a2))) (q (q (w 0x18ec4274ebd90f2 0x3aea760c8471d7f 0x394c02583451d6a 0x399673281ad02d2) (w 0x346e72f84e11a35 0x126c2058b61140d 0x397e45688130e9e 0x237c3ab8a071039)) (q (w 0x346c37d86cb0c76 0x346e3998ebd1cbe 0x397e3ae830d0e85 0x30243998d1b1481) (w 0x5ec28881a5035a 0x3994399846d0096 0x3ad603a87be9a37 0x2b0a761c0750f85)))) (q (q (q (w 0x77417e4ac38502 0x3b1e004800f1d8b 0x1ccc3fc8e971d3d 0x27744f04e979afa) (w 0x8bc74b8db1070e 0x221c07c822d0452 0x195c4b78d7d0cfe 0xbfc15f82c913b6)) (q (w 0x19fc6be422d8602 0x25bc1a280f90592 0xe3c280897e93c3 0xc544f0438d871a) (w 0x8b46044db1863e 0x5a40b581ad1b62 0x12c0bd8511034a 0x346c3998e5308da))) (q (q (w 0x18d437f422d9cca 0x7bc4f046d18da2 0x2b0c37b8cae9813 0x27423580bc9a37) (w 0x10245d18cae813b 0x399623589ca9b63 0x2392665cccb0f89 0x22a274bc79f06aa)) (q (w 0x24b23cfc79f0256 0x25624abccaf12ae 0x25663998e7f0ff2 0x38d2764c50d1841) (w 0x3b24399822d0096 0x24a116c7330096 0x10a42804e359142 0x22c41a54ec98bba)))))) (q (q (q (q (q (w 0x13a436a4ecb9b56 0x119c7644ecd89da 0x195c5b585ad1a9a 0x18ec4344ec98546) (w 0x39ac6604ecf90ba 0x6b4769cebd1da3 0x3b32025c04b045a 0x18fc4af422d8cce)) (q (w 0x18c31f874492bf 0x18fc31988ae9dab 0x18cc418496192c2 0x227c31f88309daf) (w 0x12e02589349db3 0x36d276dc63f0e9d 0x329a3d3c7a700ea 0xc343764db58a1e))) (q (q (w 0x26439446ed8936 0x209c31f88468e53 0x12fc1bc8a969dbb 0x27644cd86011c76) (w 0x3b8631f8c809dbf 0x1d42771c20f19e9 0x8a42ed4ee580ca 0x21944d281e29dcf)) (q (w 0x204a774c2c91aee 0x1d5a775c88d019e 0x3bbe3a78eed8c76 0x377a778c73300c6) (w 0x2f3e300899b179e 0x3bce1a18d551b55 0x25bc7798b5701f1 0xde41b9856e96af)))) (q (q (q (w 0xd7c1a980469deb 0x156438486cb0ce2 0xd4e380869f06e2 0x24b434fc9771b91) (w 0x25c6154701831e 0x1bc44948985158e 0x22ba04bc5190df6 0x2e8c28d49779ca2)) (q (w 0xc144cd8ea49747 0x25c24989770e02 0x1f6442e806f00d2 0x80c0c7833f0286) (w 0x3aaa728c7331026 0x180456889b516d6 0x229c2a286351156 0x25dc2a98e511152))) (q (q (w 0x37ac2018e189ca3 0x2b441828c8b125a 0x18d44558edf0c02 0x229c0c785c30502) (w 0x2bac6f58d5a9def 0x3bdc45484231b76 0x3a8472888a5172e 0x1a404b849312ee)) (q (w 0x63c399865700de 0x21743ec8143067e 0x2541274e519026 0x1af41af8ac705ea) (w 0x63c36586711252 0x1c0418483070502 0x18ac2bc85cc849f 0x23d228ac4930a2a))))) (q (q (q (q (w 0x38d431686470262 0x244c227839507ba 0x1c7428a8c2b08e6 0xc1412786e90df6) (w 0x22840c782810e02 0x19c6101885d0fb2 0x161435181e5008d 0x1c341af83530d86)) (q (w 0xc1c15c8a0e808f 0x1a843338047178e 0x18bc273864709d6 0x2d5a023c2030c5a) (w 0x3a840f2c6511c3a 0x124c24c8047115e 0x1f644508615067e 0xae626e881310ba))) (q (q (w 0xc04a8abd0dd1 0x792001c73708e6 0xe5402388af16aa 0x22a474882b90006) (w 0x195c03780690ce2 0x50c30a833f031e 0x137442e87d91142 0x792001c8130406)) (q (w 0x124c4bb8ea1172e 0x8a44e34047914a 0x2e5c02e8085169a 0x37ac5ab82ad006e) (w 0x32dc70e86510806 0x195c023897716aa 0x170c45288a3031e 0xc26e87330502)))) (q (q (q (w 0x1745a640478e66 0xca405b862b02c2 0x2a741bc82a31ab6 0x108c7488dbb0b0e) (w 0xc45280471152 0x228c7758e5109ba 0x1562001c7330cae 0x1bec384851b0d9e)) (q (w 0x11e101818f049e 0x2564678edf1191 0x79643a8edf10dd 0xae63f98edf0fd9) (w 0x12543158579008d 0x1bec28c84930932 0x2540f282b9049e 0xc14318863b0c6e))) (q (q (w 0x2ee40c782030e02 0x1c7428a404780de 0x79415c8981049e 0x18dc26884d5012a) (w 0x63c1018701060a 0x30ea04ac4df0502 0x137c04a88251c3a 0x11e037804709ba)) (q (w 0x11c04ac0cf1771 0x7961518d2c808f 0x3a440f28e710fe9 0x195c4728e550846) (w 0xae676f88dc849f 0x2b1c0918c01068d 0xcc46e486bb0cde 0x376475082b9060a)))))))) (q (q (q (q (q (q (q (w 0x1b8215cc6370c76 0x18c412782b90926 0x180c3fa424f831e 0x108c74881e50c52) (w 0x37244728e55060a 0x1a24249866b0572 0x13542688ac71302 0x195c101824f09be)) (q (w 0x2b2c61d424f831e 0x137c5aa88248573 0xae619482b909ba 0x108c74881e51792) (w 0x63c32b824f103e 0x2dfc5aa424f808e 0x18c41d9882507f2 0x46c08b84c70062))) (q (q (w 0x7945e48329016e 0x207c74884231032 0x11c12780bf019e 0x1722023c6570aa6) (w 0x18942d3892d0af2 0x3b7c3008ad1060a 0x1afa127c28111ba 0xe56370835389aa)) (q (w 0x238412784958926 0x63c318863b0c6e 0x236a127cbb90e66 0xcc477980f90b5a) (w 0x3a8446e8edf15a2 0x18dc470849512de 0x12560c786310c76 0x36ec0f282b91ab5)))) (q (q (q (w 0x207c40d84231d22 0x63c32b824f092a 0x2543998003008e 0xb146a040038006) (w 0x25602e807e808f 0x992001c0030cd9 0x19ac25b82f513d2 0x1b0a127c6890d16)) (q (w 0x79c1a8835f0566 0x2b1c09181250cca 0x1c041838309049e 0xace14080cf031e) (w 0x32c4c083b706d9 0x19946eb88ab0882 0x22bc33481e70db2 0xc14183835506a2))) (q (q (w 0x1b8c361892d06be 0x63c56386890d0a 0x1f6445080cf00de 0x32e140879510ba) (w 0x1b1c4ef8e4312ed 0xc1c0f3835106be 0x1f64450818f060a 0x2c3417842b98f2a)) (q (w 0xae449686c312e6 0x7fc14080cf031e 0x199409188a10566 0x21743ec8795024a) (w 0x7fc0658ea50e66 0x21743ca82b30406 0x32e39988a10fb2 0x1994029808d0291))))) (q (q (q (q (w 0xd6c13c8bc70106 0x372412782f5060e 0x19ac3438683019e 0x14e0c78ac70d12) (w 0x36ec4578dd70a85 0xd7c452830506aa 0x14c1b7820306c2 0x195c56386850d86)) (q (w 0x1f64450818f0e66 0xd12029c79510ba 0x14c0918977197a 0x32c45484231d22) (w 0x2372029c04b0cae 0x24b41828e691bae 0x18c431d86370d86 0x32e0c78ac70d0a))) (q (q (w 0x32c0a4c12b1d71 0x1afc37040cb8e66 0xbd415b8e69087a 0x2b1c34486310cd6) (w 0x5260a480cf031e 0xd841828dd71d15 0x18c431d86c311c2 0x7fe0c78ac70d0a)) (q (w 0x37ec30586310f45 0x2bac6f58d5b0652 0x1e6c2118e911b76 0x80c0ff812b0f3e) (w 0x14c065814906de 0x3ab4399804b0cae 0x19b40258ef10006 0x113c2f481308007)))) (q (q (q (w 0x30ac30d8ac705e2 0x1ba4397868512e6 0x1c044968eb70d86 0xc3424d80cf031e) (w 0x32e3238e5680a7 0x113c31a81311ccd 0x350461588a7056e 0x79406588af1612)) (q (w 0x137402988a90846 0x22b424d830d012e 0x63c39987d910ba 0x2e0a029c143067e) (w 0x1a402983950936 0x33c0c7873300de 0x1a3c1a9851880a7 0x12c0298eac812f))) (q (q (w 0xd5a029c0031de2 0x14c33640cb973e 0x1ccc712814480a7 0x14c336818f02c6) (w 0x58c2888ef10006 0x35dc0f188648007 0x276c77440538592 0xc1918e550263)) (q (w 0x5266fa8898828b 0x276c0a28bcf1d35 0x31620a2c0030646 0x79601880dd0432) (w 0x37da0ffcd5d1589 0x7942a2424f8276 0x4ec164886503c6 0x5720f2ce9b0272)))))) (q (q (q (q (q (w 0x38cc1a242b380b6 0x5020f2c1e50573 0x3a5a183c005000e 0x1bec365835d125a) (w 0xfe420184230a36 0x15ac4a0838b07b2 0x2d6c0558a5f1bbe 0x352c737814101a6)) (q (w 0x31a472a8131060a 0x58c183818f0e66 0x276c7748e9a8613 0x10641f08d6c86a7) (w 0x2ac2808a5f152a 0x50432880d316b6 0x35244d28d550c0a 0xc5445883070592))) (q (q (w 0x3a6c0b1831f071a 0x5140f2830906a6 0xd120a2cef10006 0x3e476541e59aba) (w 0xc0a282b88613 0x55a001c1630a22 0x46a0a2c34704aa 0x39ac001435381f6)) (q (w 0x240098dc28007 0xe001893486ab 0x1b420acc05d02b1 0xddc0088015059e) (w 0x45a167c3790016 0x13fc60b435b816e 0xe56031801686bf 0x56a1dbc0f91d8d)))) (q (q (q (w 0x784762415b816e 0x10f63d3882a8833 0xd82220c49b012d 0x18fc456444f9d4e) (w 0x126602a807c892b 0x1d4001850b1d79 0x385c76440038e66 0xb046a344c78cae)) (q (w 0x195c4df44df862a 0x269457781de89cf 0xc35a44eb8686 0x145630886288007) (w 0x21e42acc50f0f69 0x17260cd844e8b0b 0x37ac5a685d30c49 0x2b446308eab0b5e))) (q (q (w 0x174e621896f0c02 0x19c3a7885f1d36 0x11cc1f985168c23 0x574373895509ba) (w 0x3054178804d0d76 0xd1c0b782b7017e 0x66c3ca8137068a 0x22b424d830d089e)) (q (w 0x1ccc3da888d0c22 0xc2c285590096 0x68c39d444f9026 0x174c4ac85858336) (w 0x375c75883050706 0x3aac5b5867f026e 0x143c0258c4318c2 0x387426e8ad10c02))))) (q (q (q (q (w 0x113c65f89150ba7 0xc342e446118006 0x225446f879d0936 0x191e09b863b0b93) (w 0x1aec03f89551701 0x1d5c178810509ba 0xc34026815702ba 0x1bfc2e480670936)) (q (w 0x18ec75e889511be 0x143c0b780bf01ae 0xd141a382b71886 0x1ccc65f86110c8e) (w 0x2ee4227804b0006 0x1367298935089e 0x3a6a082c2c91985 0x8640f1415d8ba6))) (q (q (w 0x4f4432844f8a8a 0xb245368345134a 0x33042e4c0d91d36 0x13602689350006) (w 0x38aa2e9c50d1981 0x174c0264407880e 0x261400e404d8006 0xc660401d8db6)) (q (w 0x24d40ae8e528c23 0x126c30e415d8c22 0x2a3446d4647861a 0x100c2d283f48ce3) (w 0x1b7438385df0aba 0x24fc48d86b90af2 0xc3432b8203072e 0x4643f586fa8cff)))) (q (q (q (w 0x137423084690a2e 0x177c30284030c9e 0x1a0e720858b0722 0x3e401b867f114a) (w 0x139c6a082b7058a 0x1d3c263830d0936 0x195c453885f115a 0xfd233fce9b12de)) (q (w 0x177c237840309ae 0x1aec2bc86dd0dce 0xe5c49f891b0d72 0x135e18686570406) (w 0xdc26b868311a5 0x350415b82c51b4a 0x131c186849b09ce 0x18ec43588df0eae))) (q (q (w 0x3a6c4b786570cfe 0x3af43388ead0cda 0x9fc14082791ca6 0x24d402587330a1e) (w 0x12e308804d02ba 0xd0a0aec3970ab9 0x24d2263cdab01f2 0x12c65384d78b92)) (q (w 0x4146a0455d8006 0x1eac3df841d0f7a 0x135c14082790cae 0x1ccc026804b0aba) (w 0xe00185d30006 0x3c00480130ddd 0xcc42c786268097 0x2400986d6809b))))))) (q (q (q (q (q (q (w 0x21744904105801e 0x24d226bc8a10fb2 0xe001855d867e 0x1ad22e4c631117d) (w 0x2192001cec10006 0xfe22e9c5fb0fc2 0xe4c26885170806 0x1b9c4aa84731856)) (q (w 0xadc17a4611819e 0x1a0e30186268cff 0x1f3a343c1830f19 0x94c6d5468f8276) (w 0x1afe1528c208d43 0x36da367ce5d1891 0x94c5ac46d1838a 0x2e7415380f88daf))) (q (q (w 0x1d43de46d992de 0x1c0603a87b48dc3 0x2192384ce630ea1 0x20f2386c0f90026) (w 0x63439d4495892a 0x7d4645471d8306 0x1e9e75a88848f37 0x1f8646f863b1159)) (q (w 0x1fae641863b1d5d 0x26543f6c29f1d7a 0x1904399836706d2 0xa8407c8d408fe7) (w 0x21be1508047054e 0x21d6469863b1149 0x1fca44ccd8d0f7d 0xc49a87330da2)))) (q (q (q (w 0x1fce07c88648da3 0x46a386c50d0e19 0x1c32457c48308ee 0x7e4437470d9ab6) (w 0x233e03280169193 0x232619288c906c9 0x20c2368c6d11ca5 0x4c1db48dd8c7a)) (q (w 0x2a2c32743b783f6 0x7d415748e18c0e 0x2fa439e48e583e2 0x8a4180471d8e3a) (w 0x244e76d874491eb 0x2884497491580ce 0x277c378851b09ba 0x23a2345c68b0d0a))) (q (q (w 0x20ea319c6390c66 0x18ce319883f0c5a 0x1eda41dc1af06d1 0x60c2cc483f9dca) (w 0x23a676a86808b33 0x6ec55086b71299 0x143c65f85589237 0xc140bd8eb29243)) (q (w 0xc241b283690b5a 0x3a6c24d88c910de 0x246c2e8896f0fc2 0xc49a86d10a1e) (w 0x1ad4368850b0cda 0x1d0c308874e90df 0x255428b84130e7a 0x19b424d861b0e5a))))) (q (q (q (q (w 0x345c2fe86710fc2 0xd7c1a3864d09ba 0x94c12d829f12da 0x2a847048305129a) (w 0x143c28581bb188e 0xabc47286d68a2f 0x375c1b38365038a 0x181c6454611865e)) (q (w 0x1e72464c1f50daf 0x166631d881d0b32 0x3acc3a782831d3d 0xd941b48305038a) (w 0xa7c340491b8936 0x16643ca81831236 0x1f8433887330936 0x2324184866d1242))) (q (q (w 0x142c28b86111d36 0xc4b786d10a1e 0x394c35a886f126a 0x143c3e085588a2f) (w 0x25c06788208ab3 0x1c742ac86810c6e 0x2d4424981490a1e 0x1666550850b1bae)) (q (w 0x1a2c24d84130eb9 0x39e40678e7b012e 0x2484287871d1512 0x24843408e290e66) (w 0x9e415382350b32 0x2a84399850b06ca 0xc28b8bd50656 0x1b442878a130da2)))) (q (q (q (w 0xc28b8bd50e66 0x36d40318e5a8b33 0x145c39986d117aa 0x1efa28bc5990006) (w 0x4c42ac45999cea 0x143c18d850b1976 0x15666eb8e9a8263 0x15643068ab51269)) (q (w 0x239418d8aa10c9a 0xd94157825b04a6 0xc6c1b381c510de 0xc022acc0030a2e) (w 0x8a467186118216 0xc6c1b28367046a 0x239c05f84408d17 0x3ba411486810602))) (q (q (w 0x1a2c47489db06ca 0x2f5438e850b0262 0x1564287831b1542 0x1ccc36880030a2e) (w 0x142c2ac8bd51bde 0x4c600186d10a1e 0x1edc2ac8bd51421 0x143c09888010006)) (q (w 0x193a001ce530da2 0x110630581319d1e 0x145e0c781890ed5 0x15663b9863f0ed1) (w 0x1a2e0c781a10ec5 0x3872368c13713d5 0x1dfa38ec6011d1e 0x2b3a3e0c7730c6e)))))) (q (q (q (q (q (w 0x25a400c65716be 0x211404bc0c5093a 0x211c3d6876b0a2e 0x142c28982610006) (w 0x21be03187389043 0x1fce0098d5b0fe5 0xd9c14f82a50626 0x1f6a473c1bf06d2)) (q (w 0x23a6009800f0012 0xd9c14f82a50626 0x228c34081bf06d2 0x239c7144681812e) (w 0x1a044468ea31122 0x1ddc473886e8d03 0x1f0428982610006 0x144c13080030d02))) (q (q (w 0x368a340c9210a16 0x6340c48739053e 0xd9c11883131242 0xc340817b06d2) (w 0xeda340c51304c2 0x734152829f0882 0x1e82220cb4906ce 0xbfa3bbc8ad1d06)) (q (w 0x35c41a289a51a72 0x1e861b28367039a 0x3acc74d82c91de5 0x1dde289838d0eee) (w 0x1f063b9863b0ef5 0x1ddc3e080c50cd9 0x1e8418283130632 0x144c1c68ce5126a)))) (q (q (q (w 0x31418e8440818b 0xe3428582610006 0x31649085130d02 0x11060c481830ec1) (w 0x11043b181950f09 0xc34080c50883 0x732062c51304c2 0x1a061b383650556)) (q (w 0x2082082c8c70209 0xe5c46a40c5818a 0x1e8603a8ebc8eef 0x20863b784a71111) (w 0x2f62446c7a11981 0x228c47448c7837e 0x16b41508a0491cf 0x23a632b835f118e))) (q (q (w 0x102c3ae84a70e71 0x208628c851b1042 0x2ea248dc1bf1841 0x3144464941862e) (w 0x39fc69a864c818b 0x231c474825b0eba 0x18ec6d248e98a26 0x339403388e911ce)) (q (w 0x34bc1b48305063a 0x144c13080030352 0x372a474c50f0a1a 0x1c346df4959853e) (w 0x25dc4ac87ea92ef 0x3af428988e9071a 0xafc41b47eb8a1e 0x23841b3816b05fe))))) (q (q (q (q (w 0x1fae28687eb0626 0x3574470cdab0685 0x5ac47a48e992de 0x5ae18c836706ca) (w 0x1faa47ac1b31561 0x67c3a6416b82d6 0x1d4c1aa47eb8ee2 0x239c31f87ca86ab)) (q (w 0xda41898915053e 0x27823a9c16b02f6 0x231c3a547cb826e 0x1d4c3b78daf033e) (w 0x144c13080030f96 0xc74189816b0a1e 0x1d840cf873a8ea7 0x65402547cb9576))) (q (q (w 0xe343e589591b46 0x98400183130ea6 0x5ec1b3816b0a26 0x23d43e5404b82d6) (w 0x5ac02583191a5e 0x3b0428982610006 0x13bc445404b818a 0x18b445940c58f22)) (q (w 0x6340cf876282d7 0x1cf40c4873889df 0xc6438c44ef89de 0x1c6609b83468c5b) (w 0x1d2c4428c771101 0x394a3a9c76f1112 0x233407c404b8096 0x3cc0518a788f97)))) (q (q (q (w 0x3ce1648d7705fe 0x352a463c1f51aa5 0x2bdc32c8b6d190e 0x24562018b7691eb) (w 0x14646f184dd1909 0x1a1421d86f1152a 0x48c0278a931602 0xb2432c8ab5068a)) (q (w 0x36aa4bbc49d0312 0x231c6ae83431a86 0x3a6a4dfc96f0ba2 0x12c49a8e5312ee) (w 0x15a42fd497786b2 0x12424f0ccd713b7 0xbf22b6c3010ada 0x158c67149db93b6))) (q (q (w 0xc7417f8cd708b6 0x10f603a843c93d3 0x283e18980f91b59 0x28860f88d4f1599) (w 0x278252fc3131b59 0xb2418e8ac513d2 0x339468849e18cb2 0x3bc3788877112e)) (q (w 0x28c0b281e30d0a 0x356c6ee83450246 0x2fc4f088f50c26 0x225e1648d430a26) (w 0x352c47ac5690a89 0xb2417f8a6d063a 0x184c438854493d3 0x19644f489e1112e)))))))))) (q (q (q (q (q (q (w 0x78a44bc2c91a86 0x2a524f0c0e701de 0xbfc2a28ce308b6 0x2b34107822f1aa2) (w 0xb246a188970632 0xd64025826112c2 0x225e4bb818901fa 0x3b8a3fac16b0fe9)) (q (w 0x34f40ff4a8b83e2 0x350a0ffc31d13b2 0x35c41b24a9d857e 0xbf44cf8d229563) (w 0x225c72a4ab19562 0xc640f88d98912f 0xe961d2848e9577 0xa842f089431949))) (q (q (w 0x2453149438b5a 0x38f44a18a6381f2 0x174463989ad190e 0xc1a4a1c6590b6a) (w 0x16b43288abd829a 0x13c0ef82490d6e 0xd0c1a283770f4a 0x321c49a82c9152a)) (q (w 0x12c13086590b6a 0x246af4acb86b2 0x20da567c00f03f6 0x26fa575c8971596) (w 0x9845658aeb1a8a 0x116c2f949bf912e 0x266c2b1855f0602 0x133a22dc6011b82)))) (q (q (q (w 0x12441e08567164e 0x2ec46454acb8916 0x12441e084ce95d7 0x180465444918916) (w 0xe141ec8a3e9613 0xe9c5f584cf1216 0x8a41b2490b800a 0x183a51fc2fd158a)) (q (w 0x1242307ca0b1a6e 0x216410c81dd015a 0x2fc03a8a6d10ee 0x146437d892902ca) (w 0x31943288ad109ba 0x12c32c85131b3e 0xd14027812306b2 0x1be2056cab50592))) (q (q (w 0x129c6728b87165e 0x367c0568ad10926 0x3f428982610b82 0xd6402586590312) (w 0x2ad41648345009e 0xda455e81de815b 0xddc3d286f98ca2 0x92454a825704a6)) (q (w 0x13c05685bb0a8a 0x19641648ab5068a 0x25dc1ac804b04c2 0x2b644b8935137e) (w 0x39c61082a51561 0x282e1308a9d01de 0xbfc2b682c70895 0x2bac3048e231416))))) (q (q (q (q (w 0x19644b7831d1692 0x193a225c3590096 0x5242b6c60f1afe 0xd0c1a382f90e46) (w 0x35f41b285af04ae 0x112c505cd8b173a 0xd640258a9d12de 0x534328444b84c2)) (q (w 0x734129825b068e 0x170432c4abd9aba 0xd640258261161b 0x8a46ae444b8896) (w 0x25bc1b282ff0602 0x298e18c8a62965f 0x24d44df89770895 0x2af2225c0ad112e))) (q (q (w 0xc744b78ac51562 0xd1a558cb7d1692 0x25bc0a68b131d2a 0x14fc1f183f8957b) (w 0x11fc55e86510b62 0x8d40e68ce3096a 0x39c55881ef054a 0x2a74438851301de)) (q (w 0x2c52558cb4916fa 0x35c412d81cd0e7e 0x2ac417f89ad165e 0xc745a48b7d0292) (w 0x2a74505896f0a26 0x9841ac804b12de 0x25dc07e89bf015a 0x2b644b844b126a)))) (q (q (q (w 0x32ea0a4c58b18a1 0x28c5e0444b815a 0x35dc1a2834305fe 0x329a39fc7af0592) (w 0x1cfc65c4897815a 0x25de056844b0e7f 0x17f41b4817b1221 0x377455a8c6304a6)) (q (w 0x1ec420486590f86 0x330c57b87bf10e2 0x2ac37c49ad8f7a 0x2a541a2825304ae) (w 0x1be61648ddd156a 0x1ef44d685451986 0xc643e18c49094e 0x25dc1828313063a))) (q (q (w 0x2b43d7844b112e 0xeba056c3590096 0x3a621d7c02708fe 0x96c157444b90e2) (w 0x25de2c38ce2912f 0x33d2437c0ad10dd 0x17324d6c9d915ae 0x17362bd84130506)) (q (w 0x876562821d19e9 0x2dc45848611169d 0x1d72308c31b1336 0x2a5a4dfc88900ca) (w 0x18442af84bf0972 0xc6c6e0899b0c02 0x29ac47d8794897f 0x27f425f86588c23)))))) (q (w 0x2b43c144bf8636 0x276c0078bb493fb 0x233432c899f153a 0x2d0410782c905fe) (w 0x27f418d8e5513b7 0x9841ac804b126a 0x1417 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,123160269013145),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,562165413741641321675455296180960576946210),(29,7822338328240803946633),(35,1094477525936357548),(36,846853145309220565352855535686),(37,1004403328727646255),(38,1121530463137374361),(40,1139531663682134154),(41,73450139590326567721648266),(47,66498447125093785481150608),(73,2515266406971510306941989988876316),(74,7674768860558251925640),(75,3579078225696647274521),(77,534854176828936409132123234440),(78,1103480875222524053),(86,7121267458051624263705),(90,54710239738186688332193936),(98,9298086840441269624910),(101,4192708897484432990538671336357066817151451164),(106,7932973744041330139274),(121,73450139590326567721746584),(122,963870386419859607),(124,1026919683100868776),(130,1080962878159519856),(136,9335174031210079502548),(150,711654509138894875),(151,113260301598737),(152,76473745668175471400386712),(153,720663362091032723),(154,549710060877732486965328134230),(162,6899861494274374975636),(164,76171219038348882730123433),(172,66498483964537087903039633),(173,8117382631936224346265),(174,13208332681419566997542),(181,1089970077414260861),(213,123707608785053),(236,282270278373146871828672757766),(238,873790146729820294),(239,873792345753075846),(240,873796743799586950),(241,124804368777350),(242,8412557571358731862170),(243,14905419600110310195234),(244,873791246241448070),(245,873793445264703622),(246,873797843311214726),(253,107214464712872),(255,616566985831122729758635704488),(258,10847144907794660253702),(265,968374537145409671),(269,819750800968704134),(270,599232499111769452597506064552),(271,1035927981128999046),(278,16617317571321613030285861654378921990),(288,7896017208799139078230),(292,95669055742090),(293,102266259726474),(294,1139531664554606766),(295,7896048723000072126550),(312,71937986182620551457398957),(342,594274090083935937877033230476),(344,1080969475564880016),(345,8117346603139205382289),(348,12550856858),(350,11289920815357093109778),(359,13087752374),(360,15033172059),(361,1089973376486105234),(387,86871888846983),(388,68915671611059932532818076),(411,1116998273120780440),(413,1116994424628682904),(422,11806208973589243494429),(425,35893496777464856511355678580425244806),(426,810742502202146832),(427,2515266397298923014271456770277404),(429,55617266144289887205113992),(431,139101979648157),(438,12027736546106405347334),(439,15972311079),(440,194621209395299),(446,14942313105852063088706),(454,139103590678684),(458,5387097863744825712671),(460,125903880405126),(463,936862535504175239),(466,8523395679932774998166),(470,1035945575865450695),(471,119310837670039),(472,1035941177416278150),(473,1035945575462789254),(475,8412544060560386654376),(491,711627570298839070),(492,13691871370),(495,8781650092016101015690),(500,8302034744997255028884),(502,58337386136415646721384502),(508,114363102478534),(509,70124486651089690659840030),(512,999912930287337647),(514,136129065361747254362354914641225510436870),(515,12987052816778924777545),(522,68917073730263064254103705),(524,7158165463545855164550),(526,76473450493222303252594718),(530,8892357587952331268290),(531,8412728724089973784721),(542,927843788423290911),(544,711654513232846881),(545,8412683685342639022215),(548,117661972979858),(549,8523395644737127178264),(551,1022417731935420554),(553,931043344219167655751412285492),(557,76473745663680119251075255),(562,8117544790660069171340),(572,133055739748507),(584,614085967522769794793001386134),(586,16644522104),(587,122408203798455938494070850),(588,6493974576207536152712),(597,9187505488733838868674),(598,8412692696941886718105),(603,3481903),(605,9187505493132019597506),(607,76473745663670770852094105),(611,1026923531458674856),(619,27203930336646697224339496),(623,1094492919233421465),(626,138553498763357),(627,9335137991416534663313),(629,7158178974896976445586),(631,711652313672720417),(632,1085473625417711761),(641,138553297805468),(650,623997043402050974995499638963),(651,864774697848676383),(655,299616551934913576221182001177),(670,8539496118570289373311757392994342),(671,15906513073),(672,124806382346375),(673,1982691),(674,1884387),(683,13208413754460270772294),(684,12483493912),(686,59),(694,42041866003511566072012882223157379222),(703,13208413748962376736809),(705,13282160193960348811304),(706,702640713217089569),(716,1080950781652107311),(717,1117024664621465800),(718,1080992019110232232),(719,74962293209714411527602344),(720,1117024664621220008),(724,711637468185468958),(728,131957301805228),(729,138554371571884),(739,13577312604388730871887),(740,138553498271835),(742,111225640025575111036100625),(744,139104932995265),(745,1094498968627798194),(747,113810192195734),(755,1819518576525467666),(767,13724936101522781667380),(774,1117027414004564148),(775,74962440810696296556298390),(776,10552240204141474078742),(777,9298276039463032750258),(779,13872496542763753201752),(790,1085473625350676640),(793,16913416378),(803,113643491624268673533354039),(804,1008905284121591904),(810,9335151511562608091308),(813,14351864145614343323654),(814,999905232698990749),(815,14499438098204019736582),(816,14315123789751604543522),(817,2312442300355490579888528234397714),(818,14942159963120948469778),(819,15089733908562725388294),(820,15089887040847405711394),(821,3449143),(822,1753174),(823,3514655),(824,1966192),(825,1860017436120989718),(828,3449113),(829,3514649),(830,3547417),(831,1396214294466838550),(832,72846045642422323411910808),(833,1121529913448792245),(834,3383583),(835,7084252339176946802719),(837,711652310518341665),(838,9187573042176412975271),(839,58035339130936131205513280),(840,14499591230488700059682),(841,14647165183078376472610),(842,14794739135668052885538),(843,8523395679932775022793),(844,3285347),(845,1004405532986228875),(847,11843201539279130247199),(848,1026919682966642856),(849,3383599),(850,16624574910307145563291670),(851,963870386016215063),(852,106114617548960),(854,3186995),(856,1040428282691272873),(857,3055923),(858,1835104),(859,132504104575136),(862,3547447),(863,7600927850414539522095),(864,711649014735487006),(869,3547457),(870,3318087),(871,7600869300870537527343),(872,842274847291859101),(873,9298276039463033012434),(874,15052993570294320398402),(875,1139544312495120556),(876,626472622208311951479354564780),(877,3383631),(878,3481935),(880,86868532781103),(881,3449175),(883,3514711),(886,299610809352780439751368302624),(887,702641815480746012),(891,3023201),(892,5132051336894432326296947928703134),(894,2515308503280075497729613917339700),(895,80273610948714),(896,86867459039279),(897,3383655),(898,1008919572671488031),(899,3481959),(900,1008919576833032288),(901,2271889873848535090615370251567138),(902,73450656261288018413158559),(904,16040878255),(906,3088753),(907,16980344949),(908,102815747006621),(910,76473745663671871773016216),(913,9335169527059689398427),(915,3088737),(916,4316911943906366947368),(920,824256049930616982),(921,1425454),(922,837771247530205330),(923,26599578080272879938953242),(927,842274297670254622),(932,8892402621749313249456),(937,5030631862445306618696730487144504),(946,684627416971264024),(955,8855473044873370263623),(961,16912678936),(963,95669055742107),(973,139104597442741),(975,1080949679992332315),(976,13824811039),(978,1035943925054292115),(979,1080977170870698031),(992,1245208),(995,783706608773414958),(996,819735405792378934),(997,6789212565475876470904),(999,864771402066083904),(1000,842270997457633426),(1002,927821796849270862),(1003,963869287847886934),(1005,80273610948698),(1007,1008886590141939808),(1008,2031736),(1011,130853293596718),(1013,7895891089862395871265),(1014,927847637990088751),(1015,86441553801710807428620317),(1016,5132063720829920483788770644697288),(1017,8966144558197707735208),(1018,1135040159085330600),(1020,8855301942176215605295),(1021,67103315912804819283296390),(1024,75264192600716641060970665),(1025,7121276478999942758446),(1026,133605831188693),(1032,1008885483583037465),(1040,871584748658467005220858331168),(1051,1982650),(1053,106114684543129),(1055,1008893187614048335),(1074,1094498968627724434),(1079,477900169350259909002730528799),(1080,15503966415),(1082,1884262),(1091,16242032718),(1094,13825720367),(1099,8855504605810728960144),(1100,8855148803289835233310),(1102,16913186902),(1111,67405547493827958780666004),(1112,68915413320611903885770907),(1113,1089970077414260850),(1117,16242180192),(1123,1139547061408899245),(1124,139104530333877),(1126,15369437304),(1127,5387097863744825974815),(1132,9298194954321929101383),(1134,123157785436256),(1136,8412557569709867106472),(1138,1080963428250927248),(1139,98967590600794),(1140,9334894775044746346664),(1142,100949475365906288218857546),(1143,1026942225639678146),(1144,1071978770998051017),(1145,1035907085977903135),(1146,16040878247),(1147,1445673074652561430),(1148,9150621011627119288416),(1149,10551947470165694996502),(1150,1950155949793017888),(1151,1292568830941724704),(1152,12550815771),(1153,3449209),(1154,4888650045273050160963861810184224),(1155,1445722008624889912),(1156,36574286156377732283760672),(1157,41210611678793975062057950465882259591),(1158,3088671),(1159,299615645461932312132019552281),(1160,36574286124865180886564896),(1161,12483428368),(1162,1040453573605908561),(1163,3088695),(1164,8302034751047790174353),(1165,7600927841617708294191),(1166,8855473062466563088465),(1167,8855148803293056737310),(1168,14966972446),(1169,614090803816416130059610947782),(1170,1040456872678252694),(1171,36574286124867380446887992),(1172,3547423),(1173,11142297321521979711530),(1174,11806425149669892284448),(1175,1080949679992873053),(1176,999887088878035079),(1177,68916963040788673358667911),(1178,186),(1179,1008911880251637793),(1180,106393368057717874364260432),(1181,8965991420966902775942),(1182,7932942225441410826326),(1183,11437526296992653131814),(1184,1139547609419407541),(1185,344406135512986974085857219296006384189590),(1186,132503701938349),(1187,837771247731761298),(1188,139104596893867),(1189,1139547611231568050),(1190,9334921798841869369497),(1191,8302034746649273950361),(1192,118208238706841),(1193,963850593868234838),(1194,3514721),(1195,279803768724178326555694850080),(1196,106114483216529),(1197,8892344075504450085024),(1198,29319845686869884500394006),(1199,16912957531),(1200,2064570),(1201,707150362641645626),(1202,76472970819351584162988192),(1203,1040449725382910154),(1204,76472970819346635487969433),(1205,9335079445721964413122),(1206,1139531664957218976),(1207,2072805),(1208,8412728724089973891266),(1209,3383607),(1210,1445722008624758840),(1211,9187564043225643098295),(1212,19647073926779507122053142),(1213,1544765462205054998),(1214,1292563883072208918),(1215,16980418780),(1216,26599578134303431016529942),(1217,12987052816778052313120),(1218,3383639),(1219,3088727),(1220,1697905443869343766),(1221,1292563883072307222),(1222,1040432131183337622),(1223,29319845722928921377816598),(1224,9150593972441799458873),(1225,999901932352168075),(1226,7121285487298574753916),(1227,8781492453933172777133),(1228,8191196629828960985235),(1229,1139547611231617208),(1230,15973753047),(1231,869297544769192109),(1232,133606032556210),(1233,16309330098),(1234,12550815883),(1235,29319845722916825407553568),(1236,121508115734677),(1237,842260551895662682),(1238,5111783787408652625982233968566452),(1239,113810125045910),(1240,999917327058469023),(1241,132504104665263),(1242,1139547611231699122),(1243,15503990991),(1244,1071983717189550255),(1245,1071974922707345558),(1246,1139547611231748312),(1247,1117005966950203423),(1248,123708011643033),(1249,123708011634841),(1250,1044962120432017583),(1251,130857387450534),(1252,13208413754460270542886),(1253,116560246309013),(1254,1008892084880662555),(1255,16309330130),(1256,596759038323859595591840751777),(1257,614091106047893552814687125672),(1258,1071962826468614313),(1259,102816619602090),(1260,16711983288),(1261,4929197529088010032804854211395704),(1262,1085498366644265136),(1263,3481969),(1264,1022435325195247754),(1265,968361341596418201),(1266,1116998273120780461),(1267,1035927975893524519),(1268,76171292829807887213060246),(1269,102816753819802),(1270,1071959527463968941),(1271,2028448957264014187361744988487686),(1272,2028404384168011861222355525255174),(1273,13872496542762679066649),(1274,455616342022563348727372857480),(1275,977373487780929670),(1276,4464580488031405129753),(1277,1116998270905163831),(1278,76169447903179693322149935),(1279,8892357580805304344770),(1280,13872496542762075086873),(1281,108202661326189092844003375),(1282,596759038729692485308101558416),(1283,96718529974000387191210001),(1284,13872496541113814548536),(1285,623991602387181861437166067759),(1286,279794095952431733781381193750),(1287,623995230455957841328267952296),(1288,1008885487811026975),(1289,1008893187614048303),(1290,931037304349329544275680493600),(1291,1071987015187538090),(1292,130853629149353),(1293,16979501165),(1294,106115154444457),(1295,1071952929924366481),(1296,76171477315263022549581993),(1297,1085497268072218825),(1298,11437765008663691845682),(1299,1080977166776803345),(1300,76473745596115677668245698),(1301,1657454966879428688),(1302,1080959577744744497),(1303,106114617442449),(1304,6715326495140123959319),(1305,8781690632659420176585),(1306,864770298594459695),(1307,13577366650333239574576),(1308,132504104665261),(1309,999917328870465671),(1310,8412710712439907877058),(1311,8486371569801828384942),(1312,927847086018789423),(1313,127008828539079),(1314,9039931536143424225474),(1315,8412728726839155589314),(1316,113811198918822),(1317,16175055055),(1318,123705729695889),(1319,134702725243050),(1320,1116998273120706712),(1321,13872496542762007986201),(1322,8781650092566124912779),(1323,7084382990303103352984),(1324,75264635363109006095352008),(1325,1121515066820534441),(1326,1085489570551292105),(1327,76171292622637906039029932),(1328,69519986937908557633470598),(1329,4665518767835295246884051543752854),(1330,8855306449626147848336),(1331,1135039612752437449),(1332,9150454355355659141272),(1334,1094477526070509718),(1335,106115154387104),(1336,1013431976714641568),(1337,118209782210714),(1338,12987016787981636993041),(1339,1099011914909311159),(1340,133603213631642),(1341,999887088878067851),(1342,1013412731167121555),(1343,12986944727638752886809),(1344,1121530462063894697),(1345,136905573990569),(1346,1400655221998616608),(1347,19647110851799450076315670),(1348,819750799357165599),(1349,8929264565456276480169),(1350,16107044971),(1351,995408229403074696),(1352,29319845722898681519357974),(1353,10551929440923711389721),(1354,1094498968359362743),(1355,1099011914909532372),(1356,36574286084320138514333728),(1357,72543851211628798608523421),(1358,102816619602094),(1359,29319698144468883111936022),(1360,106115221397657),(1361,8412728726838417309849),(1362,1040449725517127830),(1363,8486434619096563007622),(1364,999886538719543441),(1365,999901932352168093),(1366,26599578080273431238426646),(1367,1396214294534086678),(1369,1035925232752582790),(1370,133603213631658),(1371,783713206245384238),(1372,999917878962176135),(1373,76171514204273959291510953),(1375,569519521424225367597751271618),(1376,999917328870719577),(1377,111225344855148633803726895),(1378,8486331036855090659496),(1379,10551929453568162258970),(1380,10588976081698453446681),(1381,344406966321076396266860669537587553304726),(1382,869295345343209638),(1383,1026919682631073959),(1384,139104933011692),(1385,1139547611231781084),(1386,1080992019110232231),(1388,5030592245946530158944270576828599),(1389,9335147005764091469994),(1390,11437373169657520209951),(1391,999899733328912537),(1392,1013431976244936864),(1393,102816283877533),(1394,128106058088617),(1395,76473561164708137047490754),(1396,1040450275608510671),(1397,139104597442737),(1398,96718234826095207838384153),(1399,101167352135815),(1400,15973605535),(1401,69521425950599287017750662),(1402,1013431975707648145),(1403,16175128798),(1404,16979435613),(1405,41210997066852412905024768521708699798),(1406,1094475876803010707),(1407,828762948696940713),(1408,26599578134303431016529945),(1409,8966117537150907105427),(1410,12618009843415447429145),(1411,15201256648396795215928),(1412,76473745663680668939780263),(1413,34155991687204313848217632),(1414,1080990369305968814),(1415,7674642764716689203340),(1416,972895731106177177),(1417,9335079443521531822237),(1419,11806353092076122865689),(1420,8818512056613516525702),(1421,1085494518957662409),(1422,132504104468625),(1423,9187550532427432255689),(1424,1085498367919333552),(1425,68916704736828746720600217),(1426,8892402627796627103889),(1427,1139544311555875029),(1428,8191327264457341984921),(1429,1139544311555596466),(1430,74962256325246109491724454),(1431,76471679376112044857458838),(1432,1950157048700657686),(1433,1139544311555645621),(1434,102815746990219),(1435,596756016009306079611418329248),(1436,123616354638624696635285538),(1437,12618036865563303231567),(1438,97318457401499),(1439,842270998732849323),(1440,1094477526137757862),(1441,2515308503280075497716417898545186),(1442,8523395679932774604935),(1443,8191327264457543041159),(1444,136902151168176),(1445,71939646596776408078729384),(1446,9187505488733100589209),(1449,626472924366146514227314466984),(1452,1089973926376145066),(1453,842273746773524627),(1454,936828446482432033),(1456,1445708812606111776),(1457,1661881594988331040),(1458,10551785325185745502233),(1459,1121529911972421813),(1460,6494033124652764766344),(1461,139104597450925),(1462,73450729886136926427529384),(1463,102816753819818),(1464,76473745663680668939780273),(1465,9187564044322335940742),(1466,34156139337730741036646417),(1468,36574286124867380446691360),(1469,1008927826257715356),(1470,136902151168160),(1471,1026942225639629000),(1474,1950160347168391206),(1475,8966117537701804040339),(1476,9187564043225576104141),(1477,8966117537701803770003),(1478,1117015867454570701),(1479,106114684543133),(1480,1094477525197996179),(1481,12987052816778589241376),(1482,73148203409419531283742855),(1484,8744783628215627874498),(1485,15973671119),(1486,9335169527061635563692),(1488,10588976097642378879001),(1489,34155991763780352531103776),(1490,34155991763778151360233489),(1491,8965991420965225054342),(1492,1139547609419415733),(1493,626472923923402159352547131552),(1494,139104530170037),(1495,5132066192780510489421014776692896),(1497,76171514204269013099806900),(1498,116009685147786),(1499,8191327264457945694343),(1501,6715331001493094449206),(1502,1116992773347090489),(1503,819750794995089425),(1504,873792346357121158),(1505,819741998902067247),(1506,8412728729037172129949),(1508,819754099772031030),(1509,133605831155925),(1510,927841588460568607),(1512,8781695141208057569449),(1513,133603213615274),(1515,106115020071065),(1516,106114483224721),(1517,12483739702),(1518,133603213394067),(1519,8117409665079062012051),(1520,990879889489027212),(1521,999886538719502471),(1522,12550750355),(1523,869296444452053046),(1526,1071987015254663341),(1527,9335169526511208620205),(1528,7158178969947227742342),(1529,8781582533072008765578),(1530,589328374629706489465985630342),(1531,71939609680754869359984774),(1532,8191075032089131925643),(1533,1040450824827379878),(1534,1040455773166624934),(1535,1896045683048497174),(1537,1139544861177446556),(1538,1049460773398061206),(1539,1445686270402904102),(1540,76473708517959602951004314),(1541,67706967066798643294625839),(1542,7195054434899507363926),(1543,963870386017198219),(1544,13873054991866326212696),(1545,8486511180284925698087),(1546,716156463526002778),(1547,139102986543277),(1548,1035947225669755014),(1549,9335174031210079281335),(1550,9187564047075276095689),(1551,86871082917935),(1552,113260302041135),(1553,62871743471239490652143663),(1554,16913121358),(1555,16913399920),(1556,1008893184392683567),(1557,12617969311018801094687),(1558,1040445877024710791),(1559,16913268832),(1560,16912924726),(1561,16913006656),(1562,113261375897744),(1563,7305658338148569120903),(1564,927847086958313519),(1566,8412584591307564245127),(1567,564559297937638673671957897362),(1568,71939498793112749145948328),(1570,102815747006603),(1572,810742502202261534),(1573,864790096045736000),(1574,824256600088977543),(1575,9298276039463032791218),(1577,532370741000900062143799582873),(1578,7084391984856363483200),(1579,1116998273120755879),(1581,1071958427885191337),(1582,121510397894802),(1583,9003105604190109843602),(1585,1139544862183743626),(1586,1139542111659843722),(1587,102816082665626),(1589,8264857502583775559738),(1590,123705729687702),(1591,9003105614084372316335),(1592,1116976276981891161),(1594,5050916750347700484649892280025264),(1596,927843787483856943),(1597,134156727574675),(1598,16175194158),(1599,819734302320672815),(1600,113259362074671),(1601,79171951386671),(1603,16175194339),(1604,55616823422433217888854151),(1605,139104597442732),(1606,1139542659536691372),(1607,1071953480082858119),(1608,1071983716652630151),(1609,7195099482442733838508),(1610,9298172445125053251740),(1611,1121502421899878560),(1612,131957301805227),(1613,1139542660073562272),(1614,36574175493945280184918033),(1615,549710667370013839713662861458),(1616,1071983716719779975),(1617,1071953480082710663),(1618,9335115476167445512386),(1619,16912728094),(1620,9187577558973266985127),(1621,9335115457474271305909),(1622,1067475718978773158),(1623,12987016787981905813536),(1624,1013431425616298014),(1625,13577348635934797389872),(1626,65289410570967669760229521),(1628,16241639454),(1629,12483543070),(1632,1294366),(1634,6862891406993494630427),(1635,8781690634308687618249),(1636,8892357580805304238225),(1637,1134993974026280990),(1638,102265185329182),(1639,1071983720075223209),(1640,1117024664621260968),(1641,1085495067438227601),(1642,515043812207827262307116081297),(1643,1121502422369714342),(1644,1071962825931727018),(1645,9150422813659485626426),(1646,9150548930945954291766),(1647,1117024664621293736),(1648,74959009283906837427200087),(1649,1121523865061171383),(1650,1117015867252736089),(1651,7896134288640320413774),(1652,869295345208991904),(1653,869295345141883040),(1654,1103483076057931942),(1655,67102135172563114608607318),(1656,133606099534002),(1657,106115221545133),(1658,8929061902373466046630),(1659,941344690761965702),(1660,65289927187896921448718471),(1661,596756016009306069164849627289),(1662,1085491219281461295),(1663,130857521504425),(1664,1071978770998042762),(1665,255044967790932805512935505942),(1666,8781672595169018765484),(1667,15503966383),(1668,716156463526002742),(1669,8006823787224095662220),(1670,7121262966551994310710),(1671,564568668182809485254904529056),(1672,12987016787981637378080),(1673,9150454355355390812312),(1674,1008925627905581208),(1675,13691871387),(1676,106115154485424),(1677,279807093454708262015361998880),(1678,71939498806625747118448812),(1679,132507124932784),(1680,75264635363083714307678358),(1682,7084252339176946802713),(1683,7121168378859754864656),(1684,564568668182818492454092210336),(1685,1099011914909589718),(1687,106115221414045),(1688,8265069165717538734161),(1689,8781677105915740168367),(1692,711654513434615946),(1693,1067447680156934282),(1694,1121528811319910573),(1695,102816283811987),(1696,102816284000428),(1697,842273747780386990),(1698,132504104657065),(1701,76171477315281164759933111),(1702,139104395952301),(1706,130304678707373),(1707,1013430876397756576),(1708,73450729886136926427553966),(1709,124806650757288),(1710,8412557571359201657000),(1712,8412526040113757872262),(1713,58337570707452373950128295),(1714,106115221545129),(1715,136902151102633),(1716,13872496542763753201720),(1717,15101190319),(1719,123615100178952994481725446),(1721,106114483314848),(1722,13023946315373113827416),(1723,1094477526137757831),(1724,68915671629080378624761991),(1725,139104328556725),(1726,1139547061408858292),(1727,68916963067816319242567830),(1728,8560311685525890449543),(1729,8154186046991450128522),(1730,136903225057464),(1731,1013432522309238831),(1732,828762948696760467),(1733,9335169527061635563697),(1735,1076487315138936879),(1736,8818255315145972899870),(1737,968375087236792467),(1738,1040432681274720431),(1739,623997044361371742119478616244),(1741,7600770183740147687454),(1742,1013416031379914905),(1743,1076490618572988554),(1744,616567892008974100318041473176),(1745,810742502202212376),(1746,98967590600810),(1747,824254950418882710),(1748,102816082665619),(1749,1026919682631098536),(1751,927840490828922958),(1752,34155991763780352463994912),(1753,8486430115490425069607),(1756,85765866643483),(1758,98967590600819),(1760,1139547611231748280),(1762,9150620988537844391975),(1763,1116979578671136815),(1764,11437373169657520111647),(1765,106114684543121),(1766,1008919576832639023),(1767,999886538786676871),(1768,11806208974138932191257),(1769,15033172027),(1770,67707446826260851558449199),(1772,16711983320),(1773,138555110088899),(1774,1094477526070567051),(1775,1099011913835569335),(1776,8191327264458147258515),(1777,1076485117055426698),(1778,14362820694),(1779,3427974836415235819003942357270562),(1780,8744797145060078903469),(1782,963857191340261423),(1783,963865988373282902),(1784,720663361889706119),(1785,74962256325246109491781798),(1788,7674638254519522304135),(1790,1013432526066860049),(1791,130853629149233),(1792,1013428677307007121),(1793,564568668182714883271296229521),(1794,8191318186330660544543),(1795,71939572701689532458025119),(1797,16175055023),(1798,1071983716719780009),(1799,7896075754493575372886),(1800,1121529912375124149),(1801,117570471175457090184601610),(1802,1085473625216540847),(1804,97025631585535377879203872),(1805,68917073752787108832157841),(1806,139104933011676),(1807,123708011618457),(1808,139102986379445),(1811,596759038434531075377449156784),(1814,616563056637872157411526312093),(1815,139104530170069),(1816,7896026205551489368087),(1817,12550856883),(1819,626466576952155204009168748704),(1820,139104060121269),(1821,76473745663674069454094493),(1823,626470506366937860168909824145),(1826,963865983540912159),(1827,73146875104243433854066857),(1828,616563056637872164009267445920),(1829,8117346603139205333137),(1830,1135020364116910097),(1831,16913465464),(1833,252),(1834,2064626),(1836,102816082534539),(1837,16912613392),(1839,9150404794861318774800),(1840,1071959527396843665),(1842,134702188167317),(1843,26296202859679909463449626),(1845,11677589535),(1846,1071952929924194439),(1847,1094477526070419595),(1849,5756032719373581115408),(1851,708156715016145486697917046810),(1854,9150233632238566301712),(1855,1080977169931051089),(1856,102816216883354),(1858,871584749912597875665628561425),(1859,9187550532425552830630),(1860,995398333932773533),(1862,15200409881501929570321),(1863,75264635291046463315312792),(1865,279800745413397015364444094489),(1868,927825089276403736),(1869,242),(1870,1089951383434608731),(1872,1139547609419391129),(1876,136904835883177),(1878,1490998),(1882,1080950779504353327),(1884,10469728284),(1885,16980582636),(1886,1687630),(1887,12885647424),(1888,1572928),(1889,1116979577060188207),(1894,123314123386407213708361757),(1895,67),(1896,11678236751),(1897,13825851550),(1899,123157785583712),(1900,15033909344),(1902,12886425664),(1904,113259361820719),(1907,8892402629997260775591),(1910,9664421904),(1911,1179664),(1913,8744783614469786189992),(1914,130857454854339)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574681,get4 s2574681 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574681 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdac0858ce31441 0x2db46ac82ff045e 0x282c13082c91682 0x395449a89fd0636) (w 0x29ae4b183449417 0x196454e85690c25 0x3954558c2c91682 0x282c30a89fd0636)) (q (w 0xd64025893504c2 0x184c6ee8d5a957b 0x376c5108d4303ba 0x2cd256bc2c91682) (w 0x28845b64b15848a 0x282c30a82610592 0x24d44fe831b157a 0x267c6d549fd9caa))) (q (q (w 0x2ad46ac85691656 0x25bc32c82c91682 0x12c1308e9b06ca 0x282e49a89fd06b2) (w 0x2cbc0858ce31b15 0x8d40f781f106ce 0xa9c43782291682 0x27f449a83651416)) (q (w 0xa9454e8da290df 0xd9c43781c5053e 0x24d4056826106ca 0x1be4225854490df) (w 0x18d43bf444b8eda 0xc646d1877b0896 0x27f443783130636 0x24d405683590096)))) (q (q (q (w 0x1d8c18d873e8897 0x2b62258935015a 0xc746ed81eb141d 0x1021ccc3990632) (w 0x112e03e80830796 0x18d63ae80671111 0x34ea1f0c3e11a2d 0xbac04e473f84ba)) (q (w 0x1dfe13087f8813b 0x30323fcc2ed1461 0x11b449e486f8022 0x253e284894e927b) (w 0x2002099c1a50265 0x69c53d48018b1e 0x282e2df8bf293fb 0x2d2507c0a51a7d))) (q (q (w 0xdfc67d40b583ea 0x270619589c09463 0x9d24dcc5bd1371 0x7d46044a7b8cae) (w 0x2aee2e88aba957b 0x193a4e9cd1f13a5 0xefc66a4b3589e6 0x2d461c38c74969f)) (q (w 0x3bca5aac1b91c05 0xc746cb4b578a9e 0x25460d7895096bf 0x2d2437c01510dd) (w 0xe2451840b58352 0x2cd63028b349463 0x358a5a8c37f16a1 0x347c7134b6d8626))))) (q (q (q (q (w 0xd140b389e896ef 0x258472a82c90cb2 0x2e061ac804b015a 0x38e07480e303bd) (w 0x2b5e57e8d7715ad 0x18544ed8d5906d5 0x12c1308e5515ae 0x2e044b080ad06b2)) (q (w 0x297c6b98ab493b7 0x2e044ed8e550592 0x2e5449e49db92c2 0xc0417f82c701da) (w 0x138439d493d81da 0x95c6d54ad78e9e 0x2e062bd8ba495fb 0x20f43a28b838506))) (q (q (w 0x346241ac839106a 0x23d4432483991ca 0xd140b3813d0606 0x2e0c469483d8592) (w 0x18f424a875711b6 0x20f40d9817b106a 0x3a6c1ac804b0cb2 0x144c05681af19ca)) (q (w 0x20d67708c788c7b 0x20f40d9863d10e2 0x2b41ac804b0cb2 0x292c41a463d9d36) (w 0x12c32c883d0366 0x18f40568e9b06b2 0x18f418e871c8c7b 0x3a6c0568513035e)))) (q (q (q (w 0x94c124463d93b6 0x2ad41b48993106b 0x2e561528ce89707 0x24d25cbc31306cd) (w 0x2b474d863d1706 0x18f613083590096 0xfac53984791afd 0x3b43078d7d0c9e)) (q (w 0x170223cc96f1072 0x4f43fd82191216 0x2ad41a2804f18ca 0x196423c82c914da) (w 0x6cc236886f01da 0x2b449a8479835e 0xd6402582610a26 0x2cba307c9db0c7a))) (q (q (w 0x231a3fdc96f14c6 0x2bdc3fd81ef1286 0x24d43fdc96f153a 0x18f405680ed0c1e) (w 0x9841ac804b13b6 0xb4c0548a728c1f 0x3b418e82ff127a 0xb4e0d985d11072)) (q (w 0xb4c32c845b1611 0x183c18e85d10602 0x276c1ac804b04c2 0x26c4056863d01da) (w 0xd6402580ad0c7a 0x6dc169c8bb0097 0x183e2bc85e088b7 0x116c32c883d1db1)))))) (q (q (q (q (q (w 0x30ba22dc04b036e 0x366c3dd463d8096 0x1d74250873890df 0x24f64db8c209217) (w 0x116c65c49438a8a 0x9244a186f893b7 0xb2455a8345009e 0x1ebc02587b704c2)) (q (w 0x1edc0e589db1976 0x250e22d8e530096 0x2bf412b86d91439 0x35f44b78347068a) (w 0x1d6c31b874e8db3 0xb4c0e5894300c6 0x1d6c31c874493b7 0x186c4868a928c73))) (q (q (w 0xc1418d8ce50eea 0x48c12485fd133e 0x2ad41a2804f18c6 0x237444788bd0592) (w 0x250c0bd8261116e 0x12c72989db0cb2 0x1be447a83028eb7 0x9240a080150146)) (q (w 0xb2455a8345009e 0x70c32c8261126a 0x394c22d89db0eb6 0x18f425f871c8147) (w 0x116e051831d05a6 0x17ca079c31d01e5 0x3cc49a44bf86ee 0x6dc05189c313b6)))) (q (q (q (w 0x2b8426640a388b6 0x336c41640f38a72 0x2f9409d81e088b7 0x14d238ec3470686) (w 0x14e2232c4f508ca 0x12f459b44f59546 0x8d45af44bd8a6a 0xe543d7475b83e2)) (q (w 0xe560058011002a 0x39545cb8d8b06d1 0x36f4459482d8146 0x20b45cb862d0d6e) (w 0x20b60518b7d0146 0x297a46ec0a314dd 0x25841648ab504a6 0x20b4051836906ce))) (q (q (w 0x2254250877a921b 0xda412988e89287 0x24d44e1cb97156a 0x28c486882d11ba) (w 0x15441c78a968147 0x32cc38a8616871f 0x8542de8b2c8e2b 0x224c2508778905b)) (q (w 0x2436051873291bb 0x276e29c8cf70241 0x352c3098b6d1681 0x196416487330e22) (w 0x287672a80a312c2 0x184a52fc17d0f2d 0x298e1648545153a 0xa0e46a82830ea9))))) (q (q (q (q (w 0x2b62531ca631ca9 0x1d5a1c1c3730706 0x275c3094a6f80ca 0x19641648b4104da) (w 0x298c2a28e551a96 0x7c472349d792c2 0x6dc0e58c1e94c7 0x2a2e18c8a8a94e7)) (q (w 0x184c6ad8ddd0731 0x2a7455880ef01ce 0xb242de89e91442 0x287472a89610cb2) (w 0x1a5c1c8439993ae 0x275e14989b88d2f 0x15b24f4c31914c5 0x2bf41a182f90e46))) (q (q (w 0x362c0f783650b5e 0x2a7436c8b9d1afa 0x15b61cc890d12de 0x1be40db84791079) (w 0x2a540f783771386 0xd1402785450492 0x15b432c82c9156a 0x2a7447444798732)) (q (w 0x20f22b6cd45118e 0x77c37c80e90ff6 0x13c12483770f4a 0x270c2a283450bf6) (w 0x15b432c82c9156a 0x11e61cc84791a8a 0x9b41218acd11d1 0xb2455a85451656)))) (q (q (q (w 0xe6423c8e9b0cb2 0x2bfc5624399926a 0x1edc5c0873c88f3 0x1943a2456d8f86) (w 0xdae149836a8db3 0x21ec61485bb1ba9 0x1ccc02586590b76 0xc644e146f98732)) (q (w 0x2e5c1b483671b16 0x19642dd87048e47 0x12c05189b10f6e 0x1be61cc86f90e66) (w 0x6dc0e5893d0e65 0x30d2382c6f90732 0x26c4610474597b2 0x26dc38287330146))) (q (q (w 0x19423d2c6f90732 0x13ec29b83690a7e 0x2e545ec86ce8ff7 0x28c4db89b10f4a) (w 0x1be43828b970e66 0x28e1cc8d070732 0xd0a163c2c71b25 0x36aa133c2fd04ce)) (q (w 0xddc1c143998486 0x3574133438386fe 0x1b3e1658d9284cf 0x39c2fb84630921) (w 0x12462238b870596 0x1be628b868b0f59 0x1c1641381a10ed1 0x1da61648a6114d9))))))) (q (q (q (q (q (q (w 0x33ba3d2c1ad1331 0x190c4d3482781c2 0x15404146438c8a 0x19162a288648107) (w 0x79241ec2471569 0x1a3a0f2c347048a 0x1eb40c1878d0272 0x2ad474d468f98aa)) (q (w 0x23a61648864918f 0x1bbe09e81370ddd 0xd2a343c6870f59 0x269e123890d9c66) (w 0x3a6a222c4450bed 0x209c3b2483d907a 0x7b407e833c8ecb 0xe0c3b2841903d2))) (q (q (w 0x63c3c2438388da 0x1ec2343c6870336 0x1eea3b2c843031e 0x45a413c84d031e) (w 0x1b024d8c11b13ee 0x1a3c09c89f7831e 0x27dc3e74a1d8d0e 0x27de0e881188f9f)) (q (w 0x26ec3f8c7f10721 0xe2c20b87f09377 0x28860f08344882f 0x193a530c4030bc1) (w 0xf1408e4a6385ca 0xec1e943c58782 0x27fc1fb403b8b2e 0x2b161c189529563)))) (q (q (q (w 0x17ea02fc1d300bd 0x312a054c0a90156 0x66c37741d3831e 0x2872347c68f027e) (w 0x1d1a377c6870276 0x16162c2878d0332 0x4623fdc1c30ff5 0x8c41cc4a1d9396)) (q (w 0x11121ccc27504ee 0x111c2fd44458c0a 0xfda165c2cb15b3 0x12221bac37306ea) (w 0xcf21fbc37706e6 0x78420c830301b2 0x2b860f681e903ba 0x2bfe2a6854f0bb1))) (q (q (w 0x150c0f189e11605 0x2c0e0fe857293c3 0x38c2584c2891615 0x2cd44b847f98ff2) (w 0x2cde1508daa965f 0x140a5afc39b12d5 0x140e0de81091336 0x2aa25b6c1970e71)) (q (w 0x67439d40db81b6 0x3945c54b818326 0x2db65b6876081cb 0x30b40ee81e91659) (w 0x182596cc2d03c6 0x295c2fa406184b2 0x17e252bc6291506 0x2a9a2fcc45d08ce))))) (q (q (q (q (w 0x35c6364aa7848e 0x2e1e09f8a4c9707 0x46408f82e70179 0x2db65c08b6c9717) (w 0x30d25c0c9fb1015 0x60439d4b9f84ea 0x20443db4ba58316 0x30d2277c4ef0eea)) (q (w 0x1d9443d48118536 0x22dc0c7884e8ecb 0x2ee60c788469763 0x1dd25e3c0751981) (w 0x68c3ab4bcf830e 0x2ee65dc87b497ab 0x1e525f4cbb10f79 0x1eb25f5c7b50302))) (q (q (w 0x2fce3c6876b02fa 0x1dea3b0c1870ec1 0x2102600c84f0342 0x30c47b4c09830e) (w 0x14147054c0d9ba2 0x2f565ea88b6985b 0x239a61dcbb9113d 0x1d22621c2a90546)) (q (w 0x273c34b474987ca 0x29be0df8a6e8d2f 0x1cd2623c42d0a71 0x376452c4735814a) (w 0x2d162868b4494b3 0x312e31285610be5 0x325a2d4c5a90f7d 0x1222196c32d14b6)))) (q (q (q (w 0x6043b04a5b9896 0xdae195836a8ec3 0x253e4a783bf1645 0x24ca48cc42d1231) (w 0x300445b4b238746 0x1e540cd889e9803 0x6043db4c51908e 0x1a1e34388490f2e)) (q (w 0xc0c2f68de90c99 0x369c10a882d1ab6 0x141400184df01c2 0x20b64be816489bf) (w 0x15344e784810add 0x9d22a6c6570a96 0x1c84229497d9886 0x2dee1c28b7a939f))) (q (q (w 0x1d3a5a3c0ef168d 0x66c3ca4c59832e 0x7f40154c61908e 0x17d417c8a5698cb) (w 0x30142a28bab0a06 0x266c4b5858d0792 0x140e30086251bb2 0x17825d5cc4b0919)) (q (w 0x311a572c59f15ca 0x30c4164c478396 0x5ec51784ee9897 0x12be257896a98d3) (w 0xd82639c63b1185 0x25bc5894c75977a 0x1d8c0c9878498ef 0x2c2a3b0cbf30ec2)))))) (q (q (q (q (q (w 0x60442a4bf3881a 0x4ac5b248558f46 0x338c2ca81fe98f3 0x1d54101874283ff) (w 0xb1412180f88b2b 0x325e6f08c9e990b 0x5262da81ef0291 0x36a64fce59174d)) (q (w 0x32141a24cb78a1a 0x143457b4c85868e 0x8640778a6c9973 0x13c09c81de997b) (w 0x323a65fcab514f2 0x245fa4cc3852e 0x278e09b89e297eb 0x78a66ac5051a0d))) (q (q (w 0x82c7434cdb8272 0x85c2bb4ce38b7a 0xd0a674c5bd0756 0x327c49d813903be) (w 0x4ec49d41399cb2 0x336a677c343068e 0x16a468d4cdb8276 0x336e66d83448b53)) (q (w 0xce267bcb15001d 0x143432e4cfb8376 0x345e12381de8cbb 0x14f268cc14d06d1) (w 0x118455f453d861a 0x119c6ef4d1f88ba 0x80c40f4d2388ba 0x2a0c6d048d591aa)))) (q (q (q (w 0x2d9e22e846716ce 0x240c1008669139d 0x1a244168351069e 0xc345b280c3181a) (w 0x141457b42018302 0x31ce63988a2939f 0x3bb2696c63b11a5 0xd1269ac6c5140e)) (q (w 0x18ec37f8d37827e 0xadc05f848f0746 0x34d4335893f05e6 0x28d40728d2d0406) (w 0x6d44fd87e11902 0x25ac27b8505129e 0x5ec7298c73095e 0x1dec0958c4a81cb))) (q (q (w 0x80c31d879d0f7a 0x24646104a359a5a 0x5ec6168733146a 0x1c04186850512b6) (w 0x3b047618c2d0e66 0x256c3998ebd01ca 0x31cc257850512d6 0x394c49a8c2d139e)) (q (w 0x293464140e59d5a 0x32024adc6ff027e 0x256c31d89ab149a 0x14146838733168a) (w 0x14146838733178e 0x31cc2578697088e 0x141475e84f309ee 0x1d5a4adce53126a))))) (q (q (q (q (w 0x100c2068539036a 0x10b40da8538881b 0x10340c98b08939f 0x236c3bd87570af6) (w 0x2fca206c79d11a6 0x15ec0cb8a358512 0x1e5445288a90e9e 0x1f84760840d0c76)) (q (w 0x14144a789fb139e 0x31cc257896b09ee 0x28d43ab440d9ca6 0x15ec100877b1232) (w 0x234c46d81810256 0x1f94460879d0f7a 0x14142f1830d0c76 0x32ca584c7e11d7e))) (q (q (w 0x1c0c4ef85570b46 0x2c2c36186c707e6 0xfce2bd830d18ea 0x1b122abcc970bf5) (w 0xd7407f85a38cf2 0x1984017834f015e 0xa1c038865b0cea 0x49c03283f3050a)) (q (w 0x1dcc0618201024a 0x60418687d91142 0x1d3a057c8ad0af6 0x15ec0578919146a) (w 0x2294454830d0302 0x229c45688470f6a 0x178c2068b090f2a 0x39476785050c82)))) (q (q (q (w 0x25ac1da84af1d7a 0x3ab4729895b18e6 0x1c40648666815f 0x12940b286d500d6) (w 0x22dc342812b0946 0x1b0c3f288c10f7a 0x241413c83610c76 0xf6c1f283eb0e92)) (q (w 0x3242024071861a 0x594203851b019a 0x1b0c364868512aa 0x1d414540e58256) (w 0x369411086930d56 0xd741a8834f16d6 0x22dc03280e506c2 0x18ec3f288c10f7a))) (q (q (w 0x11342338445058a 0x16d42e180710a02 0xc3426e8ecf1972 0x1a1c75f87e11d72) (w 0x2bc49a8e531972 0x310c3a740719d7a 0x114c28d82d50816 0x1b2438f890312aa)) (q (w 0x128c1b0837d0d8a 0x241413c8579094a 0xf941f587490bb2 0x228442e84dd07b6) (w 0x1d3c4be800281cb 0x2fc2058c710916 0xbc428d851903fa 0x1b244b98955127e)))))))) (q (q (q (q (q (q (q (w 0xc3444f85b50d86 0x3fe16282b7115a 0x1294481858308a5 0x17fc28d89110de6) (w 0x177c38787210806 0x239c110858b0cd2 0x9e41a8834f16d6 0xb1407f836106ba)) (q (w 0x1174233844508c2 0xc340728501089a 0x1e544568847113e 0x3af403888a10fb2) (w 0x170c2da8cb90d0e 0x394c32085e309ba 0x1c62a980af126a 0x18ec46d8957116d))) (q (q (w 0x341c39940e5861a 0x39628684dd01ca 0x18ec3ce819b116d 0x341c3ff40e581ca) (w 0x22a444f819b12ae 0x1f8418680e50f2a 0x3af4760850d09ba 0x1982072c071015e)) (q (w 0xd741428287069e 0x1ac3658e1306c2 0x1024657895d0df6 0x1e743de88db0256) (w 0xb4431d87e51182 0x1a1c75f87e1061a 0xdbc49f40ff9d9e 0x1ab40ef8089057a)))) (q (q (q (w 0x9cc3308ca1048e 0x9e41428287069e 0x1b2c35e836106ba 0x32bc3ff86fb0b7a) (w 0x22a444f830d12ae 0x1f643ca88ad108e 0x3fc34385e31142 0x137403880e51d7a)) (q (w 0x3ab405789350aba 0x24425189ee80e3 0x15f428c807300da 0x14f44aa893f05e6) (w 0x1b0c36286c912e6 0x1b6186820306c2 0x1d5c039c23b151d 0x9e413f85e10b3e))) (q (q (w 0xf941ed84dd00da 0x23043f2873307d6 0x18ec469884f11be 0x1e740cd884e8113) (w 0x224072c63b0123 0x1cc3a7408985a2 0x9e413f85e10b3e 0x229444f819b00da)) (q (w 0x1f643ca88ad108e 0x3b3c1ed80891142 0x1fc42dc87331d7a 0xf941f58c7316f6) (w 0x394c2a28b270a02 0x3ab403880af09ba 0x1dec06d875680db 0x10246d8890f0512))))) (q (q (q (q (w 0x234c46d857b061a 0xb4431d88df109e 0x135a039c0ff0a1a 0x18741a784a50946) (w 0xa1c365890306ba 0x36c437d86f3050a 0x227c2bd830d195e 0x22b442388a51152)) (q (w 0xb42039c0730f2a 0x1cc628863b0122 0x1514593850107b6 0x1c40368ebd1ca6) (w 0x1b675684dd015e 0x1c63c281970e79 0x23e436282030a79 0xc344ab892d116a))) (q (q (w 0x2266ff836080e7 0x1a8c1e68b0304c9 0x17bc2f686c30d2e 0x3264516864d18ea) (w 0xd1c1a281a7047e 0xe8409b89e302ea 0x19c2048cd070e66 0x1ad4761830d12ae)) (q (w 0x137475e8af70122 0x2c4c27d84fd09fe 0x1ccc729806d12de 0x2f0a057c9351a0e) (w 0x2bc4078af70122 0x13f427f8d070e66 0x1b449a896f1626 0x28943aa40919ca6)))) (q (q (q (w 0x1bec36586bd140e 0xd140d382b71042 0x137409b89e302ea 0x1cca057c30d0e66) (w 0x1c0206dce0b0dc2 0x1ad405780db0c76 0x382c3998e5309f6 0x2440368ebd0fc2)) (q (w 0x243c3bd40af926a 0x243c3b940db91a6 0x102406d863b114a 0x27ec3f086b50ce2) (w 0x1374039867081ff 0x2c8c09c87330fc2 0x13fc0578ebd01fe 0x24d44b78b1309f6))) (q (q (w 0x3ab40488e5300da 0x1ad40c78cc080e7 0x22f40c787c28123 0x20540c787a8815f) (w 0x5ec555809081ff 0x1b427d8073126a 0x2b6a039cec11ca6 0x23240048243195a)) (q (w 0x33a46c085890b22 0x2464b78139042e 0x1ccc75e850d178d 0x330c00441258122) (w 0x1514599865717de 0x18ec20480da824f 0x319429e41a78ce2 0x234c657857b0de6)))))) (q (q (q (q (q (w 0x37c01a863b11b6 0x8061d1830d034e 0x1b2c48180cb06b9 0x1bec3798285050e) (w 0x22a42bd8caf1b62 0x80445087d9114a 0x49c35a87e1061a 0x3af409c81430c82)) (q (w 0x25bc589855d024a 0x1b472984fb00e6 0x3b4c75684dd126a 0x22065c0730a1a) (w 0x15147308b331cda 0x25bc32b81390122 0x1a2c5e787b6824b 0x32c49b81250006))) (q (q (w 0x25bc589850d09f6 0x394c036893500e6 0x1d4c43d406d9d82 0x69c638891080e7) (w 0x1cc35a87e11cfe 0xd0c1348365060a 0x29a455f81b30bde 0x19643888b33099e)) (q (w 0x2544534817b0bfa 0x32e32c87111666 0xd14123830703bd 0x49622385ef0686) (w 0x30fc1b2811306d1 0x2afc2fd84cf059a 0x2ccc60180cb024a 0x341c70587111a3e)))) (q (q (q (w 0x1b44b7896b0cb2 0x344a065ce53126a 0x3ab2093cc8b15d6 0x69e3f087c10a3e) (w 0x29a40d98e7f02f6 0x1ad409385fd0c0e 0x25ac4a88af709ba 0x806729806d12de)) (q (w 0x2b9415382a1098d 0x2ccc28083e507d6 0x19642a28d1f0b82 0x8ee729896f12d6) (w 0xa160d384091d69 0x1ccc11d82011119 0x32e49a806d0196 0x253c100ca6514d1))) (q (q (w 0xd1211dc385036e 0x49c07885ef060e 0xf242f585728517 0xda429c821b15d6) (w 0xa2c0e48b231382 0x1a5c24784470476 0xe1c1d08d0715ee 0x25bc1c28a47188e)) (q (w 0x6dc4a78a688477 0x30b461a428b870a 0xa2c1c28a47188e 0x25bc11d85451666) (w 0x49c092855685a3 0x1aa44588c84824b 0x170409281c91382 0x1514599828b05a2))))) (q (q (q (q (w 0xe145bd8a470476 0x24d432c896f0196 0x1f42065ce5300da 0x15ca092c4470bde) (w 0x325c07883cd1476 0xd142f685ef1596 0x181c534814d17ba 0xe8427d8659024e)) (q (w 0x94c677423b95ee 0x2a845918369129a 0x197427f823b0376 0x30d211dc96f1626) (w 0x2ccc53481bf1c16 0x32c32e823b0a8a 0xa2e729806d126a 0x1f8435a8e7f1221))) (q (q (w 0xd9464b83050926 0x49c13485fd0bde 0xd1c1a2828b0b82 0x29a40bd814d037e) (w 0x2ccc32e84fb0cb2 0x1b4065823b0a8a 0x1c7211dc9351ca6 0x2c8c1b4894d04a6)) (q (w 0x2c4c11d81bb1542 0x1b44b780cb09fe 0x1ef2065ce53126a 0x8ee1fa807507ae) (w 0x1b6c378851b0d69 0x9d43998ebd0476 0x2c942ba84030726 0xb1407c858b0456)))) (q (q (q (w 0xd8c3a48501088a 0x25bc26e817b039a 0x11a11dc6810676 0x8ec1b48a690536) (w 0x141432b86810676 0x8ac1cc423b8a1a 0x25bc14c83650672 0xa2c14287328517)) (q (w 0x1ad42fe817b039a 0x23240938ebd14d2 0x24d403684dd0476 0x143428286571ca6) (w 0x1024338423b8196 0x5ec3f886b5034e 0x300c53483e50bfa 0x3af45938b330a02))) (q (q (w 0x25bc26e823b0a8a 0x195c729893500da 0x8ee065850516f6 0xa6c142c9ed1299) (w 0xa4c184428b9366 0xa141b242d1851a 0xc14588c905a2 0x24d4036896f0476)) (q (w 0x143428286571ca6 0x323c620423b8196 0xa6c2a28bef1666 0x32c32b81390122) (w 0x1b44b7823b1626 0x11a048ce53126a 0x2cda023ca690d6e 0x246c0234285854e))))))) (q (q (q (q (q (q (w 0x32c28680910e66 0x11e49a806d0476 0x3af441f8e7f034d 0x29a42fe817b037e) (w 0x137402388c9024e 0x8ec065850d0a0a 0x2532023ce5300da 0x6ec55080030d52)) (q (w 0x1b449a823b008e 0x11e06585051ca6 0x1b6152829f0611 0x2dc2048c4b10a05) (w 0x11845b340cb8462 0x180449a81a79806 0x8ee72980470122 0x11c3008d1f1805))) (q (q (w 0x300a145cb7b1ca6 0x12e41458a5b08ba 0x11c30080910476 0x18040d340919ca6) (w 0x285c56841a78a0a 0xc54183090486 0xe340d384b91d42 0x24432b85050a1a)) (q (w 0x394c0238601126a 0xc1c0788c048123 0x69e28281b712d6 0x2eac286830701e1) (w 0x300c52c845d14b6 0x2f941b481a716f6 0xcbc57e8aeb068e 0x266c3128a83064e)))) (q (q (q (w 0x19344b783eb0956 0x180449a80910ba2 0x55a048ce53008e 0x41c08481e10276) (w 0xa084cc051646 0xb34084865704e6 0x151412e89b514ae 0x38ec6458aeb1932)) (q (w 0x12ac312858d0b26 0x13fc27d860112de 0xd1a084c96f1626 0xc9c57e8aeb1a32) (w 0x2a0431285930212 0x25bc58984ab1c76 0x180404884ff15a2 0x11e7298935008e))) (q (q (w 0x29e455a8b471781 0x29dc2a8896b095e 0x294464540918596 0x123c2f58b4101c2) (w 0x12bc1d086970ad2 0x152c2a28c8712d6 0x348c72984f70122 0x24649a80470cb2)) (q (w 0x5046bb8c5314a1 0x2ad402783830492 0x382c64382cb14f2 0x39bc53c41098cb2) (w 0x32f411dcac5034f 0x11c49a809108da 0x1704109823a8517 0x1964164846d0516))))) (q (q (q (q (w 0x11c49a80910212 0x27842b38af28213 0x124422380d30596 0x2440848007001a) (w 0xc22048c0470cb2 0x34e1488d951c72 0x269419e86cf03d5 0x34c0018cab0612)) (q (w 0x1fc42ec8cbd0b16 0x195c69182c90e92 0xfac1f2850d0a0a 0x4261648afa81a7) (w 0x2e9c08480e70281 0x32f426f8cab034e 0x141428083eb0a1a 0x69c0a041099a46))) (q (q (w 0x4242a282cb14f2 0xe345bd850101a6 0x394c04885050a1a 0x24602389351a46) (w 0x92452880031645 0x69c1098d770722 0x13ec65f8ab512de 0xb24691809109fe)) (q (w 0x2460238e53126a 0x34e04880a3008d 0x15ac084c4cf0919 0xb2c5ad831b0a8a) (w 0x1f4409282c701ce 0x348c1648c0316f6 0x1c8c31689c2824b 0x141428681251d12)))) (q (q (q (w 0xb24729809101a6 0x78a048c047126a 0x111c60d8cbd034e 0x306c2a286011bbe) (w 0x4961f58ad081a7 0x11c04880d31269 0x18ec43540479ca6 0x11e023809190be)) (q (w 0x77a038cba500e1 0x34e181821301ce 0x12fa073c3990e65 0x16ac1c8821386f2) (w 0x8ee4bf8ad30c02 0x1ea2145c6e708e5 0xaa163c6a70ff2 0xb043e540438086))) (q (q (w 0xde42a584248597 0x180c11887f285a3 0x164c12d86250c56 0x12ec6ec8b51183a) (w 0x152c64382d112d6 0x84c27984f7152e 0x164c4b542d18c02 0xb442588dd90c4a)) (q (w 0x3312168c6010426 0x1d3a16ac16511f6 0x90c12f436f9ce6 0xe0e174833286fb) (w 0xe3618b8ced0c51 0x14e21dac5430aed 0x3bc5db43c996ee 0x30142ce43d78a16)))))) (q (q (q (q (q (w 0xfce70c836087b7 0x101649685a30201 0x5921d2c50b0749 0x22e06081010116) (w 0x30629a8c471789 0x14b4203c15300fd 0x1ee03d8160881b 0xf3c206444d8a6e)) (q (w 0x35c4ed440d978a 0x26a408c44918236 0x10245b044a38a6a 0xb7c20786fc894b) (w 0x14642c0864308aa 0x255430e861b0a3a 0x101436286c91206 0xb7e1408311125a))) (q (q (w 0xc462ff86b30579 0x71e0e38aa30a75 0xe62202ca3312d5 0x2a546ef871105d2) (w 0xf7e1ef8400881f 0x91c6338a19001d 0xf861f083f88803 0x39e32b807501cd)) (q (w 0x4a615d81291ccd 0x235a15dc3931559 0x233c42c44bf872e 0x135e0058011002a) (w 0x2d621bac3750809 0x16d477a440596de 0x2ef45c044df8b0e 0x6d421385368a07)))) (q (q (q (w 0x13ec0e085348a3f 0x6d44e78e368a5b 0x150e05e81188a7b 0x5a2abc3f710b5) (w 0x79200bc011002a 0x25ac60141e5827e 0x25bc26345819626 0x184416a882e8b07)) (q (w 0x16462db8af08b13 0x164e061818712f1 0x3af22d1c1871819 0x2f1429d45c38a0e) (w 0x16c0438039022a 0x14ee32b8df2822b 0x195c308cd3304e9 0x196e0c38a928c87))) (q (q (w 0x14a32ec507110d 0x3592029c2c91b12 0x99c1b246678632 0x2752133ccf30cce) (w 0x7e413346758cae 0x108c2db85dc8d03 0x223c70f87708847 0x65c0cc8191108a)) (q (w 0x1a4e01880848d17 0x1a5e3c981ab0f65 0x254a353c50916a9 0xc5f189fd0f4a) (w 0x1a9e448885b0d4e 0x29f45f18b8712a5 0x1aae44787b30a12 0x23bc4b5873f1a15))))) (q (q (q (q (w 0x193429e864f1326 0xd9c1748891113a 0x216c0bd8de50a12 0x30229ecde50356) (w 0x224442d844d081a 0x30403a85c28183 0x1ecc0be879313d6 0xa643fe82e70a7a)) (q (w 0xd9c192877106d2 0x1eca060c17b1bca 0x6540c487930da2 0xc943b880c1111e) (w 0x3066f2817b06ce 0x3043eb82a506d1 0x1dc2060c17b17b2 0x64c0cd81810d56))) (q (q (w 0x103606088451bca 0x1e4c226c1ab1bc9 0x564551453d881a 0x13e40ac46ab8a42) (w 0xe45f8811882b3 0x8ac09044f9978a 0x1f5c120807904ea 0x55c27c8bdf038e)) (q (w 0x1aac6f281450cae 0x564702885b1122 0x61c3b889530162 0x304422853d0f66) (w 0x39140bd840d0f26 0x14f43d98e050b86 0x55a03cc0c1108a 0x10343c9805502f6)))) (q (q (q (w 0x1f5c5878082828b 0x51405c80b7084e 0x216c03c8055162a 0x1e4c6f2817b1122) (w 0x1ecc0c38771081a 0x1e606088450a7a 0x109c03c803116b9 0x1ecc0c387710172)) (q (w 0x1e4c06088450a7a 0x20e448885b081a 0x20c02e8155038d 0x224442d80b9084e) (w 0x61c3b8840d0f26 0x304422853d0f66 0x27ac01280e68107 0x20c35581210232))) (q (q (w 0x170c3b880790062 0x14f43d98e05030e 0x37940bd889110b6 0x10343c980c1108a) (w 0x1ccc03d8ca280f3 0x5ec293811900ea 0xc470285c30cae 0x4dc3d981870ee2)) (q (w 0x1e4c03c824f108a 0x1ee0608de5081a 0x216c03d8095038d 0x1dc4018817b1122) (w 0x211409b87b3030e 0x10343c98079049e 0x101a03dc0c11bca 0x38140bd807b0a46))))))))) (q (q (q (q (q (q (q (q (w 0x1ecc0c387710062 0x1e41278845026e 0x3046f2840d0f26 0x53c213807e80f7) (w 0x1dc4018807b0172 0x93c09b87b3030e 0x5ec448885b00f2 0x1e4c06088451bca)) (q (w 0x35c5f84079881a 0x1ecc353813702de 0x223c0d0818f0ee2 0x2114206879300f2) (w 0x5ec42d80c11bca 0x5ec099813480f3 0x383c001818d0f66 0x68c42281990f26))) (q (q (w 0x1e444787eb0e9a 0x1ecc70780031262 0x1fac0c688450f26 0x5ec44781a30332) (w 0x24c203dc0790e9a 0x383c6f7408382f6 0x20c3d9818b108a 0x1d346fe80790e9a)) (q (w 0x24c2041c07b00f2 0x1e4c0bf87b30a12 0x1e43a6817b0106 0x11343d9408380f6) (w 0x1dc40c881850f26 0x1ec03c874d0106 0x5ec5be80a28107 0x1e4c38c87b2812b)))) (q (q (q (w 0x1dc43508191030a 0x1d34448832f064e 0xd9c1188de500f2 0x254a05cc17b06d2) (w 0x20c0bd8999188a 0x93c1a340c19bca 0x3043d9817f0f26 0x1d344488a690d42)) (q (w 0x2546f2808300f2 0x5ec1b483670462 0x2d407b40b98172 0x61412787b302e6) (w 0xc9434587710f26 0x1d340bd83670172 0x2546f2808300f2 0x1ec03c874d1bfa))) (q (q (w 0x28c45e284bc8107 0x65c0c58696812b 0x1ec0418de5108a 0x1cca03cc0790e9a) (w 0x16fc647407b991e 0x2d6361892c8107 0x18741b085c50a39 0x1a1448186c30de2)) (q (w 0x11a405e40b98d12 0xe1c1e385428183 0x4ce2b0862481ef 0x1a0a09ac24319b1) (w 0xe0c3154145864e 0x72400141558c4a 0x566055844882af 0x266a120c2c50ba5))))) (q (q (q (q (w 0x6c44b4424f969a 0x103628480028707 0x2462226c4130a35 0x11a670d896b0986) (w 0x94c12d8ad10809 0x12f610b8a48880b 0x104c2268af90b95 0x7d43058c8a889b)) (q (w 0x13e6527864c8987 0x1c2a28dc3d907f1 0x11842654527844e 0x2560de80948a7b) (w 0x176413c85791211 0x1e1c4f545438bba 0x31ec62e456196de 0x181c2e2c64f0bee))) (q (q (w 0x317a312c2c50bb3 0x1122341cc7b058a 0xd14345c5fb0152 0x56622e81588d2f) (w 0x3502353c1c30281 0x1ace16286ab83ea 0x1b1e4118a091035 0x179402486310bfd)) (q (w 0x1c8436f846f08a2 0xd9c11886a08093 0x127428e45e586d2 0x87e50c821e8d9f) (w 0x2eec0b946d184ee 0x94416d89f082e7 0x22c08082250032 0x2dfa00cc10306c2)))) (q (q (q (w 0xb6e1fe83ff0782 0x19440385bf1109 0x72c3df875900c6 0x16ec66343c1836e) (w 0x1b6e4a48c8a8dab 0xd7236fcd7b1739 0x10ec58040198032 0x1bf647b835c8dc3)) (q (w 0x8545da85451529 0x18aa380c2471682 0x2fac423470b9766 0x1c762108d568e1f) (w 0x274a28bc5171091 0x99238fc1ef0b5a 0xc3c3ae42658502 0x17a423847238e72))) (q (q (w 0x1a2448186e30c36 0x12840618e6716ca 0xbe112802e8bd3 0x9c2112c3130d01) (w 0x9c632b8cf3051a 0x89413889d506a9 0xf1c21c46818cae 0x10e61e6859c878f)) (q (w 0x10ca371c1b91969 0x27ac2f2473f9536 0x4dc1a381a91a5e 0x13ec0de85368353) (w 0xc34542893e8e93 0x1d664ca8aa08ea7 0x45c08d83cf1479 0x320448a88a4822f)))))) (q (q (q (q (q (w 0x1a8c4aa892b0a3a 0x2de21e7c6c30d92 0x261458247718bfa 0x6246388a908f0f) (w 0x150e18685428f27 0xa203c14d080d 0xc2c17947d78a0e 0xe1c1e685148fd7)) (q (w 0xafc164870b0b3a 0x145614880f8857f 0x1eec45a81890ef1 0x1edc0c385168b3b) (w 0x1de228bc6f90eea 0x1eec44988b5012e 0x704724470b914a 0x25923fccbc515ea))) (q (q (w 0x13dc60b47fd975e 0x1efc6d887b6900f 0x332c3db482180ea 0x39fc69888b8908b) (w 0x1f1442285a890b7 0x1efc3d887b70f5a 0x1f1628387fc8b53 0x15e00280570895)) (q (w 0x8961128207076d 0x112e3ef804b0f8d 0x2bbc11289a5141e 0x2334112c99f05fe) (w 0x38cc30a831d19ae 0x38cc11282fc8f8f 0x152c53b816a844b 0x23440f9899f03f2)))) (q (q (q (w 0x8942a8854f0c9a 0x19343fa416b9c66 0x15440fb854f14ee 0x5ac18c83130a96) (w 0xc4c13888e0844b 0x12c40142718632 0x192618c83130c92 0x17940b480ad185d)) (q (w 0x8941a18313068a 0x2a3a056c16b1c66 0x14040e683070082 0x19443028e8916f6) (w 0x94c12b864d1afa 0xd142f281690636 0x19241a183190626 0x5ac719822504e2))) (q (q (w 0x9c439980ad0f8e 0x2b6719816b044a 0x5ae3268607106d 0x11a112ccf3076d) (w 0x1dc2138c6571736 0x1c32324c225060a 0x19240bd8c690d52 0x89418d827119ca)) (q (w 0x194426e816b0c1a 0x2b44b786670c9a 0xd5464e8da282d7 0xa6c14c831b020a) (w 0x195c62083b704f2 0xbf41608e9a820b 0x26cc4648836844b 0x169c33381050626))))) (q (q (q (q (w 0x4160b580ad0a9e 0x5ac082828d17d9 0x2b424a41058cae 0x1ccc4af8105820a) (w 0x1514627416b815a 0x7d4321821505ee 0xa345a442f783ee 0x33cc17b86328637)) (q (w 0x3b64056831b020a 0x2b476c42f7815a 0x348408286328637 0xbfc70a82e50582) (w 0x1256189831b015a 0xc6c056810512c1 0x18ce0568960820b 0x182c23e810b0261))) (q (q (w 0xc4c08286331282 0x4161898367092a 0xc744668675076d 0x19d447343b78c2a) (w 0xbdc13083b702d6 0x33d2082c1050636 0xc6a065c2290196 0x5ae08287330096)) (q (w 0x1ccc3a185bd1cc1 0x36aa17bc07500ca 0x11ca18dc22b13d6 0x125624e83b7818e) (w 0x222c0628b63146d 0x35ac0828658818b 0x11fc60c46338b7e 0x19263008aea88ff)))) (q (q (q (w 0x146a333c1c316f9 0xa7c5a4451b870a 0x33cc2618dae8ceb 0xf3456a470d863a) (w 0xb04708814519ae 0x18c4858dec828b 0x14dc52e896a8ee3 0x16dc20f8aff12ca)) (q (w 0x28c6b3870c883f 0x18ce49a80ad0c66 0x21ec4388d591175 0x28c025831d1692) (w 0x18cc3998935015a 0x35643ad82be8c67 0xafe18e8b49147e 0x99c319863d0e65))) (q (q (w 0x2b4051831d13b2 0x27641334633926a 0x24d40518267863a 0x28a31ec6330b86) (w 0x335a319c6330b86 0x38cc49a470d9c66 0x1d6c4cf8d408eb7 0x24d4319831d0c7a)) (q (w 0x17442db8c248c67 0x14a4056463d8c66 0xc74346863d0cb2 0x18cc69e870d16fa) (w 0x26cc54e4529926a 0x35e42948abb1ac2 0xc744ec870d1a7a 0x28c294c633126a))))))) (q (q (q (q (q (q (w 0xbfc50784ea8c7b 0x21646d78d5d0626 0x24d4056850710fe 0x24d432e80ac8627) (w 0x274456644eb8c7a 0x18b632b82a70c5a 0x14ac55a82570bb9 0x18b418986b70542)) (q (w 0xb243198657015a 0x14a4051893509d6 0x19642db8ebc8627 0xa40138a6c89d7) (w 0x14ae6ad89a08a53 0x77c0f183771529 0x18ce55a8a0f0c5b 0x2a438885690ed1))) (q (q (w 0x1c507830314f2 0x23d432c463d8592 0xc1a32ec2c90606 0x24cc629865109fe) (w 0xf5c311833d0c26 0x2ad457e85c111d2 0x196431e85290432 0x1544181822b14f2)) (q (w 0xb2417f85f505d2 0xf5c0d381dc87af 0x196431e84eb0626 0x197454a83770606) (w 0x9b455a41dd8592 0x1964164830303ba 0x9b62dd864483bb 0x196416487110ba5)))) (q (q (q (w 0x7740d3863301de 0x18f4164826c87af 0x23fc32d426d81de 0x1dbc43b8281030e) (w 0x9b444288430f62 0x3a418283d70e66 0x18cc6bb80dd01de 0x77453c81a70246)) (q (w 0x77618984eb0cb2 0x2d62136c9071259 0x126c30b43d783ea 0x174e603892c89d7) (w 0x1374309c49b0a31 0x191671982fc8c7b 0x196e080814706b9 0x83610683210c89))) (q (q (w 0x193a32ec5b71561 0x78c65e8e530d06 0xba453b8c7b0a8a 0xbfa346ce9b034e) (w 0x350434687018e02 0x1a360fa8e9b156a 0x1da644a894308e1 0x1ef40c386e1081d)) (q (w 0x1dec07188951286 0x213c53680d311be 0xc641038321063e 0x230c12187011b4a) (w 0x2ad40d3868d10d6 0x34e74d8a790246 0x3a6c19e8ad11ca5 0x179435388b68633))))) (q (q (q (q (w 0x18cc06e83190096 0x21ac4618a0f01c6 0x3a6c55a81a714f2 0xc6603a831281c7) (w 0x236c03a84231105 0x108c46d431f84ca 0x1b0c03a892d1106 0x18c3ab831f0d46)) (q (w 0x394c2168ca4863f 0x1dec3ce8757022a 0x2ec40c381810316 0x21ac461831f02f6) (w 0x8fc18c884f060a 0x29b40fe81a7106a 0x7bc55a825701c6 0x1a3406987331a82))) (q (q (w 0x28c19e41159d36 0x15144328c530a1a 0x394c3168ad10432 0x29b408a87bd027a) (w 0x69c53c868d01c6 0x350412b81ef0e66 0x34e74d8ab501a6 0x34c6bb863305fd)) (q (w 0x18ca069ce9b034e 0x35dc17f80e3834e 0x1c3c37e41159d36 0x16c218fc7b5108e) (w 0x271432985d519a2 0x9242a286830a82 0x7d43038b2b062e 0x14a4002811503e2)))) (q (q (q (w 0x14ac1cc43219d36 0x2192134c2690462 0xbec12482690a82 0x3a6c0038005022a) (w 0x231c0778e530642 0x17946c18650881f 0x103c0fb825714a2 0x3740038005022a)) (q (w 0x3bc729832101d2 0x153c57e40dd918e 0x3741068ad101d3 0x231c74d8e530642) (w 0x37674d8a7901de 0x38a077c52b1b55 0xcf206ece9b01ba 0xcf2071cb33136a))) (q (q (w 0x2b440ee8ebd0fae 0x92412b807503ea 0x2ad402787b50e66 0x454536822b1ca6) (w 0x18ec74d80dd14f2 0x1514595420d81a6 0x8ac121821501de 0x45474d80dd14da)) (q (w 0x2ad410683219ca6 0xc8439983191d36 0x34c31d87b5156a 0x28c07140d39d36) (w 0x21944da8c530a1a 0x4fc09e8ab5089e 0x29e41158e5301a6 0x3a6c08a80dd14da)))))) (q (q (q (q (q (w 0x5fc3a340d3926a 0x376038878d0f5a 0x2fa2071c0e518c1 0x38c5718bb90c76) (w 0x1bfa072c9350a26 0x2d5c6a08be11cda 0x201c02e8657134a 0x1d5c21381c708d2)) (q (w 0x62c30386050ef6 0x19443de864f030e 0x5ec74d8ae309f6 0x45643588c3126a) (w 0x1dec3ab850908d1 0x6040c981970f7a 0x21ac42781150f3a 0x45607286b51186))) (q (q (w 0x65c3e084690e9d 0x1c3c3ca85090326 0x71e42388a310be 0x109c6a082950d25) (w 0x95c57e87c10e9e 0x62c303860512c6 0x193c1a28343030e 0x2b8c27d86510f6a)) (q (w 0x217c4518847038e 0x39435a81150c76 0x24d419f817b1d36 0x179414d8c9a81cb) (w 0x25bc1a2804f106a 0x5ec072834306d2 0x17ca072ce53126a 0x106c36a41158c02)))) (q (q (q (w 0x8362dc86b2838f 0x273a18cc2711a55 0x16f45e843218a12 0xe3e2a5838e881f) (w 0x15a20dc3851645 0x141c20f405783de 0xfde1fb8abe883f 0x7fa227c96f1949)) (q (w 0x7ec5fa41ff92ee 0xf7e2df83de83f7 0x343a28fc5090a3d 0x151c293452b8a0a) (w 0x15860fa85608a4f 0x1dc207bc3cb01ed 0x62404b45d582c6 0x105e2db8416812f))) (q (q (w 0x100201dc3870075 0x17e434b4401827e 0x18ce1c3873e8bf3 0x1242329c5bb1659) (w 0x3f43c944918a12 0x196e0c9865a81fb 0xb7a2cec59d0e15 0x11fc70042df894e)) (q (w 0xff40bb85bb004e 0x10841fc850f036a 0x11fe013847e8d1b 0x2d4a20dc3890835) (w 0xe0420b4317862e 0xee217803a882f 0x12421c5c38b0c65 0x1ca430d442f8362))))) (q (q (q (q (w 0xc94004449188e2 0x17f42fb46338656 0x1da43bd843b14a6 0x1a4e46f846d1d36) (w 0x19622cdc3850b35 0x219234bc9b51bc6 0x8cc07746a78e22 0xe4c2fb802b0c0e)) (q (w 0x1ace58284950876 0xa7470e8c750e8d 0x19c426e840b0536 0x1bc468885190a3a) (w 0x1acc37489850d96 0x9dc13a824304f2 0x15140f1849d042e 0x5b443286b51d7a))) (q (q (w 0x34c284850f1d5a 0x1f0409f8e5301ca 0x11b41a2813d0d4e 0x23418846b39d36) (w 0x40417882d908b2 0x1284063830f1402 0x1c9437486bd0cfa 0x8d4077408d930a)) (q (w 0x85c2ba860704ea 0x3a6c37f88d30bee 0x181c3f942d99ca6 0x15d42fb8541046a) (w 0x22944d582170aee 0xe5c16c863b1146 0xe4c21d8a0b1d7a 0x1284046847308e2)))) (q (q (q (w 0x178c12186970fc2 0xcfc729864101ca 0x11b409e86a7027e 0x34c75680c71d36) (w 0xc4631d86fe85b3 0x1f0435982d90685 0x6d404342d9868a 0x1d5c01686b5084a)) (q (w 0x281c0818a7f0ce2 0x19f44aa860515da 0x1cbc39685f70d96 0x1a4c21d84d11d82) (w 0xc3c046876906ca 0x2b443f0833b0942 0x20d4124825504ae 0x18ec461886b0686))) (q (q (w 0x19040728e9b0bc6 0x1ccc19f846d1ca6 0x34c75680c705b2 0x202043c13f0f82) (w 0x1d3c016889f084a 0x40c32d8a7f0ce2 0x19f44aa8aed140e 0x186c397872d0d96)) (q (w 0x10ec2fb85fd0c0a 0x2341b284711d82 0x1f8419d84a1061e 0x92412a825715a2) (w 0x39474d85e3106a 0xb64399833f0c82 0x1f040698ead018e 0x2b8c3ca88a3027e)))))))) (q (q (q (q (q (q (w 0xd0c043885f1ca6 0xc444d5402d868a 0x5643274087827a 0x2de42fe82558bee) (w 0x3a6c31d879d09c2 0x3ab41868e5301ca 0x3a6a16cc7e101a6 0x379a12ace5304aa)) (q (w 0xd3c27484ed0822 0x2de44888dab06a2 0x9542fe86071532 0x217445087950e9e) (w 0xc3416c88a30fb2 0x6bc35a8ec10936 0x5e4043893118da 0x2b8c23680e51552))) (q (q (w 0x1f840698ead005a 0x394c12182470d2e 0x35c18844119d36 0x91c20880d1182a) (w 0x9a46444411805a 0x952134c24301de 0x2b8c0b482690c0e 0x85c1a185411ca6)) (q (w 0x3a6c00388650a8a 0xd0c208802d068a 0x21c1a2425588da 0x9561a1824704aa) (w 0x1d3c13f83cf140d 0x11b4072849b05b2 0x1ccc0698ead15c6 0xd1409f808717c6)))) (q (q (q (w 0x1f840168255081a 0x2a8c4d4842e84d3 0x9a435a88070ca2 0x7bc069835913ca) (w 0x21c5f1800b1a82 0x9542068345027e 0x394c74d8ad1005a 0x9a441d8ec084d3)) (q (w 0x3a6c4d18d4104ae 0xb611f8255005a 0x1aac0168255167d 0xb649a834304aa) (w 0x80c12ac57b13f1 0x1744324836884d3 0xa6c3cd42d99d36 0x94c2f28d410c0e))) (q (q (w 0x24d41a1896f06d2 0x2de21e7ce531d36 0x1f8435a84118936 0x116626e8525085f) (w 0x350419d81c9085d 0xd9418284591a0e 0x17f41e780e501a6 0x171426e85450c02)) (q (w 0xf3e7298e9b08da 0x94c41a8de31a65 0x35041158610885f 0x194412b80e91b3e) (w 0x15142178365079e 0xd0c1a2804f12de 0x3a6c23685c50c0e 0x18141a2868b1ca6))))) (q (q (q (q (w 0x3a6c729846d0b8a 0x49432743cf926a 0x496300858d0722 0x11b432781590689) (w 0x3a6c72989350c02 0x252c3f044598fc2 0x11667298e9b08b2 0x1cca276c0330055)) (q (w 0x1c5c4884541983e 0x15541b646118812 0xdb404c847486db 0x11400f81d886db) (w 0x2b1c6e48add069e 0x1b2c49486bd06ba 0xaf4000836c803f 0x1b3439086ad08a6))) (q (q (w 0xd440f386690cc2 0xd741b0822305ae 0x19ac3618dc915ba 0xc3406786890d0a) (w 0xdb6111849083b3 0xd741b0849f06a2 0x1ba439786c303b2 0x7c733882d0d0a)) (q (w 0x33c186812b0fde 0x944111835688a7 0xd74128c36105ae 0x20b456386850d86) (w 0xb5e48080cf1cce 0x39474d85e308a6 0x24d419f8e530c82 0x3b040698ead061a)))) (q (q (q (w 0xb46608459079e 0x18ec43488c10fca 0x190407282d686af 0xc3449a833f1ca6) (w 0x330422c83cf1d82 0x114e0698ead005a 0x155631d88c10fca 0x138c1ea843f09b5)) (q (w 0x12443578497057a 0xd44111869503ce 0x1b0c1ae8361069e 0x1a1437486eb0e5e) (w 0x1fbc00f8e67105a 0x21a41ab85550256 0x178c31d87e51182 0x24d419f80e51d36))) (q (q (w 0x11641e78ec1061a 0x3ab40168cc1019e 0x1d410241e781a6 0x404c8475072e) (w 0x1a44357869d057a 0x1b0c1b082230d2a 0x2b1c1a783510d0a 0x33c18f8e67105a)) (q (w 0x1ba40a188a10fb2 0x266186885d003e 0xd5e09183451269 0x39474d85e30132) (w 0x34c7568935067e 0x330422c83cf1d82 0x39416b81e7005a 0x24d419f8e530c82)))))) (q (q (q (q (q (w 0x11641e78ec1061a 0x34c756802d1982 0x2660f388a10fb2 0x79c45087d908a5) (w 0x127c1b6836085af 0xd4434281d90d86 0xc7c733882d158e 0x7c374872f06ae)) (q (w 0x228404c82d70286 0x33c0f387d910ba 0x3ab4760830d1982 0xf3c49a833f08b2) (w 0x3a6c2f180d3005a 0xb6729864101ca 0x24b435a8cd50e65 0xdec22a85270a32))) (q (q (w 0x1c842a285ff0aa6 0x89c2fe86690bea 0x1bc4392861d0c36 0x19b472986410bc6) (w 0x3941b08e9b005a 0x24d422387d08133 0x8142a985450bf6 0x198c34e82ef04c6)) (q (w 0xb433685e30d22 0x251447341d99d36 0x2cac31d8a8d126a 0x154c2bf854506e2) (w 0x88474d8e530bc6 0x27b45d680ee83cf 0x394c49a80470686 0x16f474d802d0cda)))) (q (q (q (w 0x1a640f38875124a 0x24fc39982bd0d5e 0x884111828704fa 0x2fc06480cd03b2) (w 0x1a144b9870302ca 0xd3c1a882790132 0x3942f1835d06c2 0x3a6c016866d1346)) (q (w 0x8b204cc1630286 0x14644c184e110ba 0x1ccc637899d0d6a 0x249475e806b00ea) (w 0x17f42fa82130a8a 0x186c05f80c9019a 0x1a14481895502ca 0x26436186c50d92))) (q (q (w 0xb433689a301ca 0x18ec450406b9d36 0x1574756806b1182 0x4102406b81a6) (w 0x149c331869d125a 0x89c1a783510d22 0xd741b08547077a 0x19ac361861905e2)) (q (w 0x20b434486851206 0x74408f400182ca 0x9dc35082950466 0xc2b580e704ea) (w 0x12343e086570a0a 0x405f80c30916 0x15142a98ae91d7a 0x17dc2fd85fd0c0e))))) (q (w 0x268c72980e50bc6 0xd6474d802d0cda 0x34c75681630286 0x1ac2498935067e) (w 0x3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4259746759993240756699174545891354),(1,123160269013145),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,107212048482320),(12,239478555724302879372056982676053456799775627191435274),(14,562165413741641321675455296180960576946210),(15,589388002770738417019819339684221330645021),(22,1458263),(23,9740205157030922625030),(29,596752388456989396940082192529),(33,495235863741076723981301710983),(35,133605495595214),(36,123323051700608133906350132),(37,106115153797167),(38,1121530463137374361),(40,1139531663682134154),(41,73450139590326567721721994),(43,6494033124652429222027),(47,37222846517228018622968136861435986064),(48,918831641232777354),(54,564558995484822840029362749585),(56,711654512695713825),(57,5030631862445970944682165109637176),(60,14362001441),(61,1071953479679926318),(65,932341891634372743),(67,842260551895695494),(68,96722847007572817363796000),(69,708186330525489717430808944659),(70,6957173539756478022558477596229657),(72,195),(73,2515266406971510306941989988876316),(74,72846193360510994301034649),(75,436899197472727065),(77,534854176828936409132123234440),(78,134700644655253),(81,136354341593271),(84,133605830647955),(86,1008928925031030967),(87,9150593953745940783137),(90,15200626059232449781792),(92,710614156725252678529719926816),(96,995394484165582994),(98,41874860429874650600060139498706960416),(101,42041886280970012701146392644845707433),(105,1499314),(106,7932973744041330139274),(109,4665330579186002438049520207462432),(110,864778000343892001),(113,105563586043937),(114,1458209),(115,564568062428492469396113580063),(116,130304208887976),(121,614086269754220192650973413528),(122,963870386419859607),(123,517519691585273118271856623762),(124,1026919683100868776),(126,614047579331280521680648347670),(127,8264961087019841667105),(130,1008928925030998191),(132,5030592243830799285141530316308630),(136,9335174031210079502548),(138,1139547611231699154),(139,4624936620792319960538468557439124),(146,626472924476840515309997293762),(147,76473708774696118665003160),(148,284752505349182113926925770781),(150,711654509138894875),(151,113260301598737),(152,76473745668175471400386712),(153,9187577554025263595719),(154,1071962826737049773),(156,8965991420966634496134),(162,75264598469620856327168181),(164,1135039612752101545),(170,75264192533143952200892568),(171,1004408831453962393),(172,121510397894811),(173,8117382631936224346265),(174,13208332681419566997542),(181,123160269168823),(185,549700389471175569932198920246),(211,133603213631627),(212,1026926830463213725),(213,123707608785053),(227,127008694198473),(233,58035080944080237218766879),(238,1094496767792570446),(239,873792345753075846),(240,873796743799586950),(241,124804368777350),(242,8412557571358463352971),(244,873791246241448070),(245,873793445264703622),(246,873797843311214726),(253,8781677098768579002536),(255,75264524574537829064302766),(256,614090802155988457352766619792),(262,1094507216642728117),(265,16376553667),(269,819750800968704134),(270,599232499111769452597506064552),(271,71939572589095693147496582),(274,101167352160422),(285,76473745663681218024734920),(288,1094498968627798197),(292,95669055742090),(293,102266259726474),(294,1139531664554606766),(295,626472924476817982466171535513),(296,3568288028435560943105494810770015762778423324),(298,36574175471421784959795225),(306,11142342363015744405542),(307,1121502422638190767),(308,36574175471421784959868953),(310,299616552525263421529146122272),(312,133605629862103),(321,8855473062466562695215),(322,8892357570357997478059),(325,1932092624492609558),(342,594274090083935937877033230476),(344,1080969475564880016),(345,8117346603139205382289),(348,12550856858),(349,60147306544628731920924694),(351,623997044287575758625586995374),(355,963870386419859479),(357,73449032767664997121982584),(359,13087752374),(360,9335174031211086225629),(361,1089994268079480879),(362,86445058993852977741291542),(364,139104932602016),(365,71939498982288675326001359),(367,164715609380834053906844411840907626881046),(379,69822365984778647450861599),(387,86871888846983),(388,68915671611059932532818076),(392,80273610948699),(393,12953509966),(395,76473745650164369345388712),(396,1099011914909606109),(397,68915671633577930871070874),(400,1013428676904345745),(406,1121515067424448672),(411,1116998273120780440),(413,1116994424628682904),(422,11806208973589243494429),(425,35893496777464856511355678580425244806),(426,810742502202146832),(429,55617266144289887205113992),(431,139101979648157),(437,869290946692645017),(439,702640708787593232),(442,5132038959006451269743929735119055),(446,8707705472689995358348),(449,76472970819346635487961241),(453,72543740504141109051113629),(454,1121515066753458342),(455,16309330134),(458,107212988088367),(460,71939498824642894675435686),(463,936862535504175239),(466,1040450275608486038),(470,1035945575865450695),(471,119310837670039),(472,1035941177416278150),(473,1035945575462789254),(474,1090001967211135142),(475,12617969311017995788313),(480,8855513639399537778800),(482,7416487435122425118868),(483,8855446081008154804368),(484,4888650041949021116283637539930272),(491,1089973926376087722),(492,13691871370),(493,72544146395566073649102998),(495,999912930018713738),(496,995409880751325339),(500,8302034744997255028884),(502,58337386136415646721384502),(505,626431815611835206380871352352),(507,69521425955105635693084872),(508,114363102478534),(509,70124486651089690659840030),(512,71939498824640145560690827),(514,76473745411448850015985837),(515,8154397715624180719752),(518,122607224742041),(519,1044962122311000233),(520,36574286124867380379582496),(522,68917073730263064254103705),(523,626472622171585122908306514120),(524,7158165463545855164550),(525,999917328266371207),(526,76473450493222303252594718),(527,9335137992516180656288),(529,1085497266461343889),(530,8892357587952331268290),(531,8412728724089973784721),(535,68917147409137023103361162),(540,1080992019110371496),(542,927843788423290911),(544,711654513232846881),(545,8412683685342639022215),(546,1139544310817661106),(548,117661972979858),(549,67706967165886084789911686),(550,911230263720727431077590990865),(551,1139540462124204226),(557,9150548933144977547322),(562,8302034749395301539980),(564,76472970819354881825120401),(572,8486331036855090684078),(575,126458401448087),(586,12618009843414642122777),(588,6493974576207536152712),(593,4564091871487704361947860422541448),(594,11843318655411645177888),(597,9187505488733838868674),(598,8412692696941886718105),(599,76472970819354333613318338),(603,3481903),(605,9187505493132019597506),(606,1040445325121503367),(607,9150620954450769600583),(609,139104932987061),(611,1026923531458674856),(619,113262785069087),(623,136905372786883),(626,138553498763357),(627,9335137991416534663313),(629,113643491678320666228826199),(630,7305671852795742044295),(631,1008893188151312417),(632,1085473625417711761),(634,564568668182777957857818312857),(636,1139540460647653546),(641,1116998272919207993),(650,72846193157825370428661928),(651,1008911880251703329),(653,936862535437041802),(655,68917073743775511530954897),(660,1094484123408851079),(661,68917073721255315042222240),(662,9335065933273478963345),(669,74962256293718163119792294),(670,8265136759850902552728),(671,15906513073),(672,95668115996751),(673,4888650045273050160979254972964896),(674,1884387),(678,1094501718413795543),(683,122060287795286),(684,12483493912),(686,59),(688,102816753819822),(694,41210611520316187947307356373102362654),(704,76473561128675490865414338),(705,1139513522142937256),(706,864776900026572833),(708,10552375365456609140758),(712,16174932127),(713,2398324453952576544793),(714,8486322008206566809616),(716,1080950781652107311),(717,1117024664621465805),(718,8486511197881273352294),(719,74962293209714411527602344),(720,1117024664621220008),(721,2398346975798534291481),(724,5111761499046524751122254050623518),(728,131957301805228),(729,138554371571884),(737,15101321294),(738,9335151513211137122482),(739,13577312604388730871887),(740,138553498271835),(742,111225640025575111036100625),(744,139104932995265),(745,279794095989347741577211330592),(746,74961296707196870690463775),(747,113810192195734),(748,9335146993666779160754),(754,1026926829993549984),(755,1819518576525467666),(756,20106906128769766346185588702034739225),(764,8966135554849025515698),(774,1117027414004564148),(775,1085497266528452713),(776,5131994359915333628980348752166944),(777,12987052816778924843040),(779,13872496542763753201752),(786,1139544310750339253),(790,73449143448125039587704966),(793,8412584594056007590023),(794,1117005966950203439),(796,133053390389264),(798,12987503189936136970272),(801,8412719706443412267174),(802,102816686727334),(803,113643491624268673533354039),(809,5030631862747612108302154076405898),(810,9335151511562608091308),(814,596756015898580572025390678210),(815,14499438098204019736582),(818,14942159963120948469778),(819,1121520015226888349),(821,3449143),(822,1753174),(823,3514655),(824,1966192),(825,1860017436120989718),(826,1121502422369673361),(828,3449113),(829,3514649),(831,1396214294466838550),(832,67404735729001775754248208),(833,9003105604190109917365),(834,3383583),(835,1008911880251736097),(838,1013423729169129617),(839,58035339139943329654644769),(845,1004405532986228875),(847,11843201539279130247199),(848,1026919682966642856),(849,3383599),(850,16624574910307145563291670),(852,106114617548960),(856,1040428282691272873),(858,1835104),(859,132504104575136),(862,3547447),(863,7600927850414539522095),(864,711649014735487006),(867,931005871429744064899861381174),(869,3547457),(871,12986944724889504055321),(872,8781686107067345354886),(873,9298276039463033012434),(875,1139544312495120556),(876,837748700830187551),(877,139104597442731),(878,3481935),(879,9335169527061635604652),(881,65289410557456870878118033),(883,3514711),(886,299610809352780439751368302624),(887,58035339135439730027274273),(891,3023201),(892,864778000075071521),(895,80273610948714),(897,3383655),(898,7084387477404552478753),(899,3481959),(900,1008919576833032288),(902,1121502422638190758),(903,864778000343449633),(904,16040878255),(906,36574286196933771584536624),(907,16980344949),(908,102815747006621),(910,1013430876330262673),(911,76473708761184222754242733),(913,9150269686871960772624),(915,3088737),(920,824256049930616982),(921,1425454),(922,102266997989527),(923,26599578080272879938953242),(930,7600927848765540532382),(932,9335065933272942092441),(937,36572404367797585294180384),(940,7121285480150742540412),(941,1499315),(944,864778000343957537),(946,8265069192108837552161),(955,8855473044873370263623),(959,1080969473349263407),(961,16912678936),(963,15237447501882203758617),(975,1080949679992332315),(976,13824811039),(978,8191196629278802469009),(979,1080977170870698031),(992,1245208),(994,76473745596118426648592544),(996,819735405792378934),(997,6789212565475876470904),(999,58034269170230913495998497),(1000,842270997457633426),(1002,927821796849270862),(1005,80273610948698),(1007,1008886590141939808),(1008,2031736),(1011,130853293596718),(1013,11437274089914821189654),(1014,927847637990088751),(1016,42041866001038708603197611320584765634),(1017,8966144558197707735208),(1020,616563056637872153013479776401),(1021,1139534415682609309),(1024,9187519004481060266153),(1026,133605831188693),(1027,139103322087597),(1032,8892258491165993844880),(1040,4868332949770407964030278752919584),(1043,8486367051903113371681),(1046,16926990787607296603275286),(1050,97318457401482),(1052,8855306450726129352848),(1054,102816619552907),(1055,1008893187614048335),(1066,9298023790048297885727),(1069,1080987069696835665),(1074,1094498968627724434),(1079,8486430102296889712670),(1082,1884262),(1099,8855504605810728960144),(1100,8855148803289835233310),(1102,16913186902),(1111,67405547493827958780666004),(1113,1089970077414260850),(1123,12550856874),(1124,139104530333877),(1126,15369437304),(1130,8855473083357954695207),(1132,9298194954321929101383),(1134,8486466127797655748697),(1136,8412557569709867106472),(1138,1080963428250927248),(1139,98967590600794),(1142,100949475365906288218857546),(1143,1026942225639678146),(1144,1071978770998051017),(1145,1035907085977903135),(1150,1950155949793017888),(1152,12550815771),(1153,3449209),(1158,102816619511962),(1160,36574286124865180886564896),(1161,12483428368),(1163,3088695),(1165,7600927841617708294191),(1166,8855473062466563088465),(1167,8855148803293056737310),(1168,14966972446),(1169,614090803816416130059610947782),(1171,36574286124867380446887992),(1172,3547423),(1173,11142297321521979711530),(1174,11806425149669892284448),(1175,1080949679992873053),(1176,999887088878035079),(1178,186),(1179,1008911880251637793),(1180,106393368057717874364260432),(1181,8965991420966902775942),(1182,1040455219585089583),(1183,11437526296992653131814),(1186,132503701938349),(1187,837771247731761298),(1188,139104596893867),(1189,1139547611231568050),(1190,9334921798841869369497),(1192,118210453299353),(1194,3514721),(1196,106114483216529),(1198,29319845686869884500394006),(1200,2064570),(1201,707150362641645626),(1202,76472970819351584162988192),(1203,1040449725382910154),(1204,76472970819346635487969433),(1205,9335079445721964413122),(1206,1139531664957218976),(1207,2072805),(1208,8412728724089973891266),(1209,3383607),(1210,1445722008624758840),(1213,1544765462205054998),(1215,16980418780),(1216,26599578134303431016529942),(1218,3383639),(1219,3088727),(1220,1697905443869343766),(1221,1292563883072307222),(1222,1040432131183337622),(1223,29319845722928921377816598),(1224,9150593972441799458873),(1225,999901932352168075),(1226,7121285487298574753916),(1227,8781492453933172777133),(1229,1139547611231617208),(1230,15973753047),(1231,869297544769192109),(1233,16309330098),(1235,842273747377537163),(1236,121508115734677),(1237,842260551895662682),(1238,5111783787408652625982233968566452),(1239,113810125045910),(1240,455612715245090992391564951686),(1242,1139547611231699122),(1243,15503990991),(1244,127005875372207),(1245,2821381867769930554387618573936466677091287190),(1246,1139547611231748312),(1247,1117005966950203423),(1251,130857387450534),(1252,13208413754460270542886),(1253,116560246309013),(1254,1008892084880662555),(1259,1040437629077020841),(1262,1085498366644265136),(1263,3481969),(1267,1035927975893524519),(1268,8929093428670369226921),(1269,102816753819802),(1270,1071959527463968941),(1273,13872496542762679066649),(1274,455616342022563348727372857480),(1275,37222765357868766613652257921465188488),(1276,4464580488031405129753),(1278,999886538987937931),(1279,8892357580805304344770),(1280,13872496542762075086873),(1281,108202661326189092844003375),(1282,596759038729692485308101558416),(1285,932353986262196362),(1286,279794095952431733781381193750),(1287,12550594707),(1288,1008885487811026975),(1289,1008893187614048303),(1290,931037304349329544275680493600),(1291,1071987015187538090),(1293,16979501165),(1294,534854176644378894203255701640),(1295,1071952929924366481),(1296,7158178958401818673286),(1297,1085497268072218825),(1299,1080977166776803345),(1300,76473745596115677668245698),(1301,1657454966879428688),(1302,1080959577744744497),(1303,106114617442449),(1304,8892344075503443116185),(1307,13577366650333239574576),(1308,132504104665261),(1312,927847086018789423),(1313,127008828539079),(1314,9039931536143424225474),(1315,8412728726839155589314),(1316,113811198918822),(1317,16175055055),(1318,123705729695889),(1321,13872496542762007986201),(1322,8781650092566124912779),(1327,8264843959342521901081),(1328,1085497268139065425),(1329,139102986346675),(1331,1135039612752437449),(1332,9150454355355659141272),(1333,6899884010621700358202),(1334,1094477526070509718),(1335,7121168378310670540831),(1336,1013431976714641568),(1337,1013416029835616303),(1338,12987016787981636993041),(1340,133603213631642),(1341,122607359090854),(1345,136905573990569),(1347,19647110851799450076315670),(1348,819750799357165599),(1349,8929264569304701395113),(1354,1094498968359362743),(1355,1099011914909532372),(1358,102816619602094),(1359,29319698144468883111936022),(1361,8412728726838417309849),(1362,1040449725517127830),(1363,69520872422160890921574534),(1365,999901932352168093),(1367,1396214294534086678),(1369,1035925232752582790),(1370,133603213631658),(1371,783713206245384238),(1372,999917878962176135),(1374,9335169496821240537242),(1376,999917328870719577),(1377,111225344855148633803726895),(1380,10588976081698453446681),(1383,1026919682631073959),(1384,139104933011692),(1387,702640713217318928),(1388,1094498968694833299),(1390,11437373169657520209951),(1391,999899733328912537),(1392,614076899472173896322188918918),(1393,102816283877533),(1395,76473561164708137047490754),(1396,1040450275608510671),(1397,139104597442737),(1400,15973605535),(1402,1013431975707648145),(1403,16175128798),(1407,132507124932816),(1408,26599578134303431016529945),(1411,15201256648396795215928),(1414,1080990369305968814),(1416,972895731106177177),(1417,9335079443521531822237),(1419,11806353092076122865689),(1420,8818512056613516525702),(1421,1085494518957662409),(1422,132504104468625),(1423,9187550532427432255689),(1424,1085498367919333552),(1427,1139544311555875029),(1428,8191327264457341984921),(1431,76473524235189542268297410),(1432,1950157048700657686),(1433,1139544311555645621),(1434,139104530211029),(1436,123616354638624696635285538),(1437,12618036865563303231567),(1438,97318457401499),(1440,1094477526137757862),(1441,2515308503280075497716417898545186),(1442,1040450275608092807),(1444,136902151168176),(1445,71939646596776408078729384),(1446,9187505488733100589209),(1447,60755865109067949080404113),(1452,1089973926376145066),(1455,626466576952150699860255367362),(1458,10551785325185745502233),(1460,6494033124652764766344),(1461,139104597450925),(1462,702645114417717281),(1464,76473745663680668939780273),(1465,9187564044322335940742),(1466,34156139337730741036646417),(1469,123160135016604),(1470,136902151168160),(1473,123705729687687),(1474,1950160347168391206),(1476,9187564043225576104141),(1477,534854175943384603354314457224),(1478,1117015867454570701),(1479,106114684543133),(1480,1094477525197996179),(1481,12987052816778589241376),(1482,869295344739156113),(1483,106115154485408),(1484,8744783628215627874498),(1485,15973671119),(1487,8781578017377149501584),(1488,10588976097642378879001),(1489,34155991763780352531103776),(1492,1139547609419415733),(1494,139104530170037),(1501,6715331001493094449206),(1502,1116992773347090489),(1503,819750794995089425),(1505,819741998902067247),(1507,10603847727),(1508,819754099772031030),(1509,133605831155925),(1510,927841588460568607),(1513,133603213615274),(1514,1008885488482263073),(1515,106115020071065),(1516,106114483224721),(1517,12483739702),(1518,133603213394067),(1521,999886538719502471),(1522,12550750355),(1523,869296444452053046),(1524,1008911880251326497),(1527,9335169526511208620205),(1528,7158178969947227742342),(1531,71939609680754869359984774),(1532,8191075032089131925643),(1533,1040450824827379878),(1534,1040455773166624934),(1535,1896045683048497174),(1536,1008911879848673313),(1537,1139544861177446556),(1540,878307482668359705),(1541,67706967066798643294625839),(1543,963870386017198219),(1544,13873054991866326212696),(1545,8486511180284925698087),(1551,86871082917935),(1552,113260302041135),(1553,62871743471239490652143663),(1554,16913121358),(1555,16913399920),(1556,1008893184392683567),(1557,12617969311018801094687),(1558,132506252402863),(1559,16913268832),(1560,16912924726),(1561,16913006656),(1562,113261375897744),(1563,7305658338148569120903),(1564,927847086958313519),(1565,1008911880251195425),(1566,8412584591307564245127),(1567,564559297937638673671957897362),(1572,810742502202261534),(1574,824256600088977543),(1578,7084391984856363483200),(1579,1116998273120755879),(1580,648567828726947869),(1581,1071958427885191337),(1582,121510397894802),(1585,1139544862183743626),(1587,102816082665626),(1589,8264857502583775559738),(1590,123705729687702),(1592,1116976276981891161),(1593,229),(1595,1139532215182966941),(1596,10551947467966604615705),(1598,16175194158),(1599,819734302320672815),(1600,113259362074671),(1602,8966144543353965183130),(1603,16175194339),(1605,139104597442732),(1606,1139542659536691372),(1607,1071953480082858119),(1608,1071983716652630151),(1609,7195099482442733838508),(1610,9298172445125053251740),(1612,131957301805227),(1615,73449401720558669792493702),(1617,1071953480082710663),(1619,16912728094),(1620,9187577558973266985127),(1624,1013431425616298014),(1625,13577348635934797389872),(1627,118208171548817),(1629,12483543070),(1632,1294366),(1633,1085498363825430663),(1636,8892357580805304238225),(1638,102265185329182),(1639,1071983720075223209),(1641,1085495067438227601),(1643,1121502422369714342),(1645,1022419931696963718),(1646,9150548930945954291766),(1647,1117024664621293736),(1648,74959009283906837427200087),(1649,1121523314097250473),(1650,1117015867252736089),(1651,7896134288640320413774),(1652,1040455773166362759),(1653,869295345141883040),(1656,133606099534002),(1657,106115221545133),(1659,8412557569709195894923),(1660,65289927187896921448718471),(1661,614076596982460083579682824349),(1662,1085491219281461295),(1663,130857521504425),(1664,1071978770998042762),(1665,255044967790932805512935505942),(1666,8781672595169018765484),(1667,15503966383),(1668,716156463526002742),(1670,7121262966551994310710),(1672,12987016787981637378080),(1673,9150454355355390812312),(1674,1008925627905581208),(1675,7158178969948368552070),(1677,279807093454708262015361998880),(1678,71939498806625747118448812),(1682,7084252339176946802713),(1683,7121168378859754864656),(1684,564568668182818492454092210336),(1686,15435874395),(1687,106115221414045),(1691,102816283877515),(1692,711654513434615946),(1694,1121528811319910573),(1696,102816284000428),(1702,139104395952301),(1706,130304678707373),(1709,124806650757288),(1710,8412557571359201657000),(1716,13872496542763753201720),(1719,123615100178952994481725446),(1722,13023946315373113827416),(1724,68915671629080378624761991),(1728,8560311685525890449543),(1730,136903225057464),(1731,1013432522309238831),(1735,1076487315138936879),(1736,8818255315145972899870),(1742,1013416031379914905),(1743,1076490618572988554),(1747,824254950418882710),(1748,102816082665619),(1749,1026919682631098536),(1751,927840490828922958),(1753,8486430115490425069607),(1756,85765866643483),(1760,1139547611231748280),(1762,9150620988537844391975),(1763,1116979578671136815),(1764,11437373169657520111647),(1765,106114684543121),(1766,1008919576832639023),(1767,999886538786676871),(1769,15033172027),(1773,138555110088899),(1778,14362820694),(1784,720663361889706119),(1788,7674638254519522304135),(1792,1013428677307007121),(1795,71939572701689532458025119),(1797,16175055023),(1798,1071983716719780009),(1806,139104933011676),(1807,123708011618457),(1808,139102986379445),(1814,616563056637872157411526312093),(1815,139104530170069),(1817,12550856883),(1823,626470506366937860168909824145),(1829,8117346603139205333137),(1830,1135020364116910097),(1831,16913465464),(1833,252),(1836,102816082534539),(1837,16912613392),(1839,9150404794861318774800),(1840,1071959527396843665),(1842,134702188167317),(1843,26296202859679909463449626),(1845,11677589535),(1851,708156715016145486697917046810),(1854,9150233632238566301712),(1855,1080977169931051089),(1856,102816216883354),(1858,871584749912597875665628561425),(1862,15200409881501929570321),(1863,75264635291046463315312792),(1865,279800745413397015364444094489),(1868,927825089276403736),(1869,242),(1870,1089951383434608731),(1876,136904835883177),(1878,1490998),(1885,16980582636),(1886,1687630),(1888,1572928),(1894,123314123386407213708361757),(1895,67),(1896,11678236751),(1897,13825851550),(1899,123157785583712),(1900,15033909344),(1902,12886425664),(1907,8892402629997260775591),(1910,9664421904),(1911,1179664),(1914,130857454854339)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574681 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24d40b181430fa1 0x16dc4ff89ba80d7 0x4223806a8133 0x674d802d0cda) (w 0x43f2863b0fb1 0x34c1868eac8003 0x1ad428f8eee80d7 0x17ac560861a8193)) (q (w 0x1b14481864f0bfa 0x159c3998047125a 0x19c432c8d070b76 0x3a6c286854515ee) (w 0x1ac72980e5019b 0x322077c02d0cda 0xa2432885a70b8e 0x110c1b08ebd008e))) (q (q (w 0x1cac39986cb13be 0x15ec30c826d0e5e 0x16b46a040c99d36 0x2640238e530ca2) (w 0x3ac06486711c16 0x268c729844501ca 0x143403586151d36 0x24d4660802d0cda)) (q (w 0x21c1a5409990ea 0x26469b80eb83be 0x15ca04cc9351982 0x9940bc81fd090a) (w 0x3ac09f834b047e 0x240c30d8493168a 0x15e436186c50d46 0x19c4399826d125a)))) (q (q (q (w 0x111c04c8af71a0e 0x17d42fd85fd06ee 0x24d4660850d01de 0xb433680e50002) (w 0x1e52000c06b1d36 0x2b8c04cc79d0c76 0x336c2fd40eb926a 0xd12077c9351d36)) (q (w 0x3bc22386ff0276 0x24d474d802d0cda 0x4ee2df8b9a81df 0x102433885b91985) (w 0xa5c1f986708287 0xf9c6fc41d984f2 0x76403283910eae 0x37c019802b0746))) (q (q (w 0x50c48884a70f82 0x3af4104863b10d6 0x2bd43ab41438276 0x30b42828c9900ca) (w 0x4ec75e81430d6a 0x193c2fe86070012 0x39402882430ca2 0xb433689a3088a)) (q (w 0x394c49a806b1d36 0x26431d80ef000a 0xd0c00080eb1982 0x2e40b24051926a) (w 0x197406184a70ce2 0x106c35a83d90f82 0x13ec27f8271074e 0x1402880471626))))) (q (q (q (q (w 0x39431d886b01de 0x19b44d18e53088a 0x3ab40358e9b005a 0x2640758cc101a6) (w 0x30c07e40518002 0x13ec20d86b50f82 0x2e642f84dd1626 0x19ac361825105e1)) (q (w 0x59441686890d0a 0x932077c0c30b46 0x142c1d380b907be 0x26430a8e9b1346) (w 0x330449a8051000a 0x394c0008ead01d6 0x2e6069802d0cda 0x58414a80b70d41))) (q (q (w 0x46203ec1b900fa 0x1f40a7805d095a 0x6e40188343068a 0x19403a874f0e66) (w 0x3af402380df10be 0x228407787c10172 0x1904756833f0fb2 0x330404c8e5300a2)) (q (w 0x268c49a800101d6 0x34c016866d1d36 0x144535806b01ca 0x449a833f0132) (w 0x1ad45d08b648003 0x367c4ca899d0f82 0x11c1b2865104ae 0x17f43038aa5085e)))) (q (q (q (w 0x111c05485f70a8a 0x1f6c66087951a72 0x268c32089ab12c6 0x3ab474d802d0cda) (w 0xd14027833f01a6 0x3b0472989350686 0x292c33840518002 0x244420584131d7a)) (q (w 0x6cc35a874f18e2 0x17f430385e5036e 0x3a6c286865918c6 0x27cc35a405d8c2a) (w 0x195c63187fb0bfa 0x9c438b89f280d7 0x1ac4ce86590d6a 0x30c0b286891206))) (q (q (w 0xc3c02e8cc1060e 0x1760278e9b0f82 0x1ae5eb81bb0bc9 0x17403589510fa1) (w 0x268c0728051000e 0x3ab474d802d0cda 0x3b041a2834301a6 0x14649a8e530002)) (q (w 0x1760358951060d 0xd9432882571329 0x181c552842f008e 0x111c05485f70a8a) (w 0x190406a805d0dfe 0x3a6c016866d1346 0x24d41a18345009e 0x1ad202ec86b1ca6)))))) (q (q (q (q (q (w 0x19444f98d9f133a 0x2a9434480471206 0x17dc2a281650bfa 0x111c50780a90186) (w 0x39404386ff1982 0x3ab474d802d0cda 0xd0c1a2804f01a6 0x1743e08e53126a)) (q (w 0x476080510c76 0x33045378306809f 0x19c451380da80d7 0x6cc70586b50eae) (w 0x103c035850d036e 0xd9475e82391b02 0x350410482930276 0xd14072825701d2))) (q (q (w 0x18ec02e87c1061e 0x17940278ead00a2 0x476089350686 0x34c016866d1346) (w 0xcec4cf404f9d36 0x1944303804e80d7 0x350409d80470c9e 0x14431d805d00d6)) (q (w 0x394c74d89351d82 0x1854069802d0cda 0x13fc60140018002 0x26f425584b11c3a) (w 0x18041bc8545024a 0x111400087e1136a 0xb433689a31ca6 0x2e641fe40019d36)))) (q (q (q (w 0x2404000404f91e2 0x382c2d84001926a 0x70c29a405199e6 0x1ae03a8d2680bb) (w 0x330203ec16b0145 0x396a05bc07d036e 0x48c1a340b980ca 0x232c023864a81ab)) (q (w 0x24d206dc5510a9e 0x244a069c0d30592 0x1d43a080a30d02 0x72c05b831300ca) (w 0x19462440b780fa 0x33ac5cb80e586aa 0xfc42848c210e66 0x2dc03e80a30626))) (q (q (w 0xfc461087330d52 0x28c28480b70626 0x2dc51780e980fa 0x3be05b8b9681d7) (w 0x2e540778bd91891 0x1ccc03a80b701d2 0x28c284831301d6 0xc74065407d80fa)) (q (w 0x2a2a051c1f100fa 0x1f418e858f1b82 0x1f2c56782fc816f 0x1f418e8615119a) (w 0x28e05b80a28197 0x19c60f81b70ea1 0xc4c67986750e66 0xed205bc07d063a))))) (q (q (q (q (w 0xc5c16083af0b7a 0xc4c1f881f11752 0x1f418e830119ae 0x3ae5be807c81d3) (w 0x258432282151869 0x6dc0e5807d063a 0x3be18983f101d6 0xafa07ecb4900f9)) (q (w 0x3bc4b0807d04ce 0x32c679821c81df 0xc745b880a3062e 0xc1c559412580fa) (w 0x32c3508cf3068e 0x32a411481b70c16 0x3f4092864516fa 0x199c18e8615119a))) (q (q (w 0x18aa0a1c07d01de 0x149429786590ac6 0x8540e588970ca2 0xc743228b7d0452) (w 0x53e0a180ef00fa 0xd9c1898a730e65 0x32a0b0c07d063a 0x3a6679821501d2)) (q (w 0xc740a780a302c2 0x2d240a180ef00fa 0xc7407440ef80fa 0x3f409280a300fa) (w 0x20e40d98c2881d3 0x1ccc0258313172e 0x2df2092c0ef01d2 0x12c09280cb016e)))) (q (q (q (w 0x1f405180e90e66 0x2ad416940a381fa 0x19641358a9d0d42 0x185446680ef015a) (w 0x1f418e86450452 0x79455b80a301fa 0x2a7406586750626 0x3bc056865904d6)) (q (w 0x19141148615119a 0x28c03e80fd063a 0x1a845f282190896 0x2b432c826b153a) (w 0x8a430a88cd01de 0x3f403e831d0c8a 0x196413585c10146 0x3f40518645015a))) (q (q (w 0x1f418e831307e2 0x12c2e440a381de 0x227c07780a30e66 0x2de07787330096) (w 0xb941c684390c4d 0x28c18e89ad13d2 0x2dc07781051a0e 0x32e03e870d19ae)) (q (w 0x18544668c3d1691 0x341c0658145063a 0x1f405b80ef020a 0x3f41468c9281d3) (w 0x32c0a280e90832 0xc7466b8301014a 0x3bc0828d0700fa 0x9ac32c40a5816e))))))) (q (q (q (q (q (q (w 0x2dc077810506ca 0x29603e831d014a 0xc4a05bc0a312c1 0x2dc052883d0a82) (w 0x29409f89a68197 0x2dc05680cb161a 0x2b6077831307e2 0xc4c399804b00d5)) (q (w 0x1f45be81b300ee 0xa6407e406b815a 0x3b5a035c0ad00d6 0x12c45f807d0e1a) (w 0x28e07780a30e66 0xb2c1c683af0769 0x16f44eb828d187e 0x335c18080a31372))) (q (q (w 0x1854466831307e2 0x34008807d063a 0xc4a051c06b014a 0x1ccc0258b7d1816) (w 0x1ac05180ef042a 0x1ccc0258c2900fa 0x3bc03580a3042a 0x11e42f0406b8626)) (q (w 0xe146c28a670b66 0x1f403585d1063a 0x132c0768c288147 0x42c31384630146) (w 0xc4c13081ff16e6 0xbfc5be86451af2 0x23340358d3d1c66 0x28e03e831d0c2a)))) (q (q (q (w 0x28a052c26700f9 0x12e05287330096 0x1f403585d112c1 0x72c278404b8096) (w 0xc4c1f888108147 0x6dc03e831d0146 0x2d24035804b01d6 0x1c14418404b80fa)) (q (w 0x110452f877480d7 0x28e53180f880fb 0x29632b82971c19 0x91c32b821f0d35) (w 0x46c0e2803e815b 0x29a437c40b7823a 0x2c9c72940cb82f6 0x90c50b865081d3))) (q (q (w 0x162c773857081d7 0x195c6a685ab01f2 0xc3c253861081db 0x1f843388ebd1d5a) (w 0x9c428580ef8f82 0x3b41c840fd8592 0x3a413880fd1636 0x143416480cb0a9a)) (q (w 0xdcc08440cb9ca6 0x1414065837f06ee 0xb3416480f101d2 0x187c24640cb8a1a) (w 0xdcc77a821301db 0x17ca07ec65706ee 0x17bc31440ed81da 0x4d419980ed08ee))))) (q (q (q (q (w 0x3e432b856f17ee 0xb24078854d1002 0x3082076c50d059a 0x100c062405780ae) (w 0xac4410807f1106 0x1e9c272805704f2 0x15e0e784410e66 0xd941b3806d0399)) (q (w 0x1594310869b00ae 0x55202bc5790b0e 0x45402b8b4b026a 0x3b423d84810be6) (w 0x24ec1c88cf700b2 0x2c7c07c804101fa 0x195c07880cb1002 0x3a4282850d0a16))) (q (q (w 0x15e16682c90a9a 0x394a01fc03f13ed 0x272c01f4059822a 0x24ec09a8cf71cc2) (w 0x3e402c83770906 0x195c4008b1f0972 0xc2a680e90a1a 0x1b4a01fc50500ae)) (q (w 0x74462b88af01d6 0x1a6c73081351396 0x9c4286865719ee 0x3e4282800301d2) (w 0x376c6a6892280b3 0x16449d837f06e6 0x1534138865701f2 0xc667803f00ae)))) (q (q (q (w 0xfe282865700ae 0x15e20782350d61 0x15c07c8e61107d 0x153432b8003048e) (w 0x1f7c286850b10f6 0x1661668505007e 0x4d4424830b0111 0x59434286c31cd6)) (q (w 0x33dc12289cd00fa 0x21ec2a6865701f2 0x30c16687df0a16 0xb2440a80590eea) (w 0x1414286803f0f6e 0x39ac123805680b3 0x1edc43d87df00b2 0x1414286850b007e))) (q (q (w 0x16c0af403f859a 0x59461087910246 0x19fc35d866f18f2 0x142c061807510f2) (w 0x15dc0fe82710a1a 0x203a02bc1890cae 0xb24285805705ee 0xb3407480bb1d32)) (q (w 0x153410880f91b9a 0x1ccc32b83ab0aee 0x141401f8ce90006 0x1434660850b0a1a) (w 0x394c6aa8650807f 0x15dc1178acf00af 0xfc2fd84810ade 0x24d42a682710cae)))))) (q (q (q (q (q (w 0x111c16685fa807f 0x1b6114873080b3 0x2b6203ec43d0b51 0x30d2044c0bb013e) (w 0x327a04fc369051a 0x195c50f40bb8296 0xc0708da6818b 0x2bc42940cb8a0a)) (q (w 0x19445158364815f 0x394c1388e1c81c3 0x394c138864e81db 0x41610484ec81fb) (w 0x16ac1c8803b00bd 0x17bc000403b83de 0xefc21a405f81fa 0x176c2ef85ab1992))) (q (q (w 0xf9c32840fd86e6 0xdcc1df83910213 0xec41c285b08217 0x42c6114125800a) (w 0xe6439980e904e2 0x178c72980db0cae 0xfbc28689350a16 0x49449d83a30722)) (q (w 0x141432b837301fa 0x178c06d803f01d2 0x394c49a85fb0a16 0x50e48d8d388217) (w 0x14340a18249068d 0x29a439989350a16 0x37c65180ed066e 0x123449a8a950cae)))) (q (q (q (w 0x39c3ea41438216 0x36c28681430d82 0x16428585e31ca6 0xc07840e7926a) (w 0x123407380050d36 0x8e411b86510216 0x141428682310456 0x7bc02c8e5304e2)) (q (w 0x39e49a805f152a 0x24d402c83110fb5 0xc06f80ad0217 0x17c54a803f0a0a) (w 0x166c2d840df926a 0x9241a38d390076 0x9d411e865103de 0x9c4282865706ca))) (q (q (w 0x142c2f18e5301b6 0x121c073803f01da 0x2c00280e90112 0x37c0788021004a) (w 0x24d402c805f152a 0x3bc35a403b8a1a 0xfbc15882ad02f6 0x14fc1e983910fe2)) (q (w 0x36c07485050cae 0xfc076850b0bc6 0x1afc1388e530ca2 0x2c24381ef0a16) (w 0x2a5406f80f10042 0xec11a893500b2 0x86286805f0e66 0x13bc03980ef107d))))) (q (q (q (q (w 0xa5c14a85030113 0x9401d80210c86 0x141428680df01e2 0x178c72980db04e2) (w 0x17c54a80590a16 0x8601f80ed126a 0x24ec64782950111 0x195c1b981ef024a)) (q (w 0x3f201dc5030ca2 0x16ac14b83910b2e 0x30fc1b2408986e6 0x1944044803b01bf) (w 0x141428683730cae 0x178c72980db04e2 0x2a542fd80590a16 0x39c01f80ed126a))) (q (q (w 0x3a402f8021091a 0xee286850b1da6 0x19c41868e7f07e5 0x3b0435a87e11d5a) (w 0x9d40bd8279052a 0x49449d802919f2 0x7bc13886510112 0x37c32b803f152a)) (q (w 0xdcc282803b0006 0x17ec0738021091a 0x24d402c80ed00be 0x142c2f18e5301b6) (w 0xc1c056402181d2 0x414085403b8282 0x91c23d847d00bf 0x11dc54a803b068e)))) (q (q (q (w 0x143401f80590042 0x396402f403b926a 0x8423d847d0076 0xa5c4ee403b926a) (w 0xec26783850b62 0x3b407485050cae 0x394c328802103de 0x142c2868ed304e2)) (q (w 0x3b4c07584c68043 0x394c06d89350042 0x143428586570bc6 0x193c729402184e2) (w 0x9c401085ed0077 0x841388d5b00ae 0x195c647403f926a 0x193c03e4057852a))) (q (q (w 0x164327814880b3 0x29b42f68d1d0e66 0x142c32b806d0606 0x83c0f7854b04e2) (w 0x32c28b80210a8a 0x17e2868505007e 0x2d0439985ed00b1 0x8d411c827505fa)) (q (w 0x17c24385750b16 0x195c065820f0a2e 0xfc13885050a16 0x16601085450a1a) (w 0x163c671847b0c55 0x195c50f893680bf 0x1b610585050a1a 0x184203ec1d113e9)))))))) (q (q (q (q (q (q (q (w 0x82c53d4089861a 0x2b6010803f0a8a 0x47c08e80bb03a1 0x15d46c0848708f6) (w 0x2b411a8233052a 0xde4282850d0cae 0x151401f820b126a 0x3bc38440ad8042)) (q (w 0x16428682711ca6 0x8401f854500da 0x1b62858505015a 0xfc2a2820b0189) (w 0x195c1cc806d0042 0xfc10589350a96 0x17a036c0210a8a 0x195c105806d0732))) (q (q (w 0x842a2803f0a96 0xc2c1f9405f926a 0x10243d487630b52 0x145c1408ebd00ea) (w 0x14342828dcd1872 0xc39987a70a16 0x1434282850b00be 0x1814664405980b2)) (q (w 0xaa40a485df0c9e 0x9c428586571842 0x16405287330b16 0x842a283790a96) (w 0x350202cc50d007e 0x341202fc64f0bda 0x9c432b805f0526 0x8402c803f03de)))) (q (q (q (w 0xfe7298021926a 0x258402cc2c50001 0xfe138803f175a 0x21d202fc2970a29) (w 0x1b60fe820317fa 0x25c41a3839b07c1 0x19344b78c9912d6 0x13cc02383770bde)) (q (w 0x2b649a800109ee 0x11b42ab8b5f0911 0x1c9438b8a008177 0x41648ead1ca6) (w 0xea062c9351d36 0x32e74d80010bde 0x2c6414480c90ea9 0x16ac51686711a0e))) (q (q (w 0x1cbc365865106c2 0x32c2f985fd0c36 0x6dc4ce8ec1019a 0x2fc0618cc10a3e) (w 0x5ec062897305e2 0x124c1628021056e 0x12cc3e0830f0952 0x3a6c00082c91d5a)) (q (w 0x12bc25887e1126a 0x3260488a471ca6 0x291c06481090a6d 0xb140108091095e) (w 0x24d474d80011ca6 0xffc2db80ac8193 0x25ac4b880bb0736 0x84048804709e6))))) (q (q (q (q (w 0x3a6c49a8001058a 0x2b663980c91ca6 0xe4205dce530ca2 0x14cc24483bf166a) (w 0xf9c06582c50042 0x32405685330176 0xb1472980210122 0x31cc74d89350002)) (q (w 0x2ee69689e6815b 0x17bc32740c98406 0x1ccc0918bf0819b 0x2c44660807502ca) (w 0x19bc39289f30f82 0x3ab404886bb12e6 0xe6c75e8ab90592 0xe842a285f30bfa))) (q (q (w 0x12241e189bd0fc2 0x394c010848b017e 0x3a6c49a8001058a 0x170206dc0ad0d6a) (w 0x196402883650b9e 0x3ab4182830d1d82 0x24d474d80010592 0x1ccc09c809880a3)) (q (w 0x264c66080750306 0x14417880db02f6 0x3af44de87e10ca2 0xadc1d0839b0786) (w 0x2b435a82c91d5a 0xb340488ab903c2 0x32c244848b017e 0x41628e530042)))) (q (q (q (w 0x151206fce9b126a 0x37c1c88b271486 0x8404880cb0912 0x24d400082c51ca6) (w 0x1cca065cc731d36 0xb2475685c100da 0x37e49a8e9b0002 0x1ae438389c910e9)) (q (w 0x4ec399806d05ea 0xb2475682b707ee 0x12241c9848b017e 0x41628e530042) (w 0x382073ce9b126a 0x27cc76087c10656 0x25cc4ef87251586 0x41648ead0d72))) (q (q (w 0x3a6c70e87e1126a 0x19442d3864f0bfa 0x2f1a074c4091ca6 0xbc418787c11622) (w 0x259c3998ebd01d2 0x3e405f80e71a0e 0x16ac2d7848b0ce2 0x17bc2f683e307ce)) (q (w 0x387432786510fc2 0x8415b80cb070a 0xb2475682c51ca6 0x31cc49a8e9b0002) (w 0x3302065c0ad0d6a 0x5ec071818f1556 0x2ba2071cec1126a 0xf7a074c5450be2)))))) (q (q (q (q (q (w 0x9dc123893b074e 0xb1472980210122 0x3ae74d89350002 0x3b674d813b008d) (w 0xb1472980210cb1 0x3a6c078c9350002 0x17bc1cd858081fb 0xbd405f848b091e)) (q (w 0xb1401082b70122 0x31cc49a82c91d5a 0x32c02380e9164e 0x41674d8e530002) (w 0x2b442f780e70fc1 0x3a41c283eb0c9a 0x16dc33885bb0002 0x394c74d80cb008e))) (q (q (w 0x59464c80d481cf 0x17bc66080bf0c9a 0xe6c06d81a9091e 0x24407383910a02) (w 0x31cc49a82c50042 0x40748b27015a 0x11c07e85b71ca6 0x1aec3378e9b0196)) (q (w 0x266c3f040d5820a 0x3b042e9830d060a 0x3ab415b8e5301aa 0x1ccc49a80010592) (w 0x3f42db867101da 0x35674d80cb008e 0x2bac1cd85ef0911 0x38c07383690722)))) (q (q (q (w 0x3f42db80d502f6 0x24d416280210122 0x2c9c05686b518e6 0x4065804701d2) (w 0x3aa06ace9b1ca6 0x7f403687330b7e 0x32c02380e901aa 0x3a6c00082c91d5a)) (q (w 0x38743f0406d926a 0xb247568e530112 0x3a6c02389350002 0x1ad475e806d0926) (w 0x44c0774089815a 0x30fc070860106d2 0x277c0448ec10c9e 0x2447298d110dea))) (q (q (w 0x416482c5059a 0x1b42498c73126a 0x19c42048e9b008e 0x3af405686b50b72) (w 0x38c61f83688197 0xb3404880cb02f6 0x41628e530042 0x1ad46398e9b126a)) (q (w 0xcac53440cb815a 0x193c07c860106ce 0x394c0bd80e312da 0x3a6c00082c9058a) (w 0x3e206acc73126a 0x25b41b383690462 0x3bc2da80ba81b7 0x1ccc101806d0226))))) (q (q (q (q (w 0x3541648ead0196 0xb1401080ad0d6a 0x3f40008e1d126a 0x2ee74d8e53008e) (w 0x102468886f701c1 0x2ec1b285cf0ce2 0x1b42498c7301b6 0x2b435a80d51d7a)) (q (w 0x24d400082c50042 0x11c72980fd0ca2 0x32475640bb9d36 0x24d474d80010592) (w 0x22405d8ec08193 0x3540648af70ce2 0x8402380cb0e66 0x24d400082c51ca6))) (q (q (w 0x3f405686b51d36 0x16dc2a280de8177 0x3f405d85bb0b7e 0x1cbc5c283648177) (w 0x17f438a861704f2 0x194432787e10b4e 0x3ab415b8e531c3a 0x24d474d80010592)) (q (w 0x2bac60887e08197 0x14640bd836905b2 0x1aec4b989550e4a 0xadc729830505de) (w 0x3a6c00082c91d5a 0x19c406584dd126a 0x17f46ba851881bf 0x2dc4575817b0fc2)))) (q (q (q (w 0x137406f836506ce 0x19c474d8e530196 0x12e43e040cb90ea 0x174c186830b0fc2) (w 0x8415b8ec101c6 0xb2475682c51ca6 0x1ad449a8e9b0002 0x37e05d806d015a)) (q (w 0x224073c5bf0e65 0x8476080e301be 0x24d400082c51ca6 0x22605686b51d36) (w 0x1bd408989df01c1 0x387406d851d01de 0x3af4023840901aa 0x19c404480cb0b76))) (q (q (w 0xb1472980210592 0x31cc74d89350002 0x1b424980ad0d6a 0x25cc06240898176) (w 0x12b402887c105de 0x174432887e10b56 0xb2475682b70122 0x2ec036849318e6)) (q (w 0x2242db80470b6a 0x41628e530042 0x2c1a028ce9b126a 0x31649f830d12e6) (w 0x3143f084b50475 0x2c9c02380511d82 0xadc0448c870b6e 0x41648ead1ca6))))))) (q (q (q (q (q (q (w 0x1b424989351d36 0x394c01086590176 0x3a6c49a8001058a 0x1a346948e008043) (w 0x1462878c950842 0x1b635d83930515 0x18e2044c7771109 0xf404d40bb80ca)) (q (w 0x32e1048732818b 0x11c440d80c70ef1 0x65c3a840d59676 0x36e2c287971092) (w 0x15640d08dd300d5 0x32cc444406b9dba 0x37e2e584091102 0x3860d382491569))) (q (q (w 0x3a614782951891 0x3ae716842d0ff1 0xe2a076c03116d1 0x2912077c4270862) (w 0x41627d852d14e2 0x14ac523842101dd 0x3144b540ef95ea 0x7c40f9832b1546)) (q (w 0x31627b84f309f6 0x3aea085ccdd0d8d 0x4a43da412584b6 0x11c74d41299026) (w 0x272c05987d0808f 0x4ba09dc09b0242 0x3a6a097c5090a0e 0xa7414a88e71192)))) (q (q (q (w 0x1fc04287ff04b2 0x4bc3a7803900ea 0x21e4451885f12d6 0x149429185070f6a) (w 0xb9c08c412f8a12 0x283c3e8411f823e 0x27ac35083468287 0x48c095812d0f16)) (q (w 0x1cd450e41458462 0x2e2c18a80fa8293 0x184002800d001e 0x1fc042823104b2) (w 0x13cc27d85050a12 0x1484292852309ee 0x17dc74d400f8712 0x272c05984490297))) (q (q (w 0x26e090809b05d6 0x13cc27d8505001e 0x232a007c5210a4a 0x444b5838f0c6e) (w 0x3c03f808500c2 0x148c27b84fb0a0a 0xad2007c12f0a4a 0x1860f981f715fe)) (q (w 0x3c09780651dd9 0x101419a40858b86 0x8c417082f91892 0x1a845f2414f8286) (w 0x8c40a7811f1716 0x1840428cbb0276 0x13cc27d85090cae 0x3c29085250a46))))) (q (q (q (q (w 0x272c4d4834480c3 0x3a32042c119023e 0x328c178873312e6 0xadc17c80fb0f52) (w 0x21405f8a0f0286 0x4ec18287ad0cae 0x141465d873d01ba 0x3c290852509e6)) (q (w 0x47e03084fb0a12 0x148429284f30135 0xcd204dc50509f6 0x183205dc0bb1296) (w 0x2ec191898d19e2 0x2b3c12b89490b86 0x195c13a82730456 0x13ec05e80a1020e))) (q (q (w 0x2ee4b784f305ce 0x1cca083c5091b0d 0x202205dc1070176 0x37243c4880b069a) (w 0x2e7c18281fd05f6 0x1a24342866b0d86 0x2ec08c80bf05aa 0x195c6f2809b0292)) (q (w 0x149427985050a0e 0x3c06e812f0a42 0x47c03084fb0a12 0x14242838c348137) (w 0x3960728dae8177 0x25bc0428d390635 0x9cc12182470276 0x18404d80bb04ea)))) (q (q (q (w 0x148429284f30cae 0x3e27d8509001e 0x186095812d0f15 0x216420884b12d5) (w 0x13ec3cc878f12d5 0x20cc414896a8137 0x41c01c86d8820f 0x1424283882b0f56)) (q (w 0x18fc0974107801e 0x18dc4594107820e 0x14140fc81f7071e 0x90419a83528233) (w 0x272c74e862d0222 0x540a08347068a 0x4644b583790022 0x13ec28280370062))) (q (q (w 0x41c290852509e6 0x47e284812f001e 0x1424658850709ad 0x25ac0f98118825b) (w 0x47e097811f025a 0x4b60f681eb0611 0xe41848da90175 0xe2401e8035025a)) (q (w 0x3c083811f06fe 0x52a097c50909f6 0x46c1a282e902b2 0x4bc05982c3141e) (w 0x149427d8505025a 0xdfc28481070a42 0x47c01a803d0712 0x3ec08b40b3801e)))))) (q (q (q (q (q (w 0x1f444e58d5d05c2 0x231c07d411b83ea 0xc2412280c1022e 0xdfc01a800d0236) (w 0x141427984f70a4a 0x47c1c484fb007a 0x306284800f020e 0xe432b89970175)) (q (w 0xe2427d803d0612 0x3c2848107023e 0xf5c4de83348177 0xc2412280c10176) (w 0x1414059800d0236 0x149427b84f309f6 0xdfc28481070a42 0xd41e8803d0712))) (q (q (w 0x27a007c00f023e 0x1dc29285070a12 0x387c283850901ca 0x2e2a01ac077001e) (w 0x12c009863301f6 0x3c06280348027 0x1aa43a240358a4a 0x4e1b38013007b)) (q (w 0x1d2c1aa86a91cd5 0x142401a80130072 0x148427984fb0a0e 0x3c06285051c3e) (w 0x20ba009c96b0a4a 0x228a01acdb900c2 0x149406280130232 0x3122009c091001e)))) (q (q (q (w 0x4c3d780c5007a 0x141c284800f1c3e 0x494534400f8a4a 0x4e02581f506d2) (w 0x312401ec32d14d1 0x171466640618096 0xd9c17082e91d36 0x2c02030c7b500c2)) (q (w 0x15643c5845b02fa 0x17dc2e2843b0c7e 0x18433681451d36 0x13ec290800f0026) (w 0xb841b481f90a12 0x14941b3832705d2 0x2b242c440778a0a 0x19b42fb85c50876))) (q (q (w 0xd1409185e8813f 0x27c4558129105e 0x204c456877302fa 0xb8417480770f2a) (w 0x19b41b38305064e 0x4c030804b058e 0x13ec2928521001e 0x1fca030c5090a0a)) (q (w 0x184025838f007a 0x1494290800f0026 0xd2009ce9b0a0a 0x330201ac12318ce) (w 0x234239403d8a12 0xb1c3b187b30942 0x294c3e040618f52 0x3ab43f0801f0e5e))))) (q (q (q (q (w 0x1d847678ec10132 0x4442fe82c9067e 0x178c27d8a970bf2 0x4c2848e9b007a) (w 0x7e28284f3001e 0x399c3d080350e65 0xd60008ead056e 0x14e55e81a700a5)) (q (w 0xd63b0833d006a 0x151401a858d1379 0x25ac29084fb003e 0x142401e87f30122) (w 0xe3c283800f0026 0x140a00fc5051d36 0xd6182899b00a6 0x148401a801f0cd9))) (q (q (w 0xe3c3f98013001e 0x25aa00fce9b0a0a 0x7c49a40358b1a 0x14e3008a82803f) (w 0x399c03bc2b70001 0x7bc645409f9d5a 0x7a402b836e8167 0x19403a8733048e)) (q (w 0x27c0918bdd068e 0x1d8433685030122 0x50c1038302813f 0x170c04f82c901c2) (w 0x13ec2828509126a 0x7bc01e8013001e 0x148474d801f00a6 0x3a6c3038682801f)))) (q (q (q (w 0x3e49a800f0a0a 0x29a2009c5e31d35 0x62c3a1401f8096 0x28c470403d9016) (w 0x2f1c3f3409f92fe 0x27c28486570b86 0x3a6c007864f0c0e 0xd0400040bb926a)) (q (w 0x38605d80c1926a 0x396123805703c1 0x41e2e185091da1 0x181c04f809101ca) (w 0x2f7405d800f0c9e 0x24d407083451d36 0x3bbc0328cc0813f 0x196284809f0b86))) (q (q (w 0x194412d865713d9 0x41c032800f126a 0xd1c16285e4801f 0x16474d4065868a) (w 0x27e27e8e2e80b3 0x3ab205dc1930f2d 0x3863368cc11cce 0x39640a8e670f6d)) (q (w 0x251c1a3812301c1 0x26ba070c305056e 0xfc74d410794aa 0x266c25d8e8e8223) (w 0x1ea208cc601049e 0x35c0b8403d807a 0x47e0ee8e9a8237 0x1cf439c80970ea1))))))))) (q (q (q (q (q (q (q (q (w 0x3a6a092c74d0e9e 0x23f413a40d381a6 0x4b6399872f0253 0x2a5443280ab14f1) (w 0x25c3e140ab8592 0x226c45e8781115a 0x4ee0028aa6825f 0x212c3dc81810f31)) (q (w 0x51600784688287 0x1e3c0a2863110a9 0x1c43b081430d0e 0xd64387878506b2) (w 0x526252892c80e3 0x53e29b84150a69 0xf12099c1330911 0x22f20aac3871396))) (q (q (w 0x57e40a877513f2 0x1952077c1c101dd 0x109c082846500b6 0x13ec007853715ea) (w 0x2d94187898a82c3 0xf2429b40c38186 0xe5c24d847282d7 0x6e618782f2834f)) (q (w 0x53a0ddc4a1076d 0xbfa0a7c5070392 0x72427a41c38646 0x387401a89bc839f) (w 0x76627d8534806b 0x77638986f10899 0x8ac1a085d90b05 0x78613a896f0636)))) (q (q (q (w 0xd9409a827301e2 0x16c41c283ac81e3 0x17e40f486510056 0x2ccc2c183410152) (w 0xf046b488dc826b 0x1c942398ce5137e 0x2b7435d89730dce 0x12c163866d179a)) (q (w 0x79403087c283cb 0xac1c983ad169e 0x4d41a282b71276 0xc142f1833f01ea) (w 0x2654025836902f6 0x322c30085fd0c82 0x2ccc2c182370456 0x4d40bc402b86ca))) (q (q (w 0x244425f8a9e80c3 0x1cc03080bf0d6a 0x6dc6e58ce510b6 0x8dc13782470056) (w 0x160c2fe86010456 0x190433689951916 0xda40bd8365060a 0x2ccc2dc85bf0cae)) (q (w 0x452015c5bd0e22 0x332030ce1d02b2 0x6bc070407382b2 0xd1c1a180610676) (w 0x1c4401582431b52 0xda40bd83650096 0x2f4c07c402b81e2 0x25bc0f0834318b6))))) (q (q (q (q (w 0x399c3d7406186ca 0xd0c0d78123056e 0x7bc121833b190a 0x12c406817b060a) (w 0xe5c4c48616819b 0x219c42c886d0bfa 0x16fc2dc80c70426 0x1843b68ce10b7a)) (q (w 0x45443980cd132a 0xddc0088015101a 0xda401583790016 0x1904025866d06ca) (w 0x1b5c2c1402b92de 0xac14d8293051a 0x1804689402b9d36 0x186025894904a6))) (q (q (w 0x33043f080c30131 0x30e30087c11d5a 0x49c08a80350a89 0x12c4b7852f0186) (w 0x11241a182b70246 0x1fec0a08011166a 0x1841a38be5001e 0x101453440c39d36)) (q (w 0x7d4025836706d2 0x387444b8d12819b 0x3860f7804b0ca2 0x3a6c06681cb0186) (w 0xf2c25140c38056 0x3ec0e7896b1546 0x2f940a083070022 0x1944b685e509f6)))) (q (q (q (w 0x7d44b7804b0392 0x46403800f1d36 0x30c2e8833b1471 0x3da008c04b0022) (w 0x30e49d896b01ae 0x30c078c00b010d 0x3c40e740c3827a 0x179406683430186)) (q (w 0x6a44b6899300ca 0x3c4038011036e 0x4674d81f512de 0x14041c089311275) (w 0x96c1a1864d0c0a 0x25b41b489930bca 0x7d44b781af0352 0x4401580031d36))) (q (q (w 0x208c73387c28187 0x22f2078c0e50822 0x3d63e1875d031a 0x1d0c30d891715b9) (w 0x3de508818d0936 0x1edc48f849b124d 0x17f407880f501ee 0x13741a1864d056e)) (q (w 0xc14197825b0246 0x1945ec896d0bca 0x19b41b383690d6e 0x4474d81f512de) (w 0x30c015804b0e66 0x3d67338a8880cb 0x13744888d4d123e 0x1dc07280f10936)))))) (q (q (q (q (q (w 0x30c008802b0cda 0xc1403281c502f6 0x284a078c04b065e 0x95c32884dd0822) (w 0x19b40788123068e 0x30c01587330022 0xc1403281c502f6 0x1cf45ba87be81e3)) (q (w 0x39424d80f51132 0x169c15b83470246 0x19345b585c51292 0x3a6c33680f10bfa) (w 0xac02587330022 0x1940e2817b0186 0x1ccc1978dc7060a 0x1940e280c30056))) (q (q (w 0x1d7474288bc81e3 0x3d43098a1081eb 0x12c73b86850de2 0x15ec6c840f58e66) (w 0x1edc3e1891f1746 0x137432c80f50f7e 0xd1c3288ad10246 0x28e413c825304b6)) (q (w 0x5ec0e280f106ca 0xc39980c300ca 0x4474d802b0cda 0x1f041878eac80cb) (w 0x17f43f086b50822 0x193456884dd0187 0x28e414f825b01c2 0xac025866d06ca)))) (q (q (q (w 0x194066817b0022 0x15a402140e19d36 0x19645bd81e30ace 0x25640b4813f02ce) (w 0xd1c0a68be503de 0x19644ae89208087 0x2042af84030866 0xc1c2308041137a)) (q (w 0x13741b18c0316f6 0xb1c56885af04ba 0x1514021814d039a 0x387403981150c02) (w 0x7bc0fa83390ba2 0x38400883470246 0x1841a180cd02f6 0x3940258e9b00ca))) (q (q (w 0x387408a85450086 0xadc07083050672 0xd0c0bd812300e6 0x19403080cd068e) (w 0x7d40f78e9b0022 0x322a008c04b0cda 0x1062e880110c02 0x12c10040439d36)) (q (w 0x165412a875480c3 0x166403187390eba 0x1f0c13487ba80cb 0x1ce3b187a90f7e) (w 0x2a24032c04b00ca 0x1840db873300e6 0x12c021802b0cda 0x12c0158a8880c3))))) (q (q (q (q (w 0xffc03682f28103 0x308403185b70e46 0x23cc10185d519fa 0x3c021866d0102) (w 0xb1c015873300c2 0x6dc660804b036e 0xd9c2b08a6880c3 0x10c015804b00c2)) (q (w 0xd9c6468a6880c3 0x12c03081cb163a 0x3a6a030c0430022 0x29a417482e10b8a) (w 0x206021804b06ce 0x22243b78db304a9 0x336442880f1102 0x57a070c6251d35))) (q (q (w 0x304c45a88b90af6 0xbd440940e5917a 0x59423884d913ce 0x1bc449486bd130a) (w 0x1cc07285190df6 0x1c9430d88ac81e3 0x2b74733897309aa 0x1941528365060a)) (q (w 0x204a032c04b00e6 0x1943b380f5812e 0x3c426e864f0bfa 0x2040bd8ce5056e) (w 0x39400880e10b06 0x1ccc03982c700c2 0x12c33680430056 0x4bc27588a880cb)))) (q (q (q (w 0x134432785fd0b3a 0x240c378851909ba 0x5944c086890d0a 0x1cc03283450246) (w 0x2040bd8ce5058e 0x184015873301ca 0x196025866d0086 0x16c41f183e707f1)) (q (w 0x322a039c0110ca2 0x4403984dd0186 0x19b4021806102f6 0xbca039c0810096) (w 0xfb420982030e46 0x1462061c1b30096 0x1af437880c3125e 0x11cc48e86e9130a))) (q (q (w 0x33940398393153e 0xac39980e502f6 0x12c336804300c2 0x1940d9896f0352) (w 0x31c40f40c38102 0x17343bc40f18efa 0x1d0a07bc7810e72 0x31c411881b0b9a)) (q (w 0x13443a7412781ee 0x2554237851914ea 0x49c389871b130a 0x30c039839301e2) (w 0x1ccc072817b19ca 0x19b402180610056 0x20403281b30096 0x30e09380f080e7))))))) (q (q (q (q (q (q (w 0xa0c5008a1b01bd 0xe5c07b881b11ae 0x240c0618a9f0112 0x147437a86f313be) (w 0x6cc03980cd10b6 0x19b439980e500ca 0x2040bd8ce50096 0x19601580610086)) (q (w 0x19c039c5910edd 0x1ccc16381b30e72 0xac025808100ca 0x2240638eac8113) (w 0x24aa044c04b0cda 0x197c11f8677005e 0x48c0228063068e 0x21ec2c887b7105a))) (q (q (w 0x23c1dc801b072e 0x404081847308e2 0x1aec25b867b0dce 0x1dd418782f30d72) (w 0x22d43ee8861102a 0x1ccc0bd88bd1826 0x10c672808100ca 0xac025866d00c2)) (q (w 0x334c092401b8112 0x1ccc10189f90af2 0xac336806100ca 0x8e42b08582805f) (w 0x1161558cd306ca 0x1143ae802f0ea9 0x19402180110056 0x25547668518805f)))) (q (q (q (w 0xbcc41686bb1ade 0xc3c03787910afa 0x1f4c43e81bf13f2 0x1d2c440888910ae) (w 0x5ec01787b11b66 0x10c67280810e66 0xac025866d00c2 0x3302017c01b0112)) (q (w 0xac399802f00c6 0xbe0158733178e 0x1af417980670e45 0x80c1cb84730dd2) (w 0xc3c2c8888880cf 0x164450a888880df 0x1aec4b989550e4a 0x80c033806f05e6))) (q (q (w 0x3394032873302f6 0xac33680610086 0xbc0d9801b0112 0x2cc437d406f8102) (w 0x2204205851d1a82 0x235c3aa830f0b22 0x4401781b300de 0x3394040806502f6)) (q (w 0x22401580610086 0x19c039402f8036 0xbc3bc80890366 0x339404080650e66) (w 0xac33680610086 0x1dbc022873880cf 0x19c3b1807500c6 0x1943998011005e))))) (q (q (q (q (w 0x3d43d4402f8056 0x6c3368767008b 0x2a7a033c02f0096 0x203a037c3970816) (w 0x6cc3a1806f0b22 0x6c017881b00ce 0x2040bd80650112 0x10c336806119ca)) (q (w 0x16ec578401b8096 0x1d9c33680450036 0x2052017c04b101e 0x203c00d802f136e) (w 0x12c5df402f8096 0x12c3a1802f0056 0x2040d98bc2808b 0x12c3fb802f008a))) (q (q (w 0xe4c2ba402f8056 0xbc435d86e708e6 0x1162da8d41056e 0x17b4178806d0ae5) (w 0x350464586df056e 0x8ac11c8045060a 0x1861528365060a 0x18400880e10b05)) (q (w 0x6c0178ce5058e 0x12c336802b0086 0x1860e581b30022 0xd94182822b0089) (w 0x3842c182a70b16 0xbc008802b0cda 0x1160218ce50036 0x19b402280c70f81)))) (q (q (q (w 0x3c57b4045805e 0xdd2022c01b008a 0x24f400d4065801e 0xac39981b700c2) (w 0x29d456b85188037 0x19c3938a0080cf 0x1f8433887c10bfa 0x33040d48c8b0d6a)) (q (w 0x5ec017801112de 0x10c00d8ce500c2 0x18c092402f808a 0xbc015873302c6) (w 0x6e04080610036 0x1d6411483070435 0x6bc1b2804b0c82 0xac008894d06ce))) (q (q (w 0x55c32c402f8036 0xac008894d06ce 0xc1c07d40438036 0x16c47328b8d023a) (w 0xfec2b640459916 0x1863dd87bf0f6e 0x1a2440a8c1317fd 0xf84201816512ba)) (q (w 0x1b626e8123017e 0x1b408e88ef07c1 0x17b42b985c100c2 0x114328864d1352) (w 0x19043ac896f0cda 0x6bc0bd82790e66 0x8cc11a8043005e 0xd0c15b8be5055e)))))) (q (q (q (q (q (w 0x23940258b590082 0x7240e283650056 0x6c008894d06ce 0x18c73e8736805f) (w 0x12c0308a111512 0x5ec1b282790e66 0xbc1c98d8f06ce 0x1ccc3368b590082)) (q (w 0x48c0d781c90096 0xabc11a88e50086 0xd940158367038a 0x2cf4008801b129a) (w 0x444a683650056 0xd0427c402f8036 0xa9c2e785831a82 0x1141ca802e808b))) (q (q (w 0x7141b287330086 0x444a68367035e 0x1a92017c01b0056 0x33c61085bb0b2a) (w 0x10e02580630e86 0x774351892b1b21 0x1ea439e87bf0f6e 0x1ccc32c804b0086)) (q (w 0xadc1a3823f04f2 0x118405b4043868a 0x142808b7b01f6 0xb8c32685ab106a) (w 0xa1405182e50586 0xd1c1a28043054e 0x7140d78157005e 0xd941b3817b0392)))) (q (q (q (w 0x4400d8759129a 0x12c336896f0056 0x3aa408a40058c82 0x4ac41640119b82) (w 0xae2fd8e9a8037 0x7bc51c8cfb0d6d 0xbe2e8804b03ea 0x10e2ee8b21089d)) (q (w 0x3a6a022cef510cd 0x343463f40619296 0x3932036c04b101e 0x1be72d8c810c62) (w 0x4039c93b1d35 0x3a6a006c00d000e 0x18c438740819722 0x50c420814510aa))) (q (q (w 0x22634380dd0ec2 0x1c6044818100e1 0x50c3d78145194d 0x1c434380dd0ec2) (w 0x2260078e5280e3 0x394c30083191c39 0x4640018332811f 0x193412d85af13da)) (q (w 0xde432b8d5b0c9e 0x3c01f80410a96 0x15d406382ba8083 0x124c182822b0f82) (w 0x14c008858f0662 0x17b47568e530082 0x16432b808f0be2 0x24d4164866d056e))))) (q (q (q (q (w 0x234a008c03f0002 0x30941cb88d90c5e 0x442a2808e807f 0xa540e980e88023) (w 0xa3c0fd4041851e 0x329a047c657052a 0x3c2e185090172 0x1cf40c387388147)) (q (w 0x6740c58762816f 0x141444e40b7816e 0x180c74d40b9801e 0x3362f98e9a8187) (w 0x3a6a06fc5ed1d35 0x181474d40e18c02 0x3a61668e9a81cb 0x3a6a078ca6d1d35))) (q (q (w 0x201474d40f5966a 0x4665e58e9a81ef 0x3a6a08ecbdd1d35 0x387474d4125936a) (w 0x4ae4328e9a824f 0x3a6a054c0a91d35 0x321474d412f8272 0x4e63f98e9a826b)) (q (w 0x3a6a08ac1151d35 0xb4474d4143937a 0x5661208e9a82af 0x3a6a0afc20d1d35) (w 0x14c74d41638a52 0x27e04f8e9a80a7 0x3a6a0b2cb2f1d35 0xd474d40ab8156)))) (q (q (q (w 0x460088e9a806b 0x14d20b3ce5f0e8d 0x345c1a340a38146 0x34240b94181823a) (w 0x2f9a0b9c9fd17c6 0x16ec23f41879c96 0x62e28782db07c2 0x20920cec1450e85)) (q (w 0x65440a41af800a 0x2064589896b0f12 0x6a45ed41b3901a 0x1ea44058789036f) (w 0x20640c481a1032a 0x12bc0028bda837f 0x202c3a187a90642 0x1e240c9819102fa))) (q (q (w 0x6cc0df881509f6 0x6ce40688190ece 0x6fe4ac8be706cd 0x1aa41b487ed0fed) (w 0xe0c0628e1f1792 0x6fc3a18199102a 0x6cc0bd880d1032 0x6760ce8814818b)) (q (w 0x203440c819b032e 0x60c0bf819c838b 0x1ea20bfc80d1032 0x714405817f018a) (w 0x6dc40540c58366 0x20640c681a30f52 0x3143c484fb102a 0x1b8c05887c88307)))))))) (q (q (q (q (w 0x27f468440b197f2 0x203440c8b130162 0x35c0a886e28163 0x203458980b10236) (w 0x101c08d40b19032 0x15602a8d088237 0x46c5dd817100fe 0x2c4c01c80b111de)) (q (w 0x5ba058c819101a 0x156203807f00aa 0x5bc06b8bf117b5 0x5b4371407f901a) (w 0x154477807f02a2 0xe427d80b10006 0x15640c880d1626 0xc945f38d0d16d1))) (q (q (w 0x15407f880b06ce 0x13ec0c187430072 0x6cc06287891626 0xe60bd880d1032) (w 0x2f9c686810d16d1 0x202c1b38325030e 0x51401c817b01fe 0x2f2202ac80d1032)) (q (w 0xdc5dd82b302b6 0x126468440318062 0xde0ad816f011e 0x20640478b691791) (w 0x1fc710835a80ff 0xdc5dd816d00ae 0x15401881730006 0x20640a2803902f6)))) (q (w 0x6fc3d44031901a 0x1e240e2817f1016 0x147a018c17b0062 0x6543d4881501ea) (w 0x203440c878902fa 0xde01887670072 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,178),(1,123160269013145),(2,139102583791803),(4,1026919682631073927),(6,13020651667),(7,16980386015),(8,2040031),(9,115),(11,107212048482320),(12,239478555724302879372056982676053456799775627191435274),(13,225322014140726817328243908630),(14,562165413741641321675455296180960576946210),(15,1116998822540869784),(16,215),(21,15168323762),(22,1458263),(23,1139543209829310621),(24,9334872240551585300513),(26,76473745609630876006285506),(27,9334872242200852742177),(28,1139532213973860385),(29,1999068),(30,7084369466307731963937),(31,1135033563759697991),(32,475423383278404302773246763041),(33,9335137999664952393904),(34,130857454559334),(35,14832820430),(36,123323051700608133906350132),(37,1581239),(38,1121530463137374361),(39,589331095967368390921541992642),(40,623990696873516858675882590353),(41,139104932790441),(43,1004398935513636999),(44,1532085),(46,8302034753247350628509),(47,8892357563211104788655),(48,139104932741298),(50,626469599488092196013596082383),(51,106391228158818840012849184),(53,1008911882130751521),(54,7600927852064342982703),(55,138552290705455),(56,105563720744993),(57,873801144060690566),(59,51),(60,14362001441),(61,1071953479679926318),(62,304924905965468774488509382595634906923144),(64,102815746965651),(65,932341891634372743),(66,9335065932722649694272),(67,842260551895695494),(68,1843423),(69,708186330525489717430808944659),(70,6957173539756478022558477596229657),(71,8412719699296385360017),(72,195),(73,2515266406971510306941989988876316),(74,72846193360510994301034649),(75,436899197472727065),(76,1277980),(77,1139534415615557660),(78,134700644655253),(79,16980287645),(81,1013430876934242448),(82,1085494518756008105),(84,15167873171),(85,124259176767671),(86,1843415),(87,9150593972440189042721),(89,139104597442729),(90,15200626059232449781792),(91,711652313672458273),(92,15101321302),(93,8264843959344669401113),(96,1400987),(97,16712114357),(100,15435423783),(101,92919940833326),(102,16376414418),(105,183),(106,846820506821127387566534443087),(109,1008911880117420065),(110,864778000343892001),(111,16443531443),(112,16980582645),(113,122058676379681),(114,16980549845),(115,16040714286),(116,12550824083),(117,616563056637872149712663191697),(118,53199119357155449502834823),(119,68917073752784360053121169),(120,102816619479190),(121,614086269754220192650973413528),(122,16980386005),(123,15168413909),(124,1026919683100868776),(126,1949911),(130,42041805121619527322596703317399937169),(131,71939277558301695554011275),(132,139102986576077),(133,7626800098753644282063944331755574),(136,1827031),(138,139104932872402),(139,4624936620792319960538468557439124),(140,15168381141),(142,12550619283),(143,122058341539918),(146,139104932872370),(147,16980582620),(148,130875001411683892525989920),(149,124259176693906),(150,113950039896491161492504608),(151,873801143792410758),(152,76473745668175471400386712),(153,616567892562534070508934848722),(154,1026923531123097754),(156,1026938374865649832),(157,8486434621845811880075),(161,139104932921560),(162,9335079445720152088721),(164,279803768576604373966018437152),(165,16376283314),(167,68917073743772762752163993),(170,60755865068537200627622038),(171,1139547611097473245),(172,124259176767669),(174,13208332681419566997542),(175,132507191697589),(176,626470203840308011040519725201),(177,109413957820551),(178,9335079445721159164098),(179,9150449851753615007760),(181,596759038323855109586077221024),(192,873801143792386182),(197,564567459072490904138466680983),(211,103367622153040725921095702),(212,1026926830463213725),(213,123707608785053),(215,7896075761092322623542),(220,11437526291493953937430),(221,12618117929805699014681),(225,1121496924475826326),(227,127008694198473),(236,9335065933273478987933),(239,873792345753075846),(241,124804368777350),(244,873791246241448070),(245,873793445264703622),(274,101167352160422),(293,102266259726474),(306,11142342363015744405542),(308,36574175471421784959868953),(348,12550856858),(355,963870386419859479),(359,13087752374),(367,164715609380834053906844411840907626881046),(388,68915671611059932532818076),(431,139101979648157),(437,869290946692645017),(446,8707705472689995358348),(449,76472970819346635487961241),(460,71939498824642894675435686),(463,936862535504175239),(466,1040450275608486038),(470,1035945575865450695),(473,1035945575462789254),(483,8855446081008154804368),(492,13691871370),(493,72544146395566073649102998),(495,999912930018713738),(500,8302034744997255028884),(512,71939498824640145560690827),(518,122607224742041),(520,36574286124867380379582496),(523,626472622171585122908306514120),(526,76473450493222303252594718),(527,9335137992516180656288),(529,1085497266461343889),(530,8892357587952331268290),(531,8412728724089973784721),(548,117661972979858),(551,1139540462124204226),(586,12618009843414642122777),(597,9187505488733838868674),(605,9187505493132019597506),(606,1040445325121503367),(609,139104932987061),(623,136905372786883),(626,138553498763357),(627,9335137991416534663313),(641,1116998272919207993),(651,1008911880251703329),(653,936862535437041802),(669,74962256293718163119792294),(670,8265136759850902552728),(673,4888650045273050160979254972964896),(674,1884387),(686,59),(713,2398324453952576544793),(714,8486322008206566809616),(719,74962293209714411527602344),(720,1117024664621220008),(744,139104932995265),(747,113810192195734),(755,1819518576525467666),(775,1085497266528452713),(777,12987052816778924843040),(779,13872496542763753201752),(794,1117005966950203439),(798,12987503189936136970272),(802,102816686727334),(803,113643491624268673533354039),(809,5030631862747612108302154076405898),(818,14942159963120948469778),(822,1753174),(823,3514655),(824,1966192),(825,1860017436120989718),(828,3449113),(829,3514649),(834,3383583),(835,1008911880251736097),(839,58035339139943329654644769),(847,11843201539279130247199),(848,1026919682966642856),(849,3383599),(858,1835104),(859,132504104575136),(862,3547447),(869,3547457),(871,12986944724889504055321),(872,8781686107067345354886),(877,139104597442731),(878,3481935),(883,3514711),(886,299610809352780439751368302624),(887,58035339135439730027274273),(897,3383655),(899,3481959),(904,16040878255),(908,102815747006621),(910,1013430876330262673),(911,76473708761184222754242733),(921,1425454),(932,9335065933272942092441),(937,36572404367797585294180384),(941,1499315),(944,864778000343957537),(946,8265069192108837552161),(959,1080969473349263407),(961,16912678936),(963,15237447501882203758617),(975,1080949679992332315),(978,8191196629278802469009),(992,1245208),(994,76473745596118426648592544),(999,58034269170230913495998497),(1008,2031736),(1013,11437274089914821189654),(1043,8486367051903113371681),(1079,8486430102296889712670),(1082,1884262),(1123,12550856874),(1130,8855473083357954695207),(1134,8486466127797655748697),(1142,100949475365906288218857546),(1153,3449209),(1158,102816619511962),(1161,12483428368),(1163,3088695),(1174,11806425149669892284448),(1176,999887088878035079),(1178,186),(1179,1008911880251637793),(1180,106393368057717874364260432),(1182,1040455219585089583),(1183,11437526296992653131814),(1186,132503701938349),(1194,3514721),(1202,76472970819351584162988192),(1204,76472970819346635487969433),(1205,9335079445721964413122),(1206,1139531664957218976),(1209,3383607),(1210,1445722008624758840),(1213,1544765462205054998),(1218,3383639),(1219,3088727),(1223,29319845722928921377816598),(1224,9150593972441799458873),(1239,113810125045910),(1240,455612715245090992391564951686),(1243,15503990991),(1251,130857387450534),(1263,3481969),(1274,455616342022563348727372857480),(1278,999886538987937931),(1281,108202661326189092844003375),(1282,596759038729692485308101558416),(1285,932353986262196362),(1286,279794095952431733781381193750),(1296,7158178958401818673286),(1297,1085497268072218825),(1300,76473745596115677668245698),(1304,8892344075503443116185),(1307,13577366650333239574576),(1308,132504104665261),(1312,927847086018789423),(1314,9039931536143424225474),(1316,113811198918822),(1318,123705729695889),(1328,1085497268139065425),(1336,1013431976714641568),(1341,122607359090854),(1347,19647110851799450076315670),(1361,8412728726838417309849),(1365,999901932352168093),(1367,1396214294534086678),(1387,702640713217318928),(1390,11437373169657520209951),(1391,999899733328912537),(1392,614076899472173896322188918918),(1393,102816283877533),(1395,76473561164708137047490754),(1396,1040450275608510671),(1397,139104597442737),(1402,1013431975707648145),(1403,16175128798),(1411,15201256648396795215928),(1419,11806353092076122865689),(1428,8191327264457341984921),(1436,123616354638624696635285538),(1441,2515308503280075497716417898545186),(1446,9187505488733100589209),(1462,702645114417717281),(1469,123160135016604),(1473,123705729687687),(1476,9187564043225576104141),(1478,1117015867454570701),(1479,106114684543133),(1481,12987052816778589241376),(1502,1116992773347090489),(1508,819754099772031030),(1514,1008885488482263073),(1517,12483739702),(1521,999886538719502471),(1522,12550750355),(1523,869296444452053046),(1524,1008911880251326497),(1527,9335169526511208620205),(1531,71939609680754869359984774),(1533,1040450824827379878),(1536,1008911879848673313),(1540,878307482668359705),(1543,963870386017198219),(1545,8486511180284925698087),(1554,16913121358),(1555,16913399920),(1557,12617969311018801094687),(1559,16913268832),(1560,16912924726),(1561,16913006656),(1563,7305658338148569120903),(1564,927847086958313519),(1565,1008911880251195425),(1574,824256600088977543),(1578,7084391984856363483200),(1580,648567828726947869),(1582,121510397894802),(1589,8264857502583775559738),(1590,123705729687702),(1593,229),(1595,1139532215182966941),(1598,16175194158),(1603,16175194339),(1605,139104597442732),(1608,1071983716652630151),(1619,16912728094),(1627,118208171548817),(1632,1294366),(1647,1117024664621293736),(1650,1117015867252736089),(1651,7896134288640320413774),(1659,8412557569709195894923),(1663,130857521504425),(1664,1071978770998042762),(1665,255044967790932805512935505942),(1667,15503966383),(1670,7121262966551994310710),(1674,1008925627905581208),(1675,7158178969948368552070),(1677,279807093454708262015361998880),(1682,7084252339176946802713),(1687,106115221414045),(1716,13872496542763753201720),(1742,1013416031379914905),(1748,102816082665619),(1749,1026919682631098536),(1753,8486430115490425069607),(1762,9150620988537844391975),(1765,106114684543121),(1767,999886538786676871),(1784,720663361889706119),(1795,71939572701689532458025119),(1797,16175055023),(1807,123708011618457),(1808,139102986379445),(1817,12550856883),(1823,626470506366937860168909824145),(1831,16913465464),(1833,252),(1836,102816082534539),(1840,1071959527396843665),(1842,134702188167317),(1843,26296202859679909463449626),(1856,102816216883354),(1865,279800745413397015364444094489),(1878,1490998),(1885,16980582636),(1886,1687630),(1888,1572928),(1895,67),(1900,15033909344),(1902,12886425664),(1911,1179664)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574681 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x34bc6e58e211a19 0x3c5558bda80ab 0x202c0d0807f902a 0x1d9c01c817b00aa) (w 0x193a02ac0370062 0x20540078af5020a 0xdc02a87a90312 0x203440c80310ece)) (q (w 0xfa2018c03902f6 0xd9c0078aa3021e 0x6343b388150146 0x20643d4803d030a) (w 0x1d0c01c817b101a 0x43c00f40378062 0x193c1f4862305d2 0x25b45f3401f80ba))) (q (q (w 0x3c00f403d8ece 0x5ec01e819f102a 0x34bc01887430072 0x2914327401f806e) (w 0x1560078a7100ba 0x15440a819f0079 0x203440c8d2f003e 0xc43a1803902f6)) (q (w 0x68c03f401f806e 0x5ec01b801f1016 0x1fda00fc0310e86 0x2f246ce836b00da) (w 0x53c70f896d17ce 0x65c3b388151016 0x7c3c481910332 0x206401c80310e86)))) (q (q (q (w 0x7e618817b101a 0xc600781090e91 0xde76085430fc1 0x17c1be81530269) (w 0xe041678bf70a02 0x3e42da800b06e6 0x15e453083f48073 0x1c1c501855b0b4a)) (q (w 0xadc17786b90dba 0x304c45a8397005a 0xbb44c888b710f6 0x156307855a807b) (w 0xde401c8ae3059d 0x1c7c02185110a02 0x7d4151842309ce 0x3c32b81f703de))) (q (q (w 0x16b432680e50ca2 0xc38c806a8073 0x143c50282910d42 0xe406d893706be) (w 0xbb432b800f0d6e 0x16b40fb81ef03ea 0x68c489403982f6 0x1a8438c8edd1db2)) (q (w 0x7dc0f781f50542 0x16dc2da803c80bb 0x1ccc2d688630086 0x2e3c705803d81c6) (w 0x24dc01c866d00ba 0x10e0bd86b701b6 0x97c4fe8aab0495 0x10a42cf405b80b6))))) (q (q (q (q (w 0x16a02ec50116f6 0x16e15185ad1c16 0xa8c3368bef0079 0x5ec35b80390086) (w 0x21040c78862807b 0xf42da8e3f083a 0x10c151805d00b6 0x194401c81f703de)) (q (w 0x1adc2d6864d01ca 0xf3429c403d82f6 0x5a021c59f0bc2 0x21404d800b032e) (w 0x10ac21284310017 0x13dc0058390802f 0x16e0c987c08017 0x2c51880991d82))) (q (q (w 0x13ec00b80430546 0x193407286b7007a 0x16b40fb81ef0ca2 0x11a005c03902f6) (w 0x16b407e86510b6e 0x2e2d68ebb0016 0x104200bc5ad1d75 0x1ad4760866d061a)) (q (w 0x137400580398042 0x19342fe865109f6 0xbc00b87e10b5a 0x167c2988500802f) (w 0x167a017c37f0702 0xce40e48b7b089e 0x1934233802f1472 0x16b40f781f50ca2)))) (q (q (q (w 0xbb435b82a10ba2 0x55c093402f802e 0x10e0178ec0807b 0x1ae413c870700a9) (w 0x3af449f8753072e 0x842db82b70cda 0x3243f080370002 0x17f4005804310ea)) (q (w 0x25ac5118bef0e66 0x19342338091084a 0x16b475d81f70ca2 0xe431a4043805e) (w 0x137400581f7082e 0xbc15187330bfa 0x14041f2859f0522 0x2dec0f7864d08ce))) (q (q (w 0x3aec00b86510086 0x16d401b40558b5a 0x17f4017800b00aa 0x1934233850107ca) (w 0x3aec00b86510086 0x84002400b8b5a 0xbe0d080ba802f 0x1f040178d251091)) (q (w 0x2f4050802a805f 0xae23582eb1cca 0x195c1bf85a10089 0x10e673887a806f) (w 0x2142022c9870c39 0x317401d4055831e 0x84053844908be 0x17663980ee8077)))))) (q (q (q (q (q (w 0x25a202fcc730721 0x31cc4b2406b98e6 0x1fe639896a80db 0x22042cc730975) (w 0x31cc573400998e6 0x28663984aa8137 0x2d32051cc731451 0x31cc21340a798e6)) (q (w 0x2ee63983088163 0xe6205ecc731b55 0x31cc09a40c598e6 0x3be6398cf681cb) (w 0x100207ccc730271 0x31cc0d440ff98e6 0x2566398094820b 0x512084cc730705))) (q (q (w 0x31cc350410d98e6 0x45e6398116821f 0x13a08dcc730f89 0x31cc028404f98e6) (w 0x3ae63980ea80a3 0x59209acc7302c1 0x31cc01a413998e6 0x23e639808e806b)) (q (w 0x62a032cc7300c9 0x31c0dc414598e6 0x2ba401d83a4829f 0x1442050cb890142) (w 0x3f400241538222 0x141c032853281fb 0x14dc04a843680cb 0x29c4086806b0062)))) (q (q (q (w 0x502018c4fb001e 0x11c093406b8152 0x176282805c808f 0x1dac3a381850f59) (w 0x30243b640a9816e 0x151405540b78f5e 0x33fc2ba41578222 0x1bc44c284730726)) (q (w 0x56e067820b0cae 0x1f8a0b0c01119c9 0x5760ea81db02ba 0x24a0b2c9170c35) (w 0x3b3c33240939d9e 0x76767801c82df 0x620b8cecf05bd 0x4440ac40199d9e))) (q (q (w 0x5ce0078a7082b3 0x41a0bec68f0ddd 0x12c57041078a1e 0x1962dd80648097) (w 0x5fe0a1805307b5 0x77a02ac0550f7d 0x25d41b041838122 0x15c0768008830b)) (q (w 0x1a1c49b87cf0082 0x22d2004c00302f6 0x8c40874041904e 0x2ca2076c27504ee) (w 0xa74399410f8222 0x840028e52830f 0x15c68b4189926a 0x38c38c840d01ca))))) (q (q (q (q (w 0x1e7449a80e9026e 0x2fa46008bd50336 0x21ac0008189109e 0x8d42ba40e38a26) (w 0x2abc0a5418b8452 0x104437d85fd0d7a 0x90c399414b8a32 0x5860888160831b)) (q (w 0x128472740b98172 0x440b0800f0172 0x3e0b0800f0f06 0x1e1a049c3dd0125) (w 0x14640a586f10876 0xadc3398b068173 0x406380b909ba 0x3c3f08e531d5a))) (q (q (w 0x34c5de81110cda 0x1eb40028ca68297 0x18c400288ea82c3 0x202a0c7c8ad10a6) (w 0x25ec24a4191835e 0x147604193856e 0x30cc08284e4800b 0x31c18780b9000a)) (q (w 0x25c31881610322 0x19b449a814b031e 0x16088800f01a6 0x52c0028189108d) (w 0x62476040058d6a 0x1ad400281a1001f 0x4c2002c7c10112 0x4400240b981c2)))) (q (q (q (w 0x19bc3618018800b 0x7f417940198cf6 0x23c53d41058252 0x85418a8224811f) (w 0x1af40824129800a 0x3b432241058cae 0x3b632b82150252 0x2ea02cc0591269)) (q (w 0xc0528059128a 0x26c2094c935000a 0x3984575809d03a2 0x2f9413980e501f6) (w 0xcd405d8243097a 0x54c07681110cae 0x2760028003126a 0x23e002808f0005))) (q (q (w 0x1f8424d815b00cd 0x23c66086711d5a 0x3b4088866d0416 0x1640028003126a) (w 0x394a033c0710252 0x4a402c8067013a 0x1644a280f880cf 0x140018935014a)) (q (w 0x146c2d0408f8222 0xea410b857519be 0x7c401b8e59025e 0x4ba04ec5530cae) (w 0xdc07c8243097a 0x27604e85530222 0x195c1d4818b0105 0x27410589c7025e))))))) (q (q (q (q (q (q (w 0x195c0a98067011e 0x19e49a80050006 0x32440f5813d0101 0x44401b80f90486) (w 0xde32b80ff0aa6 0x1cc06f86db1921 0x271c29d8e530002 0x16407f80370416)) (q (w 0x140018657011e 0xde0088067126a 0x231a033c54502b1 0x36a40a040818486) (w 0x20409d82731d02 0x44432b80f90486 0x2440f4408f80ce 0xa5c041811d013b))) (q (q (w 0xe7a052c1570276 0x46426483d9078e 0x3340158121171a 0x8c40e8807d0076) (w 0x7a404180570066 0x1400181530222 0x1ac0528091001a 0x23c0ab813b0a8a)) (q (w 0x14001815300ce 0x78a015c037126a 0x38cc626890d027a 0x15e00281110156) (w 0x1b4413b802313e9 0x3a0409e816d02d2 0x90c02b833504e6 0x3fc002811101f2)))) (q (q (q (w 0x272011c65700ce 0x8c32b806701fe 0x140018935006e 0x5400640578056) (w 0x5541d6406b926a 0x82401980c5186e 0x1ac095805701ae 0x143c03380230a8a)) (q (w 0xc08886570056 0x4401b8935000a 0x5440a681168047 0x394c002835f0ca2) (w 0x2440f58a49004a 0x3bc6d480e5066a 0x54c040827304b6 0x44407c82430cae))) (q (q (w 0x24d401b802300ce 0x9600880050006 0xc3430b81050e5d 0x3c3f080cf0936) (w 0x330443a86711d5a 0x4443368aeb0bfa 0x27404182971ca6 0x4ec00880670012)) (q (w 0xdc0a9802502ae 0x260028003126a 0x1c008c015025d 0xc49a80230012) (w 0x37c40024007800a 0x440c187188013 0x69409b80ff0012 0xdc0118067000e))))) (q (q (q (q (w 0x24d400280030cae 0xe04481890d6a 0xc1ff400595ee 0x2656b8750800f) (w 0x341a008c0030cb1 0x1fa200ac7330006 0x4d2011c1d504ca 0x5cc07940258382)) (q (w 0x43402e81c10162 0x23b2015c00309f6 0xca431340338dba 0x182402f40378186) (w 0x176001813280af 0x22da033c4df0141 0xc705406b81c6 0x206001817480fb))) (q (q (w 0x5e2041c00302ed 0xc57a40898006 0x2760018930811f 0x3402050c00317c5) (w 0xc3d240a58006 0x2ee0018aaa8163 0x252061c00307bd 0xc08f40958006)) (q (w 0x3360018dce818b 0x3aa027c003009d 0xc56f40d78006 0x38e001816a81bf) (w 0x762075c00302fd 0xa5439940038006 0x3be13085c081db 0x1cca079c7110e65)))) (q (q (q (w 0x292439940fb9416 0x1f603e873281ff 0x1cca072c0e50e65 0x381c39940c38186) (w 0x44609d8732820b 0x1cca08bc12f0e65 0x60439941199a2e 0x1e60108078823b)) (q (w 0x18a2041c0d10105 0x20202bc58d00ae 0xc038411f82f6 0x344636400382f6) (w 0x6ec25080448243 0x13740934045872e 0x2a404787608253 0x23e00184c5010a))) (q (q (w 0x23c00184c5016d 0x1460da80508007 0x1d7a047c0bf18d9 0x1e5205bc7a3032e) (w 0x6b4607412f98b2 0x18aa099c0890263 0x346a02bc0a700ae 0x49c75d84dd0b4e)) (q (w 0x13e1f1804e826b 0x1e7209dc1ad0101 0x11a0a0c757032e 0x61c071406780ce) (w 0x4ba071cc7d0862 0x25406e414b8c76 0xee01d80ea812b 0x39c06180a50765)))))) (q (q (q (q (q (w 0x37662e8126814b 0x1462003c39d000d 0x37408a40eb8252 0x3f607e89348253) (w 0x24d2039c0731269 0x4dc49a413f827e 0x4f609e8934826f 0x24d20a6c3431269)) (q (w 0xd2449a4151868e 0x5560c6893482a7 0x24d2074c0e91269 0x6ac49a40f181e2) (w 0x5662ae8c6a82af 0x24d20adcc551269 0x2c449a41619442 0x39607289348163))) (q (q (w 0x24d205dc0bb1269 0x31449a415f82be 0x5a615c8934818b 0x24d2046c55d0119) (w 0x58c49a4087810e 0x446088893482c7 0x24d2055c0ab1269 0x5f449a400d801a)) (q (w 0x45e08b893482d7 0x24d208cc1191269 0x5c49a411d823a 0x1ee076807a802f) (w 0x191a014c0290185 0x19b42bd80cb025a 0x21d408c80bd061a 0x19c4756800f0042)))) (q (q (q (w 0x554073800d00b2 0x1ec07240598fc2 0x3f43438937022e 0x1ec02c86b480f7) (w 0x340a02cc15101ce 0x1024336849b019e 0x1f8475e802110ea 0x1643388ead1982)) (q (w 0x1ac31d8c3a80b3 0x1ad40c4805900d7 0x1ee06080599ca6 0x534039802901fd) (w 0x19b2014c07b0222 0x8415b830d1cce 0x40078ead1982 0x16403dc1230fc2))) (q (q (w 0x1b94269803280b3 0x330406781a7131e 0x1d9424d8409072e 0x2bc0208c3b00aa) (w 0x16400f818900f2 0x4a200fc6b50052 0x1514014c021001a 0x34c03e8e53003e)) (q (w 0x9c06089ae803f 0x44407d8105014a 0x7c013c02101ce 0x10604681ba8067) (w 0x2ce202ac0cd0239 0xd8449f804902ba 0x1b2c35e89850e06 0x1bc41a8834f0a92))))) (q (q (q (q (w 0x184c37680390df6 0x3c1868001056e 0xe624d8875072e 0x1f6400e86f11271) (w 0x2b5c27084e90816 0x264050809d0072 0x15409b813f010e 0xe5c24d80410f82)) (q (w 0x3ab475e88750fc2 0xcc00980210cda 0x1ad400f80170c82 0x5ac0ac401d9ca6) (w 0xbc040809d0067 0x394c0bd80170176 0x5e069801f003a 0x151400ec0291ca5))) (q (q (w 0x35a200bc017003f 0x322c4b985fd0e4a 0x19b415b830d15ba 0x3c43a86711d5a) (w 0x2b466087e10002 0x1f47298155002e 0x2a2024c07b02a2 0x1660bd80e3012a)) (q (w 0x5ec01880250151 0x62403880591ca6 0x72012c049002e 0x96012801101e6) (w 0x42c40f4027804e 0x15402287c08093 0x19c4756830d0af6 0x1f8400788751d7a)))) (q (q (q (w 0x9c01280210cda 0x2e0c3e0405580fa 0x3ab4186857b008a 0x21d475e80870ce2) (w 0x19b400b87e1001e 0x15409f80270042 0x26200bc07d004a 0x7400b402580b6)) (q (w 0x5600a80d30a8a 0x5200bc69f06b9 0x8c3e6401d9872 0xc3c0b2402383ae) (w 0x52013c14f0942 0x4cc0b0404580ea 0x4c404040558102 0x1fac3b740598112))) (q (q (w 0x5142eb405b9b66 0xaa03ac71d0842 0xae03880a9013e 0x1ee3b7830b101d) (w 0x221203bc0771419 0x1dbc4078077000a 0x5401082c7008a 0x6203ec01d0a2e)) (q (w 0x16c35d897300d2 0x1dbc407807b0086 0xb1c022887d0fa6 0x145c00a807d0042) (w 0x3af200cccc1003a 0x21bc020401d808a 0x1efc01e87c3000a 0x2b433682c700ee)))))))) (q (q (q (q (q (q (w 0x1d8c00a80130c82 0x329a022cca70f52 0x1c405480d70056 0x743d6804502f6) (w 0xba00cc0d30032 0x47a00ec17b0176 0x56c0404045826e 0x1de063807680d3)) (q (w 0xcca03ec775102a 0x38426180b90166 0x28dc41240958042 0x1bd418589df103a) (w 0xa0424e86cf0292 0x30bc61287830812 0x19b400e8095184e 0x5400780190042))) (q (q (w 0x1dbc03b880e812b 0x3394338807d0292 0x140c010866d003a 0x3c00c8015012a) (w 0x261437880ea80ef 0x10ec029849301aa 0x19b405c81150666 0xb401f819280fb)) (q (w 0x30c43c1830b018e 0x440af8c8700fa 0x3c010801d0cda 0xfe00c8077000a) (w 0xeec0a384570125 0x147458b863b0c5e 0x1b0c08181010a32 0x1aec4b9867b12aa)))) (q (q (q (w 0x220c02180c700b6 0x21f43b7880f00f6 0x743368015007e 0x1dc002800f0042) (w 0x10ec08a403f8032 0x1aec3738475185e 0x31c185839705e6 0x21ec40a8c13116a)) (q (w 0x84336803f0eea 0x540088005190e 0x10201fc077001e 0x1f8475e87c1072e) (w 0x1904002804190ea 0x747568e530026 0x1dc01f80210cda 0xadc749403f8032))) (q (q (w 0x130403f81268087 0x54077805b806a 0x1de01f8e530022 0xfc03b803d1ca5) (w 0x19c402187c0807f 0x19b4756802d805a 0x10e00780150042 0x3c00c80bb0049)) (q (w 0x96021801982f6 0x8433680411d59 0x9400980050c82 0x34c00c8e53007e) (w 0x962a280aa8033 0x1dac4248097108d 0x9a4429403f8f5a 0x1dac4058851109a))))) (q (q (q (q (w 0x22c0b785e68083 0x1eec3bc847108a2 0x371410188dd030a 0x8c02482f105e6) (w 0x25cc4c289030cf2 0x1b0c36286850d46 0x1041638281125a 0x28a011c66d0a06)) (q (w 0x14c5fd8d150a7a 0x31405c83330456 0x10e261801907e2 0xd4042804f0135) (w 0x38402180f5038e 0xd600c85bb0042 0x207c40a81711045 0x4c00a88170ece))) (q (q (w 0xb1c336803f005a 0x3140108035002a 0x133201fc01907e2 0x4e407a8065000e) (w 0x642dd8035007e 0x3a406e40078042 0x151401ac125022a 0x2d0a01fc021000e)) (q (w 0x9f4615845105ba 0x1284046802704f6 0x238c46a8593002e 0x207c3be88c50fd2) (w 0x140c02080230f7e 0x190400a8007007e 0xfc406280210cda 0x42003c0130032)))) (q (q (q (w 0x5e00c80138b6e 0xc0154007800e 0xe72980070a2e 0x54010802d0cd9) (w 0x3ab2003c017001e 0x6400383f1018a 0x46c4db8040800f 0x5405d802f083e)) (q (w 0xc00c83f1018a 0x30cc003807902f6 0x2db403a8a4c802f 0x5c0bd80bb00da) (w 0x640018007003a 0x2ec0288b6c8047 0x1c00e801702f6 0x62401180190006))) (q (q (w 0x59c00d873a8007 0x33c031874f0b2a 0x2d400740078cda 0x2b7473389730f3e) (w 0x174030866d056e 0x31dc02f80f708ba 0x15c0a183050b1a 0x49c75d83eb014e)) (q (w 0x394c00a800301c2 0x2c02680f8802f 0x161c01b80e100ce 0x2e00b8e530006) (w 0x3a409484b90075 0x5e0018125022a 0x2e756800b003d 0x330200bc545002d)))))) (q (q (q (q (q (w 0x18f4583400b8016 0x126c35d897312aa 0xc3433682b715ba 0x1f8401080010d6a) (w 0x394c756800b001e 0x2e03580d31982 0xc086893d0029 0x6f401840198016)) (q (w 0xa4003401b8006 0x642a280ad1d5a 0xc00a810d0036 0x1e6608e530016) (w 0x5ec03880311ca5 0x34c00380030016 0x19c409a8ebc800f 0x5400885bb0d6a))) (q (q (w 0x2e002800f1ca6 0x2e4c20181070ca5 0x1b2475e89550b76 0x2a1c4968149017e) (w 0x19b4186849b0502 0x8475687e10ce2 0xadc00680150d6a 0x2c003800f0002)) (q (w 0x69405d400b800a 0x2840198054801b 0x20c01080bb01b6 0x1c001800b02f6) (w 0x6605d80da8017 0xa00bc00b002d 0x78c095401d8276 0xa00fc13f00e6)))) (q (q (q (w 0x3440ef400d801a 0x1cc001808902a6 0x20409f80868047 0x1c00181ad0142) (w 0x3ab415b8752804f 0xa600087e10192 0x5c013877f001e 0x8a007c00b002a)) (q (w 0x394a00bc01f00b2 0xcc00e400f801e 0x1c001800f0142 0x1c007817b0032) (w 0x5c65b8002801f 0x1c00180b10142 0x660238034802f 0x151400c806f0029))) (q (q (w 0xe200cc0170016 0x1ad404c827f0012 0x1f8475e8ead0052 0x19b45208007001a) (w 0x2c00b80190042 0x260078013002a 0x2e014827f1ddd 0x5c004804501b5)) (q (w 0xf40774009800e 0x3600a805b0022 0x3e0d88b8300d1 0xadc186808f150d) (w 0x3c00087e11d5a 0x43400a80050efe 0x240018109001a 0x2c5204001800e))))) (q (q (w 0x434084800d0002 0xc0038009002a 0x52c0a040019ca6 0x6c0868001001e) (w 0x1600380090006 0x484050801f1499 0x4ba005c0210006 0x3c0ab80b70c62)) (q (w 0x4002800b0006 0x92000c0070012 0x86406f8113021e 0x4fc09e804b02c6) (w 0x3c40b482ff0386 0x1c000875b01b2 0x4881890006 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h59 h61 h94 h95 h109 h117 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574681 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4025,(R u1 Z9 1),(R u1 Z9 1)⟩,Z926,(R Z2010 u71 71),Z2992⟩,⟨⟨(R Z402 u71 71),Z4108,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1191,Z2207,Z3449⟩,⟨Z588,(R (R Z1392 u95 95) u123 123),(R Z2377 u109 109),Z3773⟩,⟨Z780,(R u98 Z1731 98),Z2664,Z3938⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4047,(R u65 Z116 65),(R u65 Z116 65)⟩,Z970,Z2046,Z3112⟩,⟨⟨(R u65 Z441 65),(R Z4125 u109 109),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1223,Z2233,Z3525⟩,⟨Z617,Z1429,Z2462,Z3849⟩,⟨Z796,Z1780,Z2699,Z3959⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4066,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1048,Z2080,Z3177⟩,⟨⟨Z513,(R Z4143 u117 117),Z513,Z513⟩,Z1265,Z2266,Z3613⟩,⟨(R Z666 u109 109),Z1490,(R Z2537 u117 117),Z3900⟩,⟨Z818,(R u98 Z1827 98),(R Z2855 u117 117),Z3978⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4085,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1129,(R u98 Z2154 98),Z3321⟩,⟨⟨Z548,(R Z4161 u117 117),Z548,Z548⟩,(R u82 Z1316 82),Z2333,Z3716⟩,⟨(R Z723 u94 94),(R (R Z1631 u31 31) u64 64),Z2623,Z3918⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1936 98),(R Z2911 u128 128),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4034,(R u65 Z26 65),(R u65 Z26 65)⟩,Z949,Z2019,Z3003⟩,⟨⟨Z406,Z4112,Z406,Z406⟩,Z1202,(R Z2217 u123 123),Z3463⟩,⟨Z597,Z1399,(R u127 Z2418 127),Z3792⟩,⟨Z784,(R u98 Z1737 98),Z2679,Z3944⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4052,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z997 82),Z2053,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),(R Z4129 u109 109),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1227,Z2250,Z3543⟩,⟨Z621,Z1436,Z2468,Z3861⟩,⟨Z806,Z1791,Z2755,Z3964⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4070,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1072 u117 117),(R Z2112 u109 109),Z3220⟩,⟨⟨Z524,Z4147,Z524,Z524⟩,Z1274,Z2270,Z3618⟩,⟨Z692,(R (R Z1498 u94 94) u125 125),(R u34 (R u18 Z2561 18) 34),Z3905⟩,⟨Z822,(R u98 Z1837 98),(R (R Z2881 u55 55) u64 64),Z3984⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4093 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1159,(R u98 Z2161 98),Z3328⟩,⟨⟨Z555,Z4166,Z555,Z555⟩,(R u82 Z1329 82),Z2342,Z3724⟩,⟨Z754,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2633,Z3924⟩,⟨(R u82 Z901 82),(R u98 Z1944 98),Z2922,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4039,(R u65 Z30 65),(R u65 Z30 65)⟩,Z953,Z2029,Z3016⟩,⟨⟨(R u1 Z420 1),Z4117,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1212,(R Z2222 u123 123),Z3488⟩,⟨Z608,Z1413,(R Z2430 u109 109),Z3823⟩,⟨Z788,(R u98 (R Z1745 u66 66) 98),Z2683,Z3949⟩⟩,⟨⟨⟨Z172,Z4056,Z172,Z172⟩,(R u82 Z1007 82),Z2057,(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z486,Z4133,Z486,Z486⟩,Z1232,Z2255,Z3560⟩,⟨Z643,Z1440,Z2476,Z3866⟩,⟨Z810,Z1795,(R Z2802 u117 117),Z3969⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4075,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1087 18),(R u34 Z2125 34),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨Z539,Z4152,Z539,Z539⟩,Z1285,(R u61 Z2282 61),Z3635⟩,⟨Z704,Z1514,(R u98 (R u82 Z2587 82) 98),Z3909⟩,⟨Z827,(R u98 Z1841 98),Z2895,Z3992⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4098,(R u7 Z318 7),(R u7 Z318 7)⟩,(R Z1177 u95 95),(R (R Z2193 u47 47) u59 59),Z3339⟩,⟨Z559,(R (R Z1364 u31 31) u59 59),Z2354,Z3758⟩,⟨(R Z772 u71 71),(R u34 (R u1 Z1669 1) 34),(R Z2642 u123 123),Z3929⟩,⟨(R u82 Z907 82),Z1958,Z2958,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4043,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z963,Z2041,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4121,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1216,Z2228,Z3495⟩,⟨Z613,Z1425,(R (R Z2458 u47 47) u64 64),Z3830⟩,⟨Z792,Z1769,Z2693,Z3954⟩⟩,⟨⟨⟨Z185,Z4061,Z185,Z185⟩,(R u82 Z1011 82),Z2063,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z498,Z4137,Z498,Z498⟩,Z1238,Z2259,Z3577⟩,⟨Z650,Z1444,(R Z2486 u128 128),Z3895⟩,⟨Z814,(R u34 Z1803 34),(R u127 Z2841 127),Z3974⟩⟩,⟨⟨⟨Z283,Z4080,Z283,Z283⟩,(R u82 Z1114 82),(R u34 Z2137 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z544,Z4157,Z544,Z544⟩,(R u18 Z1297 18),(R u61 Z2295 61),Z3651⟩,⟨Z719,Z1606,(R (R Z2616 u55 55) u59 59),Z3914⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1903 u109 109) u117 117),(R Z2906 u128 128),(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z392,(R Z4104 u109 109),Z392,Z392⟩,Z1182,Z2200,Z3434⟩,⟨Z563,Z1370,Z2370,Z3763⟩,⟨(R (R Z776 u71 71) u95 95),(R u98 (R u65 Z1695 65) 98),Z2647,Z3934⟩,⟨(R u82 Z914 82),(R Z2006 u71 71),(R Z2962 u123 123),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4027,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z935,Z2011,Z2995⟩,⟨⟨(R Z403 u71 71),(R Z4109 u117 117),(R Z403 u71 71),(R Z403 u71 71)⟩,Z1192,Z2209,Z3452⟩,⟨Z590,(R (R Z1393 u95 95) u123 123),(R Z2380 u109 109),Z3784⟩,⟨Z781,(R u98 Z1732 98),Z2670,Z3939⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4048,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z971 18),Z2047,Z3113⟩,⟨⟨(R u65 Z443 65),(R Z4126 u109 109),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1224,Z2235,Z3536⟩,⟨Z618,Z1430,Z2463,Z3854⟩,⟨Z797,Z1781,(R u61 Z2705 61),Z3960⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4067,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1051,Z2089,(R u61 Z3183 61)⟩,⟨⟨Z518,(R Z4144 u117 117),Z518,Z518⟩,Z1267,Z2267,Z3614⟩,⟨Z671,(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2539 u117 117),Z3901⟩,⟨Z819,(R u98 Z1828 98),Z2859,Z3979⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4086,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u7 Z1135 7),(R u98 Z2157 98),Z3324⟩,⟨⟨Z550,Z4163,Z550,Z550⟩,(R u82 Z1322 82),Z2338,Z3719⟩,⟨Z724,Z1649,Z2627,Z3919⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1937 98),Z2912,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4035,(R u65 Z27 65),(R u65 Z27 65)⟩,Z950,Z2020,Z3004⟩,⟨⟨(R u1 Z411 1),Z4113,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1205,(R Z2219 u123 123),Z3464⟩,⟨Z598,Z1400,(R u127 Z2425 127),Z3794⟩,⟨Z785,(R u98 Z1739 98),Z2680,Z3945⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4053,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z998 82),Z2054,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u65 Z450 65),(R Z4130 u109 109),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1228,Z2252,Z3547⟩,⟨Z622,Z1437,Z2470,Z3862⟩,⟨Z807,Z1792,Z2793,Z3965⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4072,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1075 u117 117),(R Z2115 u109 109),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z525,Z4148,Z525,Z525⟩,Z1277,Z2271,Z3619⟩,⟨Z698,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3906⟩,⟨Z823,(R u98 Z1838 98),(R (R Z2883 u55 55) u64 64),Z3986⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4094 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1162,(R u98 Z2163 98),Z3333⟩,⟨⟨Z556,Z4167,Z556,Z556⟩,(R u82 Z1334 82),Z2343,Z3741⟩,⟨Z757,(R (R Z1657 u95 95) u128 128),Z2636,Z3925⟩,⟨(R u82 Z902 82),(R u98 Z1948 98),Z2946,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4040 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,Z960,Z2031,Z3017⟩,⟨⟨(R u1 Z421 1),Z4118,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1213,Z2223,Z3489⟩,⟨Z610,Z1421,Z2435,Z3826⟩,⟨Z789,Z1746,Z2690,Z3950⟩⟩,⟨⟨⟨Z175,Z4058,Z175,Z175⟩,(R u82 Z1008 82),Z2058,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z488,Z4134,Z488,Z488⟩,Z1233,Z2256,Z3561⟩,⟨Z645,Z1441,(R Z2482 u128 128),Z3868⟩,⟨Z811,Z1796,(R Z2804 u117 117),Z3970⟩⟩,⟨⟨⟨Z247,Z4077,Z247,Z247⟩,(R u82 Z1103 82),(R u34 Z2131 34),(R (R Z3228 u94 94) u125 125)⟩,⟨⟨Z541,(R Z4153 u117 117),Z541,Z541⟩,Z1286,(R u61 Z2284 61),Z3639⟩,⟨Z706,Z1515,Z2594,Z3911⟩,⟨Z828,Z1850,Z2897,Z3993⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4100,(R u7 Z319 7),(R u7 Z319 7)⟩,(R (R Z1179 u71 71) u95 95),(R (R Z2195 u47 47) u59 59),Z3341⟩,⟨Z560,(R (R Z1366 u31 31) u59 59),Z2367,Z3760⟩,⟨(R Z773 u95 95),(R u98 (R u65 Z1689 65) 98),(R Z2644 u123 123),(R Z3930 u109 109)⟩,⟨(R u82 Z909 82),(R u7 Z1965 7),(R (R Z2959 u123 123) u125 125),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4044,(R u1 Z92 1),(R u1 Z92 1)⟩,Z964,Z2042,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4122,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1217,Z2229,Z3496⟩,⟨Z614,Z1426,(R (R Z2459 u47 47) u64 64),Z3831⟩,⟨Z793,Z1777,Z2694,Z3955⟩⟩,⟨⟨⟨Z186,Z4062,Z186,Z186⟩,(R u82 Z1012 82),Z2064,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨(R Z509 u66 66),Z4138,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1248,Z2261,Z3578⟩,⟨Z652,Z1445,(R Z2487 u128 128),Z3896⟩,⟨Z815,(R u34 Z1812 34),(R u127 Z2849 127),Z3975⟩⟩,⟨⟨⟨Z287,Z4082,Z287,Z287⟩,(R u82 Z1115 82),(R u98 Z2145 98),Z3317⟩,⟨⟨Z545,(R Z4158 u117 117),Z545,Z545⟩,(R u18 Z1305 18),(R Z2298 u47 47),Z3680⟩,⟨(R Z720 u94 94),Z1617,(R (R Z2619 u55 55) u59 59),Z3915⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,(R Z2907 u128 128),(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z395,Z4105,Z395,Z395⟩,Z1184,Z2201,Z3437⟩,⟨Z564,Z1375,Z2371,Z3764⟩,⟨Z777,(R u34 Z1720 34),Z2652,(R Z3935 u117 117)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2007 u71 71),(R (R Z2964 u123 123) u125 125),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4029 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,Z940,Z2013,Z2997⟩,⟨⟨(R Z404 u71 71),Z4110,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1197,Z2211,Z3460⟩,⟨Z593,Z1394,(R u127 Z2414 127),Z3787⟩,⟨Z782,(R u98 Z1735 98),Z2673,Z3940⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4049,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z982 18),Z2051,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z4127 u109 109),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1225,Z2240,Z3539⟩,⟨Z619,Z1432,Z2465,Z3858⟩,⟨Z804,Z1789,(R u61 Z2717 61),Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4068,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1057,Z2093,(R u61 Z3184 61)⟩,⟨⟨Z519,Z4145,Z519,Z519⟩,Z1268,Z2268,Z3616⟩,⟨Z681,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3902⟩,⟨Z820,(R u98 Z1829 98),Z2878,Z3980⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4090,(R u7 Z309 7),(R u7 Z309 7)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2158 98),Z3325⟩,⟨⟨Z551,Z4164,Z551,Z551⟩,(R u82 Z1323 82),Z2339,Z3721⟩,⟨(R (R Z747 u31 31) u47 47),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2630,Z3921⟩,⟨(R u18 Z890 18),(R u98 Z1942 98),(R u61 Z2918 61),(R Z4007 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4037,(R u65 Z28 65),(R u65 Z28 65)⟩,Z951,Z2021,Z3013⟩,⟨⟨(R u1 Z414 1),(R Z4114 u109 109),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1210,(R Z2220 u123 123),Z3465⟩,⟨Z605,Z1401,(R u127 Z2427 127),Z3799⟩,⟨Z786,(R u98 Z1740 98),Z2681,Z3946⟩⟩,⟨⟨⟨Z141,Z4054,Z141,Z141⟩,(R u82 Z999 82),Z2055,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨(R u65 Z452 65),(R Z4131 u109 109),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1230,Z2253,Z3553⟩,⟨Z628,Z1438,Z2472,Z3863⟩,⟨Z808,Z1793,Z2794,Z3966⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4073,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1076,Z2117,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨Z529,Z4150,Z529,Z529⟩,Z1280,Z2273,Z3620⟩,⟨Z701,Z1503,(R u98 (R u82 Z2583 82) 98),Z3907⟩,⟨Z825,(R u98 Z1839 98),(R (R Z2884 u55 55) u64 64),Z3987⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4096,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1168,Z2170,Z3335⟩,⟨Z557,Z1341,Z2344,Z3745⟩,⟨Z763,(R u34 (R u1 Z1663 1) 34),Z2639,Z3927⟩,⟨(R u82 Z903 82),(R u98 Z1949 98),Z2947,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4041,(R u65 Z32 65),(R u65 Z32 65)⟩,Z961,Z2039,Z3071⟩,⟨⟨(R u1 Z423 1),(R Z4119 u117 117),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1214,Z2224,Z3491⟩,⟨Z611,Z1423,Z2446,Z3828⟩,⟨Z790,Z1754,Z2691,(R Z3951 u109 109)⟩⟩,⟨⟨⟨Z176,Z4059,Z176,Z176⟩,(R u82 Z1009 82),Z2059,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z491,Z4135,Z491,Z491⟩,Z1234,Z2257,Z3572⟩,⟨Z646,Z1442,(R Z2484 u128 128),Z3875⟩,⟨Z812,Z1799,(R u127 Z2837 127),(R Z3971 u109 109)⟩⟩,⟨⟨⟨Z275,Z4078,Z275,Z275⟩,(R u82 Z1108 82),(R u34 Z2134 34),(R (R Z3229 u94 94) u128 128)⟩,⟨⟨Z542,Z4154,Z542,Z542⟩,Z1288,(R u61 Z2286 61),Z3641⟩,⟨Z715,Z1516,Z2604,Z3912⟩,⟨(R u18 (R u1 Z833 1) 18),Z1854,Z2898,Z3994⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4101,(R u7 Z320 7),(R u7 Z320 7)⟩,(R (R Z1180 u71 71) u95 95),(R (R Z2196 u47 47) u59 59),Z3351⟩,⟨Z561,(R (R Z1367 u31 31) u59 59),Z2368,Z3761⟩,⟨(R (R Z774 u71 71) u95 95),(R u98 (R u65 Z1692 65) 98),(R Z2645 u123 123),Z3931⟩,⟨(R u82 Z910 82),(R (R Z1979 u47 47) u55 55),(R (R Z2960 u123 123) u125 125),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4045 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z966,Z2043,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4123,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1218,Z2230,Z3500⟩,⟨Z615,Z1427,(R (R Z2460 u47 47) u64 64),Z3832⟩,⟨Z794,Z1778,Z2696,(R Z3956 u117 117)⟩⟩,⟨⟨⟨Z187,Z4063,Z187,Z187⟩,Z1021,Z2076,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨(R Z510 u66 66),Z4139,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1260,Z2262,Z3579⟩,⟨Z656,Z1446,Z2488,Z3897⟩,⟨Z816,(R u34 Z1813 34),(R u127 Z2850 127),(R Z3976 u117 117)⟩⟩,⟨⟨⟨Z288,(R Z4083 u109 109),Z288,Z288⟩,(R u82 Z1121 82),(R u98 Z2148 98),Z3318⟩,⟨⟨Z546,(R Z4159 u117 117),Z546,Z546⟩,(R u18 Z1306 18),Z2329,Z3684⟩,⟨(R Z721 u94 94),(R (R Z1629 u31 31) u64 64),(R (R Z2620 u55 55) u59 59),Z3916⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1916 34),(R Z2909 u128 128),Z3999⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4106,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1187,Z2203,Z3439⟩,⟨Z565,(R (R Z1389 u95 95) u123 123),Z2374,Z3765⟩,⟨Z778,(R u34 (R Z1729 u2 2) 34),Z2655,Z3936⟩,⟨Z917,(R Z2008 u71 71),Z2965,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4030,(R u65 Z25 65),(R u65 Z25 65)⟩,Z948,Z2016,Z2998⟩,⟨⟨Z405,Z4111,Z405,Z405⟩,Z1200,Z2214,Z3462⟩,⟨Z594,Z1395,(R u127 Z2416 127),Z3789⟩,⟨Z783,(R u98 Z1736 98),Z2678,Z3942⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4050,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z983 18),Z2052,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z447 65),(R (R Z4128 u109 109) u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1226,Z2242,Z3540⟩,⟨Z620,Z1433,Z2466,Z3860⟩,⟨Z805,Z1790,Z2753,Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4069 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1063,Z2106,(R u61 Z3187 61)⟩,⟨⟨Z522,Z4146,Z522,Z522⟩,Z1273,Z2269,Z3617⟩,⟨Z690,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3903⟩,⟨Z821,(R u98 Z1836 98),(R (R Z2880 u55 55) u64 64),Z3982⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4092,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1156,(R u98 Z2160 98),Z3327⟩,⟨⟨Z554,Z4165,Z554,Z554⟩,(R u82 Z1328 82),Z2341,Z3722⟩,⟨Z751,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2632,Z3923⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1943 98),(R u61 Z2919 61),(R Z4008 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4038,(R u65 Z29 65),(R u65 Z29 65)⟩,Z952,Z2025,Z3015⟩,⟨⟨(R u1 Z415 1),Z4115,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1211,(R Z2221 u123 123),Z3467⟩,⟨Z607,Z1404,(R u127 Z2428 127),Z3800⟩,⟨Z787,(R u98 Z1742 98),Z2682,Z3948⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4055 u109 109),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1000 82),Z2056,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z471,(R Z4132 u109 109),Z471,Z471⟩,Z1231,Z2254,Z3559⟩,⟨Z634,Z1439,Z2474,Z3864⟩,⟨Z809,Z1794,Z2799,Z3968⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4074 u117 117),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1081 18),(R u34 Z2122 34),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨Z531,Z4151,Z531,Z531⟩,Z1282,Z2275,Z3632⟩,⟨Z702,Z1512,(R u98 (R u82 Z2586 82) 98),(R Z3908 u109 109)⟩,⟨Z826,(R u98 Z1840 98),Z2889,Z3988⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4097,(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R Z1176 u71 71) u95 95),(R (R Z2191 u47 47) u59 59),Z3337⟩,⟨Z558,(R (R Z1363 u31 31) u59 59),Z2345,Z3756⟩,⟨(R (R Z771 u71 71) u95 95),(R u34 (R u1 Z1668 1) 34),(R Z2641 u123 123),Z3928⟩,⟨(R u82 Z906 82),(R u98 Z1950 98),Z2948,Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4042,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z962,Z2040,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4120,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1215,Z2226,Z3493⟩,⟨Z612,Z1424,(R (R Z2456 u47 47) u64 64),Z3829⟩,⟨Z791,Z1763,Z2692,Z3952⟩⟩,⟨⟨⟨Z184,(R Z4060 u117 117),Z184,Z184⟩,(R u82 Z1010 82),Z2060,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z497,(R Z4136 u117 117),Z497,Z497⟩,Z1235,Z2258,Z3575⟩,⟨Z647,Z1443,(R Z2485 u128 128),Z3881⟩,⟨Z813,(R u34 Z1801 34),(R u127 Z2840 127),Z3972⟩⟩,⟨⟨⟨Z276,Z4079,Z276,Z276⟩,(R u82 Z1109 82),(R u34 Z2135 34),(R u127 Z3260 127)⟩,⟨⟨Z543,Z4156,Z543,Z543⟩,(R u18 Z1293 18),(R u61 Z2293 61),Z3649⟩,⟨(R Z718 u94 94),Z1525,(R (R Z2615 u55 55) u59 59),(R Z3913 u117 117)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1866,Z2901,Z3996⟩⟩,⟨⟨⟨Z353,Z4103,Z353,Z353⟩,(R (R Z1181 u71 71) u95 95),Z2197,Z3352⟩,⟨Z562,Z1369,Z2369,Z3762⟩,⟨(R (R Z775 u71 71) u95 95),(R u98 (R u65 Z1694 65) 98),(R Z2646 u123 123),Z3933⟩,⟨(R u82 Z912 82),Z2005,(R (R Z2961 u123 123) u125 125),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4046,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z967,Z2045,Z3111⟩,⟨⟨(R u65 Z440 65),(R Z4124 u109 109),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1222,Z2231,Z3524⟩,⟨Z616,Z1428,(R Z2461 u64 64),Z3848⟩,⟨Z795,Z1779,Z2697,Z3957⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4064,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1023,Z2077,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,Z1262,Z2265,Z3602⟩,⟨Z658,Z1447,Z2513,Z3899⟩,⟨Z817,(R u98 Z1826 98),(R u127 Z2852 127),Z3977⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4084 u109 109),(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1126 u94 94),(R u98 Z2151 98),Z3319⟩,⟨⟨Z547,(R Z4160 u117 117),Z547,Z547⟩,(R u18 Z1308 18),Z2332,Z3706⟩,⟨(R Z722 u94 94),(R (R Z1630 u31 31) u64 64),Z2621,Z3917⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1932 98),(R Z2910 u128 128),Z4000⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4107,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1190,Z2205,Z3445⟩,⟨Z586,(R (R Z1390 u95 95) u123 123),Z2375,Z3771⟩,⟨Z779,(R u98 Z1730 98),Z2656,Z3937⟩,⟨Z922,(R Z2009 u71 71),Z2990,(R Z4024 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
