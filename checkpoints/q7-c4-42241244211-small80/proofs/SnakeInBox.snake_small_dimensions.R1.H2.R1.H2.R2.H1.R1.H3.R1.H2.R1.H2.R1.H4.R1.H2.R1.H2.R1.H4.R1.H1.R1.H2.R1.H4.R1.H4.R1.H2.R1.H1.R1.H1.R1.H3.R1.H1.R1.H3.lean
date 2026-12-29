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
private def s2576210 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 117659421818926) (lf 548875) (lf 548875)) (lf 7315267629) (lf 62128917192781) (lf 7718199347)) (node (node (lf 7674638256168252833928) (lf 16107044931) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 133603213598867) (lf 122609976631495) (lf 3293443)) (node (lf 10537361547) (lf 9150449853405299277976) (lf 1008927826794610844) (lf 3375457)) (node (lf 1466531) (lf 118211393151111) (lf 128108608430249) (lf 105563317338136))) (node (node (node (lf 10134560903) (lf 12214550582) (lf 10134560903) (lf 10134560903)) (lf 130853696299178) (lf 132506252353737) (lf 134706483601589)) (node (node (lf 117108525703317) (lf 138552290541646) (lf 117108525703317) (lf 117108525703317)) (lf 12416622741) (lf 66526963769429) (lf 3326245)) (node (lf 10805797015) (lf 68723839311925) (lf 12986944727638820388896) (lf 3178861)) (node (lf 30239724199943) (lf 14564335817) (lf 130857723248810) (lf 102265050841116))) (node (node (node (lf 900812294115631238) (lf 12483076154) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030849709) (lf 133604958691475) (lf 136905641107641)) (node (node (lf 14429659287) (lf 16912449626) (lf 14429659287) (lf 14429659287)) (lf 101167352037526) (lf 123709622395033) (lf 3506487)) (node (lf 53330676293661) (lf 1597507) (lf 827491) (lf 3424633)) (node (lf 8486285992611741450374) (lf 7315497035) (lf 139104127393965) (lf 12214255651))) (node (node (node (lf 3154255883) (lf 131954281152576) (lf 3154255883) (lf 3154255883)) (lf 8855234388183685070992) (lf 14832836821) (lf 8389566525)) (node (node (lf 101715094462613) (lf 16913309820) (lf 101715094462613) (lf 101715094462613)) (lf 106115288719529) (lf 51133398294557) (lf 3490121)) (node (lf 106113677893785) (lf 1876169) (lf 131407143526567) (lf 13087408144)) (node (lf 15637749897) (lf 1504246261309063238) (lf 1657386792259289136) (lf 1876131)))) (node (node (node (node (lf 1335431) (lf 15369355310) (lf 1335431) (lf 1335431)) (lf 11879686285) (lf 123709085573325) (lf 133605898215603)) (node (node (lf 10134659219) (lf 16643981379) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 999917878962176150) (lf 3482023)) (node (lf 12550627475) (lf 102816351084699) (lf 15101321431) (lf 3514795)) (node (lf 1384611) (lf 7896134315035445444742) (lf 136904835670185) (lf 117657945423896))) (node (node (node (lf 13355901063) (lf 126456051843126) (lf 13355901063) (lf 13355901063)) (lf 35737416622125) (lf 8855446076609906966728) (lf 9298276040563618513076)) (node (node (lf 1237015) (lf 126458199326806) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 136903762043093) (lf 3244331)) (node (lf 10738679958) (lf 95509714816837451367415836) (lf 123709890961569) (lf 3285391)) (node (lf 100617059377319) (lf 14564270217) (lf 1941613) (lf 113260167282716))) (node (node (node (lf 614411) (lf 133053390143546) (lf 614411) (lf 614411)) (lf 106114751783057) (lf 1744981) (lf 136905573990584)) (node (node (lf 12282159251) (lf 131956428636256) (lf 12282159251) (lf 12282159251)) (lf 31339772813337) (lf 8265118743802991411352) (lf 3375425)) (node (lf 53330676293649) (lf 811075) (lf 1876195) (lf 3539321)) (node (lf 7046766631) (lf 14832738507) (lf 16175194319) (lf 12885426211))) (node (node (node (lf 5301985287) (lf 13825065027) (lf 5301985287) (lf 5301985287)) (lf 1466419) (lf 14832803989) (lf 139104664527069)) (node (node (lf 119309428007063) (lf 138553901154406) (lf 119309428007063) (lf 119309428007063)) (lf 136901614297257) (lf 53332555767837) (lf 3440975)) (node (lf 123708011454621) (lf 1026937276964864194) (lf 1071983720075411622) (lf 123154966773776)) (node (lf 102816082665643) (lf 999913480378728646) (lf 132507057856689) (lf 16241279011)))) (node (node (node (node (lf 1597579) (lf 136351119769646) (lf 1597579) (lf 1597579)) (lf 1433647) (lf 132505178595529) (lf 133605831098546)) (node (node (lf 12013723795) (lf 117661569302606) (lf 12013723795) (lf 12013723795)) (lf 4094107701) (lf 1777753) (lf 3244303)) (node (lf 121506840682651) (lf 12550750362) (lf 1827031) (lf 3309923)) (node (lf 1482921) (lf 5973352521) (lf 16040960227) (lf 126454038577176))) (node (node (node (lf 9740205152083120300038) (lf 138550679928886) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 62126769446959) (lf 1728595) (lf 2039929)) (node (node (lf 47832447000599) (lf 138552827412566) (lf 47832447000599) (lf 47832447000599)) (lf 1396146674501730326) (lf 123709622509721) (lf 3506479)) (node (lf 14899478678) (lf 1441187618913452064) (lf 1013431976714764448) (lf 3482023)) (node (lf 127005875314855) (lf 50033081278475) (lf 16175177933) (lf 15369207836))) (node (node (node (lf 13624500363) (lf 13087801408) (lf 13624500363) (lf 13624500363)) (lf 132504104607917) (lf 7852466261) (lf 1024091)) (node (node (lf 14429642887) (lf 15436914790) (lf 14429642887) (lf 14429642887)) (lf 31339772715033) (lf 6241869899) (lf 3522881)) (node (lf 15100813469) (lf 1859779) (lf 1892455) (lf 85771570872336)) (node (lf 12416524455) (lf 15906513101) (lf 1958063) (lf 1597603))) (node (node (node (lf 5436088337) (lf 737347) (lf 5436088337) (lf 5436088337)) (lf 100617462112403) (lf 1540279456911474710) (lf 16980476124)) (node (node (lf 6789122479188201341064) (lf 136355683172466) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614280857) (lf 139103322218709) (lf 3342675)) (node (lf 123708011454609) (lf 98530627489893313900199942) (lf 66527500755017) (lf 133050571571216)) (node (lf 102816082649227) (lf 1071978770998051014) (lf 1085498367919587504) (lf 16912449571)))) (node (node (node (node (lf 188423) (lf 12214362166) (lf 188423) (lf 188423)) (lf 131403519221927) (lf 132505178595473) (lf 136905641320661)) (node (node (lf 14161436819) (lf 126457662455886) (lf 14161436819) (lf 14161436819)) (lf 7852171285) (lf 66526963769431) (lf 3178789)) (node (lf 720662262378037388) (lf 35738222026797) (lf 1585320401323098192) (lf 3457383)) (node (lf 1876149) (lf 14027399367) (lf 15906463915) (lf 138548666662936))) (node (node (node (lf 92919001391241) (lf 113262180548666) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446953) (lf 50033618214931) (lf 1693419988130267192)) (node (node (lf 100615582834835) (lf 15435874394) (lf 100615582834835) (lf 100615582834835)) (lf 100617327796375) (lf 136904298930389) (lf 3326259)) (node (lf 35736342732825) (lf 12953518256) (lf 1859683) (lf 3309941)) (node (lf 127005338427527) (lf 13893197963) (lf 15906480301) (lf 136349911810076))) (node (node (node (lf 95118293082253) (lf 123158187999296) (lf 95118293082253) (lf 95118293082253)) (lf 132503030800529) (lf 14564368595) (lf 745531)) (node (node (lf 1253401) (lf 16242221170) (lf 1253401) (lf 1253401)) (lf 66524816023577) (lf 53332555817045) (lf 3293509)) (node (lf 12953329809) (lf 1679555) (lf 1612345298024710182) (lf 100065222246416)) (node (lf 11879653513) (lf 15906480269) (lf 1974385) (lf 737315))) (node (node (node (lf 936836693155217544) (lf 827459) (lf 936836693155217544) (lf 936836693155217544)) (lf 133602810945683) (lf 119311441748167) (lf 3162371)) (node (lf 7969822190145161576584) (lf 136901614182553) (lf 139103322218653) (lf 3490135)) (node (lf 417827) (lf 127008023060679) (lf 132506789404873) (lf 10939990040)) (node (lf 6862972516324592599178) (lf 53331750412361) (lf 1990771) (lf 105564793733166))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11677679662) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315365933) (lf 62128917192777) (lf 134706483716307)) (node (node (lf 3422724115) (lf 16107724912) (lf 3422724115) (lf 3422724115)) (lf 6863008549520194945170) (lf 118211661586583) (lf 3326211)) (node (lf 12550643867) (lf 1531963) (lf 1135030266232471708) (lf 3440993)) (node (lf 1859747) (lf 127007486173319) (lf 136905372803273) (lf 10201096216))) (node (node (node (lf 11208302727) (lf 123157516910646) (lf 11208302727) (lf 11208302727)) (lf 130853696299174) (lf 123709085524113) (lf 139104933028053)) (node (node (lf 117110136316053) (lf 14362034262) (lf 117110136316053) (lf 117110136316053)) (lf 16443187381) (lf 66526963769417) (lf 3162407)) (node (lf 14966595739) (lf 35738221912093) (lf 123710025212121) (lf 3244397)) (node (lf 56628540203047) (lf 15638077641) (lf 130857723052202) (lf 105563585773596))) (node (node (node (lf 900812294652502150) (lf 15369453626) (lf 900812294652502150) (lf 900812294652502150)) (lf 106114751783081) (lf 133605092909203) (lf 136904835801273)) (node (node (lf 100615582834823) (lf 15033213024) (lf 100615582834823) (lf 100615582834823)) (lf 100617260679318) (lf 136904298930329) (lf 3522871)) (node (lf 35736342700049) (lf 581699) (lf 860261) (lf 3449251)) (node (lf 8486322021408760414342) (lf 6241787981) (lf 9298240007367613317292) (lf 12215148598))) (node (node (node (lf 3154255879) (lf 133053792796736) (lf 3154255879) (lf 3154255879)) (lf 8855301943827497320592) (lf 16443449557) (lf 8389501021)) (node (node (lf 101715631349911) (lf 131956831289446) (lf 101715631349911) (lf 101715631349911)) (lf 106115288719513) (lf 51133398229021) (lf 3244363)) (node (lf 123705863938201) (lf 1745101) (lf 1071984270166999238) (lf 113259361976336)) (node (lf 8560118009301034123400) (lf 122609573945547) (lf 132507192074417) (lf 15436374118)))) (node (node (node (node (lf 1597575) (lf 126455514972206) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 132505178595533) (lf 134156727894226)) (node (node (lf 10403094675) (lf 16644595832) (lf 10403094675) (lf 10403094675)) (lf 4094074931) (lf 972895731106496662) (lf 3514795)) (node (lf 12550627467) (lf 102816283967642) (lf 15101321423) (lf 3539297)) (node (lf 1417379) (lf 8486430125394151096454) (lf 8855486620552901755048) (lf 10201284632))) (node (node (node (lf 13356032135) (lf 131953610063926) (lf 13356032135) (lf 13356032135)) (lf 62125695688749) (lf 8265082710607389065360) (lf 9150688575524852891828)) (node (node (lf 30238247673875) (lf 131955757547606) (lf 30238247673875) (lf 30238247673875)) (lf 31339772698647) (lf 119311441764505) (lf 3309867)) (node (lf 122056529363094) (lf 1581121) (lf 123709890896033) (lf 3375473)) (node (lf 96218610196615) (lf 15638012041) (lf 68727060930605) (lf 117658213859356))) (node (node (node (lf 11476770955) (lf 136351925076026) (lf 11476770955) (lf 11476770955)) (lf 132504104607919) (lf 6241820755) (lf 136904768684216)) (node (node (lf 14429642899) (lf 133055940280416) (lf 14429642899) (lf 14429642899)) (lf 35737953558569) (lf 9150562459341049888920) (lf 3440961)) (node (lf 10805813401) (lf 1630403) (lf 1908965) (lf 3187075)) (node (lf 3825606697) (lf 15906480331) (lf 16175194287) (lf 12886237248))) (node (node (node (lf 1216014781417340934) (lf 13826023502) (lf 1216014781417340934) (lf 1216014781417340934)) (lf 32439284424723) (lf 16443416725) (lf 139104597410012)) (node (node (lf 119309428007061) (lf 133057014022256) (lf 119309428007061) (lf 119309428007061)) (lf 136901614297241) (lf 68725987057741) (lf 3457359)) (node (lf 106113677861009) (lf 1630279) (lf 1908841) (lf 15369109520)) (node (lf 11745468587) (lf 1071971074416656582) (lf 132507057660081) (lf 16241680498)))) (node (node (node (node (lf 1335443) (lf 138550143057966) (lf 1335443) (lf 1335443)) (lf 3288719399) (lf 114912858284177) (lf 2007157)) (node (node (lf 14161207443) (lf 13825163342) (lf 14161207443) (lf 14161207443)) (lf 7852204085) (lf 53332287348821) (lf 3375385)) (node (lf 121506572230805) (lf 102816283967642) (lf 1827023) (lf 3342691)) (node (lf 1876137) (lf 5436416009) (lf 16040960171) (lf 131951596797976))) (node (node (node (lf 84122371432583) (lf 105565599039546) (lf 84122371432583) (lf 84122371432583)) (lf 62125695688721) (lf 50033618231379) (lf 66528306077753)) (node (node (lf 47832446984211) (lf 15033172058) (lf 47832446984211) (lf 47832446984211)) (lf 1396146124410372118) (lf 136903762043081) (lf 3522863)) (node (lf 14899429526) (lf 1441187618913386528) (lf 1013431976714698912) (lf 3506545)) (node (lf 127004935774343) (lf 12175256454401242972170) (lf 16175177901) (lf 126454307012636))) (node (node (node (lf 909820593553113227) (lf 113262583201856) (lf 909820593553113227) (lf 909820593553113227)) (lf 132503030833297) (lf 7852499029) (lf 1024059)) (node (node (lf 14429905047) (lf 16107044965) (lf 14429905047) (lf 14429905047)) (lf 66524279136281) (lf 6107586635) (lf 3547567)) (node (lf 10805780625) (lf 696397) (lf 1612345848116297798) (lf 9663963152)) (node (lf 11342766217) (lf 14027432077) (lf 16040911055) (lf 13825761358))) (node (node (node (lf 97317584773261) (lf 1597530) (lf 97317584773261) (lf 97317584773261)) (lf 133602945179827) (lf 1540279456911376406) (lf 139104597410012)) (node (node (lf 7969714099905612644488) (lf 138554706460786) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288604825) (lf 123709890928797) (lf 3359063)) (node (lf 8265006124671490523280) (lf 118211393167559) (lf 66528037642313) (lf 136349106503696)) (node (lf 12550791339) (lf 1712209) (lf 1085498367919390896) (lf 16912769148)))) (node (node (node (node (lf 319495) (lf 13087719478) (lf 319495) (lf 319495)) (lf 96768768688294) (lf 132506252353741) (lf 136905641320629)) (node (node (lf 86321931657363) (lf 131955220676686) (lf 86321931657363) (lf 86321931657363)) (lf 12416622771) (lf 53332287348761) (lf 3227941)) (node (lf 990879889489084564) (lf 35738222026781) (lf 1585320401323098144) (lf 3506535)) (node (lf 1026919682631073954) (lf 14564270279) (lf 16040878251) (lf 10940022812))) (node (node (node (lf 110511187435657) (lf 117660227125306) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446929) (lf 102158438020455122562727954) (lf 1693419988130136120)) (node (node (lf 118207768879251) (lf 16107044954) (lf 118207768879251) (lf 118207768879251)) (lf 828762948696850582) (lf 123709622493337) (lf 3359031)) (node (lf 53328528777241) (lf 12953518240) (lf 13060808269526108487714) (lf 3342709)) (node (lf 127005875298439) (lf 927853687049044106) (lf 139104396091597) (lf 138548935098396))) (node (node (node (lf 918820095555379338) (lf 12885729344) (lf 918820095555379338) (lf 918820095555379338)) (lf 132504104607889) (lf 14832804051) (lf 2072701)) (node (node (lf 48930482233367) (lf 16643981413) (lf 48930482233367) (lf 48930482233367)) (lf 106115288719541) (lf 53332555817037) (lf 3342661)) (node (lf 15100813457) (lf 1745091) (lf 131407277777123) (lf 102264245534736)) (node (lf 15637815465) (lf 1695823) (lf 1657386792527921232) (lf 1335386))) (node (node (node (lf 936845489248239752) (lf 1876163) (lf 936845489248239752) (lf 936845489248239752)) (lf 102816619585683) (lf 119311441748119) (lf 3187075)) (node (lf 7969822190145161560200) (lf 7084382990303170461848) (lf 139103053717661) (lf 3539287)) (node (lf 811043) (lf 118210990497927) (lf 132506789404841) (lf 95667712540696)) (node (lf 1417261) (lf 62128917192783) (lf 7852679267) (lf 11677491246))))) (node (node (node (node (node (lf 1138823) (lf 123156980039726) (lf 1138823) (lf 1138823)) (lf 11879686315) (lf 53331750363153) (lf 134706483716275)) (node (node (lf 3422740499) (lf 16241279043) (lf 3422740499) (lf 3422740499)) (lf 8929043885775664726162) (lf 999917878962176198) (lf 3350935)) (node (lf 102814874558611) (lf 4094124083) (lf 1135030266232406172) (lf 3473761)) (node (lf 434221) (lf 127008023044231) (lf 136905372803241) (lf 13087473688))) (node (node (node (lf 13355786375) (lf 12214640694) (lf 13355786375) (lf 13355786375)) (lf 130853629149350) (lf 132505178546321) (lf 139104933028021)) (node (node (lf 954862087250813074) (lf 123159664394326) (lf 954862087250813074) (lf 954862087250813074)) (lf 16443154581) (lf 66526963769369) (lf 3326247)) (node (lf 14966595735) (lf 68723839311917) (lf 123710025212113) (lf 3309933)) (node (lf 88858040197222780681601030) (lf 14027399305) (lf 129757540335786) (lf 10469531676))) (node (node (node (lf 1138699) (lf 126456320278586) (lf 1138699) (lf 1138699)) (lf 97318524493969) (lf 963886882651390098) (lf 136905574121688)) (node (node (lf 118207768879239) (lf 15369764960) (lf 118207768879239) (lf 118207768879239)) (lf 1515577) (lf 136903761928345) (lf 3277117)) (node (lf 53328528744465) (lf 614467) (lf 893029) (lf 3473785)) (node (lf 8486322024707295297670) (lf 7315628109) (lf 1974511) (lf 12482723875))) (node (node (node (lf 5301985297) (lf 136352327729216) (lf 5301985297) (lf 5301985297)) (lf 8855301943827497287824) (lf 14564368533) (lf 8389369917)) (node (node (lf 119307817394327) (lf 133056342933606) (lf 119307817394327) (lf 119307817394327)) (lf 136902151184567) (lf 68725718605853) (lf 3342667)) (node (lf 106113677893777) (lf 1876173) (lf 1071984270166999206) (lf 117657408552976)) (node (lf 1400875) (lf 122609573945543) (lf 132507191877809) (lf 16107044899)))) (node (node (node (node (lf 1204363) (lf 131953073193006) (lf 1204363) (lf 1204363)) (lf 15906218125) (lf 114912858316945) (lf 134156727894194)) (node (node (lf 12013707411) (lf 16912449603) (lf 12013707411) (lf 12013707411)) (lf 3557187605) (lf 999917878962077846) (lf 3547567)) (node (lf 837755303000948874) (lf 12550815914) (lf 1843423) (lf 3162467)) (node (lf 1482915) (lf 8486466154191170060422) (lf 9150634525732254580904) (lf 123155503644696))) (node (node (node (lf 891803995751907463) (lf 133053121708086) (lf 891803995751907463) (lf 891803995751907463)) (lf 35737416622121) (lf 8855378520966094717072) (lf 9298262528114529304756)) (node (node (lf 30238247673863) (lf 133055269191766) (lf 30238247673863) (lf 30238247673863)) (lf 1396146674501828646) (lf 123709622509769) (lf 3359023)) (node (lf 122056529363094) (lf 35738222010417) (lf 123709622460577) (lf 3441009)) (node (lf 127005338443943) (lf 1663051) (lf 13429788191944442740780) (lf 10469720092))) (node (node (node (lf 11476885643) (lf 138550948364346) (lf 11476885643) (lf 11476885643)) (lf 132503030849681) (lf 7852433491) (lf 1121530463204868280)) (node (node (lf 118209782145171) (lf 136354475212896) (lf 118209782145171) (lf 118209782145171)) (lf 35737953558553) (lf 9150593986187708924056) (lf 3473729)) (node (lf 10805813393) (lf 1663171) (lf 1941733) (lf 3383707)) (node (lf 7046897705) (lf 13758980237) (lf 1958119) (lf 548899))) (node (node (node (lf 1187857) (lf 14362001475) (lf 1187857) (lf 1187857)) (lf 92487031319405306755432466) (lf 1761367) (lf 16980541676)) (node (node (lf 101715631349897) (lf 136355548954736) (lf 101715631349897) (lf 101715631349897)) (lf 106115288703129) (lf 53332555702301) (lf 3490127)) (node (lf 123705863905425) (lf 47834058006599) (lf 66528037642343) (lf 126453501706256)) (node (lf 12550774955) (lf 1071978771065200842) (lf 132506789224625) (lf 16643981347)))) (node (node (node (node (lf 1597587) (lf 102266795671606) (lf 1597587) (lf 1597587)) (lf 1360113478899417126) (lf 132506252353743) (lf 112434676543674628493180980)) (node (node (lf 12013756563) (lf 123159127523406) (lf 12013756563) (lf 12013756563)) (lf 4094074901) (lf 66526426882133) (lf 3424537)) (node (lf 121506572230797) (lf 102816283967642) (lf 1843297) (lf 3359079)) (node (lf 1482925) (lf 7047159881) (lf 15906660555) (lf 133051108442136))) (node (node (node (lf 92919001325703) (lf 12482797626) (lf 92919001325703) (lf 92919001325703)) (lf 62126769446957) (lf 47834460741651) (lf 66527500640313)) (node (node (lf 47832446984199) (lf 827482) (lf 47832446984199) (lf 47832446984199)) (lf 101717107957927) (lf 119311441666201) (lf 3277107)) (node (lf 1318945) (lf 1441187618644951072) (lf 1013431976446263456) (lf 3539313)) (node (lf 100617059360903) (lf 13893214411) (lf 16980484301) (lf 131951865233436))) (node (node (node (lf 86321394720907) (lf 117660629778496) (lf 86321394720907) (lf 86321394720907)) (lf 106114751733905) (lf 6241820693) (lf 942171)) (node (node (lf 118209782145159) (lf 16108003440) (lf 118209782145159) (lf 118209782145159)) (lf 35737953542169) (lf 12765561280206010400794) (lf 3178821)) (node (lf 12953329817) (lf 11953940565911115726914) (lf 1612345848116297766) (lf 10939924496)) (node (lf 15637749927) (lf 15906611405) (lf 16040911023) (lf 14362001443))) (node (node (node (lf 114910844690577) (lf 15033172035) (lf 114910844690577) (lf 114910844690577)) (lf 102816485367955) (lf 1540278906820018198) (lf 1958111)) (node (node (lf 7969822190145161576596) (lf 138555109113976) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184553) (lf 139103322218701) (lf 3424599)) (node (lf 319523) (lf 127007486189767) (lf 108807751488355205353373736) (lf 138548129792016)) (node (lf 11745452171) (lf 53331750412365) (lf 1085498367650955440) (lf 100067235512366)))) (node (node (node (node (lf 2617434119) (lf 113261912113206) (lf 2617434119) (lf 2617434119)) (lf 1071953480082866342) (lf 123709085556881) (lf 139104664576213)) (node (node (lf 99516339626131) (lf 133054732320846) (lf 99516339626131) (lf 99516339626131)) (lf 12148170901) (lf 66526426882121) (lf 3260709)) (node (lf 990879889489084556) (lf 68723839311931) (lf 1585320401323032608) (lf 3539303)) (node (lf 1368103) (lf 15638012103) (lf 15235375275) (lf 95667980976156))) (node (node (node (lf 110512261177481) (lf 12482986042) (lf 110512261177481) (lf 110512261177481)) (lf 106114751783085) (lf 133605092925651) (lf 1693419987324829752)) (node (node (lf 10268893319) (lf 16241279066) (lf 10268893319) (lf 10268893319)) (lf 101167352135846) (lf 136903762026649) (lf 3424567)) (node (lf 35736342732817) (lf 12953452704) (lf 16309346531) (lf 3252619)) (node (lf 6715398561535624495238) (lf 1679437) (lf 139104396091565) (lf 11677319203))) (node (node (node (lf 918828891648401546) (lf 15369502784) (lf 918828891648401546) (lf 918828891648401546)) (lf 7084346957107568115856) (lf 16443416787) (lf 8389566573)) (node (node (lf 84628054252200188107210772) (lf 16644874360) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107974297) (lf 68725987057755) (lf 3162439)) (node (lf 15101075617) (lf 1679561) (lf 131407277777063) (lf 105562780467216)) (node (lf 12416524425) (lf 5436465223) (lf 1657386792527921200) (lf 15033172003))) (node (node (node (lf 936845490254913676) (lf 15435874371) (lf 936845490254913676) (lf 936845490254913676)) (lf 133603213631667) (lf 122610110881943) (lf 3227907)) (node (lf 1269787) (lf 9150449853405433594024) (lf 139103053652125) (lf 3359067)) (node (lf 1368227) (lf 127007083520135) (lf 136904835915977) (lf 100065759117336)) (node (lf 4094009387) (lf 53331750412305) (lf 7852679219) (lf 13087653934))))) (node (node (node (node (node (lf 1204359) (lf 11677769774) (lf 1204359) (lf 1204359)) (lf 15906218155) (lf 62128917192721) (lf 134706483585203)) (node (node (lf 5570224147) (lf 16241942642) (lf 5570224147) (lf 5570224147)) (lf 8929061900174174208146) (lf 8191327264458147414166) (lf 3449251)) (node (lf 102814874558603) (lf 3959840811) (lf 1135028616360984732) (lf 3490145)) (node (lf 10773348927599370633250) (lf 8486466157489772093634) (lf 132506789159081) (lf 113259898847256))) (node (node (node (lf 11208417415) (lf 15369420854) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 132506252353681) (lf 139104664330421)) (node (node (lf 954862087519248530) (lf 15369683030) (lf 954862087519248530) (lf 954862087519248530)) (lf 1098979476296319124) (lf 123709622509781) (lf 3162411)) (node (lf 14966546583) (lf 68723839311901) (lf 123710025212065) (lf 3342701)) (node (lf 88859811120682653817520134) (lf 15638143177) (lf 130857051963562) (lf 13087506460))) (node (node (node (lf 352267) (lf 131953878499386) (lf 352267) (lf 352267)) (lf 132503030849705) (lf 1089987672217763986) (lf 136905574121656)) (node (node (lf 118209782161559) (lf 126458870415456) (lf 118209782161559) (lf 118209782161559)) (lf 35737953558581) (lf 9150593986187843240136) (lf 3350935)) (node (lf 53330676293657) (lf 680003) (lf 958565) (lf 3506553)) (node (lf 1384489) (lf 14027432139) (lf 16175194343) (lf 12483584058))) (node (node (node (lf 5301985291) (lf 138551351017536) (lf 5301985291) (lf 5301985291)) (lf 8855301943827363070096) (lf 16443482325) (lf 68727329366077)) (node (node (lf 101715094462601) (lf 136354877866086) (lf 101715094462601) (lf 101715094462601)) (lf 101717107875993) (lf 68725987057749) (lf 3359055)) (node (lf 123705863938193) (lf 1876181) (lf 1071984270166769830) (lf 9664413712)) (node (lf 10994520700901422022666) (lf 8781650092566125297862) (lf 132507057856721) (lf 16107462768)))) (node (node (node (node (lf 1335435) (lf 133052584837166) (lf 1335435) (lf 1335435)) (lf 1062946280693907596) (lf 123709085573321) (lf 134156727763122)) (node (node (lf 10403111059) (lf 16913031292) (lf 10403111059) (lf 10403111059)) (lf 7852171315) (lf 999917328870719638) (lf 3260681)) (node (lf 1286173) (lf 12550815898) (lf 14967038159) (lf 3228003)) (node (lf 1417385) (lf 1646665) (lf 9150666052578913616040) (lf 15369175064))) (node (node (node (lf 1122313) (lf 136351656640566) (lf 1122313) (lf 1122313)) (lf 35737416622097) (lf 8855446076609772716176) (lf 9298276040562678857908)) (node (node (lf 47830433718279) (lf 136353804124246) (lf 47830433718279) (lf 47830433718279)) (lf 1396146674501828630) (lf 136904298930391) (lf 3440943)) (node (lf 14899478682) (lf 1441187618913452080) (lf 1013431976714764496) (lf 3457393)) (node (lf 100616656707719) (lf 50033081294923) (lf 16980517101) (lf 123155772080156))) (node (node (node (lf 13624369291) (lf 12885450816) (lf 13624369291) (lf 13624369291)) (lf 106114751766673) (lf 6241853525) (lf 1024115)) (node (node (lf 12282159239) (lf 138553498501216) (lf 12282159239) (lf 12282159239)) (lf 66524816023607) (lf 6241869907) (lf 3506497)) (node (lf 12953329821) (lf 1728707) (lf 2007269) (lf 83572547584016)) (node (lf 11879653543) (lf 14832771277) (lf 1958095) (lf 1335363))) (node (node (node (lf 2214731785) (lf 14362894422) (lf 2214731785) (lf 2214731785)) (lf 102816619602099) (lf 1540279456911474758) (lf 16980541660)) (node (node (lf 119309428072601) (lf 138554572243056) (lf 119309428072601) (lf 119309428072601)) (lf 136902151184565) (lf 68725987057693) (lf 3539279)) (node (lf 123708011454617) (lf 56630687948871) (lf 62129454243913) (lf 131951059927056)) (node (lf 11611234443) (lf 1071978771065200838) (lf 1085498367919587536) (lf 16644333688)))) (node (node (node (node (lf 873787397950750854) (lf 105565330604086) (lf 873787397950750854) (lf 873787397950750854)) (lf 97318524510375) (lf 123709085573265) (lf 139104933028083)) (node (node (lf 14161240211) (lf 15369617486) (lf 14161240211) (lf 14161240211)) (lf 7852236853) (lf 53332287348809) (lf 3522841)) (node (lf 121506572181645) (lf 35738222026805) (lf 53332287299617) (lf 3424615)) (node (lf 1876141) (lf 99135754527527676485877768) (lf 15906660523) (lf 136349643374616))) (node (node (node (lf 110511187370119) (lf 13087752250) (lf 110511187370119) (lf 110511187370119)) (lf 35737416572945) (lf 63228026216531) (lf 1693419988130267224)) (node (node (lf 10268893331) (lf 1876058) (lf 10268893331) (lf 10268893331)) (lf 101717107957911) (lf 136903762043033) (lf 3309875)) (node (lf 18143888220177) (lf 106115288670369) (lf 1013430876934635680) (lf 3178869)) (node (lf 127005875364007) (lf 13758980235) (lf 16980484269) (lf 133051376877596))) (node (node (node (lf 95117487743115) (lf 12885639232) (lf 95117487743115) (lf 95117487743115)) (lf 132504104607913) (lf 7852433429) (lf 942139)) (node (node (lf 7896026202252887867526) (lf 16241279077) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 35737953443865) (lf 1810525) (lf 3227973)) (node (lf 15100813465) (lf 1646787) (lf 1612345848116068390) (lf 95667175669776)) (node (lf 12416589993) (lf 14832738445) (lf 16040714415) (lf 14362632278))) (node (node (node (lf 792721505079361672) (lf 15033983072) (lf 792721505079361672) (lf 792721505079361672)) (lf 133603213615283) (lf 122610110882003) (lf 1949918)) (node (lf 7969822186296669536392) (lf 136902151184537) (lf 123709890863261) (lf 3473751)) (node (lf 352291) (lf 113812943986823) (lf 136905372803303) (lf 85772107743256)) (node (lf 12550758539) (lf 62127843434573) (lf 1085497268139327664) (lf 102266258800686)))) (node (node (node (node (lf 4765048839) (lf 117659958689846) (lf 4765048839) (lf 4765048839)) (lf 1071953480082866342) (lf 132505178579089) (lf 139104664576181)) (node (node (lf 99516339658901) (lf 136353267253326) (lf 99516339658901) (lf 99516339658901)) (lf 16443154611) (lf 66526426882073) (lf 3309861)) (node (lf 990879889489035404) (lf 35738221977629) (lf 1585320401054597152) (lf 3309929)) (node (lf 30239724216359) (lf 13490512009) (lf 130857723248842) (lf 100066027552796))) (node (node (node (lf 110512261243017) (lf 123157785346106) (lf 110512261243017) (lf 110512261243017)) (lf 97318524526737) (lf 118211795902611) (lf 136905641238713)) (node (node (lf 12282175639) (lf 16643981402) (lf 12282175639) (lf 12282175639)) (lf 101167352135830) (lf 136904298930377) (lf 3473719)) (node (lf 53328528777233) (lf 106115221553312) (lf 8929260084949279064226) (lf 3375481)) (node (lf 8486322024707362447522) (lf 6241755211) (lf 132507057627309) (lf 11678277678))) (node (node (node (lf 918828892453707914) (lf 126456722931776) (lf 918828892453707914) (lf 918828892453707914)) (lf 8855301943827497320616) (lf 14295916693) (lf 8389566557)) (node (node (lf 84628054252200188107210760) (lf 16912449637) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614297269) (lf 53332555816989) (lf 3375433)) (node (lf 88521223381137) (lf 1745097) (lf 128108608413863) (lf 9664225296)) (node (lf 15637881001) (lf 5302214727) (lf 1657386792527724592) (lf 15033720928))) (node (node (node (lf 936845490254913672) (lf 15436636262) (lf 936845490254913672) (lf 936845490254913672)) (lf 133602945163411) (lf 119311441649815) (lf 3285391)) (node (lf 10537361555) (lf 9150418326558640242840) (lf 1135030266232471756) (lf 3318163)) (node (lf 1400995) (lf 127008023109831) (lf 136904835915945) (lf 102264782405656)) (node (lf 7315234859) (lf 62127843434513) (lf 7718330419) (lf 113261375242286))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fe247bc5450b59 0x1d7247cc2330476 0x23e647c87570462 0x155247dc3fb07c1) (w 0xda247ec17502f6 0xe641f648ff8742 0x23e42f0490187e2 0x24163a687149207)) (q (w 0x15b446649078d92 0x12943c84909918e 0x1b22486c56d1217 0x12943c9490f8e9a) (w 0xfb2488c8ed1192 0x1a243a24913881a 0x1b4248ac7190c72 0x245e19a86d18d1a))) (q (q (w 0x242e473890b118d 0x1b2c48cc7430e81 0x247619a86391237 0x247e3a087430e59) (w 0x14f42b149218bc2 0x249625a83689247 0x1c0a493c74d0d59 0x24ae3a089298e86)) (q (w 0x24be31d892d8a3e 0x1cfa498c56d0c6d 0x1d3438049338e9a 0x24de482873e926b) (w 0x24e62b689310aa6 0x24ee47184070ed9 0x61c36c86ff0d3d 0x1a2438c493d86aa)))) (q (q (q (w 0xb0c0e882be927f 0x1ab648786ac9283 0x1552487c9330d75 0xd442cf4915922a) (w 0x7542c74933869a 0x25163a6872a9287 0x1036206841306d1 0x1a6c209c73d0e45)) (q (w 0x1b5a4a3c1870b5a 0x104e1aa85ad0826 0x85236bc1f30449 0x248449849498346) (w 0x24862b6823b080e 0x252e06181b50581 0x1ed24a6c2310669 0x1ed24a7c8bb09be))) (q (q (w 0x23c09749518636 0x67416149538262 0x2f409849558ab2 0x2566062848c92af) (w 0x1eaa481c56d1205 0x228c3c484df0296 0x147c28e8499094a 0x18d42f0495b826a)) (q (w 0x1c0439583350a3e 0xa0400b46358d92 0x56c098495d8302 0x2586069813292bf) (w 0x18ba4b1c2cf0559 0xe8424649658546 0x251438a49678732 0x8824b5c5db12d3))))) (q (q (q (q (w 0x25be0f5896d8482 0x19b24b8c29b0505 0x5740984973840e 0x16bc2f749758a1a) (w 0x25e625b864a92ef 0x167a4bdc6170c1d 0xbb40cd497d8b5e 0x2606260853492ff)) (q (w 0x5a4c1c0c10261 0x1c1a4c2c86f0fae 0x262636789878e12 0x1cc4375498b8a3a) (w 0x1cc621085348dd7 0x1af2376c7090dd9 0x1d3437e46bd8d0e 0x21324c6c7010dfb))) (q (q (w 0x264641e898f8ca2 0x1f6e43987db002d 0x264e41e8105020e 0x5a4cac98b0665) (w 0x5a4cbc7f3111e 0x5a3e5c8510f96 0x5a3efc7df10ee 0x4043e3c8370f8e)) (q (w 0x103c1b4499981fe 0x14c429a84f509e2 0x26761bf83e69337 0xda427a84090a65) (w 0x142c4cd84c10976 0x13d42788368933f 0x268e105833c9343 0xbcc4bf49a58ce2)))) (q (q (q (w 0x2496255892492ff 0x19b24d3c1b70439 0x26ae2a689a98a9e 0xda24d6c155025d) (w 0x1f8400b49af8812 0x1d3435d47e186d2 0x26ce48d863a9363 0xac44dac9b10d91)) (q (w 0x26e634586c0936f 0x26ee2a6854f0cd5 0x1bca4dec7430de9 0x270639f89bf8e9a) (w 0x1f0e40d87c3002d 0x1ba2346c68d0d65 0x8f419e46b3937a 0x207c16788ae9387))) (q (q (w 0x6dc16149c590aa 0x207c24c882e938f 0x26fc38049c99046 0x27360ea819a9397) (w 0x208c42c82cf1199 0x1a2c383851c939f 0x2746085812e8d17 0x1a74136867f0d69)) (q (w 0x229c3eb819a8cff 0x274e36a83548faf 0x27560bf81810619 0x27564ea89ab12fd) (w 0x1fce47087f30335 0x275e17682f313aa 0x1a160c386850d41 0x4b2350c6f308e5)))))) (q (q (q (q (q (w 0x19224ecc109016e 0x142433b49db8c2e 0xce4102830c93bb 0x153c30d89cc93bf) (w 0x27360be86490c96 0x27862a4854f0c19 0x278e187804d0619 0xb0a4f2c9890665)) (q (w 0x1f6a4f3c17d0302 0x8724f4c10b0212 0x42c09949eb83e6 0xd2c1a7848e93db) (w 0x27c60f985a293df 0xce24f9c0d30261 0x185c30649f58496 0x27e6288812e93ef))) (q (q (w 0x19da4fdc53d0b41 0x6dc11149fd8a16 0x28063a686e693ff 0x1c5c2ab4a038e02) (w 0x281e30b8644940b 0x17ca343c6871409 0x24fc37b4a058b76 0x282e128833c9413)) (q (w 0xb8c506c16f0675 0xe361a5838c941f 0x15a2508c1b70449 0x155a509c34b06a2) (w 0x1ff400b4a158ada 0x279c00b4a178f7e 0x44c05349e793de 0x5a50cc08b08d2)))) (q (q (q (w 0x29a3e9c86b0fa6 0x153c3054a1b853a 0x5f40e04a1d8a92 0x17c41d1858c8383) (w 0x90c1114a1f8be6 0x9bc1864a218352 0x152c2a786469447 0x2e413d82be944b)) (q (w 0xe841d385f4944f 0xe841e3842e9453 0x1cba515c3ef07e2 0x13c2d14a2d8d12) (w 0x200424c8810945f 0x233c27288b29463 0xd8c21744e58f5e 0x247c31e442f86be))) (q (q (w 0x63c0ca82fe9467 0x28de1178334946b 0x4b251cc38107dd 0xbf251dc0c10296) (w 0x6fa51ec18f032a 0xd3c2434a3f83a2 0x68c45c4a418696 0xc32522c8211487)) (q (w 0x29260f28a4784d2 0xc3a525c92b0a41 0x7a41104a4d8536 0x29463a58678949f) (w 0x294e0c380030d32 0x18ea52ac56b0c71 0x11940534a57894a 0x19ec33c800294b3))))) (q (q (q (q (w 0x19ee1cc838c8cf3 0xfba52dc14f025d 0x243c31e4a5d8052 0x19ec1f64a5f8562) (w 0xb3c3cb467b87e2 0x5f40df4a61859a 0x298e12b8338837f 0x29963fa82cf0ff1)) (q (w 0x18ea533c41106d1 0xb4c52b4a6985a6 0x292e2528a4b14af 0x14fa535c1a30ab1) (w 0x1afa29fc1830a92 0x13c2d34a6d8d12 0xe8c2154a6f809a 0xcd2538c5f10be6))) (q (q (w 0x24ac31e4a73859e 0x16bc2d045218a42 0x25164a286e694eb 0x19aa344c6890d99) (w 0x119c2804a778c26 0x29ee0f9822094f3 0x19ba344c6890e5d 0x16bc335472f8c26)) (q (w 0x2144167888a94fb 0x2a064da82ae94ff 0x1cba541c5a914ed 0x73c110472f89ae) (w 0x1c665368718950b 0x29b62d486130cd9 0x19c2543c41107dd 0x15e42f74a898b52)))) (q (q (q (w 0x2a360d182ac9517 0x1482547c4670ce1 0x18ea290c4070ada 0x27a40974a918c26) (w 0x2a562fa88609527 0x2a5e406822f0edd 0x2a5a54cc2110462 0x26fc3954a9791f2)) (q (w 0x2a7616988649537 0x12241b984a706d1 0x1943ae4a9f891e 0x1c5a551c15b1543) (w 0x174c4ce4aa58e86 0x9c015848e933b 0x2aa62308368954f 0x1632555c06510a5))) (q (q (w 0x2ab62f785f303b6 0xda2557c46306d1 0x892558c4a7095a 0x12fc1b44ab38bae) (w 0x2ade0c78300956b 0x18ea55cc45b06d1 0x63c1314abb893e 0x26c4395426384ca)) (q (w 0x155c38c82b084cb 0x19240ef858a8e33 0x184c31c4abd8c8a 0x2b060fa8224957f) (w 0xfc24d7c40f135d 0x7440e04ac38bae 0xb0c563c2bf158b 0x1e143bc80169593))))))) (q (q (q (q (q (q (w 0x654130833c8ef3 0x1cb42f04acb8322 0x9540218078959b 0x294436a4acf80fa) (w 0xcea528c3550006 0x116c2984ad192e2 0x62400b4ad38912 0xcec0eb82fe8313)) (q (w 0x10841b44ad5867a 0x2b6629c860c95af 0x14c256dc27d0585 0x132c56ec535079e) (w 0x25d256fc35d06c6 0xc52570c12f011e 0xb8419d4ae384fa 0x14cc1d0853095cb))) (q (q (w 0x2ba6231866a95cf 0xda2575c15b025d 0xe2201ec193007a 0x279428d4aed8736) (w 0x140c1b1850493cb 0x1416203851e8a07 0x2bbe3fb86591005 0x1c243994af18216)) (q (w 0x2bd613e830e95e7 0x182a4acc92512b1 0x19d40984af788ce 0x2bee0fb831095f3) (w 0x2bf6286815713b1 0x191257fc49b0a35 0x1922580c5890966 0xcd2581c64503be)))) (q (q (q (w 0x299415789b5936a 0x2c163fa87f91022 0x61a583c66f1025 0xa3c2fe867f8cfe) (w 0x2c2e32c88ba9613 0x2c361e783d700f5 0x18424fdc5cd13f5 0x9c415f4b0f84fa)) (q (w 0x5c420e853284e3 0xebc1d88a509623 0x2c5629e860a9627 0xcc258bc3270661) (w 0x15dc2fa49b39366 0x11cc4e5851e9633 0x2c760b0833a9637 0x2c7e21c843314a1))) (q (q (w 0x2c8626084bb06d1 0x2b5a55ac4b91569 0xa7c1864ad78836 0x1294496863c9647) (w 0x2a14112492d8ada 0x2c960a98130950b 0x1832579caf30e0d 0x100c2ed4b2784fa)) (q (w 0x40c09744038ade 0x2cae32888029653 0x2cb614f83110505 0x66c32585b70c5d) (w 0xa7c59681b1056a 0x11142b2860b0c22 0xe24576835f073a 0x2cb629e86750b42))))) (q (q (q (q (w 0x18640cd85b30b1d 0x19643fb4b2f8c42 0x2cce4018af51663 0x158c2b481d5037a) (w 0x2cd629e86750f7e 0x187459bc6511025 0xde430583691673 0x200c59a8b2d0902)) (q (w 0x169c1dc83b7009e 0x19d43fe88090f7e 0xa0a240c00d0a7a 0x182c30881f70c42) (w 0x343df853d0902 0x2cd6134860e965b 0x89c12d8621160a 0x20342d985f50336))) (q (q (w 0x20243df83f307f6 0x66a582c6310cea 0x165c310805300ae 0x37a02bc6110c1e) (w 0x1bcc09a874d0d26 0xb4c05884730252 0x1fd4006877b01ae 0x2cee2888801005e)) (q (w 0xf8259ec1530251 0x2c12501c51f1406 0xe459e858d0152 0x202450183fd0eae) (w 0x20041b786311462 0x1be2582c80b0a22 0x2cfe15789b99372 0x2a4532826908e6)))) (q (q (q (w 0xe459e833b00ae 0x20043fa88090f7e 0xcfc3fc40578a22 0x1d5c020814903b2) (w 0x2cec582813500ae 0x14444008a3106de 0x1ffc596880b100a 0x25fa582c50d0c62)) (q (w 0xa6c307497f9346 0x3b44bf82fd0546 0x1efc58281dd0086 0x2cd2021c6311012) (w 0x14a076c2af0c26 0x1d5c2fa859700e6 0xff4406860b0252 0x23ec309856b07e6))) (q (q (w 0x1ba452b863d07c2 0x1bd43a687430e7e 0x127c05884730de6 0x200406b880506de) (w 0x1dec16985110a1a 0x2cb4405800d0cea 0x17ac21440538fea 0x3c2039c07700f2)) (q (w 0x1fe43ce897f0142 0x280c09a8149027e 0x1efc59e875707fa 0x28628688051012) (w 0x1e743fc81410a35 0x204c02a825b09ba 0x1d5c2d7807300fe 0x23ec1f983fd101a)))))) (q (q (q (q (q (w 0x1d0c38086e907c2 0x11cc37986f50e9a 0x28c405080a9024a 0x1434400880506de) (w 0xd8c02180530a22 0x200c3ff8b2d1016 0x9a415740438c62 0x1b040768a5680a7)) (q (w 0x1be43a687090e7e 0x127c05884730de6 0x1434400880506de 0x202c3bd82d30a22) (w 0x204a050c7f5165a 0x1ccc20140ed8b5e 0x17d4370880d0e12 0xfe40f081d9072e))) (q (q (w 0x2c4c21580410ae2 0x2a405980b5167a 0xd8c40387bd0ff6 0x1ffc1b786750892) (w 0xbe017850d100a 0x54c59e80e700ad 0xcfc0a487f880af 0x7740ec8b1b12b6)) (q (w 0x15c3ab804107fa 0x11cc379874d0e02 0x10c3fa85a9005e 0x20041b788030142) (w 0x28c4596880b0ffe 0x18c4288850d100a 0x1fc12d87f8805f 0x15b41f98141101a)))) (q (q (q (w 0x1c6c2a985190a36 0x1c2429c84df0e02 0x1be42d3879d0e9a 0x11cc02580550de6) (w 0x54c59e80a900e6 0x20143ff836f0cea 0x1bc28f40418a1a 0x1d3436f8701072e)) (q (w 0x1c4429d85530e2a 0x2c4c34085710dfe 0xdbc05980b50006 0x25fc19d405787fa) (w 0x2c6c09a81490ff2 0x1043ab83fd00ae 0x14344028a31005e 0x284288880106de))) (q (q (w 0x1ef43fd86310086 0x17e440488070f7e 0x1fd4022844906c6 0x200c59687ff1016) (w 0xa6c2d9819a805f 0x1063248b03157a 0x15ac32382c5055d 0x1c24360871b0aa6)) (q (w 0x9a43fa84730df2 0x12f4058877a8087 0x12a4400836f0086 0x183c29c80410922) (w 0x20243df86190c16 0x2032020c80b0fea 0x24a428d404381da 0xbc40840458dea))))) (q (q (q (q (w 0x144c59687ff0082 0x15e1fd85da805f 0x15b4021406f8ada 0x10e38d85530ca2) (w 0xba039c50d1009 0x7dc571402f95e2 0x39e599802e8143 0x147a076c57b0ac9)) (q (w 0x95419f41dd87f2 0x1c4429d8552872f 0x183c13e8aee8807 0x17ae13e830c8893) (w 0x39c02688031662 0x2ce4305402f805e 0xbc2ca80e79006 0x18442cb8314805f))) (q (q (w 0x1b7e3fe8aef12ba 0x1874370cb2b1025 0x5c36f80950c1e 0xbe3df87fd005e) (w 0x2c1a350c74d0d41 0x112402046df89ba 0x10630c85130ffe 0x2c3c13e85970619)) (q (w 0x6bc17382c08893 0x200c2248b308deb 0x1b7e26b86de8893 0xfec28d8af30bb5) (w 0x187440686df0ada 0x16a432888130b5e 0x1b6e36d83549253 0x66a224c4490fe9)))) (q (q (q (w 0x16cc019807f04b2 0xff43bd880d0eae 0x146405883f307f6 0x1c2437c870708e6) (w 0x1efc4948043026a 0x1b7c13b836f1012 0xcc07846df9672 0x51c05487570ef6)) (q (w 0x1be43fc84730292 0x10c09a87090676 0xa0c4b8829d1252 0x182c30785390dbe) (w 0x1c3df88031672 0xaa43ff880106de 0x1cc4088a310892 0xbc02085130a22))) (q (q (w 0x6cc07640419016 0x1592021c19b0b86 0x2cbc2b180738056 0x188430e8043031e) (w 0x1041b1853d0c16 0x20243df8675005e 0x1062e78676805f 0x14ba076c0c70ef5)) (q (w 0x24dc31e444987e6 0x202c406856d0aa6 0x1aee49a86ba8c43 0x191236fc96b0aa5) (w 0x164433b49298bce 0x2c6a4b5c60b126b 0x1b7a4bfc0b1028e 0x1be24d1c56d07f6)))))))) (q (q (q (q (q (q (q (w 0x2ce44b546f98e12 0x295e0fb895c92d7 0xbe401802f12d5 0x176a4b5c16d0a69) (w 0x20342b68931123e 0x1b4458b4ae39016 0x4d40974aef8e16 0x1b0e36986c295e3)) (q (w 0x2c1624280290911 0x2b8e40683fb15c5 0x2c5e2ed8af30a31 0xfb2596c9a10cdd) (w 0xe2c2424b2f8b9e 0xa41604b33960a 0xba43254b358056 0x2cf61fd85de9677))) (q (q (w 0xbc1b485b5166d 0x2af2017c8090ffa 0x12bc2974b41895e 0x2d1601381c09687) (w 0x2d125a3c2bd057e 0x2d1615e82bf0322 0x11ba017c02f1005 0xfec1b785db1536)) (q (w 0x2d2e2e286769693 0x1b525a6c5b50dc1 0x1b561aa870d0e96 0x185436c86ff0e71) (w 0x19445834b4f86aa 0xda422e845b1006 0xbc3fe8809169a 0x2c1e2b68552805f)))) (q (q (q (w 0xafa5a6c1d70581 0x173433b4b518126 0x15940e8864a96a7 0x6c42b24b558afe) (w 0x186c139860c96af 0x1594015838896b3 0x250c2b44b5b8ac6 0x15dc32249438ac6)) (q (w 0x2d7e1dc83ec96bb 0x204c5b0c6170cd9 0x19aa5b1c02f0ca2 0x2d8c4014b658c2e) (w 0x15bc37f840296cf 0x640018b1f0d02 0x11bc23983b10872 0x1c6c37386f311f6))) (q (q (w 0x1c1c38087090e9a 0xec61fd836f0a32 0x192c201c1d50b15 0x186c139860e8adf) (w 0x11cc4e5851896d3 0x123c06384cc96d7 0x1b641aa4b6d890a 0x184c29c860a96df)) (q (w 0x184414f862e96e3 0x57456e4b738c16 0x2dde26888fa96eb 0x1d0c38086e90a32) (w 0xfec38a87170e9a 0x2b361008acc8e2f 0x1c843a085ad0e86 0x184c3a5863715c6))))) (q (q (q (q (w 0x14e429d860b0e1a 0x17e440387bd0ff6 0x20341fd880b0ada 0x146426b866a8b5b) (w 0x1c54309874d0e02 0x202c2b685531272 0x29da390c80d07f6 0x1cfc28c893109ae)) (q (w 0x181418647418e02 0x7dc2d289398cda 0x5c1db86590fee 0xdac24780c50176) (w 0x124426685ad0e42 0x201402087ff1666 0xda41de802f0f7e 0x2d9c40888090ffa))) (q (q (w 0x19c253bcb2b1026 0xbc53b8b799342 0x2cac40988090ffa 0xdbc2d6872094ef) (w 0x28c402085ad8ffe 0x20441de880b005e 0x2012390c8131002 0x200c53b872116f2)) (q (w 0xda40178b2b1026 0x1c865b388090ffa 0x128453bc2010825 0x1d042ed85e10946) (w 0x15b440387fb0e56 0x24ac31b47419026 0x135c309851916f7 0x204c2b686710cda)))) (q (q (q (w 0x2df6406880b07f6 0x5c1db81f70b45 0xdac24580c50176 0x1bfc388853b0aa6) (w 0x12843bd83550db2 0x2df424884a50946 0x1ef43fd86590fee 0x17e43fe88070f7e)) (q (w 0x1d043a687150ada 0x202c1de880d07f6 0x20143ff88030ca2 0x19d440885090a1e) (w 0x204c28985ac86ab 0xef44058a310ca2 0xd561aa88011022 0x20143288b791025))) (q (q (w 0xda45b3872106aa 0x200c01788090ffa 0xede20f85f286ab 0x154c2ac81c90ae9) (w 0x122e2578b328393 0x1dea2bacb4b06a9 0x124425284890176 0x10e42198b128b5b)) (q (w 0xf842378571003a 0x1b9c37985530ab2 0x1c04384874d0e36 0xdbc28c8b6b0e0e) (w 0x13743388812803b 0x14444008a31003a 0x1ffc2cf88050a72 0x102c1e38ad7079e)))))) (q (q (q (q (q (w 0x2d8c4088aad07e6 0x201c3de87fb0aea 0x1ff41b4880b005e 0x200c1aa85c51012) (w 0x1944336881286ab 0x1b662e28aac8aeb 0x146a373c4a71665 0x1441dd46f395de)) (q (w 0x4c2383c5a10b3e 0x2c1c4064709817e 0xb6407647159016 0xcc2076c7f914ca) (w 0x19aa390c63d1236 0x204a3a0c61d09e2 0x7426b84dd0cd6 0x1d3640387bd0ff6))) (q (q (w 0xd544018b390ae9 0xfcc2f04355805e 0x14cc23085348aeb 0x2bbe081830e8f7f) (w 0x2cda589c4d70a31 0x26843354b3989ea 0x2d9e1b788fa96c7 0x147a59bc671166d)) (q (w 0xdfc2424b7987e6 0xd5429e80e696fb 0x200c1e48b3681cf 0x20243fe80e706d2) (w 0x1734017853d0b3e 0x15dc2f740e786aa 0x25c1878b3086ab 0x2d8c22e8607088a)))) (q (q (q (w 0x1ff44048b2b1026 0x2cae40180e7005e 0x200a598c9c108dd 0x2cac21e83691672) (w 0x2cae40487fd01ce 0x200a59cc2cd0669 0x2cae0178b2b166e 0x2cde15f80270579)) (q (w 0x19225bfc5130ced 0xd4429f4b8185ca 0x286e0468a1a8a7f 0x6f2143c181050d) (w 0x5f40e241bd82fa 0x11161a78444838b 0x18b2315c54f0c55 0xd2c1c3462d8a9e))) (q (q (w 0xe261a58388870f 0x111a142c1810509 0x5fc0fc4447869e 0xeee1a683ba83f3) (w 0xe2a0e1c17d0385 0x153c314438b8696 0xa0e0c082828c53 0x18ba4b2c54f12c9)) (q (w 0x152c2c5462f8a9e 0x163e2a5858e8b17 0x16322e1c54d0b85 0x6044b8458d8a96) (w 0x2676287899c92e3 0x28fa54bc32b152d 0x144c5614a3f82fa 0x2bb61a58aec9587))))) (q (q (q (q (w 0x2d0a5bac50d16e9 0x151c30a4b438a12 0xece1a283b28c2b 0x9b20f3c17703cd) (w 0x5d40d2426d82f2 0x10ee1a3843a834b 0xdc20bac175034d 0x5ec29d41a78686)) (q (w 0x14ee289813086e3 0x1bd2575c50d15d5 0x172c4b746f58186 0x266e285899a92df) (w 0x2b425c1c5110265 0x42c57d4ad18302 0x2c262a38b08970b 0x2c7a54fc9ef153d))) (q (q (w 0x126c4bf4b1f868e 0x10e004804292ff 0xa00ec4990039 0x1a0c00146818d02) (w 0xe33e80028d07 0x61a33ec699030d 0x1a740c346998d36 0x61e34f81868d37)) (q (w 0x1a5a34ac7430d29 0x1d2c38646978da6 0x1a7e3a586dc8d3b 0x1a9a351c74b0d45) (w 0x1cf438746a78e96 0xe39e80028da7 0x1a3a34cc73d0d31 0x1ca434d468f8e52)))) (q (q (q (w 0x1a0637f86808d37 0x1a9236ec6ff16dd 0x1b1c35c46a58d8e 0x1a0e36386828d73) (w 0x5a0bec17d002d 0x60c00b418d831a 0x5fe0bf80168307 0x5a0c0c181002d)) (q (w 0x1f3c00b418b8316 0x1bfe3f180168d8f 0x5a386c7eb002d 0x1e6c00b470f8fce) (w 0x1cf63f780168e53 0x66a00bc755002d 0x3c0cd40098012 0x4e009819a801f))) (q (q (w 0xdc20cdc7d10335 0x60a1b8c5410692 0xd04363418386a2 0x66e43d819a8d8f) (w 0x1bfa3a1c5d11581 0x221c38646ff90fe 0x1c3e441870e8e1b 0x1cf2394c7a70e51)) (q (w 0x1d8400b473d9116 0x1d2e0bc8b08802f 0x2a7a3aac04d145d 0x1534021479b8a12) (w 0x127424a86dc8087 0x1f4659889308f9f 0x18e23f1c0a912e9 0x8c0e0432d865a))))))) (q (q (q (q (q (q (w 0x3c00481808fcf 0x1fbe1ea85f28fd7 0x21ee00380931591 0x177a517c097061d) (w 0x16ec5564a9f8d12 0x2bde22d8af69583 0x2c26306845d0c21 0x4ba598c36b1285)) (q (w 0x3240c14b6f8202 0x24c2224b87819e 0x2e2e04c84449713 0x13dc20e81670a65) (w 0x2e3e0688130971b 0xcd448dc91b0c79 0x17bc113856b1723 0x171c33b4b938be6))) (q (q (w 0x4c0048a16972b 0x1c0864b97801e 0x2b661348ad89733 0x2e6e13f80c9057d) (w 0xaf25cec385142d 0x19544014b9f839e 0x2e8e5958ba1901e 0x202417782f5172d)) (q (w 0x176c4a283e0974b 0x2e9e4eb833a928b 0x202a5d4c2070b85 0x2c42384bab9286) (w 0x2ebe2d485da975b 0x4c25d8c0a90261 0xdbc5d54bb3819e 0x260a5d5c80906d6)))) (q (q (q (w 0x89c2f04bb582ae 0x18f41628633067e 0x1cfc31b872b0e7e 0x2ede28580408c67) (w 0x1a2619a86890bc1 0x21ea5dcc2e104c1 0xf242cf487b8132 0x2ab41f9874c9777)) (q (w 0x14e429e86031016 0x39c01788111012 0x20245cb474d8b8a 0x2ef60a089e4972f) (w 0x180c55683cf14f9 0x19c25dfc5c50a7a 0x17345d54bc189ae 0x11bc1b7880b0a7a))) (q (q (w 0x250a5e1c0e70862 0x14f42e681f7173a 0x110c017880913f6 0x187c5cb4b9d81ce) (w 0x2ab42f78a7d0af6 0x16841e383c903da 0x20243fe87070b3e 0x14625e2c5c5005e)) (q (w 0x3042444bc7930e 0x13f41b44bc98a22 0x14444c14bcb89f6 0xa4c0e589469307) (w 0x2c5c31e85e10402 0x2ba25e6c9310ada 0x51c3bd4ae988c2 0x2f460a38330979f))))) (q (q (q (q (w 0x1c1a5e9c25b0679 0xe642f74bd586ba 0xe8c2f84bd7873a 0x3042464bd98be6) (w 0x248e2e6892297b7 0x167a51dc5111475 0x2f7e2e68bdd8a7a 0xeb41ae8b3111f5)) (q (w 0x173429e859f0e0e 0xa4c30a4b3187b6 0x10f43054be18c7a 0x2f8431b4be38c3a) (w 0x2f9630f860c97c3 0xefe1e183bf07c1 0xf8402480190d05 0x21c21d86f10787))) (q (q (w 0xeca21dc46f08e6 0x1e2378c3e10092 0x17144bb4be7879a 0x17841e28a7692ef) (w 0x1e253bc56d0bb6 0x262428d4be987ae 0x12125f6c33117d7 0x39c1bc8923074e)) (q (w 0x2fc602a811c97df 0xf0e37883c30dc9 0xdac5f9c56b1245 0x26fc516846f0bb6) (w 0x15925fac7010e0a 0x19c25fbc569073a 0xfec4068bf98b5e 0x18bc4b28b4497f7)))) (q (q (q (w 0x2ef618d8bbc968b 0x14e45fec01d1015 0x2f045fd870716a6 0x201c3fe85c50b5e) (w 0x200c1ed87bd0ff6 0x24ac5f04bff86ba 0x195426784330a32 0x2a0c5a444338ca2)) (q (w 0x1a7439b84330fa2 0x15b438b855306e2 0xfec5a9880b06de 0x203c0738bff101a) (w 0x200c32888130caa 0x1c5e3a68bc48867 0x200440883db17fe 0x203c32c87f71462))) (q (q (w 0x200c32888130caa 0xf8426885188e6f 0x1bdc4de86eb0e06 0xdbc405474d88de) (w 0x20341fd874d16a6 0x204421984310e6e 0x10ce4018a311002 0x2f0429c853d17f9)) (q (w 0x1fec40387fd0e0e 0x19d440183db0f7a 0x285c52b84808e6f 0x9dc1408b970366) (w 0x1ff429e861117ee 0x1b7a240c0e70cea 0x2b8c1b7856d16e2 0x16dc40684811016)))))) (q (q (q (q (q (w 0x2fec39b85a90b5e 0x2f12240c0e706ba 0x16bc53e860317aa 0x2f9400946df8ffa) (w 0x1c1c22285b70132 0x2eac2c0835d06be 0xdbc405853d1246 0x20341fd874d06d6)) (q (w 0x19d424084310dbe 0xf6c40487fd0866 0x1fdc51888011022 0x204c32a880f0cb2) (w 0x182a219c8030ca2 0x120629e8b310cd2 0x202c1d883af16cd 0x14643808a010902))) (q (q (w 0x1ff45a5880d07f6 0x1ef43fd88071012 0x19544078a311002 0x135c40186511026) (w 0xf2438343b18866 0x2fd2240c53d17ba 0x202c2e684810b52 0xfec28c874d06de)) (q (w 0xec42188b4b101a 0x28c440083db0ffa 0x135c4018655101e 0x181433643b18866) (w 0x14043838103061e 0x1c5c39bc35d06be 0x14541ed87fd0b5e 0xdf42b147179006)))) (q (q (q (w 0x15b452b85971016 0x2c5c188830f0ad6 0x1cdc28085a90206 0x26fc5e1835d06be) (w 0x20341fd85190e02 0x135c1d886750e2e 0x1fdc40788130866 0x200c32c86550ca2)) (q (w 0xf6c3fe88011462 0x12321bec5151022 0x2f5c24243b1870a 0x23dc1a98be08867) (w 0xa4c34287270e76 0x24c431e82010396 0x1c0c51689190bc2 0x15b428c8b170e0a))) (q (q (w 0xe841d389768397 0x14e36180528403 0x17142d782010865 0x10ce16982ae8527) (w 0xfec3de88070395 0x2f8238bc80d1016 0x1b7439687391232 0x72c26d84d914ee)) (q (w 0xebc36a47278ada 0x15b44d1894506e2 0xdac54483af87f6 0x1c9c24884a1090a) (w 0xa4c405880d07f6 0x201c0738bef071e 0x204c40187bd0ff6 0x171436f46d5901e))))) (q (q (q (q (w 0x23dc5528acc8dbf 0xbc33847158e2a 0x195440786511026 0x9dc30647379006) (w 0x16dc5cb87d18c3e 0xde449187070b02 0xd743fe853d0b9a 0x1dec2488bda8b03)) (q (w 0x13c18a4945894a 0x7dc30186070b4a 0xebc50b85a90cd6 0x12844a2836b06f6) (w 0xe3c2c0880b0e4e 0x1b7c40683fb0e6e 0x1fec40386d50886 0xdf440883db0f7a))) (q (q (w 0x195440786590fee 0x144440186511026 0x2efc1b4438f86fa 0x1ff40738bc5087a) (w 0x19b236ac5af1012 0xa4c36fc7070c06 0x17142d786d506ba 0x25140e546d58ffa)) (q (w 0x1ef44038b9d1016 0x203426b880f1022 0x1cde08383108e4f 0x256450b894583ee) (w 0x1294242877b0886 0x140440581cb0922 0x1c9c1ae835f0b02 0x1ef440388090ffa)))) (q (q (q (w 0x1b5440684d71022 0x72e28a880f1026 0x1c4439283710e29 0x12841de83af0dba) (w 0x1c5c1b4856d0946 0x39c5ce843d1016 0x1fec40388090ffa 0x19643fb86511022)) (q (w 0x20341fd8655101e 0x285c22185ac875f 0xdec2808717128a 0xebc1ae835f0b02) (w 0x20341fd81cb06d6 0x145440883db0daa 0x194440986590fee 0xdf44018655101e))) (q (q (w 0xdf4288838f09ae 0xdf604a82be8397 0x11ba1c7cad70a65 0x7b418843af86de) (w 0x110c1bd8a168b03 0x1cc22d6c489091a 0x15e429f46d58402 0x16bc2e289770e0e)) (q (w 0x2e8436a8b2a8e0f 0x1c5637081cb100a 0x67438bc27d0579 0xcd42ab82c514ca) (w 0x1cd439586d1120a 0x1fe448188f9027a 0x19b2392c56d0eae 0x1cb42db8919157e))))))))) (q (q (q (q (q (q (q (q (w 0xb140eb85e104c2 0x1c9e19e833b044e 0x200419a80ed12cd 0x4f439a836f0da2) (w 0x1fe448188f90e4a 0x1d5c405856d0e4e 0xe8c21183991246 0x2b9c27c879d07e6)) (q (w 0x692076c80d1656 0x1a9411c80b1015e 0x1c4c19a84730aae 0xdc436889bf120a) (w 0x18f431087490e7e 0x202c2b6813905b2 0x2b6c3fa40af901a 0x155c05480b1033a))) (q (q (w 0x1cfc4df890508e6 0x1fe419d82c50c7a 0x202c2b6836f015e 0xe9c400877b1246) (w 0x124425684c10736 0x19643fb80ed0a6a 0x13e43ce85f91022 0x2e845958ae71006)) (q (w 0x203437081cb100a 0x22405340ed8e2a 0x2ba044c0f901f6 0x143407640af893e) (w 0x1b82076c1cb100a 0x2bc3fc41a597f2 0x55c0ae879d0ef6 0x248c405836f02a2)))) (q (q (q (w 0x69407685f91022 0x2e8459583990746 0x1782057c1cb100a 0x1434297462197e6) (w 0x72c40280af0d4b 0x2e140688a16815f 0x110c38ac6590fee 0x200c1cc8967090a)) (q (w 0x2bc40085090a5e 0x2e840e588051656 0x18ec54185de815f 0x1b2c3668919145a) (w 0x23e41ff82d9066a 0x56c0ae87570ff2 0x6944068491026a 0x1dec40886e101da))) (q (q (w 0x2e8459580af0982 0x2e4a057c1cb100a 0x202a0d2c5af0b8a 0x28b433b89030b9a) (w 0x2a5c1ff83350d9a 0x4d424f81a5101a 0x1b84057852b0a4e 0x1fe416c815b0eae)) (q (w 0x55c3bd881102ba 0x6960e5880501da 0x20042d680cb0e29 0x2e845958b85034a) (w 0x1fdc07685290a4e 0x201405788030cb2 0xf545d440af8396 0xec2076c59f0b4e))))) (q (q (q (q (w 0xdec24641a581a2 0x149e17283388397 0x6f22d6c14d025d 0x1c562b285630056) (w 0xb0c160829b050d 0x1c9e2d8859e8e4b 0xda23abc58306d1 0x158a3cec4b30952)) (q (w 0xe6c5ad47bd8afa 0x12f41b448078ac6 0xf3c47f4811898a 0x2ae459948ff88c2) (w 0x268e2d885ee9207 0xcc2518c5b506d1 0x16dc3384a65863a 0x2a0e312866e94ef))) (q (q (w 0x2afe18880950509 0x173429f4acd861a 0x1b9634186e495c7 0x1922598c27b0585) (w 0x9bc1874b4985be 0x17c40eb864a96e3 0x2e762d785c50b0a 0x9725d4cbcf0ff1)) (q (w 0xd7c5d14bab840a 0x2f0e05887f4977f 0x16dc5d18589172d 0x2e8e56b89768b13) (w 0xfcc1fd89771019 0x2bb60148aec978b 0x39a4d1cad71345 0x17341cd880708f2)))) (q (q (q (w 0x2f3e3fe89230a7a 0xc325a4c61b1691 0x2d5438a4bd583da 0xbc2408b6497bb) (w 0xbe3fe85cd0afa 0x147a5f0c4d70cdd 0x2bcc28e4bef9312 0x2fd6054848e97e7)) (q (w 0x183a5fdc9870a3d 0x19b25fec61b04ee 0x1ff43ce8bff8b6a 0x1b8405786171012) (w 0x24fc2a948099742 0x11bc30686f70a72 0x1164222836f0132 0xbc073880b0862))) (q (q (w 0x12441ed856b074e 0x2f0a017c8010c2e 0x183c262877b04fa 0x133c5b5843101ce) (w 0x124432c874d0fee 0x2f3c5e2880b06de 0x185c40283db005e 0x20045d086e1015e)) (q (w 0x2ea2017c8031012 0x39e5cb8ba505e2 0xd4c21a86e50765 0x10ec23780490032) (w 0x1c0450089bf11f6 0xece1fd851916d6 0x2fca372c05900ed 0x16a42db85db01ce)))))) (q (q (q (q (q (w 0x1924581880516c2 0xfec30b86450ad6 0x1b845d0802f100a 0x16f4336402f815e) (w 0x1d362d7866c81cf 0x1b845d088098c2e 0x2f84017880d015e 0x2bc5d086e10c2e)) (q (w 0x182c5c5860c805f 0x2e2e13e8b469017 0x162414d89350c19 0x185c32286490cda) (w 0x2bc5d08b2b097e 0xc3249ac6e1005e 0x16242cb8ba98536 0x202c32c87f70cda))) (q (q (w 0x19245df85091006 0x12fc37086170c8a 0x2bc5d0802f1656 0xed4597402f926a) (w 0x16260ed858a815f 0xda2370c5b106d1 0x81c0fc47f7876a 0xd7c3118abc926b)) (q (w 0x2e862db866c965f 0x2efe2d982530be5 0x2f725d6c49b1759 0x19125e1c64b05d6) (w 0x2bcc2ef4bc58746 0x19c25eec51d179f 0x2fce1b48be18b6a 0x300601780410ffd)))) (q (q (q (w 0x131a5afc5cf16bd 0x300e2d7820115d2 0x1c9e2e783b50e4d 0x146a602c5d307dd) (w 0xd7c280492b9256 0x8d411c8684980f 0x302e172833a9813 0xf9a554c3c91551)) (q (w 0x3342444c0d873a 0xed44894c0f8886 0x155400f81a69227 0x69e2058a66803f) (w 0xda2205c4430911 0x299e2d7820115d2 0x17d2608c9170e15 0xd8c2634c1383ae))) (q (q (w 0x53c19e44c786ba 0x2ae61e48ab8982b 0x19d429e85771785 0x1ffc2898c009787) (w 0x2bcc28f402f805e 0x147a60bc5db1803 0xe0c2b34c198932 0xe0c6024c1b8376)) (q (w 0x301622c84468707 0x143c246809316f9 0x2dec28f4b7d86fe 0x15fc17c864a96f7) (w 0x174c1ba87bc983b 0x1ef61e8836886eb 0x19da00fc01f0aa5 0x2bcc2f04c1f8a1e))))) (q (q (q (q (w 0x308e20385051843 0x2f6a612c43708e1 0x25741874bdb924a 0x30a6064812c984f) (w 0x2fca615c0b10561 0x18943244bf39342 0x2e5c3128646985b 0x2e961288257174a)) (q (w 0x14d429984bf1341 0x30c630f866e985f 0x192a619c61f0cd9 0x2f3c2824c3585ea) (w 0x14f44a14505880e 0x9c049817c986f 0x30ee06881329873 0x208261ec3810919))) (q (q (w 0x7c41884c3f8ca2 0x310e07f87c29883 0x1bca622c4b10919 0x13bc4f246f389de) (w 0xb644174c47864e 0x312e0f983149893 0x169a626c04d02fd 0x4046214c4f8a7a)) (q (w 0x314632988149887 0x2fb625282d917d9 0x263628e898d09a9 0x314e27b84f306d1) (w 0x28125dec4df1779 0x8b40c34a05883e 0x3c3e14c558452 0x19c262bc8270026)))) (q (q (q (w 0x2462b4c5989e2 0x118c22c860a98af 0x3176126822098b7 0x316a62fc1f30621) (w 0x2dc0994c618a7a 0x319622c844498c7 0x4ba633c1ad0ac9 0x31a6286810302a2)) (q (w 0xc32635c4591711 0xf2c1dd4c6d84ee 0x31c62d38c6f8b42 0x14ca62bc82718ad) (w 0xbcc19f4c73882e 0xbb419d4c7584aa 0x31e6127833c98ef 0x31ee41086591029))) (q (q (w 0x2e4263ec281061d 0x155a5c8c2310ada 0x15b463fc63d126e 0x320e0ea81c29903) (w 0x318440383a706d1 0x1832642c53d0b9a 0xcfa643c2770c36 0x6b410e4c8982b2)) (q (w 0xc4404a830c9917 0xbb41798c56991b 0x9b43298614991f 0x1ce614786b70e72) (w 0xfdc1f083c10bb5 0x2414395871b0dda 0x87e113821e8783 0xa121fbcaa50aa9))))))) (q (q (q (q (q (q (w 0x30e424645db853e 0x67452f4c39890a 0x32462b185690ad6 0x287a649c2070441) (w 0xc5264ac18f0482 0x26dc19a43158572 0x325e602848c936f 0xa0a64cc0910301)) (q (w 0x326e308860b053e 0x123c244839b0715 0x1cb448c8638993b 0x32862e58220993f) (w 0xb02290c4a50a41 0x5f41124ca3836e 0xd345614ca582fe 0xb344db4ac38696))) (q (q (w 0x34406587da936f 0x15a40ea81bc994f 0x40409541bd8ac6 0x32ae0a3878a9953) (w 0xcca656c0cb0261 0xcea657c31b027a 0x167a658c26103ae 0x4b249ac5a7126a)) (q (w 0xe9c2b34cb38196 0x1e240658778996b 0x32e61bf8568996f 0x19bc33683d50a01) (w 0x32f6119875a9977 0x237265fc3f316bd 0xb4c2904cc1944a 0x330e353867c8a43)))) (q (q (q (w 0x852662c231136d 0xa7c3364cc78d1a 0x2ce61188b389993 0x294a665c6ad0429) (w 0xce2529c3490a82 0xe742464ccd84a2 0x26c41564ccf874e 0x1943b44cd18d92)) (q (w 0x24d266ac15919a7 0xde42464cd78b8a 0x33c064898499b3 0x1400680d699b7) (w 0xaf40678c9899bb 0x68c4634cdf8582 0x338e30788ca99c3 0xdde2e48377150d))) (q (q (w 0x191a543c0bf0265 0x2f43ed4ce588c6 0x173c1f74ce7816e 0x33ae2e0867099d3) (w 0xe32370ca290dc1 0x185c593438d8736 0xd3c3ce880a99db 0x316c30b860b17fe)) (q (w 0x2ffc2a6866c97ff 0x2e843f54bff8c2e 0x2c0c322829b0a96 0xd3c04c8bff0c92) (w 0x2ffe30b860d0c16 0xf2e2d083cb0b4d 0x19dc677c4771015 0x33ce032876e99e3))))) (q (q (q (q (w 0x316c6784cf59136 0x19444494cf18c16 0xffc2f04cf79142 0x4cc0688c6a99f3) (w 0x295c67886750c16 0x644141834f0612 0x182c04c83a70b16 0xfec60b4cf18c1a)) (q (w 0x23bc32888ba982f 0x3386670882299f7 0x162c0c883110505 0x182c1d3860d0132) (w 0xb4085818899fb 0xd3c405847b08f2 0x2640c8828318b6 0x784201860d0c16))) (q (q (w 0xe9c678858b19fa 0x2a340174cf18a96 0x33f609a8130951b 0x33fe67d83fb0a3e) (w 0x340646786511165 0x33da681c6511141 0x1b044c38d0119fe 0x20c267fc491151a)) (q (w 0x341e4108d058ca2 0x22e4684c65111d1 0x17446838cff1a17 0x11ec23b86770082) (w 0x191c162880b095e 0x182c1348bff19e2 0x2d4a23bcc5b0c1a 0x11dc62d860b19de)))) (q (q (q (w 0x33c60eb864688ef 0x316c23b8cef1695 0x16cc2d044778c16 0x194442b4cef8b8a) (w 0x144c1dd4cff90ce 0xf2c2d38311009e 0x2c0c14d87eb03da 0x183404c864912e2)) (q (w 0x11dc322854b069e 0x602686c6770c16 0x25c4188810b01a2 0x33bc2e68abd199e) (w 0xa6c3f5897103da 0xd3c04c8b030c92 0x19142a5860d0c16 0x343e686867508ee))) (q (q (w 0x202a688c0bd0059 0x173455e835f1a1e 0x1fac0f68cef1a1a 0x19144b8829b0a96) (w 0xd3c23b86491606 0x11de306860b0132 0xdbc5b386870dd1 0x1dc412488628d0f)) (q (w 0x3c004870c92e3 0x16a45e04d0d91b2 0x90c11e80089783 0x90c11e8d0c9a1f) (w 0x90c11e87ea9a27 0x3c00487c69a2b 0x17540e14d179086 0x87210dc2210436)))))) (q (q (q (q (q (w 0x3c004817f02fa 0x4240944d198336 0x4c68b4d1b816e 0x347608583109a2f) (w 0x18aa68cc0131a31 0x1f2a68fc66d08ce 0x2174004800f0026 0x25b62e5896c9a43)) (q (w 0x348e0da80c30585 0x25963068b0912c9 0x872692c5d10441 0x4240994d278b96) (w 0x126442c4d29816e 0x34ae288850d10aa 0x18ea077c0ef0261 0x42c3e54d2d9256))) (q (q (w 0x2fdc1c44d2f8212 0x34ce29e85689a63 0x34d642f836f10a9 0x87269bc53d0ac9) (w 0x29da69cc1d703a2 0x155268fc5b71a3e 0x116c2224d3b920a 0x19bc69fc60f1a7b)) (q (w 0x2a3c3154d418a22 0x350e04a82c2951f 0x16f464ac5cb1929 0x351e2db85a09a8b) (w 0x352e2e88d4983d6 0x88a6a6c1e90621 0x2a3c3144d4f83a2 0xff4203889a8c53)))) (q (q (q (w 0x137426f87ba951f 0x42c08487de9aa3 0x55c0984d53907e 0x16cc50f4d558a1a) (w 0x12943c54d57832e 0x2b5c2fa4d59917e 0x3576203892c9ab7 0x35726afc0651071)) (q (w 0x137c3d04d61828a 0x16bc2f84d63907e 0x359e07f8cb29acb 0x13dc29983d3023d) (w 0x32762218c9c823f 0x32ce28881091965 0x2a9e553802b192d 0x159a64bc51113e5))) (q (q (w 0x34c5c14d698b9a 0x35ae03287589707 0x2e3a6b6cc990265 0x13bc4604d6f8a22) (w 0x224a6b8cd510f5a 0x141a6b9c76700ca 0x309256ec53115ba 0xf4c02f4c25808a)) (q (w 0x3c26bac07700fe 0xd452cc0f914b2 0x7cc5d44d77817a 0x35ee0d582229af3) (w 0x1fa6bec1b90449 0x90c0cd4d7f8072 0x46c1eb805c9b03 0x174436b405d8232))))) (q (q (q (q (w 0x360e0f985a68daf 0x2daa6c2c0270dad 0xd7c2834b6b8936 0x35c42724d8786ba) (w 0x36266c38ae689cb 0xcfa6c5c1f31a71 0x25c3074d8d85ea 0x7cc6934d8f98fa)) (q (w 0x35e66bc833a9b23 0x364e25281450a09 0xda26cac1b90445 0x10a26cbc41d0846) (w 0x179e1e883a30bce 0x2f2c1e789a10a01 0x7ac6774d9988ce 0x19241d384029b37))) (q (q (w 0xd7c2b74d9d8c8e 0x15be6ce862d08c6 0x178409a83f30a69 0x2c8c026830e8c5b) (w 0xfec28e4d9f853e 0x368e2b685dc9b43 0x181429f4da58462 0x36a601d80f29b4f)) (q (w 0x1ace23786b307c1 0x28b46d5ca890bbd 0x31126d6c51f0e0a 0x171c5454c458a12) (w 0x19b46cc86709517 0x15dc2e385f09b33 0x17dc2e3858c9b5f 0x1894336458d8be6)))) (q (q (q (w 0x146a6d9c5af1b63 0xbd419c4db59822 0x36e656b852e9b6f 0x356e6dc86751ab5) (w 0x245a6dcc42506d1 0x14242454917844e 0x36ee3ce8c648917 0x190c0ef83a70b1d)) (q (w 0xe9c1cd89228c87 0x36fe2bf85649b7b 0x63c0f5858f0e29 0x259415f4dc18b9a) (w 0x371629e8bfe9b87 0xfaa6e3c57d06d1 0xaf21f4c3e90cea 0x8f411043eb85ca))) (q (q (w 0x212c24f877e9b93 0x20bc24f877c9b97 0x373e172864a9b9b 0x374624c849f0f19) (w 0x37443cb849b1199 0x229425287889ba7 0x375e170833e9bab 0x350e0648d431851)) (q (w 0x32826ecc5110261 0x17b61d1858b0bda 0x374e6e98dd5115d 0x37563c3849b1121) (w 0x26126edc29f0579 0x175450849e793ce 0x12141ce8b329423 0x1e5424d88ca9bbb)))))))) (q (q (q (q (q (q (q (w 0x378611e83389bbf 0xb0415e8091050d 0x37962e886769bc7 0x1cc26f3c1eb0441) (w 0x1b826f4c35d1642 0x1b86325864708c6 0x37ae0ed81d50445 0x2584085810913cd)) (q (w 0x9d4187496181a6 0x2b0c3e942758212 0x7c464c4ded82fa 0x19da6f7c30f0622) (w 0x7cc5914df18baa 0x37d61d480789be7 0x37de12b825118ad 0x37e641583fb1039))) (q (q (w 0x37ee127825518ad 0x37f629984a7135d 0x147a6ffcab10a69 0x5044ca4e0187f6) (w 0x2f43e149958636 0xd8c2644e03816e 0x31aa703c35d1c0b 0x152c201447b88f6)) (q (w 0x27c62e889f08807 0x336a1aac5c706a9 0xb8c6474c6b81a6 0x336e0b08c76991f) (w 0xe0a63ac16b18e9 0xd345544e098a26 0x2ae61a78ab89553 0x2ed2701c0bf1c05)))) (q (q (q (w 0x144c2d64bb58a22 0x28e62878a388b5b 0x1ce23f5c0130fd5 0x175464545fd8bfa) (w 0x322e05e8b248e73 0x35926a2c1971a89 0x174c65c4d658b8a 0x294e0bd8a529973)) (q (w 0x347a6ddc34f1b75 0x2c4ac4d1f832a 0x2dce50e8b7292b3 0x2d2a597c367165d) (w 0x14445ed4bc39786 0x14860a2852097b7 0x311a6ceca251b39 0x63c6ab4c478282))) (q (q (w 0x35de0c88d769aaf 0x268a567c005159d 0xd5c38349a38b8a 0x168402883ba8e0f) (w 0x66c3f54e0b8b3e 0x363e1408d8e8fd7 0x355a64ac1971929 0x1c6bb4d578b8a)) (q (w 0x258628889609aef 0x1202567c159159d 0xd7438344818b9a 0x2fb60a38bec8e0f) (w 0x2e9261bc5cd186d 0xd3c36f4ba58496 0x383651a83388dbf 0x183268bc8431a2d))))) (q (q (q (q (w 0x2b82317cb090c5e 0x3fc02e4ae18a1a 0xe2202ec00d013a 0x1ce491853d00e6) (w 0x320a04ec0051731 0xce22afc02b0abe 0xff43ba4b9985b6 0xff43d44c839142)) (q (w 0xdbc2ab4e0f8ea2 0x9c606482709c23 0x10aa709c3c70775 0x15347054e059c0a) (w 0x152470bc3651c2b 0xb8416d8b969c33 0x152c2a685f0972f 0x22841b788e89c37))) (q (q (w 0x387e0db8d9c9c3b 0x3886064827f0585 0x1e8a70fce1f0581 0x2fdc2c74e238276) (w 0x2aa42994e258aca 0x23a42b688f49c4f 0x3241be8c289c53 0x38b657b880a9c57)) (q (w 0x16842cf805103f1 0x14410281f89c5f 0xcea718c9fb17be 0xffc44a4e33829e) (w 0xf2c2e14e358ed2 0x15b44784e378b42 0x4c6524e3991ca 0x4c39e4e3b801e)))) (q (q (q (w 0x38f646e8009001e 0xdf2698cd310ad1 0xee433d437d8192 0x57419d467b800a) (w 0x1a86350872a9c7f 0x18f2720c1e912d9 0x184c4974e439256 0x391e1ec805e9c8b)) (q (w 0xafa724c08f061d 0x9f44b24e4b818e 0x16f431480e69c9b 0x3946103830c9c9f) (w 0x1c5a729c4f71561 0x60a5c5cb8b039e 0x1524004800f0026 0x395e13787ea9cab))) (q (q (w 0x1b1272cc01302f9 0x1174153469b8d36 0x90c19c445d88be 0x37366e6881e8d8b) (w 0x303272dcb230c91 0x18e2606c58b0746 0x7cc6924e5d8ada 0x2f3e2038bce9a4b)) (q (w 0x14fa62ec5cb18b9 0x2b8c2d24e5f9422 0x81419e4ae38b46 0x1c5c01382be9cc3) (w 0x395c15f4e6384fa 0x1b6a732c027035e 0x6d41114e679812 0x39ae314866c9cd3)))))) (q (q (q (q (q (w 0x39b60f685eb1a3d 0x39be31184610c91 0x39c61d183a10c95 0x1682739c5d10b4d) (w 0x39de71b8e758416 0xafa73cc1a90445 0x6dc15e4e7b819a 0xb040d88e569cfb)) (q (w 0x6c46984e7f857e 0x3a0e2b685549d03 0xcfa21dc36f0875 0x2c452f4e8582de) (w 0x27f2743c2d3093e 0x34e472a49fd8ba6 0xba472a4e899752 0xbec3244e8b85be))) (q (q (w 0x11b40688cb69d1b 0x3c0098778996f 0x3a3e3c780090f1e 0x3a4617381a90581) (w 0x3a4e009800902fd 0xb941708e550c5d 0x3c00487d29d2b 0x10aa74bc8970026)) (q (w 0x10ae2f885f50b76 0x3a6644c81a31039 0x191a74dc0650fa5 0x3a7619c866d0bd2) (w 0x3c004817f14e9 0x189472a819b0026 0x9445318e9d0a9e 0x19400b4e9d8672)))) (q (q (q (w 0x4c00780091d2e 0x33043238ba50c4a 0x94474e85e30b92 0x18c4531833904b6) (w 0x298e30b86468bc7 0x1d6a5d2cd5f0eb5 0x18fc3364e9d80ca 0x17bc29286769d3f)) (q (w 0xcdc2f285348a4b 0x14ac2fb45e58cea 0x19c429285e5067a 0x178c74f866d0c82) (w 0x356c19b85368a4b 0x1914311866915ae 0x66c2a685bb156a 0xbbc17a85250b7a))) (q (q (w 0x160c59645378bc6 0x16f40cd85370c7e 0xbd417785250a9a 0x171453a45258bc6) (w 0x66c72a817f0a6f 0x17962f182ef05ea 0xbbc2f289a90011 0x17962d785e305ea)) (q (w 0x16bc2f289a9001d 0x17962f182ef05ea 0x16bc2f289a90025 0x17962f182f505de) (w 0x188c292814f0a01 0x18fc2fb83cf1416 0x179412885e30cda 0x19444e45258b5e))))) (q (q (q (q (w 0x68c38c45e38ee2 0x16bc29286708bcb 0x4c00487de8a4b 0x4ec3a7463f801e) (w 0x3c00b4719827e 0x18fe462863e9353 0x239a596c0131a19 0xcf2686c82f0346)) (q (w 0x7cc5424d5b82b2 0x18e42fd85549d3f 0x15543098ad88bf7 0x1af4552863912c6) (w 0x6d436b4ad99232 0x351e0f68d469d43 0x2252751c1ed0bd5 0x79410a4cd399a6))) (q (q (w 0x3a9e11883329d4b 0xaca754c0b1136d 0x39dc1104eab84d6 0x2ec062817e9cef) (w 0x233c30f88ca818b 0x367c724817c9d5b 0xa8c15e82bf004e 0x19644594d9f853e)) (q (w 0x19543288eac9d5f 0x19444a4ead9166 0x233c32788ca9d63 0x1ae635c873a9d67) (w 0x3ad62a7854b0c89 0x23e654c88f910c1 0xa0a54cc1d704bd 0x92419e4eb7801a)))) (q (q (q (w 0xc3415a821c9d73 0xd3c1ad8b72843b 0x9f430742b586a2 0xb345408b389d77) (w 0x19640f9884a9d7b 0x26060ab89809d7f 0x228a55bc195156d 0x82c03e4ec18cb2)) (q (w 0x5740974ec3841a 0x2f40944ec58a1a 0x3b2636189629d8f 0x2f42273c4e70db9) (w 0x4044c24ecb85b2 0x19544514ecd825e 0x3b4602381e69d9f 0x85239dcc090e75))) (q (q (w 0x128c0ee4c099da2 0x139e27584e683bb 0x6e10a801b02e9 0x38920bac19d0dad) (w 0x16b2275c5651bd6 0x4144c245ad8206 0x18e433385dc9da3 0x3b4e5fb83688ccf)) (q (w 0x1c540e781d300fd 0x19f4351801a9dab 0x1a8e0db86d68037 0x28b42ef86630a39) (w 0x198e36789870d9a 0x26121e2c3c50825 0x40c52d44139af6 0x3b5e2bb864694b7))))))) (q (q (q (q (q (q (w 0x36fa76cc4c30c91 0x36fe2e8853d035a 0x3b6e12382410fad 0x168a5ebcbd707dd) (w 0x88276ec5b1076a 0x105c29a4edf844e 0x13cc6cb4ee18a16 0x2c84771c5350a62)) (q (w 0x8ec67c4ee5971a 0x2dc07f81289dcf 0x184458484449dd3 0x3bb60b0833c9dd7) (w 0x88a777c5cb0ced 0x8f43eb4ef1835a 0x336e7768cdb0486 0x3bb630d82ef0c91))) (q (q (w 0x27d2779c4091641 0x262c19a4ef58536 0x177c5e0851c9def 0x1b343678a2d130e) (w 0x29563098a549783 0x19ba760cec11075 0x101c2ef4ef988c6 0x265626f89949df7)) (q (w 0x14c429984bb1b2d 0x3bfe30b866e9dfb 0x19ba506c2ed1419 0xfec4964f018546) (w 0x19ac1f98bae9e07 0x2ebe24886130a5e 0x2d82782c5131121 0xf541b44f078b6e)))) (q (q (q (w 0x1462784c5f31452 0xbbc19d4f0b8946 0x1f8e3f182b09e1b 0x14cc29a84f71569) (w 0x369413289629e1f 0x356c3b242658346 0x3c4604c82829b4b 0x1eaa789c61d0cdd)) (q (w 0x17142f94f159c66 0x18747694f178b5e 0x31ca769c5cd0a7a 0x11847844c7382e2) (w 0x3c6603287649e13 0x224278dc9a10a61 0x14f46984f199e32 0x81410585a29e3b))) (q (q (w 0x17d42df87569e3f 0x107c6dc45bf8be6 0x19b23abc5bf083f 0x116c5c44db98546) (w 0x9cc30f860f057e 0x3c865ec8d989713 0x1622791c4071781 0x16264ed8a63074e)) (q (w 0x298c77f83a71795 0x2f2c2804f2593b6 0x2d5e0ef8b569e4f 0x14f4794c27317c9) (w 0x3b4e2da8ed29e57 0x18e431e84510c29 0x15e421285f488a3 0x15f4262864a8af3))))) (q (q (q (q (w 0x15ac5314f2d85d6 0x161e2c383689e5f 0xcb62b6832d1b45 0x14c2798c1a91bc5) (w 0x5b477e4f33956a 0x1b8637085f09dfb 0x20aa79ac0651141 0x194445f4f37859e)) (q (w 0x193c45e4f3991ea 0x19544794f3b8ca2 0x22fa79ecf3b1182 0x26ca79fc8f509ba) (w 0x8bc53949b38cbe 0x3d0632887da94e7 0x1d9a39bc1f10e6d 0x3d163ba8f438ca2))) (q (q (w 0xb0a10ec1e90439 0x4c004800f02fa 0x227a7a3ce570336 0x146c28e849907fa) (w 0x3d2e11f8a4e9e93 0xc327a6c22714f5 0x81c1884f4f9cae 0xd0c1a384749ea3)) (q (w 0x3d56111802e9ea7 0x8de16582370669 0xf2a194c69b0651 0x16e42d1469b8a7a) (w 0x3d5e11f82208b73 0x1b827acc36f14d5 0x3d7612c8f5b8b0a 0x11da7afc09718c9)))) (q (q (q (w 0xba7b0c6070c12 0xccc113822f14f6 0xff428e870b0da2 0x4d428987671126) (w 0x19443d6832702a6 0x13bc3d64f638296 0x52c7b18d519aa2 0x125c1fc8b1a9ec7)) (q (w 0x3cd4017436d86da 0x54c3ba831103e6 0x3d8e0918f630a26 0x33fa7b2c1ed0b71) (w 0x1dca7b1cd011ec6 0x3d267a4851b0932 0x383e3dc8e0f1831 0x13bc47a8c831831))) (q (q (w 0x3d6a641cf491c1e 0xfec3b74f5b84ae 0xc32547ca8f0ec6 0x8141884f6783e6) (w 0x3d8a7b5c3391ed3 0x19443c54f6382aa 0x11841d384c89edb 0x1df27b7c6490c8e)) (q (w 0x1e02624ca611892 0x1e62530ca61153a 0x3dc63c58a9d8ca2 0x1e52677c1ed19dd) (w 0x2aac3ae4f738c9e 0x3dde03287709eeb 0x3a4a7bcc2451cf1 0x1922749c19b001e)))))) (q (q (q (q (q (w 0x32ea7bdc62505e2 0x185c4054f7d8c2e 0x3e065818e549eff 0x1fda7c1c61713ee) (w 0x3da3fbc59f069a 0x19544314f85814e 0x3e2632a882c9f0f 0x22cc7c5c6551195)) (q (w 0x19544a2870c9f1b 0x3e4632a870c9f1f 0x228c7c9c6511161 0x276c25e8f7c9f2b) (w 0x18ec397851a9f2f 0x1b3c48c89870e5f 0x16bc4764f998d96 0x3e7632a88f09f37))) (q (q (w 0x14127cfcf8710ad 0x22fc3b388bb0932 0xb747a34fa18b52 0x367c3364fa385ce) (w 0x3e8e7d182be9b3f 0x3e9630984d71a59 0x2afe0ca8207157d 0x1682596c8d91659)) (q (w 0x3e9e33a8e551d26 0x20426d6c3fb1b59 0x202c1a88fa98b6a 0x9dc3f58b03097a) (w 0x22ea7d5c54d0c2e 0x22727d6c8eb0caa 0x3ec64498faf8caa 0x3dda7d9c0650ecd)))) (q (q (q (w 0x19544754f778caa 0x3ec47bb8fb29f6b 0x11b47a88fab005e 0x331e663870a9f67) (w 0x35a447c851b033a 0x30742bf83550922 0xf241c4859f0a7e 0x794280835d079e)) (q (w 0xc443f584d708ce 0x19d44d586710cda 0x1c2368db1005e 0x36c42c08b61050a) (w 0x19543b84d699f66 0x4d46b4830e9f67 0x52c33a8f630a26 0x54c66981530246))) (q (q (w 0x16fa6b4c02f0a26 0x39c10286231e42 0x16fe33a8f510622 0x1d8c44d8bc114e5) (w 0x3ede547881d113e 0x383e7a484df1c1d 0x12641fe8bef14e5 0x3d2645f88210ece)) (q (w 0xcd42ef8f371f35 0x1c2c38286d1145a 0x2a3c47c8fa11c1e 0x3cde01785a90b5e) (w 0x3ee63b982cf0eb1 0x1c2c368833500ca 0x23e47db8f491c1e 0x26245394fb7805e))))) (q (q (q (q (w 0x227c44987631c1e 0x15ec5ad4fbb903a 0xd741ac83cf155a 0x18ac28087eb0c0a) (w 0x19c43368467053e 0x3ef633a89ab061e 0xccc198822f1f71 0x3cdc7de8fb69f7f)) (q (w 0xbc2c08f7508da 0x52c091815319a6 0x19d47b18513026a 0x25326b4cd69005e) (w 0x3cde11883fb1782 0xaf259ec2311679 0x240078fb782fa 0x23e4663851e9f7b))) (q (q (w 0x1244262842b151e 0x19d40e781d50c96 0x3f060ce82eb005e 0x2a3c47c8cc70a39) (w 0x135c28083590b7e 0x3d444b986710c46 0xc440f28fc11cae 0x6741758a25005e)) (q (w 0xafc160802f19a6 0x52c091812502a6 0x3d8c289813505d6 0x3e822dfcd690cea) (w 0x39ac01788f91eee 0xd7c5148f84998f 0x73c0ea8cc70856 0x3d447d887eb03a6)))) (q (q (q (w 0x289c33a89ab1cd6 0xb0415f826f04fa 0x9f47a88e6a8857 0x331e4d5830f0fd6) (w 0xd941b385011375 0xb9c16e8cc69eef 0x3e142158cd29f0b 0x52c091812502a6)) (q (w 0x19d47b18513026a 0x10ae2df8d69005e 0x2cf42dfcaf31b41 0x368457980569ad3) (w 0x22c23580a695e7 0xfec6108da08117 0x23ba7c2c2311ec7 0x25327d0c7b5064e))) (q (q (w 0x3bda4c4cda11312 0x3bde0178a8f11f2 0xbc21585131e31 0x13b427486da8857) (w 0x1b6c18f868489d3 0x135c28e44ed8662 0x10ae0a9842a8db7 0x10aa78cce571f45)) (q (w 0xb14325442b8a22 0x3f0e32c898e9f83 0x3f1632c86531181 0x194c41f4fc79322) (w 0x22cc32c883e9f93 0x3f3603287a89f97 0x22e429c89051eb1 0x32bc6e28bff0d92)))))))))) (q (q (q (q (q (q (w 0x195c44987ad117a 0x1d9a7e7c22f0cb2 0xbc7e78fd18cb2 0xff411789949f9f) (w 0x207441087590f3e 0x2e94017814b1f9e 0xbc76085131f8e 0x144c5d28eaf0856)) (q (w 0x1ca7e7c42b005e 0x14e47ac4fd38af2 0x3f3e0a98fce9fab 0x19644258a730eb5) (w 0x3d24707870b0da2 0x4d40a58fcb1f76 0x1e7c5de88209c1f 0x1d644e4814b045e))) (q (q (w 0x144c7078823102a 0x3f3c2158ec1005e 0x196442b4e0f82a6 0x10ac7078f499066) (w 0x1d6c2898d5e9c1f 0x21226afc42b005e 0x20f44c786551f2e 0x10ac6af815f05d6)) (q (w 0xd44405498f9c1e 0x276c30b8f25097a 0x3f343a84d5f944a 0x3eee32c8d729c1f) (w 0x54c017898f0a26 0x3f360d88de2931f 0x226a7e7c4991779 0x150c31b4fd79e2e)))) (q (q (q (w 0x8bc5de4fd98a8e 0x54c3d488930ec6 0x227c41c84990296 0x2ef40a98e9c977b) (w 0x1d447e787669d3b 0x26543dc4fcf8ee6 0x32bc3d64995917e 0x256c38586590da2)) (q (w 0x52c7e783fd132a 0x263c2898e9d177a 0x54c215802f1d82 0x8bc0a98fd092b7) (w 0xbc2898e9d12b6 0x3f2c4c7842b1d82 0x73c2f8495b8856 0x10ac4ad8f48931f))) (q (q (w 0x256e3f58f828857 0x10aa4cac2c50581 0x3c8478b442b8a22 0x32be2bb864a977b) (w 0x398c77589e30305 0x3a8c0044e9d84fa 0xc347288e929e43 0x394455f87ea9ca3)) (q (w 0xd2c2b14abf9356 0x308428e4e5186a2 0x3c5c1298fa69843 0x7b45664f838b5e) (w 0x3dec6e28abf1f4e 0x1faa55fc9ab183a 0x19944d94c1d8b6e 0x398c0c18eea8ccb))))) (q (q (q (q (w 0x289c74e49b384fa 0x22b27e7c2eb1e7a 0x395c5a34fdb9d9e 0x3b460838ed09fbb) (w 0x4727efcd1f1cad 0x25347d04fe180b2 0x119450d4fa18662 0x1f6a232c0f901e2)) (q (w 0x25144ae4fe39f22 0x4c4d44fe5861e 0xa7c3f549a98012 0xb0401184649fcf) (w 0x22da232c0c3166e 0x1f1a7f4c8430cb2 0x265a7f5c7db0cb2 0x447f54fed8ca2))) (q (q (w 0x24d27f7c0150016 0x19d41a88011069a 0x3fce2c2864a9fe3 0x33aa7fac09f01e1) (w 0x1fac7de4ceb89fa 0x27e04f811a9f7b 0xb0400480231fe9 0x3eda061c0c30dea)) (q (w 0x19644604fb78302 0x3e667cc83349fef 0x1da7fcc659117d 0x141c54ffb80aa) (w 0x2c0c7838e549ffb 0x23ac7bd861717fe 0x3a8c7d14fff91de 0xd44705500184fa)))) (q (q (q (w 0xb741398e4aa007 0x2f6412c8f82a00b 0x2812212cbcb084a 0x19d45df4a058cea) (w 0x3ab67568628977f 0x3a0633a853d1d01 0x19d40ef81d10ac9 0x40262408670a00f)) (q (w 0x4a2805c5131125 0x4036081894519ce 0x1c7c45c83710391 0x1b741ee8bc30e22) (w 0x368428e88bb07ea 0x1b243678905130e 0x124424b84930666 0x1eb40a08c47064e))) (q (q (w 0x18c42fc900d1ae2 0x230443888b51146 0x726805883d1e7a 0x1264623900d0f59) (w 0x228c41e88c1117e 0xeea0e4c42b0392 0x2f44cb44938216 0x40c4a28129092f)) (q (w 0xbe4004471f9a36 0xfcc07c8bbf05e2 0x368428e84911ffe 0x29a5e1c0330a36) (w 0x3c425e8c6517fa 0x1b4419a82c501f2 0x265c0198bc30e16 0x228447081270216)))))) (q (q (w 0x1eec0a08d710a26 0x4a40fb84969787 0x36d224bcd1b0622 0x2f0c47a8499059e) (w 0x35c43dd8141092e 0x228403287750e3e 0x20c442685131a36 0x194432a8f3d1162)) (q (w 0x7260e4842b005e 0x40c09480bd1fc9 0x20442f38644892f 0x35047d585c11d86) (w 0x346c4d5861716c2 0xbcf 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,411078048925814595148352666896638757109794),(14,1349335297463611990350640413746811213680492578),(15,886463599420017561080559157320),(23,1425454),(30,7822338328240803946633),(32,1818831),(33,5111756551216299013700069774164103),(34,1544788004676763680),(41,1950157048700657686),(43,13577312604388730871887),(46,6678496061790232928400),(55,111225640025577860218232911),(57,73451025236729929615917256),(68,534854176828936409132123234440),(69,1103480875222524053),(78,102265051635847),(79,8117382631936224346265),(80,1094477526070411403),(87,122059751022797),(97,564556275254118716381108314247),(98,7932973744041330139274),(115,139104597450925),(118,9298240007917235052746),(119,999918426704257174),(143,8302034744997255028884),(186,12550791207),(190,873790146729820294),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(195,14905419600110310195234),(196,873791246241448070),(197,873793445264703622),(198,873797843311214726),(205,107214464712872),(210,1040453574210543751),(211,8892357580805304344770),(222,71939609680754869359984774),(223,1035927981531660455),(224,1035923583082487942),(225,1035927981128999046),(226,1035927981531652230),(228,2810198825072190970280462731200831844461789232),(229,8191327264457543041159),(238,12987052816778052313120),(243,1342104577746755594),(252,837765199746654346),(256,139104395927753),(269,6715407572583371309190),(270,71937986182620551457398957),(271,1071952929991475249),(283,11806208971389213605905),(305,1080969475564880016),(306,299615645646426766220475121711),(310,11289920815357093109778),(312,101167352160403),(314,12550840467),(321,837769598330101906),(322,1089971177462849682),(323,1089973376486105234),(329,9335137990867450216649),(346,138555110088899),(394,6899906535768877908119),(404,2515266397298923014271456770277404),(406,7627097171416228316220263823319101),(426,1121528814205984976),(438,3579060206902842753046),(440,23757471843),(442,1121523315976560841),(443,1085489569880154247),(446,101167351947411),(449,1040453573673607303),(451,1035945575865450695),(452,963883583378350214),(453,1035941177416278150),(454,1035947225669755014),(455,596756016009306079611418329248),(459,869295894494970001),(471,12618036865563303231567),(472,8523395679932774531207),(473,155187536629009941001522088499809878556706),(475,8892402629995448893585),(477,113263389532298),(479,1504253408134668358),(480,13245271208861257801798),(481,55497094438978851718890720393313837074),(482,307042076661126502511570075692),(485,130857051988138),(500,114363102478534),(501,1121502422369714342),(507,1896072624640639014),(513,1080992019110232231),(517,8966117537701803770003),(518,8412670175645416308881),(521,589324142725232530311913488470),(527,8892357580805304238225),(530,344405803145160607900246551590758344007825),(533,8265145753303577272473),(535,1080987070167130256),(537,11437526291494759243798),(541,3813882065134531181969828853543102339344777250),(546,117661972979858),(547,133055135768722),(548,1013431976714764369),(552,931043344219167655751412285492),(558,959382731456159922),(562,6789226065828324253831),(571,1121530463943147702),(573,14564352151),(576,8966180596343327277250),(581,616563661100750440629039333570),(585,927853687048986779),(587,8965991420965627863193),(611,1117015867454570701),(626,138553498763357),(627,122408351372412926619615298),(628,123314123386407213708361757),(629,74962256325246109491781798),(630,29231147898225489307122973059942490050185186770973),(641,138553499295900),(642,34156139337730741036646417),(656,299615645461932318729022152721),(658,139104932995265),(659,136902151168176),(667,139104396001450),(669,13892845718),(671,16242229475),(687,128106460790951),(695,5111783787408652626005323712725159),(698,1657439569421598768),(700,8892402627246401388689),(704,12550774938),(707,72846377841457033391915177),(708,76473745663680668939780273),(709,1080992019110232232),(710,74962293209714411527602344),(711,1117024664621220008),(726,113812004118673),(732,1071969424813433002),(735,13614206086488030568480),(737,1135039063399170220),(749,1103514961828012178),(753,1089984369185931311),(754,31435871654542306642878486),(755,2821383229231421266017858149788468188925862033),(757,133603213631658),(758,8597218681173656813736),(765,931039112868091513011654033446),(766,1819518576525467666),(778,13724936101522781667380),(784,111230141562606080072745008),(788,1117027414004564148),(789,1117027414004367540),(790,911191879182720413592772280353),(791,9298276039463032750258),(793,1020120928945452853645913292880),(794,1020099166546597742856454406176),(799,1008905284121591904),(801,131957033476281),(817,97020909219052508233990176),(818,37783396393906147640672288),(819,7627097172625338603273428251639856),(828,14351864145614343323654),(829,8781686129060195459211),(830,14315123789751604543522),(831,2312442300355490579888528234397714),(832,14942159955973048975366),(833,15089733908562725388294),(834,15089887040847405711394),(835,279805884750272098667825020966),(836,34155991687204313848217632),(837,1932097572630560800),(838,3547439),(839,3285257),(842,3449113),(843,3547417),(844,14647165183078376472610),(845,1094505566838562986),(846,3187043),(847,3187015),(848,1661876646850379798),(849,127006143865007),(850,123709823844560),(851,3186987),(854,2629935),(857,26599578134329822517215302),(860,3055923),(861,2892087),(862,3449143),(865,3547447),(866,106115221545129),(867,80273610948675),(872,3547457),(873,3252579),(874,9335137992517187346592),(875,12550791334),(876,74962293209726508034818248),(877,1585388571379499040),(878,14942313105852063088706),(879,76473524280231585990164684),(880,616566986126446297864182628528),(882,6494033124652764766344),(883,4665511348960878666577369881968834),(885,3481935),(886,3514703),(888,100957481194278136622710854),(889,37782510927659966457446429),(890,100616656593031),(892,3514711),(894,3383643),(895,1035908187906162790),(899,9335142504911968256201),(900,122058072916121),(902,1089951383434608754),(903,1080944184179867760),(906,71939646596776408078729384),(907,1094477526137757862),(908,684626314707345437),(912,36573843362462369485094944),(914,8929061901822569136274),(915,132506319446221),(916,702641815480746012),(919,931037304349329544275680493600),(920,8892344075504450085024),(923,102816082534539),(924,1040428282691272873),(925,112736502093620529255030818),(926,1116972981198831736),(928,1139544312227045589),(929,11745411211),(933,4316799350066922192914),(934,16980541681),(938,130857722667147),(939,5050916750347700426093199841665169),(956,684627416971264024),(973,68917073721256414755258518),(974,9187505488733838868674),(990,8744783628215627874498),(991,1013431976244936864),(993,819735405792378934),(995,837749804301860922),(997,864771402066083904),(999,122408203798455938494070850),(1000,1139544311555645621),(1001,927821796849270862),(1003,963869287847886934),(1005,80273610948698),(1007,1008886590141939808),(1008,64080595611984007657504902),(1009,11437994741722710990886),(1011,1035923583082487945),(1013,1026919683100868776),(1015,8892402621749313249456),(1017,1135006073687965820),(1019,71939794157218200886567112),(1027,589329584920792354225089265858),(1028,139104933011697),(1029,1099011914909532372),(1032,9187505488733100589209),(1085,1035943925054292115),(1147,1639378441399271468),(1148,8855301942176215605295),(1149,12322934001327489499206),(1150,196819561537571),(1151,1026942225639678146),(1152,1071978770998051017),(1153,38219929817918142491045490299267252418),(1154,3383655),(1155,2941249),(1156,9150621011627119288416),(1157,9150621011629736509529),(1158,69518842983037269615321177),(1159,3088695),(1160,9150666047626010296409),(1161,1071978770998075537),(1162,36574286156398625823326246),(1163,1950155949793017888),(1164,3449209),(1165,1445722007819452472),(1166,36574286156377732283760672),(1167,3088753),(1168,299616552525258935523852427281),(1169,133606233923782),(1170,8412692696941886718105),(1171,3383599),(1172,9187577559523492823249),(1173,1697910392007360544),(1174,299615645461932312132019552281),(1175,36574286124865180886564896),(1176,13872496542763753201752),(1177,15973843139),(1178,8781668103664690380938),(1179,3088743),(1180,9335147005764091469994),(1181,8855473062466563088465),(1182,2028448957264014187371642338213922),(1183,3481959),(1184,100617260703894),(1185,614090803816416130059610947782),(1186,12550643851),(1187,307042076661049923723839471650),(1188,11142297321521979711530),(1189,828762948495417479),(1190,11806425149669892284448),(1191,1080949679992873053),(1192,8855139778499468304443),(1193,14899478675),(1194,108205613165563492789141574),(1195,122056529354887),(1196,68916963040788673358667911),(1197,626472924476817989062301679784),(1198,8965991420966902775942),(1199,123709957521553),(1200,968376736503873622),(1201,11437526296992653131814),(1202,9298276039463032791218),(1203,999917328803635350),(1204,3023207),(1205,8302034751047790174353),(1206,132502896615594),(1207,16174669997),(1208,8929021365024385925136),(1209,139104596893867),(1210,15101075606),(1211,139104396050640),(1212,1121523864993988761),(1213,1139547611231568050),(1214,1139543212849643722),(1215,29319661219450040407744537),(1216,1013431975909335193),(1217,14429716633),(1218,963850593868234838),(1219,3514721),(1220,279803768724178326555694850080),(1221,1445708812874547232),(1222,240188176272891670371462545434),(1223,8892402629997260775591),(1224,16912957498),(1225,707150362641645626),(1226,100616455241785),(1227,1134987379708313724),(1228,837755852756664378),(1229,76472970819351584162988192),(1230,1040449725382910154),(1231,76472970819346635487969433),(1232,9335079445721964413122),(1233,72846340947976033335353538),(1234,1139531664957218976),(1235,8781690611216795689130),(1236,8412526040113757683728),(1237,2072805),(1238,122058743955609),(1239,8412728724089973891266),(1240,3383607),(1241,73450139590326567721648266),(1242,1400655221998616608),(1243,19647073926779507122053142),(1244,2810167),(1245,16980418780),(1246,3449175),(1247,3383639),(1248,3088727),(1249,106114617548960),(1250,9150548936445525671993),(1251,1040432131183337622),(1252,9150593984536427307062),(1253,2892119),(1254,9187573042176412975271),(1255,9150593972441799458873),(1256,122058341351563),(1257,14315123807345938333762),(1258,9334921798841869369497),(1259,7121285487298574753916),(1260,999901932352118931),(1261,1139547611231617208),(1262,15973753047),(1263,869297544769192109),(1264,16309330098),(1265,12550815883),(1266,29319845722916825407553568),(1267,67102135172563114608607318),(1268,102814740168794),(1269,1071959527463968934),(1270,122058341269643),(1271,122060220686486),(1272,129755929600175),(1273,122060220588192),(1274,132504104665263),(1275,1139547611231699122),(1276,14429716634),(1277,133606502359210),(1278,15503990991),(1279,1071983717189550255),(1280,3383631),(1281,29319698112943136233275424),(1282,9335137991416534663313),(1283,1139547611231748312),(1284,2941271),(1285,132504104575136),(1286,123708011618457),(1287,123708011634841),(1288,127005875364010),(1289,130857387450534),(1290,13208413754460270542886),(1291,783706608773414958),(1292,121508115734677),(1293,116560246309013),(1294,16309330130),(1295,614091106047893552814687125672),(1296,1071962826468614313),(1297,102816619602090),(1298,16711983288),(1299,842274297670213779),(1300,1085498366644265136),(1301,594283158208390865837534789776),(1302,3481969),(1303,116011027546259),(1304,9335119979767274209474),(1305,1661894789933236280),(1306,1116994424628682904),(1307,11806208971939372072977),(1308,1071974922774503559),(1309,118208037339289),(1310,1116998273120780461),(1311,1035929631336022183),(1312,999917878962053270),(1313,1035877396009836583),(1314,1035927975893524519),(1315,12550750259),(1316,12549775403),(1317,299616551934913576221182001177),(1318,102816753819802),(1319,1071959527463968941),(1320,2028448957264014187361744988487686),(1321,29922832695026112912244742),(1322,1693488165703065656),(1323,8965991420966903046278),(1324,455616342022563348727372857480),(1325,122058744225949),(1326,8781650092566124880007),(1327,36573843362457421347078166),(1328,1116998270905163831),(1329,1139547611231748280),(1330,11806479192865622130720),(1331,9335137994166119268546),(1332,13872496542762075086873),(1333,13208332681418425950255),(1334,16979501165),(1335,130857051578507),(1336,596759038729692485308101558416),(1337,96718529974000387191210001),(1338,1139543212849643690),(1339,16980345005),(1340,1103505068840812700),(1341,130854434504879),(1342,139104597450972),(1343,1116999922856960055),(1344,1445686270402904086),(1345,139104932823221),(1346,130853629149353),(1347,122058072866969),(1348,16980344941),(1349,1085497268072218825),(1350,11437765008663691845682),(1351,1080977169931051089),(1352,1693488158186602552),(1353,999901932351963226),(1354,71939646493174924548374592),(1355,1080959577744744497),(1356,8855301948225745174700),(1357,3023191),(1358,138548666392600),(1359,1445717610041311280),(1360,864770298594459695),(1361,8301899612813741522991),(1362,3449191),(1363,73148203409419531283742855),(1364,1026942225639629000),(1365,927847080649941009),(1366,614091106047893552814687387848),(1367,9039931536143424225474),(1368,8412728726839155589314),(1369,113811198918822),(1370,9187505493132019597506),(1371,1116998273120706712),(1372,1026942225236975816),(1373,13872496542762007986201),(1374,75264635363109006095352008),(1375,626472924034073613295605432473),(1376,5132063720829920483788770644697288),(1377,13893132463),(1378,1035929630799093894),(1379,69519986937908557633470598),(1380,8486326530506415587462),(1381,8855306449626147848336),(1382,1089973926376145066),(1383,62871522186868501603516555),(1384,7121280982050149761170),(1385,68010268680587349425651862),(1386,9150454355355659141272),(1387,8892357587952331268290),(1388,8539496118570289373311757392994342),(1389,1094477526070509718),(1390,76170628670472686065156252),(1391,74961702850856956909060248),(1392,123708011446419),(1393,133056746307754),(1394,106115154387104),(1395,1013431976714641568),(1396,139104060383445),(1397,15100756113),(1398,977398780709626007),(1399,12550815901),(1400,14899429409),(1401,34156139369260889183739936),(1402,133603213631642),(1403,133605831188693),(1404,16040329366),(1405,12550619275),(1406,123707608735891),(1407,12986944727638752886809),(1408,1121530462063894697),(1409,136905573990569),(1410,999917878962176135),(1411,13208413754460270772294),(1412,133605831123122),(1413,16107044923),(1414,995408229403074696),(1415,1094498968359362743),(1416,8302034753246612430993),(1417,1585388571379564624),(1418,134156727935186),(1419,34156139369260889183813712),(1420,9187564047074940551344),(1421,29319698144468883111936022),(1422,106115221397657),(1423,2028466291749516060052333485178886),(1424,8412728726838417309849),(1425,134702725243050),(1426,122056059568273),(1427,1099011914909311159),(1428,122058341351581),(1429,1094498417932353582),(1430,1089970077414260850),(1431,9335174029561080512725),(1432,842273746773524627),(1433,569519521424225367597751271618),(1434,109413756493959),(1435,101167352135815),(1436,96718234826095207838384153),(1437,1121523865061089449),(1438,111225344855148633803726895),(1439,1544765462205054998),(1440,616567892894588977933727752392),(1441,1121520017039089872),(1442,623996742240588306150480822446),(1443,8486331036855090659496),(1444,1121529912375042229),(1445,1974494),(1446,824256049930616982),(1447,2515308503280075497729613917339700),(1448,950360688727310483),(1449,1892574),(1450,9187550532427432263849),(1451,8781690634856899731625),(1452,1121529913046130869),(1453,589329584920792352575284904130),(1454,1121530463808970968),(1455,122059751022731),(1456,139104933011692),(1457,76473561164708137047490754),(1458,1139547611231781084),(1459,100949475365906288218857546),(1460,1121529911972389045),(1461,29319845718421472788291606),(1462,5030592245946530158944270576828599),(1463,122056529387659),(1464,102816619602074),(1465,9298276039463033012434),(1466,123709555318977),(1467,100949475338882491699814470),(1468,1585381974309797920),(1469,36574286156395326617550880),(1470,1040450275608486035),(1471,1949903),(1472,1121530462130938039),(1473,14429905050),(1474,1532043),(1475,124806851911818),(1476,76473524203658295884832949),(1477,73450729886136926427553966),(1478,1013431975707648145),(1479,122060220399751),(1480,299615645461891771489036132384),(1481,4888650045273050160963861810184224),(1482,16175128798),(1483,7121276478999942758446),(1484,106115154485424),(1485,133603012305043),(1486,1139547611097399465),(1487,828762948696940713),(1488,16980541613),(1489,76473450466229296280797378),(1490,927843787483856943),(1491,7121285480150943867004),(1492,102816753819818),(1493,7084346957107501006992),(1494,12618009843415447429145),(1495,7464553199813961816979552584138841),(1496,14899478551),(1497,122058072916103),(1498,15101255833),(1499,1843407),(1500,594269556353898501132059508880),(1501,1071986468854669517),(1502,76473450493255292292710576),(1503,1085490119702847633),(1504,97025631585535377879203872),(1506,1121530462131069129),(1507,1932097572630626384),(1508,118761685926041),(1509,9335079443521531822237),(1510,34349391983192909070833691958862412966622522867746),(1511,13023910282176974159889),(1512,11806353092076122865689),(1513,132504104468625),(1514,12550815917),(1515,72846562344932065333076169),(1516,1085498367919333552),(1517,8412683683694915371161),(1518,34156139337732942207516704),(1519,133606502359242),(1520,16980345037),(1521,1139544311555875029),(1522,1139544311555596466),(1523,7674768884197953249416),(1524,8154397742012795330696),(1525,1445708812874612768),(1526,4464548965583463874585),(1527,1445708812606111776),(1528,8117288054694580723851),(1529,9335079445721360433346),(1530,999917328870719511),(1531,1071983720075436198),(1532,16980517084),(1533,1932097572362125344),(1534,1121529911972421813),(1535,139104933011682),(1536,1661881594719895584),(1537,9335169526510806311126),(1538,133055471313042),(1539,1008927826257715356),(1540,91284893901607603404111910),(1541,136902151168160),(1542,594283158540468290710104785064),(1543,8966117537701804040339),(1544,1589806406348177440),(1545,8892402627796627038377),(1546,12953452701),(1547,34156139369260888915304480),(1548,12987052816778589241376),(1549,8781695141206782566535),(1550,9335119979765126553768),(1551,15973671119),(1552,34155991763780352531103776),(1553,34155991763778151360233489),(1554,284755528881373903497283764246),(1555,8965991420965225054342),(1556,999899733328871571),(1557,11437373169657520111641),(1558,1139547609419415733),(1559,626472923923402159352547131552),(1560,139104530170037),(1561,139104530301109),(1562,1121523865061171369),(1563,74962367014717751138255046),(1564,67103352950434546278785162),(1565,122060220350599),(1566,8191327264457945694343),(1567,12214837302),(1568,102816082509963),(1569,819741454247182390),(1570,1013428126947156118),(1571,4612122915974116933661),(1572,1116992773347090489),(1573,102816284008602),(1574,873792346357121158),(1575,1094505566838538410),(1576,102266796220470),(1577,8412728729037172129949),(1578,122105197422654854925770786),(1579,819754099772031030),(1580,139104060448981),(1581,133605831155925),(1582,132502896590993),(1583,12550791322),(1584,133606166700245),(1585,122056126701715),(1586,119311374639250),(1587,8781695141208057569449),(1588,15101026461),(1589,100615448510550),(1590,133603213615274),(1591,8781668105864854454410),(1592,1071980969953935498),(1593,8302034753246746648721),(1594,106114214731921),(1595,106115020095641),(1596,106114483224721),(1597,12483739702),(1598,133603213394067),(1599,36573843430029008950460454),(1600,36574175471422335722389542),(1601,7140032177226189398194071995605024),(1602,601708682971470254828078858434),(1603,1121529913046163637),(1604,106115221553297),(1605,122056059527303),(1606,12550750355),(1607,869296444452053046),(1608,4827785482278861670450123736801302),(1609,1071987015254663341),(1610,9150670557827942441133),(1611,14429905056),(1612,873796744135131270),(1613,8966135548799832473746),(1614,601708380518645410685210747014),(1615,1661894790738673720),(1616,132502963740842),(1617,1040432681274695830),(1618,8781523973630522900614),(1619,118207634554970),(1620,999887088743792779),(1621,684600475714592801),(1622,122060220399763),(1623,1121528813870317752),(1624,72542670417323005469524112),(1625,118210050654355),(1626,8781690629910171271334),(1627,968357492902936600),(1628,1040455773166624934),(1629,1139544861177446556),(1630,6862837375892594237487),(1631,122059683356753),(1632,15369437304),(1633,11031603344631304355874),(1634,279794095952418218034696757270),(1635,76473708517959602950963354),(1636,139104060088499),(1637,1445681871819456550),(1638,132504104665261),(1639,1049460773398061206),(1640,1445686270402904102),(1641,1008919575893114927),(1642,8265010628267090763823),(1643,8892348568106947690634),(1644,8523395679932774949014),(1645,7896075754493575372886),(1646,963870386017198219),(1647,873799495061913738),(1648,8486511180284925698087),(1649,9003020029747459407968),(1650,1121523865128444088),(1651,84122774093914),(1652,122059751022790),(1653,139101979648157),(1654,9335174031210079281335),(1655,132506319282349),(1656,1121530463204548777),(1657,1080943082922958895),(1658,1080977169931173935),(1659,16913121358),(1660,13577312602188029493265),(1661,16913399920),(1662,14899396641),(1663,16913006656),(1664,16913268832),(1665,138552290271310),(1666,138550679658550),(1667,16912924726),(1668,138553900974171),(1669,16913317990),(1670,9150620988537844391975),(1671,8412584591307564245127),(1672,891803995953234055),(1673,73147133340642768407642226),(1674,564559297937638673671957897362),(1675,837768498281513018),(1676,71939498793112749145948328),(1677,102815075868819),(1678,12550750347),(1679,139104865894573),(1680,864790096045736000),(1681,824256600088977543),(1682,12550799535),(1683,1085464278964977830),(1684,122058341294227),(1685,1004408278140788800),(1686,36574286124867380446691360),(1687,864793943195304000),(1688,71939609680763667063554182),(1689,1094505566838505638),(1690,8486466149785069477952),(1691,1094505566905884838),(1692,1071958427885191337),(1693,1860043827621675046),(1694,121510397894802),(1695,9003105604190109843602),(1696,9335151513211741028498),(1697,999899733731573907),(1698,9335169526511208620205),(1699,1139541562776576173),(1700,1139541562776477869),(1701,139103388950701),(1702,102816082665626),(1703,1071958427952341161),(1704,1134992876393734237),(1705,1008891537675518010),(1706,15100747926),(1707,1117025214175510701),(1708,1116976276981891161),(1709,12953452689),(1710,299615645461932298936269348881),(1711,76473745663666372201390233),(1712,36574175471427282584936465),(1713,8264979100320718872634),(1714,139104396050608),(1715,999917325514940563),(1716,279807093454708262015361998880),(1717,819734302320672815),(1718,8191228165471377375366),(1719,14429716615),(1720,138548934877277),(1721,113259362074671),(1722,53199082463666751790989448),(1723,6789163015433541066887),(1724,869297544567840928),(1725,1071953480082858119),(1726,1071983716652630151),(1727,7674638261117061898385),(1728,7195099482442733838508),(1729,1071980969685639343),(1730,102816082485383),(1731,138553297805468),(1732,9298172445125053251740),(1733,1071959528067948713),(1734,1121502421899878560),(1735,134156727574675),(1736,1085470326346080422),(1737,36574175493945280184918033),(1738,1071983716719779975),(1739,8412728724089973784721),(1740,9335115476167445512386),(1741,132506319184045),(1742,9187577558973266985127),(1743,9335115457474271305909),(1744,12987016787981905813536),(1745,13577348635934797389872),(1746,963876434941231120),(1747,134705611301043),(1748,65289410570967669760229521),(1749,13577943169909817737264),(1750,626464154967882281909592916000),(1751,1121528814205984944),(1752,139104932954293),(1753,139104932995253),(1755,136902151110825),(1756,139104060121269),(1757,9187505488733570433170),(1758,133606166700233),(1759,1121529913381609641),(1760,614090803558139179633424572587),(1761,76171477315281164491440278),(1762,139104933011687),(1763,75264229494205887253414082),(1764,1071962825931727018),(1765,9150422813659485626426),(1766,9150548930945954291766),(1767,1121523865061171383),(1768,1008889887535603799),(1769,1117015867252736089),(1770,7896134288640320413774),(1771,869295345208991904),(1772,14429716630),(1773,1103483076057931942),(1774,576949579732942313738684973250),(1775,8929233021562488823895),(1776,106115221545133),(1777,8929061902373466046630),(1778,1818799),(1779,130853696299181),(1780,596756016009306069164849627289),(1781,130857521504425),(1782,6457112607209724887118),(1783,7158178969947227742342),(1784,15503966383),(1785,134702725243055),(1786,8006823787224095662220),(1787,8892199938323725557814),(1788,8855364996965891448886),(1789,7121262966551994310710),(1790,4624946529753759811187359830524064),(1791,564568668182809485254904529056),(1792,12987016787981637378080),(1793,84122774093878),(1794,554662729721712285920464666768),(1795,1008925627905581208),(1796,127007553347719),(1797,1071986468854546636),(1798,9150454355355390812312),(1799,927827294809350172),(1800,13208337187767973437478),(1801,114912791191690),(1802,1071982620563849420),(1803,130857253486798),(1804,15973785806),(1805,132507124932784),(1806,9298194954321929101383),(1807,75264635363083714307678358),(1808,133602945056915),(1809,7084252339176946802713),(1810,74962256325246109491724454),(1811,564568668182818492454092210336),(1812,9298276032309361516649),(1813,999900284628238483),(1814,1099011914909589718),(1815,8781713152855103619244),(1816,8966180596340978229422),(1817,12953518237),(1818,8265069165717538734161),(1819,9298240007917234651306),(1820,9150675058121249792105),(1821,589328374629706489465985630342),(1822,1116991675178483832),(1823,15101075640),(1824,132503701938349),(1825,36573843403009611417452576),(1826,74051171000359422397972512),(1827,1067447680156934282),(1828,102816283811987),(1829,968375087236792473),(1830,76171477315281164759933111),(1831,9335169527061702672557),(1832,130857454854339),(1833,68917073748281861346967709),(1834,124806650757288),(1835,8412557571359201657000),(1836,564559297457987292910505246854),(1837,9187451429043555442858),(1838,13872496542763753201720),(1839,1089995916675768490),(1840,106114483314848),(1841,1094477526137757831),(1842,68915671629080378624761991),(1843,18777373889419200718953653516160606242),(1844,1071957328440713351),(1845,1139547061408858292),(1846,1139547057717436589),(1847,1139547609755197624),(1848,136903225057464),(1849,124258371362986),(1850,1071980968007803050),(1851,9298240007917234675882),(1852,1071957328440713385),(1853,968375087236792467),(1854,1040432681274720431),(1855,69823878640316744065187990),(1856,601708682786989298892510929030),(1857,13208413754460270772262),(1858,1013416031379914905),(1859,4464580488031405129753),(1860,71939461931154746920763562),(1861,1121521114201645228),(1862,616567892008974100318041473176),(1863,810742502202212376),(1864,824254950418882710),(1865,1026919682631098536),(1866,623995229164649726271867469996),(1867,927840490828922958),(1868,8486430115490425069607),(1869,7600716159789226647569),(1870,8966081492959786098834),(1871,130854434496681),(1872,102816619552903),(1873,133603213631661),(1874,1360181098931675174),(1875,11806425149670160719904),(1876,26296534901072137126412313),(1877,11437247068317056942099),(1878,9150688575525389860960),(1879,15033172027),(1880,1008919572671488017),(1881,138554707279968),(1882,16711983320),(1883,837769598330101899),(1884,106114617442449),(1885,1099011913835569335),(1886,279794095952431733781381193750),(1887,1116988926331912283),(1888,14362820694),(1890,15101075610),(1891,87971266240647),(1892,15975425339125202829350),(1893,11806461196059701379097),(1894,67103278915737728725336150),(1895,14362239062),(1896,7896048723000072126550),(1897,626471715551038915079331922086),(1898,39549238965625904539745814821479907473),(1899,1121530463808970936),(1900,1121530462734844057),(1901,8892294512816187367510),(1902,1085498365973209258),(1903,130853629149233),(1904,1013428677307007121),(1905,564568668182813981154997411985),(1906,564568668182714883271296229521),(1907,13577312602188029632529),(1908,87971467567251),(1909,1094498968627724434),(1910,1121529912375124149),(1911,16175055023),(1912,1071983716719780009),(1913,68917073730263064254103705),(1914,1085473625216540847),(1915,39881018525347397103059999846641893408),(1916,139102986641621),(1917,13577312604388260708369),(1918,68917073752787108832157841),(1919,139104933011676),(1920,139102986379445),(1921,299615645461932311582263738393),(1922,122609908498510),(1923,139104933011629),(1924,596759038434531075377449156784),(1925,12987052816778924785737),(1926,136902151151776),(1927,616563056637872157411526312093),(1928,950361788171845811),(1929,139104530170069),(1930,963876435478102044),(1931,139104395854000),(1932,68915671624570731414888598),(1933,626466576952155204009168748704),(1934,73451025232216983602512006),(1935,130855441146029),(1936,73450656099160081632133255),(1937,97025631585535375731589137),(1938,76473745663674069454094493),(1939,626466576915257210063367504066),(1940,1139544311555612853),(1941,1139544311891157173),(1942,1121523314298642585),(1943,1139547611231354985),(1944,73146875104243433854066857),(1945,616563056637872164009267445920),(1946,1135020364116910097),(1947,626431815611830702781243973664),(1948,16913465464),(1949,1982589),(1950,2064626),(1951,1135043453593067613),(1952,80273610948733),(1953,9664700432),(1954,16912613392),(1955,68915671624575129729958038),(1956,12886425664),(1957,1071959527396843665),(1958,130854434496561),(1959,8412557571358731878568),(1960,130304678666394),(1961,188022327369750),(1962,130853696225326),(1963,1071952930192834705),(1964,108202661326189092844003375),(1965,616566986126428264773908365481),(1966,616566986126428264773304262801),(1967,119311374639259),(1968,1121529912039489715),(1969,34155991763780352463994912),(1970,1071969424813547693),(1971,12550815919),(1972,102816216883354),(1973,869297544769151130),(1974,10201571352),(1975,75264635291046463315312792),(1976,16912678936),(1977,133051108532248),(1978,927847086018789423),(1979,139103590678684),(1980,1071957328373555345),(1981,1139547609419391129),(1982,9335174031209945268380),(1983,9335174031210079502548),(1984,9187577551825501847724),(1985,626470506071753915196482322577),(1986,279805884528888647386187292704),(1987,133053792608320),(1988,133053121519670),(1989,133055940132955),(1990,16242180192),(1991,8929066391127203037275),(1992,1089951383434608731),(1993,138552827142230),(1994,16913186902),(1995,76473745663671869759520921),(1996,626434233463510464436239728672),(1997,1139547061072363632),(1998,136355683172443),(1999,16241918016),(2000,792357796324418850233786949664),(2001,68915671624574030218207382),(2002,74054860457265503704383520),(2003,8707890146113576337576),(2004,76473745636652473233457305),(2005,5132066197314424998788351638470809),(2006,16242311280),(2007,133054732132430),(2008,16242032718),(2009,133050571382800),(2010,133057014005851),(2011,7158165463545855164550),(2012,9150404794861318774800),(2013,113259361820719),(2014,564559297605610791693488291986),(2015,792356585258722879859044245536),(2016,136904768684089),(2017,16912957531),(2018,2064443),(2019,2064570),(2020,123157785583712),(2021,15033909344),(2022,73148535320217816925634729),(2023,9298280527117124296857),(2024,9664159760),(2025,4929222292725938063081496059969681),(2026,108207236141237370949656623),(2027,9334989363281035919438),(2028,206716307021912),(2029,16242098262),(2030,569521333742904006832356163752),(2031,626472622208469581314871681192),(2032,8117346603139205382289),(2033,133050705985670),(2034,8965991420965426512006),(2035,1103507265045233832),(2036,1876154),(2037,102264380407942),(2038,1134987379708313691),(2039,1597626),(2040,122608634249390),(2041,1121528812863422633),(2042,55617266144289887205113992),(2043,16912449595),(2044,16643981371),(2045,6493974576207536152712),(2046,1035941177416278155),(2048,8966144543354501931158),(2049,1071986467512352963),(2050,1094492919233421465),(2051,1040455773703315625),(2052,9335147005764360061122),(2053,14966014030),(2054,842261101785849946)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576210,get4 s2576210 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576210 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x294a38fc67518e1 0xb1c19182b30166 0xcd419985ff0596 0x1af455286c90ab2) (w 0x79410a86af124e 0x14fc0d1836f0e3e 0x22f403480671172 0x19c46cc8be88bff)) (q (w 0x2afc26288110b6a 0x42c4f480330bfe 0x1943b388731356 0x339a2ffd00d0f5a) (w 0x17fc188812903ee 0x179c80687ad0282 0x1943b388731146 0x11cc1ee85188bff))) (q (q (w 0x47437c898709ae 0x339c157804b0d82 0xc4409482690152 0x5043d68103061e) (w 0x22fc24c82cf1f32 0x10ac01788a30bfe 0xc32025d00b0a26 0x2ffc2db85971f56)) (q (w 0x3ea47bd43dd96c2 0xbe46bb45ff9b62 0x12e025882094a7 0x1d42548ca910cd9) (w 0x3bdc55fc1410292 0x3df4162835b0bce 0x39c7a881031f2e 0x10ac68d8d411f56)))) (q (q (q (w 0x135c5b086170a26 0x12f428045e79dfe 0x36c47bd8a8307aa 0x2f0e1888acd0206) (w 0x4a4749810314a5 0x7b400580bd0bfe 0x7dc4d58d1b1f22 0x10ac02585e71786)) (q (w 0xd423080f28bcf 0xf5450c80090a02 0x1814336866f0b6e 0x40c085871f0306) (w 0xc446468277024e 0x17fe28989ab061a 0x16a42d782650e1d 0x9a40de859f0dfe))) (q (q (w 0x2c1a5834d1116 0x40c24b830f06a2 0x3ca529cd1b0cea 0x19c401a8501098e) (w 0x22c2cb81831d26 0x3504775861f0c3a 0x7dc4d581270612 0x3e62263c5ff03da)) (q (w 0x29fc5f4c1410932 0x295c39489850e7a 0x131c1878129017a 0x17fc0fb8d1b14a6) (w 0x294e215802f0bce 0x19b433785971c59 0x118401b836894ff 0x3c41a8818307aa))))) (q (q (q (q (w 0x1c7c336866f01ea 0x42c14e8b231752 0xc446468acd024e 0xde28989ab061a) (w 0x19544568be90f6d 0x2fa60818f9d059e 0x2fa409480bd1f21 0xde01b81f71a36)) (q (w 0xda5f4ccc91cd5 0x12c21585e714a6 0x40c08484c6806f 0x7dc7018129098f) (w 0xdc2f38f890bfe 0x3e0201bc42b0096 0x16dc2da88111ef6 0x12e30b8b6117fe))) (q (q (w 0x16a42d78b3d108d 0x294e32a88488bcf 0x31c641e88430096 0x1cac39f85e71521) (w 0x21141b78b069523 0xeec38f8c4f0a72 0x16bc2da81f9108e 0x332641c86750b6e)) (q (w 0x3c403b81d705f9 0x19c430f8a19022a 0x1f1c0198cc90cda 0x144c09380ff0202) (w 0x2c4c08e4d779096 0x1ccc02a83fb130e 0x16bc2f38cc9108e 0x1562664c4991072)))) (q (q (q (w 0x3f547054db58a72 0x19c424084fd108a 0x3fc433a8d771992 0xb3c24c8a91120a) (w 0x205428988391096 0x5243d0875b14a6 0xb3c24c8f990282 0x20f47f88c711096)) (q (w 0x72401b8ec1102a 0x1c7a01bc42b005e 0x3e8a0e4c4650306 0x3a8c13e8dc30a92) (w 0x294e05f812888cb 0x3f3c05f84651e79 0x42c18481c888cb 0xafc51385130206))) (q (q (w 0xbac52981c9817e 0x7240944a538856 0x400468f8f1905ce 0x11944d580bf14a6) (w 0x357c7cb41c98856 0xbac32a884908cb 0x28640784a53907a 0x1f1c061802314ee)) (q (w 0x2fc16088430202 0x1c1451685e68187 0x134027851b0b46 0x1e846b1810d0282) (w 0x144c41c86750186 0x2e6c1398129107a 0x2552061c0bf057e 0x211429c860506de)))))) (q (q (q (q (q (w 0x19c467584811c16 0x5042db87a10cda 0x2a447cc8d17120a 0x30c16282e705ba) (w 0x212c24c86551092 0x20f405f867514a6 0x264441b85131072 0xbc01b81c91d82)) (q (w 0xfe478540378856 0x72652489628187 0x3fca01bc511006d 0x186c32443f985f2) (w 0x16c41db45e785e2 0x26fc21d43b78cea 0x68c708443b9402 0xb3c24c863c8f8f))) (q (q (w 0xfcc26983e092ab 0x1bac37c85f508de 0x31fc35f86c10ad6 0x19d40d1836f12c6) (w 0x7140f14a19859e 0x124c2d141c58016 0x19d40f685b30622 0x117422244938a26)) (q (w 0x9dc5fe830f012e 0x5437f445d85e2 0x84c2ab4a538022 0x155e2bb8fd28427) (w 0x2a4674987eb0619 0xedc249881107f2 0x19d470d88730ece 0xe40e286e098e3)))) (q (q (q (w 0x124c3f982f90b0a 0x155c1db86751c36 0x33ec63886510eea 0x89c33a8f3d08ba) (w 0x716289822f0462 0x1faa22ec23119f5 0x382c58485b304ee 0x19d4039853d0af6)) (q (w 0x504379449386d2 0xb3c24c87ad0aaf 0x208445188bf201a 0x15e424946f39182) (w 0x124e1db86751c36 0x17c42cb81091dd5 0x9a42b5830d061e 0x38740d18a1918fe))) (q (q (w 0xb3c24c849311d2 0x20c43ba88a111ea 0xad437986511162 0x19d40e2845d1e7a) (w 0xbc01b822f044e 0x3eb20e2c5130856 0x36c4749449387ba 0x124c6b285af0b0a)) (q (w 0x26ac1ee8bc303da 0x7dc763870e8927 0x23ac2ff84c718fa 0x8c424988bb0caa) (w 0xf3c8014493844e 0x16bc1d186711b32 0x124c263cd651e2e 0xbc33a81c51356))))) (q (q (q (q (w 0x144c01b82270856 0x16bc1d18d98838b 0x2134249cd651e2e 0x20dc423883d0ca2) (w 0x8c411381c51086 0x3cf20e2c02f006e 0x89c70d80bf2002 0xdc22e89910cea)) (q (w 0x3ed222ec1c5005e 0x235442388bb2002 0x131a2bcc0bf0462 0x117428985791c36) (w 0x89c0178675038a 0x1c7a01bc511006e 0x144c749800f1caa 0x22840328774838b))) (q (q (w 0x208416788be88bb 0x2074167889e898f 0x315c1678e3c8af3 0x2400987288de7) (w 0xfcc5894991801e 0x2c2632888b69433 0x16a431d891f1679 0x247e33786710c26)) (q (w 0x2c4e51286751eb9 0x3c00480130e1d 0x31c67e280369787 0x1f9446988811279) (w 0x22dc02588bc927b 0xdc32c865710e6 0x188445c404b98e2 0x1c141b5836f145a)))) (q (q (q (w 0x21c43ec85190766 0x247a310c3fb117a 0x247e24c862109ae 0x19b4338861f0849) (w 0x1d9c48f88bb0b5e 0x3e640a081490f5a 0x22dc439900b0cea 0x2ef2212c499117a)) (q (w 0x89c11888bb0b5e 0x22fc2638425123f 0x196432b8873116e 0xbc33a8c710096) (w 0x12e01b83031d82 0x26fc21d844b08dd 0x15b41d985e10e56 0xece1b7849907f6))) (q (q (w 0x196432b84651179 0x6c460e446585d6 0xecc26b88b90ce2 0x22dc43887d90c42) (w 0x131e45e82730932 0x3e424081d30fcd 0x22ec2d78c030ce2 0xb1416082bf098e)) (q (w 0x22fc439900b084a 0x21cc45b891f117a 0x2fc23286590cae 0x19d40258c710a26) (w 0xc0c760842b005e 0x3c443064037806e 0x119c793404b8c16 0x19d4336867117b2))))))) (q (q (q (q (q (q (w 0xde2888036884b 0xd44008834d19ad 0x131e01b8eae88cb 0x3e32310cead0cd9) (w 0x233a3f3c51107ba 0x22cc3f3891f8ca2 0x1f9e01b84c7107e 0x21dc46285af0849)) (q (w 0x23243b4891f076e 0x22cc1138231045e 0xd741e38aac884b 0x2ef633a8e0b0b3e) (w 0x1a3410a81e50bfd 0x2ef62d78bbc8bff 0x1f1c29c89091192 0x233c2ff871d1eb2))) (q (q (w 0x231c7c681a30ca2 0x229444a88b3118a 0x10962888513084a 0x17fe43b90090c41) (w 0x3a4c1e3857b12ed 0x29d45ef8e0b03da 0x14f43e886750b5e 0x34c405e80f88c43)) (q (w 0x18fc0ea81e1200e 0x17fc2da85b7190a 0x144443b88c50cea 0x17fe29e87d10a26) (w 0xd7c6a98fe50111 0x1cc0e981b303a2 0x17fc2b28715100e 0x1954465853d0fa2)))) (q (q (q (w 0x144c28888770cea 0x20fc41184251166 0x10ac3f3891f100a 0x109601b84c71166) (w 0x22cc46290011f15 0x400468f45ff817e 0x20fc2ff84248fcf 0x6f201bc037098e)) (q (w 0x2a405e847306d6 0x74c07c44258cea 0x17fe2b28807098f 0x3d22462c6591065) (w 0xf744314a75806e 0x1444328865510ce 0x19c58f43dd90ae 0x2d4061851907ea))) (q (q (w 0x261c2378473099e 0x2f1c38d4b1f8df2 0x15b434387c709a2 0x1c6a5e3c1a307f6) (w 0x2ef429c8f59163e 0x19444338bc710c2 0x21741ee88651a56 0x215440b87c910b6)) (q (w 0x214c69a885f10ae 0x216453a85110a26 0x218a1eec0370ff2 0x194432a88671b8a) (w 0x125c3d14a7590ae 0x6cc004449789be 0x135c0de856914ee 0x261c58f851906d6))))) (q (q (q (q (w 0x19d42ff4b1f8cea 0x17fe33a8715200e 0x16a430984810cd5 0x17fc2b58b170c6e) (w 0x146438089bf084a 0x125c29e85130a22 0x21841fd8b1f0e8e 0x218c29e86210fa2)) (q (w 0x34ac328865510ce 0x10ac7a48a7510ca 0x21643e4885b10ba 0x215440b88510ff2) (w 0x215c28988530a22 0x351a1eec3dd006e 0x28bc77544258cea 0x165449c442b8c22))) (q (q (w 0x186c32344978b3a 0x17fe1ae8c368b3b 0x3e7a310c5eb1065 0x9f4462485b806e) (w 0xbac05f8857057e 0x3e8a517c3dd006e 0x219c419827d0fce 0x2fc42b86510cb2)) (q (w 0xf7442d8a2f10ba 0x19444334037806e 0x1f9e1028e9287bb 0x4c775485b83b6) (w 0x1943b64a2f8fd6 0x2c7e3f58eea94eb 0x2ef672a8511145d 0x2f1e0cd80131f79)))) (q (q (q (w 0x2e2630f8b890cdd 0x300e0c8819504c1 0xb0236dc6db0ce1 0x55419d4c1d839e) (w 0x211a642c2e318e3 0x1940174cbd997a 0x335e7e8875a9993 0xcec01b4d2b80ca)) (q (w 0x356a6afc03702aa 0x15347174d7784b6 0x1fca6e1ce55038a 0x23ca708cd170ca6) (w 0x212271ec6570ca6 0x38f671e884d0c9e 0x12643dc813f0ee5 0x320e5478c830a32))) (q (q (w 0xdc756c1550679 0x370e33a8dc29d87 0x40408c80e10251 0xeec6758fc681c3) (w 0x3c7c104833701c2 0x357c17982ed1b86 0x38633a8ec3006e 0x269433683c914f1)) (q (w 0x82c78f80e11f8e 0xbb417986751b86 0xdc6af8ec3066e 0x71472a8e1681c3) (w 0x19d40aa8c77066f 0x1c7c70b8e929b87 0x370a70bce550cea 0xdc756825704a2)))))) (q (q (q (q (q (w 0x194452182ac9d5b 0x33ec2f08e29187e 0x1c2c38286c3145a 0x1d9409f8da09487) (w 0x320c45587ab1122 0x13946808a8f1486 0x1c7c24b826913f6 0x89c105824f1e3e)) (q (w 0x40c0858acd061a 0x370c2c081ed067a 0xbb433a851102aa 0xbc6af82c505ee) (w 0x38675680e1006e 0x31c224bc0651e89 0x38601b80e105e6 0xaf459b80b902f9))) (q (q (w 0x32140704a43857e 0x19ba01bc513006e 0x51c43040e19ede 0x19644244c3f8f26) (w 0x19643bf48498caa 0x195c45e4c838f16 0x2932642c849107a 0x3dbc77f4d5f8206)) (q (w 0x19543ca4dc38c2e 0x395458f4ead8f16 0x243ed4b1f8026 0x22e2761c013001e) (w 0x2f0a77bc8450cb2 0xdbc4714bc391aa 0x1e1c252889e9e17 0x3c660b28c789e23)))) (q (q (q (w 0x29c2761c8b71d85 0x33ac78c85bd04a2 0x12944254f278cea 0xfcc1fd8a949ea3) (w 0xb7c6164a958cea 0x2a3c722866c985b 0x3c64793820b0ee6 0x251470b4e458a2a)) (q (w 0x391476186591a2e 0xb141728dd300ca 0xdc0a78e33067a 0x144c28885150422) (w 0x39161278d5a9c2f 0x1d9c32c8e6d0eb5 0xb946e18fb29e4f 0x391403287671e4e))) (q (q (w 0xdc70b8f77038a 0x385e28885150422 0x3c9e32c8e6d1071 0x3c9c1728dc31f5d) (w 0xdc70b8e972016 0x144c28885150422 0xafc1378c849c2f 0xb6c5c4833b024a)) (q (w 0xc325c4c5111c2e 0x49460e4e179d26 0x3076170833b0672 0x2e221cbc159072d) (w 0x5143b24b89983a 0x1dac4d44c1d8f12 0x3b0c32c8d168ed7 0xb6c695824f1353))))) (q (q (q (q (w 0x34ae5c48135067a 0x1d8a663c103198d 0x1e1c74b81451e32 0x84401b8cc71a56) (w 0xb6c5c485130a2a 0x5143a84cc785ca 0x264238cc7190eee 0x1c647228e8f0276)) (q (w 0xdc16d8cc71eee 0xcec5c485150422 0x1c624c8cb89026a 0x26441708e33072e) (w 0x145410880371712 0xe5c2898aaa872f 0x2aae04680a49323 0x3f8408c830f09f6))) (q (q (w 0x16432c88330206 0x84401b88571a42 0x231202cc14d0a2a 0x1d7442b80591abe) (w 0x188202cc3971322 0xc0430b865912e6 0x145401b8f871a42 0x18861cb821110ae)) (q (w 0x183c1ea84410a01 0x36e414d866f1a82 0x1647c386210546 0x1661cb88570a2a) (w 0x3e1c5cd8e9d1189 0x164220c51110ae 0x29fc2f54059872e 0x184c32c8f871066)))) (q (q (q (w 0x2bba310c857125e 0x20cc43188c584fa 0x4ec3d186590caa 0x215424d88570c42) (w 0x77c4328a950a22 0x214c16282e903ae 0x84401b87810a26 0x110402c83970a2a)) (q (w 0x15b442f4059872e 0x14445cd8e9c872f 0x313c1038bde8883 0x1e6425288f48c43) (w 0x2a567a8877e9323 0x2e263cc849b1161 0x193c5964cc78ca2 0x3c441fd89108c9f))) (q (q (w 0x34ae28a851b0a3a 0x350616d8ea31d29 0x3cf47e3844104fa 0x3a7608183108883) (w 0x2925b8c10316e1 0x29608c811d08d2 0x16602c844119fd 0x2f4a08cccc10fd5)) (q (w 0x1fac4fb411d82ca 0x27de0478af48883 0x38ba5e9c1951c9d 0xe0a727c5c50b5e) (w 0x194c4474f1987e6 0x19644494f27906e 0x3d761b184cc9ea3 0x60a74ac2db1d29)))))))) (q (q (q (q (q (q (q (w 0x1fca7bbc0cd01aa 0x6447e64f7d8c9e 0x1fac0048ac89f03 0x66c0048e589f0f) (w 0x11ec3054e59801e 0x276c2ae855b0582 0x20e22adc61714c6 0x3d461fd855d9ea2)) (q (w 0x1332585cb0b108d 0x3e26244848f0736 0x20f27c5c6171b39 0x398c0bf4d639ac6) (w 0x3a4c1a7887b05c2 0x3a8c2cd8f29161e 0x9f4187804d1356 0x73c72b487b8bd6))) (q (q (w 0x26ac19c82bf0582 0x3e1e1708f869f1b 0x149a7cbc20b04c1 0x117c50d4f999806) (w 0x31c725848901ea 0x28942b78de29f3b 0x101c11985e09f47 0xac0e04fa98ada)) (q (w 0x3eae1198c228383 0x6c47d7c1db0ac9 0x3ed6127807c9f67 0x4327dec0651131) (w 0x126c4554fcd800a 0x19643d64fcf8f26 0x1dcc032889e9fa3 0x8361068e469fa7)))) (q (q (q (w 0xdda045c2a50115 0x84447c42a58a26 0x23e60608cb686ef 0x1882627c5cd189d) (w 0x11b44b046218b9a 0x32de28983ee92c3 0x31ca4c0c50d1301 0x173c4894c738a16)) (q (w 0x391e2e78edc9227 0x354276ec14b1dd1 0x5345b74d518cb6 0x268e1b289a296df) (w 0x3922039c5cd00e5 0x65402e4e498122 0x19ee2e7867a80bb 0x3a226f4c3571bd1))) (q (q (w 0x17544ff4e898ba2 0x287e70d8a1e93ff 0xf12774c4f10cdd 0x153c76943c58a8a) (w 0x3b960af8ee49da7 0x1d5a7c7cf8f1091 0x28942b74757832e 0x1b8670d86e08adf)) (q (w 0x32da512c1551305 0x5745704fd58bae 0x257e286895e95c3 0x1724d1c3591345) (w 0xd846f4405d829e 0x3ba630e8ee89bd3 0x1d5a784ce1b1e11 0x64c7ad475784a6))))) (q (q (q (q (w 0xafc090830e9eb7 0x3cf413e8d4104fa 0x3240bf4d419f8e 0x42c0504ff1819e) (w 0x398c15a8fb71fe7 0x2e2c19f4fff9736 0x1641088f3d16a6 0x40066a08fc70656)) (q (w 0x9f474a8e610bd5 0x3f1c6a090011e7a 0x34c55389609a83 0x34c16082bf04f6) (w 0x2a9e2c9867692c3 0xc44187826f1cd6 0x39866a0832b00b2 0x39840908e6d1f19))) (q (q (w 0x7dc66f4e619a82 0x192c31184c906ae 0x3a4c0e781db0c8e 0x5544d583111ed6) (w 0xf245714f6b8672 0x8143388e6f0a02 0x3dac0908f8d0416 0xce473085251806)) (q (w 0x53c6a085150422 0x81c7494e6182b2 0x39bc7ef830c9cdf 0xb6c1728f6b9cd6) (w 0x35044d58e6105c2 0xb6c7368a909cc3 0x398419d8c0b05c2 0x308a730cd411356)))) (q (q (q (w 0x212c3ad82330ada 0x3212611c847108a 0x1c246e94e619cc2 0x40066018b989fbf) (w 0xc3c084859b1dd5 0xeca801c27d0bd6 0x1d8c2b6836f0426 0x1dbc3af87530eda)) (q (w 0x3ea47de42138eca 0xece28f8705145a 0x84c1d980651135 0x1c0432c89051fa6) (w 0x2d2c6118a8f0a3e 0x14546e98b530082 0x5540ac81350bf2 0xcac02c86772006))) (q (q (w 0xb946e142139cc2 0x398428a81550426 0x9546eb42139a82 0x1d4e16d833a8767) (w 0x1c0c48c863b1fa5 0x2e8426b86130a32 0xb8419e826114ee 0x104547833b058a)) (q (w 0x35041098b4b1fbe 0x84428a832b00b2 0x39141d989a88edf 0x8445a9887b0ede) (w 0xcac02c8e610cee 0x1dbe6a082130ea6 0x149419f855b0b11 0x19dc109876f05ca)))))) (q (q (q (q (q (w 0x350419580591cc2 0x1dbe32c8d588427 0x3e326e1cfbb1749 0x375e4d58e6d1f0e) (w 0x1d9c45f8fa91175 0x1c1451686591172 0x308e5478c230a3e 0x308c3b7c76f1529)) (q (w 0x40040208b531bae 0x350419580590422 0x56409a821301a6 0xcac02c8b4b02aa) (w 0xa1c04a8b829847 0x34c17282bf12c2 0xa1e0ac85252002 0xa1c33b855b1f15))) (q (q (w 0x308c17285250582 0x350419580590422 0x84c4f9821301a6 0x3ac2109c32b00b2) (w 0x564143c7690082 0x182a2adc21302ba 0x2dbc3ef4961869e 0x14d43df84ca9847)) (q (w 0x10b656f842d0f7f 0x2b8c2d085cf0775 0x375e067853a95bf 0x602730c6551d85) (w 0xc441868c8d020e 0x14c425d838e9cdb 0x3ac62ad833a8977 0xb8464289ab1ed5)))) (q (q (q (w 0x156c79e87531d62 0x39867308b2c9d63 0x3ac62ad8c0b1d61 0x3a52572c55b15c9) (w 0x3dae13e85eb040a 0x33e2708c2db1c21 0x20e42b68a339466 0x211c6e5875b108a)) (q (w 0x28ca6e5c83b1096 0x1dd471488a1093e 0x194c45888f50f32 0x2d4c0208dcb19ea) (w 0x3dac1138e11049e 0xcf419d82c505c6 0x28ce7588ae50ab6 0x28ca572c0930c21))) (q (q (w 0x3d4c4364a339696 0x18fc12782869c23 0xdbc3508cf8850f 0x22e4449849f0ada) (w 0x196445188bf1176 0x283c5d28cd71906 0x73c16080a919a6 0xb841d9833f044e)) (q (w 0x10443d855b0426 0x28cc7588b530cee 0x93c6e543b38422 0x202a350c2271a2e) (w 0x28ba507c66f09e2 0x93c72a8a0f0a9e 0xb8c14386a11f76 0x84c19d833d058a))))) (q (q (q (q (w 0x10443d855b0ea6 0x28cc7588b530cee 0x19dc2e283b30422 0x6dc2ea8e24850f) (w 0x20ec24c883e8767 0x20ee6f2802e8d43 0x27fc017487b850e 0x28be2e885a0941f)) (q (w 0x22c2519c5d1005d 0x20fa67cc8cf0932 0x3aca6e5c84b1c86 0x84c43d80d312ea) (w 0x8cc3b6487b805e 0x3a547ff4eb191c6 0x21ee43d827d1d46 0x2db61a5835b16d9))) (q (q (w 0x379a43dcde510f5 0x3f1a74ac5d1047a 0x644798487b90f6 0x3cc61708f809d67) (w 0x27bc6cb8ab115a5 0xb847594ad3883a 0xd2c1a683f09d67 0x2d1e5cf8b469ed7)) (q (w 0x39542a687eb0c19 0xba5cfcba10cda 0xbc14389f30ab6 0x156e32b8846850f) (w 0x23b445584991191 0xa1e6f2828693e7 0x22fa7c0c243067d 0x9ec73d4f8789be)))) (q (q (q (w 0xaf410b830c9cf7 0xd5c1a78b6c9f17 0x3e2e72b8f8a96db 0x2e427c6c17f1c6d) (w 0x1c3c3bc8fbb85b2 0x1d727dec6ff0f96 0x4246144fdf828a 0x25341cb863c9fff)) (q (w 0x1c2c38186d11232 0x51c3bc43978a3e 0x4d4097810b1a5e 0x1dfa7ffc1351ffe) (w 0x2b6a804c833028e 0x3ef2563c27d158e 0xbc56389f71fe6 0x374c14386770ba2))) (q (q (w 0x27de7e38f3d0a2a 0x350a614c14d1851 0x3f1a6a1ce2b158a 0x27de14389f71ffe) (w 0x38ae13d80cd1591 0x9f42e880d31591 0x3f1c4fb8f3d0cee 0x289c5628b3093ef)) (q (w 0x54c4ec4a278172 0x279e06389e6958b 0x197e330865f13c9 0xad40c18e4d1f6d) (w 0x17445138ff313cb 0x3f1c4fb8f3d0cee 0x289e26f8c2493ef 0x2cc62eb8ac31949))))))) (q (q (q (q (q (q (w 0x215a7ffc1f10bd5 0x28442a8863144e 0x34c3e58b6f0f46 0x1d740548d2f0192) (w 0x129442f856d1f56 0x3e7a064c02f0f02 0x4ba064c0c9158e 0x32606481351a5e)) (q (w 0xa1c0648d2f150d 0x3eac16c874e8193 0xe5a543c56d1722 0x2a1c3c8893b05b2) (w 0x1e54513878a872f 0x2e4416c87770f12 0x1ecc51388b8950f 0x28454388e51152))) (q (q (w 0x2a4069839716de 0x3240178133050e 0x3ef413d830e872f 0xe5e0178287072e) (w 0xe5c08581091f79 0x3ab21cbc02f050e 0x3ab2513c4a50142 0x1294513804d0bd6)) (q (w 0x12946e98e2b0ef2 0x1dda1cbc515072e 0x4d40a081471652 0x221a064c0c9072e) (w 0xc3c0bf827d0caa 0x2e605c87db0622 0x2b1c187827b1fc5 0x9ec0bf40b98172)))) (q (q (q (w 0x2e213dc311061e 0x42c05cc0c915f6 0x4247c889e8872f 0x2e41cb80bf158e) (w 0x5413d40b98192 0xe5e02088908193 0x289e08481030e51 0x2847d64a878216)) (q (w 0x3e465638fac95f7 0xcca57dc0b915f5 0x3243874ccb9996 0x3e42064c0b915f6) (w 0x324085870f011e 0xb6464140b98172 0x3d2477b876f1722 0x2fc05c802f050e))) (q (q (w 0x1dbe60085e08193 0xfcc1fd8b5f0ab9 0x2bee2b682310ede 0x14e42cf854d1461) (w 0x32fc31a8905160e 0x441dc85cf06e6 0x324099463586d6 0x28c67ef87808193)) (q (w 0x370a064caf10191 0x4c421e863502a6 0x320c0638489091a 0x124424c84a51d82) (w 0x8c46428ef715f6 0x27dc05c8f49005e 0x122476040c7850e 0xdf231ac4910932))))) (q (q (q (q (w 0x25c31a8b91058a 0xbc7f58ef7011e 0x2e40648f49018e 0x2fc3bb40c7850e) (w 0x3faa1bec1310202 0x5040a3837d1a86 0x3247a480c7026a 0x2c2a063c0b9050e)) (q (w 0x114205cc0c70172 0xcc419a82970e76 0xb042fc82c50c72 0x2c1c0ce85410e4a) (w 0x24642b688fd142a 0x1cac39686d1120a 0x379405c40c78e6a 0x3ffc29f8e728173))) (q (q (w 0x1de2026c04d009e 0x36418040c993ce 0x3247db8189031a 0x2452064c46d16da) (w 0x9ec425437d8a72 0x114644588bf0cb2 0x195442580a111e1 0x212a2a0c8bf0cb2)) (q (w 0x150422846359ff2 0x42c39e44518172 0x18d405c84510212 0x38ac06440b98172) (w 0x114656083688193 0x9ea2a0c5b31929 0xe7c1c545b39882 0x1cee04c8b508e4b)))) (q (q (q (w 0x279247ec29f0cdd 0x34d442949158142 0x25404b861093cb 0x27de5a580b893cf) (w 0x2b060a481470e9d 0x34bc0858141144d 0x11446678976944f 0x195c4314afb8b8a)) (q (w 0x2bdc27f4b519066 0x1e8c09f875c96db 0xac2464c01957e 0xd742da8b629883) (w 0x32fe30c8b40992b 0x10244d7843d0f35 0x9fc22186108813 0xd3c1a584848f37))) (q (q (w 0xb0c05f83009a6b 0x6240be81811f6e 0x15342f74e2b831a 0x60c65c4f918a96) (w 0xdfe1bf8b7d1872 0xdfa5bec23b0d11 0x173c51c899d0772 0x3eb62578d3486ff)) (q (w 0x2bdc5b98ab901d9 0x38c4ed8d8681db 0x3a6c00b40e382c6 0x3a6e0d1896296e7) (w 0x2c927dec13d0e9d 0x50c3a84fdf8182 0x3a6c47147518272 0x32c2054e9b9056)))))) (q (q (q (q (q (w 0x102e7de87768197 0x14ea7c6c18b1f19 0x6247124fbd817a 0x38240c18e0902fa) (w 0x3e360c18f8c9c13 0x2032104c20900bd 0x3b9c423480d9d36 0x14c27f1c75b1072)) (q (w 0x5742984ff982ae 0x424085870e9fff 0x403e558899aa01b 0x404657080d712e9) (w 0xda2242c3990909 0x10ca46ac8d51106 0x5464d443384d2 0x2baa809c351069e))) (q (q (w 0x116c59950158216 0x2b0e5618934a02f 0x3cc07c82a1014d 0x40662d78e0a8543) (w 0x1e82205c7510815 0x205a80dc77f0272 0x5243b1501d94c2 0x215a80fc89510a6)) (q (w 0x1eb2810c7670292 0x215a811c78b0272 0x34464c4cab9956 0x409e1698c90a04b) (w 0x14f41ea8af70a0d 0x152470a50298902 0xd741af84fe9c2b 0x40b60a58982a057)))) (q (q (q (w 0x2b043c681430ed1 0x40be01b86769583 0x120429e83d516d9 0x1fbe1e787ee96db) (w 0x40c61e783d50db1 0x40ce1e48f1f0fdd 0x361c5c18fcd0715 0x4c27e6c0d3091a)) (q (w 0x40d60698b830222 0x40d281bc4230a69 0x152431750398a22 0x110c141503b8332) (w 0x108c80b8d96a07b 0x14d42e8802f1ae6 0x142445b815d0cee 0x392e1758e4aa02f))) (q (q (w 0x69255eceb51579 0xbbc81e41a58a22 0x2e04324860b0c1a 0x40f60b390369703) (w 0x22ea81fc2431b19 0x3e02820c89307f6 0xe645ed4f8185e6 0x108c4b550439302)) (q (w 0x25661bd895892d7 0x34c0868ffd0919 0x152c38a4b839706 0x18422a5c5490326) (w 0x3ff62448c9b0122 0x41162d785c517b1 0x14f41ea8be30a01 0x56c66b50478902))))) (q (q (q (q (w 0x1a241f983ff0a6a 0x1e2c2b6823105b2 0x410c45c88bb005e 0xc0c5a98b4b1bca) (w 0x142445b89a11126 0x215c4598fc509ea 0x1142824c659117e 0xd74603504b8b8a)) (q (w 0x2bec6d088ba980f 0x1e2c36780c1130e 0xc6c1678bed0662 0x22fc42b87ad1042) (w 0x32c5c186591126 0xf3c1b2830309ae 0x301c599845b0a02 0x412428a8fc5208e))) (q (q (w 0x153c141860c95f7 0x40e45e581990a92 0x28f454c80808507 0xa4a040c0f9022e) (w 0x16bc2e281178dbe 0x22ec4c4883a8527 0x31ec45f82cf0526 0x40d47a486590aba)) (q (w 0xc0c26b80cb0506 0x3f1457d84fd2092 0x72e06a81ca8527 0x1d9a149c5110525) (w 0x14d43d68d97027a 0x215c45984f109f2 0xa4c09a8659116e 0x5043d646df9f8a)))) (q (q (q (w 0x1b7c149865910ae 0x385408b8368947b 0x13f408bc5af0b8a 0x32c1414afb89f6) (w 0x2e0e118832e8507 0x40d44b3808101e5 0x4084060803b1bca 0x2bec14186591956)) (q (w 0x3f1418186df147a 0x2062888293026a 0xbec33b85911b71 0x38c141c0d317fe) (w 0x38e1d18ccf185e 0x2c0c3228eb51342 0x185c65d89db0c2e 0x28c442c429388b6))) (q (q (w 0x2f6c14146df9582 0x13f45e5839d199e 0x276c5a98ddd0526 0x185c3228b031d6a) (w 0x2af2040cfc50102 0x144404042839012 0xe7c08980f28103 0x2b540608bdb025a)) (q (w 0xa4e5e584fd029e 0x2d4c32c90170101 0x123401381bc873f 0x173429e837917ee) (w 0x28c60b890369013 0x2be40608acf194d 0x19646b9867702b2 0x116c28083cf07ae))))))))) (q (q (q (q (q (q (q (q (w 0xe7c60390471666 0x3f140408de5005e 0x64c2a78b9e873f 0x2dbc5654a3d8332) (w 0x32c0a782930306 0x45c1818b051ffa 0xe7c27e84fb147a 0x32e7e280811bca)) (q (w 0x2b446dc859117c9 0x53c71982930cee 0xe7c0658443147a 0xa1c1818fc50102) (w 0x3952065c5110102 0x2c0c5c082ef1742 0x204065861713b6 0x2682040cfc50606))) (q (q (w 0x411c81840cb895a 0x26ac065439f980e 0x25464a88860947b 0xe7a560cc490669) (w 0x1832567ca6709fa 0x187c6dc829b0b22 0x2b46719867715aa 0x140445c83bd1799)) (q (w 0x1f6445a865b208e 0x1c0c48c8705145a 0x135c44983fb0a32 0x29b458b4b059166) (w 0x36f445c856d1262 0x1c0c48c8b051796 0x2b3c45d83fb0a32 0x224c45f80cb1166)))) (q (q (q (w 0x3f1426b8659116e 0x2c1604084610922 0x36325c0c3fb187d 0x118465d4bcd84aa) (w 0x3f1430b84af17b7 0x2f2a6eec081160a 0x2c142598ddd1356 0x3eb2040cfc50102)) (q (w 0xd6c15a84ff0a12 0x3fbc04042b586b2 0x9f45a240818606 0x40543a74b05964e) (w 0x2d1609c813d0ef2 0x1ca40858aeb0ea1 0x14245c78b450eee 0x2ac448147299966))) (q (q (w 0x171470c85092062 0x142422d86e68ea3 0x2b6c6208ac68dcf 0x2d161ff86889207) (w 0x56c3cc8f4505b2 0x38a4118813502ae 0x33ec45088f510ce 0x27c459587510ca2)) (q (w 0x141c1ea83c91f8e 0x361c28190290dce 0x37762848adc9883 0x12442588fbb0f31) (w 0x23d443388e91bba 0x2cac3a8865119f6 0xf541e48fc713e2 0x140c81486e70a0e))))) (q (q (q (q (w 0xf7270acc411b0e 0x38546ee84b10e52 0x40a43738fc71882 0x1e2a1eec5031b0e) (w 0x1e2a620c139176a 0x1d9c31c816d05b2 0x28b46d18ee70cba 0x3a9c36586cd1232)) (q (w 0x3856118856d026a 0xb644108f9d0f15 0x18e424882c5059e 0x28b46d1865d0c6e) (w 0x3a9c36586cd1232 0x2cac1188e151882 0x15b41ea83c913e2 0x1b9c45c88bb0a0e))) (q (q (w 0x215c19390290ea2 0x230441e88bf0f5a 0x361c04083dd1126 0xcea1eec5030a12) (w 0x1554134853912ca 0x1cfc3618905151a 0x68c169863d0e92 0x23a471487991062)) (q (w 0x12c43288cfb11ea 0x21ec0ae8ddd0922 0x3f1c4f88b2b0a12 0xf241ea83dd0ea2) (w 0x140c81486e70a0e 0x1b0c3f14a8d9b0e 0x1e2c169863d0e92 0x5746ee84910962)))) (q (q (q (w 0x22e40d188bb0ada 0x22fc41089f11656 0xf541e48a8d107a 0x1d44373850710f6) (w 0x361c04083dd2052 0x2d2a1eec5030a12 0x1f8e28187518a12 0x21ee3b681a30eb1)) (q (w 0x2a3619380651996 0x14247e680d31205 0x2a3442b4c418a06 0xddc32888930f5a) (w 0x4d40ad8c4108ba 0x7946c385031656 0x167c2d285d116ea 0xf543f18abd0c06))) (q (q (w 0x110c55c850715ba 0x3ad4814848b0dce 0x140c28483dd095e 0x7a43f543dd9b0e) (w 0x1cdc613448b84ee 0x1f8e2888fde8dcf 0xc3a546c5111651 0x38ea245c3110916)) (q (w 0x40c51d4ab98012 0x2cae08281829477 0x2574082817f0619 0x1b9e39b86e7020b) (w 0x1e1c0a38beb1671 0x2254429889b103a 0x2cae0838b2a8e6f 0xbfa082c1070209)))))) (q (q (q (q (q (w 0x144452d410782c2 0x2dd60818c3a82c3 0x7c40bf4beb8a22 0x30ee2848de4984f) (w 0x31061ea83c913e1 0x116c23085111665 0x40ac5b68c4109fe 0x2022665cfc71876)) (q (w 0x14f42a580ed1ca6 0x2b62076c5090b9a 0x18b44a6454b859e 0xb3c2a586cb0e5a) (w 0x23d471482310346 0x33ec43388e91062 0x3b4284802f0ca2 0xf747298ccb0ea2))) (q (q (w 0x25640628e6c81db 0x2b2c0eb82ff12ce 0xcf44a2833b0a6a 0x314c07681691462) (w 0x14246658fc71ca6 0x3b63a883dd09ee 0x3b6076865111c1 0x303c0e58b2b1229)) (q (w 0x40ec5828e5318a6 0x13cc076827d16a6 0x332c7e383dd0a12 0x116c2308b3281db) (w 0x16945ba8a5689e7 0x1334599830f0c12 0xf541e481031476 0x3f1c1ee84f309fe)))) (q (q (q (w 0x3b4304cb6d2056 0xd9c27f40ed8a22 0x401472a462d86ca 0x240c56d84cd035e) (w 0x168c0fb80c91eee 0x166c2f540c99eca 0xf541e480c9122b 0x40ac27984ff160a)) (q (w 0x119c75d40c996da 0x14440644a5788b6 0x1d6c2118f0e8193 0x30ec017806502a2) (w 0x20e42578eb50a12 0x12bc75a8c530102 0xf740768c6907ba 0x168c1138ea495b3))) (q (q (w 0xf241ea85c50fde 0x4cc724817e960b 0x20aa595c10316ea 0x2af2665c8e30346) (w 0x265a6c3cb330c06 0x110c2d281f716ea 0x26225bacb331b0e 0x2dd26c3c147059a)) (q (w 0x20c46c38799096e 0x33ec4508867119e 0xf7426b8b4b0ca2 0xbc1e483d501da) (w 0x13cc27f8fc71882 0x3b656c902b16da 0xf7407681611f8d 0x2c0c4b68e5481db))))) (q (q (q (q (w 0x116c2338af717fa 0x7cc62084ff0f3a 0x2c0c746496d8c5a 0x2b6622d846717fa) (w 0x2af2076c51101d9 0x13fc3ce8b7588ce 0x40ca316c62d2056 0x14445a54ddd8b8a)) (q (w 0x3b481c83dc9c2b 0x167c7458b8a81db 0xf542e287ef1bba 0x35ca3f7cc410792) (w 0x314c61d8803207a 0x22dc1ee85091ca6 0x14443044e3b81da 0x15ac1fb46099c76))) (q (q (w 0x167c2f786af0a72 0xf541e785c5160a 0x28ec3c543f78792 0x22ea582c8571b0e) (w 0x200c0d18b0507ee 0xfde41e84d71882 0x18b456c896d006d 0xfdc27f879d09e6)) (q (w 0x40ac5b688b31172 0x224c45b83dd1c76 0x3b44108081107a 0x20f41ee81610c12) (w 0x1f6a1fbc08101da 0x303c0e589930142 0x22dc2848e5318a6 0x1aa46044609907a)))) (q (q (q (w 0x1c5c34c868d033a 0xb5c16a870b0b56 0x26246d08d69058a 0x1fbc45d45ab8462) (w 0x392c3c58cab0b56 0x22d426b88570192 0x22cc13e88c10fb2 0x3104401889316da)) (q (w 0x295c1ee860909fe 0x3b4040883d07ee 0x13fc62088031a82 0xfdc52b86091166) (w 0x2041ee80ed107a 0x3f8c4b5901a8193 0x152c365872d066a 0x1d44423856d0462))) (q (q (w 0xbc40488450346 0x205442582cf1876 0x1912076c8330a12 0x38e4ed8b0101c6) (w 0x268428480ed0c2e 0x32427c88430196 0x2045d240ed8102 0x3b45188de5005e)) (q (w 0x32428489a10196 0x13b2076c0811086 0x8e425084a30da2 0x3d8c6e5870b046a) (w 0xe7c423856d1b42 0x1f1442184d7077a 0x212c41a88411072 0x211441f87a10282))))))) (q (q (q (q (q (q (w 0x8d604080c9208e 0x16bc423856d15e5 0x1404233866d0b52 0x411c0a08845046a) (w 0x20e406484d70f42 0x20cc16780ed107e 0x8d6040884b102a 0x1cb21eecafb0191)) (q (w 0x15b411885e10a96 0x68c1ee884707f6 0x212c41c8de5005e 0x2045a988451066) (w 0x3b441f8235102a 0x32f211ac5110102 0x1dfa1eec2271ab6 0xf747b1813b144a))) (q (q (w 0xe7c423856d108e 0x13cc6f28501005e 0x212c41c884309ae 0x21143d08c07107e) (w 0x144404080c9208e 0x20221eec23501da 0x12d414943f79b7a 0x53c7198ad105da)) (q (w 0xf7404088431796 0x8d628880c9046a 0x185c6038bdb0505 0x402457988468507) (w 0xbc42b585830b52 0x39544ed86451b72 0x2f2c783879d1602 0x210c26b828309fa)))) (q (q (q (w 0x37145ff8617107e 0x301c5ed8abc8507 0x2e7a149c5250c2e 0x2c0479283dd85de) (w 0x371414182931796 0x20e407682350c2e 0x3b606480811086 0x8d6211815b0a69)) (q (w 0x2942141c6950d95 0x1a403380850942 0x258c15885710a36 0x1b3c4d8854b130e) (w 0x68c19a86c90d96 0xfdc1b44293859e 0x142427a854d1be2 0x14f4823848117c6))) (q (q (w 0x142408b43f78192 0x45e06484f109ea 0x2534240c54b0d95 0x22642b6881d1d32) (w 0x1cb42ba85348947 0x3a64251854b026a 0x2264065856d0462 0x227c2bc881d1136)) (q (w 0x12d6284889710a6 0x68c2b684810669 0x234446e82310de6 0x23540cc8193032e) (w 0x120627884f51342 0x68c7e9856d0a95 0xcd43658cf314ea 0x410c11a8a61152e))))) (q (q (q (q (w 0x12b41b0802f0a12 0xbc25a84f50902 0xfdc08b85091bca 0x8d455044818192) (w 0x120442e89a10196 0x14246f2802f096a 0x120606483f7022e 0x8d46248b450eb1)) (q (w 0x8c441385092086 0x20ac4d080cb0ada 0x20bc4138829102e 0xbc25a84f50902) (w 0xfdc08b85091bca 0x410c39444818192 0x13d44d589a1026a 0x365c55044ed8192))) (q (q (w 0x13b442e80cb0a6a 0xbc25a8481026a 0x37941fb811709e2 0x45e06480ed0a12) (w 0x227c2bc84a31135 0xc7c250893c8903 0x1c0c198851b0186 0x9458640c38d96)) (q (w 0x18ea1c5c48d0716 0x2141c584910e96 0x1af474d82b10152 0x8b411480c31232) (w 0x68c149822706ee 0x1ed447188c9059e 0x23b446987e51102 0x30e24083bd09ae)))) (q (q (q (w 0x242436581a30a95 0xb3c4c4894d118e 0x29847ef8fd2845b 0x30c11688cd1312) (w 0x1204603808109ae 0x8b62b68f848187 0x20bc41188291056 0xd941cf84810186)) (q (w 0x13cc6f28501005e 0x301c1fb80c909ae 0x3b7c19a40c3822e 0x30e28880c28527) (w 0xe2e3da81411191 0x3046458d530259 0x4e409e878d0ed2 0x120628881350f5e))) (q (q (w 0x51c55f8fdf0eed 0x30c28884810282 0x1c8a061c1170102 0x15c1b888f70da6) (w 0x8ac4828a2d0aaa 0x36847b187010e0a 0xe7c0d188610ada 0x3794280802f077a)) (q (w 0x196c2fc84d709e6 0x214c42e8c070192 0x144442c886510be 0x322c697812c8457) (w 0x14443c0875d0182 0x8ac09a813b027e 0x30c3d1881710b2 0x30e08b83f701da)))))) (q (q (q (q (q (w 0x2caa08bc56d1ec5 0x3b40818311128a 0x4d459440c38186 0x30e28880c28457) (w 0x2b52240cd59125d 0x57482184a39596 0x164449c44b586ba 0x28c425a44ed8b36)) (q (w 0x37944d589a10196 0x12d606480c31696 0x226c3c385210ec5 0x225444f881d1132) (w 0x2a3c52587588a43 0x1947e987690e9e 0x2b5409a81590a42 0x5545d345219696))) (q (q (w 0x16940f6865b0a42 0x32ec1ea83c90c26 0x1f4425a8be30a02 0xfdc6f2802f09da) (w 0x30c076867709ae 0x3b406181610192 0x92c52789d48187 0x165c336416193ea)) (q (w 0x30e28880c2896b 0x88413b82430fd5 0x13b64d581f3061a 0x32ea290c1d70b11) (w 0x3954220457189e6 0x12bc07189a08883 0x30c5ff85490c2e 0x301c2b840e38192)))) (q (q (q (w 0x30c1fb861701c6 0xf72071c5110192 0xf543ce89db1606 0x185c071866d1356) (w 0x3952071c0c90186 0x2ffc2db85971752 0x2f2c30b8f251602 0x30c0718b611356)) (q (w 0x3132061c0c901da 0x32c57a85eb0396 0x1e6c593854f1342 0x406c1b580c681c7) (w 0x8d4821848d1fc6 0x211c2b6884301a6 0x303c5a988451696 0x196c27a8a3d1342))) (q (q (w 0x212c41988430192 0x211a063c0810186 0x13cc280839f045a 0x301c8238141108a) (w 0x379401780c7107e 0x20e442180c909ae 0x2043d088331096 0xb642b68dca818f)) (q (w 0x2b3c3bf9009108e 0x21140e589590922 0x2f2c41f8b5313ee 0x135c06384fd09f2) (w 0x20cc42180c30192 0x31e28880811096 0x324071891513b9 0x1332071c0c3018e))))) (q (q (q (q (w 0x34c48182bf01de 0x411c2808c4104fa 0x32452b80e3180e 0x31c46280c3018e) (w 0xa1a063c5110186 0x31e06180c70a22 0x268432280d3199d 0x38e4218617147a)) (q (w 0x38c60390470ae1 0x31c06180810c2e 0x2d2468b40e38192 0x3c1c5e5879d1602) (w 0x3b6421861709fa 0x204076851101c5 0x38e06480c70186 0x3a2c4ed847b057d))) (q (q (w 0x33b413e8ebb1d46 0x30c06380e30c2e 0x243c49840c38192 0x34d444189630922) (w 0x1ff433a85c50346 0x2f7c4f8859f14a6 0x2c3c3e1834d10a2 0x9a40058011002a)) (q (w 0xd3c30586130c22 0x2b52063c88b06a2 0x2c72064c4b10a52 0x32428084cd01d2) (w 0xd6c1ab8d3513de 0x19d42cf40c986b2 0x19a430b80c70192 0xad43e88b0f0c16)))) (q (q (q (w 0xd441a7834d106e 0xafa040c0810186 0x30e7a38e571752 0x30d2063c2b90449) (w 0xd444b040c98b0a 0x3a6286867681c7 0x3b61a8854915ad 0x3be19c82ef1599)) (q (w 0xbea0e5c1e9041d 0x89c507422d8546 0x192215ac3331d4e 0x325a15cc2df1bb6) (w 0x3c2429a439f82b6 0x143c06a8c3c87ab 0xfde5e0833487bb 0xa4416b82030035))) (q (q (w 0x1b4434683350666 0x253414180dc8037 0xb5e2e38b188507 0xb5a23dc62316b9) (w 0x1c32279c3550416 0x3212294c0bd016e 0x15c609a812f0206 0x4bc45e810b1091)) (q (w 0x4ec3ca85298a52 0x15c609a85710f6e 0x15e617982ed1659 0x32122b8c57119f9) (w 0x16ae2b888cb18d2 0x3cf2304c11500f1 0x373c143462d89f2 0x13c477c85308d33)))))))) (q (q (q (q (q (q (w 0x4d444388d91b2e 0x4dc3b885711196 0x1aa62d587950f6e 0x32144e8805f00f1) (w 0x14cc4d084f50752 0x23cc72286a90a6a 0x4d444388d91e76 0x4dc3b885711196)) (q (w 0x16ae3ca85ab0f6e 0x16ac17b8d1f1e79 0xcea354c1350676 0x4d42d586a90af2) (w 0x4f44b587708b57 0x13e44d087b70982 0x15c4465888711b2 0x1aa679e85ab10c6))) (q (q (w 0x232c44388d91df9 0x1c32354c6a90ae2 0x2bc407f810112ae 0x1dc409a813d0f6e) (w 0x1aa62d588630d52 0x1e5409c862d0f6d 0x232c2d588630d52 0x19bc79e462d8ae2)) (q (w 0x18b42998d9708c6 0x4e43b887b71dc6 0x218c35487950286 0x4d42b888cb0b56) (w 0x3a7a2b8c88711b2 0xfec5f745ab8ba2 0x1aa62da8ae28c5b 0x261c28d84df1179)))) (q (q (q (w 0x1e5416c894d0d9e 0x4c40a681530f6e 0x10045a746d38ae2 0x15cc32f84530532) (w 0x18f431d851f0a36 0x1b2c3678919130e 0x8c416c894d0506 0x1e540a9852888a7)) (q (w 0x235c36980a908a6 0x23c44078571110a 0x22b47ef87948a53 0x23c42948499094a) (w 0x51c01b87948a53 0x118c230866e8cbf 0x185435c826c8da7 0x2e445a988e48c2b))) (q (q (w 0x3a9a35cc57105b2 0x41146cc46f3864e 0x124c47547179e2e 0x221c46c82270462) (w 0xdfc45644939e7a 0xdfe44384910932 0xda2354c3b50d51 0x15941ba81d119ca)) (q (w 0x1b4c1b447238afe 0xf9a3a5c88711b2 0x1d2c1d0839b0a26 0xe6c65b474b8b9e) (w 0x2cb23a8c5cf0742 0x16dc2ca87231506 0x1d44554836915d2 0x236444385cf0e96))))) (q (q (q (q (w 0x3214620902e8e47 0x3664338899d0992 0xd8c2da88d9110e 0xed428a85cf06ba) (w 0x2edc46547238e46 0x31c16047238e46 0x17440f981a9057a 0x1d4646c8f4e8e97)) (q (w 0x19d43a88d390e95 0x397c212474b83e6 0x109679e874b03e6 0x32123a5c6751cf1) (w 0x197c4654425884a 0x1e76796853e8cbf 0x3a3d1c93f160d 0x1fbe0f88d4d150a))) (q (q (w 0x15622b4c1b70ad1 0x5d637b893f02ea 0xafa02cc05910b1 0x4147f247fd85ba) (w 0x10c421b8ce2820b 0x161467885f49013 0x20441fc48498cea 0x268c2bd904a912f)) (q (w 0x106e1ae83630836 0x19222c3c5871745 0xeea462c6251b72 0x25bc55c48d18792) (w 0xbe41788e9291ab 0x23de5d48acc91e7 0x240e2bb85c71ca1 0x24563c080b1102d)))) (q (q (q (w 0x14ca498cc492039 0x14c249cc15b1b2e 0x3c6a49ec4f902ce 0x3ca4a2c15b046a) (w 0x1cc478d4961814e 0x25b62e289328e63 0x264e1aa854f15ad 0x1c1e4d0852b0e0d)) (q (w 0x26760088015002d 0x264e5ae847b1325 0x28dc36789870db5 0x225480f82410ffe) (w 0x264c6d783f30ec6 0x3a5c2de84f30eae 0x171c728847b10a6 0x2d743128b9d0aee))) (q (q (w 0x1f8236dccaf058a 0x3c00485bb06ea 0x13cc1aa8e550026 0x153c31286db034e) (w 0x15dc2e38e51173a 0x14da1bacb5d08f6 0x16147c88e551d26 0x14da23dc5c912ee)) (q (w 0x2d842f982050a7e 0x36cc2d785c908f6 0x10de21b847488f7 0x25b223dc37508f5) (w 0x24a46cc45bb8b5e 0x104475a81a70c46 0x1b6e4d58a908c47 0x11ee23d85bb0c45)))))) (q (q (q (q (q (w 0x36622ddc5c916fd 0x382a311c5af1266 0x3ec23abc59f078e 0x2d8429f476397fe) (w 0xdd423d85af0ec6 0x1cac74c8d3a86eb 0x16a42db85dd1d16 0x8c45b085391132)) (q (w 0x11ee2b5853f10a6 0x16dc2cb8e890ab9 0x281c23d87ff16c2 0x226c3b1853f13b6) (w 0x2ea4324447b86ea 0x3ec23f0c6250ec7 0x251223dc47b1b8a 0x8c434447ff8a1a))) (q (q (w 0x2d6c1cc85629253 0x160402788d08733 0x160633a8f1f14ee 0x2c824c9c50b0ab9) (w 0x7ac7ab49a397c2 0x1a6e33a869a941f 0xce2362c2e10d89 0x28966f086c51f16)) (q (w 0x2892510c6751441 0x2bb43254a258332 0x17242f94a318582 0x28343c44a4b8832) (w 0x4fc09b8855114a 0x31a43d54a51827a 0x295e2868ee494a7 0x322c5b78ac51309)))) (q (q (q (w 0x229c4378a57006e 0x322c80a898494af 0x29d6452850d15fa 0x23fc4d0820d1be9) (w 0x19b44a2866f13a2 0xcec15188a71f2a 0x21bc09a8ec10a1a 0x1eaa541cec118d2)) (q (w 0x2a0c452813b1abe 0x4d419d82ed0f12 0x95419e4a839d82 0x4d463c8a830fae) (w 0x50453a87889507 0x2a0c42a8ec10272 0x1eac6348ec094eb 0x37ba55fca751523))) (q (q (w 0x295c0818129017a 0x2afc45281470f12 0x3b0442a8a750f56 0x295e09a886f1506) (w 0xdc09a8edd1d99 0x215409f87ab19b6 0x229460e87650292 0x336c01b895714ae)) (q (w 0x4fc60e88550f56 0x1d9409a88a50292 0x4d44ab4a7594ae 0x2a42541ca750a1a) (w 0x1d945418789026e 0xa1a541ca7514ae 0x1eaa548c1351816 0x1e243f381371d3a))))) (q (q (q (q (w 0x1d9445382f705de 0xcec0eb8ec114ae 0x261255fc135067a 0x2a0c09a89d91a3a) (w 0x229c56a87e71d82 0xcf419d81d71522 0x35a55fcabf026a 0x1eac768812d00ba)) (q (w 0xcec55f82ed14a2 0x2a0c52b8765026a 0x261202eca911d82 0x143402e4a5193a2) (w 0x314c25d405d94ea 0x4f452944bb9bd2 0x29d402e8ec110aa 0x146a02eca570eca))) (q (q (w 0x171c2fa4a5389ba 0x11a40534a578af6 0xd7c1d08960814f 0x6440ca825e88d3) (w 0x137477f88b092c3 0x7a46e44a7589ae 0x1676177859c9507 0x27f4548c0370991)) (q (w 0x2d542b188070736 0x158e33a857f10de 0x8b6322822d0c95 0x27f6760853d190d) (w 0x19d45aa8c5b0ac5 0x158e108853d16a6 0x158e2b18dbf005d 0x1c5434d86191b8d)))) (q (q (w 0x2d4c2e681ed08ee 0x229c4378ec10a7a 0x1a6e4fe85630fae 0x88455fc20b13f5) (w 0x1f5c34d85d503d2 0x158e76089fd0ac6 0x19ba34dc16f006d 0x22c4309880b15ee)) (w 0x374c1fd8651125e 0x224445188a5006e 0x22bc02e85130a1a 0x13fb)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,4828259715543542787479122960686501842062147609),(14,1349335297463611990350640413746811213680492578),(15,886463599420017561080559157320),(23,1425454),(27,123160269013145),(30,7822338328240803946633),(32,1818831),(33,5111756551216299013700069774164103),(34,1544788004676763680),(37,9003105606937009897652),(38,8486344547653771288715),(41,1950157048700657686),(43,13577312604388730871887),(44,8265145753304180457519),(46,14362001441),(55,111225640025577860218232911),(57,8966162581944348033224),(64,133605495595214),(68,534854176828936409132123234440),(69,134700644655253),(78,102265051635847),(79,8117382631936224346265),(80,1094477526070411403),(82,54407565547911714012545164),(83,995394484165582994),(87,122059751022797),(92,74962256289212361784475745),(97,68915671624570731549229206),(98,7932973744041330139274),(99,8781474436235591499927),(100,1121528812863496361),(101,76472970819354333613318338),(112,76473745668175471400386712),(113,16376553667),(115,139104597450925),(116,1949921),(118,1085492319867273425),(119,75264561364439886183399594),(130,1094481374629568646),(131,614076596982460083579682824349),(139,299615645461932318730632953888),(140,6789212565475876470904),(142,132504104444049),(143,8302034744997255028884),(176,76473450493231650041094297),(186,12655308703909251137606),(190,873790146729820294),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(195,14905419600110310195234),(196,873791246241448070),(197,873793445264703622),(198,873797843311214726),(205,107214464712872),(210,127008090284167),(211,8892357580805304344770),(222,71939609680754869359984774),(223,1035927981531660455),(224,1035937327380496551),(225,1035927981128999046),(226,1026943322667974824),(228,93698650647388621143105574),(229,8707705472689995358348),(238,12987052816778052313120),(243,1342104577746755594),(252,837765199746654346),(256,139104395927753),(260,918831641232777354),(262,130302598029450),(265,106115153797167),(269,6715407572583371309190),(270,71937986182620551457398957),(271,1071952929991475249),(277,122058341326881),(278,75264192533143952200892568),(282,1013431976446206097),(283,11806208971389213605905),(305,1080969475564880016),(306,299615645646426766220475121711),(310,11289920815357093109778),(312,101167352160403),(314,12550840467),(317,7158178974345274146950),(321,2292130182306663800595177550299156),(322,1089971177462849682),(323,136354341593271),(329,96722847007572817363796000),(336,534854175943384603354314457224),(338,132505044328583),(346,96722588789153246367678496),(348,1121515066753458342),(363,1121528813870252208),(394,6899906535768877908119),(404,2515266397298923014271456770277404),(406,7627097171416228316220263823319101),(411,8781654595064428855464),(426,1121528814205984976),(438,3579060206902842753046),(440,23757471843),(442,9335174030109896605774),(443,1080969473349263407),(446,68611004897670781668360230),(447,4908915119484911854740471546650713),(449,1040453573673607303),(451,1035945575865450695),(452,963883583378350214),(453,8855446047466539458593),(454,1035947225669755014),(455,596756016009306079611418329248),(459,122060152684622),(460,589329584920792352575486279874),(463,123709488029841),(471,12618036865563303231567),(472,8523395679932774531207),(473,74962256293718160435437736),(475,1085490119501545617),(477,113263389532298),(479,1504253408134668358),(480,13245271208861257801798),(481,55497094438978851718890720393313837074),(482,37480722217142522764345388),(485,130857051988138),(490,4888650041949021116283637539930272),(494,972895730905047175),(500,114363102478534),(501,1121502422369714342),(507,626431815611835206380871352352),(508,1121528812863299737),(513,1080992019110232231),(516,601707776166416069465973735574),(517,702645114417717281),(518,8412670175645416308881),(521,589324142725232530311913488470),(525,626472622171576114059650023593),(527,8892357580805304238225),(530,1089993717652512882),(533,1094498968627798194),(534,41210936204777389418463816865629274256),(535,1080987070167130256),(537,11437787536557365993494),(539,12618090910408099020822),(541,562165413741641321675455296180960576946210),(544,76473745663674068514472104),(546,117661972979858),(547,133055135768722),(548,1013431976714764369),(552,42041866001038708603197611320584765634),(553,1349350272047792569611518550783156927389179926),(558,1135020365459718191),(562,132504238899374),(564,4239521313466557384883049461858440),(571,1121530463943147702),(573,9335174016365330169934),(576,5030413952051843145608768050888736),(578,8191327264458147504329),(581,8966144543353965183130),(585,1089933786348920879),(587,138548129423407),(593,614090802155988457352766619792),(602,139104597336235),(605,596756016009306065314277204121),(611,65288783422209257534333078),(626,138553498763357),(627,122408351372412926619615298),(628,123314123386407213708361757),(629,74962256325246109491781798),(630,76473524280207944879300780),(633,1121528813870252205),(641,138553499295900),(642,34156139337730741036646417),(656,76473745663680668939722921),(658,139104932995265),(659,136902151168176),(660,5030636811786431497826165330812993),(667,139104396001450),(669,13892845718),(671,16242229475),(672,1117025214175502509),(677,1042418959786412277015595376678),(683,4612122915974116999197),(685,131953878524016),(686,13825949774),(687,128106460790951),(689,9187573050424763531350),(692,8781690634857772146863),(695,623997044361407791257462669479),(696,133055806062625),(698,1657439569421598768),(700,8929093428119875035250),(704,9335056917276185206957),(707,626470506071762924596371144873),(708,76473745663680668939780273),(709,1080992019110232232),(710,74962293209714411527602344),(711,1117024664621220008),(718,1121529913448865973),(725,12550791337),(726,113812004118673),(729,7158178974346683564166),(732,1071969424813433002),(733,1974479),(735,13614206086488030568480),(737,1135039063399170220),(749,1103514961828012178),(753,1089984369185931311),(754,31435871654542306642878486),(755,1121529912375025817),(757,133603213631658),(758,8597218681173656813736),(765,931039112868091513011654033446),(766,1819518576525467666),(767,74962367014717751138296006),(772,66800826099905187521110152),(778,307044495029234019142147137554),(784,133606166577325),(785,9335137999664415645896),(788,1117027414004564148),(789,1117027414004367540),(790,11843318655411645177888),(791,9298276039463032750258),(793,1020120928945452853645913292880),(794,16644522104),(799,1008905284121591904),(801,131957033476281),(807,1089970077414260861),(815,73148277232428469015027745),(817,97020909219052508233990176),(818,37783396393906147640672288),(819,7627097172625338603273428251639856),(828,14351864145614343323654),(829,1035949974448889995),(830,14315123789751604543522),(831,2312442300355490579888528234397714),(832,14942159955973048975366),(833,15089733908562725388294),(834,15089887040847405711394),(835,279805884750272098667825020966),(836,34155991687204313848217632),(837,1932097572630560800),(838,3547439),(839,3285257),(842,3449113),(843,3547417),(844,1044957173837734071),(845,1004408831453962393),(846,3187043),(847,3187015),(848,8265105217604838694970),(849,127006143865007),(850,123709823844560),(851,3186987),(852,1139543760524910762),(854,2629935),(857,26599578134329822517215302),(860,4908892806035359361383769101951001),(861,2892087),(862,3449143),(865,3547447),(866,106115154436265),(867,80273610948675),(872,3547457),(873,16980320469),(874,9335137992517187346592),(875,12550791334),(876,74962293209726508034818248),(877,1139513522142937256),(878,14942313105852063088706),(879,1008911879848984609),(880,75264524673638461812965552),(882,6494033124652764766344),(883,8965991420966634496134),(885,3481935),(886,3514703),(888,100957481194278136622710854),(889,96718677764131256539545629),(890,100616656593031),(892,3514711),(894,3383643),(895,1035908187906162790),(899,5132048865549080101822151102316705),(900,122058072916121),(902,1089951383434608754),(903,1080944184179867760),(906,71939646596776408078729384),(907,9335137998564903895216),(908,702645114417979425),(911,1017936125158047882),(912,36573843362462369485094944),(913,76473745659172120637857906),(914,1035941177348661382),(915,132506319446221),(916,557138004341028355302605987873),(919,931037304349329544275680493600),(920,626470506071762930094734590112),(923,39881383643388025501506792008601681967),(924,1040428282691272873),(925,116010826260627),(926,1116972981198831736),(928,1139544312227045589),(929,11745411211),(933,1004403334030155945),(934,16980541681),(936,73146911993221933660700786),(937,106115154485408),(938,130857722667147),(939,1071986468854571214),(945,9187577545776241746090),(949,810742502202146832),(951,34155991763778153507848224),(956,684627416971264024),(973,1094498968694874259),(974,9187568544625240498329),(977,15680277460337350688838),(990,8744783628215627874498),(991,614086269754220192650973413528),(993,819735405792378934),(995,108202698242195238399959087),(997,864771402066083904),(999,122408203798455938494070850),(1000,1139544311555645621),(1001,927821796849270862),(1003,963869287847886934),(1005,80273610948698),(1007,1008886590141939808),(1008,9335174016364055011498),(1009,14429659281),(1011,1026919682966642856),(1013,1026919683100868776),(1015,71939498824640145560649867),(1017,1135006073687965820),(1019,71939794157218200886567112),(1022,824258249557745814),(1023,9335079445721628819601),(1027,589329584920792354225089265858),(1028,73752739939530917873901651),(1029,1099011914909532372),(1030,6288141257870824840332470433357874),(1032,9187505488733100589209),(1053,1818670),(1060,9187577559522553233577),(1069,1049464069583937707),(1085,8486322008206566809616),(1099,75264524628587072376348825),(1122,1139547610761855157),(1128,121509860958346),(1130,72846562308887873272012968),(1145,9187505471138766872729),(1147,1089973926577488042),(1148,118207634554904),(1149,12322934001327489499206),(1150,139102986346675),(1151,1026942225639678146),(1152,1071978770998051017),(1153,136905372786883),(1154,3383655),(1155,2941249),(1156,9150621011627119288416),(1157,9150621011629736509529),(1158,69518842983037269615321177),(1159,3088695),(1160,9150666047626010296409),(1161,122059683897489),(1162,7084369463005371957271),(1163,1950155949793017888),(1164,3449209),(1165,1445722007819452472),(1166,36574286156377732283760672),(1167,138553498271835),(1168,299616552525258935523852427281),(1169,133606233923782),(1170,8412692696941886718105),(1171,3383599),(1172,34155991687204313848209440),(1173,1697910392007360544),(1174,299615645461932312132019552281),(1175,36574286124865180886564896),(1176,1116998272919207993),(1177,15973843139),(1178,8781668103664690380938),(1179,3088743),(1180,68917073752787110040453265),(1181,8855473062466563088465),(1182,9335065933273478963345),(1183,3481959),(1184,100617260703894),(1185,614090803816416130059610947782),(1186,76472970819354883301851281),(1187,307042076661049923723839471650),(1188,11142297321521979711530),(1189,828762948495417479),(1190,11806425149669892284448),(1191,1080949679992873053),(1192,8855301932278463569979),(1193,14899478675),(1194,113643491624268673533354039),(1195,122056529354887),(1196,68916963040788673559994503),(1197,626472924476817989062301679784),(1198,8965991420966902775942),(1199,15100723345),(1200,1080969475833340078),(1201,11437526296992653131814),(1202,9298276039463032791218),(1203,999917328803635350),(1204,3023207),(1205,8302034751047320412305),(1206,16175169731),(1207,16174669997),(1208,8929021365024385925136),(1209,139104596893867),(1210,15101075606),(1211,139104396050640),(1212,1121523864993988761),(1213,1139547611231568050),(1214,1139543212849643722),(1215,29319661219450040407744537),(1216,123709018415257),(1217,14429716633),(1218,963850593868234838),(1219,3514721),(1220,279803768724178326555694850080),(1221,1445708812874547232),(1222,240188176272891670371462545434),(1223,8892402629997260775591),(1224,9298275989428407902297),(1225,123710024925262),(1226,100616455241785),(1227,1134987379708313724),(1228,837755852756664378),(1229,76472970819351584162988192),(1230,107212048482320),(1231,76472970819346635487969433),(1232,9335079445721964413122),(1233,76472970819353783857332377),(1234,1139531664957218976),(1235,8781690611216795689130),(1236,102266662387880),(1237,2072805),(1238,122058743955609),(1239,8412728724089973891266),(1240,3383607),(1241,73450139590326567721648266),(1242,1400655221998616608),(1243,19647073926779507122053142),(1244,2810167),(1245,16980418780),(1246,3449175),(1247,3383639),(1248,3088727),(1249,106114617548960),(1250,9150548936445525671993),(1251,1040432131183337622),(1252,9150593984536427307062),(1253,2892119),(1254,9187573042176412975271),(1255,9150593972441799458873),(1256,122058341351563),(1257,14315123807345938333762),(1258,9334921798841869369497),(1259,7121285487298574753916),(1260,999901932352118931),(1261,1139547611231617208),(1262,15973753047),(1263,869297544769192109),(1264,16309330098),(1265,12550815883),(1266,8486466157489234174016),(1267,133605830647955),(1268,102814740168794),(1269,1071959527463968934),(1270,122058341269643),(1271,122060220686486),(1272,129755929600175),(1273,9150666047630171045977),(1274,132504104665263),(1275,9150621010532305518689),(1276,14429716634),(1277,133606502359210),(1278,5030639288877243979901927477133368),(1279,127005875372207),(1280,3383631),(1281,29319698112943136233275424),(1282,9335137991416534663313),(1283,1139547611231748312),(1284,2941271),(1285,132504104575136),(1286,123708011618457),(1287,130853629173905),(1288,127005875364010),(1289,130857387450534),(1290,13208413754460270542886),(1291,783706608773414958),(1292,1585388578895831128),(1293,116560246309013),(1294,16309330130),(1295,74962293218737005958398120),(1296,1004408832058056873),(1297,102816619602090),(1298,7121285486749557366959),(1299,7084391982655930638369),(1300,1085498366644265136),(1301,594283158208390865837534789776),(1302,3481969),(1303,129757540114602),(1304,616564265157791339876579729574),(1305,1957934),(1306,1116994424628682904),(1307,11806208971939372072977),(1308,1071974922774503559),(1309,118210050629785),(1310,9335065932723790733506),(1311,1035929631336022183),(1312,999917878962053270),(1313,7158165463548002771082),(1314,1035927975893524519),(1315,12550750259),(1316,12549775403),(1317,1085497266461343889),(1318,102816753819802),(1319,1071959527463968941),(1320,67103279037336567931781206),(1321,12987070831177367224352),(1322,1693488165703065656),(1323,1085494517749383337),(1324,455616342022563348727372857480),(1325,122058744225949),(1326,8781650092566124880007),(1327,36573843362457421347078166),(1328,1116998270905163831),(1329,1139547611231748280),(1330,11806479192865622130720),(1331,9335137994166119268546),(1332,13872496542762075086873),(1333,13208332681418425950255),(1334,16979501165),(1335,130857051578507),(1336,596759038729692485308101558416),(1337,96718529974000387191210001),(1338,75264598352454141780648022),(1339,16980345005),(1340,1103505068840812700),(1341,130854434504879),(1342,139104597450972),(1343,1139544862452531371),(1344,1445686270402904086),(1345,1071962826737049773),(1346,130853629149353),(1347,102814740168732),(1348,16980344941),(1349,1085497268072218825),(1350,118210050654365),(1351,1080977169931051089),(1352,67708074123674889355853998),(1353,999901932351963226),(1354,9150422813660022513722),(1355,1080959577744744497),(1356,8855301948225745174700),(1357,3023191),(1358,138548666392600),(1359,1445717610041311280),(1360,864770298594459695),(1361,8301899612813741522991),(1362,3449191),(1363,15906619563),(1364,1026942225639629000),(1365,954862089062776981),(1366,614091106047893552814687387848),(1367,9039931536143424225474),(1368,8412728726839155589314),(1369,113811198918822),(1370,9187505493132019597506),(1371,1116998273120706712),(1372,71939498856165342952390824),(1373,13872496542762007986201),(1374,9187577558973267247304),(1375,1094501714923724970),(1376,96723215973969593341706272),(1377,71939425127747939240198282),(1378,999901931882307729),(1379,73450729886136376067539078),(1380,8486326530506415587462),(1382,1089973926376145066),(1385,564568668182809485801707192465),(1386,9150454355355659141272),(1387,8892357587952331268290),(1389,1094477526070509718),(1390,76170628670472686065156252),(1391,8929287105445987958922),(1392,15101075603),(1393,133056746307754),(1394,1094498966211584147),(1395,1013431976714641568),(1396,139104060383445),(1397,15100756113),(1399,12550815901),(1401,34156139369260889183739936),(1402,133603213631642),(1404,16040329366),(1407,12986944727638752886809),(1409,136905573990569),(1411,13208413754460270772294),(1412,1876093),(1413,16107651184),(1415,1094498968359362743),(1416,8302034753246612430993),(1417,75264524606063576010268817),(1418,134156727935186),(1419,34156139369260889183813712),(1421,29319698144468883111936022),(1423,8966144558197707735208),(1424,8412728726838417309849),(1425,134702725243050),(1426,122056059568273),(1427,1099011914909311159),(1428,122058341351581),(1430,1089970077414260850),(1431,9335174029561080512725),(1432,932341339932147846),(1433,569519521424225367597751271618),(1434,109413756493959),(1435,101167352135815),(1436,96718234826095207838384153),(1437,1121523865061089449),(1438,111225344855148633803726895),(1439,1544765462205054998),(1440,616567892894588977933727752392),(1441,1121520017039089872),(1443,8486331036855090684078),(1444,1121529912375042229),(1445,1974494),(1446,824256049930616982),(1447,2515308503280075497729613917339700),(1448,133053793386560),(1449,1892574),(1450,9187550532427432263849),(1451,8781690634856899731625),(1452,1121529913046130869),(1455,122059751022731),(1456,139104933011692),(1457,76473561164708137047490754),(1458,1139547611231781084),(1459,100949475365906288218857546),(1460,1121529911972389045),(1461,29319845718421472788291606),(1463,122056327962763),(1464,102816619602077),(1465,7600716163088030679087),(1466,75264487744115471537578184),(1467,100949475338882491699814470),(1468,1585381974309797920),(1469,36574286156395326617550880),(1470,34155991687204313848086545),(1471,1949903),(1472,72542633411202530060918817),(1473,11806425149670160793647),(1474,1532043),(1475,124806851911818),(1476,9298122867041077305433),(1477,73450729886136926427553966),(1478,1013431975707648145),(1479,122060220399751),(1480,299615645461891771489036132384),(1481,4888650045273050160963861810184224),(1482,16175128798),(1483,7121276478999942758446),(1484,106115154485424),(1485,133603012305043),(1486,1139547611097399465),(1488,16980541613),(1492,102816753819818),(1493,7084346957107501006992),(1494,12618009843415447429145),(1495,7464553199813961816979552584138841),(1496,14899478551),(1497,122058072916103),(1498,15101255833),(1499,1843407),(1500,594269556353898501132059508880),(1501,1071986468854669517),(1502,8966144563145510060200),(1503,1085490119702847633),(1504,97025631585535377879203872),(1505,1080962878159519856),(1506,1121530462131069129),(1507,8412544060560386654376),(1508,118761685926041),(1509,9335079443521531822237),(1510,1121502421430042769),(1511,13023910282176974159889),(1512,11806353092076122865689),(1513,1139547061408899245),(1514,12550815917),(1515,72846562344932065333076169),(1516,1085498367919333552),(1518,34156139337732942207516704),(1519,133606502359242),(1521,1139544311555875029),(1522,1139544311555596466),(1523,7674768884197953249416),(1524,1139547061408858291),(1525,118210050629767),(1526,4464548965583463874585),(1528,8117288054694580723851),(1529,9335079445721360433346),(1530,999917328870719511),(1531,1071983720075436198),(1532,16980517084),(1533,1932097572362125344),(1534,1121529911972421813),(1535,139104933011682),(1536,864776900026572833),(1537,1080963428250927248),(1538,133055471313042),(1539,123160135016604),(1540,91284893901607603404111910),(1541,136902151168160),(1542,594283158540468290710104785064),(1544,1589806406348177440),(1545,8892402627796627038377),(1546,12953452701),(1547,34156139369260888915304480),(1548,12987052816778589241376),(1549,8781695141206782566535),(1551,15973671119),(1552,34155991763780352531103776),(1553,67708036959933376402341984),(1554,284755528881373903497283764246),(1555,7158178969948368552070),(1556,8191178613780848468113),(1557,11437373169657520111641),(1558,1139547609419407541),(1559,626472923923402159352547131552),(1560,139104530170037),(1561,139104530301109),(1563,74962367014717751138255046),(1564,67103352950434546278785162),(1565,15101255855),(1567,8855301930079440609313),(1568,121509793718447),(1569,819741454247182390),(1570,1013428126947156118),(1571,4612122915974116933661),(1572,1116992773347090489),(1573,102816284008602),(1575,133606166577322),(1576,102266796220470),(1577,8412728729037172129949),(1578,122105197422654854925770786),(1579,819754099772031030),(1580,139104060448981),(1581,133605831155925),(1582,132502896590993),(1583,12550791322),(1584,133606166700245),(1585,122056126701715),(1586,119311374639250),(1587,8781695141208057569449),(1588,15101026461),(1589,100615448510550),(1590,133603213615274),(1591,8781668105864854454410),(1592,12953518233),(1593,1013430876330533009),(1594,106114214731921),(1595,106115020095641),(1596,106114483224721),(1597,12483739702),(1598,133603213394067),(1599,36573843430029008950460454),(1600,36574175471422335722389542),(1601,12483493912),(1602,1982650),(1603,1121529913046163637),(1604,106115221553297),(1605,122056059527303),(1606,12550750355),(1607,869296444452053046),(1608,4827785482278861670450123736801302),(1609,1071987015254663341),(1610,9335151504965538259138),(1611,14429905056),(1612,873796744135131270),(1613,8966135548799832473746),(1614,601708380518645410685210747014),(1615,1661894790738673720),(1616,132502963740842),(1617,1040432681274695830),(1618,8781523973630522900614),(1619,118207634554970),(1620,999887088743792779),(1621,864774697849143329),(1622,122060220399763),(1623,1121528813870317752),(1624,72542670417323005469524112),(1625,118210050654355),(1626,8781690629910171271334),(1627,130855844044998),(1628,1040455773166624934),(1629,1139544861177446556),(1631,5050921702712394336472547949453512),(1632,15369437304),(1633,11031603344631304355874),(1634,279794095952418218034696757270),(1635,9298122867039265316953),(1636,11677589521),(1637,8855473083357954695207),(1638,132504104665261),(1640,1445686270402904102),(1641,1008919575893114927),(1642,8265010628267090763823),(1643,12483428368),(1644,8523395679932774949014),(1646,963870386017198219),(1647,873799495061913738),(1648,8486511180284925698087),(1651,84122774093914),(1652,122059751022790),(1653,139101979648157),(1654,9335174031210079281335),(1655,132506319282349),(1658,1080977169931173935),(1659,16913121358),(1660,9298167937122211668057),(1661,16913399920),(1663,16913006656),(1664,16913268832),(1665,138552290271310),(1666,138550679658550),(1667,16912924726),(1668,138553900974171),(1669,16913317990),(1670,9150620988537844391975),(1671,8412584591307564245127),(1672,891803995953234055),(1673,73147133340642768407642226),(1674,564559297937638673671957897362),(1676,71939498793112749145948328),(1677,102815075868819),(1679,139104865894573),(1680,864790096045736000),(1681,824256600088977543),(1682,12550799535),(1683,1085464278964977830),(1684,122058341294227),(1685,871584749913088801011032358944),(1686,36574286124867380446691360),(1687,864793943195304000),(1688,71939609680763667063554182),(1689,1094505566838505638),(1690,122060287959235),(1691,1094505566905884838),(1692,1071958427885191337),(1693,1860043827621675046),(1694,121510397894802),(1695,9003105604190109843602),(1697,69521425806464304645562502),(1698,9335169526511208620205),(1699,1139541562776576173),(1700,1139541562776477869),(1701,139103388950701),(1703,1071958427952341161),(1704,85770296369245),(1705,1008891537675518010),(1706,15100747926),(1707,1117025214175510701),(1708,1116976276981891161),(1709,12953452689),(1710,299615645461932298936269348881),(1712,36574175471427282584936465),(1713,1008908581582118970),(1714,139104396050608),(1715,999917325514940563),(1716,279807093454708262015361998880),(1717,819734302320672815),(1718,8191228165471377375366),(1719,14429716615),(1720,138548934877277),(1721,113259362074671),(1722,53199082463666751790989448),(1723,16174817425),(1724,869297544567840928),(1725,1071953480082858119),(1726,1071983716652630151),(1727,7674638261117061898385),(1728,7195099482442733838508),(1729,1071980969685639343),(1730,102816082485383),(1731,279803768724178326555627741209),(1732,9298172445125053251740),(1733,1071959528067948713),(1734,1121502421899878560),(1735,134156727574675),(1736,1085470326346080422),(1737,36574175493945280184918033),(1738,1071983716719779975),(1739,8412728724089973784721),(1740,9335115476167445512386),(1741,132506319184045),(1742,9187577558973266985127),(1743,9335115457474271305909),(1744,12987016787981905813536),(1745,13577348635934797389872),(1746,963876434941231120),(1747,134705611301043),(1748,65289410570967669760229521),(1749,13577943169909817737264),(1750,626464154967882281909592916000),(1751,1121528814205984944),(1752,139104932954293),(1754,1612413468081176614),(1755,136902151110825),(1756,139104060121269),(1757,9187505488733570433170),(1758,133606166700233),(1759,1121529913381609641),(1760,614090803558139179633424572587),(1761,113262181089327),(1762,139104933011687),(1766,9150548930945954291766),(1768,1008889887535603799),(1769,1117015867252736089),(1770,7896134288640320413774),(1771,113811735707783),(1772,14429716630),(1774,132505983885485),(1775,8929233021562488823895),(1776,106115221545133),(1777,8929061902373466046630),(1778,1818799),(1779,130853696299181),(1781,130857521504425),(1782,6457112607209724887118),(1783,7158178969947227742342),(1784,15503966383),(1785,134702725243055),(1787,8892199938323725557814),(1788,8855364996965891448886),(1789,7121262966551994310710),(1790,4624946529753759811187359830524064),(1791,564568668182809485254904529056),(1792,12987016787981637378080),(1793,84122774093878),(1794,554662729721712285920464666768),(1795,1008925627905581208),(1796,5030631864864080847365894573277322),(1797,1071986468854546636),(1798,9150454355355390812312),(1799,927827294809350172),(1800,188030850195478),(1801,114912791191690),(1802,1974487),(1803,8412557569709867106472),(1804,15973785806),(1805,132507124932784),(1806,9298194954321929101383),(1807,75264635363083714307678358),(1808,133602945056915),(1809,7084252339176946802713),(1810,74962256325246109491724454),(1811,564568668182818492454092210336),(1812,9298276032309361516649),(1813,74960559017599351705911430),(1814,1099011914909589718),(1815,8781713152855103619244),(1816,8966180596340978229422),(1817,12953518237),(1818,8265069165717538734161),(1819,9298240007917234651306),(1820,9150675058121249792105),(1822,16913416378),(1823,15101075640),(1824,132503701938349),(1825,36573843403009611417452576),(1826,12953428113),(1827,132505044361386),(1828,12550594707),(1830,76171477315281164759933111),(1831,9335137993064527020204),(1832,130857454854339),(1834,124806650757288),(1835,8412557571359201657000),(1836,1026919682631073959),(1837,9187451429043555442858),(1838,13872496542763753201720),(1840,133052987965608),(1841,1094477526137757831),(1842,68915671629080378624761991),(1843,18777373889419200718953653516160606242),(1844,1071957328440713351),(1845,1139547061408858292),(1847,1067478468093370536),(1848,136903225057464),(1849,124258371362986),(1850,1071980968007803050),(1851,9298240007917234675882),(1853,968376736571383955),(1854,1040432681274720431),(1855,69823878640316744065187990),(1856,601708682786989298892510929030),(1857,13208413754460270772262),(1858,1013416031379914905),(1859,4464580488031405129753),(1860,8375664084311025746090),(1861,1121521114201645228),(1863,810742502202212376),(1864,824254950418882710),(1865,1026919682631098536),(1866,12953444525),(1867,927840490828922958),(1868,8486430115490425069607),(1870,12550750365),(1872,102816619552903),(1873,133603213631661),(1875,11806425149670160719904),(1876,26296534901072137126412313),(1877,11437247068317056942099),(1878,16241590296),(1879,15033172027),(1880,8855473062466562695215),(1881,8929093428670369226921),(1882,16711983320),(1883,837769598330101899),(1884,106114617442449),(1886,279794095952431733781381193750),(1887,1116988926331912283),(1888,14362820694),(1889,98967590600794),(1890,15101075610),(1891,87971266240647),(1892,15975425339125202829350),(1893,11806461196059701379097),(1895,14362239062),(1897,76473598089726430063116454),(1898,39549238965625904539745814821479907473),(1899,1121530463808970936),(1900,1121530462734844057),(1901,8892294512816187367510),(1902,10537345171),(1904,1013428677307007121),(1908,139104530211029),(1909,1094498968627724434),(1910,1121529912375124149),(1911,16175055023),(1912,1071983716719780009),(1913,68917073730263064254103705),(1914,1085473625216540847),(1915,15436562534),(1917,13577312604388260708369),(1918,68917073752787108832157841),(1919,139104933011676),(1920,139102986379445),(1921,299615645461932311582263738393),(1922,122609908498510),(1923,139104933011629),(1925,8855473044873370263623),(1926,136902151151776),(1927,616563056637872157411526312093),(1928,9150512885652569923662),(1929,139104530170069),(1930,963876435478102044),(1931,139104395854000),(1932,1040453573605908561),(1934,73451025232216983602512006),(1935,130855441146029),(1936,73450656099160081632133255),(1937,97025631585535375731589137),(1938,76473745663674069454094493),(1939,16913031354),(1940,1139544311555612853),(1941,1139544311891157173),(1943,1139547611231354985),(1944,8929264569304701395113),(1945,616563056637872164009267445920),(1946,1135020364116910097),(1947,626431815611830702781243973664),(1948,16913465464),(1949,1982589),(1950,2064626),(1951,1135043453593067613),(1952,80273610948733),(1953,9664700432),(1954,16912613392),(1956,12886425664),(1957,1071959527396843665),(1958,130854434496561),(1960,927843785403801681),(1961,188022327369750),(1962,130853696225326),(1964,108202661326189092844003375),(1965,75264524673617571024928937),(1966,9150593986187239162008),(1967,119311374639259),(1968,1121529912039489715),(1971,12550815919),(1972,102816216883354),(1973,130856783569091),(1974,10201571352),(1975,75264635291046463315312792),(1976,16912678936),(1977,133051108532248),(1978,927847086018789423),(1980,1071957328373555345),(1981,1139547609419391129),(1982,1135040159085330600),(1983,9335174031210079502548),(1984,869290946692645017),(1985,626470506071753915196482322577),(1987,1116958684795871261),(1988,614085967522769794793001386134),(1990,76171182144840392332361862),(1991,1089957431285432411),(1992,132507124932816),(1993,138552827142230),(1994,16913186902),(1995,8855504605810728960144),(1996,75264487577461392254812304),(1997,1139547061072363632),(1999,16241918016),(2000,792357796324418850233786949664),(2001,5111783787408652625982233968566452),(2002,74054860457265503704383520),(2003,8707890146113576337576),(2004,111225640025575111036100625),(2005,34155991763778151293124625),(2007,8781690634856362746022),(2008,16242032718),(2009,8781690634856765464745),(2010,7674714824509750386828),(2011,7158165463545855164550),(2012,9150404794861318774800),(2013,299615645461891771488432029721),(2014,113810192146567),(2015,792356585258722879859044245536),(2016,136904768684089),(2017,16912957531),(2019,2064570),(2020,123157785583712),(2021,15033909344),(2023,8855401009271242760281),(2024,10469466140),(2025,1117005966950203439),(2026,114363102445743),(2027,9334989363281035919438),(2028,206716307021912),(2029,16242098262),(2030,569521333742904006832356163752),(2031,122060220342417),(2032,8117346603139205382289),(2035,1103507265045233832),(2036,1876154),(2037,102264380407942),(2038,1134987379708313691),(2039,1597626),(2040,873798944500670602),(2041,133603213631627),(2042,55617266144289887205113992),(2043,16912449595),(2044,1013431976714764441),(2045,6493974576207536152712),(2047,1013431976714764481),(2048,8855306450726129352848),(2049,1094506115453378743),(2051,1040455773703315625),(2052,7084387477404552478753),(2053,14966014030),(2054,1080966725309087856),(2055,626466576952123673864243265696),(2056,8301998709604642652294),(2057,133603750527158),(2060,9335137999664281403596),(2061,6862891440529069260833),(2063,8265069192107898028065),(2064,864770299802632225),(2065,702645110793838625),(2066,968380584526274698),(2067,4827785482278861670450123669446678),(2070,14429692057),(2079,1121502421832769696),(2080,1080977166776877137),(2082,139104395796656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576210 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10aa565c0970889 0x158c4fe442b84ee 0xcea4fec53d16a6 0x271416987890d36) (w 0x22bc40f89fd058a 0x34922b1cb530ac6 0x3ebc39c469b8416 0x27ec34d87d7035a)) (q (w 0x1734215856303e6 0x368a2b1cec10a7a 0x152c516819d043e 0x15b414986cb0d9a) (w 0x13b44578855138a 0x168471b85a917fe 0x3b0440f805d03e6 0x19d42b188a90bb2))) (q (q (w 0x39d4110421f831e 0x10ac10f87d703d2 0x3e4a10fc6751d82 0xc346d388a31742) (w 0x31b2276cec103e6 0x2b3e76089fd83e6 0x1b5a276c4ed0fad 0x87c56784ed039e)) (q (w 0x7cc1108ec10ac6 0x22ba10fc6751d82 0xb344c4892d14ea 0xcea276c3fb00ba) (w 0x13b442a8a7582b2 0xdc03287890eca 0x143444888a3114a 0x3f6c40f88010a26)))) (q (q (q (w 0x1a444c4806a89db 0x228c036800309be 0x40c0b980470f56 0x249c0998131042a) (w 0x1b2405480ad0156 0x1e2459c82cd136e 0x145402e886d0faa 0x2942035c2310656)) (q (w 0x1a4669481531916 0x1a443b28065072d 0x200440f81a300d6 0x3c52035cec109da) (w 0x101c02e851d09be 0x22c479788ae872f 0x19447d485e1115a 0xe5c3828a2d0caa))) (q (q (w 0x1d921cbc233080e 0x2154451839714ea 0x9b2035c80100d6 0x26c460482ad030a) (w 0x8c44a686c9124e 0xe5e40889da830b 0x6123d5c157133d 0x195434086ab0d6e)) (q (w 0x1e2416689b70156 0x22447ca88a30f56 0x1d94032806100c6 0x174436886f0faa) (w 0x21541188303114e 0x1e2405489b680c7 0x1740ad86910262 0x38fc42a823100c6))))) (q (q (q (q (w 0x3b04276806b114a 0x18e400881f0346 0x3f6a035c50d006d 0x18c0c2c8a90ac6) (w 0x13b6203851c80c7 0x854340ca490559 0x8c440f81850346 0x253436489b1124e)) (q (w 0x1744008063058a 0x13044b541859d82 0x39aa355cefd1342 0x169235bc8f7040e) (w 0x2f429d8da711a2 0x82c4c2830d0cda 0x27644e88563040a 0x55435b833d134a))) (q (q (w 0xbdc17689d700d6 0x61442a865b00c6 0x35743b242ed9d82 0x1740ae8159114a) (w 0xa8c2cb860c85ef 0x2b5414d8db91752 0xb142b188a905ee 0xbde45787891d82)) (q (w 0x1ade11382331b49 0xbb403182f71fb5 0x23da176c18510aa 0xbde102820b16c2) (w 0x3b045b081ed11ed 0x1f5617a82ef0fae 0x3bfc30b8c071579 0x141407784910ac6)))) (q (q (q (w 0x22943ea85a9040e 0xbdc19e8c1502ba 0xbbc3eb8e450eca 0x215435b82ed05ea) (w 0x176402e8ec1030a 0x18e7ca80631002 0x3be0f985d10525 0x18c456821f1bc9)) (q (w 0x6e455940639d9e 0x184c2d4832c830b 0x87e591866c840f 0x882176cdb91cd5) (w 0x12ea196c5cb0bd2 0x15ac48e416382c6 0x12ee2f985ef044e 0x19c473588ff1739))) (q (q (w 0x15ec4bb81910b5e 0x16bc6dc45638a7e 0xce40ef8d648d6f 0x18c45587d704ae) (w 0x33340aa8a348fab 0x18c45585251416 0x183c6c78d3c9123 0x9dc30f88a98cde)) (q (w 0x3f6c44887d5123b 0x9dc69f47d59d82 0x7c420948919b1e 0x22443eb8edb0442) (w 0x104e2e5866f1b1e 0x172c30f8edb14f5 0x22ac7608fdb0826 0x23fc424441380c6)))))) (q (q (q (q (q (w 0x262c53947d79606 0x107c56b8765114a 0x19c425d84d707e6 0x1d96453805d10de) (w 0x187445789c50b5e 0x22ac40f86130c2e 0x1f5442a8fdb00c6 0x22aa209c4131002)) (q (w 0x171420980630e9a 0x1d92209c0631156 0x200445789c50b8a 0x39045b086130c3a) (w 0x207c20985bd01ce 0x3b047ed80631156 0x2b2a031c7d510aa 0x18c7ca441388b6))) (q (q (w 0x1b2429c8d3a80c7 0xb2c0bb8cc28ecb 0x68c19a89491812 0xcec0eb87e682ef) (w 0x126c28f47d5867a 0x89454281c29003 0x2156621812c903f 0x11bc1a984350785)) (q (w 0x196450089bf0876 0xd4e1b7851f0e02 0x1c3a1e1c53d0e3d 0x16cc0db8c8d009a) (w 0x1b5c0f981b51106 0x33406a870e809b 0x212c1678832819b 0x23c4167894c886b)))) (q (q (q (w 0x287a2d9c82d10c6 0x852431c18f0b7a 0x174469c486f8462 0x1d3c16987729123) (w 0x22be16d8a24914f 0x19d46f0823d0439 0xcf46bc8c02843b 0x23dc0eb8e6e92d7)) (q (w 0xcf419d896b05da 0x2716533837492d7 0x3f7a4ebc3a70b15 0x38e400f49d98a1e) (w 0x143c1b8837f11ca 0x1a7c34e8499115a 0x235c44284a113a6 0xfec44e84010722))) (q (q (w 0x1ea00fc3f311e2 0xdfe1b4803d0742 0xe461dc81f51ce5 0x221c4d087070da9) (w 0xf1c5f3440191b2 0x94412b8b2c878f 0x75c1518b2c8943 0x36a234ec33d0676)) (q (w 0x76c4bb415f82be 0x544573469f9e2e 0x38cc52687d482a3 0x53e0818311029e) (w 0x32140818aa70621 0xba40d782c08e0f 0x22160bf85db1fe2 0x18a444280071ad9))))) (q (q (q (q (w 0xc440f6829f1d26 0x40c18787070a9e 0x3e3c4394885990a 0x19b244ec00b002a) (w 0x1c1e383889d110a 0x221633682130bb5 0x4bc03c810b0411 0x56c63483a900fe)) (q (w 0x32141ae85e3046a 0x23c424886b88413 0x23ac2608ead097e 0x203a25fcf3d0402) (w 0x12fe25f84c19bca 0x3cf425f86d317e5 0x268225fc88711b2 0x23644438f3d0412))) (q (q (w 0x1ae624f8fba8413 0x14bc44ecbb70411 0x251225fcf9f097e 0x23642f18d970da6) (w 0x12fc5db8f3d110e 0x100456b8bd6897f 0x2fe42d784f11342 0x100644388d90b8a)) (q (w 0x26841cd8ce90411 0x23640b885330a6a 0x82679e84bf110e 0xcec6178bb912d5) (w 0x57444388d9067a 0x12fc20082090b6e 0x8266428f3d0422 0x3cf4104889d0ce1)))) (q (q (q (w 0x1a6417b82ec8413 0xe8c19e833b0d3a 0x19c46cc88ff0a56 0x12fc44388d90cda) (w 0xe8e1048f3d190a 0x14ac6cb8cb10679 0x57434e452f89e2 0xe8c2db852f0cde)) (q (w 0x84425f84010412 0x82679e888711b2 0xc321d1c5ab1909 0x29dc1d18e6111fa) (w 0x824260440183e6 0x26d44b142098a1a 0x100464244bf859e 0x377c6d644019e7a))) (q (q (w 0x1ac32f88ad1f62 0x232c79e85110a26 0x100401784930412 0x1a665448d688983) (w 0x1a64369c0411f61 0x15c438387b709be 0x232c45e8f3d0982 0x7dc200802f0412)) (q (w 0x2fe447544c1990a 0x3cf2260cf3d0982 0x36ac79e469997f2 0x22b62e78b7e913b) (w 0x25ae1fd89459f62 0x232c3828a2d113a 0x100401784930412 0x232a200c69911d6))))))) (q (q (q (q (q (q (w 0x1a64475820912d6 0x137c0a084010a3a 0x32142608e9d0f6e 0x100610488cb117a) (w 0x16a42d785df11d5 0x53c3db44c19e7a 0x261c28e84df0d33 0x22f446c84c10e66)) (q (w 0x4d433882091196 0x3e7c53b866f0d3a 0x1cce6428f3d0802 0x227620381590ee1) (w 0x23ac10488cb0e66 0x29dc337869d17f2 0x1cce79e84011f3e 0x101c3db81650ee1))) (q (q (w 0x1294696892f09be 0x3ab45968db711e2 0xce416285790546 0x1a7409a8733044e) (w 0x19bc53b88eb0c26 0x3cf42008f9f17f2 0x59610488cb117a 0x101c200cd5b0ee1)) (q (w 0x3cf41f98f1711d6 0x203a399c2091196 0x1ccc7cf849314f6 0x23ac1fd8fb10b9e) (w 0x3cf464283f31e2e 0x22f611382091196 0x23ac58b85651c71 0x359425285a90b2e)))) (q (q (q (w 0x77c0e888f11cd6 0x22f426b81911b6e 0x23dc0f685791d5a 0xce410488cb0426) (w 0x349401784931f3e 0x32141138f3d02ca 0x23ac11984008af3 0x100611383390d6e)) (q (w 0x36dc2bc85931cd5 0x23dc0f68401165a 0x124c7cf83390426 0x32141138d25005e) (w 0x100610488cb1e7a 0x124e3828a2d0981 0x1ccc6db851d1cd6 0x135c10488cb1e7a))) (q (q (w 0x13060c8840102ca 0x82446584930a39 0x124e200816509ae 0xfcc2bcc51307d9) (w 0x23ac6b48fb10926 0x16a42d785990b26 0x135c10488cb1e7a 0x6a45ec02f02ca)) (q (w 0x3684756870b059a 0x23ac0358d691312 0x14fc2b1855116a6 0x22b47d888d10b3e) (w 0x221c46c88d70fd2 0x100426b82091196 0x32140fb81e5005e 0x6e0b28f3d117a))))) (q (q (q (q (w 0xc7c19183bd128d 0x1c1c19987b70a02 0x3ec46b483fb1782 0x19d42e285cf11d6) (w 0x3cec33684670036 0x232c46b87e91e7a 0x10040b284d70412 0x71c64281f7005e)) (q (w 0x13047cf801b917a 0x1e52260cc851a4a 0x2f0416c85b31486 0x232c4438f3d07ee) (w 0x23c419584010412 0x3ec428985288b67 0x16cc20383fb0ee2 0x7dc01782091196))) (q (q (w 0x1c5c4754529990a 0x19b46dc829f0a52 0x349444388bd1b62 0x7b42608e931e7a) (w 0x36e2294c8d9190a 0x3e7c19c87330926 0x3cf42608e930a52 0x130664281ed11b2)) (q (w 0x24144c3801f0a35 0x23aa00fc6c90d9e 0x232c1f98f1712d6 0xca2294cf3d0412) (w 0x177c2f08203039a 0xa44087904511d6 0xccc19a850106d2 0x1b4451683c908ce)))) (q (q (q (w 0x1c2c3828ae30cda 0x3cec294851d0926 0x1fa464283031e7a 0x232c44388d911ae) (w 0x10040b284d70412 0x411431145298982 0x1c1e2e285b39e2e 0x3e7c19c821311ed)) (q (w 0x349401784c10a52 0x130610488cb190a 0x16bc249889d11d5 0x2b3447b821f0676) (w 0x3e7c79e82091196 0x344c4074529990a 0x323429482131446 0x3e7c26082091196))) (q (q (w 0x144c5a94529990a 0x1a344a485e311ca 0x9543b884ed0e16 0x23642508e9311d6) (w 0x1304200816509ae 0x84c41681ed03ca 0x321429481f3005e 0x12867cf82091196)) (q (w 0x3ab416984a51a59 0x1a74478816b0bc7 0x135c3368db10c26 0x20b40f68f3d02ca) (w 0x14a40f9802f0426 0x3e7c10488cb190a 0x15e47d8416b8942 0x164c24983f307f6)))))) (q (q (q (q (q (w 0x1764130816b0b32 0x7b426082091196 0x644642852903e6 0x5542f1416b8942) (w 0x19b4478833b0c26 0x23ac2d785250d6e 0x84c41684a102d6 0x3e7c29481f3005e)) (q (w 0x8244658f3d190a 0x20b20b5c16509ae 0x424167817f166e 0x107c18788f10976) (w 0x119c151829f0c4a 0x19b412e8e930c26 0x59444388d90036 0x17140b5832b0982))) (q (q (w 0x32140fb8f3d0b5e 0x87c2b18e5484bb 0x2364642825d0a6e 0x97679e85af110e) (w 0x37743b880651389 0x3cf412e825317a6 0x13040b2888711b2 0x976017816b0656)) (q (w 0x119c1e48e9d0a01 0x7b42db866d15c6 0x5941048f3d190a 0x2b340858cde8943) (w 0x221c642801b0622 0x97c0e78a9912c2 0x5ac195825d0942 0x7c345401b8982)))) (q (q (q (w 0xe8c3a8401f8d9e 0x7c19a82cf105a 0x59426b82091196 0x347c478816b0802) (w 0x321400d81f31e7a 0x16bc10f8e6a803f 0x7cc79e801f11d6 0x398200fcc850036)) (q (w 0x16bc1238241043e 0x5ae64281f31e7a 0x14fc46881850e19 0x174451789f10eaa) (w 0x1c8c3f0418583e6 0x398436b8ba91b3a 0xfec3b88fb1048a 0x16dc3348493080e))) (q (q (w 0x32340b588eb030a 0x6c0f9801f18be 0x8244658f3d190a 0x1a6200dc4c102ca) (w 0xdc7cf8ead0276 0x232c46c8c850cbe 0x7e00d85710412 0x5960a3814512e1)) (q (w 0x1eda0c2cc771599 0x6147cf81411d3a 0x349421281650f2a 0x4d42b8801f03e6) (w 0x321410488cb0036 0x7e74e87ac8037 0x143445941658282 0x6c32a8165030b))))) (q (q (q (q (w 0x7a0b2cc8503e6 0x322c549401f827a 0x19540b2801f0ece 0x4d464281f30036) (w 0xcec17188f6803f 0x7cc09a801f1f3e 0x2f3c276401f990a 0x283426b85a91166)) (q (w 0x34543b388fd043e 0x323445d82270492 0x22dc186816114f6 0x5860f985d110e6) (w 0xca4233810f0a01 0x16a410181cd0cda 0x1c1451685df0bc2 0xc0c26b8c4109da))) (q (q (w 0x59614884070a2a 0x80e53b85ab04cd 0x2f041fb833302ca 0x1f6445a8f3b080e) (w 0x3cf400f81611f3e 0x29ec0b588bb044e 0x6c32a8c850ba2 0x80c53d416580da)) (q (w 0x1e7451742038ba2 0x19a459185db0c56 0x8260f98c8d061a 0x76456680c701ed) (w 0x16dc13381911122 0x2c8450d82090cda 0x13e427a84f11342 0x1b40b288b30406)))) (q (q (q (w 0x3cf400f8161116e 0x29ec0b581f3061a 0x6c32a88730ba2 0xec07d401f990a) (w 0x31e0b689a11642 0x5866428e9d180d 0xda4230815301f5 0x2ea414e80c702c2)) (q (w 0x398447e8c41116e 0x7c3b38245047e 0x195443985d114f6 0x7cc1868f3d0036) (w 0xcc4f440c7990a 0x317c00f8767018e 0x7e642801b0caa 0x31e64285d11e99))) (q (q (w 0x395c0db853f1a91 0x4e419a40fb8ba2 0x26c474e86c90f5a 0x3ec41082cd055a) (w 0xc3413486d7033a 0x195445b8f3d0746 0x3ab464281f30036 0x356207dc0c7003e)) (q (w 0x162c28284610c9a 0x6e44598cbb180e 0x4d445d89e902ba 0x9243b382430222) (w 0xc4447e8b231752 0x87c2d4824b1af2 0xc3445b8c8d1a2a 0x7cc43985d114f6)))))))) (q (q (q (q (q (q (q (w 0x31c07d8f9f044a 0x32142e881f3003e 0x7e00d86551e7a 0x84c2d78c030509) (w 0xa6c3ea40c7910a 0x347c06140fb8676 0x22dc47b82e505c2 0x3cf4642801b0caa)) (q (w 0x22cc63487ac8187 0x4ca0b0ccab0272 0x22e20b2cce700d6 0x83a0b5c1a316a6) (w 0x1bd413187eb0b6e 0x3ec4354805b1696 0x40c45b8f3d00ca 0x339c098815502ca))) (q (q (w 0x1f6c6458767005e 0x7c0358d29170a 0xc34137801b0caa 0x16a45ee405b990a) (w 0x101c47e821f09ae 0xa142ed874d1176 0x4d479e830d00b6 0x3e7c1178d551166)) (q (w 0xbc673813102aa 0x2e143ed8c8b0ece 0x7c0358c851a52 0x228a02dc01b0caa) (w 0x111c45f84870932 0x3dc3138625004a 0x32ea012c491054e 0x22cc012808b0146)))) (q (q (q (w 0x22c053866e804b 0x94730803501ee 0x124400d86551e7a 0x16bc79188ba804b) (w 0xb1447982ed146e 0x6c32a88b71e7a 0x7b400f802f045e 0x3c6445c4035990a)) (q (w 0x261c4a4851f1ae6 0x22e36486cf124e 0x146c28f840509d1 0x22e40bb86b1130e) (w 0xb1c191868516a6 0x22c19a8333046e 0x8bc3ec8871116a 0xd4012408b8ece))) (q (q (w 0x40c3d683030116 0x3e7c6aa88b3026a 0xbc673813102aa 0x34a43ed8c8b0ece) (w 0xc240f681e500d6 0x32145c2816500b6 0x9600d8655003e 0xafc17382dd1d85)) (q (w 0x7b418480251042 0x19540b28ce700b6 0x32145c2801f0036 0x39fc00f8fdc804b) (w 0x7b44398b851fe2 0x6c32a88b7190a 0xaec0d789e8806b 0x6bc66f405b861e))))) (q (q (q (q (w 0x16c184827b0117 0x19544398ff1006a 0xd66428b850036 0x32343ed88730115) (w 0x2e1400d8655006a 0xf2453b405b990a 0x337c0dd853f15be 0x16c76185b715c6)) (q (w 0xc34646826f0fb6 0x19544398f3d006a 0xd66428b850036 0x5841668cd11671) (w 0x564130405b8656 0x2fd2045c3390676 0x14440d28385180a 0x2c40d188a31172))) (q (q (w 0x3e7c0b08ebd00b6 0x6543a688bb0116 0x9a42ed89e90322 0xc341888c8d159a) (w 0x321400f802f1e7a 0xd441080251d5a 0xd5202dc01b0caa 0x2bbc28088bf079e)) (q (w 0x184c2ed84671a5a 0x16bc338874d09ae 0x5841668f371176 0xbc79e8c850656) (w 0x126c8058821003e 0x94756850d1166 0x6c32a85111146 0x29e063830e8147)))) (q (q (q (w 0xce419d81590246 0x143445980a31f3e 0xbc00d86551e7a 0x28e01a8c85003e) (w 0x1d32063c6131a59 0x2d4a0b2cbf91f4a 0x1ab443740a38146 0xa943fb416d9672)) (q (w 0x1d342cf846711a2 0x2e142e285af0ce2 0x19b453c867082ef 0x40c0b68f9f12ea) (w 0x14ec1da8133026a 0x7c0178f3d0a26 0x20840128ead190a 0x79400d8655006a))) (q (q (w 0x234433841a580b6 0x32145c28f3d034a 0x208400f802f0346 0x69600d8655006a) (w 0x5b47cf81591ae5 0x19d42e78131026a 0x9475681a50b3e 0xbc0d1805b03ca)) (q (w 0x22ec01a8821003e 0x321479e88b702ee 0x22ca0d2c01b0caa 0x40c28687ad0276) (w 0x80e09a81290262 0x1d9c493872b1df5 0x22cc1138255042a 0x3e7c4ba83390116)))))) (q (q (q (q (q (w 0x6942d4820302da 0x22e40d181771176 0x22dc79e80a30a7e 0x94756801f005e) (w 0x7b40f280351042 0x6c32a87db00b6 0x2eb20d2cc85170a 0x3af43648601137e)) (q (w 0x48405342039672 0xce4045833b04aa 0x3cf445d82031f3e 0x94756801f005e) (w 0x16c0f680351042 0x69465388a30152 0x6c32a8c85170a 0x5dc051853e8117))) (q (q (w 0x22dc79e88b30116 0x2e1400d86550fb6 0x14345a5408b990a 0x19540b5816c8147) (w 0x29c71f8f9e814f 0x22c28680a31176 0x94756801f005e 0x16c0f280351042)) (q (w 0x3e7a045c01b0caa 0x6c32a8c8502c2 0xcec051c0251d5a 0x9546b940a7826a) (w 0x39c431141618672 0x22ec2d7869f17d2 0x2c40b08f9f1d7a 0x144c28880131146)))) (q (q (q (w 0x4cc13a82690cea 0x22c0848e49061e 0x208402d81ed014e 0x195445b8f3d006a) (w 0x321400f802f0036 0x22ea01ac0251d5a 0x75c4598d651e6e 0x4c286900b03be)) (q (w 0x3234526813303da 0xb1445b81091c92 0x22e79b900a80b7 0x28c0458f370da5) (w 0xbc01a82c51f3e 0x3cf400d8655003e 0x29e00d86551176 0x3b0c1ed8e131e3d))) (q (q (w 0x158c1ba83551b5e 0x36e417686410a7e 0x17142d7874d02ee 0x5865c28873116e) (w 0x16a462c8d971ae5 0x21cc45b83f30bbe 0x28b405388b30462 0x58445d894d0d9a)) (q (w 0x3cf45c2805b0fb6 0x3e7c00d8655190a 0xb1400f802f0146 0x56c6b9416b806a) (w 0x143443988b7185e 0x368c45c417787b6 0x22fc1768b530b52 0xf6c0b58176834b))))) (q (q (q (q (w 0x25343668a2d034a 0x29c459850d058a 0x1f6c0b088bb0462 0xbc7cf80a300b6) (w 0x195401a8b85003e 0x5ae6428f3d0036 0x22cc0b58bb71f61 0x16c3ed8161014e)) (q (w 0x195479e8f9f0146 0x2e1400f802f0036 0x22fa02dc035190a 0xa8c73082f50902) (w 0xd416280250c26 0x5643b383fd026a 0x195402d815d1166 0x177a051c9450036))) (q (q (w 0x16a426b82330b7e 0x1d34336866f1176 0x22cc3b383fd0146 0x195409a815d02b2) (w 0x16c00f802f0036 0x10a2051c9451e7a 0x19bc03c852f180e 0x300c01085b5041a)) (q (w 0x27a435b8db90546 0x4c4097833d0faa 0x7c43981ed0146 0x16c0a78035170a) (w 0x321400d8655116e 0x864a283db1e7a 0xc3447b82b70185 0x29e02d8035190a)))) (q (q (q (w 0x15ac2b687151171 0x16a42cb88bf182e 0xbbc09d8d591176 0x75c35b8db905b6) (w 0x143419e87d51166 0x7b401080a30cea 0x53c3d68945014e 0x94756803500b6)) (q (w 0x195445b8f3d190a 0x179200dc01f0036 0x444304401f8ada 0x123462280368043) (w 0x1c743a485fa804b 0x16e12087ea806b 0x6a051c5d11b05 0x3dcc3cc40a784fa))) (q (q (w 0x2e340b38f328187 0xdbc21b416198a6 0xfbc2968a2a82d7 0x6967e788c882ef) (w 0x80e477823110cd 0x8265478e351191 0x2f1a106c1f3145d 0x285a107c8af0352)) (q (w 0x278c72487df0426 0x277c15f8b37041e 0x193a107c0a7057a 0x277c0cc8549164e) (w 0x153433688e10326 0x666053820f0a9e 0x1534593866d1ef9 0xb6c2a4854f032e))))))) (q (q (q (q (q (q (w 0x385a107c19905c2 0x87617082db043a 0xb6c31f8213172d 0x83c10e8bd505c2) (w 0x16820ccc199014e 0xaf473e82170a7e 0x187c6dc8b99053e 0x2f1a107c66d0cea)) (q (w 0x307c040421d9bc2 0xb14063425d8cea 0x270c5de40c7843a 0x9746e980c7026a) (w 0x83c314821d05c6 0x1b14336867109ae 0x364c74740c79356 0x9241718bc30ed6))) (q (q (w 0x34645e382270496 0x9cc00d420f8cea 0xb6c12fc2bd043b 0xd441a685a684c3) (w 0x9c47db42638cea 0x49609282be84cf 0x135c1c88a8f17b9 0x49413988fd0a7e)) (q (w 0x99c0db8227026a 0x6d44fa821704c6 0xb6c5cc824904c2 0x16a4362820f0ea6) (w 0x23aa10bc0c70a9a 0x211c09282730cae 0x1d4c16d89f5042e 0x1b142d4854d041e)))) (q (q (q (w 0x324a092c199018e 0x19d40638125047a 0x31c0cc8634818f 0x4962888f04818f) (w 0x3f0a107c2730ff9 0x85e0cc802f018e 0x98611e86751bcd 0x38f2131c1991f95)) (q (w 0xa7c1398e1f018e 0x98c0cc82bf1dea 0x31c7e3426785b6 0x3f1a063c2630332) (w 0x39407042718332 0x9c4616862508fa 0xcec13382db018e 0x28845e340c785b6))) (q (q (w 0x39631882e51982 0x39410b8a211d85 0x31c13182610422 0x73c2908de2818f) (w 0xbc109826281cb 0x2b5c2644217818e 0x32bc16b84631452 0x9862e38e1b1dae)) (q (w 0x126c131c0b108e5 0x9c6289895284cf 0x225213ac47f0719 0x104109827b82ba) (w 0xa1c6058de5005e 0xa461278526850b 0x16741f583a70805 0x85a14ec2731dda))))) (q (q (q (q (w 0x2d1a142c2851326 0x9bc16d819916a6 0x6646f2426f9732 0x173c44a42a5850a) (w 0xa140cc86770426 0xa1a142c2a5005e 0xa9e14282a58a1a 0x9ea15bc0a707d5)) (q (w 0x302c28685150082 0x2c3a13dc2a7050a 0xa160bf8183069e 0x2b1a153c5eb1c92) (w 0x2bd44f385d10ac2 0x9f40038e490586 0x2ea47518e548577 0xafc0e886770b36))) (q (q (w 0x3c8216bc27d0586 0xa8c2a782c303a2 0xb6e13e82bf0c1a 0xaec16d8ff302f9) (w 0x2c3c1a782c30cee 0x400a0bec27d05ae 0x5f47f982a701aa 0x654566417d8cee)) (q (w 0xb5e4ca8b908577 0x17d216dccd11299 0x126428d42e18b96 0xbb605382bc85c7) (w 0xbb2170c58505c1 0xa9a199c1af05d2 0x153473742a79fe6 0xdd64a6802e86ab)))) (q (q (q (w 0x34da1c6c6170c15 0x97471643a38b9a 0xf3e07f8c2884bb 0x54211ac50d0469) (w 0x175463341518a1a 0x100669a8c3887ef 0x2562201c3651929 0x64c44b440586ba)) (q (w 0x10de3f18690884b 0x2ab2223c69b0419 0x34d4599447d9f22 0x1206728880688ff) (w 0x3d6a243c9ab1b31 0x1a7c7c1449385ea 0x13061af8cbe8943 0x1ca2274c0071a85))) (q (q (w 0x3ad44ad4505826a 0x14b60c985868a53 0xe6220dc3650835 0x66c55c43999ca2) (w 0x14be28689388337 0x11a22a6c5091bfd 0x142456943a5874a 0x158e2e288d488d3)) (q (w 0xdfa2b8c10b0fdd 0x174c704437f8326 0x114e25284528af3 0x174c01482751dc1) (w 0x144c0ad83ed0262 0x27da13ac41707d2 0xd6420145878c62 0x10161b084048807)))))) (q (q (q (q (q (w 0x4062260c3670981 0xd6420d45998b8a 0x16fe2cd86768837 0xa3c22b80830c29) (w 0xb4c53480dd055e 0x1b0c34b849f0162 0xa3e4df873f0df6 0x34b222bc56d1d0d)) (q (w 0x20c33f45cb8932 0x24043de83ec8bb7 0x178e0b4853087db 0x1b72143c217050d) (w 0xa1a270c4e309c2 0x19d419b4287854a 0xa1c17280e4854b 0x298c79840e58322))) (q (q (w 0xcde14382e50afe 0x330408c8e590579 0x46614382e50c62 0x1da2072c33701c9) (w 0xa44017806502ba 0xa1c172827b1bc2 0x57460582868523 0xcde2938286857b)) (q (w 0x138e15e80c71bc9 0x138c3a981592001 0x4641488c0a8bf7 0x138c01782130bf6) (w 0x39619b828701ca 0x19c45718b8511a1 0x1f9c08c85eb0416 0x73c33b821904de)))) (q (q (q (w 0xcdc07282ed0332 0x18c4660827b07b6 0x39615e828705ca 0x3940178213123d) (w 0xbc10988b3057a 0x275c3234119857a 0x3e8c759829f0572 0x31c6f880e505ca)) (q (w 0xadc1f58119057a 0x343c2934199850e 0xa7417286311982 0xaf40638df10332) (w 0x3602137c2870232 0x9bc7db8337047a 0xb040488199053a 0x37c414382e507d6))) (q (q (w 0x24608c82bd018e 0x31c19c82190ced 0xb940488119057a 0x3947e34091850e) (w 0x466053830a818f 0x666048810b03e2 0x6647cc80a10add 0xb9406382ed0216)) (q (w 0x28604880e5050e 0x28414381591815 0xa1c15b8fc88143 0x3940178213119e) (w 0x2460488743057a 0x84c6058cd504f5 0x24415e81b7005e 0x2d2a048c2870142))))) (q (q (q (q (w 0x1dd2048c091042e 0x28619f806502b2 0x280a048c2bd0121 0x402441f40c78936) (w 0xa942bd83f681cb 0x3adc31741999b36 0x7ac2238d4b0786 0x14f40cc82a50766)) (q (w 0x19d41238ef083e3 0x85e2e18e0a8427 0x1d5c2f9885b0bdd 0x159210cc3cb0b62) (w 0x1ce2137c57b131e 0xc0213dc3f703b6 0x2444e382bf006e 0x19d46f382a4850f))) (q (q (w 0xf641e6859e8523 0x19d473b429d8cea 0x110c1408610856f 0xae66a7864a8503) (w 0xda15ec1cf1699 0x194476142e58446 0xcde21a88148617 0x21821d9c2d91259)) (q (w 0x217c43287811e06 0x35821e6c85910a6 0x19d417243d985a6 0x91433a8d7a85cb) (w 0xb3c2b6868887d7 0x138e123874a886b 0x1e1c44f8f111f75 0x2282293c8991136)))) (q (q (q (w 0xb4c78144dd89ba 0x186c30f88f48adf 0x1806329883c8bf7 0x342c0d18d051489) (w 0x137626e88928c13 0x1faa02dc24700b5 0x269419d833d03ae 0x18960a68bb28c2b)) (q (w 0x189e2cf83550b4d 0x105c13a8e271dc1 0x167a13ac5131b12 0xac6f6441791a2) (w 0x226a314c6d70212 0x2c45b5462b9e16 0xfe01f80888c63 0xd5c00d8a67140d))) (q (q (w 0x2262c1836106ba 0x2cba326cc511061 0x32ec230845b162a 0x2d2c7f48bcb1342) (w 0x116e00d861701c6 0xe344bd829b1ca9 0x195e50484748c9f 0x3b041b780b10aa6)) (q (w 0x165460680810aba 0x31ec64185390b22 0x2d2c16f82f117fe 0x116c2be8ef70ad6) (w 0x6c2db864f0862 0x276c178cb030882 0x301c2db8ab5140e 0xd7400d861701c6))))))))) (q (q (q (q (q (q (q (q (w 0x146232fc45b06c2 0x2d8228cc51b1702 0x110232fc01b0cbe 0xd842628f7b05f2) (w 0x3c941788a068d0b 0x185c071845b06c2 0x6c5b0865f0b6e 0x24fc7ac883a85e3)) (q (w 0x2c41b784730dee 0x3a2c1f38c7b0aba 0x202c29c85910b2a 0xe841cd84b31d82) (w 0x1a1464182f10922 0x3c945a985b71dee 0x185c0718b610cbe 0x116c1b0835f0036))) (q (q (w 0x216409e876885e3 0x214a1b0cc010f5e 0x2dd21f3c86107f6 0xbc47e3445b88c2) (w 0x185c29e825c85e3 0x12ce00d82f11f8e 0xd741cb8f070d09 0xdbc28988388b2b)) (q (w 0x144476084b3108a 0x144c17844b385e2 0x1a165e58cba8cbf 0x3dec23084c50986) (w 0x3f1c30b8843106e 0xfec423468b8036 0x31ec3a686310d23 0x135c41f8f6f1d16)))) (q (q (q (w 0x185c12e85111d82 0x157400d82f11f8e 0x14343458c830cbe 0x3d44318465f85e2) (w 0x3dbc7458c7b0a26 0x144476084d71906 0x18c600d82f104ba 0x20fc31884c50d09)) (q (w 0x1f5c2308523108e 0x3c1c32f84411606 0x3f1c30b8843106e 0x12ce259801b05e2) (w 0xbc7a48cab0115 0x196433a8d3905ea 0x2d842cb82c50966 0x6c178861704ba))) (q (q (w 0x32ac0228bac8117 0x2c7c327859d0862 0x3dbc7458c7b0116 0x16541d388bb1906) (w 0x135c5e58f070112 0x196445985111d82 0x9742a484910966 0x6c30b80e305e2)) (q (w 0x6c30b84611976 0x32ac579900a808b 0x22ec294859505de 0x1d342d485b7157a) (w 0x276c581856b16c2 0x135c4598045140e 0x152407184b30cb2 0xbc430b825d0a7a))))) (q (q (q (q (w 0x3f1c178850d0036 0x22612382e0808b 0x22e30d8b5908ed 0x25ea170c6ed16cd) (w 0x39204ac097012a 0x3d2464181471d5e 0x11477f8fc685e3 0x1e8c37b40458036)) (q (w 0x22646d1889e8967 0xeba291c5df07f6 0x18d2294ce011396 0x4c7f54595808a) (w 0x2c1a007c00f0012 0x2b1a318cda312d2 0x11ac55546359cc6 0x58208dc11b061e))) (q (q (w 0x6a0b0cf0f0846 0x9146bf442384ee 0x2c8401f89a088d7 0x13e40c8819305e6) (w 0x6a01fc4f509e2 0x20400d419396c2 0x13c62868ff885e7 0x6a327c6691c15)) (q (w 0x21744d0460f8c1e 0x1e9c4d0465f90a2 0x6a342c4f90f62 0xf403f45eb8bd6) (w 0x1a2e30b8b02807b 0x2b522fcc5f90035 0x1d0429646998122 0xb3442b452d8b5e)))) (q (q (q (w 0x1a2c220469b8f16 0x198c19a44418036 0x1dcc35588cc8cc7 0x4e409e81410f2e) (w 0x327234ec8dd1116 0x1f52354c0070a22 0x1ab6187831104ee 0x279a358c0b31d55)) (q (w 0x2d5c71246c58a7a 0x10f425584888da7 0x10045fb44ab8a22 0x14f428883791b7a) (w 0x13ec78943798b9a 0x1e340a087808803 0x4e43d744fb8eee 0x1c5e4bb88608e1b))) (q (q (w 0x162391c5cd1a65 0x257462547298a1a 0x15ac2b687168e67 0x16bc5dd85988e2f) (w 0x14846db45998b8a 0x185c4548c6d0fd6 0x276c55a8f6e8e73 0xda21cbc617072e)) (q (w 0x4aa3a0cc611b7a 0x174c60d4743817a 0x1d4609a8dd68ba7 0x1d4e048850b00b1) (w 0x6a3aac0911e91 0xbc3a9817d82fa 0x1d543e58ea10eaa 0x116407947538122)))))) (q (q (q (q (q (w 0xbc2eb8e6881e7 0x1d56391801a88b3 0x5f23b5cea30035 0x398c00d47718a26) (w 0x1e563b880448eef 0x1e7636783f317f5 0xda079c45f01e5 0xb1416c8c831296)) (q (w 0x104431147a38b2a 0xfa62e48b3507d2 0x10460fc84e31f4d 0x36e4208820510c5) (w 0x16bc2d18bdf07d2 0x145a587711f8e 0xfa600d85c90f2a 0xdc3a88dd31725))) (q (q (w 0x142c2e487950a82 0x104600280070ea6 0x15066dc8273166d 0x3c2b18e310821) (w 0xf8c34f8f170a82 0x16543d185af07d2 0x1dc43a98fc71fd2 0x6c5a5850b0a22)) (q (w 0xf8e0058007000a 0xfa600380050ea5 0x1162208c2310edd 0x28b42f08411044e) (w 0x3bda22cc51f0e0a 0x15062b5856d0ba6 0x2c2c2ca8fcb08b2 0x12445db875107d2)))) (q (q (q (w 0x2c2a1f4c3f307c6 0x15062ca83e30a82 0x3f2c2a0849908b1 0x1d4c1f18b0b0b2a) (w 0x1d447608005000e 0xfa41ee83f30ba7 0x26bc2958f128c47 0x2c1f486231336)) (q (w 0x12441ee43e98036 0x1d442e98fcb08b2 0x2447a483e31616 0x25321eecbb70a82) (w 0x116616c849f1236 0x1f9a16bc2d7005d 0x2acc7bc8d2304e6 0x88a16bc2d70446))) (q (q (w 0x18f40178749122e 0xb5c64182d908b2 0x3bdc760802b0932 0x335c1c18a3907de) (w 0x2edc3a88fcb080e 0x6c2e78a5d07ba 0x3d242ca83e31616 0xb5e1f485410122)) (q (w 0xcd401782271cd1 0x18f43a486d1129a 0x1d447e58ec10932 0xb5c28585110f46) (w 0x2c2c2ca8f490a82 0x1dc42e783e30122 0xe0e287804085af 0xb5e16b87711f8d))))) (q (q (q (q (w 0x153c00d8b271fd1 0x2bd216bc2d70a92 0x9f45878eeb012e 0x3ca430f84b4812f) (w 0x7ac16181a90026 0x1dc47e3827f13c2 0x2edc14386768353 0x1dc402282d71592)) (q (w 0x7e40c781950b9e 0x6c3b8827f0352 0x6a63b882d71fd6 0x161a009c9410025) (w 0xb5c5db8fcb0a26 0x14f413ec7710b2a 0x3ca42db8012850f 0x173c7e382870b42))) (q (q (w 0x6a47f5827f13c2 0x4e00d82d70ee2 0x78424f80f71905 0x2d5c4df83a308de) (w 0x1cac218845f0362 0x177c3058ec10cf6 0xdac30e8be318b6 0x2d7c1f883ed07e6)) (q (w 0x16bc58582310a26 0x167c313802f0b52 0x16540088f290722 0x3f1c7f480911e92) (w 0xee42e7801b0ee2 0x10245af40f78026 0xb5c2c38fcb0cf6 0x4c7f485950022)))) (q (q (q (w 0x1dc400d80f70a7a 0x2a6c23a40138a26 0x182c11884310bba 0x3b4c2b58ec1005e) (w 0xe8c65c89ff06d6 0x6c47d987231426 0x2a429e8f2b001e 0x3fa40488f490026)) (q (w 0x16dc2d485cf0036 0x1dc47e385af1616 0x161c5db8fca801f 0x1dc42ca82d7001e) (w 0x3264572400f8a26 0x14f45ef83b91fd6 0x173c007893304fa 0x4c3b882d70036))) (q (q (w 0x4e0e08024801f 0x142475a84690a69 0x3de28686aa804b 0xb020d4c1b909d5) (w 0x38920e0c1bb0da6 0x163a13ec56503be 0x70a13fc3ab03c2 0xa1e01181d30b0e)) (q (w 0x38da16bc62d1299 0x3bcc2984391888e 0x144433b43ab8a66 0xfcc5a182088773) (w 0x1614609864a87bb 0x12a421e847e87c7 0x11fa1f4c51106be 0x53465443ed890a))))))) (q (q (q (q (q (q (w 0xfc62ea856887df 0x1912204c5111acd 0x10f62988add08ce 0x208c3c68e871199) (w 0x7cc2e8839088ff 0x7cc2e88d7c8723 0x14c45888ab4890b 0x12d678687d48953)) (q (w 0x11ca1eac3d50a65 0xac2275c36f0932 0x127c131450f85a6 0x142c0b783aa84c7) (w 0xbae17582be8757 0x328a285c3030089 0x6dc2c34541817e 0x2c545a84565836a))) (q (q (w 0x88c0eb8e930546 0x7ac0fa87cb0126 0x17540db885d1422 0x39f44e380910d46) (w 0xa43918b508127 0x6dc04889c70126 0x1a8c5a840938d46 0x15a604887f90122)) (q (w 0x76c3f38abf1a41 0x21741d1827313fe 0x15a404981b70122 0x3c72049c0910ff2) (w 0x24439442738b9a 0x2ac428480ae8ad3 0x26bc3c3878f0f0a 0x129c3c787850f0e)))) (q (q (q (w 0x161e2da8f70815f 0x2ac42c386711ee1 0xf6c040878f0f0a 0x2fcc06140af815e) (w 0x12b405787850f1e 0x1943c340af894e 0x2bc284848d0702 0x4243bc8c3b0ef6)) (q (w 0x23e4284813311f2 0x2e3c6598778815f 0x1424057874f02b6 0x1e1c2848040815f) (w 0x42c575874f00ca 0x320c61d877b015e 0x80457484ca815f 0x40c17840c38b5e))) (q (q (w 0x19a420b42018252 0x1c8c13b811b1b4e 0x6c5778e9d14fe 0x144c28886751ee2) (w 0x9c0938005026a 0xcac27d82f10052 0xcac09a84fb0402 0xbc4082801a8053)) (q (w 0xcac01484fb0f0a 0x4160808bf08053 0x13ec09a8b2905e1 0x32da014c0290656) (w 0x806206836906e6 0x320a13bcbff0035 0x2e3c3bc812f0216 0x1b6a1b9c135195a))))) (q (q (q (q (w 0x3494121823d13fa 0xd441a680a2847b 0x10bc3148ce88703 0x23440918cbb07b6) (w 0x1744537815d0146 0x28e3378c5f0222 0x602206c10b18bd 0x28c29f840d090a)) (q (w 0x7cc1868c8d0702 0x1b6c6bc8249047a 0x1b6c6f9824b0486 0x7cc47b40a38486) (w 0x8f405183390122 0x28c0f482ba8147 0x99a051c091047a 0x7b415d41818df2))) (q (q (w 0x185c706423d8122 0x90e0488973040a 0xcec19e82f715a9 0x3832124c1950122) (w 0x2443388eff1f2e 0x2f41d242bb831e 0x169217bc95d1342 0xbde08482f7069a)) (q (w 0x14d44c08aa90b49 0xc34336860505ee 0x1ab43ea82490416 0x53c4d2833d13a2) (w 0x6544d5850d02ba 0x255c4ae42f7847a 0x19b430e850106b2 0x27443ea820b061a)))) (q (q (q (w 0x5540a789a5067a 0xdc11e81951356 0x16921d2c2f70146 0x187430285010792) (w 0x82c15d866d0222 0x28c19c8ccd049e 0xc34188824905ee 0x44611e83a50486)) (q (w 0xe940888f0705fd 0x2440ca818f047a 0x2ffc2cb87388223 0x4444d58b611b8a) (w 0x90e00d823d8a4a 0x574124c0910945 0x2b5215dc2430146 0xaec0ae833b0d6e))) (q (q (w 0x2ea215dc2430122 0xcec56a8db9154e 0x24428682bb02e2 0x22a400d42bb8486) (w 0xcec56a82a30536 0x115a17bc2430122 0x226444f87871d32 0x11fa1d2c89b103a)) (q (w 0x338446388c90ada 0x253c28d440d919a 0x1e4c058882a882f 0x1d3c7d48790885f) (w 0x3ea43ac447f8f2e 0x11fc058882f1052 0x29b42914485885e 0x20a44738eb114d2)))))) (q (q (q (q (q (w 0x2c6c315836f08fe 0x1c0c5168919090a 0xe94104851f0e0a 0xbc2068159115a) (w 0x4d46e9809100c6 0x28c15d824305ee 0x11fe2dd8786874b 0xbc0ac874f00ca)) (q (w 0x121605182f7074a 0x6c48e8df70b65 0x1d64032881d0b92 0xbc4d584850162) (w 0x5640518063074a 0x2252242c2f70122 0x1be4239836f0b76 0x1e3416982b10d82))) (q (q (w 0x233467088c71046 0x90c6e983a5005e 0x28c04880630576 0x19445344a3890a) (w 0x11cc37d86c30562 0x227a253c1a306de 0x227a256c2d30b76 0x261c39f85bb0e5e)) (q (w 0x12b415886c11362 0xbc09a81a3094e 0xaec1218dd3074a 0x1214051809100c6) (w 0x12b617b81590946 0x12b447382d302c9 0x374c17b83a5026a 0x59625182bb0486)))) (q (q (q (w 0x12140ac84a708fd 0xe9401781650f22 0xaec1218dd305ee 0x28e051809100c6) (w 0x5961b783fd1635 0x1d640b285bb1039 0x128c051882902b2 0xbdc09a83a5090a)) (q (w 0x90c03182bb1ba6 0xe8c00d40a38122 0x73c0ed83a28487 0x2d4c29e90070672) (w 0x44400d891d0db6 0x275463840a38146 0x35a088c0a30222 0x3b1404e8975011e))) (q (q (w 0x26c4349408f8122 0x35e2a78fe6813b 0x282a15dc6110035 0x6540c78ccd020e) (w 0x6a083c5250122 0x2f6424342f78bf6 0x43476243a58be6 0x25ec00d410d95c2)) (q (w 0x96e12d8c8888ff 0x1622242c08116c9 0x361409844a39b8a 0x129e048850d2022) (w 0xc342df89650035 0x143419d82ef0536 0x12d458488e085df 0x2440eb82ff061a))))) (q (q (q (q (w 0x35aa256c0d905de 0x12d6048881d1bf6 0x11cc6b986511c39 0x10f43f5849118f2) (w 0x2d4c7b0858b143a 0x12d415786c10df2 0x18c56681310152 0xbfc16284a7005e)) (q (w 0x362404881d701b2 0xbbc25682690a1a 0xc2476242ef821e 0x3cd2177c4ad05de) (w 0xc267a28d730ca2 0x141a177c2ef0675 0x9d4639836506ce 0x10f6354801a86cb))) (q (q (w 0x382a1dbc24d076d 0x11140d483630bd2 0x3bac64d83a31ec2 0x19d40038d950372) (w 0x86a0d4c53d0a22 0x7d44a18e0b0bd2 0x202c0c6835f06c6 0x38640f8829f04f2)) (q (w 0x157c0d6853d0cea 0xada0dcc51104e6 0x17fc10b421b83d6 0xa7e29e86751c32) (w 0x10ac677857b163d 0x295a15bc53d0a22 0x97477f43a3839e 0xdc17d44458c2e)))) (q (q (q (w 0x82c2e08a4f072e 0x19d472a866f0cda 0x144411e854906a2 0x19d4541423d8a1a) (w 0x12b60148780894f 0x19d4122823f0335 0x13ee33a89a68337 0x14fe761824f1ae5)) (q (w 0x1b6c566808114ed 0x20608880910fce 0x157e43d80651d31 0x3d0a2bdc9fb0035) (w 0x335a2c3c24f00ca 0x63c2c387750102 0x93c0328195032e 0x204681853e849f))) (q (q (w 0x93c0cb818f032a 0x1e1a040c24f0aba 0x49603581250162 0x1d32127c53d0115) (w 0x9e400d453f8c26 0x161e30d801a84f3 0x6a2c4c61f0035 0x14f400d458f8c1a)) (q (w 0x16864ae801a8a7b 0x6a2d9c6050035 0x185c00d45c18c06 0x174e30e801a8b93) (w 0x6a221c4430035 0x186400d45e98c0e 0x17ee4e6801a8be7 0x6a2ffcb0f0035)))))))) (q (q (q (q (q (q (w 0x2b6c00d460396ca 0x181e5b4801a8c0b 0x6a305cee90035 0x248c00d460d97c6) (w 0x185e5cd801a8c23 0x6a30ccbdf0035 0x2d2400d461b9016 0x187e61b801a8c3b)) (q (w 0x6a311cc5b0035 0x11dc00d462799da 0x18a6643801a88ef 0x6a316cc7d0035) (w 0x393400d46459b7a 0x18be317801a8cd3 0x6a039c0730035 0x2f9400d469f9716))) (q (q (w 0x1aa6531801a8d47 0x6a355cbfd0035 0x1f4400d46ad9936 0x1c8e77f801a8da7) (w 0x6a394c9db0035 0x3bac00d472f9e56 0x1d366e2801a8e73 0x6a3a7cc4f0035)) (q (w 0x26cc00d47519b7e 0x12e025801a8ea7 0x6a3b8ce810035 0x188400d477994fe) (w 0x1dee58a801a8c43 0x6a260c4c10035 0x1b9c00d478f8f36 0x1e567f9801a8dcf)))) (q (q (q (w 0x6a245c48b0035 0x152c00d479b9e0e 0x1e8e809801a8a97 0x6a3d7cf610035) (w 0x2c7c00d45218a42 0x1ede7bf801a8f63 0x6a1c6c38d0035 0x281c00d40e381c6)) (q (w 0x10ae215801a8f7b 0x6a1e1c3c30035 0x2bd400d459d8b3a 0x97612e801a8fa3) (w 0x6a142c2850035 0x25400d42a7854e 0x14b6296801a812b 0x6a3eacc310035))) (q (q (w 0x7c400d408b8116 0x1a2e345801a83e3 0x6a140c2810035 0x100400d46358c6a) (w 0xde61bc801a8803 0x6a1cbc3970035 0x1d0400d46c58d8a 0x1cce399801a8e83)) (q (w 0x6a255c4ab0035 0x25c00d43e987d2 0x1f5e710801a812f 0x6a139c2730035) (w 0x121400d47e19866 0x128e251801a890b 0x6a2f3c5e70035 0x6a400d420f841e))))) (q (q (q (q (w 0x6e60dc801a8353 0x6a14fc29f0035 0x111400d42b7856e 0x8f611e801a888b) (w 0x1d7200dc24f0035 0xb3c2ca424f9f72 0x7fc4a4475d98f6 0x1fbe28685308fd3)) (q (w 0xd823fbc5110919 0xea401640ff81fe 0xb67c484cd08f2 0xee223ccf871199) (w 0xbcc29844cd8ba2 0x1ff6288815d095e 0x174400281f5103d 0x202e09a8dd8900f))) (q (q (w 0x372407cbb5015d 0x51c014409d813a 0x20ee690863f105b 0x280a421cb8f1845) (w 0x380c42a485b87f6 0x3d7242acb6f1916 0x3dc3ac485d86ba 0x221e0888830910b)) (q (w 0x26843cf813b1045 0x224640d88271796 0x1e7c44bc14f18f5 0x209c0a3813b102e) (w 0x32c0888c7a913b 0x4dc40b8759046a 0x208c27c879f0272 0x209c3be8891113a)))) (q (q (q (w 0x323c19d40cb9036 0x2043fa42359c8a 0x283462b89c3067a 0x4fc41187ab007e) (w 0x206c41382350eb2 0x208a01fc0cb026a 0x209c0a0813d110a 0xfc40b48859036)) (q (w 0x205a01fc0cb110a 0x208c4138149112e 0x224601f879f09f2 0x32a40af809b0f85) (w 0x26c5b78e028137 0x26e40d88271796 0x1d0c05e811302bd 0x209c40d8bcb0136))) (q (q (w 0x1d0e01087428137 0x1e402ac0551c05 0x23fc3a18c430256 0x206c5e5803b0136) (w 0x154094409b904e 0x31ea010c02100f2 0x206c09480bd1bde 0x44c093815e80ab)) (q (w 0xdc01088ff00aa 0x2f2c01d84f90136 0x22443ac88271036 0x4d4065803f0f3e) (w 0x3f8404f8c568043 0xce01980391886 0x4a40cd8ffb1c05 0x1b9462b403b813e)))))) (q (q (q (q (q (w 0x3fd201fc8270336 0x49c1f5803f1e02 0x215401b803b1886 0x3dc01081350066) (w 0x205a019c81b104e 0xcc3cf8885046a 0x182c2974033826a 0x209c3cf813b1046)) (q (w 0xcc3be80211036 0x356c7808dfa8077 0x2ca463d403f9c66 0x51c02ac8230a1a) (w 0x8409a803f102e 0xce01d80330efa 0x190415180eb0d31 0xee2f1866f023e))) (q (q (w 0xfe3be89a5191d 0x514411850d0075 0x1d640108135007e 0x19ba01dce330066) (w 0x143457385e3155e 0x208c0a2803e80f3 0x209c719803b00f2 0x1d6401081351036)) (q (w 0x52402a403b8066 0x1d6409a803b102e 0x12d43fa403b8066 0x323c62b8e851f02) (w 0x205c1d58a0d134a 0x4fc09e877d1046 0x1d6401d879f026e 0x206c41380210066)))) (q (q (q (w 0x178a010cd07026a 0x1532019c1691bfa 0xcc62984f7081e 0x268c56a403382d2) (w 0x13e428681690bc6 0xfe29e83908077 0x37c202ac5c704dd 0xd2c43b81bd0a1a)) (q (w 0x1f9c29b40798016 0x171c03c809b874a 0x1e602a85890a9e 0x16242a785c70135) (w 0x454245409b80aa 0x6f4280805b0396 0x2c1a583590f46 0x26c02dc7eb0b8e))) (q (q (w 0x19c42e980790a2a 0xaec2a7858900aa 0x1e65408ac080ab 0x26e432869d0f71) (w 0xd4402d8aef0f45 0x281443183a50a02 0x65c0c7819504a6 0x174c338850d0cea)) (q (w 0xbc202dc5bd0cda 0x9043f380371d3a 0xd84675851314e2 0x19d42868a0b00b6) (w 0x65c0c781950552 0x335a02dc1350b7a 0x27e7a48fcb0292 0x65412887e71d3a))))) (q (q (w 0x65c3838197031e 0x32e09a8a0b06c2 0x32c0cb82530e0d 0x17dc1d385348197) (w 0x4f44ce40eb8b1a 0x44e32f86850016 0x4562108ad7084e 0x1b5427a811306d1)) (w 0x32c08a80eb04a6 0x19c433685d31416 0x4d42de8197031e 0x5b80b6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1695927),(9,569517707998417786829486104726),(11,657604719695413264),(13,16711999669),(14,1349335297463611990350640413746811213680492578),(15,299615645461810701747874029590),(16,12214255649),(18,75263934278739563174346897),(20,1008889883777048600),(22,41210611678794579635670724826694336647),(23,1425454),(25,564568668182809484704477618333),(26,130568453148416927244681254),(27,123160269013145),(29,5132063716900431792546479594700957),(30,524949448326766574443886280849),(31,1135039062996377775),(32,1818831),(33,5111756551216299013700069774164103),(34,2039994),(37,1099002566376079540),(38,1080966727188471920),(41,1950157048700657686),(42,626471715477247435184732258486),(43,13577312604388730871887),(44,8265145753304180457519),(45,9335169526507382431777),(46,14362001441),(49,14362787926),(53,14966702233),(55,111225640025577860218232911),(57,1044962121505947848),(60,41209759644233675717642580287834816534),(64,927847637990088751),(68,1121528812326477993),(69,16711958709),(71,8301998709604911120536),(72,1581239),(73,127005874454574),(74,139104932290707),(75,124259176767671),(77,76473708675590536100249633),(78,93997229354213564211183636),(79,1008911882130685985),(80,76169447907693186674974767),(81,1139528366422450328),(82,54407565547911714012545164),(83,12550856883),(87,123709487775768),(92,74962256289212361784475745),(97,9335169526510336524440),(98,7932973744041330139274),(99,240186664709775268365698596889),(100,1121528812863496361),(102,8855405529915917942896),(107,134702188298408),(112,76473745668175471400386712),(113,1999043),(114,8265006138415116664865),(115,139104597450925),(116,1949921),(118,1085492319867273425),(119,11806758476516061282336),(121,7859263322892843270280),(123,9335079445720152088721),(125,1026926829926441120),(127,8265006121372351594529),(130,990879889489010827),(131,1139543209829310621),(134,1013416031513968778),(136,139102583791803),(139,299615645461932318730632953888),(140,102816619511962),(141,606657117069808158776946278552),(142,132504104444049),(146,8228175694060444901399),(167,125357279109277),(168,123709823721629),(176,616563056637872149712663191697),(177,72846193360510994301034649),(178,255044967790932804960025493521),(181,103367400792108542871592982),(182,279794095952418220234122723353),(186,12655308703909251137606),(187,594283158134581366046397309072),(190,14899699895),(191,873792345753075846),(192,15827743312240104103961),(193,124804368777350),(194,14966063194),(195,14905419600110310195234),(196,873791246241448070),(197,873793445264703622),(198,873797843311214726),(201,16980582636),(204,72846304045479586747023535),(205,8412719699296385360017),(210,8855446079355061403737),(211,8892357580805304344770),(212,69823694258445499334254727),(220,41210794242765746264448357921742774406),(222,71939609680754869359984774),(223,1035927981531660455),(224,614090803816416128957213229191),(225,1035927981128999046),(226,1026943322667974824),(228,93698650647388621143105574),(238,12987052816778052313120),(243,1342104577746755594),(248,74961924216285041326940328),(252,837765199746654346),(256,589328375404613873344196395153),(257,9298239982621621100591),(259,7627097208897392872371151748735037),(260,1080987069696835665),(262,129757540212911),(263,100617461899414),(265,1085494518756008105),(267,76171182144857988545478828),(268,72846562308905467203133620),(269,9298240001319963582637),(270,12282405043),(271,1139540460647653546),(277,122058341326881),(278,75264192533143952200892568),(283,11806208971389213605905),(286,5132066197616287559342931588841640),(289,15571148966),(292,74962256122552785749344400),(295,9150449851753615007760),(301,132504104665233),(302,134155587018973),(303,101167352160422),(304,616566985868110797346587410584),(305,12618117929805699014681),(306,299615645646426766220475121711),(307,12618009843414642122777),(310,11289920815357093109778),(312,13892845715),(313,1040449175492542598),(314,76170739364442975912558737),(315,16980582626),(316,12148170899),(317,1040455770481967273),(318,74962256325246109491863718),(319,136355549880457),(320,124259243876499),(321,2292130182306663800595177550299156),(322,6899906536317224304774),(323,8486502164842085818465),(327,6957173539756478022558477596229657),(328,8228175697365557436584),(329,96722847007572817363796000),(334,124259780894861),(335,623996742056125375061870297260),(336,534854175943384603354314457224),(338,1004415978682286248),(339,102816619356294),(346,96722588789153246367678496),(347,8892380109250076860603),(348,75264413966143624490377385),(349,15168323762),(350,100617193595030),(363,279803768576604373966018437152),(365,279794095989347741577211330592),(368,129661463581753731118129226),(369,12987052816778924843040),(370,1008928923890008217),(373,1121496924475826326),(374,102816686727334),(375,343044507260251580072509702285121351295001),(376,1008911882130751521),(377,14832820430),(379,134702322122872),(388,138552290705455),(389,98967590600829),(394,6899906535768877908119),(404,2515266397298923014271456770277404),(406,1085497817961980074),(409,1121499123834757255),(411,9150449853955188408377),(425,1271282688770091462077457424766480533688680471),(426,130304208887976),(432,1008911880117420065),(434,76170628602906043781185681),(438,3579060206902842753046),(440,23757471843),(441,999917324977053720),(442,11806699895636045004832),(443,1080969473349263407),(444,127008023060618),(446,68611004897670781668360230),(447,537330057645439991822052106380),(448,13087760559),(449,1761487),(451,1035945575865450695),(452,963883583378350214),(453,8855446047466539458593),(454,139104932872402),(455,596756016009306079611418329248),(456,1135039062660833455),(459,626472923923384140555722703032),(460,71939646596776410226499790),(463,123709488029841),(465,1085494517749325991),(466,9335137999664952393904),(471,12618036865563303231567),(472,8523395679932774531207),(473,299615645461932312132623532057),(475,1085490119501537425),(476,1949911),(477,113263389532298),(479,1504253408134668358),(480,13245271208861257801798),(481,1040454123294900362),(482,37480722217142522764345388),(483,923349534779777160),(485,130857051988138),(486,41210936217157393979016444960349552672),(487,999899733127487633),(490,596759038323855109586077221024),(492,36574175471427282517827601),(494,75264487699076176057335889),(497,9187564047073933918377),(499,8855365002463449587776),(500,1121522765482598606),(502,69521425955105635693109454),(503,999885439006548107),(504,1040455772025577647),(507,1044962122311000233),(508,1121528812863299737),(512,16980287645),(513,139104597319885),(514,999917328266371207),(516,118208238690451),(517,702645114417717281),(518,5030631862445970836595770831593519),(520,279805884528870633537433624608),(521,121510397894811),(523,106394327265865868990152736),(525,9335169526510873321641),(527,8892357580805304238225),(529,12550840499),(530,9187564028380759531673),(533,124259176767669),(534,41210936204777389418463816865629274256),(535,8855256894083166822423),(537,11437787536557365993494),(538,299615645461855742691950067744),(539,999901931882291286),(541,562165413741641321675455296180960576946210),(542,1035946125620854931),(544,9335174022963070927020),(545,14430134419),(546,139104932872415),(547,124257364730029),(548,1013431976714764369),(552,42041866001038708603197611320584765634),(553,164715609380834053906844411840907626881046),(555,36574175471421784959795225),(556,299615645498780756036223762457),(557,9187559539076595622088),(558,1135020365459718191),(562,132504238899374),(564,68917073721255861844885649),(565,7674633757517434527889),(571,136905574072502),(572,1117015860944019485),(573,9335174016365330169934),(574,74962293218737005958660296),(575,139104932741298),(576,71939646596776410427867342),(578,1139547610761846990),(579,1139540462124204226),(581,1026923531123097754),(585,9187564047072457400489),(587,138548129423407),(592,76473450448212147851133073),(593,1139547611030028465),(595,1004408832326492333),(596,5050884559977448767558421291729041),(597,118211795427478),(598,1008911879848075288),(601,12655011432248984223814),(605,4888650045273050160979254972973088),(607,36572404367797585294180384),(608,9187559539076864073941),(611,65288783422209257534333078),(614,1761455),(622,1135020362305347662),(624,122407429003680743806222365),(625,1085490118025142441),(626,138553498763357),(627,122408351372412926619615298),(628,8486502173640662188179),(629,103367622153040725921095702),(630,12987016787981905428497),(632,123709823844505),(633,1121528813870252205),(637,8523400165387843002538),(641,138553499295900),(642,68010010295533488610746401),(645,2039867),(647,11437526291493953937430),(652,871582330290318916059782643791),(656,9335174029561080193193),(657,911198830801286066893874798640),(658,139104932995265),(659,41210936217151951820151936521968410656),(660,279805582297415733729571758112),(662,9335137992515979329705),(667,139104396001450),(669,13892845718),(670,1892579),(671,16980516981),(672,1040432681274695833),(677,127243907094936548807204902),(678,68917073721255315042222240),(683,4612122915974116999197),(685,131953878524016),(686,13825949774),(687,8486430115494854254631),(689,8892357570907753275560),(690,8191178623677325320289),(692,122607827943471),(695,299615645461932311582196629529),(696,8781677102617205268619),(698,1657439569421598768),(700,614090803558058118689227686026),(701,15839584426),(704,9335056917276185206957),(707,16712114357),(708,16980549813),(709,1080992019110232232),(710,74962293209714411527602344),(711,16376414386),(714,1523832),(716,1139543212044296398),(718,136904768495797),(720,873801144060690566),(725,12550791337),(726,113812004118673),(729,16443531443),(732,1071969424813433002),(733,1974479),(735,15235530923),(736,16443531475),(737,1135039063399170220),(740,16980582645),(741,36574286124867380379582496),(745,16980549845),(749,2312442300355490579888528234397717),(753,8302034753247350628509),(754,31435871654542306642878486),(755,136903694655641),(756,16443400371),(757,12550856874),(758,8597218681173656813736),(761,16712114389),(764,115),(765,1121515066820493479),(766,1819518576525467666),(767,124258908332215),(768,12483272794),(769,139104932954332),(770,102816619479190),(771,136903292018869),(772,1135033562148757543),(774,139103389278421),(775,16376283314),(776,15571148998),(778,76472970796820939830354080),(779,12349530259),(780,15839584458),(781,134155586945236),(782,136903694672053),(783,9150666051479401988294),(784,15503802541),(785,15168381141),(786,999899733127471239),(787,1139547610090528951),(788,136904365793461),(789,8855473096552094556231),(790,12550619283),(791,1135043460707287218),(792,36574175493948582075613232),(793,1020120928945452853645913292880),(794,8486344548204064129174),(799,1008905284121591904),(801,131957033476281),(802,15503925449),(806,138550948839478),(807,76473598067202383941320908),(811,1616840100485316630),(817,309519165554777856006695551008),(818,37783396393906147640672288),(819,7627097172625338603273428251639856),(820,9298276030114566709431),(828,14351864145614343323654),(829,1035949974448889995),(830,14315123789751604543522),(831,2312442300355490579888528234397714),(832,11437823529620257202214),(833,15089733908562725388294),(835,279805884750272098667825020966),(836,34155991687204313848217632),(837,139104932790441),(838,3547439),(839,3285257),(840,8855274878243026100282),(842,3449113),(843,3547417),(844,1116998822540869784),(845,864774697379110967),(847,8486344548204064153774),(848,8265105217604838694970),(849,139103388999858),(850,123709823844560),(851,3186987),(852,139104932921528),(853,136903292051637),(854,1017928976990388370),(856,11437373171306787553299),(857,26599578134329822517215302),(859,139104395665589),(860,299615645461887267888804659225),(861,2892087),(862,3449143),(865,3547447),(866,15503417491),(867,80273610948675),(872,3547457),(873,139103389049013),(874,9335137992517187346592),(875,12550791334),(876,74962293209726508034818248),(877,1139513522142937256),(878,14942313105852063088706),(879,1008911879848984609),(880,75264524673638461812965552),(883,873801143792410758),(885,3481935),(886,3514703),(888,100957481194278136622710854),(889,96718677764131256539545629),(890,100616656593031),(892,3514711),(894,3383643),(895,1035908187906162790),(899,139104396017840),(900,122058072916121),(902,8264843959344669401113),(903,1080944184179867760),(906,71939646596776408078729384),(907,76472232800917614429528128),(908,702645114417979425),(911,1017936125158047882),(912,36573843362462369485094944),(913,16980582620),(914,1035941177348661382),(915,132506319446221),(916,139104932790456),(919,139103724560565),(920,626470506071762930094734590112),(921,7158178969947227635846),(923,39881383643388025501506792008601681967),(924,124259176693906),(925,116010826260627),(926,1116972981198831736),(928,1040456872812445890),(933,1004403334030155945),(934,16980582631),(935,15503802538),(936,136904701239465),(937,7896048737845358248074),(938,15503769766),(939,1071986468854571214),(942,102266795728953),(945,9187577545776241746090),(946,1445780281935847462),(949,12550856877),(951,34155991763778153507848224),(952,69823694294485291536556166),(955,102816686727303),(956,139104597229739),(957,16376455378),(967,124259243843731),(970,12550856843),(973,16980582573),(974,1445770385861312544),(977,13087752374),(981,9335079445721024839833),(983,136903359119539),(984,1026938374865649832),(987,1139547610090750164),(990,139104932921560),(991,614086269754220192650973413528),(993,819735405792378934),(995,108202698242195238399959087),(997,864771402066083904),(999,122408203798455938494070850),(1000,12550856858),(1001,927821796849270862),(1002,16980345013),(1003,12282282131),(1005,80273610948698),(1007,1008886590141939808),(1008,16980476085),(1009,14429659281),(1011,1026919682966642856),(1012,91277921235013572783104045),(1013,1026919683100868776),(1015,123709823844512),(1017,1135006073687965820),(1019,118761685827734),(1022,1121520016703471809),(1023,9335079445721628819601),(1024,12986944724889504055321),(1027,126456052441227),(1028,73752739939530917873901651),(1029,14429634593),(1030,6288141257870824840332470433357874),(1031,15101255704),(1032,9187505488733100589209),(1039,8781686107067345354886),(1046,1008889885924794401),(1053,67706930258886040453578785),(1057,554664240915659589030952181856),(1060,9187577559522553233577),(1069,34155733468823776722993184),(1070,1117015867454496920),(1079,11142342363015744405542),(1085,8486322008206566809616),(1091,7896075761092322623542),(1110,207),(1122,1139547610761855157),(1128,121509860958346),(1149,12322934001327489499206),(1153,136905372786883),(1154,3383655),(1155,2941249),(1156,9150621011627119288416),(1157,9150621011629736509529),(1158,69518842983037269615321177),(1159,3088695),(1160,9150666047626010296409),(1161,122059683897489),(1162,7084369463005371957271),(1164,3449209),(1167,138553498271835),(1168,299616552525258935523852427281),(1170,8412692696941886718105),(1171,3383599),(1172,34155991687204313848209440),(1173,1697910392007360544),(1176,1116998272919207993),(1178,8781668103664690380938),(1179,3088743),(1181,8855473062466563088465),(1182,9335065933273478963345),(1183,3481959),(1184,100617260703894),(1188,11142297321521979711530),(1190,11806425149669892284448),(1192,8855301932278463569979),(1194,113643491624268673533354039),(1195,122056529354887),(1199,15100723345),(1201,11437526296992653131814),(1203,999917328803635350),(1206,16175169731),(1207,16174669997),(1209,139104596893867),(1211,139104396050640),(1212,1121523864993988761),(1214,1139543212849643722),(1215,29319661219450040407744537),(1216,123709018415257),(1217,14429716633),(1218,963850593868234838),(1219,3514721),(1221,1445708812874547232),(1222,240188176272891670371462545434),(1224,9298275989428407902297),(1227,1134987379708313724),(1228,837755852756664378),(1230,107212048482320),(1231,76472970819346635487969433),(1232,9335079445721964413122),(1234,1139531664957218976),(1236,102266662387880),(1238,122058743955609),(1239,8412728724089973891266),(1240,3383607),(1243,19647073926779507122053142),(1244,2810167),(1245,16980418780),(1246,3449175),(1247,3383639),(1248,3088727),(1249,106114617548960),(1252,9150593984536427307062),(1255,9150593972441799458873),(1256,122058341351563),(1257,14315123807345938333762),(1258,9334921798841869369497),(1260,118211392774289),(1262,15973753047),(1265,12550815883),(1266,8486466157489234174016),(1268,102814740168794),(1269,1071959527463968934),(1270,122058341269643),(1271,122060220686486),(1272,129755929600175),(1273,9150666047630171045977),(1275,9150621010532305518689),(1276,14429716634),(1281,29319698112943136233275424),(1285,132504104575136),(1286,123708011618457),(1287,130853629173905),(1290,13208413754460270542886),(1292,1585388578895831128),(1295,74962293218737005958398120),(1299,7084391982655930638369),(1300,1085498366644265136),(1302,3481969),(1304,616564265157791339876579729574),(1305,1957934),(1309,118210050629785),(1310,9335065932723790733506),(1311,1035929631336022183),(1312,999917878962053270),(1314,1035927975893524519),(1315,12550750259),(1317,1085497266461343889),(1318,102816753819802),(1321,12987070831177367224352),(1322,1693488165703065656),(1323,1085494517749383337),(1324,455616342022563348727372857480),(1325,122058744225949),(1327,36573843362457421347078166),(1328,1116998270905163831),(1330,11806479192865622130720),(1331,9335137994166119268546),(1332,13872496542762075086873),(1333,13208332681418425950255),(1337,96718529974000387191210001),(1339,16980345005),(1341,130854434504879),(1342,139104597450972),(1346,130853629149353),(1347,102814740168732),(1349,1085497268072218825),(1350,118210050654365),(1352,67708074123674889355853998),(1354,9150422813660022513722),(1355,1080959577744744497),(1356,8855301948225745174700),(1358,138548666392600),(1359,1445717610041311280),(1360,864770298594459695),(1361,8301899612813741522991),(1362,3449191),(1364,1026942225639629000),(1368,8412728726839155589314),(1370,9187505493132019597506),(1371,1116998273120706712),(1373,13872496542762007986201),(1374,9187577558973267247304),(1377,71939425127747939240198282),(1378,999901931882307729),(1380,8486326530506415587462),(1387,8892357587952331268290),(1396,139104060383445),(1397,15100756113),(1399,12550815901),(1404,16040329366),(1407,12986944727638752886809),(1409,136905573990569),(1411,13208413754460270772294),(1413,16107651184),(1416,8302034753246612430993),(1417,75264524606063576010268817),(1421,29319698144468883111936022),(1425,134702725243050),(1426,122056059568273),(1428,122058341351581),(1432,932341339932147846),(1436,96718234826095207838384153),(1437,1121523865061089449),(1438,111225344855148633803726895),(1439,1544765462205054998),(1440,616567892894588977933727752392),(1441,1121520017039089872),(1445,1974494),(1447,2515308503280075497729613917339700),(1449,1892574),(1450,9187550532427432263849),(1457,76473561164708137047490754),(1463,122056327962763),(1464,102816619602077),(1465,7600716163088030679087),(1467,100949475338882491699814470),(1468,1585381974309797920),(1469,36574286156395326617550880),(1470,34155991687204313848086545),(1473,11806425149670160793647),(1474,1532043),(1475,124806851911818),(1476,9298122867041077305433),(1479,122060220399751),(1480,299615645461891771489036132384),(1481,4888650045273050160963861810184224),(1482,16175128798),(1493,7084346957107501006992),(1494,12618009843415447429145),(1495,7464553199813961816979552584138841),(1496,14899478551),(1497,122058072916103),(1499,1843407),(1503,1085490119702847633),(1506,1121530462131069129),(1508,118761685926041),(1510,1121502421430042769),(1512,11806353092076122865689),(1514,12550815917),(1525,118210050629767),(1526,4464548965583463874585),(1531,1071983720075436198),(1532,16980517084),(1539,123160135016604),(1540,91284893901607603404111910),(1544,1589806406348177440),(1548,12987052816778589241376),(1551,15973671119),(1552,34155991763780352531103776),(1554,284755528881373903497283764246),(1555,7158178969948368552070),(1557,11437373169657520111641),(1559,626472923923402159352547131552),(1565,15101255855),(1567,8855301930079440609313),(1568,121509793718447),(1571,4612122915974116933661),(1572,1116992773347090489),(1573,102816284008602),(1577,8412728729037172129949),(1578,122105197422654854925770786),(1580,139104060448981),(1582,132502896590993),(1583,12550791322),(1585,122056126701715),(1586,119311374639250),(1588,15101026461),(1589,100615448510550),(1591,8781668105864854454410),(1594,106114214731921),(1595,106115020095641),(1596,106114483224721),(1597,12483739702),(1599,36573843430029008950460454),(1600,36574175471422335722389542),(1601,12483493912),(1604,106115221553297),(1605,122056059527303),(1608,4827785482278861670450123736801302),(1611,14429905056),(1615,1661894790738673720),(1616,132502963740842),(1618,8781523973630522900614),(1621,864774697849143329),(1623,1121528813870317752),(1625,118210050654355),(1626,8781690629910171271334),(1627,130855844044998),(1629,1139544861177446556),(1633,11031603344631304355874),(1634,279794095952418218034696757270),(1635,9298122867039265316953),(1636,11677589521),(1637,8855473083357954695207),(1638,132504104665261),(1641,1008919575893114927),(1643,12483428368),(1644,8523395679932774949014),(1646,963870386017198219),(1647,873799495061913738),(1648,8486511180284925698087),(1651,84122774093914),(1655,132506319282349),(1658,1080977169931173935),(1659,16913121358),(1660,9298167937122211668057),(1661,16913399920),(1663,16913006656),(1664,16913268832),(1665,138552290271310),(1666,138550679658550),(1667,16912924726),(1668,138553900974171),(1669,16913317990),(1670,9150620988537844391975),(1672,891803995953234055),(1677,102815075868819),(1681,824256600088977543),(1682,12550799535),(1683,1085464278964977830),(1685,871584749913088801011032358944),(1687,864793943195304000),(1688,71939609680763667063554182),(1690,122060287959235),(1698,9335169526511208620205),(1699,1139541562776576173),(1701,139103388950701),(1704,85770296369245),(1705,1008891537675518010),(1706,15100747926),(1707,1117025214175510701),(1709,12953452689),(1713,1008908581582118970),(1714,139104396050608),(1716,279807093454708262015361998880),(1717,819734302320672815),(1719,14429716615),(1720,138548934877277),(1721,113259362074671),(1722,53199082463666751790989448),(1723,16174817425),(1731,279803768724178326555627741209),(1732,9298172445125053251740),(1733,1071959528067948713),(1734,1121502421899878560),(1736,1085470326346080422),(1739,8412728724089973784721),(1743,9335115457474271305909),(1744,12987016787981905813536),(1747,134705611301043),(1751,1121528814205984944),(1754,1612413468081176614),(1755,136902151110825),(1757,9187505488733570433170),(1760,614090803558139179633424572587),(1761,113262181089327),(1766,9150548930945954291766),(1768,1008889887535603799),(1769,1117015867252736089),(1770,7896134288640320413774),(1774,132505983885485),(1778,1818799),(1779,130853696299181),(1781,130857521504425),(1785,134702725243055),(1788,8855364996965891448886),(1792,12987016787981637378080),(1794,554662729721712285920464666768),(1795,1008925627905581208),(1797,1071986468854546636),(1799,927827294809350172),(1800,188030850195478),(1801,114912791191690),(1802,1974487),(1806,9298194954321929101383),(1809,7084252339176946802713),(1810,74962256325246109491724454),(1812,9298276032309361516649),(1813,74960559017599351705911430),(1815,8781713152855103619244),(1824,132503701938349),(1825,36573843403009611417452576),(1826,12953428113),(1827,132505044361386),(1831,9335137993064527020204),(1834,124806650757288),(1835,8412557571359201657000),(1836,1026919682631073959),(1837,9187451429043555442858),(1838,13872496542763753201720),(1842,68915671629080378624761991),(1843,18777373889419200718953653516160606242),(1848,136903225057464),(1853,968376736571383955),(1857,13208413754460270772262),(1859,4464580488031405129753),(1860,8375664084311025746090),(1861,1121521114201645228),(1864,824254950418882710),(1865,1026919682631098536),(1866,12953444525),(1867,927840490828922958),(1868,8486430115490425069607),(1870,12550750365),(1875,11806425149670160719904),(1876,26296534901072137126412313),(1884,106114617442449),(1886,279794095952431733781381193750),(1887,1116988926331912283),(1888,14362820694),(1889,98967590600794),(1891,87971266240647),(1892,15975425339125202829350),(1893,11806461196059701379097),(1898,39549238965625904539745814821479907473),(1900,1121530462734844057),(1902,10537345171),(1911,16175055023),(1915,15436562534),(1920,139102986379445),(1921,299615645461932311582263738393),(1926,136902151151776),(1931,139104395854000),(1935,130855441146029),(1939,16913031354),(1948,16913465464),(1951,1135043453593067613),(1952,80273610948733),(1954,16912613392),(1956,12886425664),(1957,1071959527396843665),(1961,188022327369750),(1962,130853696225326),(1964,108202661326189092844003375),(1967,119311374639259),(1971,12550815919),(1972,102816216883354),(1973,130856783569091),(1974,10201571352),(1975,75264635291046463315312792),(1976,16912678936),(1978,927847086018789423),(1980,1071957328373555345),(1984,869290946692645017),(1988,614085967522769794793001386134),(1990,76171182144840392332361862),(1997,1139547061072363632),(2000,792357796324418850233786949664),(2005,34155991763778151293124625),(2010,7674714824509750386828),(2013,299615645461891771488432029721),(2014,113810192146567),(2015,792356585258722879859044245536),(2016,136904768684089),(2019,2064570),(2021,15033909344),(2023,8855401009271242760281),(2024,10469466140),(2025,1117005966950203439),(2026,114363102445743),(2027,9334989363281035919438),(2028,206716307021912),(2037,102264380407942),(2038,1134987379708313691),(2039,1597626),(2040,873798944500670602),(2043,16912449595),(2047,1013431976714764481),(2053,14966014030),(2054,1080966725309087856),(2055,626466576952123673864243265696),(2061,6862891440529069260833),(2063,8265069192107898028065),(2064,864770299802632225),(2065,702645110793838625),(2066,968380584526274698),(2067,4827785482278861670450123669446678),(2070,14429692057),(2079,1121502421832769696),(2080,1080977166776877137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576210 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20cc3d08141107d 0x1e9c09c87848197 0x64c02d40eb90a2 0x16f40c9405b8b7a) (w 0x13c1898fca8227 0x69c70989870a3a 0xcd425d86cf07e6 0xc347a44115859e)) (q (w 0xca208ac5c5022a 0x8dc19a8659058e 0x155438e86d11f7e 0x227c0d385ef0ad6) (w 0x239c3b98d0d00ca 0x236c3f68865117e 0x15ec29c85b3022a 0x9043f3802f0a6e))) (q (q (w 0x25b478f822704a6 0xaa432d85c50e0e 0x7ec0cb818f032a 0x1004089810f00b6) (w 0x184c33884f909ae 0x41e08385bd0cda 0xd642c6852b0a01 0x121c2c6410f86ae)) (q (w 0x333417f816f180e 0x19c43368467021e 0x14942de818f032a 0x41c1548a0b04a2) (w 0x351c38b837c821f 0x44e42f81a30b8a 0x25b208ac98114c1 0x44c7a4411f8b7a)))) (q (q (q (w 0x3514017861310ca 0x47c56b89a11516 0x65c338866d08ce 0x44e08785bd0326) (w 0x343419a87650a6d 0x89c3f3856b11ce 0x17146ab89770976 0x16f40cb818f032a)) (q (w 0xbc309805b0226 0x2b5c4d08a8b1a8a 0x19c43368467023e 0xaa42de8193032e) (w 0x47c4d08ad7022a 0x119c0c9810f032e 0x16e2de86710cda 0x19b42338ddd0a01))) (q (q (w 0x16f4083867100b6 0x41e2d787e080b7 0x43e288804105e5 0x802089c39b1969) (w 0x2e3c3e541158b9e 0x47e288840916de 0x2162094c1470e19 0x4ae25681291c46)) (q (w 0x1d9c3d681370f15 0x57e2888372827f 0x5a628680370959 0xfec21d844d075d) (w 0xd7c039416f937e 0x72e35d82e2832f 0x24a0fdcdd51129 0x94c130405980b2))))) (q (q (q (q (w 0x1ec0b940939206 0x42c4d68cdc80f7 0x1334017420193da 0x8de0ff81e6846b) (w 0xd9c2a785490c35 0x238408789ba84a3 0x94612888b70ca2 0x3202129cc690a09)) (q (w 0x257a130c1a306de 0x270431e426f8152 0xd9e67c88f485ff 0x26da1b9c51313a1) (w 0x23a443387990346 0x18a101c2031062 0x2a41b5848308ea 0x94410c437d8862))) (q (q (w 0x9441b442198e4e 0xe6e128899e86d3 0x26ba1d5c2511249 0x94455843eb84a2) (w 0x103e1288ad68803 0x2ad2210c2511681 0x944004443b84a2 0x11361288b628013)) (q (w 0xe3a233c25114cd 0x944617438f84a2 0x120e128881088eb 0x1faa243c2510c3d) (w 0x9446cb44b584a2 0x69e12881a68977 0x2aa227bc2511b75 0x94472b452584a2)))) (q (q (q (w 0x14be1288e648a57 0x3a4a250c2510941 0x9440e2454984a2 0x11a61288468838b) (w 0x122a228c25108a1 0x94436c448b84a2 0x1636128900e8a9f 0x158a2dec25118a5)) (q (w 0x94420f456384a2 0x17de12887b0883f 0x15c2305c2510ffd 0x944398457184a2) (w 0x53e128814e8c3f 0x15320b1c25102c5 0x9443d5454d84a2 0x3de12880f68cbf))) (q (q (w 0x3962342c2510fcd 0x944220469d84a2 0x9d612882748883 0x18520b0c25102c1) (w 0x9441cb461584a2 0x1aee1288740872f 0x12a207dc25101f5 0x94415b44a984a2)) (q (w 0x66e128819a856f 0xca36cc2510e0d 0x94401d403384a2 0x45612881148077) (w 0xd8c1ae85bd071d 0x2c4287425186b2 0xe3e32c887086b3 0x2234287c65110e1)))))) (q (q (q (q (q (w 0x20d2372cf170b7b 0x89c36c47078ca6 0x1c5e16783350e1b 0x7141cc83a30485) (w 0x22b45ca842b056e 0xade29e8cef0b8e 0xadc1ccc51116a5 0xe3e1c78834856f)) (q (w 0x194c44642b7856e 0x15ac36b8977106a 0xe8e2a9819d07e6 0x1bac49f82b107c2) (w 0x384437d86f70d86 0x21f41a483450686 0xe8c2ac45c7856e 0x1bdc375893f07c2))) (q (q (w 0xe8e1a483450686 0x22242f380890ac5 0xd046aa88750932 0xd1c1d1846f0922) (w 0x364438345638686 0x58a329cd65111a 0x5243d288750a1a 0x213c3af8335027a)) (q (w 0x194c113824b049a 0x15642a9819d0ad6 0x1bbc37486d1154a 0x1e0c2b183f307c2) (w 0x21a42e380a90162 0xd141a1886d0b76 0xadc43e83490682 0x58e2888eee827b)))) (q (q (q (w 0x4f62e283b90279 0xab4134830d071d 0xd242ac871d0d86 0x4f43fd81a30686) (w 0x8522b1c2b710fa 0x22342b181e50e1a 0x1c7434688710ca2 0x4f43fd81a30ab2)) (q (w 0xadc43e83490686 0x213c117875e827b 0x89c2d783391496 0x1c7434689490b7a) (w 0xd241a181a30ab2 0x4f416282b710fa 0x171e241864a8ac7 0x194e0f98e470682))) (q (q (w 0x160c1b485f30c91 0x22243c184830ca6 0x92c42782cf059a 0x7cc2c1ce471a4a) (w 0xb141a085630ff6 0x171c3c14563827a 0x213c16782cd1112 0x17d42f7824b0b62)) (q (w 0x4f416285c50682 0x3b641fe88748b63 0x2c8c1f088890f06 0x395437682cf059a) (w 0x83438d884f0ebe 0x9041258247049a 0x15ac650832d0aa6 0xb141a483450686))))) (q (q (q (q (w 0x8360f982b710fa 0x156415581631c21 0xfcc1f086e9154a 0xd0c1d1820d0b62) (w 0x21f409e8349068a 0xfcc3724163856e 0x1bb44a483e1044e 0x156438e871b0d1a)) (q (w 0x21a40b187fb0346 0xd241a283430ac6 0x1e0a106c2b710fa 0x1ac4368e110162) (w 0x2ec4708424b8a22 0x9363f1815300d6 0x1e0c166825b109d 0xb14032875f049a))) (q (q (w 0x68c2ac871b0df2 0x21f41a183490ff6 0x16ec434425b856e 0x21a212dc13d04b6) (w 0x79412d81630b06 0x4f41628341041a 0xd0c535413d871e 0x291c4b141638692)) (q (w 0x1be41258676841b 0x92e3fd81630e36 0x92c43e874d0b79 0x1b0c0e489488497) (w 0x68c583871d0d1a 0x220411883490686 0x327c2ee41c9827a 0x90c33e856b052e)))) (q (q (q (w 0x1f3443c819d033e 0x90a12dc13d1102 0x1c42b5875f1daa 0x28b42ef85dd07e6) (w 0x8c4154820d0d7e 0x4d429e813d1102 0x72443e857b0b52 0x16a4353825b0ff6)) (q (w 0x7940fe857b03ce 0x220411883030002 0x72443e82cf027a 0x74426340018ff6) (w 0x36c12187150f06 0x18e431d856b0922 0x2a4134858f0c26 0x14f415482b1055a))) (q (q (w 0x79e35e8919026a 0x145c309844d10e9 0x18e431e85a9111a 0x15ac2ee86670bc2) (w 0x79c0ce824317ee 0x1abc49389190e56 0x14f409e88810682 0xabc06d8782841b)) (q (w 0x163c1be826901f2 0x18f430984910ef6 0x246435e89bd0c72 0x36e09a853d0552) (w 0xfcc038807f0ebd 0x76c06d872d0bc2 0x389413e856b04fe 0x8540ce87550486))))))) (q (q (q (q (q (q (w 0x22041188001041a 0x21f429e82cf027a 0x4d43fd88890392 0x15ac13f80da8003) (w 0x6743aa824304fa 0x419786cb03ce 0xb3c09e88810462 0x22240e4887d0a7a)) (q (w 0x15e446840018ff6 0x186404c867303ee 0x1dec2c7888d0af6 0x184c32e85a907e6) (w 0xd0431c85dd0bc2 0x14f4444813d1102 0x674340886e80e3 0x28b4038856b0486))) (q (q (w 0x1b3449389b11232 0x419a86c90d96 0x222416781c910fa 0x220442782310496) (w 0x1522000c7fb027a 0x17742d4857b03da 0x14f4314856b0afe 0x1e9409c8b3880e3)) (q (w 0x1d7c1268c690f06 0x1be447d806510ea 0x1c7438d86d10dda 0x173c43e886902c6) (w 0x213c1a283430b9a 0x409e88810ff6 0x182c51e85328003 0x21d41f9875f02e2)))) (q (q (q (w 0xd0c47d83e100ca 0x21f204cc341068a 0x1ba455281630b9a 0x4f444086750132) (w 0x2642e788688133 0x266287888d0222 0x26406dc3b90221 0xe3c00087fb0b7a)) (q (w 0x1ef42b688888003 0x17b439585e102ee 0x3f5448283f300ea 0x9c29d802b0ab2) (w 0x16ac40f8227033a 0x22340f98d250dae 0x21c432c88350ca2 0x21f415483490686))) (q (q (w 0x42eb813d1102 0x9bc708402b8a26 0x26661d800080eb 0x6740b1c6d70001) (w 0x23ec3748aa50ab2 0xd141a1809910ea 0x4f4440887d0692 0x2661c7802b10d2)) (q (w 0x21d41ff80750ebd 0x1bb437c88fb07c2 0x4f444083450686 0xae04c802b10d2) (w 0x15640ce8163071d 0xd0c1a4802b0e36 0x1a74712402b90fa 0x1d343698d4704f6))))) (q (q (q (q (w 0x14f42ea803f03e6 0x409e838f00eb 0x2a417540018056 0x126470887831112) (w 0x1ba435989bd0936 0xd141a188fb07f6 0x21b40008819068e 0x26623387bc8057)) (q (w 0x4f64bb8a1914f9 0x25020b1c6591069 0x367c72a89e3170e 0x20d4053876b012e) (w 0x20641a086590b5e 0x21c4328888d0002 0x20b406341719c2a 0xd141a1887507f6))) (q (q (w 0x440c8091109e 0x31e3c181711102 0x440c867502f9 0xbaa0e4c3b902ef) (w 0x29c07480c7017e 0x20640e4886d02ee 0x3c43440c78002 0x440c80c702ef)) (q (w 0x206406a82a6818f 0x12cc7a940d58002 0x22241a4834310fa 0x35404b853d10da) (w 0x220400088190152 0xee206ac0c702e2 0x1b1a0e4c6050ac2 0x6ec0e482810f2a)))) (q (q (q (w 0x440c80d50c0a 0xf8422488748377 0x31fc376849111f6 0x21f4583856d0e36) (w 0xd0c28882f30376 0x31c4448349068a 0xafc1628605033a 0x440c80a701aa)) (q (w 0x31e0b8888107b6 0x17ac43a850d0b7d 0x220406380970056 0x440c80a702e2) (w 0x58c000881902ee 0x44442c400190e2 0x17340de402b919e 0xd2c1c085ff018f))) (q (q (w 0x3561a8800b069e 0x1d5a0b1c50d16a5 0x12ec5a1417187d6 0x6ee179872282ef) (w 0x220dec4dd0e6d 0x14bc0bf41c98666 0x11720f3c1f703da 0x51c0b6420d801e)) (q (w 0x252411380a082db 0x1b5c2d581c28143 0x79c06682c08387 0xda2125ce7b03ee) (w 0x9362da85970c1a 0x122412dc44302fd 0xd741d580c5080a 0x14442df8280818b)))))) (q (q (q (q (q (w 0x9bc068817e84df 0x5ca13dc88303ee 0x17c0e7833906fe 0x4c45f58a3f037e) (w 0xd7c0f981ed005a 0x13dc20080c506f2 0xdec13d848f091a 0x144444181f702fe)) (q (w 0x1ea016c35d04de 0x2a64577813100be 0xb4048824b014e 0x259c24684010752) (w 0x9bc0bf837b04f6 0x7dc288835d018a 0xb644181ed03e6 0x33ec12682f30ce1))) (q (q (w 0xb61c18883005a 0x27a430b81e70629 0x72417482ed057e 0x21cc0c78191014e) (w 0x36d415d405f808a 0x14a43808431120a 0x14341b788b31c02 0x67428888a32016)) (q (w 0x7440ea864b0922 0x1a6c261803680f7 0xbc19c885705b6 0x1ec1348da70722) (w 0x67402285d91172 0x191c32586a9039e 0x74402f882103aa 0x58c3228a9080f7)))) (q (q (q (w 0x191c2f9807b007e 0x7540e886a90c96 0xfe02285d90a22 0x35ca03dc57f0485) (w 0x26dc67f82550a26 0xea405881e3044e 0xdc5488a450f16 0x31641088a3005e)) (q (w 0x7cc1c885b30619 0x17cc2ec8511018a 0x17c35486470a1a 0x31601f807b008a) (w 0x33120b9c6751b15 0xbc0dfc821148a 0x20843c580b102e6 0xbd417482f910ae))) (q (q (w 0x724062864a8393 0x228c022803f00f6 0x19d44f540c58a22 0x215c644876683c7) (w 0x2c424d81bf1f56 0x228c45980370f16 0x143401788210a22 0x3142b581db03c6)) (q (w 0xfc03d81c900be 0xfe28888a3008a 0x89c4c38b790be9 0x2c415889b70d82) (w 0x19d44108a450d36 0x17e3c5849b10ae 0x2304370869f0c01 0x228c02f82e90d52))))) (q (q (q (q (w 0x22ec24985850a22 0x200c4398675007e 0x12041f28a5680bf 0x14f430881cf16aa) (w 0x161428886750486 0x22cc01b805e818b 0xfc45d80c50a1a 0xc8419285da80bf)) (q (w 0x37415788c1063a 0x1a5c361809917a2 0x2c428f870b0da2 0x10943c5869b0936) (w 0xfcc28683d11166 0x1d2c04485f11042 0x161442b805f048e 0x19d401f88bb0926))) (q (q (w 0x22d443987d9038e 0x107a01fc5111146 0x32ac81083f9097a 0x22cc43986750926) (w 0xf4c214405f8a1a 0x144c122803900ee 0xbe47c08e712042 0x17c28688b3026a)) (q (w 0x226655818480bf 0x1434459846b2041 0x4d481f808900be 0x5140c2405f807e) (w 0xbd419f82550ece 0x17c035878b0112 0xcea01fc03f026a 0xf202fc13505ea)))) (q (q (q (w 0x2a441d081351c0e 0x17c28686df0a22 0x20140a387f8807b 0x2a441ab803c8133) (w 0x247a01ec50d0a22 0x19bc43340c58cde 0x118c06281470ca2 0x12b401f803d08c2)) (q (w 0x219a01ec05f0a1a 0x31632888cf028e 0x63c0c8803d0882 0x17c28684ad007e) (w 0x219c0f2816c807b 0x33ec30485a3119e 0x337c01086750ca2 0x4141ab81130776))) (q (q (w 0x17cc27f85c31522 0x192c32386a91c0e 0x73c0eb81db04b2 0x12b42898099007a) (w 0x19d4286812b0dbe 0x144409a803f031e 0x17cc264403d80be 0x74403f86471ce2)) (q (w 0x9146f5822303a6 0x4d428886750dbe 0x26601e805f0a1a 0x1b7c1228deb0571) (w 0x17c01e80990a1a 0x1434172403d8cea 0x63c2fd864b03b6 0x1e8a02fc03d05f2)))))))) (q (q (q (q (q (q (q (w 0x1dc1e9848314f6 0x19d401c8f7900fe 0x17c2618135006e 0x5243b04077807a) (w 0x329204cc87710a2 0x2a1476e81ab03ea 0x264082c6750446 0xdc81f807706c2)) (q (w 0xf402f84c3026a 0x44e05f82bc80ef 0x201c1c38d110311 0x26476e81130ea2) (w 0x73c12281d906c2 0xdc81f851300ee 0xf402f84c50986 0x35d201ec511026a))) (q (q (w 0x63c01c8153020a 0x1de2d5804480bf 0x159a04cc50d006e 0x19d417481b11462) (w 0xd6c26441058afe 0x95c0648a290926 0x194422e40c98cea 0xfc6db82550a26)) (q (w 0x44c25183388227 0x26428680c905ea 0x1dc01740c98a22 0x188c3db40778192) (w 0x118439140c98a22 0x3d647eb41138d16 0xac435f8513127e 0x238c665882b085e)))) (q (q (q (w 0x10c4134847e82db 0x26fc4d88471055e 0x1e447ac8124830b 0x18c0c280b10a26) (w 0x49648282110a22 0x208c59e85131039 0x1b243668a2d024a 0x4960c985a9129a)) (q (w 0x1c0428983e70a3d 0x216448a8817030a 0x18c29c816d024a 0x5cc02241258a22) (w 0xb141748125005e 0x13241d083a70d52 0x119c35d85210226 0x124470380e30192))) (q (q (w 0xf4288868b0b92 0x44e03b850d0132 0x3dc441880b10405 0x1140b9802f0ca2) (w 0x44c031803d007e 0x190407186bb00ee 0x144404c850d1c0e 0x18246158830824b)) (q (w 0xbc0b6c6511ee2 0x4942f885971a4e 0xfc33a84770d76 0x18c04c850d1c0e) (w 0x77c16281130a22 0x190407181d703a2 0x399c47741259362 0x3744248393052a))))) (q (q (q (q (w 0x136c26c83f301be 0x147c0588bd1066a 0x233c3cc88670a36 0x194400087f111be) (w 0x143404c803d007e 0x1dc089851100c6 0x294c4184173858a 0x1a4c38081731046)) (q (w 0xfc32081250d92 0x14342488113007a 0x5ce328803e824b 0x223c2888e070d75) (w 0x264286811302e6 0xfec5898cfa830b 0x38740b2897f1e8a 0x61447485131142))) (q (q (w 0x223c3cc88670162 0x4946828173119e 0xf401f851100c6 0x44c03b850d0132) (w 0x134c42d41258922 0x33243ba41738a52 0x5cc4778b1309c6 0xfc28988a11c3a)) (q (w 0x4941748491007a 0x23a4447850d119e 0xf608985111162 0x61605389e30ea5) (w 0x144401e85130209 0xf601f8651024a 0x41630b85110309 0xba42fd82ed0089)))) (q (q (q (w 0x3872092c03d031e 0x69c0e8897f00f6 0x16141f1864b07e6 0x223c58185f30cea) (w 0x387429e8b5480f7 0x1ec47783fb12fe 0x219c41885131142 0x18c33a88cf0f32)) (q (w 0x44c01e81250a22 0xf604c850d00ee 0xabc21c81790cfd 0x1de05882cd175a) (w 0xf601f86510079 0x1ee0a48c1109d9 0x426d84d9169d 0x2d4c5a582028133))) (q (q (w 0x51c19582a901b2 0x99a089c8b10162 0x36470e816d1372 0x382a092c2a91182) (w 0x33bc10c89970086 0x9a475e88ef170a 0x22c40588fc70e72 0x1b1431640438a7a)) (q (w 0x49429e842b0086 0x22c47e386750a26 0x10e08982cd028e 0x99c5a980411c39) (w 0x4ec28d8701137e 0x3f1c52d8d710f76 0x23d4219862e8227 0x7b41e58368830b)))))) (q (q (q (q (q (w 0x1c5415285f30afa 0x14f433a803d08ee 0x1b041b58180831f 0x63c47a8185204e) (w 0x17e4447853d0856 0x84405882a91f8e 0x219c08985130cea 0x3644588b890086)) (q (w 0x14e44f1871e8303 0xacc7ac81e504d2 0x1a34361893f0142 0x99c16286fb0dee) (w 0x23a470e8609024a 0x44c28988a10302 0x3645c4804310ce 0x22c405882a91f8e))) (q (q (w 0x38740ba82668087 0x22c4021802f0a26 0x233a050c8e91f8e 0x14f405081138a1a) (w 0x17da050c5110a72 0x144421584470b56 0x204c0218112824b 0x3f1c28880a1024a)) (q (w 0x28658884008087 0x233c4338f451ffe 0x1eec09d8139026e 0x8ac7e34113911e) (w 0x606179811302eb 0x5b41348f67005d 0x2c437d86c3055e 0x6044588e1d04c6)))) (q (q (q (w 0xaa44608fc70086 0x36647a82d301b2 0x140c43383651e89 0x1eec0898139026e) (w 0x44e09a818102ea 0x2d2c3f982ef1b19 0x9d472280d91e1a 0x296c3dd81371e8a)) (q (w 0x3f1c0218113026a 0x16b406c416d82c6 0x50c3dd8f4502c2 0x58c0b688670272) (w 0x10c7e38135111e 0x1eec52d886681b3 0x364467813b028e 0x163a06cc0431f8e))) (q (q (w 0x67429e824314aa 0x246415782b104d2 0x1aec66c416d8d7a 0x5d628889ef06d2) (w 0x27bc24483b104b5 0x190c07841818a22 0x12d409a83f703c2 0x2c2c6e0885b1c5e)) (q (w 0x9e4046836b00aa 0x123c3bd8fcb0aba 0x110c140878f0576 0x12441d6835d0a22) (w 0xf2c028818110ba 0x18641da84850b9a 0x18340ba81630b6a 0x2fe424340558a7a))))) (q (q (q (q (w 0x121402a817f070a 0x186402883b50792 0x5d41ae85b50796 0x14f428889ef0c1a) (w 0x2e5424340518b9a 0x3f1c0f685490c52 0x6cc002837900a2 0xec435d83cb0eaa)) (q (w 0xe142e6853d13de 0x19c33c40518a22 0x1da02ac00100d2 0x1c2c38086c3137e) (w 0x6942178c250a36 0x23243c988d300c6 0x61c19484e11056 0x17dc21781c706da))) (q (q (w 0x17343698d47012e 0x211c32888ef0a7a 0x22ac3f288d30cb2 0x4464832b187e) (w 0x1d34530807880ef 0xcac3e8882b085e 0x1ed40818aef04d2 0x8a419188ef108e)) (q (w 0x1e645583250632 0x20ac217809d055d 0x1ed442381030fa2 0xc7c18b828b052a) (w 0x3f3c03c807705aa 0x1de3c988ab0a2a 0x12942b78fab0fe9 0x14942dc40798ada)))) (q (q (q (w 0x1ca44b98397074e 0x19d42e487230d52 0x183c2098f00811b 0x2762c4821d057e) (w 0x2632078c59917f1 0x3f4081814909ca 0x8247a283ad10ce 0x8fc78f85810916)) (q (w 0x143428986750482 0x3a2472d41498ca2 0x34940f981490bee 0x526288803d024a) (w 0x49c0118e8901f1 0x70c36b85810246 0x3afc0928d2518be 0x52407cc8f50f2e))) (q (q (w 0x144c24885950ca2 0x1444031849b0932 0x3e20a4c5510bf2 0x3e632885950a26) (w 0xeec2d9835d1579 0x39541208f1f061a 0x4944038d2503e6 0x165407c803d0d56)) (q (w 0x52421885130cea 0x126c24c84910aa2 0x3e62fc851100c6 0x65a0a4c65105ed) (w 0x5242c7861b0372 0x6a469881ad03e2 0x144c33a853d024a 0x144403184991116))))))) (q (q (q (q (q (q (w 0x1444031849911ce 0x86c0e2414981f2 0x1d3429e801b0332 0x34220bac03d0a26) (w 0x714148820b0326 0xf40ba87910bce 0x126c2fc80f90292 0x144403185130922)) (q (w 0x82c0c9891e81f3 0x144c01e81c50522 0x202432b41498a1a 0x15ac058829b0aa6) (w 0x8b43c685390c92 0x208c2f3808b0b0e 0xf428880630a1a 0x5d4463836f0292))) (q (q (w 0x52628880630a1a 0x382c38883bd0f9d 0x433a853906e2 0x66c3518d008303) (w 0x186c03e803901ae 0x382c1b1829d078e 0x1434289859f0eae 0x19d450781530a22)) (q (w 0x3104335836680fb 0x18e47e586510c26 0x242458389050e7e 0x27ca06bc8c7119a) (w 0x143428880d7076e 0xeec4f88fca830b 0x201c463836f030a 0x144c0c0807d0a7a)))) (q (q (q (w 0x374c46680631186 0x27ca03ec5110a1a 0x31741b782270c62 0x14f42cb88c70442) (w 0x233428886750a72 0x3f2a0c0c5a90a1a 0x1f40c08185824a 0x1f628880630a1a)) (q (w 0x3f2a0c0c50d0309 0x27ca0c2c50d03e6 0xeec1ae80d708fa 0x143428886751c26) (w 0x6142d140d78a26 0x231c1b7867501ae 0x8ec31840d78a1a 0x19441b385af13e6))) (q (q (w 0x231c1b780d70b52 0x60429c853d100e 0x23344e7807d0ed2 0x3e442c84910292) (w 0x17e428880630a1a 0x8b40b5803c80fb 0x1794360856b0df2 0x231c670836f0562)) (q (w 0x1e340588859059a 0x1444031850d1046 0x1c6038859481af 0x15dc46486bf145a) (w 0x15dc03888c881f3 0x1654577812880e3 0xb3439a86d1129a 0x3e4157826900e2))))) (q (q (q (q (w 0x8b42bb88c90462 0x2c406b85f9007a 0x208c42c878d059a 0x18c6e8802f0922) (w 0x143403e806b1ba6 0x1c8c7b840718a22 0x8c41fd8c2109ae 0x16bc462823c81af)) (q (w 0x16547b885c904ee 0x15ac06b8fcf0b0a 0x14346e98dd10922 0x35e28880630936) (w 0x35c11686550079 0x1c424d81690f02 0x1f4017806b1ba6 0x1444031850d0922))) (q (q (w 0x11ec2898d0280e3 0x1264289889f0a26 0x144c2488071112a 0x1c628880630a1a) (w 0x23042c58fc10cc5 0x40841dd819306ba 0x89c11f8f1f0416 0x25bc6f388bb2082)) (q (w 0x144c33a8175100e 0xfc28688b310ae 0x17e42f3803f1d86 0x126c45f878b006e) (w 0x18c03888b30932 0xfe248850d0a22 0xba459d81d505d9 0x1f6295830c80e3)))) (q (q (q (w 0xcd40778c55005d 0x3343ca8b0a81af 0xb43b5807c819b 0x1343028ac9035e) (w 0x2c2c0668399014e 0x1f6016830c809b 0xc42066c3850ea9 0x2322077c02d201a)) (q (w 0x2e3c0ad8911082e 0x144425f8a971916 0x3e6476804d1056 0xe2c28284b109e1) (w 0x2034360898701f2 0xbc665802d1d3a 0xb6476804d099a 0x174c0aa815d1f11))) (q (q (w 0x218433786150bd2 0x220c8128723005a 0x9a41798cfb0a22 0x141c1807d0846) (w 0x9c066402d81de 0x9e077802d00a2 0x7dc3a7804f0621 0x13e8068b0a805b)) (q (w 0x13a028c00718c6 0x6dc3eb407d800e 0x1c3998b0a819b 0x1ac03e800d002a) (w 0x68c1ac400780a2 0x153427a8532801b 0x9c05140518a1a 0x2c2a03eccfb1616)))))) (q (q (q (q (q (w 0x400e4027804e 0xe0008002803b 0x1b72051c0010d05 0x44e940ef8002) (w 0x526000867881f3 0xf120b4c00109cd 0x4229416b8002 0x61600083528303)) (q (w 0x18b2000c00102dd 0x143449e416f8212 0x646288842a830f 0x1b5202cc09100b1) (w 0x143423a41978a1a 0x696286861e8333 0x802019c5090065 0x17e40ba41a78122))) (q (q (w 0x6ae288877082eb 0x1de20d8c0911c55 0x52407c41b38a22 0xb7c39d8c648293) (w 0x8320dcc61d0c0e 0x24455b806b1916 0x4244cb81b5005e 0x181405389e30fa2)) (q (w 0x13541ef8558836b 0x1c0445086fd120a 0x183c28d8431001e 0x1fcc16e82a31322) (w 0x40c46084e5036a 0x14e4053853d11d2 0x18140e8819d0cd2 0x145442687d101fa)))) (q (q (q (w 0x233c286817c801f 0x19a44f18b87001e 0xafa007c84d014e 0x3f60538777054e) (w 0xb7c1748bd50fe5 0x29c18180fd001e 0x1e646aa88ce81fb 0x265c09c8141019e)) (q (w 0x40c08581090f76 0x24443380fd0fa2 0x3e0425387f281fb 0x5540988c7700d6) (w 0x22c45c4816480d7 0x67645887990162 0x309c0d38675103d 0x1ac01780bd132e))) (q (q (w 0x20c40ce80651a36 0x1ae474888f0122 0x1c0426989bf075d 0xfc460851f1406) (w 0x255c0858996834f 0x1ac0d38d1b025e 0x23a40ce82a91162 0x1ac7fb884c80d7)) (q (w 0x22c41b7855107fa 0xaa40d38de480d7 0x554032802f06de 0x22c40ce806b07fa) (w 0x1ac07e883080d7 0x3f47e3406b9f8e 0x2bbc07d8310833b 0x7cc06340fb8206))))) (q (q (q (q (w 0x69e3d1817e818f 0x1244159890f0c6d 0x6d64f78d350152 0x69c1f8862103f1) (w 0x5fc1a6834b0306 0x31a0dfc285034f 0x69c0bf834b0306 0xe040bf40c7837e)) (q (w 0x1f2c764871c834f 0x43c4c281110f8e 0x1f4c38786710ada 0x68c0208b4b0b26) (w 0xe3444581a7005e 0x1f0c1348f41111e 0xd3c0c182850576 0x19d406386ff02fe))) (q (q (w 0x69e6ad88508083 0x3a4020c0411fd5 0x222c037870e81d3 0x1944447838d12fa) (w 0xd3c0c189270e56 0x21bc0d3406f869a 0xd340c1897d0e1e 0x1bc4a482271fda)) (q (w 0x3a43ef87db16e6 0x7941ed859f0b52 0x24d414287c30346 0x60c0bf834d0082) (w 0x1be01780c70dfe 0x1bc43580411ed5 0x1bc435851302fe 0xe047f5404182fe)))) (q (q (q (w 0x31e0bf804100df 0x3a63c9862b04c5 0x86a0d3c015018d 0x1f5434c41bf9a96) (w 0x71e07d87ac8387 0x14440898fc70ca2 0x70a089c13b026a 0xe0c089813505e6)) (q (w 0x2a1c4cc87a08227 0x14446b7850b025e 0x57c089813b026a 0x57e057878c8227) (w 0x70e20485111085 0x14441818d53025d 0x44c7e541c99ade 0x73e08981350392))) (q (q (w 0x14443058a3d0141 0x4342048fea83a3 0x74e09a8d6f039e 0x32cc10880410619) (w 0xa6c25a40419ade 0x1046ad833b04aa 0x10609a81d31c8a 0x2bac0e8810b1f8d)) (q (w 0x1060e780410022 0x19643ad81370f41 0x44c0af8101027e 0x4d4288812f0082) (w 0x40408681ce8203 0xd441a786ac8203 0x4fe09a84090122 0x12bc20082510491))))))))) (q (q (q (q (q (q (q (q (w 0x178a0e8c2110a22 0x4fc01981d105e6 0x73c09a85110202 0x14444e840338082) (w 0x4dc5434101826a 0x27e409880d1002e 0x40409a8cb30a22 0xcc020811302be)) (q (w 0x14f438a4033846a 0x28429840418b9a 0x260c01940a18a22 0x3444054033826a) (w 0x335c0a18f4881a3 0x8940eb86848227 0x50c40741378446 0xbf200bc7cb002e))) (q (q (w 0x3d401c8c97031a 0x2f2422f80f3087e 0x9406880330976 0x14442588a41026a) (w 0x144425885350182 0x2ec21e4025826a 0x100406987a28073 0x14cc298841d08d2)) (q (w 0x3ac2c640bb8a22 0x2ec27a82f309f2 0x4d40578fc70226 0x2ee01982f10066) (w 0x3ce28889130229 0x3fac1f78fd10195 0x50404f80f30072 0xe644f78f491f96)))) (q (q (q (w 0x34401985110956 0x13c201cc0bb0182 0x3f1c520839b05e6 0x144406080390962) (w 0x40401cc0bb026a 0xe465980168177 0x5e0688033026a 0x32cc3e5802504a5)) (q (w 0xe40688033026a 0x4b200bc0bb002e 0x4ac06081c9144e 0x34401981350a22) (w 0x47a012c0170072 0x12b436f81c3028e 0xe400b80251476 0x2a3200bc1350066))) (q (q (w 0x2dbc7f54025829a 0x5342888d6f0812 0x16d43014025804a 0xfcc4c388008067) (w 0x230462388b28073 0x374a05dc7ad10ae 0x1e345c485110b92 0x1146e940cb8a22)) (q (w 0xd542f540d18a22 0x104c35540f385be 0x19b4079823d149a 0x34407ac25d0a22) (w 0x12443248b030cde 0x374c3c68b890196 0x3d2065cf6d0a22 0x40639187290b92))))) (q (q (q (q (w 0x14440318ec100e2 0x228c2488dd3198e 0x1c6065849b0a22 0xf40688101123d) (w 0x17e46e984911166 0x1d8a038c51100e2 0x20c2065c1f31be6 0x44e32880d18086)) (q (w 0x2e4a038c50d00e1 0xe4367411587e6 0x19d42d787171726 0x47e04e83008073) (w 0x1f444a0809d0d39 0x278c3b58c6b0c0a 0x228c05386511162 0x15ea04ec5111d82))) (q (q (w 0x6ac34e85b703de 0x14288872f04e6 0x24416c8f48800b 0x3347f5413f8b2a) (w 0x3fc416b81c1005e 0x1407883c31616 0x144c2ae86750a7a 0x742688a02800b)) (q (w 0x2e4c29c801d87e6 0x3c0c58585af01e2 0x20dc0028ef706de 0x19642ae87c51082) (w 0x4fc7a485130cea 0x1c42ca809d0122 0x4fe0c28b1a819b 0x2c2c2d78b9307e6)))) (q (q (q (w 0x1477b836f1e06 0x224c42b883d05b2 0x19d406687d910e6 0x144c2ca809d0122) (w 0x167e380710bf2 0x4143e88941023d 0x41204ec9e3170e 0x24404e40cd858a)) (q (w 0x2762888097014e 0x1eb408fc1030fa1 0x33fc07e86510aae 0x1c400280cd013a) (w 0x19842e540058122 0x33616c866517da 0x41404e8651001d 0x144598fcb0606))) (q (q (w 0x3e04882f0800b 0x25c7a58b711ca9 0x15a40178f79001e 0x4ac36f85110cea) (w 0xd7c30d40fd8122 0x144c288853d00e6 0x47c0078004820b 0x1604880050256)) (q (w 0x3242007c56d1615 0xdac77b81418a7a 0x2c433a826709d6 0xfd4077415f85a6) (w 0x29a422a826b0bfa 0xabc400851b1fb2 0x1b0c380873f01ba 0x1bec4df828f0d2e)))))) (q (q (q (q (q (w 0x144c2ae836d02be 0x31ec32d80b105a6 0x17e403885951f8e 0x3be288800500c6) (w 0x5020c2c53d01e1 0xe4c04c41418cea 0x294c7ec8abb0532 0x1cfc06e80df0a36)) (q (w 0x1bec4df86970e02 0x26605882671636 0x3c401782d711d9 0x128206ec89f024a) (w 0xfcc4768f9b0fc2 0x5944bf81730ee6 0x37429e88e706de 0x227c32880b111ea))) (q (q (w 0x144403188bf105e 0xbc16b882a81bb 0x49640e812501e2 0x20ac2d7801d1725) (w 0x14f4414836f1e06 0x207441881250a72 0x33433a87c1104a 0xba00ec51100c6)) (q (w 0x60436881b30526 0x3a438585470c26 0x133c0a08aff0b96 0x2645d6803906d6) (w 0x74058828f0086 0x18c06683030cea 0x22e200ec0710a22 0x99c275836b0282)))) (q (q (q (w 0x224c41080b1051e 0x144c06e80cd003a 0x144403185f900e2 0x1462480ef0606) (w 0x194408888f4803b 0x205a01cc8bf10ca 0x44470e4043910e 0x2641b5814113ca)) (q (w 0x194402180b105a6 0x99a021c51100c6 0x18bc1b58269167e 0x2c429e81410322) (w 0x354428d409985a6 0x3d1403e8701023a 0x13ac0b28f03137e 0x44446080991172))) (q (q (w 0x208442b80b105a6 0x17e428980431126 0x18c077801d0072 0x762888071000a) (w 0x231c1b785131129 0xa3c131836b0282 0xb4c45986590ca2 0x7446688230162)) (q (w 0x1403185f900e2 0x3ec2ca401d8a22 0x4ec09a87b910ca 0x3bda01cc01d028e) (w 0x15ac082813d001e 0x1cfc534863d0c26 0x15740af89bf0e02 0x3e1698fc70a26))))) (q (q (q (q (w 0x30fc42b8b770a31 0x1c0c374811106d6 0x5b404c814101e2 0x144c00781470a7a) (w 0x8401c80b105a6 0x74038800500c6 0x14c37d40438a22 0x2794095826715de)) (q (w 0x14e0a380b10222 0x36432881c70111 0x4ec0028021026a 0x10c4294099803a) (w 0x144c04c811100a6 0x1c401c82d3001e 0x144400280630042 0x193a002c01d028e))) (q (q (w 0x2942d9811b07ae 0x3a740b784230366 0x4a457781030a26 0x3f2c32888cf0056) (w 0x22cc09a85110cea 0x16286801d000a 0x2a74002809d1905 0xba007c0050f16)) (q (w 0x1e4c16b8c8300ea 0x1e34038853d01e2 0x1e1c3c0850d0052 0x3c49880050a26) (w 0x1c5c3ce8b92803b 0xdbc0b987930b5e 0x1c433a801d0f22 0x1e3428887890f2e)))) (q (q (q (w 0x1e1c3c0850d0052 0x143be878b0a26 0x1e2c54e800f1262 0x444641400f800a) (w 0x3dc40028511001e 0x2546324005800a 0x3e288810108fe 0x24c6578e711c09)) (q (w 0x76002851109e6 0x382015c5110371 0xe600285110b92 0x1aac6258f5f0195) (w 0x22c2021c5110846 0x29c1878651001e 0x14440318ec11146 0x12007c005007a))) (q (q (w 0x253403b40538036 0x89c07384fb005e 0x1c2c3688331066a 0x135c7b7851b058a) (w 0x14442e4872312e6 0x111203bc00500e2 0x226a049c0050a7a 0x89c07384fb06ea)) (q (w 0xb1438586d1066a 0x25cc26b8f6f0a36 0x1c428885c90e46 0x104204ac895000a) (w 0x5d401780410ad6 0x672020c00500e2 0x1de328805900ee 0x194403b80951141))))))) (q (q (q (q (q (q (w 0x24c48f405980b2 0xf40e2850d00b2 0xe40894059800a 0x14c286805905f6) (w 0x16600285f9007a 0x13ec45d82d7005d 0x1b4419a822701ce 0x3dbc28d82c50e16)) (q (w 0x1724391897309ae 0x22cc00280710a22 0x20f40798dae80ef 0x1b4419a8a65044e) (w 0xfcc16288010e16 0x1401e84f3003a 0x20f2007c8b3001e 0xc9c18e87ad023e))) (q (q (w 0x380438586d1056a 0x1dc460800f1176 0x1434459900b00e2 0x22ec8208040801f) (w 0x22cc00782fb003a 0x14c0e2805910ae 0x17e4002803d0a1a 0x7607a8044801f)) (q (w 0x1724020c7231ede 0x112029c0050a22 0x144401585f70ed6 0x1662fc8005007a) (w 0x1724391801d0119 0x144443b8005007a 0x1de459801d923e 0x142c385110081)))) (q (q (q (w 0x236002803d0083 0x1c0406b81690a35 0x1bec4df80450da2 0x2c4166826706da) (w 0x22d445c882106de 0x344328900b0fb2 0x18c038808d19fe 0x3c02c850d0a22)) (q (w 0x2362fc80050512 0x22cc3288041119d 0x142fc803d011a 0x2efc7a2408d8a1a) (w 0x25fc0b283f32082 0x22e4410836f0162 0x33fc06886512016 0x1434031807100a6))) (q (q (w 0x2342fb800f00b2 0x17e4002803d0a22 0x143404685f700ee 0x14442fc8005007a) (w 0xe4062400f8a26 0x51c00e403985f6 0x22401580fd1076 0x1400785f9007a)) (q (w 0x2240208112803b 0x7400285f9007a 0xf400e8039001e 0x3c04480050bf2) (w 0x5d40c7400f8a1a 0x144c02280d50036 0x204017401b8bf2 0x24400d8004803b))))) (q (q (q (q (w 0x35dc7a2401b801e 0x2c458d81652082 0x22cc449882106de 0x4440688d0b0ca2) (w 0x1c4289801b008a 0x3c0488063000a 0x1200dc50d0a22 0x6c09a800f1e1a)) (q (w 0x3a5400e833c8057 0x144c007801b026a 0xf4288802b0bee 0x1e62007c5f9000a) (w 0x1e2c01e865100a6 0x14342fc800f000a 0xd3406385a6800b 0xb7412f400f802a))) (q (q (w 0x61200dc005036e 0x19ba00ecfc70a26 0xe22015c58904ba 0xac14f821706ba) (w 0x144433a853d0352 0x1401b801b032a 0x150200dc01d0a26 0x1433a81b7026e)) (q (w 0x6a40d68272803b 0x6c00e851103e2 0x6e2898005006e 0x7600280bf041d) (w 0xe9201cc1071f8d 0x16bc0e28351048e 0x19d47e38d4501e2 0x6c00280370a26)))) (q (q (q (w 0x24dc58340398072 0x1d742b6836f0c7a 0x16542ae8ef71616 0xac7e340419e92) (w 0x144c76080410a72 0xfc01c85110036 0xb8438d401d803a 0x14e42d18b07075a)) (q (w 0x6fc0f585b706de 0x16542ae8ef71616 0x3b0400280370cea 0xe400d85130a22) (w 0x3a440e28fcb0057 0x740028037017e 0x335c0cd805e80a7 0x2c2c2fb8921100e))) (q (q (w 0xac7a485951dee 0x184c3d18005006e 0xfc02085390096 0x3b04289801b0072) (w 0x3f2c00e80530a22 0x55463b401b9f8e 0x71200ec0050036 0xdc7c0801d1386)) (q (w 0x114002801b02aa 0x6c29e81908037 0x7472085f6803b 0x1401b801b0426) (w 0x1401b80750a22 0x8f4064401d8036 0x17e401e81010b92 0xe62118f668057)))))) (q (q (q (q (q (w 0x348c08c81090305 0x142888097014e 0x8940118a588083 0x4240938123103e) (w 0x10417e82211ed2 0x1428885f703d2 0x8e33a80390ae2 0xdc00d801d0b56)) (q (w 0x1ac450404b800a 0xd846858f450ca2 0x884113823f0176 0x15c4020802b007e) (w 0x10c2fb81e90a26 0x144433a804b007a 0x6c00280370bf2 0x54373403d803a))) (q (q (w 0xfe7638004802b 0xfc00a80c71d39 0xe40a581030ae2 0x1401b8675007a) (w 0xac48f40158036 0x8c31f81e90082 0xe42b880151166 0x1401b801b003a)) (q (w 0x16ac00d40158cea 0x122a00ec005006e 0xdc00e80150206 0x17da00ac01b000a) (w 0x129c0aa8f8118ee 0xdc288801b002a 0xb8c44f4005800a 0x28c38940159b42)))) (q (q (q (w 0x1434002401b86e2 0x2d4a00ecde5000b 0x145a54023800a 0xde13187808057) (w 0x19da00ec01d005d 0x544764039800a 0x151402b401585c6 0x8ec03d403d8a86)) (q (w 0x1060358774807f 0x28b472e8baf0c79 0xcc436586cd1232 0x14b2021c0050ada) (w 0x81c337404b8836 0x159416040538ce2 0x101c5be4057800a 0x25342a586ca80b3))) (q (q (w 0x25dc1ce847c80bf 0x159409b406b8b5e 0xb0a02bc00500ae 0x142b28057043a) (w 0x8e419a4057805e 0x1d6348883880e3 0x1b62038c2cb00e1 0x1de29b8e4f040a)) (q (w 0x3bba00dc17b0035 0xbfc131407b800a 0x13e43ea803a8103 0xb4c31e403b8122) (w 0x2c008800e8113 0x153c0768170801f 0x24e0cb8c59011b 0x22ea04ac005025d))))) (q (q (q (q (w 0x26645c88bf1d06 0x27613888071661 0x4c2051c06510f5 0x2ee05480a5800a) (w 0x31637d86c30019 0x2dec0b987d90001 0x3b0424c836f0c66 0x15b42b78c831306)) (q (w 0x15745858ef707f6 0x3f2c2ca88ad0bf2 0x6015800516a6 0x4063c09118f5) (w 0x212c1ec88448003 0x4fa064c77f0eb6 0x1e466b40cb86de 0x157445f8ef71906))) (q (q (w 0x24406486591bca 0x22b4000815902aa 0x40aa807d000a 0x67e58023008a) (w 0x1e62ca80891905 0x2263bf80891095 0x60028b4b0001 0x4ca064c005091d)) (q (w 0x1409640d1800a 0x35e002895681ab 0x362206ec0051915 0x1433d40e1800a) (w 0x3a600287be81cf 0x2dba076c0050859 0x145d940ef800a 0x2e600280b881e3)))) (q (q (q (w 0xf3a079c00509d1 0x1456240f5800a 0x3f60028b2881f7 0x10da080c00513ed) (w 0x140be4105800a 0x4660028b248227 0x189208dc00502c1 0x141f6411d800a)) (q (w 0x48e0028286823f 0x12a2092c0050e11 0x141ea4127800a 0x26e002809a8253) (w 0xba002c0050369 0x17443d180a11b86 0x2444ee810f0b9e 0xd34561412d82ba))) (q (q (w 0x4be2e783510022 0x4bc01d80e70219 0x3e044d4410d825a 0x335c032802f1386) (w 0x4340ae80f70aba 0x2443d180f7941a 0x1cfc03c412f8002 0x127c131856d137e)) (q (w 0x1574641859506de 0x4bc77b8ec100fa 0x114000812d021a 0x3ed42fb40799f8e) (w 0x12ec283859d07ae 0x384179845b0b16 0x43608d8127179a 0x24a035c06b196d)))))))) (q (q (q (q (q (w 0x42e285af02ba 0x1147e38fef00f2 0x24e652802e80f3 0x3ca093c21108c9) (w 0x84403b40f38422 0x1ee03d802e80ef 0x2eaa096ceb9005d 0x3e04017412f8422)) (q (w 0x4ce10886348263 0xba009c2110025 0x3a540174137900e 0x1be037802e8277) (w 0x69a017c09d005d 0x172008c00b0022 0x2dc052405d802e 0x3e1a8800e813b))) (q (q (w 0x320c0988c771351 0x4b47e58cd7028a 0x4b600081350276 0x4d463b8c751351) (w 0x320a098ce450002 0x165409dcb0b08ae 0x4c46e1413d8346 0x3bdc000805d027a)) (q (w 0x8c01588ad025a 0x3dc000c09118f6 0x1e400b803b011e 0x1140118fc70002) (w 0x404887a28003 0x24ac0444001818e 0x943f18d63152a 0x48c03f4025907e)))) (q (q (q (w 0x358c1f98f55029a 0xcd428d8c19044e 0x1d243a386d1130e 0x9403186a112aa) (w 0x20fc2e780590eb6 0x415483371066 0x96422884b0ada 0x4d407280d7005d)) (q (w 0x961548001004a 0xaa419b805f1065 0x68c425856d0002 0x28b42ba8cb68077) (w 0x17e63f874506d6 0x5c02e86a112aa 0x940d182310076 0x212c41983370ada))) (q (q (w 0xaa441f8845108e 0x3d22012c5cf0002 0x2ec15740798002 0x1d243d686c3029a) (w 0x255418d830519ae 0xb3c2b6872100b2 0x3bdc45d84990cb2 0x9432c838300c6)) (q (w 0x1fe7e582a900f2 0x4d401780d705e1 0xbe154800100fe 0x3bdc2b6805f0c79) (w 0x173c1548231148a 0x126432c8b0b059e 0xbc03f8fcb00ba 0x962ca8079004a))))) (q (q (q (q (w 0x46406e80b70125 0xecc02c877f0eb6 0xbe42280750ada 0x164673811919ad) (w 0x3bdc781856d1906 0xb3c01786590aba 0xaa409b800f00f2 0x1da2017c0251466)) (q (w 0x20202cc20916fa 0x17e452878d1ba6 0xbe585802f1f95 0x24c05b8119013d) (w 0x40a3802901ae 0x46407f4029826a 0x35c3ef80b701aa 0x2254484836f00be))) (q (q (w 0xb3c01488c71192 0x4d400b805d00f2 0x4dc0128001005e 0x1654519800f0552) (w 0xbe24c80ca8053 0xec4a4830705b5 0x1b2449382310346 0x2c2c0148ef7129a)) (q (w 0x1b8a01dc079059e 0x1bb437886b10006 0x1c7438d83c10d86 0x285432c804900d2) (w 0x27942b681a30d0e 0x216443083e710a6 0x441987c910be 0x2e0c18289628007)))) (q (q (w 0xdbc36886c31072 0x68c4aa8c7f0e92 0x2c2c24c82cf0ada 0x5c02e80031dee) (w 0x12601280290076 0xf0424a849d0291 0x31fc05980b500ce 0x24241b785e50f8e)) (q (w 0x231c4648ce1112a 0xb3c02487dd1186 0xec00b805d0006 0x165401480250552) (w 0x7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581242),(1,9150666050929377624119),(2,532373156491054271951672852518),(3,131951664193648),(4,98967590600839),(6,93696215596118192817561625),(7,1949891),(8,1597611),(9,569517707998390764681026519087),(10,871584749913088770774127009824),(11,1761313),(13,513464784553852934),(14,46),(15,299615645461810701747874029590),(16,12214255649),(17,231),(19,16107888752),(21,241),(22,15503679627),(23,20106885885986636622106203390413652000),(25,139104932823245),(26,130568453148416927244681254),(27,846809020918896792027456340023),(28,238),(30,1657386792058101839),(31,4169401060404111015953),(32,623986462644401837423509233696),(33,42041399453588977567467017059187490848),(34,2039994),(37,9335169526510873231529),(38,131955825238128),(39,131951798304880),(40,9335065929424651698336),(41,7627097211314617322301903973392445),(42,1751943688910815250),(43,8781474420289048420398),(44,39881383643373515845804563701952872480),(45,139104395567159),(46,704545),(49,14362787926),(53,76473708761184222754504911),(55,878282200948195374),(56,11806425149669825126432),(57,1044962121505947848),(59,1139543212044009519),(60,1523776),(61,1974318),(62,131954348589168),(69,16711958709),(70,5030634340744343984656270082244802),(72,1581239),(74,1310874),(75,124259176767671),(76,108208011521560232057323558),(77,9335169499568207233057),(78,10738671763),(79,1008911882130685985),(80,68010194889095908745805969),(81,8486322008208714358823),(82,1310870),(83,12550856883),(87,123709487775768),(92,9150666050926625734753),(97,9335169526510336524440),(98,103669853607938883508887577),(100,118211594469526),(101,18943588268311194510422012578471624736),(102,309521583406453126157295681561),(104,1261718),(108,1134975279509544985),(109,139104194404539),(110,10268844167),(112,1135030814645682332),(113,1999043),(115,126458200187019),(116,74961702814824861019668632),(117,878307490923741217),(118,5030631860934444735308793803636880),(119,10537279627),(120,12282232967),(121,1035928530347778095),(122,100615851237521),(124,1747451636638908488),(125,102814606057617),(126,12550668445),(128,1117019163707097185),(130,102814606041174),(131,16980517045),(134,41875732781496899655978539751644070033),(135,1810647),(136,139102583791803),(137,1532087),(138,4888650045269840278872400354279456),(139,299615645461932318730632953888),(141,9187491965286881665169),(142,100615851221127),(143,8486475169637500330190),(146,12282232985),(147,132504238899247),(148,72846562295384771910828192),(149,1008911880117485601),(151,7084346955458032042031),(153,8486344548204063932463),(157,594267439515949802801506738214),(167,12953542813),(168,123709823721629),(177,1892577),(181,4575283473772280610860),(183,1532051),(187,75263934296753965173850257),(191,873792345753075846),(193,124804368777350),(195,1139534415279661201),(196,873791246241448070),(197,873793445264703622),(198,873797843311214726),(201,16980582636),(203,1139543211977023648),(204,9335174021313266729120),(210,9335137992516784636064),(216,9150458859502760444038),(221,139104932782286),(222,343044507239949359196583111085979737899055),(229,11474419802734741610528),(238,12987052816778052313120),(253,8265105228602035347534),(260,1080987069696835665),(263,100617461899414),(267,76171182144857988545478828),(271,1139540460647653546),(283,1342132616232787978),(295,9150449851753615007760),(304,2454451367623817491130020786528303),(305,12618117929805699014681),(306,299615645646426766220475121711),(310,11289920815357093109778),(315,16980582626),(321,2292130182306663800595177550299156),(327,6957173539756478022558477596229657),(336,534854175943384603354314457224),(349,15168323762),(363,279803768576604373966018437152),(365,279794095989347741577211330592),(373,1121496924475826326),(377,14832820430),(383,1544801199621603384),(388,138552290705455),(389,98967590600829),(428,11437526309087280939033),(432,1008911880117420065),(436,116561924391106),(441,113812004143243),(443,1080969473349263407),(454,139104932872402),(460,1892567),(463,123709488029841),(473,299615645461932312132623532057),(479,1504253408134668358),(486,41210936217157393979016444960349552672),(494,75264487699076176057335889),(499,8855365002463449587776),(500,1121522765482598606),(512,1013429227600052418),(513,139104597319885),(517,702645114417717281),(518,5030631862445970836595770831593519),(519,1085491219483205826),(520,279805884528870633537433624608),(521,121510397894811),(528,75264635363109005894017224),(529,12550840499),(538,299615645461855742691950067744),(541,1121520016837673154),(544,1139547609419382956),(552,5132063720829920483779974551634114),(556,299615645498780756036223762457),(572,1117015860944019485),(577,1121515617918664857),(587,138548129423407),(598,1008911879848075288),(605,1013426478418247825),(607,36572404367797585294180384),(608,9187559539076864073941),(626,138553498763357),(629,103367622153040725921095702),(657,911198830801286066893874798640),(659,41210936217151951820151936521968410656),(667,139104396001450),(670,1892579),(671,16980516981),(676,98967590625448),(677,127243907094936548807204902),(685,131953878524016),(686,13825949774),(687,8486430115494854254631),(714,1523832),(720,873801144060690566),(736,16443531475),(740,16980582645),(745,16980549845),(755,136903694655641),(756,16443400371),(763,117659825176744),(764,115),(767,124258908332215),(769,139104932954332),(770,102816619479190),(772,1135033562148757543),(773,1139534415279964305),(787,1139547610090528951),(789,8855473096552094556231),(806,138550948839478),(815,1139534414675984537),(836,34155991687204313848217632),(837,139104932790441),(838,3547439),(839,3285257),(842,3449113),(844,1116998822540869784),(848,8265105217604838694970),(850,123709823844560),(853,136903292051637),(859,139104395665589),(860,299615645461887267888804659225),(865,3547447),(872,3547457),(877,1139513522142937256),(879,1008911879848984609),(889,96718677764131256539545629),(890,100616656593031),(892,3514711),(895,1035908187906162790),(903,1080944184179867760),(907,96723400707105666021908512),(908,702645114417979425),(913,16980582620),(914,1035941177348661382),(916,139104932790456),(924,124259176693906),(926,1116972981198831736),(935,15503802538),(942,102266795728953),(949,12550856877),(951,34155991763778153507848224),(973,16980582573),(977,13087752374),(983,136903359119539),(993,819735405792378934),(995,108202698242195238399959087),(1000,12550856858),(1002,16980345013),(1009,14429659281),(1012,91277921235013572783104045),(1015,123709823844512),(1019,118761685827734),(1022,1121520016703471809),(1079,11142342363015744405542),(1110,207),(1154,3383655),(1155,2941249),(1156,9150621011627119288416),(1157,9150621011629736509529),(1158,69518842983037269615321177),(1162,7084369463005371957271),(1164,3449209),(1171,3383599),(1172,34155991687204313848209440),(1176,1116998272919207993),(1181,8855473062466563088465),(1188,11142297321521979711530),(1190,11806425149669892284448),(1192,8855301932278463569979),(1212,1121523864993988761),(1216,123709018415257),(1219,3514721),(1221,1445708812874547232),(1227,1134987379708313724),(1228,837755852756664378),(1230,107212048482320),(1234,1139531664957218976),(1240,3383607),(1243,19647073926779507122053142),(1252,9150593984536427307062),(1255,9150593972441799458873),(1258,9334921798841869369497),(1260,118211392774289),(1262,15973753047),(1265,12550815883),(1266,8486466157489234174016),(1273,9150666047630171045977),(1295,74962293218737005958398120),(1299,7084391982655930638369),(1302,3481969),(1305,1957934),(1327,36573843362457421347078166),(1337,96718529974000387191210001),(1339,16980345005),(1359,1445717610041311280),(1360,864770298594459695),(1361,8301899612813741522991),(1396,139104060383445),(1397,15100756113),(1404,16040329366),(1413,16107651184),(1421,29319698144468883111936022),(1436,96718234826095207838384153),(1441,1121520017039089872),(1474,1532043),(1475,124806851911818),(1480,299615645461891771489036132384),(1481,4888650045273050160963861810184224),(1499,1843407),(1506,1121530462131069129),(1510,1121502421430042769),(1532,16980517084),(1540,91284893901607603404111910),(1548,12987052816778589241376),(1551,15973671119),(1552,34155991763780352531103776),(1580,139104060448981),(1588,15101026461),(1591,8781668105864854454410),(1596,106114483224721),(1597,12483739702),(1599,36573843430029008950460454),(1601,12483493912),(1604,106115221553297),(1611,14429905056),(1629,1139544861177446556),(1633,11031603344631304355874),(1641,1008919575893114927),(1643,12483428368),(1646,963870386017198219),(1648,8486511180284925698087),(1658,1080977169931173935),(1659,16913121358),(1661,16913399920),(1663,16913006656),(1664,16913268832),(1667,16912924726),(1669,16913317990),(1670,9150620988537844391975),(1685,871584749913088801011032358944),(1687,864793943195304000),(1705,1008891537675518010),(1706,15100747926),(1714,139104396050608),(1716,279807093454708262015361998880),(1717,819734302320672815),(1719,14429716615),(1721,113259362074671),(1731,279803768724178326555627741209),(1744,12987016787981905813536),(1761,113262181089327),(1766,9150548930945954291766),(1769,1117015867252736089),(1788,8855364996965891448886),(1795,1008925627905581208),(1799,927827294809350172),(1801,114912791191690),(1812,9298276032309361516649),(1825,36573843403009611417452576),(1834,124806650757288),(1857,13208413754460270772262),(1859,4464580488031405129753),(1861,1121521114201645228),(1867,927840490828922958),(1868,8486430115490425069607),(1870,12550750365),(1875,11806425149670160719904),(1876,26296534901072137126412313),(1886,279794095952431733781381193750),(1888,14362820694),(1893,11806461196059701379097),(1915,15436562534),(1921,299615645461932311582263738393),(1926,136902151151776),(1939,16913031354),(1948,16913465464),(1951,1135043453593067613),(1954,16912613392),(1956,12886425664),(1964,108202661326189092844003375),(1976,16912678936),(1978,927847086018789423),(1990,76171182144840392332361862),(2000,792357796324418850233786949664),(2013,299615645461891771488432029721),(2014,113810192146567),(2019,2064570),(2021,15033909344),(2025,1117005966950203439),(2061,6862891440529069260833),(2063,8265069192107898028065),(2065,702645110793838625),(2070,14429692057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576210 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x9624c81151831 0x3e2014c07b0005 0x2fe201dc0550896 0x2252024c00305e6) (w 0x18c01288c71eb2 0x24144c388ad0092 0x1c5c16786c90d9e 0x14e42d785c50552)) (q (w 0x1e4001802900ee 0x106403540258b2a 0x94000809f0b8a 0x96474b40498006) (w 0x18ea02ad01f020e 0x3d64482873f0a7e 0xb3c02e805b00aa 0x15741b78c7e80ab))) (q (q (w 0x68c02a8d650ad6 0xb3c00084991dee 0x3f2c03b853900ba 0x9400180290092) (w 0xe7e3859500f2 0xda012c0b71aa9 0x127c17f402993ca 0x6c741403784c6)) (q (w 0x640238085108e 0x252425f82b1060e 0x24144d889270346 0x6616783350d92) (w 0x15b44a686d10069 0x8c458540358ab6 0xb3c0d180350032 0x6600e8ef700f2)))) (q (q (q (w 0x320c24f89dd00c5 0x103c2288b931302 0x3c7a4875d18b2 0x400c85c50b5e) (w 0xda007c0030552 0x3c7e3401986de 0x68c32f813a801f 0x335c248860a806b)) (q (w 0x15b41b7806518fe 0xb3c0d180350aba 0x17477b8b0b00f2 0x1e8c001800f003a) (w 0x2ba404640358552 0x16bc0cb8127034a 0xc00e80350b8a 0x16547e3800f026a))) (q (q (w 0x3e21381288007 0xd63cd85e70881 0xd424184fd0065 0xe02280028067) (w 0x34201bc1670235 0x8c00140498152 0x1560a98cdc8007 0x169202fcc6f0e9d)) (q (w 0x461a8834d0022 0x182c028841d0801 0x16a46b4405182b6 0x1a6391819309ae) (w 0x542035c1530129 0x4d420580ed09f2 0x4e43da4075802e 0xc63d40778f26))))) (q (q (q (q (w 0x1fe4cc901a80f7 0x1932040c1250255 0x3b2c3c940858006 0x218408e80dd12a2) (w 0x23616b85268113 0x124416280130581 0x320c20889290dea 0x16541fd83b30ada)) (q (w 0x1e4456855d1dee 0x7403d80d30172 0x1a44e44013808a 0x37e441480cb010a) (w 0x205c40a87c1103a 0x17e445680030002 0x1a60098ec1003a 0xf9c42f802f10c9))) (q (q (w 0x441987c910a6 0x824208402f915a 0x226424c856d01ba 0x1042042c89f0a4e) (w 0x212c35088450ada 0x374c06e8fd2811f 0x15b43f640938932 0xfec04980cb0822)) (q (w 0x2141fd808f1dee 0x742fc80b9005e 0x1a40098ec1115a 0x15a009c023008a) (w 0x28cc01180b9019e 0xc009882b11da 0x22467a402f808a 0x22b442380010da2)))) (q (q (q (w 0xea02bc0031056 0x5423783bf010e 0x3b044f9862b09d6 0x1bec38581dd009a) (w 0x238c05c80570dde 0x20ac44d88d30fca 0x23b4456802f0006 0x3f2c02280230026)) (q (w 0x130417981768027 0x165435c8c82802b 0x4945858ec11dee 0x1ec03c815b192e) (w 0x370a009c013003a 0x8c009801d115a 0x3c405c8fca8027 0xc0098021026a))) (q (q (w 0x409286de805f 0xc0098021026a 0x1fc32c90228077 0x6c457580ef024a) (w 0x8409a80f101e6 0x7403c80030026 0x4d4092404d805e 0x22b4092807480af)) (q (w 0x4c010813500f2 0xbc0268fc70006 0x3d407781b0805f 0x1340008080809b) (w 0x4c010813501e2 0xec01781630006 0xbe022802f02c6 0x12ea01dc07710c1)))))) (q (q (q (q (q (w 0x13630581990972 0x21dc0a381250959 0x82034c851026a 0x15e009800300ae) (w 0x15c26581871e4d 0x1a41ad8357002e 0x4c0018021005e 0x49407540578002)) (q (w 0x84017813500ae 0x15e00080130006 0x26740a181250f09 0x15a034c00b026a) (w 0xc0108069008a 0xbc009800110a2 0xbcc35240018056 0x4e02088e88007))) (q (q (w 0x2017c3030001 0x108c000404181b6 0x15e0f68000808b 0x2034c5a10001) (w 0x40c00040778216 0x1ee084800080f3 0x203fc30d0001 0xc4c00040818622)) (q (w 0x21e017826c810b 0x2044c0a70001 0x17fc000408f93aa 0x27e30280008127) (w 0x2053cc690001 0xbc6a940b38c4e 0x2e66978000816b 0x205dc02f1811)))) (q (q (q (w 0x3ec00040c78d56 0x33e07e80008197 0x206ac14f0001 0x87c00040d793c6) (w 0x39674e800081b7 0x2075c1050001 0x44c00040ed970a 0x3c63e8800081df)) (q (w 0x2079c02f051d 0x4cc00040f58db6 0x25e04b800081ef 0x207cc1110001) (w 0x289c00040fb8ed6 0xbe017823681fb 0x207fc3730001 0x5bc000402d805a))) (q (q (w 0x233c00988a08003 0x3ce07982628027 0x108207ec0fd0169 0xa44324103978a) (w 0x16bc06d8e548053 0x330c05d40db8a6e 0x330c01740bb83fa 0x2ec753402f83fe)) (q (w 0x1c6118807110de 0x21bc038802f153d 0x40442c40718462 0x126c58d40bb8122) (w 0x27943c0891507ce 0x252080c46d10b2 0x3ef202ac0d100aa 0x104c042410582aa))))) (q (q (q (q (w 0x19b402280c70b2e 0x1ca4345872305f6 0x10ea022c2770b92 0x31401440c78806) (w 0x33fa014c78110be 0x8c1e640c58376 0x24c4083c0170056 0x8c08040c5818a)) (q (w 0x31601580c500c6 0x31409a80cf0255 0x56c0268cfe818b 0x136062801d1eea) (w 0x35bc05cc0b90129 0x40600e8aa102b6 0x40403180230051 0x31440b8853003a))) (q (q (w 0x3da014c04d10ca 0x2cc0118e8b170e 0x22406b801d01f6 0x41a026c02919fe) (w 0x22406982bf058a 0x33fa059c04d0052 0xc0409583cd0d6e 0xafc0d78079058a)) (q (w 0x2e1c05d809f01e2 0x35c05980970a7a 0x13602680290112 0x214c00e839f1541) (w 0x2e1c55180a4813f 0x7406b809f012e 0xa4026808910a6 0x3dc44db8d068053)))) (q (q (q (w 0x5c054804d8c12 0x361c68340978462 0x1e42728f711a02 0x7404b80d1013f) (w 0xe640dd80270052 0x140204bc1bb19ee 0x381c574860301ca 0x9dc02285910b36)) (q (w 0x51c25640b38072 0xd742bf80728177 0x173402b82170a92 0xb402f853d0116) (w 0x132016c5cd0a7a 0xa405d801d0462 0x12667d80491a02 0x13644a81fb0379))) (q (q (w 0x134024809f19f5 0xa404b80b3005a 0x1fa4417402d803a 0x113c1ca890d02d6) (w 0xb5c29186891216 0x249c1188d2b07f6 0x261c3668a2d0d92 0x152a024c94d0d9e)) (q (w 0x338446388cd1212 0x149a026c01d1046 0x196c011804d0092 0x9c00b894d0d96) (w 0x3c0c79f4057803a 0x342c7b88d2b0a4e 0x261c02b8023009a 0x9c4a686cb0d9e))))))) (q (q (q (q (q (q (w 0x24c400e8029002e 0x3cc476404d805a 0x20ac3c980578c56 0x10342fc85270092) (w 0x3344764049803a 0x2ec024808d0f26 0x18c6e98023081a 0xa40168931009a)) (q (w 0x21ba016c02b003a 0x384c2d281e50abe 0x17042ef80d70b52 0x47c4938a2d0f5e) (w 0xf7436486cd0206 0xbcc59c82311686 0x2bc2578027002a 0xb401580230052))) (q (q (w 0x31c0224049803a 0x8c475440458b92 0x13667d86091ee2 0xa40248063008a) (w 0x74016802b0046 0x3d1401b87ac8093 0x36409c81430ca2 0x12400b80451ee2)) (q (w 0x35aa01bc02d0052 0x5640e801d002a 0xdc00a80451a0d 0x5601680230056) (w 0x1fa01bc0a30039 0x85416d81e504d2 0x1b244938231006e 0x10a01bc01d129a)))) (q (q (q (w 0xdc44c889f00a6 0x28b4365891900a2 0x74013894d0d9a 0x15543288e28806f) (w 0x2b4023801b0132 0x342c4db82150156 0x249c48280370c12 0x9c118894d0d92)) (q (w 0x17e4179801d02c6 0xb401480af0056 0xc200dc0151262 0x21c06f86b50d1e) (w 0x1244141828d0106 0x1a542fc806d0c16 0x28c00e894d0d96 0x34340cf84590ae6))) (q (q (w 0x3af44db8e990342 0x17e405880570462 0x1f1a018c65b003a 0x1e442b6894d120e) (w 0xc43c387970f26 0x4ba018c01d009a 0x16c06d8a1f0c16 0x742d7804b0186)) (q (w 0x56c00740378b8a 0x26dc113822f1e8a 0x3dc4058801d0c12 0x18c01885c5006e) (w 0xb401481630036 0x7a007c0151262 0x2c43d987a906de 0x1e4200dc05d0272))))) (q (q (q (q (w 0x124400d878704c2 0x33c305803b0136 0x17409a802900ea 0x15b400c401b803a) (w 0x342c3288893117e 0x6602e80d919f6 0x24c4016801b1ee2 0x194405390228037)) (q (w 0x3dc4016802901b2 0x5c0b1801b006e 0x3e00a802d001e 0x12446e683f30005) (w 0x742b68fbb1252 0xe417877d0042 0x20a4001802b1055 0x54498800f0046))) (q (q (w 0x22b4077802d0052 0x8cc6448f448007 0x19c017400f844e 0xb2400785df1292) (w 0xf40bc82c505a2 0x1b0c51682b30562 0x368438587050d1a 0x56457c400f87f6)) (q (w 0x3c05480651e8a 0x3dc430484e51a02 0x6ec0138d0b19ee 0x8c06a8091003a) (w 0xc01580390b9e 0x3404058800e802b 0x3dc430484e500fa 0x3e40318d0b19ee)))) (q (q (q (w 0x742e7802b002a 0xc01c80d50122 0x17a4064400f8046 0x1fc0c4837b0242) (w 0x1a6407a83690102 0x29dc2da85930ba6 0x19c4076866f0faa 0xc020810f0002)) (q (w 0xb4c2528e42802b 0x3dc42728d010ada 0x1f400a8d0b1e72 0x8c00180d50056) (w 0x72c006401b801e 0x3ce47b884e51a02 0x6c07c80631a16 0x354048801d0046))) (q (q (w 0x1ff2006c00f0006 0x434184400f915a 0x22b4015800f01f2 0xc011815d003a) (w 0x33dc0508496801f 0x7400a8bb705e6 0x33da00dc00302ba 0x33ec239841506de)) (q (w 0x127c360856d0df2 0x2c41ac8e8701d2 0x3dc430480e11e72 0x6c07c80631a16) (w 0x24400e8023001e 0x3e001815d01aa 0x2f342fb400d801a 0x22b40dd8d068037)))))) (q (q (q (q (q (w 0x54683401f8122 0xc048800d003e 0x5407c8d06802b 0x360018091001a) (w 0x567868c790035 0x22b400a871919a5 0x35400b8135003a 0x6200ac003001a)) (q (w 0x847b88f3905a6 0x3400b80f9115a 0x5401180030122 0x34010800f0056) (w 0xd4001c0030122 0x3e24c8b90801b 0x56277898b0de5 0x1c3a00bc0330005))) (q (q (w 0x1c06e804f00aa 0x660a580ce800f 0x32ea00dc0cf06c1 0xc00b800d097a) (w 0x1f8c001400d8b92 0x7e0358002802f 0x1dc03481830e71 0x32c00b801f0043)) (q (w 0x16200bc00301ba 0x2262014c9cf1212 0x15b426f89871b42 0x25343448e0f0d9e) (w 0x137c08b402d859e 0xb440e879f1052 0x9c0148fd31ae6 0x8241bb8003205a)))) (q (q (q (w 0xa600e80231eea 0x35cc2b6802d1051 0xddc7e984990ede 0x18c6698f750412) (w 0x5c00e800d0052 0x64001400d8046 0x5c0068cf4805b 0x297a006c02d003a)) (q (w 0x68c2b682cf0932 0x2e407580070152 0x2d437f87c30e7a 0x2764052809501fe) (w 0x740a980dd0196 0x5fa016c0230006 0xc0688085016e 0x1a34038402f80d2))) (q (q (w 0x18438581cd058e 0x11e428e803f1842 0x1fb468687b90ee6 0x1db2018c82f11b6) (w 0x15b4368882914e6 0x126460c876f0e16 0x93c00740318062 0xc449d84070ee6)) (q (w 0x22b4006400f86ee 0xc0138006801b 0x1fdc39282a0800f 0x30481684b707d2) (w 0xc06580dd02a6 0x8402a802e804f 0xc06580dd004e 0x173c07f8f8c804f))))) (q (q (q (q (w 0x54c06e80cb004e 0x3467f40278006 0x3e8416289788063 0x3084385856b0da2) (w 0xc816801d0a3a 0xc81684e51a02 0x8c006802706ee 0x383a019c031003a)) (q (w 0x7400a80030032 0xcc0098cd3002b 0x9c1048031003a 0x9c67a8023001a) (w 0x22b400e8023001a 0x341c1fd84348033 0x340467b8d0b1e72 0xb400380b90462))) (q (q (w 0x74001815301ba 0x33d2003c023001a 0xa40098cd3002a 0x8c00682091eea) (w 0x4e00e8019000e 0x1e40a58fbd005d 0x3c67d40158006 0x39c67f80151a02)) (q (w 0x4c2e78c1f00c6 0x8c00e8019000e 0x3f400f4007801a 0x6c001800701ba) (w 0x1e0158007026a 0xc258810f0fdd 0x25405e8020801b 0xc0ab80251aaa)))) (q (q (q (w 0x1c0018157001a 0x6c407d8008800f 0x83c03b807b05ce 0x2fc07882bf05d6) (w 0x1e00180070112 0xc19d89a5011d 0xc0aa82f3000e 0x26456800701f2)) (q (w 0x3600b801d0612 0x6240c6830b132d 0x41404e80ff0316 0xc004800d02aa) (w 0x1e1a88003800e 0xa004c00b0005 0x3e4428400b869e 0x222c2b68265000a))) (q (w 0xe340d1861304d2 0x206c2d480e30576 0x19440498011111e 0x21cc011887f0e1e) (w 0x3b400580070006 0x2403780090002 0xac07680010006 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h59 h61 h79 h94 h95 h109 h117 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576210 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4023,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z1089 18),Z2025,(R u61 Z2931 61)⟩,⟨⟨Z405,Z4095,Z405,Z405⟩,Z1280,Z2207,Z3325⟩,⟨(R u79 Z646 79),Z1446,(R Z2377 u109 109),Z3758⟩,⟨(R u82 (R u65 Z864 65) 82),Z1790,Z2683,Z3925⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4040 u109 109),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1179 u71 71) u95 95),Z2054,Z3001⟩,⟨⟨Z498,Z4113,Z498,Z498⟩,(R u82 Z1328 82),Z2235,Z3496⟩,⟨(R u79 Z751 79),Z1513,(R Z2461 u64 64),Z3810⟩,⟨Z934,(R u98 Z1836 98),(R (R u117 Z2748 117) u125 125),Z3945⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4057,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1212,Z2100,Z3113⟩,⟨⟨(R u79 Z545 79),(R Z4132 u109 109),(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R Z1392 u95 95) u123 123),Z2267,Z3578⟩,⟨Z793,Z1659,(R u34 (R u18 Z2551 18) 34),Z3860⟩,⟨Z966,(R u34 Z1911 34),Z2799,Z3983⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4075,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1231,(R u98 Z2154 98),(R u61 Z3184 61)⟩,⟨⟨Z594,Z4152,Z594,Z594⟩,Z1425,Z2336,Z3658⟩,⟨Z815,(R u98 Z1737 98),Z2633,Z3905⟩,⟨(R u82 Z1012 82),(R (R Z1979 u47 47) u55 55),(R (R Z2884 u55 55) u64 64),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4027,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1114 82),Z2039,Z2958⟩,⟨⟨(R u65 Z434 65),Z4099,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,(R Z2219 u123 123),Z3335⟩,⟨(R u79 Z656 79),Z1490,(R u127 Z2414 127),Z3763⟩,⟨(R u82 Z901 82),Z1794,Z2693,Z3929⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1184,Z2058,Z3013⟩,⟨⟨Z512,Z4118,Z512,Z512⟩,Z1341,Z2252,Z3521⟩,⟨(R (R u79 (R Z771 u71 71) 79) u95 95),Z1525,Z2474,Z3823⟩,⟨Z948,(R u98 Z1840 98),Z2753,Z3949⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4062,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1216,Z2117,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u79 Z550 79),Z4137,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1397,Z2271,Z3614⟩,⟨Z797,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2577 82) 98),Z3864⟩,⟨(R u18 Z974 18),(R u98 Z1936 98),(R u127 Z2840 127),Z3987⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4079,(R u7 Z319 7),(R u7 Z319 7)⟩,Z1235,(R u98 Z2161 98),Z3220⟩,⟨⟨Z601,Z4157,Z601,Z601⟩,Z1429,Z2342,Z3683⟩,⟨Z819,(R u98 (R Z1745 u66 66) 98),(R Z2646 u123 123),Z3909⟩,⟨Z1051,(R Z2006 u71 71),Z2898,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4032,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1129,Z2043,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z446 65),Z4103,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1299 18),Z2223,Z3385⟩,⟨Z701,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u127 (R u79 Z2427 79) 127),Z3773⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),(R u117 Z2727 117),Z3934⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4049,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1191,Z2064,Z3071⟩,⟨⟨Z522,Z4123,Z522,Z522⟩,(R (R Z1366 u31 31) u59 59),Z2256,Z3542⟩,⟨(R (R u79 (R Z775 u71 71) 79) u95 95),(R (R Z1629 u31 31) u64 64),(R Z2484 u128 128),Z3830⟩,⟨Z952,Z1867,(R u117 Z2782 117),Z3954⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4066,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1223,(R u34 Z2131 34),(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨(R u79 Z556 79),Z4142,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1402,(R u61 Z2284 61),Z3619⟩,⟨(R u79 Z807 79),(R u98 (R u65 Z1695 65) 98),Z2594,Z3896⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),(R u127 (R u117 Z2847 117) 127),Z3992⟩⟩,⟨⟨⟨(R u7 Z362 7),(R Z4083 u109 109),(R u7 Z362 7),(R u7 Z362 7)⟩,Z1264,(R (R Z2193 u47 47) u59 59),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨Z612,Z4165,Z612,Z612⟩,Z1436,Z2367,Z3706⟩,⟨Z823,Z1768,Z2655,Z3915⟩,⟨Z1063,(R Z2010 u71 71),(R Z2907 u128 128),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4036,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1162,Z2047,Z2994⟩,⟨⟨(R u65 Z452 65),Z4108,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1308 18),Z2229,Z3488⟩,⟨(R Z718 u94 94),Z1502,(R (R Z2456 u47 47) u64 64),Z3789⟩,⟨(R u82 Z914 82),(R u98 Z1826 98),(R u117 Z2736 117),Z3939⟩⟩,⟨⟨⟨Z184,Z4053,Z184,Z184⟩,Z1200,Z2077,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z541,(R Z4127 u109 109),Z541,Z541⟩,Z1381,Z2261,Z3561⟩,⟨Z789,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2488,Z3848⟩,⟨Z962,(R u117 Z1894 117),(R u117 Z2789 117),Z3959⟩⟩,⟨⟨⟨Z287,Z4070,Z287,Z287⟩,Z1227,(R u98 Z2145 98),(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z565,Z4148,Z565,Z565⟩,Z1413,Z2330,Z3639⟩,⟨(R u79 Z811 79),(R u98 Z1731 98),(R (R Z2620 u55 55) u59 59),Z3901⟩,⟨(R u82 Z1008 82),(R u98 Z1950 98),Z2859,(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4087,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1271,Z2198,Z3317⟩,⟨Z616,Z1440,Z2371,Z3722⟩,⟨(R u18 (R u1 Z838 1) 18),Z1780,Z2679,Z3921⟩,⟨Z1070,Z2016,Z2912,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4024 u109 109),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1094 18),Z2028,Z2946⟩,⟨⟨(R u1 Z414 1),Z4096,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1282,Z2211,Z3327⟩,⟨(R u79 Z647 79),Z1447,(R Z2378 u109 109),Z3760⟩,⟨(R u82 (R u65 Z866 65) 82),Z1791,Z2690,Z3926⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4041,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1180 u71 71) u95 95),Z2055,Z3003⟩,⟨⟨Z501,(R Z4114 u109 109),Z501,Z501⟩,(R u82 Z1329 82),Z2240,Z3498⟩,⟨(R u79 Z754 79),Z1514,Z2462,Z3813⟩,⟨Z935,(R u98 Z1837 98),(R (R u117 Z2750 117) u125 125),Z3946⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4058,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1213,Z2106,Z3117⟩,⟨⟨Z546,Z4133,Z546,Z546⟩,(R (R Z1393 u95 95) u123 123),Z2268,Z3579⟩,⟨Z794,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2557 18) 34),Z3861⟩,⟨Z967,(R u34 Z1916 34),Z2805,Z3984⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4076,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1232,(R u98 Z2157 98),(R u61 Z3185 61)⟩,⟨⟨Z597,Z4154,Z597,Z597⟩,Z1426,Z2338,Z3665⟩,⟨Z816,(R u98 Z1739 98),(R Z2641 u123 123),Z3906⟩,⟨Z1021,Z1986,Z2892,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4028,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1115 82),Z2040,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z437 65),Z4100,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1293 18),(R Z2220 u123 123),Z3337⟩,⟨(R u79 Z658 79),(R (R Z1494 u94 94) u95 95),(R u127 Z2416 127),Z3764⟩,⟨(R u82 Z902 82),Z1795,Z2696,(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4046,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1186,Z2059,Z3015⟩,⟨⟨Z515,Z4120,Z515,Z515⟩,Z1349,Z2253,Z3524⟩,⟨(R u79 (R Z772 u71 71) 79),Z1606,Z2476,Z3826⟩,⟨Z949,(R u98 Z1841 98),Z2768,Z3950⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4063,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1217,(R u34 Z2122 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u79 Z551 79),Z4138,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1399,Z2273,Z3616⟩,⟨(R u79 Z804 79),(R u98 (R u65 Z1689 65) 98),(R u98 (R u82 Z2583 82) 98),Z3866⟩,⟨(R u18 Z981 18),(R u98 Z1937 98),(R u127 Z2841 127),Z3988⟩⟩,⟨⟨⟨(R (R u7 Z322 7) u15 15),Z4080,(R (R u7 Z322 7) u15 15),(R (R u7 Z322 7) u15 15)⟩,Z1247,(R u98 Z2163 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z607,Z4162,Z607,Z607⟩,Z1430,Z2343,Z3684⟩,⟨Z820,Z1746,Z2647,Z3911⟩,⟨(R u117 Z1053 117),(R Z2007 u71 71),Z2901,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4033,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1135 7),Z2044,Z2965⟩,⟨⟨(R u65 Z447 65),(R Z4104 u109 109),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1303 18),Z2224,Z3432⟩,⟨Z704,(R (R Z1498 u94 94) u125 125),(R u127 (R u79 Z2428 79) 127),Z3774⟩,⟨(R u82 Z909 82),(R u34 Z1812 34),(R u117 Z2730 117),Z3936⟩⟩,⟨⟨⟨Z172,Z4050,Z172,Z172⟩,Z1192,Z2065,Z3086⟩,⟨⟨Z528,(R Z4124 u109 109),Z528,Z528⟩,(R (R Z1367 u31 31) u59 59),Z2257,Z3543⟩,⟨(R (R u79 (R Z776 u71 71) 79) u95 95),(R (R Z1630 u31 31) u64 64),(R Z2485 u128 128),Z3831⟩,⟨Z953,(R Z1877 u53 53),(R u117 Z2783 117),Z3955⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4067,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1224,(R u34 Z2134 34),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨(R u79 Z557 79),Z4145,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1404,(R u61 Z2293 61),Z3620⟩,⟨(R u79 Z808 79),(R u34 Z1723 34),(R (R Z2615 u55 55) u59 59),Z3898⟩,⟨(R u82 Z999 82),(R u98 Z1944 98),(R u127 Z2849 127),Z3994⟩⟩,⟨⟨⟨Z393,(R Z4084 u109 109),Z393,Z393⟩,Z1265,(R (R Z2195 u47 47) u59 59),(R (R Z3229 u94 94) u128 128)⟩,⟨⟨Z613,Z4166,Z613,Z613⟩,Z1437,Z2368,Z3716⟩,⟨Z829,Z1777,Z2664,Z3916⟩,⟨(R u117 Z1064 117),Z2011,(R Z2909 u128 128),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4037,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1176 u71 71) u95 95),Z2051,Z2995⟩,⟨⟨Z486,Z4110,Z486,Z486⟩,(R u82 Z1316 82),Z2230,Z3491⟩,⟨(R Z720 u94 94),Z1503,(R (R Z2458 u47 47) u64 64),Z3791⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1827 98),(R u117 Z2739 117),Z3942⟩⟩,⟨⟨⟨Z185,Z4054,Z185,Z185⟩,Z1202,Z2089,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z542,(R Z4129 u109 109),Z542,Z542⟩,(R Z1388 u95 95),Z2262,Z3572⟩,⟨Z790,(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z2513 u53 53),Z3849⟩,⟨Z963,(R Z1900 u109 109),Z2793,Z3960⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4071,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1228,(R u98 Z2148 98),Z3177⟩,⟨⟨Z572,Z4149,Z572,Z572⟩,Z1421,Z2331,Z3641⟩,⟨(R u79 Z812 79),(R u98 Z1732 98),Z2621,Z3902⟩,⟨(R u82 Z1009 82),Z1958,(R (R Z2880 u55 55) u64 64),(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4090,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1273,Z2200,Z3318⟩,⟨Z617,Z1441,Z2374,Z3724⟩,⟨(R u18 (R u1 Z840 1) 18),Z1781,Z2680,Z3922⟩,⟨Z1076,Z2019,(R u61 Z2917 61),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4025,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1103 82),Z2029,Z2947⟩,⟨⟨(R u1 Z420 1),Z4097,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1285,(R Z2217 u123 123),Z3328⟩,⟨Z650,(R u61 Z1454 61),(R Z2379 u109 109),Z3761⟩,⟨(R u18 Z894 18),Z1792,Z2691,Z3927⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4042,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1181 u71 71) u95 95),Z2056,Z3004⟩,⟨⟨(R Z509 u66 66),Z4115,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1334 82),Z2242,Z3506⟩,⟨(R u79 Z757 79),Z1515,Z2463,Z3816⟩,⟨Z938,(R u98 Z1838 98),(R (R u117 Z2751 117) u125 125),Z3947⟩⟩,⟨⟨⟨Z194,Z4059,Z194,Z194⟩,Z1214,(R Z2112 u109 109),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z547,Z4134,Z547,Z547⟩,Z1394,Z2269,Z3602⟩,⟨Z795,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2560 18) 34),Z3862⟩,⟨Z969,(R u34 Z1922 34),(R u127 (R u117 Z2834 117) 127),Z3985⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4077,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1233,(R u98 Z2158 98),(R u61 Z3187 61)⟩,⟨⟨Z598,Z4155,Z598,Z598⟩,Z1427,Z2339,Z3670⟩,⟨Z817,(R u98 Z1740 98),(R Z2642 u123 123),Z3907⟩,⟨Z1023,Z1989,Z2895,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4030,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1121 82),Z2041,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4101,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1296 18),(R Z2221 u123 123),Z3339⟩,⟨(R Z669 u109 109),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u127 (R u79 Z2418 79) 127),Z3765⟩,⟨(R u82 Z903 82),Z1796,Z2697,Z3931⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4047,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1187,Z2060,Z3016⟩,⟨⟨Z520,Z4121,Z520,Z520⟩,(R (R Z1363 u31 31) u59 59),Z2254,Z3536⟩,⟨(R (R u79 Z773 79) u95 95),Z1617,Z2479,Z3828⟩,⟨Z950,Z1852,(R Z2778 u53 53),(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4064,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1218,(R u34 Z2125 34),(R Z3123 u128 128)⟩,⟨⟨Z554,Z4139,Z554,Z554⟩,Z1400,Z2275,Z3617⟩,⟨(R u79 Z805 79),(R u98 (R u65 Z1692 65) 98),(R u98 (R u82 Z2586 82) 98),Z3881⟩,⟨(R u18 Z985 18),(R u98 Z1938 98),(R u127 (R u117 Z2843 117) 127),Z3989⟩⟩,⟨⟨⟨Z353,Z4081,Z353,Z353⟩,Z1260,Z2170,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨Z608,Z4163,Z608,Z608⟩,Z1432,Z2344,Z3686⟩,⟨Z821,Z1751,Z2652,Z3912⟩,⟨(R u117 Z1058 117),(R Z2008 u71 71),Z2904,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4034,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1151 u31 31) u55 55),Z2045,Z2990⟩,⟨⟨(R u65 Z449 65),Z4105,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1305 18),Z2226,Z3434⟩,⟨Z706,(R (R Z1499 u95 95) u125 125),Z2435,Z3784⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),(R u117 Z2732 117),Z3937⟩⟩,⟨⟨⟨Z175,Z4051,Z175,Z175⟩,Z1197,Z2068,Z3091⟩,⟨⟨Z532,(R Z4125 u109 109),Z532,Z532⟩,Z1369,Z2258,Z3559⟩,⟨Z777,(R (R Z1631 u31 31) u64 64),(R Z2486 u128 128),Z3832⟩,⟨Z960,(R u117 Z1881 117),(R u117 Z2787 117),Z3957⟩⟩,⟨⟨⟨Z275,Z4068,Z275,Z275⟩,Z1225,(R u34 Z2135 34),(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z558,Z4146,Z558,Z558⟩,Z1406,(R Z2298 u47 47),Z3632⟩,⟨(R u79 Z809 79),(R u34 (R Z1729 u2 2) 34),(R (R Z2616 u55 55) u59 59),Z3899⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),(R u127 Z2850 127),Z3995⟩⟩,⟨⟨⟨Z399,Z4085,Z399,Z399⟩,Z1267,(R (R Z2196 u47 47) u59 59),(R u127 Z3260 127)⟩,⟨⟨Z614,Z4167,Z614,Z614⟩,Z1438,Z2369,Z3719⟩,⟨(R u18 (R u1 Z833 1) 18),Z1778,Z2673,Z3917⟩,⟨(R u117 Z1065 117),Z2013,(R Z2910 u128 128),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4038,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1177 u95 95),Z2052,Z2997⟩,⟨⟨Z491,Z4111,Z491,Z491⟩,(R u82 Z1322 82),Z2231,Z3493⟩,⟨(R Z721 u94 94),Z1504,(R (R Z2459 u47 47) u64 64),Z3792⟩,⟨Z917,(R u98 Z1828 98),(R u117 Z2745 117),Z3943⟩⟩,⟨⟨⟨Z186,(R Z4055 u109 109),Z186,Z186⟩,Z1210,Z2093,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u79 Z543 79),(R Z4130 u109 109),(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R Z1389 u95 95) u123 123),Z2265,Z3575⟩,⟨Z791,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u117 Z2525 117),Z3854⟩,⟨Z964,Z1905,Z2794,Z3981⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4072,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1229,(R u98 Z2151 98),(R u61 Z3182 61)⟩,⟨⟨Z588,Z4150,Z588,Z588⟩,Z1423,Z2332,Z3642⟩,⟨(R u79 Z813 79),(R u98 Z1735 98),Z2627,Z3903⟩,⟨(R u82 Z1010 82),(R u7 Z1965 7),(R (R Z2881 u55 55) u64 64),Z3999⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4091,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1274,Z2203,Z3321⟩,⟨Z618,Z1442,Z2375,Z3733⟩,⟨(R u82 (R u65 Z859 65) 82),Z1782,Z2681,Z3923⟩,⟨(R u18 Z1081 18),Z2020,(R u61 Z2919 61),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4026,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1109 82),Z2031,Z2948⟩,⟨⟨(R u1 Z421 1),Z4098,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1286,Z2218,Z3333⟩,⟨Z652,(R u61 Z1465 61),(R Z2380 u109 109),Z3762⟩,⟨(R u18 (R Z900 u2 2) 18),Z1793,Z2692,Z3928⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4043,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,Z2057,Z3010⟩,⟨⟨(R Z510 u66 66),Z4117,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1337 u94 94),Z2250,Z3517⟩,⟨(R u79 Z763 79),Z1516,Z2465,Z3817⟩,⟨Z941,(R u98 Z1839 98),(R (R u117 Z2752 117) u125 125),Z3948⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4061,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1215,(R Z2115 u109 109),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z548,Z4135,Z548,Z548⟩,Z1395,Z2270,Z3613⟩,⟨Z796,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2561 18) 34),Z3863⟩,⟨Z970,(R u98 Z1932 98),(R u127 Z2837 127),Z3986⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4078,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1234,(R u98 Z2160 98),Z3195⟩,⟨⟨Z599,Z4156,Z599,Z599⟩,Z1428,Z2341,Z3680⟩,⟨Z818,(R u98 Z1742 98),(R Z2645 u123 123),(R Z3908 u109 109)⟩,⟨(R Z1048 u53 53),Z2005,Z2897,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4031,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1126 u94 94),Z2042,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z443 65),Z4102,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1297 18),(R Z2222 u123 123),Z3355⟩,⟨Z671,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u127 Z2425 127),Z3769⟩,⟨(R u82 Z906 82),Z1799,Z2699,Z3933⟩⟩,⟨⟨⟨Z141,Z4048,Z141,Z141⟩,Z1190,Z2063,Z3017⟩,⟨⟨Z521,Z4122,Z521,Z521⟩,(R (R Z1364 u31 31) u59 59),Z2255,Z3539⟩,⟨(R (R u79 (R Z774 u71 71) 79) u95 95),(R (R Z1628 u31 31) u64 64),(R Z2482 u128 128),Z3829⟩,⟨Z951,Z1854,(R u117 Z2781 117),Z3952⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4065,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1222,(R u34 Z2128 34),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨(R u79 Z555 79),Z4140,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1401,(R u61 Z2282 61),Z3618⟩,⟨(R u79 Z806 79),(R u98 (R u65 Z1694 65) 98),(R u98 (R u82 Z2587 82) 98),Z3895⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),(R u127 (R u117 Z2846 117) 127),Z3991⟩⟩,⟨⟨⟨(R u7 Z358 7),Z4082,(R u7 Z358 7),(R u7 Z358 7)⟩,Z1262,(R (R Z2191 u47 47) u59 59),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨Z610,Z4164,Z610,Z610⟩,Z1433,Z2345,Z3688⟩,⟨Z822,Z1763,Z2653,Z3914⟩,⟨(R u117 Z1059 117),(R Z2009 u71 71),(R Z2906 u128 128),Z4014⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4035,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1156,Z2046,Z2992⟩,⟨⟨(R u65 Z450 65),Z4107,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1306 18),Z2228,Z3439⟩,⟨Z715,Z1501,Z2453,Z3787⟩,⟨(R u82 Z912 82),Z1824,(R u117 Z2733 117),Z3938⟩⟩,⟨⟨⟨Z176,Z4052,Z176,Z176⟩,Z1199,Z2076,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u79 Z539 79),(R Z4126 u109 109),(R u79 Z539 79),(R u79 Z539 79)⟩,Z1370,Z2259,Z3560⟩,⟨Z788,Z1649,(R Z2487 u128 128),Z3842⟩,⟨Z961,(R u117 Z1888 117),(R u117 Z2788 117),Z3958⟩⟩,⟨⟨⟨Z276,(R Z4069 u109 109),Z276,Z276⟩,Z1226,(R u34 Z2137 34),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z562,Z4147,Z562,Z562⟩,Z1411,Z2329,Z3635⟩,⟨(R u79 Z810 79),(R u98 Z1730 98),(R (R Z2619 u55 55) u59 59),Z3900⟩,⟨(R u82 Z1007 82),(R u98 Z1949 98),(R u127 Z2852 127),Z3996⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4086,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1268,Z2197,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z615,Z1439,Z2370,Z3721⟩,⟨(R u18 (R u1 Z836 1) 18),Z1779,Z2678,Z3918⟩,⟨(R u117 Z1069 117),Z2014,(R Z2911 u128 128),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4039,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1178 u71 71),Z2053,Z2998⟩,⟨⟨Z497,Z4112,Z497,Z497⟩,(R u82 Z1323 82),Z2233,Z3495⟩,⟨(R Z723 u94 94),Z1512,(R (R Z2460 u47 47) u64 64),Z3799⟩,⟨Z922,(R u98 Z1829 98),(R (R u117 Z2747 117) u125 125),Z3944⟩⟩,⟨⟨⟨Z187,Z4056,Z187,Z187⟩,Z1211,Z2094,Z3112⟩,⟨⟨(R u79 Z544 79),(R Z4131 u109 109),(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R Z1390 u95 95) u123 123),Z2266,Z3577⟩,⟨Z792,(R (R Z1657 u95 95) u128 128),Z2538,Z3858⟩,⟨Z965,(R u34 Z1910 34),Z2795,Z3982⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4073,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1230,(R u98 Z2152 98),(R u61 Z3183 61)⟩,⟨⟨Z590,Z4151,Z590,Z590⟩,Z1424,Z2333,Z3652⟩,⟨Z814,(R u98 Z1736 98),Z2630,Z3904⟩,⟨(R u82 Z1011 82),(R u7 Z1971 7),(R (R Z2883 u55 55) u64 64),Z4000⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4092,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1277,Z2205,Z3324⟩,⟨(R u79 Z645 79),Z1444,(R Z2376 u109 109),Z3756⟩,⟨(R u82 (R u65 Z862 65) 82),Z1789,Z2682,Z3924⟩,⟨(R u18 Z1083 18),Z2021,(R u61 Z2930 61),Z4022⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
