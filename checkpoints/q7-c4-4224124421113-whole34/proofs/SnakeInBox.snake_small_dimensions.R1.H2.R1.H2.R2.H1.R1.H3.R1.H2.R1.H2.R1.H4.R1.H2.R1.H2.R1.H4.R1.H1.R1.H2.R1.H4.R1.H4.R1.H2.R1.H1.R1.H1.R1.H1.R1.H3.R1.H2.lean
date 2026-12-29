import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2460556 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 3154468903) (lf 53332555817045) (lf 3187075)) (node (lf 114910844690577) (lf 102816351084699) (lf 1630362445917470794) (lf 128656685744206)) (node (lf 32437673615371) (lf 120410416455883) (lf 1693423836420964408) (lf 32437673615371)) (node (lf 88521223381137) (lf 132506252353737) (lf 3359035) (lf 88521223381137))) (node (node (lf 13356032135) (lf 132503030849681) (lf 121510733455517) (lf 86871082516496)) (node (lf 14161207443) (lf 139100906021021) (lf 13429734148749316948012) (lf 14161207443)) (node (lf 120407194820755) (lf 6241787981) (lf 1056863) (lf 120407194820755)) (node (lf 96218610196615) (lf 5973385299) (lf 3342667) (lf 96218610196615))) (node (node (lf 11476770955) (lf 4094107701) (lf 6376087583) (lf 102265050841116)) (node (lf 1237015) (lf 1630279) (lf 13577380161132188991568) (lf 1237015)) (node (lf 8117288054694580748428) (lf 5302214727) (lf 3350935) (lf 8117288054694580748428)) (node (lf 32438747504683) (lf 1728663) (lf 3440993) (lf 32438747504683))) (node (node (lf 3154370577) (lf 466997) (lf 876643) (lf 102266258800686)) (node (lf 84628054252200188107210772) (lf 15638012103) (lf 203417436438578) (lf 84628054252200188107210772)) (node (lf 18144022470681) (lf 62127843434513) (lf 3490079) (lf 18144022470681)) (node (lf 4094009387) (lf 50033349713947) (lf 3309933) (lf 4094009387)))) (node (node (node (lf 9799024774) (lf 11812593830) (lf 51133398294557) (lf 3416479)) (node (lf 936845490254913676) (lf 103366643761306) (lf 15839617226) (lf 128657491050586)) (node (lf 85231410240267290920763402) (lf 129206375243915) (lf 68727329366109) (lf 85231410240267290920763402)) (node (lf 725166411895472272) (lf 8855446076609906966728) (lf 3522875) (lf 725166411895472272))) (node (node (lf 110511187370119) (lf 1080961228892078224) (lf 139103322218709) (lf 128652524994576)) (node (lf 7748434236364146507923) (lf 1135011022429913260) (lf 132507057873101) (lf 7748434236364146507923)) (node (lf 120409073868947) (lf 14027432139) (lf 1056893) (lf 120409073868947)) (node (lf 1384489) (lf 16443416787) (lf 3490127) (lf 1384489))) (node (node (lf 13624500363) (lf 12148170901) (lf 106390194929471084095537184) (lf 123155772080156)) (node (lf 2080563219) (lf 13893181639) (lf 132507057856689) (lf 2080563219)) (node (lf 8117414157133615890572) (lf 114363102478534) (lf 3514795) (lf 8117414157133615890572)) (node (lf 58827026554891) (lf 6510288981) (lf 3359079) (lf 58827026554891))) (node (node (lf 5301854219) (lf 1531963) (lf 196819561267238) (lf 1523770)) (node (lf 6789122479188201341064) (lf 14027399305) (lf 958549) (lf 6789122479188201341064)) (node (lf 53328528793625) (lf 123709085573325) (lf 3326245) (lf 53328528793625)) (node (lf 7315365933) (lf 12765570287405265141786) (lf 3457393) (lf 7315365933)))) (node (node (node (lf 319495) (lf 62125695688749) (lf 68725987057741) (lf 3383707)) (node (lf 3422740499) (lf 33539064438813) (lf 1941613) (lf 131956428636256)) (node (lf 102815008792731) (lf 129207314768011) (lf 14020102025498287898684) (lf 102815008792731)) (node (lf 1482921) (lf 6107603027) (lf 3178821) (lf 1482921))) (node (node (lf 900812294115631238) (lf 483379) (lf 139103322218653) (lf 86871619387416)) (node (lf 99516071190675) (lf 516143) (lf 139104396091597) (lf 99516071190675)) (node (lf 8043618172539944263818) (lf 15906513101) (lf 1056865) (lf 8043618172539944263818)) (node (lf 11879653543) (lf 16443482325) (lf 3440987) (lf 11879653543))) (node (node (lf 86321394720907) (lf 12685058197) (lf 123709890961569) (lf 102265185058846)) (node (lf 87421443301511) (lf 113263121064070) (lf 132506990543024) (lf 87421443301511)) (node (lf 86441664369572614550798358) (lf 1712209) (lf 3244303) (lf 86441664369572614550798358)) (node (lf 129204361732267) (lf 14564368537) (lf 3506535) (lf 129204361732267))) (node (node (lf 5301985287) (lf 32439015923739) (lf 7584161865) (lf 1687630)) (node (lf 7969822190145161576584) (lf 8560262142083443769480) (lf 8389566517) (lf 7969822190145161576584)) (node (lf 53328528777233) (lf 132505178595529) (lf 3408175) (lf 53328528777233)) (node (lf 12685025453) (lf 120410684874907) (lf 3424627) (lf 12685025453)))) (node (node (node (lf 11208302727) (lf 97318524526737) (lf 123709890977997) (lf 3506559)) (node (lf 10403094675) (lf 103916399665309) (lf 68726792478797) (lf 138554572243056)) (node (lf 102814874558603) (lf 1679437) (lf 139104597278908) (lf 102814874558603)) (node (lf 3154452519) (lf 14295916691) (lf 3342661) (lf 3154452519))) (node (node (lf 352267) (lf 12081062034) (lf 6510338139) (lf 119856968712216)) (node (lf 99516339658901) (lf 1679561) (lf 1135037413930401964) (lf 99516339658901)) (node (lf 85837127663781805736280076) (lf 8707854109071898132620) (lf 3195139) (lf 85837127663781805736280076)) (node (lf 15637815465) (lf 1777863) (lf 3244381) (lf 15637815465))) (node (node (lf 918828892453707914) (lf 1396149973103820822) (lf 123709823844512) (lf 123155906297886)) (node (lf 10671546503) (lf 5973352521) (lf 7852417075) (lf 10671546503)) (node (lf 10738720922) (lf 53331750412361) (lf 3522841) (lf 10738720922)) (node (lf 129204361715851) (lf 123709622493337) (lf 3457387) (lf 129204361715851))) (node (node (lf 3288473613) (lf 11584834533905444192282) (lf 15638003880) (lf 1966192)) (node (lf 50029859676187) (lf 58829979639883) (lf 7852597305) (lf 50029859676187)) (node (lf 123705863954589) (lf 132505178595473) (lf 3408183) (lf 123705863954589)) (node (lf 15906218125) (lf 120960977551514) (lf 3424633) (lf 15906218125))))) (node (node (node (node (lf 1138823) (lf 11142112670088899674150) (lf 53332555817037) (lf 3219847)) (node (lf 792721505079361672) (lf 846779546229620890) (lf 1630362445917470762) (lf 131955220676686)) (node (lf 50031738740763) (lf 129206509478091) (lf 1693423836420833336) (lf 50031738740763)) (node (lf 123705863938201) (lf 123709085524113) (lf 3391803) (lf 123705863938201))) (node (node (lf 891803995751907463) (lf 132503030833297) (lf 139103053766861) (lf 102264245534736)) (node (lf 12013756563) (lf 139100905971869) (lf 13429788191944845393964) (lf 12013756563)) (node (lf 102815008776331) (lf 7315529805) (lf 1056831) (lf 102815008776331)) (node (lf 11678318759) (lf 7852433491) (lf 3457357) (lf 11678318759))) (node (node (lf 13624254603) (lf 7852171285) (lf 6375989279) (lf 1277980)) (node (lf 17044108140563) (lf 5302198343) (lf 13577380161132188991536) (lf 17044108140563)) (node (lf 8117414157133615939732) (lf 12322848423588720623686) (lf 3416479) (lf 8117414157133615939732)) (node (lf 58827026571307) (lf 1630359) (lf 3490145) (lf 58827026571307))) (node (node (lf 5301854225) (lf 466985) (lf 7047241767) (lf 1425454)) (node (lf 84628054252200188107210760) (lf 13490512009) (lf 203416228479026) (lf 84628054252200188107210760)) (node (lf 18144022470673) (lf 62128917192781) (lf 3522847) (lf 18144022470673)) (node (lf 3020251149) (lf 12765570287955625001034) (lf 3342701) (lf 3020251149)))) (node (node (node (lf 1105927) (lf 11745444006) (lf 51133398229021) (lf 3441021)) (node (lf 936845490254913672) (lf 102816283967642) (lf 15839617194) (lf 131956025983066)) (node (lf 85232590957988797898440714) (lf 129207314800843) (lf 14020102025498824900700) (lf 85232590957988797898440714)) (node (lf 1008894837687255184) (lf 8855378520966094717072) (lf 3178813) (lf 1008894837687255184))) (node (node (lf 92919001391241) (lf 1466419) (lf 123709890928797) (lf 131951059927056)) (node (lf 15944596496403) (lf 1135011022027194524) (lf 132507057873069) (lf 15944596496403)) (node (lf 120409073868939) (lf 14832738507) (lf 8658067569) (lf 120409073868939)) (node (lf 3825541159) (lf 14295916693) (lf 3162451) (lf 3825541159))) (node (node (lf 909820593553113227) (lf 16443154611) (lf 106390194929471084095471648) (lf 128653330300956)) (node (lf 2080563207) (lf 113812943986823) (lf 132507057660081) (lf 2080563207)) (node (lf 1302559) (lf 13960339658) (lf 3547567) (lf 1302559)) (node (lf 58827831861259) (lf 6510288969) (lf 3408231) (lf 58827831861259))) (node (node (lf 5301985291) (lf 33539064487979) (lf 196819158614054) (lf 113262180548666)) (node (lf 7969714099905612644488) (lf 15638143177) (lf 958517) (lf 7969714099905612644488)) (node (lf 53328528793617) (lf 132505178595533) (lf 3162411) (lf 53328528793617)) (node (lf 11879686315) (lf 121510733439179) (lf 3482023) (lf 11879686315)))) (node (node (node (lf 581639) (lf 26941189333009) (lf 68725987057693) (lf 3408255)) (node (lf 5570224147) (lf 68723570860077) (lf 68727060930667) (lf 138553498501216)) (node (lf 120407194837147) (lf 981897982156300426) (lf 139104127525053) (lf 120407194837147)) (node (lf 1482925) (lf 6107586579) (lf 3195205) (lf 1482925))) (node (node (lf 900812294652559497) (lf 417811) (lf 139103053717661) (lf 102264782405656)) (node (lf 117108257235091) (lf 516127) (lf 139104396091565) (lf 117108257235091)) (node (lf 8043618171440365453450) (lf 14027432077) (lf 8657969249) (lf 8043618171440365453450)) (node (lf 15637749927) (lf 14832803989) (lf 3473755) (lf 15637749927))) (node (node (lf 112709673787531) (lf 16443220149) (lf 123709890896033) (lf 1294366)) (node (lf 10671562903) (lf 1646665) (lf 132506722107568) (lf 10671562903)) (node (lf 88521357615255) (lf 53331750412365) (lf 3375377) (lf 88521357615255)) (node (lf 102815948431499) (lf 15101272265) (lf 3359083) (lf 102815948431499))) (node (node (lf 5301985311) (lf 11584834534455804051498) (lf 860233) (lf 1785946)) (node (lf 7969822190145161560200) (lf 1663051) (lf 139104664330421) (lf 7969822190145161560200)) (node (lf 53328528744465) (lf 114912858284177) (lf 3440943) (lf 53328528744465)) (node (lf 15906250925) (lf 120960977617098) (lf 3506547) (lf 15906250925)))) (node (node (node (lf 13355786375) (lf 132503030849709) (lf 139103322218715) (lf 3539327)) (node (lf 12013707411) (lf 139100906021045) (lf 68726792478765) (lf 12013707411)) (node (lf 120407060603019) (lf 5436448843) (lf 139104060407996) (lf 120407060603019)) (node (lf 335911) (lf 14698569875) (lf 3211591) (lf 335911))) (node (node (lf 614411) (lf 1482805) (lf 6510338127) (lf 128653061865496)) (node (lf 117108525703317) (lf 1745097) (lf 1135039063399170220) (lf 117108525703317)) (node (lf 121506572181645) (lf 1695823) (lf 3227907) (lf 121506572181645)) (node (lf 12416524425) (lf 1777815) (lf 3293533) (lf 12416524425))) (node (node (lf 2080514059) (lf 1396149973103722518) (lf 123709823778976) (lf 128653464518686)) (node (lf 1253401) (lf 5436416009) (lf 6644457523) (lf 1253401)) (node (lf 10738720918) (lf 62127843434569) (lf 3244315) (lf 10738720918)) (node (lf 129205167022219) (lf 123709622395033) (lf 3506539) (lf 129205167022219))) (node (node (lf 82209907429036952849055752) (lf 103916399648939) (lf 1925227) (lf 2064508)) (node (lf 50031738724379) (lf 50033081278475) (lf 7852466233) (lf 50031738724379)) (node (lf 88521357598865) (lf 132506252353741) (lf 3424567) (lf 88521357598865)) (node (lf 1433647) (lf 990912328639266970) (lf 3449251) (lf 1433647))))) (node (node (node (node (lf 1204359) (lf 97318524510375) (lf 68725987057755) (lf 3375485)) (node (lf 936836693155217544) (lf 103366643826858) (lf 1630361895557480490) (lf 138552290541646)) (node (lf 50031738707987) (lf 113813212455051) (lf 1693423835615526968) (lf 50031738707987)) (node (lf 123705863938193) (lf 132505178546321) (lf 3440955) (lf 123705863938193))) (node (node (lf 84122371432583) (lf 132503030800529) (lf 121510733389981) (lf 1179664)) (node (lf 14161240211) (lf 139100905906333) (lf 13429788193594314162220) (lf 14161240211)) (node (lf 120407194820747) (lf 7315628109) (lf 778303) (lf 120407194820747)) (node (lf 11275657350) (lf 6241820693) (lf 3408207) (lf 11275657350))) (node (node (lf 11476885643) (lf 12416622771) (lf 1843297) (lf 113260167282716)) (node (lf 1677910035) (lf 5302181895) (lf 13577380161132188794928) (lf 1677910035)) (node (lf 8117414157133615939724) (lf 114912858300615) (lf 3449251) (lf 8117414157133615939724)) (node (lf 58827831877675) (lf 118761350283414) (lf 3514795) (lf 58827831877675))) (node (node (lf 5301985297) (lf 466969) (lf 196819561496646) (lf 113261375242286)) (node (lf 84122774184073) (lf 14564335817) (lf 2007157) (lf 84122774184073)) (node (lf 53328528793629) (lf 62128917192777) (lf 3178789) (lf 53328528793629)) (node (lf 7315234859) (lf 12765570287955625000986) (lf 3375473) (lf 7315234859)))) (node (node (node (lf 4764803079) (lf 1450033) (lf 68725718605853) (lf 3539325)) (node (lf 7674638256168252833928) (lf 1548349) (lf 129758144315562) (lf 138553095848026)) (node (lf 87421711769747) (lf 120410416439435) (lf 14020102025498824900668) (lf 87421711769747)) (node (lf 160532187676712) (lf 8855446076609772716176) (lf 3350935) (lf 160532187676712))) (node (node (lf 110511187435657) (lf 434227) (lf 139103322218701) (lf 138548129792016)) (node (lf 10182981059645284720658) (lf 516155) (lf 139104127639757) (lf 10182981059645284720658)) (node (lf 8043492070650799079562) (lf 15906480331) (lf 8658067553) (lf 8043492070650799079562)) (node (lf 7046897705) (lf 14832836821) (lf 3359067) (lf 7046897705))) (node (node (lf 24740957921293) (lf 12685090997) (lf 106390194929471083827036192) (lf 138548935098396)) (node (lf 87421443301523) (lf 13490512007) (lf 132506990739664) (lf 87421443301523)) (node (lf 2214846487) (lf 13960339654) (lf 3383707) (lf 2214846487)) (node (lf 10994520702001000833034) (lf 6510288921) (lf 3424615) (lf 10994520702001000833034))) (node (node (lf 3154370567) (lf 33539064487963) (lf 1908841) (lf 128655343566906)) (node (lf 7969822190145161576596) (lf 14564270217) (lf 8389566549) (lf 7969822190145161576596)) (node (lf 18143888220177) (lf 114912858316945) (lf 3309867) (lf 18143888220177)) (node (lf 12684992683) (lf 121510733439131) (lf 3359091) (lf 12684992683)))) (node (node (node (lf 4764917767) (lf 62125695688721) (lf 105181121517887267174711324) (lf 3441023)) (node (lf 3422773267) (lf 68723570860061) (lf 62129722712141) (lf 131957099724906)) (node (lf 102814874558611) (lf 1053955576194228362) (lf 139104597410012) (lf 102814874558611)) (node (lf 12081004712) (lf 1522266157712302098) (lf 3227973) (lf 12081004712))) (node (node (lf 1138699) (lf 3959840787) (lf 139103053652125) (lf 1245208)) (node (lf 117108525670547) (lf 4228243487) (lf 1135039063399416012) (lf 117108525670547)) (node (lf 8043618172539877081226) (lf 15906611405) (lf 3162371) (lf 8043618172539877081226)) (node (lf 12416589993) (lf 16443416725) (lf 3490139) (lf 12416589993))) (node (node (lf 95118293082253) (lf 4228325415) (lf 123709622460577) (lf 113260301500446)) (node (lf 10268893319) (lf 5973286983) (lf 1085497268139327664) (lf 10268893319)) (node (lf 87971601793174) (lf 62127843434573) (lf 3178773) (lf 87971601793174)) (node (lf 102816082649227) (lf 15101272217) (lf 3391851) (lf 102816082649227))) (node (node (lf 9961593097067841011718) (lf 11584834534455804051482) (lf 860201) (lf 1835104)) (node (lf 1269787) (lf 50033081294923) (lf 16913440948) (lf 1269787)) (node (lf 88521357631641) (lf 132506252353743) (lf 3522863) (lf 88521357631641)) (node (lf 12684992653) (lf 990912328639266970) (lf 3252619) (lf 12684992653)))) (node (node (node (lf 11208417415) (lf 97318524493969) (lf 123709890977949) (lf 83572547584016)) (node (lf 10403111059) (lf 103916399599773) (lf 68727060930637) (lf 10403111059)) (node (lf 120409073885339) (lf 6241755211) (lf 1139544861982818492) (lf 120409073885339)) (node (lf 385063) (lf 119860996235410) (lf 3342663) (lf 385063))) (node (node (lf 5033517067) (lf 4094074931) (lf 6510338079) (lf 138548666662936)) (node (lf 954862087250813074) (lf 1745101) (lf 1974385) (lf 954862087250813074)) (node (lf 121508719730837) (lf 5436465227) (lf 3293443) (lf 121508719730837)) (node (lf 15637881001) (lf 1728711) (lf 3318163) (lf 15637881001))) (node (node (lf 3154255883) (lf 1396149972701069334) (lf 123709555343520) (lf 131951999451166)) (node (lf 13745439023113) (lf 14027399367) (lf 203417436569682) (lf 13745439023113)) (node (lf 10671571094) (lf 62128917192783) (lf 3375389) (lf 10671571094)) (node (lf 837765199746654346) (lf 1794139) (lf 3178861) (lf 837765199746654346))) (node (node (lf 114908697043081) (lf 103916399648923) (lf 59930565173291) (lf 119860592590926)) (node (lf 32437673615379) (lf 58829174300683) (lf 7047159865) (lf 32437673615379)) (node (lf 123705863954585) (lf 123709085556881) (lf 3473719) (lf 123705863954585)) (node (lf 3288719403) (lf 120410617757850) (lf 3506553) (lf 3288719403))))) (node (node (node (node (lf 1204363) (lf 11812593834) (lf 53332555816989) (lf 3391869)) (node (lf 936845489248239752) (lf 103366643826842) (lf 130307900137643) (lf 123159932829786)) (node (lf 50031738707979) (lf 120410282221707) (lf 2072701) (lf 50031738707979)) (node (lf 123705863905425) (lf 132506252353681) (lf 3473723) (lf 123705863905425))) (node (node (lf 110510650499207) (lf 797232803100295312) (lf 139103053766813) (lf 123154966773776)) (node (lf 14161436819) (lf 851282596235411612) (lf 139104396091627) (lf 14161436819)) (node (lf 120409073901723) (lf 100344827939109294114947084) (lf 210015311609918) (lf 120409073901723)) (node (lf 11678310534) (lf 14832804051) (lf 3440975) (lf 11678310534))) (node (node (lf 13624369291) (lf 12685058227) (lf 106390194929471084095537232) (lf 119857237147676)) (node (lf 2080579607) (lf 1468216364308684806) (lf 13577380161131920359472) (lf 2080579607)) (node (lf 8117414155484147122316) (lf 114363102478534) (lf 3482023) (lf 8117414155484147122316)) (node (lf 58827831894059) (lf 1777753) (lf 3539297) (lf 58827831894059))) (node (node (lf 3154370571) (lf 12416614568) (lf 196819561496614) (lf 128654538260526)) (node (lf 119307280490633) (lf 15638077641) (lf 1024117) (lf 119307280490633)) (node (lf 18144022437905) (lf 62128917192721) (lf 3309861) (lf 18144022437905)) (node (lf 7315267629) (lf 12765570287955624935450) (lf 3441009) (lf 7315267629)))) (node (node (node (lf 188423) (lf 26941189365777) (lf 68725987057749) (lf 3359103)) (node (lf 1812111379) (lf 68723570860085) (lf 15772237994) (lf 128657893703776)) (node (lf 87421711769739) (lf 129206509461643) (lf 14020102025498824769596) (lf 87421711769739)) (node (lf 1417385) (lf 1728595) (lf 3547567) (lf 1417385))) (node (node (lf 110512261177481) (lf 3959857203) (lf 123709890863261) (lf 85772107743256)) (node (lf 86321931657363) (lf 4228341791) (lf 139104127639725) (lf 86321931657363)) (node (lf 8043618172539944263826) (lf 14832771277) (lf 1056881) (lf 8043618172539944263826)) (node (lf 7046766601) (lf 16443449557) (lf 3391835) (lf 7046766601))) (node (node (lf 42333143965709) (lf 12416622741) (lf 106390194929469984315408416) (lf 95668115193886)) (node (lf 10268893331) (lf 13893165191) (lf 132506990739632) (lf 10268893331)) (node (lf 2080595991) (lf 13893189830) (lf 3211535) (lf 2080595991)) (node (lf 102816082665643) (lf 15101272277) (lf 3457383) (lf 102816082665643))) (node (node (lf 5301854215) (lf 33539064422427) (lf 925801) (lf 131953878499386)) (node (lf 7969822186296669536392) (lf 15638012041) (lf 8389566517) (lf 7969822186296669536392)) (node (lf 53328528777241) (lf 123709085573321) (lf 3359023) (lf 53328528777241)) (node (lf 15906218155) (lf 121510733373595) (lf 3391859) (lf 15906218155)))) (node (node (node (lf 4765048839) (lf 62125695639569) (lf 123709890978005) (lf 3473791)) (node (lf 5570453523) (lf 11658900734477227950124) (lf 62129722712109) (lf 138554169589866)) (node (lf 120407060603027) (lf 1053962173263995018) (lf 139104597409980) (lf 120407060603027)) (node (lf 1368103) (lf 14698586323) (lf 3293509) (lf 1368103))) (node (node (lf 221195) (lf 102816485367955) (lf 8265136760400524181660) (lf 113259898847256)) (node (lf 117110136283283) (lf 178126521466952) (lf 1080994218401956012) (lf 117110136283283)) (node (lf 85835946946058649289785356) (lf 15906480269) (lf 3187075) (lf 85835946946058649289785356)) (node (lf 11879653513) (lf 1777875) (lf 3539291) (lf 11879653513))) (node (node (lf 112710479126669) (lf 1396149973103820838) (lf 123709823844560) (lf 119857371365406)) (node (lf 10671546515) (lf 7047028807) (lf 7852548147) (lf 10671546515)) (node (lf 87971601793174) (lf 44535523155985) (lf 3375385) (lf 87971601793174)) (node (lf 129205167055019) (lf 14564270233) (lf 3441003) (lf 129205167055019))) (node (node (lf 9961593105863934033926) (lf 11584834534455803985946) (lf 132506789159081) (lf 1917034)) (node (lf 32437673631771) (lf 58829174317131) (lf 16443408564) (lf 32437673631771)) (node (lf 88521357631633) (lf 123709085573265) (lf 3359031) (lf 88521357631633)) (node (lf 15906349229) (lf 120960977617050) (lf 3375481) (lf 15906349229)))) (node (node (node (lf 13355901063) (lf 132503030849705) (lf 139103053766869) (lf 85771570872336)) (node (lf 12013723795) (lf 139100906021037) (lf 68727060930605) (lf 12013723795)) (node (lf 102815008776339) (lf 7315497035) (lf 1139544861982818492) (lf 102815008776339)) (node (lf 319495) (lf 1744981) (lf 3162443) (lf 319495))) (node (node (lf 10403029131) (lf 7852171315) (lf 6376087631) (lf 86871887822876)) (node (lf 954862087519248530) (lf 14228750536) (lf 62129722695729) (lf 954862087519248530)) (node (lf 6936696433977169445004) (lf 5436465223) (lf 3326211) (lf 6936696433977169445004)) (node (lf 1400875) (lf 14161600663) (lf 3375457) (lf 1400875))) (node (node (lf 5301739531) (lf 1515577) (lf 1013430876934635680) (lf 138549069316126)) (node (lf 48932092846103) (lf 14564270279) (lf 203417436569650) (lf 48932092846103)) (node (lf 1318945) (lf 53331750412305) (lf 3522845) (lf 1318945)) (node (lf 1053944578930204810) (lf 51133398278219) (lf 3244397) (lf 1053944578930204810))) (node (node (lf 114910844559501) (lf 103916399583387) (lf 59930564976683) (lf 123159127523406)) (node (lf 50029859659795) (lf 12175328513094859710474) (lf 1693423836420964440) (lf 50029859659795)) (node (lf 123705863954577) (lf 132505178579089) (lf 3522871) (lf 123705863954577)) (node (lf 3288719399) (lf 1810525) (lf 3539321) (lf 3288719399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a6e31282150cc5 0xd2a34ec2e5057d 0x131a34fc34f05ba 0xdb41a546a18d36) (w 0x1a962fd85f88d47 0x1a9e2fc85fb0bcd 0x1702354c3d7057d 0x1134355c5f90bf6)) (q (w 0x1abe23784fe8d5b 0x1ac62a6860f0a4d 0x183a359c6110b7d 0x149c2df86b58c22) (w 0x160235cc44d0d6f 0x1af62df86bb8c22 0x6342cb85bd0acd 0x151c2e746bf856e))) (q (q (w 0x17da361c46b0d83 0x1b1629386b58d6a 0xc2c1f946c78d5e 0x1b2e167834e8d93) (w 0xca434e46cd8012 0x1b46194834c8d9f 0x183c369c6110bc9 0xdb41b982be8dab)) (q (w 0x1aae35585028daf 0x177a36cc54b0ac5 0xadc25185950bea 0x1b6e0eb820a8947) (w 0xa2236ec19d0405 0x186429346df837e 0x149c2a5861a8c33 0xd322b1c5630dc3)))) (q (q (q (w 0x2740ac46e38582 0x3440ad46e582b6 0x1ba615986528dcf 0x195a350c46f0d41) (w 0x1962375c439087a 0x1bae37586870882 0x1432376c17f02b5 0xa3e29484f1051e)) (q (w 0x19d2278c21b040d 0x106c33d46ef8306 0x1332378c6730cea 0x129c24446f3894e) (w 0x19ec15086688deb 0x1be6069815a8def 0x1bee1ea80d301d5 0x170a37ec54d0c09))) (q (q (w 0xe0422e45c38b8a 0x16a62e285a88dff 0x22380c5450af5 0x1c1608b87038236) (w 0x16fc2d6c6110b59 0x1c2630485828e0f 0x1c2e08a81190011 0x1c36086810f0011)) (q (w 0x1c3e20c836f057d 0x15fa30ac6150a4d 0x10a415f46e18dc2 0xc041fc4711885a) (w 0xf4435447138846 0x1bee0be86fa8d53 0x4ba38ac3c3069d 0xafa097c131000e))))) (q (q (q (q (w 0x1c5e338813186d2 0x48438cc1250011 0x1a4c21c868c8e37 0x15d62a585748e3b) (w 0x158238fc423057d 0x105c15f45498a92 0x1c8609181588ac3 0x15a2391c591056d)) (q (w 0x55a2a0c18d0a82 0x7540044569819a 0x48c08f80088e4b 0x1ca6091815c8e4f) (w 0x1232395c2b10cc5 0x1aac227472d83ae 0x1cbe09081568d57 0xd322d7c6090b5d))) (q (q (w 0x1cce38887318592 0x2fa39ac5310ce9 0x4f612883b3027a 0x11a239bc30d07e5) (w 0x118432d473988de 0x1cf6230868e8e77 0x81a39fc73b087a 0xb9c23c474183aa)) (q (w 0x134a3a1c4d1099e 0x17a23a2c2e505d6 0x103434345e98a8e 0xe323a3c6490d26) (w 0x174a3a4c2bb057a 0x1d2e2fb86118c22 0x1a9e26086a70a09 0x56406880cd0e31)))) (q (q (q (w 0x834104474d82b6 0xa2405182388e9f 0x17ec2f84751850a 0xd3c19483168ea7) (w 0x1040414755869a 0x1b4e36985d28eaf 0x12e23acc491099d 0x1d6e26984cf0662)) (q (w 0x55a3aec2cf0699 0xef41a7475f82ea 0x19543b1c3fd0ec3 0x1d9621e843b0dd6) (w 0x13023b3c2cf0045 0x19742f2849308de 0xafc2f683710a9a 0xd441c7839709ba))) (q (q (w 0xb3c06a834d078a 0x1da635484e70a42 0x8c4328811d0515 0x121426f81bf0456) (w 0x17dc2a685d30bda 0x1da431883cd0a06 0xb3c1a782f30602 0x139c21d86550a42)) (q (w 0x1844302476b887a 0x124c28584810c23 0xb241a683710cba 0xfdc1ff8421057e) (w 0xc3418080090736 0x1dac382876505e6 0x10ec32a86eb0a42 0x17b23b5c43d09ce)))))) (q (q (q (q (q (w 0xa5426f850f0dfa 0x1aaa37ec5210462 0x18c41a883cd02de 0x14841678769069a) (w 0x10f4273843b0caa 0x6f417846ab8826 0x36406b8008837b 0xff40ae830d0ed3)) (q (w 0x124c23786a68edb 0x36438c46a78a42 0x1dbe0ad8159013a 0x1dc6122824d050d) (w 0x1db60ae83c10ed9 0x1a1e33f843f0d0d 0x15943b9c6010a69 0x7243bac18d0002))) (q (q (w 0x13a428141c38386 0x1dde1e685028393 0x197a3bcc6090bdd 0x14d4000477b89ce) (w 0x1c242e5477d8a6e 0x1e0600f834c8eff 0x4dc2b280ab0ef9 0x84c03c805d031a)) (q (w 0x1762928203041e 0x77a03cc4e709c1 0x82c104820f83d6 0x18d413286a68427) (w 0x1a9e33b867b0cf2 0x68c3b382e90065 0xf141e386a68347 0x62c1f8835106f2)))) (q (q (q (w 0xb3c3b7834f069a 0x484089800901b2 0xf12353c76d024a 0xd3c18083f10d52) (w 0x4940908009059e 0x1a9e35380d302ba 0x1a4a3c1c43b0ce1 0xfda3c2c6850876)) (q (w 0x1e0c33a4787824e 0x1e2e02483fc8f13 0x19f2353c6a70f11 0x19f634384390876) (w 0x8e2343c4390ce5 0x1a1c33a478d848e 0x1d52353c6a70f1f 0x18442424791859e))) (q (q (w 0xa2c14681bf0a1e 0x1b7a308c521050e 0x175c2878485051a 0x17c42a685450c0a) (w 0x184411584df0bda 0xfdc1fe83ff05e6 0x67412d45ed8a42 0x1b7e180834e8c23)) (q (w 0x104c0b785c1089d 0x1dac2fc863f0a8a 0x1aa431882650a06 0xd3c1a6830106a2) (w 0x1bac29083c70772 0x10f4273843b0caa 0xa34209850e889f 0x17b408e82850c7e))))) (q (q (q (q (w 0x148411582310ca2 0x82c32745c1887a 0xf12327c197033a 0x97423580c10582) (w 0x150c32785790b96 0x14942e084df0bde 0x19422e0c43d09ce 0x143c31f8129052a)) (q (w 0x1141ff87050012 0xd3c3b283f3059e 0x17040df848505e6 0x1bac29085d70c16) (w 0x10f4273843b0caa 0x99431845c1889e 0xf1418080d50d56 0x2431f82cf069e))) (q (q (w 0x17b4094811d0256 0x17c426f82310ca2 0x195437585c10a8a 0x113c21e84e70876) (w 0x1204249865c889f 0x151415f85d706e2 0xd342f882f30602 0xef41cb84dd069e)) (q (w 0x196c273844f071e 0x10ec21e86550cbe 0x1a9c375873f0cea 0x17061b882be889f) (w 0xe5c19a83470976 0x172e1fe83f9077a 0x182e292823104f1 0x182c2a5c54b0b11)))) (q (q (q (w 0x4a428586510c1a 0xb3c1f9800907fe 0x3d4022834f077a 0x12440f781bf0b96) (w 0xc2c244848f09ce 0x148437586550cbe 0x162621e843b089e 0xa542e5c4e70a1d)) (q (w 0x1b2c3c286450826 0x148409081130012 0x191a306c5890876 0x24286810d052a) (w 0x122416784e70922 0x183438e867d069e 0x162421c844f0a42 0x104c14a850e8c1b))) (q (q (w 0x99428146318a42 0xf140ba83c70c72 0x2406c82cf02b6 0xe3c3188647021a) (w 0x1c7433e84e709c2 0x8c42c484390a42 0x16042a686050bee 0x17c62c285450be2)) (q (w 0x1e1432284e70c61 0x18342f8830b0226 0x162421d844f008a 0x17c62c0854d0c0a) (w 0x19c2306c76d0c89 0x193e2c4843b0eda 0x193c06982650c71 0x17c40ae80c104b2))))))) (q (q (q (q (q (q (w 0x8c42c484390a4a 0x17c62c185430af2 0x2231cc2650eed 0x36406b83c10f16) (w 0x19cc353c58902ba 0x17c430580f50872 0x35c0ae45f1837e 0x2418586ca8d57)) (q (w 0x49c02281210cd6 0x162421d844f0d4e 0x1b322f8c6870be2 0x1aec30246a78242) (w 0xa5431886bb84ea 0x44c33586450462 0x139c32780f5024e 0x1494247830b0f0a))) (q (q (w 0x17c42c4843b089e 0x11c247444f8d0e 0x1aec2874589808a 0x113c33a45f1852a) (w 0x18c6185834e889f 0x193e1b38215098d 0x122a335c46f0a09 0x6fc10546bb894e)) (q (w 0x160412b8279032e 0x81a366c5250aee 0x6dc3b346eb83ae 0xa3428c471d8362) (w 0x160c31c827509ca 0x15e42a685430bee 0x1cfe29285210aee 0x8c17681b70065)))) (q (q (q (w 0x129c28a41b78772 0x1e2418586728ecb 0x5723b5c6750872 0x10f432940a18142) (w 0x49435347778cea 0x19d421d86710eda 0x1a9e3c787770ed6 0xfcc38fc41f0e3d)) (q (w 0x1e1638d83fc8ed7 0x5723c4c3bd059a 0xfda3c5c3ed0782 0xf123c9c4270e0a) (w 0x14623cac6a9019e 0xfda3cbc3ff09ca 0xb3c00447998252 0xb2438f87368f37))) (q (q (w 0x1e76186834f077a 0xd3c1f982c90e3d 0x1e862f585d88f3f 0x71c30584850b0e) (w 0x7bc0f982068f47 0x7b40f882068f4b 0x1ea63d2851b0f4f 0x6943d5c1b1040d)) (q (w 0x6c400e81a48f5b 0x1e7a3d7c2070416 0x1ec61a7879f877a 0x1ece10980450415) (w 0x1e3e227879f0f1d 0x107c2118789057d 0x113c3c7867d07e6 0x13da20fc3bd0eee))))) (q (q (q (q (w 0x146c28a878f84a6 0xaf43dac32d0f3f 0x113c33e831507de 0x1ed233ec0470d4e) (w 0x113c18b82bd0656 0x1dfc30547b58d4e 0x4843cd867c8eff 0x57420f80470f6a)) (q (w 0x9d220fc7770786 0x151c33085870462 0x77c26585d9040e 0x12440fb84b70902) (w 0xebc28c8515051a 0x149406c83c50d9e 0x1ddc09380f50d4e 0x19f41a68301089e))) (q (q (w 0x11c3da83ef07e2 0x484004841f05e6 0x161e3bb80470f6a 0x13ac04881c300b9) (w 0x15e4281825b04ae 0x6a42ae85f70ae2 0x188c0d1854d0a86 0x12041bc85d30baa)) (q (w 0xa3424881f7096e 0x18cc28c851504ca 0xf1c35486cf075e 0x1da40af800b078a) (w 0x1e8c320876f0012 0x14842c381fb033a 0x49c07a86a70a4a 0x113c3bb81130242)))) (q (q (q (w 0xfc433e834d0602 0xbcc02387b507de 0x81c333405d883e 0x95c0ef84cb033a) (w 0x99439f81f7096e 0xebc31d85190a2a 0x8c41e286a90d9e 0x1740d1c66d0ed2)) (q (w 0x49c07a86a70a4a 0xd34180844f0eee 0xfbc1f886750cfa 0x118420f80470f6a) (w 0x3d435385250346 0xc042278777024e 0xfc433a867d069a 0x107c02387b507de))) (q (q (w 0x6bc00681c280bb 0x121423582430156 0x38407186390a0a 0x155c2fb85d50b9e) (w 0x15f42a685430a8e 0x67412d85770af2 0x199423083cd04ca 0x1e4c30686810c6e)) (q (w 0x148421d86870eda 0xbcc353844f0a4a 0xf04060815902be 0x2402487af01a6) (w 0x1740ae80d901ae 0x1752006c6750eee 0xf041fe405d8c12 0xd3c3c140ab82ba)))))) (q (q (q (q (q (w 0x3633a841f001a 0x8e20d1c3710699 0x132c25b41a98496 0x3440668008835f) (w 0xebe1d8851a8487 0x167a20fc6010b55 0x105c387444f8c02 0x155e22c845d08d7)) (q (w 0xff22b8c37508ad 0x148433545878616 0x179c34d84c28b3f 0x17e42a685450d9a) (w 0x139424885010bee 0x16ae29085190a36 0x11bc2d584530e65 0x9d414682950cf6))) (q (q (w 0x149421f80fb0ce2 0x99412b45ab801a 0x29438c45d38a4a 0x19e22eac3f307f2) (w 0x740ae45d9899a 0x188e38d815c8c1b 0x18ce02380a50011 0x19cc31cc3f102b9)) (q (w 0x18ee221843f0ca6 0x1c5a2e6c5fb0b99 0xafa2fdc67106de 0x105c22b46418832) (w 0xa543214661879e 0x199e20b83f28ccb 0x11a433481bf0efd 0x11bc07a8727040e)))) (q (q (q (w 0x69c0d2815d0362 0x1c540cb83c50582 0x194c1e783750cf2 0x17ec33386730882) (w 0x841e246678676 0x17ec1e78667003a 0xeb415f46678676 0xd2c333800c8cd7)) (q (w 0x1dbc22883f28ccf 0x1e1400e8021078a 0x10fc32986750ce6 0x199c33884430876) (w 0x19f616483468ccf 0xd3a343c6710bf6 0x1d8433846a78042 0x199c1cb8673087e))) (q (q (w 0x19c42fd834a8d9f 0x146433d46cf8d9e 0x1384146829509ca 0x150c2c185ef04ea) (w 0x18d411885d30af2 0x44c0be86690c86 0x1dbc3c580f5024e 0x10fc32986730156)) (q (w 0x65c29286cf0886 0x2ae0068667071e 0x8c42c287010ba5 0x19d40be86350c16) (w 0x48433486730872 0x5740ad80f50e4e 0x6fc02480090ed2 0x13860558197040e))))) (q (q (q (q (w 0x19cc1808661057d 0x194c21e84410cea 0x69c0d281b109c2 0x8405583450592) (w 0x138601086228363 0x13820d3c7ad034d 0x10fc32986730786 0x6c60d886710886)) (q (w 0xf12270c12102b9 0xd342fd8399079e 0x10fc21c86710cea 0x6c43b484e10ce6) (w 0x2741fb45858012 0x17ec1e78417078a 0x19cc338839b069a 0x10f422084430cea))) (q (q (w 0x240d885850ca6 0x17be03286628b0b 0x2ac2c28049034d 0x16160c98228834f) (w 0x174c23384d70a01 0x15142bb85c90bf2 0x135e2f285e70a9a 0x172613281970a42)) (q (w 0x1a84263820d0dd5 0x5e431a81330b92 0x1104329815d0df6 0x1164339831708de) (w 0xf141cb83a70756 0xdd41bb83cf0cf2 0xc0d885210bf6 0x69c00c801d000a)))) (q (q (q (w 0x2ac19483510676 0x11f42614019801a 0xd32099c20308ce 0x176200cc1b10032) (w 0x17dc282859f08da 0xafc2bb832d0a9a 0xf3c1e984550ba6 0xf141328231078e)) (q (w 0x49c1f886350cd2 0x19cc3b7815d02fa 0x10ec21f86530cea 0x7400c86710886) (w 0x65c05581b1034e 0x19433840198a42 0x8241a686630157 0x641e281b708aa))) (q (q (w 0x5fc312871b02fa 0x69e0ae800d0ede 0x1940d8c20b0cc5 0x150c2c1860b037e) (w 0x4da032c0190af2 0x134148807b01ba 0x14d429b8565031a 0x65411d805f0002)) (q (w 0x83410f85530aba 0x82c104854d03a2 0x67406286630d9a 0x1942e982590336) (w 0xd44194838b062a 0xb341dc867108ae 0x99411881a7059e 0x190c31a800b0cd2)))))))) (q (q (q (q (q (q (q (w 0x1c6c1f781270c4a 0x5e40be80f5008e 0x1dbc0ae815f02fe 0x13600680190a4a) (w 0xd14164856108ad 0x17ea032c3010772 0x1941e2834d079e 0x13432984430ce2)) (q (w 0x11541a6404d801a 0x139c2f84065878a 0xffc38882310cf6 0xb2439384570cd2) (w 0x19416783b9068a 0x56c07a81790c86 0x1104338865302ba 0x14840268673087e))) (q (q (w 0x135a026c00d0a4a 0x82433186a1033a 0x1d9c13280330e3a 0x5740be86330c6a) (w 0x116423784410ca6 0xe5c1d386790ce6 0xdbc2fd837506ee 0x1484338834d06a2)) (q (w 0xedc1de800d0032 0xce026863b009a 0x133426881b908f1 0x19c421f8672809b) (w 0xf3c1e982be80cb 0x31616f82be80f7 0x175206ec07b0789 0xba422186530046)))) (q (q (q (w 0x1ec15f84570d0e 0x17ba0d3c0330032 0x194c09281270426 0xdf422184890c4a) (w 0x115c1fc85fb0662 0xa461cb8019076e 0x69a164c15b0ca5 0xfcc01983970522)) (q (w 0xd3a0d3c00d0066 0x10fc148c6710066 0x3720d3c1a70ce6 0x19d433984190f16) (w 0x110c21d843f0ca6 0x190206ec1a70522 0xd2c33841a7882e 0x19cc3c481a68523))) (q (q (w 0xcc221843f0ca6 0xa46019829101ba 0x37414883b908ad 0xcc1de83f28523) (w 0x1d3c263403381ba 0x16042a685e50d42 0x18d411882650b56 0x5f423786690c86)) (q (w 0x56c33c872702f2 0xddc1ba82cf02ba 0x10fc22086710ca6 0x6429080330ce6) (w 0xce148835101ba 0x105c33984410591 0xcc1978453057e 0xce06e829105ba))))) (q (q (q (q (w 0x19c432982cf0c45 0x10e421d843d0ce6 0xce06e80330cea 0x19da06ec22b0515) (w 0x11c1a5429188c2 0x15cc2e781328593 0x15342a285470bca 0x96c2bb857b0afa)) (q (w 0x1494290826508de 0x1da2099c215033a 0x1842478653061e 0x15342b78203037e) (w 0x19e410a86a10bca 0x14841bb83750c4a 0x7ec00680330a4a 0xff210ac351033a))) (q (q (w 0x1da406c871b0622 0x110c21f86530ce6 0xd321d5c0330782 0xf0c1d58671042a) (w 0x1bf433442158066 0xfbc27385ed0c86 0xf041ff86f1083a 0x118400684450066)) (q (w 0x35431a43ab8ce6 0x189433c80090266 0xfdc1bb8375013a 0x30418683ab08ae) (w 0xcc1dd83c1001a 0x10f633982150cee 0x10f41f98453068d 0xf0c00686730aae)))) (q (q (q (w 0x10f601983bb0782 0xdd431281330cf1 0x34c31a834d06ee 0x30421e84410ca6) (w 0x19dc01983c3001a 0xeac1fe4133842a 0x19cc06c871b07ee 0x19c4221843f0ca6)) (q (w 0xf0410a86770266 0xff403241338066 0x1ebc0248045069e 0xcc1e083c30ed2) (w 0x622032c1330cc6 0x1ecc004811d01aa 0x115c1fb8377013a 0xc2c18686770756))) (q (q (w 0x19cc3388557069e 0x19432984410886 0xf041dd81330cc6 0xcc00c800d0786) (w 0x6616f834c801b 0x145428c81f7096d 0x1961b781308067 0xadc00087730b21)) (q (w 0x4c61c082be813b 0x562099c12502b1 0xbc15f418982fe 0x7de1b3844c805f) (w 0xfda10ac41b0a31 0x140a1b7c3fd0656 0x11221d5c5270d6a 0x16bc309443d8d6e)))))) (q (q (q (q (q (w 0xbd417d809c8887 0xfcc023831485eb 0x92c27b42fb87ee 0x11640c2838a88fb) (w 0xe2e15e82bb08ae 0x138a26bc3350971 0x1202138c48504e2 0xabc0a845218926)) (q (w 0xf6415f45358206 0xdec098453787b6 0x13340f984d68263 0x94c142437b89a6) (w 0x3dc0a845438496 0x1ab428242af855e 0xf9a2a2c46f079a 0x1eac1054547880a))) (q (q (w 0x154e0bd815a8a9b 0x5422abc6e104b1 0xd7426045618ac6 0x15ce028804a8adf) (w 0x11222bbc3590899 0x158c29a4579879a 0x15ee30985268ac7 0x142c2c0c6070c12)) (q (w 0x1646202843c8b07 0x115a2ccc599056d 0xdd41a5459f86a2 0x12ec0f7848e8b57) (w 0x183c35984468b93 0x174e0c3845c8b9f 0x9e42eac54b0c35 0x163c2bf42798a4e)))) (q (q (q (w 0x176614a82748aff 0x112a2f3c57f04b9 0xcc422b45ed8e0e 0x1b5429345ef866a) (w 0x17e623784648be3 0xd2a2cac595056d 0xbcc24645fb861e 0x18260af845c8c0f)) (q (w 0xada305c10307cd 0x79c25145978b2e 0x183e30b85268947 0x16d22e7c5cf0a4d) (w 0x175429345b58b8a 0x122402483128b8b 0x3d40ae45d58916 0x17162e282748c27))) (q (q (w 0xf9230bc6b70895 0x119a221c5270886 0x17442fe850504aa 0x174629786ae84ab) (w 0x151a29ac4410a69 0x14cc0fb45478872 0xe2e215838a83ef 0x16420dbc3bb036d)) (q (w 0x14c42a243bb8872 0x14f629e80008a8b 0x229fc53f0001 0x14ec00045398a72) (w 0x14ee2b2818c8003 0xada0c6c5670319 0x168c19342b78b26 0x149e30d8526864f))))) (q (q (q (q (w 0x1562193c5eb064d 0x163c2af45598b1e 0x1596300856a8abf 0xada29cc6030a71) (w 0x17d400042b78c06 0x159e2fa85948003 0x14f22b5c5bd0b75 0x16f42cb453d8b7a)) (q (w 0x14fe2c6853e8b1f 0x6ba23ec3a908f9 0x14bc35041af8662 0xeee29683ba8b1b) (w 0x7cc0c7847909a5 0x3ec2ec45918972 0x11cc23a86be8b27 0x13162f884c48b2b))) (q (q (w 0x12e22cbc4b10099 0x168e26684d303e6 0x13022ddc10f02b1 0x61422d45bd8be2) (w 0x17ae217837d0bb3 0x13122f8c0d902b5 0xe3c1fb44c58926 0xbd61c982f48beb)) (q (w 0xf922fec5810a1d 0x1366287859309b2 0x17522c9c5c90911 0x163c2f045c9894e) (w 0x12860f484a10c03 0x11842e8874b0a41 0x49c1fc45d189ce 0x186e0be86f88c07)))) (q (q (q (w 0x13622c9c30b0b25 0x146a26cc40d01f6 0x11b4266425384a6 0x12040f284a48c47) (w 0x173a31dc4850c67 0x10d415f45cf86ba 0x15042f146418866 0xb8416e84cc8bc7)) (q (w 0x134417384ce8cc3 0x133e007853e85cf 0x1052333c32d0629 0x1c0a2dcc5670b72) (w 0x1a1e1f983f90736 0x130426383250945 0xc7424044a388de 0x188c232431d864a))) (q (q (w 0x1a8608e82868c47 0x1ab6145878d0511 0xbae17282eb0de5 0x1abe06a80cf0011) (w 0x1302359c13108b5 0xf3c22c449d893a 0xbcc1fc46b58d66 0x109421082be8d6f)) (q (w 0x1b3e0bb81588d9b 0x1a7236ac4a90911 0x133234ec3ad065e 0xa7c28d46e18952) (w 0x15940e644af895e 0x1d4c26e45658a76 0x57c0ad46fb8c2a 0xbd61c882f48dfb))))))) (q (q (q (q (q (q (w 0x1b82381c15f0109 0x31c0a846e18262 0xcd419683f28e0f 0x1c5625985168e1f) (w 0xd2a26cc29509b1 0x7bc0ee47178616 0x1c76179834e8e33 0x113e391844f05fd)) (q (w 0x1e7a39fc6cd07f1 0x1d2e15f84ad895a 0x1b5228ec47d0a39 0x2cc05446d58606) (w 0xade15b859a8167 0x166e23a819b08cd 0x1a8a3a7c32b0cd5 0xdac2e047618606))) (q (q (w 0x17061b8867c86d7 0x19f61a7804702b1 0x1646026832d0b21 0xb861a682e10b45) (w 0x18ea2d1c1cb0909 0x12c43cf43df87be 0xaf425b463b857a 0x131e23784c68ecf)) (q (w 0x1d2a362c6c50a09 0x16a42ed474b8e22 0x1dbe2a582768edb 0x223b9c0d902b9) (w 0x1140044777821a 0x1e0e14a85108eff 0x3f607e81010a7d 0x10be217842b057d)))) (q (q (q (w 0xa2a3c2c3230949 0x146a3c4c289048e 0xa8428d44298852 0x1e3611082068f17) (w 0x75c39684cb040d 0x484066815c8f27 0x15340d2820a8f37 0x1eae12385188f47)) (q (w 0x123c245832d0625 0x1ed61bb845a8f5b 0xd2c1a6832b0189 0xa8408a8142818b) (w 0x51404c81488f6f 0x1ee60d981a48133 0x28e14480a30509 0x82a3ddc1f109a1))) (q (q (w 0x5c431f47bd832e 0x188e36086228f7f 0x1d0a3e0c71f07ed 0x13823e1c18f0436) (w 0x27c00444e181ae 0x6940c781de813f 0x1e8c02282130f46 0x1cbe06b872e8f8b)) (q (w 0x1ab23e3c1e10ee9 0x1243d147c983aa 0x43c0aa47cb8696 0x55605780ec821f) (w 0x1c6624787190911 0x12323e6c0d702ad 0x3723e7c2f30922 0x376101825d037e))))) (q (q (q (q (w 0xe3215bc2b7058d 0x15d4101438d865e 0x1f4e11882568fa3 0x68a050c1210141) (w 0xdc417041218596 0x117421580648347 0xeb406242cb88b2 0x123a170c69d018b)) (q (w 0x1892196c48b065a 0x10ae33a865302d6 0x19c23eac4130891 0x14cc2b747d786ba) (w 0x19c403986528adf 0x101c2f683e68fb3 0x15b22f6c5250a46 0x81a0e6c1cd0a7a))) (q (q (w 0xe9c1ce456d84fe 0xec427b43a787da 0x6521f6c51b0a2e 0xd7c2f647a78f4e) (w 0x1ecc33147db85f2 0x5c60b887da8f67 0xa123edc0a707f9 0xa7c3a8424d849a)) (q (w 0xebe1d784f6853f 0x9323eec02901d5 0xebc27a424d848a 0x1014203864c875f) (w 0x19361e6862e89eb 0x1f323efc0450f5d 0x36439347e1821a 0x1f323f1c15b02b2)))) (q (q (q (w 0xdbc18a411f823e 0x104c346436f87fa 0x12da27ac4f50c8e 0x6841044647866a) (w 0x1eb60eb87ac8d1b 0x1b6a3e6c1d7091d 0x13d43a347e5803a 0x1d1e249865a89eb)) (q (w 0x191e28b86470a31 0xdf61be8383057d 0x6523f3c01d0411 0x10da10dc21f0436) (w 0x190419787110e3e 0x46c1fc43b18762 0xd7422544378622 0x1fae23784c28fd3))) (q (q (w 0x1d923f6c02d01d5 0x146a129c4a704a6 0x115a1d8c5170762 0x17424147ef8262) (w 0x1fce17c83e68fe3 0x16f23fac385057d 0x120a2dec52b0926 0xffc28d47f7838e)) (q (w 0x1fee02381348ff3 0x183a3fec3770695 0x1302361c4610d86 0xba401847ff8bca) (w 0xae429b86fe9003 0x6e40d982089007 0x68e15c81a28367 0x201615c83170d3d)))))) (q (q (q (q (q (w 0x13d2383c1610e0d 0x117227ac3ff07ee 0x19c29f480780f6 0x13cc15f48098b32) (w 0x6be0f981ae9017 0x182a1d3c0a5074d 0x14a42e544418882 0x6617280188b97)) (q (w 0x1f2a172c5330fd1 0x14bc363460b8006 0x95629182548d8f 0xb922e7c5330b9d) (w 0x1c3e442e58876 0x173e21d85ce8f93 0x128a3e5c2b90b91 0x7bc25b44a38a5e))) (q (q (w 0x42a880768fd3 0x1546230846680ef 0x1ee2406c30b0ec5 0xd7c31647b98042) (w 0xd7c322480f8d0a 0x7bc0ef48118c3e 0x12e20f7c4870092 0x77c10344b98572)) (q (w 0x11e625c84789027 0x190a25cc17f0c49 0x1240ee416f82de 0x1a7a0eec48b0912) (w 0xcb425d48158616 0xbe41f4432d8916 0x205e17c84848977 0x162278c1cf09e1)))) (q (q (q (w 0xebc38a4059866e 0x75c24543378966 0x1c562738698875f 0x28c14480470259) (w 0x206e23785009033 0x1f6e09487db050d 0x151a40ec11d07f1 0x148c2bc46078c0e)) (q (w 0xe9c28c45258a4a 0x1d9c27b457988fa 0x122a1f6c64707da 0x1d6a196c32d03e6) (w 0xbcc1fe447988f2 0x1d9e024834a87fb 0x160629485810b95 0xd2240fc23104b1))) (q (q (w 0x14c430b434987d6 0x208e29886b89043 0x204a3e9c2ad0fa5 0x40c31f48138006) (w 0x1f44293482581f6 0xab4295860e8fa3 0x80c01c87c6904f 0x171615685c48f8f)) (q (w 0x80a414c1d70a99 0x3440ae4203837e 0xcb6196820681a3 0x19e2415c0cd02b5) (w 0xd84262469b8d36 0xd8c24e482d8a56 0x1044207859886c7 0x20be188848e893b))))) (q (q (q (q (w 0x1b6a2bbc3cb0aed 0x9842a04831832e 0x20ce24f854184c6 0x1d8a086c10d0ad1) (w 0x10142254569861a 0xf241e582b6906b 0x20e6186834a906f 0x1ac241dc30b0b55)) (q (w 0x1dbc293483d855a 0x1d6623687588edf 0x117241fc37708b9 0x1d52420c37502fa) (w 0x82c3d180030042 0x144423f83e69087 0x14ac1b38834908b 0x211e065877c906b))) (q (q (w 0x1c7a424c3690a6d 0x19422b484b85ce 0x2b61d280ac909b 0xdf2427c37d08bd) (w 0x214622c845b07b2 0xd2a429c2310b89 0x206a1c6c69f071a 0x101c30b481b8a5e)) (q (w 0xcd415f4855855a 0x95a19ac4d10e8a 0x211a0ccc2630332 0x19c29e47458192) (w 0x129c268484780da 0x17661c385d890af 0x14ea19ac3ad0669 0x1c4422c453b8e8a)))) (q (q (q (w 0x123c022876290b3 0x1fd61bf87f490b7 0x21422f1c5e30949 0xeec3394851830e) (w 0x18c338485d8cf6 0xa2c0f682aa90bf 0x156c08542ab850e 0x18c33f410b8002)) (q (w 0x218610486628cff 0x7fe106819703fe 0x19e2431c219040d 0x19fc32c48658f1a) (w 0x17f620285fc8cff 0x19c2433c2650c69 0x2ac312433f867e 0x21a603086248157))) (q (q (w 0xe8418d806d1011 0xb641f283e70726 0x15ec30b843d0b5e 0x1ae21d0c0f9080e) (w 0x121c333480986ba 0x1df42ee44878092 0x143c19184a08bbb 0x15c04244a18a16)) (q (w 0x16bc18d83e68a1f 0x199e201857b0c2e 0x5120e9c1d30511 0x14096486b80aa) (w 0xa94435412d8006 0xce404c87fa854b 0x108405d81408673 0x1fee02880848843))))))))) (q (q (q (q (q (q (q (q (w 0x42219cc3390289 0xf92000c0010ab6 0x3aa084c3e705ea 0x1a0a1d6c3ad0766) (w 0x6521f2c6810926 0x2ec076455b8546 0xaa40fa814090d7 0xaa637b864283eb)) (q (w 0x190a1fdc3ff07f5 0x101c321486d82ca 0x21c60f5819490df 0x1f4a439c19d0aa1) (w 0x19fc3134875832e 0x5940b5861e8cff 0x21dc3df862090ef 0x18b4031865e8c43))) (q (q (w 0x1efe0b186488c5b 0x18da0b4c1690c69 0xf3430e4637879a 0x1124225863706be) (w 0x18de1e6863c8c3b 0x19c231ec3e50d09 0x129c0ee487780e6 0x21ee23786c490f3)) (q (w 0x173c35885090ffd 0x14261ae846f0d8e 0x1c62327c46f0c9d 0x124c2c147198616) (w 0x203c20988108fff 0x1660fc8058901f 0x9d20fcc1fb0d35 0xab413b4275855a)))) (q (q (q (w 0x9ce156827284ef 0x16ea086c1750219 0xacc383417782ee 0xd8e29583628567) (w 0x1faa21dc43b0aed 0x10e441a45778a5e 0x193e297864e8d37 0x9e219bc193066d)) (q (w 0x14b42fe4279855a 0x1c1e156876e8bfb 0xe8226cc2ad09b1 0xab440f43a18872) (w 0x10ee298843a8edf 0x1fca0ccc2b10331 0x14ac26247eb887e 0x10e621c85fc898b))) (q (q (w 0xe82084c43f0211 0x15dc34543a182ca 0x146431d880a887f 0x124c34745198e3e) (w 0x5de0bb80088bfb 0x10641be853708b9 0x1aca29bc851082e 0x1d0a1ecc45907b2)) (q (w 0x1efc32c447988f2 0xada310c6210c4e 0xb1a313c467002e 0x193432442c78b3a) (w 0xa5407b82748b3b 0x1926275859484eb 0x17e20b5c16b03ed 0x5a432941f78582))))) (q (q (q (q (w 0x1a2e0b986248c9b 0x10e2196c1d70659 0x1c2c32146b389ce 0x1c9c32981650e17) (w 0x1a2e345863482cb 0x1904152855b0285 0x3a238fc02b005a 0x1c7a3a1c0af0302)) (q (w 0x21b4329471f815e 0x1fce0ec882e8f7f 0x19ca405c181027d 0x109c1fb481190de) (w 0x19cc25d8670903f 0xefc1fa44bb8cee 0x165e2cb82be877f 0x21e435d81ed066d))) (q (q (w 0x12ae25587c2866f 0x1eaa289c5131095 0xb8c077424b8496 0xbc17842df85be) (w 0x104c321402f88ee 0x4a400442e38cf6 0x1af635e827685e3 0x205a3d5c81f0cf5)) (q (w 0x20be33887c388c2 0x20e241ac6730cee 0x754145483986f2 0x1b4e36984c09097) (w 0xdd41e783d30b2d 0x89e0eb82268b2f 0xfca436c39b0f31 0x198a437c2fb0622)))) (q (q (q (w 0x21f6245887983ae 0x1ea43fc30100f5 0x15c41e9804d0952 0x105c39882be8953) (w 0x206424744178832 0x67437187388833 0x1cc61e7874a8dc7 0x223a5c0d30aa5)) (q (w 0xb341e248198dce 0xd261a484569103 0x13340dc81eb044d 0x1e8a0dcc4d10916) (w 0x17d403c41eb83aa 0x17d600686b0844f 0x190c31a81610ca5 0x1ac606c809e82c3))) (q (q (w 0x19c432980630c49 0x98c0cd825a9107 0x22161a085f88337 0x197241ec00d1079) (w 0x3430b47478e8e 0x17f62fe86908c2f 0x174a348c2f90a41 0x14bc33c45d38706)) (q (w 0x344338556910f 0x1efe3df86748aaf 0x222605780cf01d5 0x19d2445c4a705cd) (w 0xf4c388468b8d16 0x223e294867a911b 0x1172448c21f0d19 0xf94241489387aa)))))) (q (q (q (q (q (w 0x1a4a1f2c6850d02 0x4443b945fd8bfa 0x80e10682028d0b 0x117230ac00d0c29) (w 0x16fa349c38302fe 0x3422148958bea 0x129c1d8804c8887 0x5460068150912f)) (q (w 0x1122226c00d0899 0x341f34449801a 0xf8e00683e287cf 0x111a225c00d0895) (w 0x341f44447801a 0xd0e006834287d3 0xaba21ec00d0879 0x342a242af801a))) (q (q (w 0xeae00683aa8a8b 0x15ea293c00d0a4d 0x3430c457b801a 0x183e006860e8c33) (w 0x158213cc00d04f1 0x3426c4561801a 0x1ae600686b889b3 0x1b0a2dec00d0b79)) (q (w 0x3437d46c3801a 0x1b1e00686c68df7 0x160a159c00d0565 0x342c04583801a) (w 0x171600685c48b03 0x208a416c00d1059 0x344104823801a 0x209e00688269043)))) (q (q (q (w 0x1312422c00d1089 0x3442a44c5801a 0x1f4600687d090ab 0x1c1a333c00d0ccd) (w 0x3430e4707801a 0x214e00688528c3b 0x1ffa43dc00d10f5 0x3428447ff801a)) (q (w 0x1f5600687d48a13 0x12ea362c00d0d89 0x3440444bb801a 0x158e00685629013) (w 0x198a006c00d02d5 0x5e4321416b840e 0x10660eb84189133 0x226e1a984030895))) (q (q (w 0xe961d2808f0139 0x542259c4b30f75 0x23e06180e1011e 0x30e075869d0119) (w 0x181203fc07f0291 0x71c13c47bb8bea 0x227e16883c4913b 0xd441ab84b908b9)) (q (w 0x12e62cf834286af 0x7cc114879308ad 0x75c396854d040e 0x180c33982f90cee) (w 0x174433c459f85e6 0x180e273867a8ba3 0x2262396c1d70f45 0x1e4e2028675081a))))) (q (q (q (q (w 0xd32450c2210cf1 0x12bc11448a388a6 0x75c375832d0a9a 0xdd41a7872b062e) (w 0xb3c451875d06d2 0x1c9c09381230ce2 0x1ba40bf82ad0cd2 0x79411f8564895f)) (q (w 0x120427184dd00be 0x1e843a9859b106a 0x11842d985b10d82 0x1eb42cf86770976) (w 0xf141c7872b0562 0x48c07a845308aa 0x19a439380d9024e 0x1ba40bf8625055a))) (q (q (w 0x192202fc4af0676 0x120428181c903ca 0x1e843528255106a 0x148c2d985b10b6a) (w 0x1b4a0e4c67708c2 0x19e4240836108de 0x19ec3cf84b10922 0x11840e487eb0f26)) (q (w 0x1ec33b831905f2 0x115c3d683c7079e 0x19cc09180f50a46 0xcec0bf8625024e) (w 0x1cac1568669095e 0x1ba40be805f10ce 0x7261d383c480bf 0x1c9c06c805f08a2)))) (q (q (q (w 0x17e15686690dd2 0x6fc25c876d1069 0x5f4104820b036e 0xbe4160833b02fe) (w 0x17c01086db0cee 0x49c33987270e56 0x12bc15686690dd2 0x8fe0df8834836f)) (q (w 0x1fac2d987a10416 0x1b6c33b81b707fe 0xcec395805f0042 0x19cc39380f5095e) (w 0xab433486e9024e 0x6de3b486e880bf 0x1f8c02f87c902ba 0x1cac15686690dd2))) (q (q (w 0x1f8c0a987c880bf 0x1cac15686690d62 0x1ba40ae82558dd2 0x18941ae88648633) (w 0x57c17c81710bda 0x3d4395805f0cea 0x44432182810fc6 0x1ba418c81270ce6)) (q (w 0x19da1d3c2ad0cd2 0xcec1d383cf8f5a 0x49c12a872b0e52 0x1ba415686690632) (w 0xd4417985ec84ab 0xb3c3ae83a7869e 0x190c33982550ce2 0x3d43938111024e))))))) (q (q (q (q (q (q (w 0x1ba43f1815f0632 0x17c33a82ad0cd2 0x190c1d3867284ab 0x44409382cf0eba) (w 0x1f8c0af80f50e4e 0x17c33a82ad0cd2 0xa640c543198dd2 0xa0c0f88081032a)) (q (w 0x7542a687410c16 0xc640ae80d3036e 0xab433487e30ce2 0x1ba412a872b00be) (w 0x57442581b683e3 0x95439582ad0cd2 0x149431a41b78dd2 0x18942d6874b0b7e))) (q (q (w 0x7c40af81710fd6 0x190c20387e301ea 0x6dc09386730222 0x19d415686690dd2) (w 0x48c09383cf00be 0x1cac0f8833b036e 0x17e15686690dd2 0x5c608180f90551)) (q (w 0xc4a0dbc5dd0949 0x1ccc2b841f18656 0x221c12ac3750b2e 0x1d42141c88f0e6a) (w 0x1d9c025424d849a 0x40c44c86528097 0xa0c33842a981f6 0x72c0e281b68627)))) (q (q (q (w 0x7a40f28276836f 0xcae03d87348633 0xcac1d3c42d0c75 0xcae4438735111e) (w 0xf3e218818508b1 0x5fe0bf869310b1 0x1faa04ec40b0139 0x5e422c442d87fe)) (q (w 0x8b42f141798862 0x120426f859b03ca 0x17343f58835063a 0x169c2d7805d0ef2) (w 0x145425c84e50b4a 0xcac141888f0a0e 0xbe41ee8887097a 0x16ca228c67708c2))) (q (q (w 0x1c443f583810c46 0x221c447845107fe 0xa5a228c67708c2 0x1dbc41a81e5047a) (w 0x1e84193813904b2 0x16dc2d9855f0afe 0xd5c027840b0fd6 0x14fc3be85990b16)) (q (w 0x18d4433803502da 0x35c06c80d30012 0xb1416183c50182 0xa0c28385230582) (w 0xe4c1c883dd071e 0x5fc31281790c86 0xbe4447832b0e6a 0x10b425c404f8cee))))) (q (q (q (q (w 0x12042ed85a90b6a 0x118402784510922 0x1724195867705f2 0x221c1ee8735074e) (w 0x6e2027c88f0506 0x129c24485c90652 0x21620dcc283111e 0x6fc356423d8dfe)) (q (w 0x96c2be87a1090a 0x243e48663033a 0x148c06080d701b2 0x6e433b846102ba) (w 0xaa4334817d10ce 0x223c39a817f047a 0x3d41ee88870656 0x13e02783e10373))) (q (q (w 0x10a415381ed0d75 0xca417d84a704a6 0xfcc3c387ef08ae 0x1cd433981790836) (w 0x7b61958283111e 0x7b212cc7af0cc5 0x13e443838f009e 0x65414d82310cd1)) (q (w 0x145c26684b308ee 0x118424084e30922 0x16cc3d0888f110e 0xbe41f185b10ea6) (w 0x114c3e58677009e 0x8f414183ff0e22 0x1cd4447832b110e 0x102c39142978ce6)))) (q (q (q (w 0xaa404e8000854f 0x25416282c3006e 0x138c1a183e907c6 0x176c3a985a90b6a) (w 0xbe423084810bae 0xd441cf86770922 0x115c3f787650a2a 0x8f4027814b052e)) (q (w 0x223c19588870e6a 0x6e41f440018ce6 0x118426e85f30b6a 0xa0c2e4867705f2) (w 0x221c39a83a7009e 0x42728673111e 0x7b41cb87ee8003 0x221c00083dd0836))) (q (q (w 0x639a888f0656 0x21c02c8041040d 0x134c268871105de 0xe1c1e7822108ae) (w 0x1cc03186630c4a 0xcac44787350ca6 0x61898001110e 0x1852027c4a70761)) (q (w 0x175202cc4df0ea6 0x74443140738572 0x2563dd850c810f 0x1c0a04ec0010c31) (w 0x10bc1ec41b9804a 0x152404e41d19006 0xdfc04641ed82a2 0xecc05f428380ae)))))) (q (q (q (q (q (w 0xa5e3d0860e817f 0x256249852b0129 0x3762ba857f01b9 0x112a154c0a70471) (w 0xf6c2e942c586ce 0xc9e42887110627 0xfa2194c0010be9 0x150c28b432b89b6)) (q (w 0x75c35d43438536 0x81e264820686af 0xeaa0e8c18303a1 0x80c35d426584ca) (w 0x101430b420390ae 0xdfe000852686cf 0x1dd21c9c1bf0919 0x9dc01c800f038a))) (q (q (w 0xab42bd87090ac2 0xd6c1aa859884ef 0xd6e000843c86ab 0xe9e29684130c2d) (w 0x160a1d5c0010c29 0xf4c39843cf89ce 0x402f857a87a7 0xa5e14b848487c3)) (q (w 0x20fc1ed874f0f69 0x5a433a43f38ffa 0x102e2f3852682d3 0x15ea14bc001052d) (w 0x8c413c44298002 0x1146185885a885b 0x1fb2014c02901dd 0xe2c1c441818302)))) (q (q (q (w 0x3b4176866a8713 0x45409f40e981d2 0x1fe040807e85db 0xcd2013c0270109) (w 0x118402c43358d3a 0x19340b4865880b3 0x197c3a384c28717 0x17c30c44538cba)) (q (w 0xc2424644858002 0x57c041842a891b 0x15ec23087f0895f 0xab615685628963) (w 0x8a2259c85f0c49 0x1b441a744b98996 0x402c86768993 0xa7e0c9829e80b3))) (q (q (w 0x133620d807b0fdd 0x12de3f4829f096d 0xbea26dc2cf0dbd 0xa226ec3c5059e) (w 0x207c3df402981aa 0x149606085528a47 0x18922a1c2a10d41 0x58e321865302c6)) (q (w 0x5a22afc2bd0dc1 0x14b43ea416981b6 0x108e211863a8ac7 0xb122b8c2b10db9) (w 0x1cdc43742c58a66 0x160e0c383f28afb 0x12d2254c3750951 0x14ac3ff44b5896e))))) (q (q (q (q (w 0xbe15d802e896f 0x1621c4c2bb0711 0x14cc284405980be 0x14ae00085568a13) (w 0x21ea15ac2b50741 0x14a41e743a18a5e 0x14a62998808879f 0xe22017c385005d)) (q (w 0x17c2954385857a 0xad629882b48713 0x1d7a01bc0370215 0x1b5c3ae410b8226) (w 0x13361cb84cc8a57 0x10f20ffc1ff0e71 0x652297c6b9101e 0xfc0a445338496))) (q (q (w 0x50a01fc135025e 0x101425b412f83ea 0x12de412870683eb 0x22222abc0cf0e85) (w 0x444a458b8d52 0x167e06780a88b2f 0x19ca01fc03f0285 0x12c22d2c4050e2e)) (q (w 0x169e02f84b18002 0x57443380c10c21 0xefc1a745a980be 0x1dcc2708009061a) (w 0x185c1ff87930ce6 0x5740af805f0002 0x3443cd8008877f 0xefe1a883be81a3)))) (q (q (q (w 0xe9c40987a90cf5 0xd341f783510102 0x190c0c58021069e 0x49c089871b0426) (w 0x16c633a815f00be 0x16ce1a587810c71 0x6bc1f5878b0315 0x84c33d834f0102)) (q (w 0x18341df801f0fce 0x242d9867502ba 0x1a9c10941af8142 0x240d7812707e2) (w 0xefc3d541af8142 0x1e1c23586750316 0x1e043f382130102 0x56406885870c1a))) (q (q (w 0x115426e418b82ba 0x13241a681530b62 0x84c010834f07de 0xf121dfc18b024e) (w 0x19d435c8455878e 0xd341a883bf02fa 0x17c00082130042 0x62c0a9815f024e)) (q (w 0x6fc35e844a82a7 0x19ec1058675052a 0xd4401083ff08d6 0x18c4364869f0ed6) (w 0x57c0a9830b0e2e 0x49c33480f50002 0x54e0c581130c86 0x7400f86310425)))))))) (q (q (q (q (q (q (q (w 0x49c0a9815b003b 0x138400441538316 0x131433d415382a6 0xdd41d486790066) (w 0xfac33b81af00ca 0xd3c2648631041a 0x574068801f0fce 0x242d9835100be)) (q (w 0x1b2a050c1530142 0x1c6c092815307e2 0x3442b480a081a3 0x1c6c092801c8143) (w 0x2840ac815b024e 0x2860b986b8803b 0x1b9433e80d90011 0x1143d140d182b6))) (q (q (w 0x1b94068801f0012 0x10b2022c15b02b2 0x54e33480d18002 0xffc20287650cf5) (w 0x65c0ce81b08317 0xefe3eb8678835f 0x112422683590939 0x86410e819487d7)) (q (w 0xbb605782ec89bb 0xddc1be83870709 0xe162f5880700f6 0x2112270c7b90699) (w 0x15ec25b86050b5e 0x19e225bc8250bea 0x183a263c001098e 0x16bc21445878002)))) (q (q (q (w 0x16c600086fa8853 0x93e078824f01d5 0x12022d9c1c70e0d 0x19dc17c860f0f42) (w 0x1ea2dbc0010ce6 0x189c232407b8abe 0xe5420283de88cb 0x25c20f85e108de)) (q (w 0x137c391858f08ca 0x1743bc85cd063a 0x118437d857b0c2a 0xf8a1cac53100be) (w 0xc8c24043df871e 0x6ac233431b8636 0x5bc33a41ab835a 0x71c2b8416f8c6a))) (q (q (w 0xc8e4188668835b 0x1b642bf853504b6 0x17c000852700be 0x31c222816910ce) (w 0x4401b441f8c6a 0x544047825b0ede 0x17fc36c85590afe 0x19ec27385630a06)) (q (w 0x422683510de6 0x11140b483cd00be 0x1dbc1914037818e 0x31c02f857f04b6) (w 0xdc38b83be811f 0x1134282835108da 0x19cc04785c70bfe 0x219c1e68001083e))))) (q (q (q (q (w 0xde31a844502d2 0xe92047c05f06fd 0x96c008806705b6 0x15fc0a880e301c2) (w 0xc8404786d90ab2 0x17c000844d0892 0x31c2228169079a 0x17c01b86630b2e)) (q (w 0xf8a008c8670c6a 0xea42da838f0316 0xafc1798619078a 0x13241a786730d52) (w 0x17c00081210c62 0x3343bf4037859e 0x154c0ac878d0dce 0x38618981a6819b))) (q (q (w 0x1694071c4a90ce9 0x54602f83cf07fe 0x5a61bb837503f1 0xe5400a84f904b5) (w 0x67443982d7056e 0x183c360833b0cee 0x100c20085270afe 0x17c30c85c3088e)) (q (w 0x5633a83510002 0xdac19b80b50f6d 0x128c00586790012 0xffc1a8833b056e) (w 0x21aa05ac47b0cf6 0x97c43386af0d52 0xb4c23982bf0d8a 0xd3c181830f016a)))) (q (q (q (w 0x183c2f481fb002a 0x100420286b902be 0x111c1ee88110806 0x18642e181690cea) (w 0xb041a8800100be 0x2d63bb8156802b 0x57c21586f90c69 0x19d431286b902e6)) (q (w 0x54263837506f2 0x430785e906a2 0x56160834d00be 0x55e3a581270b51) (w 0x1f4c12e852510cd 0x102415341698462 0x8cc08486430efa 0x19cc12b80f50222))) (q (q (w 0x1d2c0ab88670b52 0x2ac03881690cd2 0x674338806b0fb2 0x149c2bf86190b6a) (w 0x19d2055c05f0002 0xddc0af86790a8a 0x1d740ad835106f2 0x16a412d87270182)) (q (w 0x219c31a819d00be 0x34c2d441578e96 0x38c33c417382ba 0xf9c2c683ff1022) (w 0x17a418b82f306a2 0x13241a7834d0b6a 0x19cc16786190c1e 0x48c09387270222)))))) (q (q (q (q (q (w 0x15fc0ab817301ea 0x7ec02f8001011e 0x19d41f9886681c7 0x57c0a6816504b6) (w 0x1c2a088c65300be 0x18d42c18675056a 0x6740888561018e 0x17c33985270afe)) (q (w 0x18431280f50002 0x3243e341118ca6 0x7f40cc825d04c2 0x54c11887d310a6) (w 0x3d403681110cd2 0x15fc2ba8653033a 0x446000805f0a4e 0x97413081e10a75))) (q (q (w 0x1f4c429842d0332 0x149c2bf82310206 0xbfc2a386f68247 0x54e0df81c30512) (w 0x19dc10181510cf5 0x79c33c85a706f2 0x6340a987d10422 0xcec0ce826304c2)) (q (w 0x149c2ba86190b6a 0x19a4000805f0ce6 0x1bda0a9c53f0b42 0x8ac143828d0d66) (w 0xad4321815304ae 0x211c2c186750cce 0x53c064814d0c6a 0x1b4293857f018e)))) (q (q (q (w 0x48c33480610c4a 0x17c0ce867300ce 0x54437b414f8002 0x169c32183790cee) (w 0x8440f382b50cf2 0x211c2c1818d0cea 0x8cc43381fd050e 0x66c06e822b045a)) (q (w 0x19a40a7825d04b6 0x18403386250246 0x19cc293857f033a 0x194c088800100be) (w 0x100c1ef83c480cf 0xb5415b80d50d52 0x19d439c8011002a 0xde41bb839f0cf2))) (q (q (w 0xbcc03086250a56 0x13241a7834d062e 0x19c001800b059e 0x186430785b50d82) (w 0x67402f80010ce6 0x21ca008c33b0ca6 0xde433b867908de 0x56167875d0c62)) (q (w 0x11bc1a683790cf1 0x436188730582 0x1c62033c19d00be 0x19dc406858905e2) (w 0x21a40fd801500ce 0x4008860f0d82 0x463ec865300be 0x1b04161847308d1))))) (q (q (q (q (w 0x17c000860f0156 0x21ca00ac671033a 0x19e33b805909f2 0x56c38d815f10b9) (w 0xb0423484fd02e6 0xe3c33a83c5006e 0x19ec35480791082 0x1de40fd83370daa)) (q (w 0x97406088670af6 0x149c2bf87d300ce 0x430786c1033a 0x38c334823100be) (w 0x19d201bc011002a 0xdc33c864f0c36 0x1f4c43381690c4a 0x20f429385e50afe))) (q (q (w 0x4400a80e30cd2 0x4602f8001033a 0x16aa00ac35f0141 0xc0f540378b22) (w 0xc14029804a80cf 0x6442c2404b8592 0x116c424845880a7 0x17c29683668143)) (q (w 0x3760c283848157 0x38e40181a707b1 0xfa2088c4271039 0x16d407f85610126) (w 0x17c0f640ff8c32 0x53e28987648247 0x1c1a027c88b009d 0x413c41518002)))) (q (q (q (w 0x55e0e7829e82a7 0x5961a780490ea9 0x5a626984e10411 0x190a027c04f10ad) (w 0xbcc138417381f6 0x64614a85808317 0x1a4204ac4e70129 0x10a43f5419988c2)) (q (w 0x100420187228337 0x79e0af85f08387 0x7ae11e888d0d69 0xc2063c0c70c69) (w 0xf1407782df0036 0xc620d83f68037 0xa22077c0c10789 0x15340f6c7890f4e))) (q (q (w 0x19dc04a867883f3 0x57c29b41fd8cf6 0x1efc101c16102c6 0xf9c3e786768423) (w 0x19cc20684b70f06 0x16bc2fa86050422 0x1c1c0df805f0af6 0x58c193867b052a)) (q (w 0x194c07b87bf02c2 0x84633480010c86 0x102a11ec5f90cf1 0xac421682310402) (w 0x1e5c21e42018002 0x98600083cd04ca 0x1402131c00109fd 0x426042718002))))))) (q (q (q (q (q (q (w 0xa56000850a84f3 0x130a153c0010a21 0x428642b18002 0xade000844a856b) (w 0x20f2164c00109b1 0x436142d58002 0xb6e00085c485af 0x1f4216fc00110a9)) (q (w 0x425042f18002 0xc0e000861c85ff 0xab2182c00110a5 0x422142ad8002) (w 0xc4e000889a861f 0x114a13bc00104ed 0x429743178002 0xc8e000889c8643))) (q (q (w 0xfaa132c00104c9 0x42d943678002 0x560008014870b 0x2142000c00101fd) (w 0xc3c840e181c2 0xe56417867281ff 0x161c1d2c7a11069 0x82c36d81bf01fe)) (q (w 0xf663b9812700be 0xc742db81e50b29 0x15441ca83910fd6 0x19dc25d867108c2) (w 0x219c12b822d0ce6 0xf640cb80f50c36 0x1e84360809d0b6a 0x17c1d587010b0e)))) (q (q (q (w 0xf7e3b9812701fe 0x19d433888110fd5 0x2742da80f50ce6 0x49c34280ff07be) (w 0x4221f1c05f0ee6 0x192c34084070876 0xf7c1f1868f0d12 0x3d4342800b01fe)) (q (w 0x16fc06c815b02be 0x17c04e85b50652 0x12e204ec773024e 0xebc1a687a50102) (w 0x68404e86eb0f5a 0x49c00183d90042 0x27606c815b0ee6 0x36602f840d0335))) (q (q (w 0x2207fc09d0e4d 0x1f2407f86ab013a 0xd7c410409d81fe 0xc0ec87a281ff) (w 0x3fe07f86708213 0x49e02f84b10d01 0x26604c81350289 0x19b209ac46f0aa1)) (q (w 0x8c402c415b90e6 0x5de2f881768337 0xc8a0d0c8730ced 0x124415a43238462) (w 0x6462098190875f 0x5421ecc17d10cd 0xecc07443938726 0x39c42740e9857a))))) (q (q (q (q (w 0x39e016842f0176 0xece373870d02b1 0x28416583db085d 0xf5422c40a18306) (w 0x5ce0b9867287b7 0x2321efc02d0b15 0x22a1f1c22300aa 0x10ac1c5802d02be)) (q (w 0x6600c88768117 0x3041bf857f0c21 0x6407980eb04be 0x89433181950172) (w 0xf8c02f808b0442 0x1efc215838b005a 0x10ac15f87f502be 0x194c3df84350866))) (q (q (w 0x22e3f081768033 0x8e20bbc0310a45 0xa1c0a182490136 0xdfe10f81948137) (w 0x12c21f1c6650cf5 0x11741c543e98926 0x10c023814087d7 0x11e1f186688087)) (q (w 0x10e0af80430f7d 0xd22072c0e50ff5 0x542032c39700ca 0xbac3f74349837e) (w 0xa5a175c2bb0836 0xf8e23d805f0522 0x1ec21f9c7f509a1 0x92c11c44038616)))) (q (q (q (w 0x75c41481ec8497 0x2ce1cc80b283af 0x18d431281670ca5 0x19dc27381f482cf) (w 0x7b602f86730cf6 0xca20fac4870f3d 0x17c411432980be 0x1a43a281c2880f)) (q (w 0x17c411835b06b2 0x102610f84d286b3 0x60c44481bb01d9 0x1a520c1c0af07aa) (w 0x5f441541bb88c2 0xd6e02f835a8817 0x107e17c8633102d 0x95a12dc05f04b5))) (q (q (w 0x17c12e425780be 0xeee02f83ba84bb 0xeaa214c05f0b9d 0x17c2c343ab80be) (w 0x10ce02f85bc885b 0x16c216bc05f05ad 0x17c410443580be 0x110e02f86c6887b)) (q (w 0x20b2223c05f0b01 0x17c262444980be 0xbc602f82f08897 0xe8221cc05f0871) (w 0x17c28443a180be 0x114e02f8528889b 0xc3a22dc05f10b9 0x17c1e7430f80be)))))) (q (q (q (q (q (w 0xa5e02f8296879f 0xc821d3c05f074d 0x17c2db432180be 0x99602f826488e7) (w 0x200ac05f0029 0x17c04a400180be 0x98602f8260812b 0x3fa0c8c05f0321)) (q (w 0x17c1f440ff80be 0x17e02f81fc87d3 0x48a0fec3290c09 0x63c0d2449381ea) (w 0x6961828668831f 0x19c3b184510f89 0x197a001c30d0006 0x128632c863f074e))) (q (q (w 0x184314819d05ad 0xdac1cb876b0942 0x1a7c1a582c106a2 0x20e41a785ab0c42) (w 0x15a4092811b061a 0x186001866308a2 0x14fc23882c705ad 0xc8c337815b033a)) (q (w 0x9d43ce869682b7 0x56c336864b0462 0x152c2e6800f0192 0xcec04783ab0246) (w 0x198c08d80f5006a 0x4ac22880610006 0xc8c32842c78ad2 0x8cc12e42d78cb6)))) (q (q (q (w 0x19b4036819d02b6 0x1734047857f0402 0xb5c163814d0756 0xd419d845100c2) (w 0x4ac07a80030cc6 0x732001c569024a 0xbe440b848103ca 0x1861098662806b)) (q (w 0x1b62a886c10859 0x94a071c17d01c5 0xbf42d141258836 0x137405c880a829b) (w 0x80607a80d082b7 0x63e0ef818f0425 0x198a0efc46309bd 0x40c33442138dd6))) (q (q (w 0x10141e742538ce6 0xd641e48722858f 0x10aa16bc0690e8a 0x9412742198432) (w 0x57c390430d81aa 0xd660cb825c8647 0xdae1eb80d50fb9 0x190a228c3070e7d)) (q (w 0x6f20b6c62502da 0x15415f8195059a 0x117421541bd80ae 0x6e60f3815f0372) (w 0x59c22f8027085d 0x79c0af81b90716 0x79c0af83ea804f 0x10bc09d836a8373))))) (q (q (q (q (w 0x2ec0de413b88be 0x9418680f101d6 0x6e406a813b0856 0x9e0f3815f004e) (w 0x57c013845d0f7d 0x94287402783ce 0xf5435487bf0856 0x9e01381e702be)) (q (w 0x58409dc0dd02cd 0x9c0dec38b0373 0x10bc22c402783ce 0x59c215816307aa) (w 0x9c17481e702be 0xe2c06e8160859b 0x79c166802502c3 0xba60f381b8859b))) (q (q (w 0x1074217839d1101 0x3ac00280bb08b2 0x57c17483d501aa 0x2fc22c436b859a) (w 0xf5412780eb06d6 0x140af82e901aa 0x4433140bf859a 0x99c0da868d01d7)) (q (w 0x57c06a80f1061a 0x2fc215838b059a 0x139c22140d583ce 0x1a741e385150cf6) (w 0x1fd433c86a90662 0x10ac1c580d507a2 0xb360f38027017e 0xb32174c44d0ce9)))) (q (q (q (w 0xe2c06a83d10f1e 0x19ea166c1e7017e 0xcc41e3851b05d2 0x1b5c33887f50cf2) (w 0x1a74166842b07a2 0xe2c06a80270d52 0x252013c1e7017e 0x46c33b8145051a)) (q (w 0x1efc0af8051086e 0x9c34340bf8856 0xa340ad40d58f7e 0x15cc0df875704e6) (w 0x23c2a587d90cc6 0x144334815f0462 0xb43df80270012 0xc366842b0716))) (q (w 0x9c004811b01aa 0x1aa40c041458f7e 0x51406780af0d9a 0x1efc1c580d5084a) (w 0xd58856 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,409868250168680467),(1,14698537099),(6,12987016787981636984849),(8,47),(10,436897547668365329),(12,9335137991967364071457),(13,534853572365972554773314044048),(14,120410416210079),(19,1105953),(20,7969898764532966391943),(23,72845750544066088493457553),(24,1139534415481421978),(25,9335151511563212128460),(26,60149737269758787654810196241998233606),(27,76171219020331187833528520),(31,4462669911486872350414054800654482),(33,67707963380129261694312481),(34,113811198836895),(35,138550948626493),(37,936862535705043083),(38,132506990543048),(39,1139543212648005808),(41,131953543487632),(44,15704424498),(46,3416427),(47,138554573144124),(48,1053944578527281198),(50,8302021240249109831878),(51,12550791307),(54,7181500454),(57,1062978719307120841),(59,2877899250978227568646),(60,203418040418354),(61,1085496718383653081),(63,66498631664601462463430801),(67,129204361732241),(69,87971601817745),(71,432),(74,68727060914236),(76,4462669911486872350414054800588938),(77,8117414171977224265882),(78,12550791327),(79,98416425255046),(80,123708950945945),(81,103366643761299),(85,563003285842821152),(86,10183021592041931055122),(89,7859114700806605160595),(90,5903674262249538666630),(95,554663636600314717209772302369),(97,4482848325663525781442146834940040),(98,121510599196879),(99,10200801303),(102,8892118861434395500689),(104,3959767066),(106,8265127744403431211041),(108,4612167953620597448730),(110,15100780689),(112,123709756219537),(113,1085491219952558233),(114,515031419168469552435939123339),(115,68007981018575742270840969),(116,8154420248466060157078),(117,174),(119,118761350283287),(126,1842004685268148230),(127,927794855726546961),(132,15772016779),(133,986375740105891990),(134,87421711753363),(135,720663362091008139),(136,1139531115805499549),(143,102815075917971),(144,132505044328583),(145,17594266632214),(146,9335137998014946959541),(147,1053955569750753322),(150,981871590655615111),(151,623988277582909994478114914452),(152,132506252378321),(153,120407261962379),(154,196820165550118),(157,1013396788114292769),(158,121508719665298),(166,13355924648407215857675),(167,76473561187229983072297136),(168,32989308600346),(169,32438948806682),(170,65288783381671362860073107),(171,139100771705005),(176,86871620329505),(177,86871888756769),(178,1053962173465280683),(179,86871620321313),(180,1085481873298555055),(181,11812552750),(182,85771570913305),(183,123155772538913),(184,851248505401106459),(185,119857236893723),(187,9335038905074752634913),(188,1139534415279677597),(191,1139534415279677585),(192,65289410557456870878118033),(193,8301796027828255506579),(196,123705729695889),(197,916185044347716560333442605083),(198,222104838832168),(199,8633913992245505245318),(200,68725986779165),(204,13356005721448725045327),(205,15704424507),(208,196828285698095),(209,1135039612953682121),(210,12482740250),(211,123709890977992),(212,16443138194),(213,196819158507561),(214,1360145915297792047),(215,1392679),(216,11409866798),(217,15637799081),(219,2515296122368783587787465577086982),(220,123705662570529),(221,131957099724899),(222,10604445729),(225,1747449987975569480),(228,995414278193504406),(230,17531121683048928624328710),(232,132506251927705),(233,846779545893945483),(235,129205167055002),(238,1062978717159375020),(239,1666395640848334887),(245,139104395993248),(246,1135035763588472929),(247,130305752514731),(248,995415378242396298),(250,9335043409777113260203),(251,196825936961634),(252,102816082641050),(254,381),(255,196820165247025),(256,10402357290),(257,1013430323286081569),(259,1085497817961980074),(263,1053944579265749130),(264,102265185861665),(265,129205167063086),(266,1139544861244612796),(268,8264938578374802260001),(269,132503232192687),(275,13651581526869948735538),(286,196828688302150),(287,1630431722599989419),(289,87421443301514),(293,139102986330258),(294,103366643884202),(295,7969808679346279465096),(297,119859249930267),(298,139104395993295),(299,170428060811302),(300,11409743918),(301,170428060712982),(302,170427658059798),(304,1139514066327568409),(305,206715971502168),(306,7785349145),(312,206715971502136),(313,1414163272303001642),(314,11585118260681968443421),(315,2170366398229017461856369264246802),(316,1657386792527921232),(321,72845344589573134576918664),(327,1711436585125765173),(328,1917027),(330,1711436585663037532),(331,58830449360938),(335,139100771688618),(338,76472675437228434505547921),(339,1711436585126035516),(340,14161445043),(341,9298001285247925452954),(342,409860003831472150),(343,10551803340134145040406),(344,1657386792527921200),(345,1288046537804562457),(346,1711436585663037500),(347,1585320401323032608),(354,12987016787981905428497),(355,68726725288027),(356,114860719424487787185266717),(357,1013428677307007133),(362,3383355),(363,240187873598687882946510315543),(365,32989308665882),(367,3579078221850168524829),(368,14832836815),(369,138548934877277),(370,12987016787981905813536),(371,132506990485680),(373,9335137998014946959561),(374,56826413324833400894414988),(376,26391433527334),(378,3357681263619953197062),(381,8634067138824709456076),(383,7707625169460437423097580949741640),(385,106393072869272050417238048),(386,4027015194),(391,50583642456090),(393,12986944727088460570656),(395,911200040096166688525549699102),(396,1414190210337841178),(397,1630361895557537869),(398,1630361895557636173),(400,76169927396920719559032864),(401,102815008645153),(403,139103321661585),(404,413),(405,12765592805402864934938),(406,1135039063264813231),(410,132505983983792),(411,1139543212647989422),(412,321263112565330333312722423503567937839244),(415,13825089607),(417,1139540460647653546),(420,94012271190042),(426,1837530776011939919),(427,1139543212647997615),(428,170435509895190),(429,53332488683552),(433,13577366650333038387277),(435,123323420671523352985853984),(439,8634062630277010899082),(445,9298244509318241820880),(446,123709286916241),(447,1085466478122492076),(450,481918149437284378),(452,10200956950),(453,123155906756641),(454,8855446083207043825808),(457,8707921659758041849882),(458,1630422925700849706),(464,7584022584),(466,1914158499124330538),(467,563003285104230429),(469,420),(470,8154420235271450837128),(471,1711498158918238268),(472,1139540462124204220),(473,87971601817753),(477,563003285842886688),(479,131955220553809),(487,8389492828),(489,139103993340121),(492,123705863954489),(493,123709823385753),(495,61662633112125981460684945),(496,416),(497,7181254698),(498,896344759624742151614636867626),(499,1558296054712582170),(500,68727060914218),(502,9335133493863080427692),(505,1085497266796888209),(509,986403780672307293),(510,120410617364555),(513,139103993290959),(515,53332220182560),(516,1085495067505189033),(517,123705729687699),(523,1013431426891776207),(524,71032435529555147406688412),(527,7383693401798483610300884095459404),(528,66196547657538609962229900),(529,139104395944141),(532,508960090381549647),(533,123155906691105),(534,424),(537,563012083009781840),(538,7785431122),(540,563013731606028348),(541,1585320400450560032),(542,53332488618016),(543,13577884622014814830640),(544,12765561280205473407007),(545,7785554008),(547,8389361724),(548,4612194984014454849553),(549,563012083009585200),(551,32039633624114613744893962),(552,8080597252170094690443),(553,508960090113040416),(554,115462009700441),(557,1135026959375073312),(562,108202698219675590928728136),(565,1013431426891784399),(569,1053962166820683855),(572,9298244509314483323048),(574,16443400371),(578,428),(579,130305953980587),(582,1062978718434410635),(585,85214298890262),(590,1837537373954220104),(592,76170591488721168286089246),(593,911161349783889529181959749704),(597,132506923163821),(598,1139539913106686157),(599,8264934065427111280673),(601,13825605663),(602,1080994218401956027),(614,9335137992516986101964),(615,224851671531530),(619,1135037413930541228),(621,120410416455815),(622,98967926202513),(632,132503701938349),(634,9298167934925336166493),(649,9335137990317962666160),(652,9335137989217175961781),(654,9335115471769533120691),(656,13356005721448725102666),(665,1139531664017686696),(668,216055242899462),(669,1918659564041710788618),(670,222652312666118),(671,224851335921670),(672,27447992364),(673,1139531114798792861),(676,3514655),(677,3547451),(678,11745444009),(683,6789108968389117878408),(685,1139514621117661341),(690,17531343052985563827470346),(691,218258695880776),(693,3318109),(694,851283145722814619),(695,13577312604388730871887),(698,3547439),(699,202317723697200),(700,1139526716819398811),(702,990912328639283339),(703,3547447),(708,15771852939),(709,7526992244335807979656),(713,9298240006267497734348),(714,472924145462968364),(716,224306009833544),(717,24025776169),(718,1008892088639234076),(719,7748434236364347834515),(723,7248633898),(725,132506252337354),(726,3383643),(730,3514715),(732,37480131907821365445066780),(733,87971601817739),(736,132505044336841),(740,9335137998014477091020),(741,208915598639164),(742,3449191),(744,1080932637227024458),(746,1062978719307120844),(748,1085491220019650705),(753,37480832969660159670714408),(756,3481969),(759,130307229155533),(764,196820165476422),(765,129206576603275),(766,9298240005718076661856),(768,200666509836360),(769,2064501),(771,856725842479575808657630912538),(772,123709555343393),(773,114363102257291),(777,10671538203),(781,15100797081),(790,1134993977180651599),(792,129207314800838),(795,1134990677303369817),(797,139104395952333),(798,9298240005716868702286),(800,139103053611165),(803,9335151511563211866284),(807,1657386791789256721),(816,132506990485703),(831,1008919576833032288),(837,123155504037921),(845,106390084321065885076029457),(846,14832836817),(849,113813212446865),(852,14564294809),(854,102815746965650),(855,10268893322),(859,120960977158219),(861,139104396075178),(863,3099395317540793450536),(864,3481959),(870,121510733349021),(871,87421711761553),(875,116562259992721),(881,1612403029700386863),(883,87971601784967),(886,123705729663121),(887,88521223381088),(888,121504357154906),(890,139104396075210),(892,10738720921),(894,10671538209),(896,3449143),(898,120407060603014),(903,130306826453197),(904,139103322218696),(905,1139531116141191322),(906,138554572185712),(907,129207314809039),(910,13893156939),(911,626446022704158281875865084041),(913,213310893555784),(914,842269349062525062),(918,129205167054982),(919,120407261962387),(924,196820165247014),(925,128653464461342),(926,128657893646432),(930,213857092165642),(932,1080987070167130256),(933,10671562897),(934,120407261962393),(936,103366643843242),(937,3449203),(938,1053962173465280650),(939,6494024117452704669832),(940,132502963200105),(941,9298244509318241452204),(942,13960339591),(944,129206509478033),(945,120410416431258),(947,114363102224523),(948,10671546506),(951,170428262187030),(952,102816753819802),(954,1918659564040838266886),(956,3416435),(957,138549069258782),(958,213856219643910),(962,13429788193594314203180),(964,102816485294234),(966,132502896590993),(970,945868085222645907),(972,990912328639144083),(975,139104060408020),(976,3481963),(977,11745443974),(982,8670951612624504479882),(985,1053944578527420462),(986,1013430876330262673),(990,11745443879),(991,123155906789409),(992,1139531116342476954),(993,1630361895087759402),(996,102816082509963),(998,129206173786287),(999,129204025663563),(1001,170428262187046),(1004,13825720367),(1005,986399381686542483),(1007,96217670541451),(1008,87971601817747),(1010,1058448728514551943),(1013,12765628834750780792858),(1015,1085491220020134100),(1017,129207314538635),(1018,132505379938449),(1019,13355929156955920621615),(1020,139104060145757),(1021,7674566196924947456136),(1024,941344690761965702),(1026,1053962173465305226),(1032,119857237205085),(1034,129207314800841),(1036,720663361822539914),(1037,206715971575864),(1039,1139531116342124698),(1043,233104854622267),(1044,129205167055017),(1049,1842040974655463481),(1050,1630431722599989290),(1051,3579069213552543326214),(1053,1085496717913841871),(1055,1013428677307007121),(1057,1053962173465092266),(1062,1013430876934668495),(1064,123709823328401),(1071,13824679953),(1072,11812519982),(1075,1245241),(1078,120960977428627),(1080,98967926169768),(1081,196819762872367),(1082,170435509968952),(1084,129205167022126),(1086,129758144192558),(1087,1013430327245922507),(1089,13825720464),(1090,1612350795582922827),(1092,7969714102104837218440),(1093,1139543212648112304),(1096,132502896582791),(1097,123709018079385),(1099,1139543212648104124),(1103,7969939309027394764934),(1104,97318524297328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2460556,get4 s2460556 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2460556 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6c08b81770cf5 0xf0407841178f7e 0x6540168083036a 0x2ec15286a9057e) (w 0x46c183857d0172 0x2421380510086 0x9c0af81170cf6 0x35421587bf0716)) (q (w 0x83422586788087 0x21404183510fea 0x108433b82bf005a 0x57c0288311060e) (w 0x20e21587bf0716 0x45e21283df0d99 0x45c0a18247025d 0x24057839b0b3e))) (q (q (w 0xe2c013815f0106 0x1c14283842b0f7e 0x9c3df80d50086 0x20e01380088087) (w 0x10c20e815f07b5 0x10c10180430276 0x57c39780828087 0x57c09940d58086)) (q (w 0xc12021c04301aa 0x1be40b740d5808e 0x57c045411782be 0x1da437e408b822e) (w 0x43c01380b48237 0x22c0af868b01a6 0x5b431a408b822e 0x1f8404140b58c36)))) (q (q (q (w 0x2d40af85bb02be 0x1f7c0ac40838116 0x46c075815f0dda 0x842041c08b0106) (w 0x2002045c08301ba 0x57c06788890306 0x220a05ac3d5004e 0x1c7a045c0830116)) (q (w 0xb42069c889014a 0x227a075c2dd004e 0xafc1978141014a 0x57c444818100fa) (w 0x29605780cf004e 0xccc0a4828d0349 0x2bc05286a90d3a 0x94c3df838b02be))) (q (q (w 0x22c21586530086 0x2e427b40a58106 0x19ec146803f0a3e 0x57c2148405034a) (w 0x94c33a86730f7e 0xe2c1e386530086 0x19c43fa86790106 0xcc434e842b014a)) (q (w 0x20c045838b0d52 0xf140df8258821f 0x3ac1ce80d10022 0x94c33480a5021e) (w 0x29604186530086 0xffc2c487eb0ced 0x1c028803f027e 0x19cc21587bf02be))))) (q (q (q (q (w 0x3ae04186710086 0x3ac00483990f29 0x12140d285b5051a 0x10c129802705a2) (w 0x2ec15e82bb0ca6 0x29404187bf0716 0x181c0f6408b8116 0x29633a86730cf6)) (q (w 0xfc0a4807d0b15 0x12440df80a50c82 0x69413c80d1051a 0x12142f285b508de) (w 0x194c12986790652 0x19a41a8804302be 0x1b5c05d837306f2 0xe2c215836d0f7e))) (q (q (w 0x58a01fc0830116 0xfc1bb81670142 0x10aa01fc0830116 0x1f60af81671126) (w 0x1e32045c03f0c11 0x167a052c04d03de 0x3b41cc82450402 0x243b080b9057e)) (q (w 0x1d9c357820f10e2 0x824105821d037e 0x19a43df802702be 0x65c01f808300fa) (w 0xb0405286790e72 0xeac2e6834b069a 0x20c045803f00fa 0x97c0ce87d2814b)))) (q (q (q (w 0x57c06780af01da 0x8340d640eb8cc6 0x17ec087c0890cee 0x198c075800900a2) (w 0x23c2ba857f014a 0xfc03e802702be 0x20c04586690f7e 0x1fec2c58008814b)) (q (w 0x1efc05282b9005a 0x1f4013815f0116 0x43a045c083007e 0x198c04785750ec2) (w 0xafc02b866902be 0xfc03e83d707a2 0x20c04583d50f7e 0xa8c2e8867a814b))) (q (q (w 0x88410c8099032a 0x31433b82f30056 0x1d8435180850112 0x10c0af804b014a) (w 0xf4415f8057078e 0x1efc01f807d07ae 0x584041808b07aa 0x12e01f808300fa)) (q (w 0x224a03ec0830379 0x1f401f808582be 0x26616386748117 0xc2400486af02a9) (w 0x26424884890baa 0x9c0af881b04be 0x17dc33987bf00fa 0x139c02580430652)))))) (q (q (q (q (q (w 0x132052c0830116 0xfc052867900e6 0x12c33d80990922 0x1ce04580430ce6) (w 0x137c13584390ce9 0x17433b84610f86 0x29627383e10ef2 0x1354110822303b9)) (q (w 0x98c221846d0cf2 0x10ac01f8073078e 0x264052849109ce 0x19c419485f70cf6) (w 0x19a402186730096 0x1afa039c0830116 0x166c26f84eb09d2 0x125c2fc82c30462))) (q (q (w 0xeac2e68461092a 0xb4406983c4814b 0xc2415c80090d5e 0x9c0af84890baa) (w 0x1202062c42b0f7e 0x29623082f9014a 0x314248856f0ce9 0x19cc23780a50cee)) (q (w 0x1de402e83290bca 0x19a4039867107c2 0x20c025807d0116 0x132052c6790086) (w 0x1204248879f0576 0x172433b846105f2 0x17433980190c76 0x22200cc67107c2)))) (q (q (q (w 0x198c19c82a309ba 0x1f0c24081c70922 0x57c33b846105f2 0x15c33886730cd2) (w 0x190425687bf0856 0x2941e883d70d52 0xf8402e80730032 0x20c021808b0f7e)) (q (w 0x6603e804b007e 0x3c201fc2210cc5 0x10e015808d036a 0x12e05c8299027d) (w 0xbb4004811903a5 0x9c0af8055053a 0x10ac3df838b0032 0x1ce144801880ab))) (q (q (w 0x26203ec2250505 0x114424686730922 0x1f433c80950cee 0x4640af83d70d52) (w 0xe2c02a81950056 0xa8433d828d0856 0xad2041c7bf0032 0x19dc246849103fa)) (q (w 0x1f433c84e7012a 0x1540ca838b0056 0x19ec0af87bf0856 0x3cc0da84ae80fb) (w 0x10ac1c5802b02be 0xb7407280428113 0x1f404480bb057e 0x1cc14682a10106))))) (q (q (q (q (w 0x12c2158055032a 0x641c587bf0232 0x101433a404382be 0x19e405f84470ce6) (w 0x4f415f8043005e 0x20c03e80890176 0x1cc14682a10cf6 0x12c0ca80070856)) (q (w 0x641c587bf0232 0xbc2003c05502be 0x1d5c331820d033a 0xac00381bf03aa) (w 0x57c08c804b032a 0x10ac3df838b0032 0x6d4061400780aa 0x5040ca802b0aae))) (q (q (w 0x45406780af0096 0x9c0af80070012 0x10ac3df838b0032 0x8dc059400780aa) (w 0x60401582bf032a 0x162c08a80cf015e 0x14402b80090d52 0x1efc2158055000e)) (q (w 0x64013815f0716 0x116416881c8800f 0x9c0af8771107e 0x93c076802d0032) (w 0x57c00480cf0162 0xb600383d5004e 0x2406780e906f9 0x57c22c845d04ce)))) (q (q (q (w 0xb400383d5004e 0x33c1d6837c805b 0x9c22c845d0012 0x1c1ea802d0056) (w 0x2d422e402d82be 0xf5401681630012 0x6e4003802702be 0x36c0dc402d800e)) (q (w 0x374003402f800e 0xbc04286348087 0x76c247404b800e 0x3641f3867705e6) (w 0x19cc24280f90b6a 0xddc1c18671034e 0x19ec00c83ff0096 0x194c01683270c86))) (q (q (w 0x1c01786350086 0x1c017863510a2 0x58c1658883005b 0xbc31a83d5005a) (w 0xc8c003c00702be 0x47c004402d8032 0x9c0af8019000e 0x1bc07e4007805a)) (q (w 0x9e41486628033 0x198a016c1cf0cc5 0x1f34331402f83ae 0x12e1b284068087) (w 0x1d12028c22107e5 0x6143da405580d2 0x104415b40578862 0xea43e0407386a6))))))) (q (q (q (q (q (q (w 0x13c44582bf029e 0x11c2e5407d8846 0xffc20e841b0de2 0xd9a041c44507ba) (w 0x1cc21d85990792 0x1c8c02a82ae80e7 0x6409140558b72 0x32c064853e8033)) (q (w 0x40db40198032 0xab400782970902 0x2162408441064a 0x128a044c38f0315) (w 0x22e2f283c90796 0xb9421d83c90945 0xbfa046c35d08a6 0x2ac1dd83c90796))) (q (q (w 0x2561948605080a 0x2660e2849b0905 0xe04330834d03e1 0x129c44b851b05d6) (w 0x125413c40a583b2 0x205433940af8636 0xffc312844101fe 0x13c44b851b1142)) (q (w 0x1bd417984a7097a 0x190c10f855a809f 0x3d412980f700fa 0x6fc027828d02a2) (w 0x19a419b86bb0956 0x48a027c4850b6a 0xf413781e10a76 0x17340d584810b4e)))) (q (q (q (w 0x10f2058c2410756 0x7a42f1831b064a 0x17433482410162 0xeac2e681ab07c2) (w 0x3d435b82528167 0x13ec0cd40b587c6 0x2ee334835b0173 0x2fe07a83f904a5)) (q (w 0x2ec061c3ff034a 0xf8402e848105e6 0xc62062c6770522 0x2d633481e5016a) (w 0x178c275822f00b1 0x2ec1ff831d016a 0x19dc0d580b3018a 0x19ec334804f0522))) (q (q (w 0x152c1d585cd097a 0x2ce1f0805d011e 0x94c092837f00f9 0x294146815101ea) (w 0x1aec25586f5037e 0x146a03ec669066e 0xc7c22080a58de2 0x12440f485e3064a)) (q (w 0x19ec14682410162 0xf8402e84850b6a 0x2c61d585cd0356 0x316129841b017d) (w 0xb6c048822f04ed 0x22401840cb8246 0x31607a8253018a 0x19dc0d580b10196))))) (q (q (q (q (w 0x2cc33a807d0522 0x173425e867b0cd2 0xf8402e83ab0ea6 0x13c03e86748163) (w 0x14f42cd818c809f 0x138c00784eb0126 0x784135812300b2 0x12042d3803d04de)) (q (w 0xeac3a985cd0cd2 0x19dc14883e100ba 0x1e141e4860080fb 0x10f41ad831b05b2) (w 0x12440f487f90127 0x19ec25e828d00fa 0x19dc14883e100ba 0x1c8c3a2876e80fb))) (q (q (w 0xd6c18d82d90792 0x19a41d58701087a 0xf8402e8481007a 0x120417980c30b4e) (w 0x19dc14883e100ba 0x3dc2138642807b 0x19a418c80b504a6 0x10541cf879e8167)) (q (w 0x19ec334810301ee 0x8d40db40b587fe 0x48c0a882db001e 0x12942f0856b016a) (w 0x12440598093063a 0x12f4334807d007a 0xf8402e808f0a96 0x13c33b82910162)))) (q (q (q (w 0x11cc338403d8cf6 0x16427285ab042a 0x12042d382f304d6 0x19dc14883e100ba) (w 0x29433d407d851a 0x11fc2d58394814b 0x2941ee808505e6 0x19a4146807d0922)) (q (w 0x17424285b5097a 0x13c33b829107c2 0x1f601e86750cf6 0xeac3a980c50cd1) (w 0x1b2042c3e100ba 0x198c0df84750f7a 0x2141c281510196 0x19dc01e867500fa))) (q (q (w 0x19ec334804f0522 0x9e41928836807b 0xd341a8843d080e 0x8f423382c1002e) (w 0xca42f2867908de 0x19c433a83ab0b9a 0x1b62008566809f 0x19cc129832b02a5)) (q (w 0x122c179830b037e 0x12142da86690912 0xd3416081fe80fb 0x12442bb827906a2) (w 0x234338804f00fa 0x16fc33c846f0cea 0xeac2e683290bca 0xcfa027c47b007a)))))) (q (q (q (q (q (w 0x7fc1a882c1069a 0x19e4237857704f2 0xeac2e683290bca 0xea43cf4085807a) (w 0x94c018841b0a2a 0xbd4227403181ea 0xb4c1c8803b063e 0xffc388830f0882)) (q (w 0x16d433d80a50a36 0x2962488445090a 0xa340a881bf0915 0xc4091800f014a) (w 0x11ec02780850922 0x2fa018c67b0cd2 0x190c213881f0112 0x19a407a825301ee))) (q (q (w 0xf8402e83ab0ea6 0x19c421d82d6809f 0x32042c3290b7e 0x1df40e180770796) (w 0x422081c70396 0x16d419485bf07c6 0x21419d871d090a 0x17433b80af0cd2)) (q (w 0xb0419485e507c2 0x11bc1488467002e 0x152006c3ab0b9a 0x114c172843b0792) (w 0xf8a00bc6690ce2 0x71c03040558e3a 0x19cc00b800300aa 0x2bc2df8669001a)))) (q (q (q (w 0xca42f283e100ba 0x119c0cb823d0582 0xeac2e6867908de 0xa4433b804f0246) (w 0x3624285490cf6 0x52c4418327018d 0xa4433b804f0246 0x6fc0e381b0802f)) (q (w 0x65c160801700aa 0xeac2e6846f08ce 0x19d433b86690522 0xc4148823d001a) (w 0xf433c83ab0b9a 0xffc223400d8cf6 0x137c1c7826d07ee 0xeac3a984e7086a))) (q (q (w 0x9b4113401781ea 0x139c1e782b507fe 0x64039403181ea 0xc4248807d0ce2) (w 0x343348101002e 0x1d4c19486050b7e 0x8c426f40178756 0xeac3a984e70cd2)) (q (w 0xf2c2a0849c8063 0xa4c2ca827104c6 0xad41478411081e 0x17dc2738669079e) (w 0x14fa01ec3290c0a 0x1cc034804f846a 0x1f40df867102a6 0xc401e84910916))))) (q (q (q (q (w 0x19cc00b8123001e 0x342738669012a 0x12f423d83290b7e 0x1894185885e802f) (w 0x20c32185d907f2 0x19a407a825301ee 0x31a018c3290c0a 0x19cc164864303a2)) (q (w 0x16d419486050cd2 0x1214091808f0a96 0x134402383ae80ab 0x18941c382210bb2) (w 0x19c43ec80630cc6 0x20c41d85070296 0x5c33a803100aa 0xca4302800d09ce))) (q (q (w 0x127c2a08598802f 0xf41b183c90796 0x17dc40d846f0bca 0x139c33c84430652) (w 0x8c403c4031801a 0x94c04183f7071e 0xca4302866901ea 0xf633a83ab0ea6)) (q (w 0x3c407382cb1105 0xb2432186ef01da 0x1814334814b0ce6 0x23c2a585b50652) (w 0x48c06084850cea 0x65405b800880ab 0x21c015802506fa 0x61c07680f108be)))) (q (q (q (w 0x18c33186250fe6 0x960a586710fb2 0x942c983690e2d 0x37c31a80550106) (w 0x19d401e81230182 0x206c1e3825f0062 0x141c00b86790886 0x18142fb800d09ce)) (q (w 0x34273819b0652 0x144331400d8cd2 0xdd40d18036802f 0x114c045843c804b) (w 0x1f3c153402b8652 0x1c006403187ce 0xde148823c801b 0xe3c019870f0a29))) (q (q (w 0xf626f84e309ca 0x1192028c38f07f5 0x4c39c40558792 0x4e1d585cd033e) (w 0x5a2025c3cb0095 0x14e42a7407d86f2 0x10f203ac00f00ea 0x139c04a408387fe)) (q (w 0x21e0868818810b 0x138c1c783fd052d 0x1d62044c3ab0ea6 0x6b443985a7041a) (w 0x54322408b838e 0x56317861f0b3a 0x5431b84130605 0x77c13840158642)))))))) (q (q (q (q (q (q (q (w 0x25611884e70fa6 0x198a052c21f0cc5 0x81433140b183aa 0x2d62a686628167) (w 0x198a05bc7a30cc5 0x1f2433140bf8c16 0x3163d686628187 0xcda065c1b30cc5)) (q (w 0x1fcc33140cf83f6 0x36620c866281a7 0x198a06dc3570cc5 0x15b433140dd9122) (w 0x7600e866281bf 0x198a022c0450cc5 0x210c33140e58436 0x336066866281cf))) (q (q (w 0x198a033c0670cc5 0x1f9433140e9865a 0x3b60ab866281d7 0x198a078c2070cc5) (w 0x5a433140f383f2 0x3e6392866281ef 0x198a07ec4f10cc5 0x27433141018212)) (q (w 0x40e3968662813b 0x198a084c4090cc5 0x1f4331410d831e 0xae003802a80fb) (w 0x5aa087c00d0ca5 0xac41a8820d0dc6 0x11bc245849104f2 0x5d40608388822b)))) (q (q (q (w 0x972022c04502ba 0x1140ce864f00ea 0x3d4083810502e6 0x173408a81bf01a2) (w 0x23c1d585e50afe 0x19e4339823105aa 0x43c00686690cea 0xeca022c4030676)) (q (w 0xac338407582ea 0x11ec33a8679077e 0x342015c0450a0e 0x40433487690c26) (w 0x11606786bb037e 0x18d2015c10f0056 0x1a6c1e686250e96 0x19ec00e867308b6))) (q (q (w 0x19cc1a880aa819f 0x11a41608631069a 0xca42df80cf033a 0x19ec413846f0d82) (w 0x43c33486750cf2 0x20cc04a40cf8056 0x15fc3a9849d04f2 0x12c21e85e90bee)) (q (w 0x209c194808f0756 0x19e41df867b08de 0x33c01586690cea 0x21433940cf800e) (w 0x4433d847b003a 0x19d406784bd021e 0x90c08541058056 0x254321867310ce))))) (q (q (q (q (w 0x12f423d8191010a 0xca42fb8675019e 0xeac3a9808f0afe 0x404334802b0cf6) (w 0x2442674085821e 0x23c2bf825704b6 0x13a048c06b033a 0x704149827300e2)) (q (w 0x21403580910a82 0x23c2df854b00e6 0x19ec08286710652 0x1c01586690cea) (w 0x3440df81ae8057 0x5e400e81730fa6 0x3ec1c9404f878e 0x1bc420d81f1051a))) (q (q (w 0x9e424885150a2e 0x1894027867106c2 0x13940bc817f0c86 0x11141d0881b078e) (w 0xca42fb85e50a0e 0x13e237808f0afe 0xf64373840b0011 0x40433c804f10ce)) (q (w 0x114334810f0056 0x65c0d84045821e 0x1160088044809f 0x5cc20683490061) (w 0x16d419486050ce6 0x1d32018c643090a 0x17dc04a406b82fa 0x1d4c047857f0652)))) (q (q (q (w 0x1c633d86690756 0x21c018c0470061 0x1c443383d900d6 0x40401586690cf6) (w 0x1152035c045021e 0x974221838f0182 0x15fc11884e700f2 0x1ce41608753011e)) (q (w 0x19ec0ce83ab0b9a 0x1ae03580450cd2 0x219c0e880e30061 0xac334867b00e2) (w 0x1140358679021e 0xc603a86348057 0x19ca022c4710d7d 0x1ae33d83bf0156))) (q (q (w 0x1892038c03f00f9 0x33203cc2e301fe 0x74329407d82f6 0xf340188642810b) (w 0x19c4339845305be 0xc633a8679077e 0x572035c06b0ce9 0x59406880f50786)) (q (w 0xac00e80e7037e 0x10f41ff803c803b 0x1d4c33a83bf0522 0x23434040878756) (w 0x17942df868f0d2a 0x8c4043408d8652 0x43c334801d0056 0x19a4087801d0062)))))) (q (q (q (q (q (w 0x3d408980d48063 0x1840608358810f 0xe015800302ba 0xb9427182f300a1) (w 0x19c433b82910a42 0x16fc33a867b0cf2 0x1741d587530652 0x15fc043800307c2)) (q (w 0x8c4087802b011e 0x2f2001c0310cd2 0x1d241c6814700a6 0x2fc024804110c2) (w 0x974086819701ae 0x1d436780c1003e 0x3d4146804702ba 0x6fc0b280d104e6))) (q (q (w 0x23c2a5857f01ce 0x19a4118810f0056 0xc03580030062 0xf2001c0070062) (w 0xeac3a9841b0522 0x19a411880030056 0xfd40638492803f 0x190c1c780a1083a)) (q (w 0x148413a84e305e6 0x19e404286770522 0x1d4c047854b0cf6 0xac1f0805d0756) (w 0x7c33482310006 0xd5423884328063 0x13b417b80190b32 0xa440cd8521029a)))) (q (q (q (w 0x19e433886530cee 0xac1f0805d0cf6 0x66018801f0cd2 0xbdc21982170089) (w 0x13bc27683610892 0x66c31280990a42 0x19e433886770522 0x6241f0805d0cf6)) (q (w 0x7c0188019010e 0xe001802b0cd2 0x66334801d021d 0x166c27582c30d7d) (w 0x125c24a83a30bf2 0xa440cd847309c6 0x173433c86710cee 0xac1d587530462))) (q (q (w 0xe00c86690006 0x19c433981990ced 0xa00cc67b0cf2 0x12fc3fb4003800e) (w 0x19dc14881a1035a 0x23c2ba86690cf2 0xf8402e83ab0b9a 0x21d2001c0030056)) (q (w 0xfc03e886110ce 0x3432980030cd2 0x3043d9815c803b 0x1f4c3b7801f832e) (w 0xac047857f0cd2 0x21440880ba8063 0xd7c05c8406807b 0x194c018803d0ce2))))) (q (q (q (q (w 0x743128669001a 0x76015808f0afe 0x7e1c4801f0fa5 0x15fc00e807510ce) (w 0x34329802b011e 0x19d400386690462 0xc60be81ea803b 0x106c21184cd05f5)) (q (w 0x23c2bf801e807b 0x7401888670462 0xc334800d0ca6 0x15d4045400d8056) (w 0xc1d585cd011e 0xac33b800d0cd2 0x3630180588007 0xac00186690462))) (q (q (w 0xa00ec2690007 0x15dc33c401f8206 0x124443c816b041a 0xca42f2800310fa) (w 0xc18580428057 0xbe01780028063 0x101a020c1a90c8d 0x2bc1a3835100aa)) (q (w 0x12c23782f30582 0x19d414883e3047a 0xca42f286770cf2 0xcec21687a10d82) (w 0x12d41f7879e8087 0x13cc16784db069e 0x4a432383ed0012 0xc058802d04fe)))) (q (q (q (w 0x10e0df8042808b 0x12d428f40478056 0x109c40f871308fa 0xc08e82a10a86) (w 0x19c41a0823c8093 0x10b4360829107c6 0x12e283808d037e 0x109c40f84870a39)) (q (w 0x47415081110a86 0x11c02540518006 0x124028404b8056 0x126015804b0f7e) (w 0x19dc33c81af0269 0x4d2025c42d0d82 0x1b0433b8679009e 0xac024804f885a))) (q (q (w 0x14600380428093 0x11841f28885052d 0x15621687a10d82 0x6ec1d3833d052d) (w 0x15602a86830d32 0x10d202cc3e90cf5 0xe3c02c81bb0e2a 0x154321811d06de)) (q (w 0x169a02ac0030cee 0x1c02a40598bfa 0x2c4028867700b2 0xac0258003037e) (w 0xaa41b7402b8092 0xc3c4828b0186 0x12e1f4865e8093 0xa028c2370005))))))) (q (q (q (q (q (q (w 0xa6400140558536 0x17643c800280b3 0xa030c12b0005 0x474001406b8252) (w 0x1f6140800280eb 0xa042c27d0005 0xa240014087850a 0x23e14380028117)) (q (w 0xa048c2a10005 0xb400140958516 0x2660588002805b 0xa050c27b0005) (w 0x1e6400140ab84fe 0x28e0518002815f 0x732058c0c30005 0x31400140b9803a))) (q (q (w 0x2f600e85648177 0xa05fc7db0005 0x93400140c38556 0x3363a88002818b) (w 0xa067c0d90005 0x21f400140d18686 0x35e06d800281ab 0xa06cc2130005)) (q (w 0x12d40014027804e 0x38e436800281b7 0xa06fc0df0005 0xa7c00140fb8d5a) (w 0x19e033800281ff 0xa074c0e90005 0x3b400140eb81d6 0x3ce079800281db)))) (q (q (q (w 0xa080c7890005 0x26c00140f981f2 0x3f607e80028137 0xd2001c09d0005) (w 0xcf421e401d803a 0x27605a8194806b 0x65407180a50a25 0x422081c0fd00aa)) (q (w 0x38c366837108ee 0x3e407e8059032a 0xd6c1e68634820b 0x9441cd84f50b3e) (w 0x3e408181050186 0x20a061c02b011e 0xe5c1a683f706a2 0x1d8c18082bf059e))) (q (q (w 0xac06180838242 0x29428983f88187 0x1542118195062a 0x652081c09900ba) (w 0x2402c810581ba 0x26402e836f0736 0x1e202cc0fd011e 0x17423c8079807e)) (q (w 0x24081805901ba 0x19d4061836f0736 0x26401580fd011e 0x3bc091405980ba) (w 0xd4420384a1078e 0xb3c15f834d072e 0x30e015812109b6 0x4840ca85190cea))))) (q (q (q (q (w 0x37601580fd01ba 0x18c24880170c49 0x19dc32986710906 0xaec02e81bf0522) (w 0x37421687a10a32 0x1d404c806b0012 0x41401580f50156 0x1ac004802b01fa)) (q (w 0xd414b40178132 0xa4433b867105c6 0x2406e81bf002e 0x2ac03a809900d6) (w 0x16433a805d01ea 0xf141a280f6802f 0x2bc1b780e5066a 0x27c0538051017e))) (q (q (w 0x1f404c802b01f2 0x20c02e80170142 0xd6015801700fa 0x146347873d0111) (w 0xeac3a9829109c5 0x14401a836f071e 0x8ac04c805d037e 0x19d200bc01700fa)) (q (w 0x25403a80df00f2 0xd606b8031010e 0xf1c2df801b0029 0x92433f83210652) (w 0x31401f80a501d6 0x5ac1f880090472 0xbc03a806b010a 0x35c069848f006a)))) (q (q (q (w 0x5601880170056 0xc607e81010139 0x27402a80c30011 0x18403a80f501fa) (w 0xac00b803100d6 0x1540ca40358cea 0x3f433a803500f2 0xc40b580a500ea)) (q (w 0xa201ac02b002e 0x16fc1ad8303078e 0x14cc28c83ff0652 0x19d4006824901fa) (w 0x334115800901ba 0x29401a80c5010e 0x184035816b007e 0xac01880f500ea))) (q (q (w 0x560038015002e 0x26a00bc02f0085 0x57c3df80910c82 0xbc0588805002e) (w 0x5e017804f002a 0xa628383950119 0xae21687a1047d 0x5405880170176)) (q (w 0x3a4021401781e6 0x62018c007002e 0x6201ac42d0f42 0x3a421687a10062) (w 0x5e0798015002e 0x48c01d80c900ed 0x4c0b882c507ce 0x16fc33986531022)))))) (q (q (q (q (q (w 0x24424285b50652 0x204417240138a0e 0xca42df80910026 0x7dc3aa40138cf2) (w 0x19c21686c108c2 0xc600380468033 0xf9c1a683ff00fd 0x14c124843f0042)) (q (w 0x33410681b10012 0x36406780870146 0x121400985e50b6a 0x122c24880670652) (w 0x3d4074848f05e6 0x19dc00c86788013 0xc400b80150012 0xa401a4009800e))) (q (q (w 0x10b43d081bf00ba 0x2ea00cc009002a 0x10404340218b12 0x6407f80130146) (w 0x5400b80090042 0x5c00a8021006a 0x2633a80070012 0x4e01080b10175)) (q (w 0x49a00bc06f0039 0x3d401740198c7a 0x129c068809c803b 0x741f3402180ba) (w 0xa5430285ad05e6 0x19cc33d84e7080a 0x84245848f0922 0x54004805d01fa)))) (q (q (q (w 0x244408401d8cea 0x1341a883b1087a 0x169c17984910b82 0x860df867707c6) (w 0x6a014c0550139 0x92431a82e10d5e 0x31405285790a66 0x22c04380cd04c2)) (q (w 0x1c4033802902d6 0x7400a802101fa 0x1afa00dc6750012 0xf2c1e4849b0932) (w 0x116c2d3859b045a 0x19dc148800d0cf6 0x11e2010c42d0d82 0x2f2018c75b0196))) (q (q (w 0x8b4163805b0936 0x19ec31280210b36 0x1b0433b8291001a 0x194c0388673085a) (w 0x5400e801b0012 0x24038842b0cea 0x8600a86728037 0x1bc00081e50171)) (q (w 0xbe423987c300d2 0x8433886770522 0x6c00a842d0f42 0x1b40494001803a) (w 0x120420f81e50bbe 0x1f0c21d82f90626 0x196c32b86550e76 0x10b42df87a10002))))) (q (q (q (q (w 0x2425e80150652 0x6283801d0036 0x1bc03482330a7d 0x19ec338800d00e6) (w 0x432983290b7e 0x1c33a801d0036 0x2623080168003 0x105a000c0030001)) (q (w 0x3e400080e308d6 0x11ac1fb4015816e 0x21fc167834d00ca 0x5600080150ec6) (w 0x17407c839b06dd 0x5c0178048802f 0xfe200bc0150162 0x22200dc41b03ea))) (q (q (w 0xa34047822b08c2 0x6c0df867700be 0x1741b78001072e 0x1400a80b101f6) (w 0x2cc011401d802e 0x135c1bd82e705de 0x7409887ef034e 0xb41e083b7077a)) (q (w 0x1741b783970036 0x5c00280fb0162 0x2a2002c001002a 0xcc28d83b50142) (w 0xee442682bd01b6 0x59438883bd0786 0x40178099100a 0xb3c0b24015800a)))) (q (q (q (w 0xbc12a801501f2 0x10b200ac001000a 0xbc0154017874a 0x196a00ac005002a) (w 0xa3402f401b8096 0x86017808f003b 0x1b040b282c1006d 0x8ac0064023885a)) (q (w 0x9401780150042 0x5c00a8001005e 0x3cc002802f037e 0x3602e8044800b) (w 0xf5416780650789 0x5609180c1018e 0x5400bc01b0cb9 0x403580f9001a))) (q (q (w 0x1740df800501ea 0x3402e8022801b 0x3412a8024801b 0x18d2006c05d0002) (w 0x17bc1e383d504ca 0x191c28d84e501b6 0xfa4314401b8836 0x31c070862d0c56)) (q (w 0x6400b812300c6 0xfc25940178036 0xbf43ba40198062 0x166c24d8097045a) (w 0x169c21a84df052e 0x197c3bd86550e76 0x5c01e80190cb6 0x403580f90016))))))))) (q (q (q (q (w 0x2ac01681bf01ea 0x1d4c21686c1000a 0x20d402e800d0756 0x174006842d0f42) (w 0x9c114400b837e 0xf4c22b84590102 0x3540f9800101ae 0x132c03d8456801b)) (q (w 0xfbc00680e901e2 0x424780d502d6 0x92c0148086801b 0x1ac00080ed0836) (w 0x2da00dc0050016 0x11bc18b4015802a 0xca42f280150cba 0x40b5820d004a))) (q (q (w 0x14005800d01ea 0xacc05640158036 0x7840f18139026e 0xe43be80b90aaa) (w 0x3340c9823b002e 0x48c064800f003a 0xca42ae80f50002 0x3400a84850a92)) (q (w 0x1d400d86430016 0x194a007c653000a 0x5400780fd0032 0x2c002800d0036) (w 0x4b402b8228801b 0x3b400f80b501b2 0x1d7405b400f81d2 0x39c000800f06ea)))) (q (w 0x6006800b000a 0x19dc33880390011 0x10b43d088350ce6 0x194c09180c90026) (w 0x34000800501ea 0x88003000e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h7 h32 h55 h59 h61 h95 h96 h107 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have u27 := (R (R (R Z4035 u32 32) u91 91) u96 96)
  have u51 := (R (R (R Z4073 u32 32) u96 96) u115 115)
  have u57 := (R (R (R Z4076 u32 32) u96 96) u121 121)
  have u60 := (R (R (R Z4077 u32 32) u96 96) u124 124)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2460556 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u7 Z1141 7),Z2330,Z3866⟩,⟨Z399,Z1490,(R (R Z2721 u55 55) u61 61),Z4109⟩,⟨Z632,Z1880,(R u60 (R Z3093 u59 59) 60),Z632⟩,⟨Z814,Z2054,Z3589,Z814⟩⟩,⟨⟨(R u65 Z130 65),Z1218,Z2362,Z3897⟩,⟨(R u65 Z447 65),Z1536,(R Z2776 u50 50),(R u65 Z447 65)⟩,⟨Z657,(R u34 Z1916 34),(R u63 Z3235 63),Z657⟩,⟨Z949,(R u34 Z2119 34),Z3670,Z949⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1299 18),(R u63 Z2398 63),Z3945⟩,⟨Z512,Z1746,(R Z2880 u55 55),Z512⟩,⟨Z719,(R u7 Z1971 7),Z3328,Z719⟩,⟨Z1025,(R u123 (R u107 Z2212 107) 123),Z3760,Z1025⟩⟩,⟨⟨(R u7 Z308 7),(R u60 (R u27 Z1398 27) 60),(R u57 (R u51 Z2499 51) 57),Z4018⟩,⟨Z588,(R u98 Z1828 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z588⟩,⟨Z778,Z2021,Z3465,Z778⟩,⟨(R u18 Z1081 18),Z2294,Z3816,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R Z1180 u71 71) u95 95) u119 119),Z2336,Z3875⟩,⟨(R Z403 u71 71),(R (R Z1497 u95 95) u125 125),(R (R (R Z2747 u113 113) u119 119) u125 125),Z4128⟩,⟨Z639,Z1888,Z3194,Z639⟩,⟨(R Z824 u96 96),Z2058,Z3596,(R Z824 u96 96)⟩⟩,⟨⟨Z176,(R Z1234 u96 96),Z2367,Z3913⟩,⟨Z455,(R Z1548 u96 96),Z2782,Z455⟩,⟨Z663,(R u98 Z1932 98),(R u63 (R u60 Z3265 60) 63),Z663⟩,⟨Z970,(R u98 Z2151 98),Z3686,Z970⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1322 82),Z2458,Z3952⟩,⟨(R u27 Z524 27),(R u107 Z1777 107),Z2898,(R u27 Z524 27)⟩,⟨Z723,(R (R Z2006 u71 71) u111 111),Z3337,Z723⟩,⟨Z1039,(R u60 Z2235 60),Z3784,Z1039⟩⟩,⟨⟨(R u7 Z315 7),Z1447,(R (R (R u51 Z2619 51) u55 55) u59 59),(R (R Z4050 u32 32) u96 96)⟩,⟨Z612,(R u98 Z1838 98),(R u60 (R u57 Z2968 57) 60),Z612⟩,⟨Z784,Z2039,Z3496,Z784⟩,⟨(R u18 Z1094 18),(R Z2302 u61 61),Z3829,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1186,Z2343,Z3881⟩,⟨(R u1 Z420 1),Z1508,Z2753,Z4137⟩,⟨Z647,Z1898,(R Z3201 u61 61),Z647⟩,⟨(R u82 Z907 82),(R u57 Z2070 57),Z3632,(R u82 Z907 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u57 (R u27 Z1248 27) 57),Z2371,Z3919⟩,⟨Z488,(R u63 (R u27 Z1571 27) 63),Z2793,Z488⟩,⟨Z668,(R u98 Z1943 98),(R u63 (R u60 Z3270 60) 63),Z668⟩,⟨(R u82 Z997 82),(R u98 Z2160 98),Z3737,(R u82 Z997 82)⟩⟩,⟨⟨Z275,(R u82 Z1331 82),Z2474,Z3965⟩,⟨Z543,(R (R Z1795 u97 97) u115 115),(R (R Z2909 u119 119) u128 128),Z543⟩,⟨Z747,Z2011,Z3385,Z747⟩,⟨Z1053,(R u107 Z2253 107),Z3791,Z1053⟩⟩,⟨⟨(R u7 Z319 7),Z1464,(R u51 Z2653 51),(R (R Z4067 u32 32) u96 96)⟩,⟨Z616,Z1850,(R u60 Z2978 60),Z616⟩,⟨Z792,Z2043,Z3538,Z792⟩,⟨(R u82 Z1113 82),Z2320,Z3837,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1211,Z2357,Z3885⟩,⟨(R u65 Z437 65),Z1532,Z2761,Z4164⟩,⟨Z652,Z1905,(R (R Z3226 u125 125) u128 128),Z652⟩,⟨(R u27 Z922 27),(R u107 Z2094 107),Z3641,(R u27 Z922 27)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z1285 u81 81) u91 91) u121 121),(R u63 Z2385 63),Z3930⟩,⟨Z497,(R u98 Z1735 98),(R Z2804 u114 114),Z497⟩,⟨Z695,Z1955,Z3319,Z695⟩,⟨(R u82 Z1009 82),(R u123 (R u107 Z2204 107) 123),Z3745,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z298 u66 66),(R (R u27 Z1364 27) u59 59),(R (R Z2484 u111 111) u128 128),Z3972⟩,⟨(R u107 Z556 107),(R u34 Z1810 34),(R u57 Z2922 57),(R u107 Z556 107)⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z2016,Z3439,(R (R (R Z774 u71 71) u95 95) u111 111)⟩,⟨Z1065,Z2262,Z3806,Z1065⟩⟩,⟨⟨(R u7 Z356 7),(R Z1473 u61 61),(R (R (R Z2697 u114 114) u115 115) u124 124),(R (R Z4075 u32 32) u96 96)⟩,⟨Z622,Z1866,(R u60 Z3086 60),Z622⟩,⟨Z807,Z2047,Z3574,Z807⟩,⟨(R u82 Z1121 82),(R (R Z2326 u111 111) u125 125),Z3860,(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1151 u55 55),Z2331,Z3868⟩,⟨(R Z400 u71 71),(R Z1494 u95 95),(R (R Z2722 u55 55) u61 61),Z4110⟩,⟨Z634,Z1881,(R u60 (R Z3094 u59 59) 60),Z634⟩,⟨Z816,Z2055,Z3591,Z816⟩⟩,⟨⟨(R Z139 u71 71),Z1224,Z2363,Z3902⟩,⟨(R u65 Z449 65),Z1545,(R Z2778 u50 50),(R u65 Z449 65)⟩,⟨Z658,(R u34 Z1917 34),(R u63 Z3236 63),Z658⟩,⟨(R (R (R Z965 u81 81) u91 91) u115 115),(R u34 Z2125 34),Z3675,(R (R (R Z965 u81 81) u91 91) u115 115)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1308 18),(R u63 Z2402 63),(R (R Z3946 u32 32) u96 96)⟩,⟨Z513,(R u51 Z1752 51),(R Z2881 u55 55),Z513⟩,⟨Z720,(R Z1979 u55 55),Z3331,Z720⟩,⟨Z1027,(R u123 (R u107 Z2216 107) 123),Z3762,Z1027⟩⟩,⟨⟨(R u7 Z309 7),(R u60 (R u27 Z1403 27) 60),(R u51 Z2598 51),(R (R Z4019 u32 32) u96 96)⟩,⟨Z590,(R u98 Z1829 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z590⟩,⟨Z779,Z2025,Z3467,Z779⟩,⟨(R u18 Z1082 18),(R Z2297 u61 61),Z3817,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2338,Z3876⟩,⟨(R Z404 u71 71),(R (R Z1499 u95 95) u125 125),(R (R (R Z2748 u113 113) u119 119) u125 125),Z4129⟩,⟨Z643,Z1892,(R Z3198 u61 61),Z643⟩,⟨(R Z829 u96 96),Z2060,Z3598,(R Z829 u96 96)⟩⟩,⟨⟨Z184,Z1235,Z2368,Z3914⟩,⟨Z460,(R Z1552 u96 96),Z2783,Z460⟩,⟨Z664,(R u98 Z1936 98),(R u63 Z3266 63),Z664⟩,⟨(R u18 Z972 18),(R u98 Z2152 98),Z3697,(R u18 Z972 18)⟩⟩,⟨⟨(R Z244 u71 71),(R u82 Z1323 82),Z2459,Z3956⟩,⟨(R u27 Z529 27),Z1779,Z2901,(R u27 Z529 27)⟩,⟨Z724,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3339,Z724⟩,⟨Z1043,(R u60 Z2240 60),Z3786,Z1043⟩⟩,⟨⟨(R u7 Z316 7),Z1452,(R (R (R u51 Z2620 51) u55 55) u59 59),Z4053⟩,⟨Z613,(R u98 Z1839 98),(R u60 (R u57 Z2969 57) 60),Z613⟩,⟨Z786,Z2040,Z3517,Z786⟩,⟨(R u82 Z1103 82),Z2307,Z3830,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1188,Z2345,Z3882⟩,⟨(R u1 Z421 1),Z1509,Z2755,Z4140⟩,⟨Z648,(R Z1900 u97 97),Z3223,Z648⟩,⟨(R u82 Z910 82),(R u57 Z2083 57),Z3633,(R u82 Z910 82)⟩⟩,⟨⟨(R Z193 u66 66),(R u57 (R u27 Z1251 27) 57),Z2374,Z3924⟩,⟨Z489,(R u63 (R u27 Z1572 27) 63),Z2794,Z489⟩,⟨Z669,(R u98 Z1944 98),(R u63 Z3272 63),Z669⟩,⟨(R u82 Z1000 82),(R u98 Z2161 98),Z3738,(R u82 Z1000 82)⟩⟩,⟨⟨Z277,(R u82 Z1332 82),Z2476,(R (R Z3966 u32 32) u96 96)⟩,⟨(R u107 Z545 107),Z1799,(R (R Z2910 u119 119) u128 128),(R u107 Z545 107)⟩,⟨Z751,Z2013,Z3392,Z751⟩,⟨Z1057,(R u107 Z2254 107),Z3801,Z1057⟩⟩,⟨⟨(R u7 Z320 7),(R Z1469 u61 61),(R u60 (R u51 Z2655 51) 60),(R (R Z4069 u32 32) u96 96)⟩,⟨Z617,Z1852,Z3010,Z617⟩,⟨Z795,Z2044,Z3539,Z795⟩,⟨(R u82 Z1115 82),(R (R Z2323 u111 111) u125 125),Z3840,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1212,Z2358,Z3886⟩,⟨(R u65 Z440 65),Z1533,Z2762,(R u65 Z440 65)⟩,⟨Z653,(R u34 Z1906 34),(R (R Z3227 u125 125) u128 128),Z653⟩,⟨(R u51 (R u27 Z926 27) 51),(R u107 Z2103 107),Z3644,(R u51 (R u27 Z926 27) 51)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1288,(R u63 Z2390 63),Z3935⟩,⟨Z498,(R u98 Z1736 98),(R Z2805 u114 114),Z498⟩,⟨Z715,Z1958,Z3321,Z715⟩,⟨(R u82 Z1010 82),(R u123 (R u107 Z2206 107) 123),Z3747,(R u82 Z1010 82)⟩⟩,⟨⟨(R u7 Z302 7),(R (R u27 Z1366 27) u59 59),(R (R Z2485 u111 111) u128 128),Z3976⟩,⟨Z565,(R u34 Z1812 34),(R u57 Z2932 57),Z565⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z2017,Z3445,(R (R (R Z775 u71 71) u95 95) u111 111)⟩,⟨Z1069,Z2267,Z3808,Z1069⟩⟩,⟨⟨Z379,Z1478,Z2700,(R (R Z4078 u32 32) u96 96)⟩,⟨Z628,Z1867,(R u60 Z3087 60),Z628⟩,⟨Z808,Z2051,Z3575,Z808⟩,⟨Z1129,(R Z2327 u125 125),Z3861,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1156,Z2332,Z3873⟩,⟨(R Z401 u71 71),(R (R Z1495 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z4113⟩,⟨Z637,Z1882,(R u60 (R Z3096 u59 59) 60),Z637⟩,⟨Z818,Z2056,Z3593,Z818⟩⟩,⟨⟨Z172,Z1227,Z2364,(R (R Z3903 u32 32) u96 96)⟩,⟨(R u65 Z450 65),Z1546,(R Z2779 u50 50),(R u65 Z450 65)⟩,⟨Z659,(R u34 Z1922 34),(R u63 Z3246 63),Z659⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),(R u34 Z2135 34),Z3682,(R (R (R Z967 u81 81) u91 91) u115 115)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1316 82),Z2435,Z3949⟩,⟨(R u27 Z515 27),(R u51 Z1765 51),(R Z2883 u55 55),(R u27 Z515 27)⟩,⟨Z721,Z1985,Z3333,Z721⟩,⟨Z1032,(R (R u107 Z2218 107) u111 111),Z3763,Z1032⟩⟩,⟨⟨(R u7 Z310 7),(R u60 (R u27 Z1404 27) 60),(R (R (R u51 Z2615 51) u55 55) u59 59),Z4022⟩,⟨Z593,(R u98 Z1836 98),Z2965,Z593⟩,⟨Z781,Z2028,Z3488,Z781⟩,⟨(R u18 Z1083 18),(R Z2299 u61 61),Z3826,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1182,Z2339,Z3879⟩,⟨Z405,Z1500,(R (R Z2750 u119 119) u125 125),Z4132⟩,⟨Z645,Z1893,(R Z3199 u61 61),Z645⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2063,Z3613,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z185,(R u57 (R u27 Z1239 27) 57),Z2369,Z3917⟩,⟨(R Z483 u2 2),(R u63 (R u27 Z1566 27) 63),Z2787,(R Z483 u2 2)⟩,⟨Z666,(R u98 Z1937 98),(R u63 Z3267 63),Z666⟩,⟨(R u18 Z985 18),(R u98 Z2154 98),Z3733,(R u18 Z985 18)⟩⟩,⟨⟨Z261,(R u82 Z1325 82),Z2460,Z3960⟩,⟨Z539,(R u107 Z1781 107),(R (R Z2906 u119 119) u128 128),Z539⟩,⟨(R u7 Z729 7),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3341,(R u7 Z729 7)⟩,⟨(R Z1044 u17 17),(R u60 Z2242 60),Z3787,(R Z1044 u17 17)⟩⟩,⟨⟨(R u7 Z317 7),Z1453,Z2647,Z4060⟩,⟨Z614,(R u98 Z1840 98),(R u57 Z2971 57),Z614⟩,⟨Z788,Z2041,Z3524,Z788⟩,⟨(R u82 Z1107 82),Z2309,Z3833,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1192,Z2354,Z3883⟩,⟨(R u1 Z423 1),Z1510,Z2756,Z4158⟩,⟨Z650,(R Z1901 u97 97),(R (R Z3224 u125 125) u128 128),Z650⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2086 u33 33) u43 43),Z3635,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z194,(R u57 Z1254 57),Z2375,(R (R Z3925 u32 32) u96 96)⟩,⟨Z492,(R u63 Z1573 63),(R Z2800 u114 114),Z492⟩,⟨Z670,(R u98 Z1948 98),Z3317,Z670⟩,⟨(R u82 Z1007 82),(R u98 Z2163 98),Z3739,(R u82 Z1007 82)⟩⟩,⟨⟨Z287,(R u27 Z1346 27),Z2479,Z3969⟩,⟨(R u107 Z547 107),(R u34 Z1801 34),(R Z2911 u128 128),(R u107 Z547 107)⟩,⟨(R (R Z772 u71 71) u111 111),Z2014,Z3412,(R (R Z772 u71 71) u111 111)⟩,⟨Z1063,(R u107 Z2256 107),Z3803,Z1063⟩⟩,⟨⟨(R u7 Z322 7),(R Z1470 u61 61),(R u60 (R u51 Z2656 51) 60),(R (R Z4070 u32 32) u96 96)⟩,⟨Z618,Z1854,(R (R (R Z3013 u114 114) u121 121) u124 124),Z618⟩,⟨Z804,Z2045,Z3543,Z804⟩,⟨(R u82 Z1119 82),(R Z2324 u111 111),Z3854,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1214,Z2359,Z3895⟩,⟨(R u65 Z443 65),Z1534,Z2767,(R u65 Z443 65)⟩,⟨Z654,(R u34 Z1910 34),(R Z3228 u125 125),Z654⟩,⟨(R u51 (R u27 Z935 27) 51),(R (R Z2115 u97 97) u121 121),Z3651,(R u51 (R u27 Z935 27) 51)⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1293 18),(R u63 Z2392 63),Z3939⟩,⟨(R Z509 u66 66),(R u98 Z1739 98),Z2859,(R Z509 u66 66)⟩,⟨Z716,(R u7 Z1962 7),Z3325,Z716⟩,⟨(R u82 Z1011 82),(R u123 (R u107 Z2210 107) 123),Z3756,(R u82 Z1011 82)⟩⟩,⟨⟨(R u7 Z303 7),(R (R u27 Z1367 27) u59 59),(R (R Z2486 u111 111) u128 128),Z3977⟩,⟨Z567,(R u98 Z1826 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z567⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z2019,Z3451,(R (R (R Z776 u71 71) u95 95) u111 111)⟩,⟨(R Z1070 u81 81),Z2276,Z3810,(R Z1070 u81 81)⟩⟩,⟨⟨Z392,Z1479,Z2707,Z4104⟩,⟨Z630,Z1868,(R u60 Z3091 60),Z630⟩,⟨Z810,Z2052,Z3577,Z810⟩,⟨(R u7 Z1132 7),(R (R Z2328 u111 111) u125 125),Z3863,(R u7 Z1132 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z1179 u71 71) u95 95) u119 119),Z2333,Z3874⟩,⟨(R Z402 u71 71),(R (R Z1496 u95 95) u125 125),Z2736,Z4124⟩,⟨Z638,Z1887,Z3177,Z638⟩,⟨Z821,Z2057,Z3594,Z821⟩⟩,⟨⟨Z174,(R Z1229 u96 96),Z2365,Z3909⟩,⟨(R u65 Z452 65),(R Z1547 u96 96),Z2781,(R u65 Z452 65)⟩,⟨Z660,Z1929,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z660⟩,⟨(R (R (R Z969 u81 81) u91 91) u115 115),(R u98 Z2148 98),Z3683,(R (R (R Z969 u81 81) u91 91) u115 115)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1319 82),Z2456,Z3951⟩,⟨(R u27 Z518 27),(R (R Z1768 u33 33) u43 43),(R Z2884 u55 55),(R u27 Z518 27)⟩,⟨Z722,(R (R Z2005 u111 111) u119 119),Z3335,Z722⟩,⟨Z1038,Z2223,Z3764,Z1038⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R u51 Z2616 51) u55 55) u59 59),Z4029⟩,⟨Z606,(R u98 Z1837 98),(R u60 (R u57 Z2966 57) 60),Z606⟩,⟨Z782,Z2031,Z3495,Z782⟩,⟨(R u18 Z1089 18),(R Z2300 u61 61),Z3828,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1185,Z2341,Z3880⟩,⟨(R u1 Z411 1),Z1507,(R (R (R Z2752 u113 113) u119 119) u125 125),Z4136⟩,⟨Z646,Z1894,(R Z3200 u61 61),Z646⟩,⟨(R u82 Z906 82),Z2064,Z3620,(R u82 Z906 82)⟩⟩,⟨⟨Z186,(R u57 Z1242 57),Z2370,Z3918⟩,⟨Z486,(R u63 Z1569 63),Z2788,Z486⟩,⟨Z667,(R u98 Z1942 98),(R u63 (R u60 Z3269 60) 63),Z667⟩,⟨(R u18 Z986 18),(R u98 Z2157 98),Z3735,(R u18 Z986 18)⟩⟩,⟨⟨Z262,(R u82 Z1328 82),Z2461,Z3963⟩,⟨(R u107 Z542 107),(R u107 Z1790 107),(R (R Z2907 u119 119) u128 128),(R u107 Z542 107)⟩,⟨(R u7 Z735 7),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3384,(R u7 Z735 7)⟩,⟨Z1051,(R u107 Z2250 107),Z3789,Z1051⟩⟩,⟨⟨(R u7 Z318 7),Z1455,(R u60 (R u51 Z2652 51) 60),Z4061⟩,⟨Z615,(R u98 Z1841 98),(R u57 Z2972 57),Z615⟩,⟨Z790,Z2042,Z3536,Z790⟩,⟨(R u82 Z1109 82),Z2311,Z3835,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1201,Z2356,Z3884⟩,⟨(R u1 Z426 1),(R Z1522 u32 32),Z2757,Z4161⟩,⟨Z651,(R Z1903 u97 97),(R (R Z3225 u125 125) u128 128),Z651⟩,⟨Z917,(R u107 Z2091 107),Z3639,Z917⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1267,Z2377,Z3928⟩,⟨Z495,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2802 u114 114),Z495⟩,⟨Z692,(R u98 Z1950 98),Z3318,Z692⟩,⟨(R u82 Z1008 82),(R u123 (R u107 Z2199 107) 123),Z3741,(R u82 Z1008 82)⟩⟩,⟨⟨Z288,(R (R u27 Z1363 27) u59 59),(R (R Z2482 u111 111) u128 128),Z3971⟩,⟨(R u107 Z551 107),(R u34 Z1802 34),(R u57 Z2921 57),(R u107 Z551 107)⟩,⟨(R (R Z773 u95 95) u111 111),Z2015,Z3432,(R (R Z773 u95 95) u111 111)⟩,⟨Z1064,(R u107 Z2258 107),Z3805,Z1064⟩⟩,⟨⟨(R u7 Z323 7),(R Z1471 u61 61),Z2692,(R (R Z4074 u32 32) u96 96)⟩,⟨Z621,Z1855,(R (R (R Z3015 u114 114) u121 121) u124 124),Z621⟩,⟨Z805,Z2046,Z3572,Z805⟩,⟨(R u82 Z1120 82),(R (R Z2325 u111 111) u125 125),Z3858,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1215,Z2361,Z3896⟩,⟨(R u65 Z446 65),Z1535,Z2768,(R u65 Z446 65)⟩,⟨Z656,(R u34 Z1911 34),(R Z3229 u128 128),Z656⟩,⟨(R u51 (R u27 Z937 27) 51),Z2117,Z3661,(R u51 (R u27 Z937 27) 51)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1297 18),(R u63 Z2396 63),Z3940⟩,⟨(R Z510 u66 66),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2872,(R Z510 u66 66)⟩,⟨Z718,(R u7 Z1965 7),Z3327,Z718⟩,⟨Z1023,(R u107 Z2211 107),Z3758,Z1023⟩⟩,⟨⟨(R u7 Z304 7),Z1394,(R Z2487 u128 128),Z3980⟩,⟨Z575,(R u98 Z1827 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z575⟩,⟨Z777,Z2020,Z3458,Z777⟩,⟨(R Z1074 u81 81),Z2281,Z3813,(R Z1074 u81 81)⟩⟩,⟨⟨Z395,Z1481,Z2710,Z4105⟩,⟨Z631,(R Z1875 u33 33),(R u60 (R Z3092 u59 59) 60),Z631⟩,⟨Z812,Z2053,Z3579,Z812⟩,⟨(R u7 Z1135 7),Z2329,Z3864,(R u7 Z1135 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
