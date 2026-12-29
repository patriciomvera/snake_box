import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 100066161770526) (lf 141838208024582) (lf 141838208024582)) (lf 1417261) (lf 62127843434513) (lf 1990771)) (node (node (lf 936836693155217544) (lf 133056342933606) (lf 936836693155217544) (lf 936836693155217544)) (lf 133603213631667) (lf 12617996333166321254422) (lf 139104664395965)) (node (lf 7969822190145161560200) (lf 11584834534455803985946) (lf 123709890928797) (lf 3391803)) (node (lf 1008894837821505680) (lf 13490512009) (lf 13282196222757367775272) (lf 3441009))) (node (node (node (lf 13356032135) (lf 119858981978166) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 132505178595473) (lf 133605831098546)) (node (lf 945853788350218387) (lf 12148170901) (lf 66526426767385) (lf 3260675)) (node (lf 33537319477275) (lf 103916399665309) (lf 1843297) (lf 3440975)) (node (lf 96218610196615) (lf 129206509478091) (lf 1630362445917470762) (lf 3539321))) (node (node (node (lf 111062084059275) (lf 1687630) (lf 111062084059275) (lf 111062084059275)) (lf 62125695688749) (lf 12470512453668838203410) (lf 134706483601589)) (node (lf 3691175955) (lf 101717107957911) (lf 121510733439179) (lf 3359007)) (node (lf 2080595991) (lf 4228243487) (lf 194620672491619) (lf 3473755)) (node (lf 7046897705) (lf 6241787981) (lf 68727060930637) (lf 86871082516496))) (node (node (node (lf 3154370567) (lf 138552290541646) (lf 3154370567) (lf 3154370567)) (lf 63225878454323) (lf 7852433429) (lf 16712016057)) (node (lf 819742003734659206) (lf 101717107974297) (lf 68725987057749) (lf 3326247)) (node (lf 53328528777241) (lf 113812943986823) (lf 128108608643239) (lf 3457383)) (node (lf 32438747488267) (lf 5302214727) (lf 1974385) (lf 123155503644696)))) (node (node (node (node (lf 9799024774) (lf 119857371365406) (lf 9799024774) (lf 9799024774)) (lf 7315267629) (lf 53331750363153) (lf 1666395641519816786)) (node (node (lf 1204243) (lf 136355146301546) (lf 1204243) (lf 1204243)) (lf 1089971177462849682) (lf 1777753) (lf 25636356158)) (node (lf 50029725442067) (lf 103366643826858) (lf 9298167940976811344076) (lf 3547567)) (node (lf 1482921) (lf 15638143177) (lf 136904835915977) (lf 3391859))) (node (node (node (lf 110511187435657) (lf 131953610063926) (lf 110511187435657) (lf 110511187435657)) (lf 3288719399) (lf 123709085524113) (lf 68727329415253)) (node (lf 117108525703317) (lf 16443187381) (lf 136904298930329) (lf 3350935)) (node (lf 121506840682637) (lf 139100906021021) (lf 53332287299617) (lf 3244369)) (node (lf 127004935774343) (lf 129207314800843) (lf 129207851638955) (lf 3391869))) (node (node (node (lf 95118293082253) (lf 1917034) (lf 95118293082253) (lf 95118293082253)) (lf 97318524526737) (lf 133605361344659) (lf 1135041812513849524)) (node (lf 3691175943) (lf 101167352135846) (lf 14765744330) (lf 3522847)) (node (lf 10738720918) (lf 1745097) (lf 15705358563) (lf 3375457)) (node (lf 15637749927) (lf 14832738507) (lf 13429788191944845393964) (lf 119856431841296))) (node (node (node (lf 9961593105863934033926) (lf 131956025983066) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 63225610002451) (lf 14295916693) (lf 68727329366077)) (node (lf 84628054252200188107210772) (lf 136901614297241) (lf 68725987057693) (lf 3522863)) (node (lf 10625756950164750401552) (lf 126457260597382) (lf 127558852821158) (lf 3342697)) (node (lf 102816082665643) (lf 114363102478534) (lf 1657386792527921232) (lf 136349643374616)))) (node (node (node (node (lf 581639) (lf 131951999451166) (lf 581639) (lf 581639)) (lf 12684992683) (lf 123709085573325) (lf 134706483716307)) (node (node (lf 5570256915) (lf 138554572243056) (lf 5570256915) (lf 5570256915)) (lf 4094074931) (lf 8120967257) (lf 2040049)) (node (lf 32437673615371) (lf 1548349) (lf 6510338127) (lf 3260741)) (node (lf 30239724216359) (lf 50033081294923) (lf 136904835670185) (lf 3277173))) (node (node (node (lf 221195) (lf 119859250413626) (lf 221195) (lf 221195)) (lf 97318524510375) (lf 1728595) (lf 13724918087124272185396)) (node (lf 1237015) (lf 1499191) (lf 51133398278219) (lf 3547567)) (node (lf 990895282853224596) (lf 1135011022429913244) (lf 12986944728738332016672) (lf 3408215)) (node (lf 127005875298439) (lf 981897982156300426) (lf 129758144315562) (lf 3383707))) (node (node (node (lf 918828892453732493) (lf 2064508) (lf 918828892453732493) (lf 918828892453732493)) (lf 132503030849681) (lf 133055538421906) (lf 66528306077753)) (node (lf 100615985504407) (lf 1515577) (lf 53332555817045) (lf 3195173)) (node (lf 1302678) (lf 5302198343) (lf 57731273482311) (lf 3490145)) (node (lf 12416524425) (lf 15906513101) (lf 132507057873069) (lf 136349106503696))) (node (node (node (lf 5436088337) (lf 126458870415456) (lf 5436088337) (lf 5436088337)) (lf 11289920815357093109778) (lf 14832803989) (lf 1711436585662906428)) (node (lf 101715094462601) (lf 1116994424494424216) (lf 123709890977997) (lf 3309875)) (node (lf 88521357598865) (lf 7047028807) (lf 66528037642343) (lf 3457387)) (node (lf 129205167038635) (lf 1712209) (lf 132507057856721) (lf 102265050841116)))) (node (node (node (node (lf 11208302727) (lf 1425454) (lf 11208302727) (lf 11208302727)) (lf 11879686285) (lf 132505178595529) (lf 134156727894226)) (node (lf 14161191059) (lf 7852236853) (lf 66526963769429) (lf 3162371)) (node (lf 50031738707979) (lf 68723570860077) (lf 6376087583) (lf 3342663)) (node (lf 56628540203047) (lf 58829979607051) (lf 1925227) (lf 3375481))) (node (node (node (lf 5033517067) (lf 131953878499386) (lf 5033517067) (lf 5033517067)) (lf 11812593834) (lf 63227623530515) (lf 136905641320661)) (node (lf 2080579607) (lf 11437260579666835947542) (lf 12765570287955625001034) (lf 3522841)) (node (lf 1302559) (lf 4228341807) (lf 15101206689) (lf 3539287)) (node (lf 1384489) (lf 1679437) (lf 62129722712141) (lf 3506559))) (node (node (node (lf 5301985297) (lf 128656685744206) (lf 5301985297) (lf 5301985297)) (lf 1080961228892078224) (lf 7852433491) (lf 1693419988130267192)) (node (lf 711652314142883974) (lf 66524279119897) (lf 68725718605909) (lf 3326245)) (node (lf 53328528793629) (lf 5302181895) (lf 1612345848116297766) (lf 3309923)) (node (lf 1400875) (lf 1695823) (lf 1135039063399416012) (lf 100065759117336))) (node (node (node (lf 114908697043081) (lf 136354475212896) (lf 114908697043081) (lf 114908697043081)) (lf 102816485367955) (lf 5973368855) (lf 16980549821)) (node (lf 7969714099905612644488) (lf 33539064422427) (lf 121510733455517) (lf 3522871)) (node (lf 123705863938201) (lf 7047028745) (lf 66527500754985) (lf 3309933)) (node (lf 129205167022219) (lf 62127843434569) (lf 16175145137) (lf 123155772080156))))) (node (node (node (node (node (lf 1138823) (lf 102265185058846) (lf 1138823) (lf 1138823)) (lf 4094009387) (lf 62128917192781) (lf 64329148555347)) (node (node (lf 936845489248239752) (lf 136354877866086) (lf 936845489248239752) (lf 936845489248239752)) (lf 133602945163411) (lf 1540282755513466902) (lf 139104127525053)) (node (lf 32437673631771) (lf 11584834533905444192282) (lf 123709890863261) (lf 3506491)) (node (lf 1008894837687255184) (lf 14564335817) (lf 136905372803303) (lf 3457393))) (node (node (node (lf 891803995751907463) (lf 123157516910646) (lf 891803995751907463) (lf 891803995751907463)) (lf 8707709976289488486540) (lf 132506252353741) (lf 2007157)) (node (lf 86321931657363) (lf 16443154611) (lf 123709622493337) (lf 3285391)) (node (lf 51129505521691) (lf 139100906021045) (lf 53332555800657) (lf 3457359)) (node (lf 127005338443943) (lf 113813212455051) (lf 1630362445917274154) (lf 3187075))) (node (node (node (lf 86321394720907) (lf 1785946) (lf 86321394720907) (lf 86321394720907)) (lf 62125695688745) (lf 133605361361107) (lf 1135043461982863572)) (node (lf 30238650327047) (lf 101717107859607) (lf 120960977617098) (lf 3408159)) (node (lf 4228112411) (lf 630857) (lf 194621209362531) (lf 3490139)) (node (lf 11879653543) (lf 7315529805) (lf 68727060930605) (lf 102264245534736))) (node (node (node (lf 5301854215) (lf 123159932829786) (lf 5301854215) (lf 5301854215)) (lf 63225475784723) (lf 14564368595) (lf 1121530463204868280)) (node (lf 1253401) (lf 136901614297269) (lf 53332555767837) (lf 3457325)) (node (lf 53328528777233) (lf 127007486173319) (lf 128108608413863) (lf 3506535)) (node (lf 58827831894059) (lf 12322848423588720623686) (lf 62129722695761) (lf 126454038577176)))) (node (node (node (node (lf 1105927) (lf 123155906297886) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 62128917192721) (lf 1666395641519816754)) (node (node (lf 3422740499) (lf 138554169589866) (lf 3422740499) (lf 3422740499)) (lf 1089973376486105234) (lf 6510288981) (lf 2072825)) (node (lf 50031738724379) (lf 12617998514) (lf 9298154428528259072156) (lf 3178821)) (node (lf 1482925) (lf 14564270217) (lf 136904835915945) (lf 3424627))) (node (node (node (lf 900812294115631238) (lf 136351656640566) (lf 900812294115631238) (lf 900812294115631238)) (lf 3154468903) (lf 132505178546321) (lf 68727329415221)) (node (lf 117110136316053) (lf 12685058197) (lf 136903761928345) (lf 3449251)) (node (lf 121508719763613) (lf 139100905971869) (lf 12986944728738600517712) (lf 3162451)) (node (lf 100617059360903) (lf 120410416439435) (lf 129758144512202) (lf 3416479))) (node (node (node (lf 112710479126669) (lf 1966192) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849709) (lf 133055538430163) (lf 1135043461982617780)) (node (lf 87421443301523) (lf 101167352135830) (lf 120960977617098) (lf 3178785)) (node (lf 10738720918) (lf 1745101) (lf 16242229475) (lf 3408225)) (node (lf 12416589993) (lf 15906480331) (lf 13429788193594314162220) (lf 123154966773776))) (node (node (node (lf 1187857) (lf 133055537627226) (lf 1187857) (lf 1187857)) (lf 63225878437907) (lf 14832836821) (lf 68727329235005)) (node (lf 84628054252200188107210760) (lf 136901614280857) (lf 68725718556701) (lf 3211569)) (node (lf 88521357631641) (lf 1646665) (lf 127558852591782) (lf 3359083)) (node (lf 96218878664843) (lf 13960339658) (lf 1657386792527921200) (lf 138548666662936)))) (node (node (node (node (lf 4764917767) (lf 136350046027806) (lf 4764917767) (lf 4764917767)) (lf 11611234445) (lf 132505178595533) (lf 134706483716275)) (node (node (lf 5570453523) (lf 138554706460786) (lf 5570453523) (lf 5570453523)) (lf 7852171315) (lf 6510288921) (lf 2040033)) (node (lf 50029859659787) (lf 33539064504349) (lf 6510338079) (lf 3293509)) (node (lf 56628003282983) (lf 58829979623499) (lf 1080992019110232232) (lf 3309941))) (node (node (node (lf 614411) (lf 123157785346106) (lf 614411) (lf 614411)) (lf 96768768688294) (lf 6107603027) (lf 13724936101522781667380)) (node (lf 17044108140563) (lf 31339772796951) (lf 51133398278171) (lf 3383707)) (node (lf 990895282853224588) (lf 1135011022429847708) (lf 15101305041) (lf 3424599)) (node (lf 819750800968704134) (lf 1053955576194228362) (lf 129207784521898) (lf 3408255))) (node (node (node (lf 5301739527) (lf 119860592590926) (lf 5301739527) (lf 5301739527)) (lf 132503030833297) (lf 1744981) (lf 66528305946681)) (node (lf 100615582834823) (lf 66524279136309) (lf 53332555817037) (lf 3227941)) (node (lf 1318945) (lf 56630151028807) (lf 57731273482279) (lf 3514795)) (node (lf 15637881001) (lf 15906611405) (lf 139104127639757) (lf 138548129792016))) (node (node (node (lf 5436219409) (lf 128657893703776) (lf 5436219409) (lf 5436219409)) (lf 102816619602099) (lf 16443416725) (lf 1711436585126035516)) (node (lf 119307280507017) (lf 1531963) (lf 139103322218715) (lf 3326259)) (node (lf 123705863954585) (lf 5973352521) (lf 62129454243913) (lf 3506539)) (node (lf 102816082649227) (lf 53331750412365) (lf 16175177937) (lf 1277980)))) (node (node (node (node (lf 13355786375) (lf 102266795671606) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 114912858284177) (lf 134156727894194)) (node (lf 12013723795) (lf 7852171285) (lf 66526426865689) (lf 3187075)) (node (lf 85232590831888008332066826) (lf 68723570860061) (lf 778319) (lf 3162443)) (node (lf 56628003266567) (lf 12175328513094859710474) (lf 59930565173323) (lf 3424633))) (node (node (node (lf 11476770955) (lf 133053390143546) (lf 11476770955) (lf 11476770955)) (lf 11812593830) (lf 7718264915) (lf 136905641320629)) (node (lf 3691192343) (lf 11437260579666835849238) (lf 12765570287955625000986) (lf 3244315)) (node (lf 18144022454295) (lf 4228341791) (lf 1013430876934635680) (lf 3359067)) (node (lf 3825541159) (lf 5436448843) (lf 62129722712109) (lf 3539327))) (node (node (node (lf 3154370571) (lf 131955220676686) (lf 3154370571) (lf 3154370571)) (lf 1466419) (lf 6241853525) (lf 1693419988130136120)) (node (lf 819742003801809042) (lf 66524279021593) (lf 51133398294557) (lf 3162407)) (node (lf 18144022437905) (lf 6912794631) (lf 1612345848116068390) (lf 3342691)) (node (lf 32438747504683) (lf 44535523139655) (lf 1080994218401956012) (lf 1245208))) (node (node (node (lf 97317584773261) (lf 138553498501216) (lf 97317584773261) (lf 97317584773261)) (lf 133603213615283) (lf 5973270551) (lf 16980484317)) (node (lf 7969822190145161576596) (lf 32439015923739) (lf 139103053766861) (lf 3211577)) (node (lf 123705863938193) (lf 14027399367) (lf 66528037642313) (lf 3342701)) (node (lf 837765199746654346) (lf 44535523123217) (lf 132506789224625) (lf 126454307012636))))) (node (node (node (node (node (lf 1204359) (lf 1294366) (lf 1204359) (lf 1204359)) (lf 7315234859) (lf 53331750395921) (lf 64329148424243)) (node (node (lf 936845490254913676) (lf 138553901154406) (lf 936845490254913676) (lf 936845490254913676)) (lf 133603213598867) (lf 1540282755513368598) (lf 1139544861982818492)) (node (lf 50029859676187) (lf 103916399648939) (lf 139103053717661) (lf 3522875)) (node (lf 160532187676712) (lf 15638077641) (lf 132506789404873) (lf 3482023))) (node (node (node (lf 84122371432583) (lf 126456051843126) (lf 84122371432583) (lf 84122371432583)) (lf 1433647) (lf 123709085556881) (lf 68727597867123)) (node (lf 117110136283283) (lf 12685090997) (lf 136903762026649) (lf 3293443)) (node (lf 51131384569883) (lf 103916399599773) (lf 53332555800609) (lf 3490127)) (node (lf 100616656707719) (lf 129207314784459) (lf 1630361895557480490) (lf 3219847))) (node (node (node (lf 112709673787531) (lf 1835104) (lf 112709673787531) (lf 112709673787531)) (lf 62125695688721) (lf 120410819158163) (lf 1135043461982863540)) (node (lf 2080563207) (lf 100617327796375) (lf 120960977617098) (lf 3440927)) (node (lf 4228112407) (lf 178126521466952) (lf 194621209395299) (lf 3244381)) (node (lf 12416524455) (lf 7315628109) (lf 68726792233005) (lf 1179664))) (node (node (node (lf 5301985287) (lf 126458467762266) (lf 5301985287) (lf 5301985287)) (lf 32439284424723) (lf 14832804051) (lf 2072701)) (node (lf 48932092846103) (lf 101717107875993) (lf 68725987057741) (lf 3440943)) (node (lf 53328528744465) (lf 126457663258823) (lf 127008828350631) (lf 3211625)) (node (lf 58827026554891) (lf 114912858300615) (lf 62129722695729) (lf 128653061865496)))) (node (node (node (node (lf 188423) (lf 126454441230366) (lf 188423) (lf 188423)) (lf 90673421238059478307651596) (lf 101553901350691461298487368) (lf 1666395641519685682)) (node (node (lf 5570224147) (lf 133057014022256) (lf 5570224147) (lf 5570224147)) (lf 1482805) (lf 8120901717) (lf 2072817)) (node (lf 32437673615379) (lf 12617998506) (lf 6510338139) (lf 3195205)) (node (lf 12081004712) (lf 15638012041) (lf 128108608430249) (lf 3473779))) (node (node (node (lf 900812294652502150) (lf 138550679928886) (lf 900812294652502150) (lf 900812294652502150)) (lf 4228243495) (lf 8855378520966094717072) (lf 68727597867093)) (node (lf 954862087250813074) (lf 16443220149) (lf 1117015867454554312) (lf 3482023)) (node (lf 846764701413179532) (lf 139100905906333) (lf 12986944728738600517664) (lf 3342675)) (node (lf 127005875364007) (lf 129206509461643) (lf 129758144512170) (lf 3506557))) (node (node (node (lf 918828891648401546) (lf 1982578) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524493969) (lf 119860996235410) (lf 2039929)) (node (lf 100615582834835) (lf 101167352037526) (lf 14698561738) (lf 3293473)) (node (lf 1310879) (lf 14228750536) (lf 16242262243) (lf 3440993)) (node (lf 11879653513) (lf 13758980237) (lf 139104396091627) (lf 128652524994576))) (node (node (node (lf 5435957261) (lf 136354072559706) (lf 5435957261) (lf 5435957261)) (lf 11289668611578937106450) (lf 16443449557) (lf 1711436585663037532)) (node (lf 119307280507029) (lf 136901614182553) (lf 105181121517887267174711324) (lf 3244337)) (node (lf 88521357631633) (lf 5436416071) (lf 127008761233574) (lf 3391851)) (node (lf 129204361732267) (lf 13960339654) (lf 1657386792527724592) (lf 86871887822876)))) (node (node (node (node (lf 4765048839) (lf 138549069316126) (lf 4765048839) (lf 4765048839)) (lf 15906218155) (lf 114912858316945) (lf 134706483585203)) (node (node (lf 10134659219) (lf 138555109113976) (lf 10134659219) (lf 10134659219)) (lf 4094107701) (lf 8120901705) (lf 1974497)) (node (lf 50031738740763) (lf 68723570860085) (lf 778331) (lf 3342661)) (node (lf 56628540153895) (lf 58829979639883) (lf 1117020816129196200) (lf 3342709))) (node (node (node (lf 2885902347) (lf 126456320278586) (lf 2885902347) (lf 2885902347)) (lf 96768768688294) (lf 7718215763) (lf 13724936103172250435636)) (node (lf 17044108140551) (lf 30239992635415) (lf 51133398212635) (lf 3162383)) (node (lf 990895282651824268) (lf 1135011022027194524) (lf 123709890896033) (lf 3473751)) (node (lf 1035923583082487942) (lf 1053962173263995018) (lf 1941613) (lf 3441023))) (node (node (node (lf 3154370577) (lf 123159127523406) (lf 3154370577) (lf 3154370577)) (lf 132503030800529) (lf 5973385299) (lf 66527500640313)) (node (lf 100615985488019) (lf 66524279136297) (lf 68725987057755) (lf 3260709)) (node (lf 18144022470681) (lf 6912811079) (lf 56631493189671) (lf 3162467)) (node (lf 15637749897) (lf 14832738445) (lf 139104127639725) (lf 85772107743256))) (node (node (node (lf 44533509529617) (lf 131956428636256) (lf 44533509529617) (lf 44533509529617)) (lf 100617462112403) (lf 9003002018649834406036) (lf 16980549869)) (node (lf 119307280490633) (lf 33539064487979) (lf 123709890977949) (lf 3359031)) (node (lf 123705863954577) (lf 7047094345) (lf 62129454243881) (lf 3178861)) (node (lf 129205167055019) (lf 62127843434573) (lf 16175177905) (lf 113260167282716)))) (node (node (node (node (lf 11208417415) (lf 1490998) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 132506252353743) (lf 134156727763122)) (node (lf 14161207443) (lf 12416622771) (lf 66526963769417) (lf 3195139)) (node (lf 85232590957988797898440714) (lf 68723570810909) (lf 778271) (lf 3342667)) (node (lf 10847144907794660253702) (lf 12175328519691929477130) (lf 59930564976683) (lf 3449251))) (node (node (node (lf 13624254603) (lf 136351925076026) (lf 13624254603) (lf 13624254603)) (lf 11745444006) (lf 6107586579) (lf 139104664576213)) (node (lf 30238650327059) (lf 11437260579116744491030) (lf 12765570287955624935450) (lf 3277083)) (node (lf 2214846491) (lf 4228309039) (lf 1859683) (lf 3391835)) (node (lf 3825606697) (lf 6241755211) (lf 68726792478797) (lf 83572547584016))) (node (node (node (lf 5301854219) (lf 133054732320846) (lf 5301854219) (lf 5301854219)) (lf 32439284441139) (lf 7852466261) (lf 1693419987324829752)) (node (lf 819738705199775878) (lf 11511025036863824265240) (lf 68725718605901) (lf 3211559)) (node (lf 53328528793625) (lf 12027736546106405347334) (lf 1612345298024710182) (lf 3359079)) (node (lf 58827026571307) (lf 5436465227) (lf 1135037413930401964) (lf 113259898847256))) (node (node (node (lf 114910844690577) (lf 128658296356966) (lf 114910844690577) (lf 114910844690577)) (lf 133602810945683) (lf 5570617367) (lf 16980484285)) (node (lf 7969822186296669536392) (lf 11584834534455804051498) (lf 121510733389981) (lf 3277113)) (node (lf 123705863905425) (lf 14564270279) (lf 66528037642281) (lf 3285391)) (node (lf 1053937981860438154) (lf 62128917192783) (lf 16174948529) (lf 136349911810076))))) (node (node (node (node (node (lf 1204363) (lf 113260301500446) (lf 1204363) (lf 1204363)) (lf 4094042157) (lf 62128917192777) (lf 63228563054643)) (node (node (lf 936845490254913672) (lf 131957099724906) (lf 936845490254913672) (lf 936845490254913672)) (lf 837769598330101906) (lf 1540282755110715414) (lf 778303)) (node (lf 32437539397651) (lf 103366643826858) (lf 139103053652125) (lf 3350935)) (node (lf 1417385) (lf 14027399305) (lf 132506789404841) (lf 3506545))) (node (node (node (lf 92919001391241) (lf 128655075131446) (lf 92919001391241) (lf 92919001391241)) (lf 3288719403) (lf 132505178579089) (lf 66528306159701)) (node (lf 99516339658901) (lf 12416622741) (lf 123709622395033) (lf 3326211)) (node (lf 51131384602653) (lf 139100906021037) (lf 53332555735073) (lf 3211601)) (node (lf 127005875314855) (lf 120410282221707) (lf 130307900137643) (lf 3375485))) (node (node (node (lf 112710479093899) (lf 1884262) (lf 112710479093899) (lf 112710479093899)) (lf 11215841098488869093392) (lf 133604958691475) (lf 1117027414004367540)) (node (lf 3691241495) (lf 828762948696850582) (lf 14765744338) (lf 3490079)) (node (lf 86441664369572614550798358) (lf 1679561) (lf 133606435250403) (lf 3318163)) (node (lf 11342766217) (lf 14027432139) (lf 13429734148749316948012) (lf 113259361976336))) (node (node (node (lf 5301985311) (lf 128657491050586) (lf 5301985311) (lf 5301985311)) (lf 63225878470707) (lf 16443416787) (lf 68727329366109)) (node (lf 48932092911641) (lf 136901614297257) (lf 53332555702301) (lf 3457327)) (node (lf 10625473221738958618640) (lf 113263121064070) (lf 127558852821190) (lf 3309929)) (node (lf 58827831861259) (lf 114363102478534) (lf 62129454063665) (lf 131951596797976)))) (node (node (node (node (lf 319495) (lf 128653464518686) (lf 319495) (lf 319495)) (lf 11879686315) (lf 101553310987325458780586000) (lf 1666395090623021106)) (node (node (lf 3422773267) (lf 136355548954736) (lf 3422773267) (lf 3422773267)) (lf 3825639475) (lf 6510288969) (lf 2072801)) (node (lf 50029859659795) (lf 12550815914) (lf 794719) (lf 3227973)) (node (lf 1368103) (lf 1663051) (lf 132506789159081) (lf 3506547))) (node (node (node (lf 1138699) (lf 1523770) (lf 1138699) (lf 1138699)) (lf 11142112670088899674150) (lf 8855446076609772716176) (lf 68727597867061)) (node (lf 954862087519248530) (lf 9002857885867424759956) (lf 1794139) (lf 3514795)) (node (lf 990879889489035404) (lf 1135011022429913260) (lf 12986944728738600452128) (lf 3359063)) (node (lf 127005338427527) (lf 129207314768011) (lf 1062978719843958954) (lf 3359103))) (node (node (node (lf 918828892453707914) (lf 2031736) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030849705) (lf 133055135768722) (lf 66528306077785)) (node (lf 87421443301511) (lf 100617260679318) (lf 1810525) (lf 3178789)) (node (lf 10738720918) (lf 1630279) (lf 1892455) (lf 3473761)) (node (lf 15637815465) (lf 14832771277) (lf 132507057873101) (lf 131951059927056))) (node (node (node (lf 3288604689) (lf 138553095848026) (lf 3288604689) (lf 3288604689)) (lf 11289920813158069854226) (lf 16443482325) (lf 1711436585663037500)) (node (lf 101715631349911) (lf 1116994424628740264) (lf 123709890978005) (lf 3277107)) (node (lf 123705863954589) (lf 5973286983) (lf 1908841) (lf 3441003)) (node (lf 102815948431499) (lf 13893189830) (lf 1657386792259289136) (lf 100066027552796)))) (node (node (node (node (lf 10134560903) (lf 100067235512366) (lf 10134560903) (lf 10134560903)) (lf 12685025453) (lf 123709085573321) (lf 133605898215603)) (node (lf 12013707411) (lf 7852204085) (lf 8120901657) (lf 138555110064352)) (node (lf 50031738707987) (lf 33539064438813) (lf 6376087631) (lf 3162439)) (node (lf 30239724199943) (lf 50033081278475) (lf 1117024664621220008) (lf 3252619))) (node (node (node (lf 5033385995) (lf 128655343566906) (lf 5033385995) (lf 5033385995)) (lf 96768768688294) (lf 63228026200147) (lf 139104933028083)) (node (lf 30238650343447) (lf 11437260579666835947558) (lf 50033349713947) (lf 3244303)) (node (lf 8117414157133615890572) (lf 4228341815) (lf 15101304993) (lf 3490135)) (node (lf 1035927981128999046) (lf 1053962173398212746) (lf 68727060930667) (lf 3473791))) (node (node (node (lf 5301854225) (lf 126457662455886) (lf 5301854225) (lf 5301854225)) (lf 1080961229026328744) (lf 6241820755) (lf 1693419988130267224)) (node (lf 100615985488007) (lf 66524279136281) (lf 53332555816989) (lf 3309861)) (node (lf 18144022470673) (lf 6912860231) (lf 1612345848116297798) (lf 3260771)) (node (lf 8560118009301034123400) (lf 15906480269) (lf 130307900154029) (lf 86871619387416))) (node (node (node (lf 97316510998665) (lf 133055940280416) (lf 97316510998665) (lf 97316510998665)) (lf 133602945179827) (lf 5973368903) (lf 16980549853)) (node (lf 6789122479188201341064) (lf 33539064487963) (lf 139103053766869) (lf 3424567)) (node (lf 88521223381137) (lf 7047159881) (lf 66527500755017) (lf 3244397)) (node (lf 129204361715851) (lf 53331750412361) (lf 16175145169) (lf 119857237147676)))) (node (node (node (node (lf 13355901063) (lf 113261912113206) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 123709085573265) (lf 1099011914909499570)) (node (lf 14161436819) (lf 12685058227) (lf 66526963769369) (lf 3227907)) (node (lf 1286173) (lf 68723570745373) (lf 6375989279) (lf 3359055)) (node (lf 100617059377319) (lf 120410416455883) (lf 1630362445917470794) (lf 3506553))) (node (node (node (lf 13624500363) (lf 138550948364346) (lf 13624500363) (lf 13624500363)) (lf 1450033) (lf 7718199315) (lf 139104664576181)) (node (lf 2080563219) (lf 101717107957927) (lf 12765570287405265141786) (lf 3326235)) (node (lf 2214846487) (lf 4228309023) (lf 63229100089443) (lf 3440987)) (node (lf 7046832169) (lf 7315497035) (lf 68726792478765) (lf 85771570872336))) (node (node (node (lf 5301985291) (lf 136353267253326) (lf 5301985291) (lf 5301985291)) (lf 63225610018867) (lf 7852499029) (lf 16712114361)) (node (lf 819742003801809030) (lf 11511308765289616048152) (lf 68725718605853) (lf 3309863)) (node (lf 53328528793617) (lf 127007486189767) (lf 128108608643271) (lf 3424615)) (node (lf 58827831877675) (lf 5436465223) (lf 1135039063399170220) (lf 119856968712216))) (node (node (node (lf 792721505079361672) (lf 131956831289446) (lf 792721505079361672) (lf 792721505079361672)) (lf 102816619585683) (lf 1540282755513466950) (lf 16980353213)) (node (lf 7969822190145161576584) (lf 11584834534455804051482) (lf 139103053766813) (lf 3359035)) (node (lf 1008894837821505688) (lf 15638012103) (lf 13282160193960348811304) (lf 3375473)) (node (lf 1053944578930204810) (lf 53331750412305) (lf 1085497268139327664) (lf 138548935098396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f1444bc2451031 0xff428883e29133 0x22761c1834c9137 0xfaa44fc3f107d5) (w 0x1d72450c3ef06f6 0x1ec436048a38f62 0x21c42b888788d83 0x229e20a83ea914b)) (q (w 0x1e02454c79d0f35 0x17bc455c79b0f3a 0x22be2a38566915b 0x1d32458c38507d9) (w 0x22d63cd88b38f3a 0x15c432b48b78a62 0x1b0636087489173 0x22ee35987af0d11))) (q (q (w 0x1d2245ec7b10f31 0x1ec43d748bf8f62 0x230e34488c18e92 0x228c3cc48c58a62) (w 0x15c445c8557118f 0x1bfe3d886fe9193 0x61438987470dad 0x22ec3cc48cb868a)) (q (w 0x1d82467c65b119b 0x23462ae87618d5a 0x7140c681ed0369 0x159a469c2cf0596) (w 0x22e2458c35f1162 0x22f437a48cd919a 0x22f61d484c28deb 0x165a46ac34f07dd)))) (q (q (q (w 0xf1c44e48d78392 0xf1c1f648d987da 0x1ebc3d8877e91b7 0x15c434485ef11bb) (w 0x238620d834c91bf 0xa0c16548e3882a 0x159416748e5819a 0x23a6141862111cf)) (q (w 0x1b223cfc6af0f3d 0xea422646c98d62 0x2382475c5ab0c42 0x23861f783ed0742) (w 0x172438787970eed 0x7d411e45c9868a 0x8ba477c1ab11db 0x22b445c48f18332))) (q (q (w 0x130c30885aa915b 0x184633b86750752 0xc22479c3f107d9 0x1ee434448f58502) (w 0x23e636386af11ef 0xfb247dc34f07d9 0x63c16748fd8836 0xcdc34448ff8aba)) (q (w 0xc2c480c81d105e 0x1884002809d11a6 0x2402469c5ad11d6 0x53a475c283050a) (w 0x20143ed8901819e 0x14c40a9815f02ca 0xd8447087c50816 0x1d3446988eb0012))))) (q (q (q (q (w 0x1e6c35986ab0f5e 0x188c42388b90f32 0x1a34425863f0cf2 0xeb430888430a1a) (w 0x19d42d583a1069a 0x213c248863d1092 0x22c434788450d16 0x19d42d583a1069a)) (q (w 0x14c2308c63d1092 0x206233ac40b02ca 0x8ec44b48b18672 0x1f1420585ef047e) (w 0x1e042ac818f11c2 0xd3c35986ab0eba 0x22e446487990f36 0x12442b8853d0c46))) (q (q (w 0x213c3088547108e 0x1a2c42288491096 0x184631e868f0d1a 0x18f640e833f1009) (w 0xfba3aec8d907dd 0x74c16447818756 0x23123cdc1a70ad6 0x225e419883d0922)) (q (w 0x22464c1af0ad5 0x107c1f648d3850a 0x23860ba814e91b3 0x23ae1bf85630b29) (w 0x19ba481c2a90c95 0x17aa482c62f062a 0x8e2483c2430afa 0x5e442249098496)))) (q (q (q (w 0x211427988509217 0x1e5c387490d9086 0x24460d68568921f 0x206440e88470b06) (w 0x20ba489c84f1096 0x1d2a48ac8510652 0xc2a48bc7a90f56 0x1d4c3a849198652)) (q (w 0x1c8e3c287229237 0x1bda392c7530e49 0x1b0429746ab8d56 0x24763d8873a8def) (w 0x1abc381491f8e92 0x24863d587008e07 0x1e9a381c7030e85 0x105c1a6491d923a))) (q (q (w 0x1ed4344492389e2 0x24961d588408f6b 0x13ec493c39f0991 0x1b9e35686e69253) (w 0xd32495c50f1089 0x24be420892d8822 0x196a498c51d1009 0x96c17f479f8f3e)) (q (w 0x24d63ce87329267 0x1ec439746c58d8a 0x201249cc799126f 0x1ac4374493b8676) (w 0x1e7e3cf87368dd3 0x8e2390c9350e41 0x6b4167493d83d6 0x13ee27d834c927f)))))) (q (q (q (q (q (w 0x250641184911055 0x1ea24a1c9370e91 0x1abc36349458f56 0x1bec3d286d08d5f) (w 0x1a8c37746c7830a 0xd12351c6d504e2 0x1aa436c49478e16 0x7cc11e46a9830a)) (q (w 0xc2415f823c8db3 0x252e39784849293 0x52a4a6c3ab0991 0x143c419494f8196) (w 0x254e0f9800892a3 0x16c24aac33d1031 0x151c2d6495783ea 0x256e0d6823a92b3))) (q (q (w 0x1cf24aec7b10e3d 0x2586398895f8f56 0x1cd24b1c5470c41 0x12142ad89658ec2) (w 0x25a60d6856a92cf 0xfc4b5c1ad0479 0x25b61f683eb06d2 0x1a5442785711095)) (q (w 0x10ec426496f8d26 0xd0440c49719086 0x15c42ad4973900a 0x25de29f880e92eb) (w 0x8e24bcc53f10e5 0x175c2d7497b83e6 0x1ee22d7c3a103da 0x9fc16545d78ea6)))) (q (q (q (w 0x1e0a4bec0cd0f73 0x137c43146ad8d5a 0x177a3c1c7f910f6 0xd2c21747f987a2) (w 0x1ec43b5497f8692 0x19724c1c7991303 0xd8c1f648ab9156 0xc6c0f18300930b)) (q (w 0x262621884cc930f 0x1e2a4c5c23f0475 0xec03f478b8f3a 0x263e0b5814a931b) (w 0x26460c3818b05dd 0xc2a4c9c7990cb9 0x8e24cac29d054a 0x1e8c34c499783d2))) (q (q (w 0x61400086cf1333 0x7960ee81e51337 0x1e224cec6251025 0xe2c01547898f56) (w 0x26764ce88148717 0x1a6634d86990001 0x2234dc37b06d1 0x268606b899f81aa)) (q (w 0x1dae359876b0b45 0x18324d1c01f07d9 0x1bd432e49a58c4a 0x1a6c1f549a78576) (w 0x83c0ff469b87de 0x26ae01f830e9353 0x1c124d6c4190699 0x2c40a846b18d62))))) (q (q (q (q (w 0x26be06a81508e0b 0x1e9a4d8c1990ab9 0xea41f746ff8dfe 0x26d62b8865c9367) (w 0x8e22e6c5cd0b59 0x22ac2f749b783ea 0x26e604e81509157 0x13ea341c6830b55)) (q (w 0x13ee26184f789ee 0x8e24ddc7850ee1 0x26fe10889bd842e 0x1db24e0c1c30471) (w 0x119c227476d8f56 0x271620c83ec9387 0x271e06780cb0011 0xbf24e4c53f0b49))) (q (q (w 0x1e8c39549cb8d62 0x1e8c38d472b8e16 0x248e27789228e37 0x19ca4e6c3a90999) (w 0xfbc42049cf8b6e 0x14dc04e84c693a3 0x213a4e9c14d02a2 0xd7c2b349d585ae)) (q (w 0x27661af83ec93af 0x1f124edc01d02a1 0x53c0ba89dd80b2 0x27862db85ec93bf) (w 0x24ba3afc79d0ebd 0xd323cec841082e 0x13c4261492f89e2 0x279618d87f293c7)))) (q (q (q (w 0xd324f3c5390299 0x14fc46849e988d6 0x27b629b814c93d7 0x1a3c42849ef8992) (w 0x27ce0c5825893e3 0x20624fac0591081 0xb3440e49f7847a 0x24c24fcc2d105ae)) (q (w 0x61c17849fb82a2 0x27fe0f1882e93fb 0x24ba500c4650699 0x1a4c427492f89de) (w 0x20ba502c6251407 0x125c32d4a078616 0x211c29f88489413 0x283634988449417))) (q (q (w 0x1972507c1f70479 0x26ec2d149839306 0x284e4f684c69423 0x24c428a88431256) (w 0x24ac4f383ec942b 0x285404e80dd003e 0x21041d589a1138e 0x24c428a88430a36)) (q (w 0x132442149fb93f6 0x24ac4f6851513f6 0x105c496492b9262 0x24c60e281b4925b) (w 0x285616789fb8596 0x1ace35987a70ce5 0xd1400089990e15 0x285e156864a9333))))))) (q (q (q (q (q (q (w 0xa041674a198d02 0x2876140830e9437 0xcd250fc1750299 0x14c2510c681055a) (w 0x1d4c3c34a238816 0x28961d284c88f0f 0x131c513c46f0c31 0xea41f34a298886)) (q (w 0x28b627a84c69457 0x14b2351c6a30309 0xf2426346c18d82 0x2e40a34a2f899a) (w 0xa043104a318a3a 0x28d62b2854a9467 0x1b0a51bc2750595 0x18944674a398f56))) (q (q (w 0x28f6461852c9477 0x12e451fc95f0f65 0x143426a8a418d12 0xe441cb89989487) (w 0xe141bd856a948b 0xa8c30a8646948f 0x169417d860e8c8f 0x12e4359873a9493)) (q (w 0x1cee2db859e8d67 0x292e00d83810059 0x293624289430a61 0x293e08a833b028d) (w 0x293c39eca390e79 0x1ca251cc115097a 0x103e2078345121e 0x1ca621e84331331)))) (q (q (q (w 0x243e25384a30699 0x12e43b887850e81 0x6323b8c3950b4a 0x51a528c00903d6) (w 0x1972529c33b0206 0x22de2b8849f116e 0x295643d868b10f1 0x12f252bc16d0299)) (q (w 0x270411e4a5989aa 0x296e34783349383 0xfaa52ec7b30d11 0x247c2964a5f871e) (w 0x7440154a618976 0x1a9c383871c83a3 0x16aa531c0010736 0x299e1d08a658ba6))) (q (q (w 0x1d42534c171029d 0xe7c45347878f0e 0x29b6140861a94d7 0x29be2b984070bd1) (w 0x1cce39988b30a59 0x28f2459c3fd0bd1 0x7e450e4a7189ae 0x29d61fb853094e7)) (q (w 0x6d20a4c0b10291 0x15142ab4a778386 0x175c39b4a798eb2 0x29ee24285d78d12) (w 0x28f247cc8f9149d 0x1ec44a54a7d89d2 0x69417282cc9297 0x2a0626a8a3c94ff))))) (q (q (q (q (w 0x1a243d487ab0f65 0xd123d9c66d0f53 0x1e9c33747158e2a 0x1ede3db86889507) (w 0x1ebe3d788bf0a55 0x29ea39bc7530e6d 0x234a45fc0c7067e 0x1c0fd4a7b83f2)) (q (w 0x5cc06e4a85850e 0xc0c35887ba950f 0x54c0a64a898d12 0x1be638486f89517) (w 0x2a3634482b90f76 0xfb2547c0bb05ae 0xfc41f34a91883a 0x14ea54ac34f1527))) (q (q (w 0x1eb43394a9782fa 0x14b43d6c7510ea6 0x2a6e18d82fe9533 0x6d254ec01f0599) (w 0x2a7e16482cb003a 0x18ca550c1151511 0x31c0a34aa3852e 0x237646e8688954b)) (q (w 0xd143aa87a30e15 0x2a9e2b885568e17 0x120a554c1cb0599 0xb2a3a6c74d126a) (w 0x69c2b44aab813a 0x186a557c58b155b 0xd12558c63b04ee 0x841b3470f8e1e)))) (q (q (q (w 0x2ad62b38ab38ad2 0x15b255bc3630ad9 0x297246bc56711ae 0xc04380c7010f56) (w 0x2ae6156830a8f57 0x297a55dc3ad07d5 0xe841f54abd87e2 0x4541814abf925a)) (q (w 0x2b0e17482cc9583 0x278a55fcabf0699 0x1d1c53c49e3874a 0x439486a50ae6) (w 0x12141cb843d001a 0x1c7c397889b08fe 0x1d243a987b10ec6 0xd5c287852b0ea2))) (q (q (w 0x14f42ab457387fa 0x1cbe08a84bc8e3f 0x1a22389c7130689 0xa8c32547518a32) (w 0x17223b1c6190c42 0x1ebc34445c98412 0x10f42198a448f5f 0x1cae39583448f63)) (q (w 0xae23a1c7530e85 0x2a423a4753818e 0x16ac01f83b088eb 0x3440a74a798b5a) (w 0x1c0638082fe958b 0x13543a888c10a5d 0x1a2451f84ba8ea3 0x28fe27788bc9183)))))) (q (q (q (q (q (w 0x226a563c35707c5 0x26c0044ac986ae 0x28662378a189597 0x29fa527c519149d) (w 0x143452c4a7f81a6 0x2a9619f8aa494b3 0x2932566c14d0c79 0x14345404a4d8a1e)) (q (w 0x29862868a609503 0x23a8c5130ea1 0x1a9c00046a58d4a 0x1a7634e80008d4f) (w 0x234fc69f0001 0x1b3c0c240018d42 0x1b3e36881848d43 0x612368c6d30309))) (q (q (w 0x1b5c0c246d38daa 0x836371820c830b 0xd1236ac70d0689 0x1eec34443458e22) (w 0x8363c2820c8d13 0x1d5235cc7090d71 0x1e8c38b46d78f46 0x1ad63d186b48dc7)) (q (w 0x1a7236dc7a30db5 0x1e94367469d8f4a 0x1b563d286d48d9f 0x1b4234fc7970d3d) (w 0x1e5c38746d18f2e 0x1c363be87568e13 0x1b4a000c77d0001 0x1df41a246d38efa)))) (q (q (q (w 0x1b363a386cc868b 0x1c4a352c7470d49 0x1c1c35f470f8e8e 0x1b8638386e08d7f) (w 0x1a9a379c7070de5 0x72447546a78e0e 0x191e23386468e0f 0x261a388c51d1549)) (q (w 0x146451c47138672 0x1d1e001896c8e2f 0x225a3aac51d117d 0x199c2f4475792a2) (w 0x1254246870e8efb 0x1e5e1a783e68f0b 0x24d425f8141090d 0x1e8e52e87b512be))) (q (q (w 0x2a6a3d2c395158d 0x640da47bb8216 0x22fe1b988ca912f 0x23ae2bb85791195) (w 0xc3c185821103f9 0x17b24b6c00712a3 0x1a94378498791ba 0x196c49c84829473)) (q (w 0x2a961cf83ea9537 0x289a563c1050e21 0x119c3104a2788ca 0x2fc3534acf8c36) (w 0x53a569c0c515a3 0xd444cc4ad5803e 0xf241f54ad786b2 0x2b6e04f844c95b3))))) (q (q (q (q (w 0x1d6a56ec53d0c41 0x1a9c3964adf8d4e 0x2b8e218861c95c3 0x2b9614180d50595) (w 0x131a4c3c5b7130d 0x1abc0a34ae78862 0x247425d4ae991ee 0x12ec4b08482923b)) (q (w 0x2bae21d84970172 0x19c254dc0bb1535 0x247618d810b123a 0x12e4304859b0cd9) (w 0xda41f64aed928a 0x181425d4aef8006 0x177a578c6710f76 0x2bd62d98af3842a))) (q (q (w 0x2ec2414af78b56 0x2bee2da85e895f3 0x1d9a54dc2d71535 0x1e243044afd8e1e) (w 0x171c387877895ff 0x2b7c2a045c78416 0x2c0606b814e8ef3 0x22581c15b1461)) (q (w 0x137c48e4b05930a 0x170c2e088ca923b 0x237646e85e8960f 0xd72584c5b70bd1) (w 0x2bda38cc6a70e32 0x42c5784af78752 0x137c25d4af189be 0x1e2c39f4b0b820a)))) (q (q (q (w 0x29061ca8a408e7f 0x15fa3d7c3fd0f5d 0x141c1a64b0d8382 0x1aa43bd45078a0a) (w 0x17bc0de86588ef7 0x16dc3364b0f8afa 0x2c4e17082ca9623 0x16aa58ac5470ec5)) (q (w 0x2a8c32e4b178a8e 0x18fc30d4aa38cae 0x1a9a58dc2771633 0xef41f14b1d80ba) (w 0x343534b1f8782 0x2c8e1f180331643 0x11fc242808d0881 0x1104591872c964b))) (q (q (w 0x2c9e23f8485011a 0x1322594c3cb0765 0x2c3432d4b2b875e 0x1d142764b0d8cae) (w 0x1d642a044ed8e12 0x173c1d285aa8e8b 0xf8c019839c965b 0x17bc1e285c8965f)) (q (w 0x167a2e4c5710bd2 0x1da2598c3c5077a 0x245c2964b338d52 0x2c4259bc671166b) (w 0x9c0eb4b398c4a 0x15b41bf85689677 0xc3c19381fc967b 0x1d363a6852c967f)))))))) (q (q (q (q (q (q (q (w 0xc345a0c29f0511 0x51a5a2c30f1687 0x9ec30d46f78dee 0x7e41864b478c7e) (w 0x2d2e05180a09693 0x19c2278c4f11449 0x3145224b4d8f52 0x2d461ab847e969f)) (q (w 0x113c4b6c09f12d9 0x2d561c2853a96a7 0xfd45abc5c10bd1 0x2d6e140830a96b3) (w 0x13225aec38f0991 0xa041644b5f8766 0x2d8e193818c96c3 0x2d9627e84f90699))) (q (q (w 0x16ac2d983d315e5 0x230e461852e95e7 0x2cbe597871b128d 0x14ba57ecafd0b01) (w 0x1eb6274831b0f5a 0x15a42b380210365 0xb3414e828a96cf 0x35c0d88b69859e)) (q (w 0x2db621884c296d7 0x2dbe21f80bf090d 0x159a5b8c5cf0b55 0x122c2954b738b12) (w 0xdf455a4b7589c2 0x12941a64ab58ace 0xf3c44e4b778956 0xe94532489d88d6)))) (q (q (q (w 0x57405c8a4c94cb 0x1ed43c5860896f3 0x2df613f82ce96f7 0x53a5bfc2ad0c91) (w 0x247c25e4b8182a6 0x10ec5a84b838a5a 0x136c4cc45d78bae 0x2d46224862089b7)) (q (w 0xf4e1e983cb0985 0x2c225c2c3cf0699 0x12403f4b8787fa 0x186456d861a9713) (w 0x1e5e1c7879695b7 0x1322578c31b15e1 0xea41f54b8b95e6 0x2e3e23188bc971b))) (q (q (w 0x7ea5c8c3a10699 0x1b3c3754b93842a 0x2e561c783ee8dd7 0x1c6c1cd4b979486) (w 0x124096439b928e 0x2be62498af88e37 0x2e2a2afc55f07dd 0x1e1c2f64b998752)) (q (w 0x2e765b284c89737 0x120c23f801306b9 0x11ae2358b8e8027 0x1a125c7c35f07cd) (w 0xe845b84b9f8c8e 0x245e48b867096e3 0x14b25d0c6250ce1 0x297c2cf48b5916a))))) (q (q (q (q (w 0x15e40ca85589747 0x2e961d4889e8af3 0x2e9e38787930c61 0x27a25d4c0d114d1) (w 0x15bc2b549e98792 0x23dc3a184bc9757 0x2ebe2018ba6975b 0xa6614c845d174d)) (q (w 0x19b25d8c6390c31 0x133214cc6730532 0xe844534bb38892 0x2ed61d083e6914f) (w 0x12b2209c4131359 0x17fa256c3470696 0x33c53449ad8b6a 0x275e2c289d6976f))) (q (q (w 0xfb25dcc285061d 0xf245004bbb8842 0x2ef61a784849403 0x1e4a377c6ef04d9) (w 0x12442984bbf8e1e 0x2f0e1b183ee9783 0x2ada5e2c445098d 0x11242634bc78362)) (q (w 0x6c41b1856a9793 0x159c1c488d69797 0x2f3e39b878e979b 0xd325e8c35f16e5) (w 0xd841f64bd387a2 0x288c3c385ee97ab 0x10ec2414bd78816 0x2f6e21d847e97b3)))) (q (q (q (w 0xc2a5eec5710bdd 0x3540a54bdf91a6 0x189421d8a9a97c3 0x12e44b084869537) (w 0x1bce379871492c3 0xd3257fcaff0e61 0x13a454c4ad995b2 0x102c5cd8a229533)) (q (w 0x2f8e2748b369737 0x2c1a456c5711159 0x1325f2c62f0c5a 0x42c25d4be7879a) (w 0x2fae2a388d697d3 0x2fb600e809d0011 0x7d411d81af0a91 0x2fc61d48bc297df))) (q (q (w 0x209a5f9c1f30619 0x2fd62da85b70b62 0xc3a5fbc1f5104d 0x151c2d94bf983ea) (w 0xfbc20a83b497f7 0x2ffe18d867297fb 0x205c2db8bf717e9 0x15ec2be8b06902f)) (q (w 0x15f64da88248af7 0x6324dac1f9061d 0x2fde1928bf58642 0x300608681110d4d) (w 0x1a92601c2970ce1 0xd32602c10f0226 0xc3a603c5030a02 0x302e1868c09853e)))))) (q (q (q (q (q (w 0x2982606c6250c11 0x118c30c4a6189ae 0x94411c446d88da 0x30460fa830c981f) (w 0x542609c54708d9 0x118c2264c158196 0x27040db823c982f 0x298a60dc1f71833)) (q (w 0x8411e4c1d8066 0x8ec4d4823c983f 0x245e31289169843 0x15a2611c2510475) (w 0x5bc0a64c258346 0xf1e1e383b4984f 0x247e296891f0971 0x16cc2d683cb0761))) (q (q (w 0x2efe5df8aa29853 0x156a615c2850615 0x6da463c65d118e 0x151c57a41b78392) (w 0xe241a64af5962e 0x30b62a38c13156a 0x30be13d863b0c35 0x132618c1a30469)) (q (w 0x30ce0978131043a 0x24a461ac35f0699 0x30e60c7823c986f 0xc6c38986ff139d) (w 0x30ee0c7856c8e27 0xf9a61ec75f0ab1 0xeac0044c3f871e 0x310e346887a9883)))) (q (q (q (w 0xcd2622c73b10f5 0x312610b8c47853e 0x312e11e82c5061d 0x133426484651709) (w 0xdee1f783eb06f6 0xa8c1434b858756 0xb2a626c6210c32 0xf1c1f64c4f85d2)) (q (w 0xb8407e43c787de 0x20c0c140ab8156 0x314e2df866e98a3 0x14262ac1f31689) (w 0x6ac61040518252 0x315e0d682cc8253 0x6ca62cc69104b1 0x316e2b3856d0392))) (q (q (w 0x2e4e2d98b930b55 0x169262ec38101f1 0x64c4cd4c5f9376 0x99c306419b8336) (w 0x318e3c4860c98c3 0xada632c6e9045d 0x1643e54c6784ce 0x2dfe3408b7e98d3)) (q (w 0x2692635c21f0bbd 0x7c2b64c6d84b6 0x2cfe59f830a98df 0x1322638c3f10bd9) (w 0x31ce266844f08ca 0x31d6001800701b9 0xb3416480d71595 0x31e604e861c98ef))))) (q (q (q (q (w 0xda24e2c3611389 0x3440a844198832 0x97418a82fc98f7 0x1c9c2064c7d866e) (w 0xdfc1b4440d8daa 0x1c9e20f83ea86ff 0x16ca63fc63714d9 0x1f02640c5ad0796)) (q (w 0x1f1a641c05900ce 0x320e641880700aa 0x120a4aac9551039 0x57c3e24c85818e) (w 0x14b2643c845100a 0x17442d64c8989d2 0x16b4635830c9917 0xe143314c6b9902))) (q (q (w 0x272c3444c8d8706 0x210403388049397 0x156c11688ba991f 0x8f2648c3571146) (w 0x1b5c2a24c938356 0x325e0f4818c992b 0x25cc17082e51292 0x252631e893b105e)) (q (w 0x32660d580d3059d 0x326e30d8acf1205 0x325c0c689bd1291 0x18f417082e5105e) (w 0x8ea4a4c93b12e6 0x8f24dec1cb038a 0x33c0a84c9d992e 0x328634a8844993f)))) (q (q (q (w 0x22d432d4ca38922 0x32960d58818916b 0x281a653c9bf0619 0xbba503c29d054a) (w 0x32a60e2829d057e 0x252456680ef02a1 0x20ba4a4c94918f6 0xd8c0114cab9162)) (q (w 0x32be59e8366995b 0x211a658c5470ad9 0x151c2b44cb386ae 0x32de193830c996b) (w 0x325a65cc34f0ad9 0x32ee11e823b0396 0x308265ec4650899 0x16b265fc23d03da))) (q (q (w 0x330e0f68cc18baa 0x216a653c1e9194d 0x1ffa662c3ff0816 0x53a3ffc4d509ae) (w 0x324c0044cc782e6 0x332e0d5823a9993 0x3336436849f0fbd 0xbc40d5829d059d)) (q (w 0x632667c9491956 0xcdc40e4cd1997e 0x1aa43ad854299a7 0x335e1ca83e299ab) (w 0x33662668a2f0765 0x1ffc3fb84e910dd 0x125c3438a9a99b7 0x33761ab881e9537))))))) (q (q (q (q (q (q (w 0x2092399c73317b1 0x1a1c3a64cdf8a7e 0x338e0d0823a99c3 0x30a2672c1af0479) (w 0x18844264c2983ea 0x33a6347884499cf 0x7d42d94ceb90a2 0x33be00e88ec99db)) (q (w 0x2132571c62315c5 0xd242854cf18c3a 0x336c3c1450b868e 0x336e2db880e8f07) (w 0x8ca679c1af0475 0xd3267ac24d0342 0x8ea212c4250852 0x8540c64cf7803a))) (q (q (w 0x33ee125818c99f3 0x7b46454cfd849e 0xa541e088be99ff 0x19b42f48207037a) (w 0x16aa45fc5eb0cde 0x14ba680c5ad007e 0x15c42f54d0387fa 0x94c12a818c9a0b)) (q (w 0x342601480f89a0f 0x1c8623f872107c5 0x12f2685c3290619 0x10ac1a64d0d872a) (w 0x23762db88dc9a1f 0x2022688c1e30b41 0xdf44574d1389aa 0x162c2b443898712)))) (q (q (q (w 0x345e2cb8b669a2b 0x8ea68cc18703da 0x346e0d18569039e 0x113268eca290699) (w 0xb2a1b3c367000a 0x16141a64d1f9936 0xec02745cf8b9e 0xcc40c583329a43)) (q (w 0x14fc46887b68663 0x234621d89608667 0xce619c810b1759 0x2eb641584970fb1) (w 0x1f82691c3850b2d 0x21e2692c491092e 0x349669287e90926 0x1f72693c44d0c41))) (q (q (w 0x124c3f24d298926 0x26c14547e590e6 0x8ca695c2cd0592 0x124c4224d2d83b2) (w 0x125c4274d2f8fb6 0x34be69786930fb6 0xcdc6978c7b1039 0x8e219bc33b100a)) (q (w 0x2f3c307433b83ee 0x8ea698c43b17b2 0x2282699c1cf0392 0x293269ac347076a) (w 0x25942434d3786ae 0x1a1c29f843b0aba 0xc340f98aca9a73 0x131c3c14d3b8616))))) (q (q (q (q (w 0xd4457e4d3d899e 0xae1c0802a95fb 0x13a69fc3cd0265 0x29c0804d41807a) (w 0x35165bb82eb1a87 0x2f9a5bfc46f16fd 0x14643974be7807a 0x321628e8c848e5f)) (q (w 0x1e925ecc51517b1 0x146458547a58a2e 0x2dd62878b749617 0x2baa28ec51d16dd) (w 0x145b54aeb8a2a 0x2dbe2498b7896d7 0x2bf22ebc5170bad 0x145c3b84afd86ae))) (q (q (w 0x258628a89608ee3 0x1e8a390c51b0e41 0x1406f451f8a3e 0x143c57c40db81b6) (w 0x1e8e28a8bda81bf 0x315257cc5111a05 0x14443d74b79800e 0x290628b8a408f5f)) (q (w 0x3242468c51511a1 0x8542ed4bdb8a36 0x1a7c35b806898ab 0x2b3c325861a9923) (w 0x351e0d58b689a07 0x1e7a6a4c3a90e4d 0x15aa3cfc7a30c4a 0x10ec5304d4b803e)))) (q (q (q (w 0x353626784c694c3 0x2ace45785471565 0xdea6a7c53f0ab1 0x158c0db4d518752) (w 0x1a1c54c41b78042 0x21841ff87d29533 0x1efc1ff87f49aa7 0x1fd618d8a988f7f)) (q (w 0x169c01f821503fd 0x63254cc3eb0472 0xaba6aac23b033e 0x5b46904d578662) (w 0x21c04183470426 0x1f1411c8595071a 0x1c1c1f6884107fe 0x8ec1f881ad033e))) (q (q (w 0x32ac49d8cd31942 0x35451b421385e6 0x6ac0fb80088e0f 0x1fd2690c23b0472) (w 0x295c0a687f302a6 0x211442083ff0f8a 0x1a542da8a9910a2 0xfc419b85ff0d1a)) (q (w 0x1fd649d82f31956 0x84e3fa86910425 0x1fd666989af1275 0x211254cc1511275) (w 0x54c34a8d59949a 0xd5c54c80b1029a 0x6b44238213066e 0xbcc6558cd30476)))))) (q (q (q (q (q (w 0x10641f742139276 0x84c420441987d6 0x6ac004803f0832 0x1fd411d8239035a) (w 0x84e66982f31956 0x1fd643083571109 0x15ca5f1c68717c5 0xa0c1674573877e)) (q (w 0x26bc6904d5b81aa 0x8ec0d6861b0a92 0x357e0f580089abb 0x294613b828314a1) (w 0x197c0c68ae51abd 0x8e45288d5d0c76 0x32ac11d819f0356 0x2b9666982f31276))) (q (q (w 0x357642885b70b41 0xcdc0588a8b1499 0x27ac4244d5f9276 0x3542428d210e6a) (w 0x1a1c1ab8a990162 0x2b94426893b066e 0x8ec0d68847031e 0x27ae1798cab19a6)) (q (w 0x2b961e38d3506d1 0x24690c03f0d35 0x27ac4208a9901aa 0x6ac0d682391276) (w 0xbcc6558cd30476 0x358629c884493d7 0x259a6b1c1610fe5 0xd5c4e849678d0e)))) (q (q (q (w 0x211c2b88967069e 0x8e40c781ad007e 0x35c06a80090476 0x24ec66983370162) (w 0x212c42782f31956 0x24ec0a889eb0426 0x15a459e85968427 0x15bc1a7896893a3)) (q (w 0x32ae1fe8d3693d7 0x1b3e36786fb05b9 0x359644285711129 0x2126b3c6170a95) (w 0xfc0fd4d698092 0x16026b5c5ad0b56 0xd5439445819666 0x31dc0d580089667))) (q (q (w 0x42c26b8b829adb 0x1fcc6b683ab1086 0x1c1c0a6815302da 0x210466983370d0e) (w 0x934124818d1276 0x1c1e1c782131162 0x5445c1c2c30479 0x333a6b7c3eb007e)) (q (w 0x24ec66982f301ae 0x35c64d78008999f 0x1c1c1718d6f199e 0x93412483eb031a) (w 0x334c49d87c51082 0x102c1fe88b10426 0x26840a8470787e2 0x53a6b9ccd31adf))))) (q (q (q (q (w 0x25bc4b34d759342 0x8f40588847031e 0xd3c01f815112d6 0x100442083ed07d6) (w 0x21140a681750f8a 0x1c1c1f88cd3066e 0x2152383cd731162 0x2b2a4b3c7cb0802)) (q (w 0x2b2c1644d73803e 0x1c1e383893a9aef 0x2e826bcc2770a99 0xea44504d7b8636) (w 0x16b464085de9afb 0x8fc19b88ac9aff 0x22aa456c7070426 0x1c1c109823f066e))) (q (q (w 0x22c45c18a989157 0x334c171818d041e 0x15b25c1c2130396 0x2e0c4274caf995e) (w 0xc1d6869a9707 0x86c34587f89b03 0x34841d685b107d6 0x19dc4284d838006)) (q (w 0x2b464685b7026a 0x60c4bf842f1736 0x8fc19b8687108a 0x54c6b780070bc2) (w 0x24ec669815101a2 0x1a4c109807d0f8a 0x1f412c818b042e 0xe8c01e85e10426)))) (q (q (q (w 0x3236669893b1ade 0xfb41a78a4d1419 0x5440a980b1191a 0x360c424869b029a) (w 0x35bc0018d211382 0x84c66983371082 0x24ec38385e11162 0x360e3458850991b)) (q (w 0x1e944ae877f13c2 0x36163838213047e 0x2b243d185730bd9 0x1d3c4ae89370d5a) (w 0x214426a852b0e92 0x1a1c349868b108a 0x1c1c109823f066e 0x7dc63b457386ae))) (q (q (w 0x36142b9495d8462 0x15ce421854f191a 0x73c49a8bbd12d1 0x15342d28a510ede) (w 0xf641ca8caf0a7a 0x6b410983370d0e 0x76442488b119a6 0xd3c6af8a0c977b)) (q (w 0xfc5de884107de 0x2c406b8a0f12d6 0x6b462b82c918ee 0x334c4218573108e) (w 0x15ce49d87071162 0x2ef64208b851add 0x32362a686170999 0x32bc4238d371419))))))))) (q (q (q (q (q (q (q (q (w 0x5340588153191a 0xfc16682c90006 0xcdc17982311352 0x15cc5de83d90e0e) (w 0x334c10988b11276 0xf8c2cd855c9353 0x1ab439187610bda 0x63c05884850e6a)) (q (w 0xcdc343823d02a2 0x1c1c4588213047e 0x35b22cdc3571276 0x211a646cd71000a) (w 0x2ef44d4896b0b36 0x24ec4588cd30ae6 0xf54028459b9092 0x104264821900f6))) (q (q (w 0x5342cd83af12ba 0x334c4278573191a 0x2e0c49d88b10426 0x1ee5ec886280a3) (w 0xe5425f457390ee 0x58409687f28b37 0x21141a78a4d02a6 0xec4238a1f12d2)) (q (w 0x8f42b7857104b2 0x22ac0c582a5054e 0xb440e582f10586 0x1c1c2f08213066e) (w 0x1f6c028864d0162 0x35c00488b101a2 0x24ec6698a9901aa 0x29442a689d08077)))) (q (q (q (w 0x278433a8cea82c3 0x1cd449b86ad0e92 0x1f144b4834f090a 0x1a1c0b0824d039e) (w 0x1784109823f066e 0x3443ed80b10e0e 0x193411e803b0592 0x24507884900a2)) (q (w 0x24ec54c80d501ae 0x1dfa01dc8b119a6 0x21042f783571296 0xec4238d210ae2) (w 0x8fc19b8687047a 0x14405887070426 0x35406b80091162 0xee49d8cd31532))) (q (q (w 0x180c29e861f1099 0x228c24185590862 0x188c2f7877f126e 0xb1442388ad0ae2) (w 0x1a1c01d818f035a 0x22c4109823f066e 0x2a6405880510e0e 0x333c4cf403b99a6)) (q (w 0x31dc14e82e3059e 0x93c125818d19a6 0x84c458803b1096 0x32bc2fd83ea80a3) (w 0x211233ac56902c3 0xfc420e834f1abe 0xfc42583eb07de 0x6b401d8051047a))))) (q (q (q (q (w 0x3382383c8b119a6 0x10c4267884502a6 0x13342648695029a 0x26ec2d283951086) (w 0x1a1c1a784850e6a 0x210401d884b066e 0x22ae1ca85a49147 0x212445185f912d1)) (q (w 0x19d429e81d9141e 0xb3c38380b1007e 0x93c125818d053a 0x6b40288003047a) (w 0x84c458803b1096 0x153413b82c919a6 0x283c11e803f0cea 0x93c0c680510006))) (q (q (w 0x334c0d6884b0496 0x19d601d88b10426 0x21140a983ff1a6d 0x1f1419b8695029a) (w 0x22c401d884b04a2 0x19d442387078426 0x106442088a38e0a 0x106633a803b1096)) (q (w 0x2c41d687071081 0x1c1e33a884702a2 0xcdc1f8841d1ab1 0x349a456c03b1096) (w 0x213445687470692 0x210c4588cd31a72 0x2134320861e8e8f 0x24dc2418bd90862)))) (q (q (q (w 0x104c42285310e92 0xd3c1f683f1083a 0x53442181530e8e 0xb1445188410756) (w 0x21242a4823d031e 0x3544d08707007e 0x1a1c20c81510162 0x19d44238cd3066e)) (q (w 0x212c127824b031a 0xee10988b10076 0x2142109c68d10a1 0x6ac028433789aa) (w 0x22c4669803b0006 0x7a4484403b9276 0x10661e585dc80a3 0x326a30fc2db1195))) (q (q (w 0x69c2a446758502 0x1a1e1408b611a06 0x20aa383c2730319 0x15c432c47478c4a) (w 0x1bae37582469147 0x8f2456c3af0999 0x1c1a458c707033e 0x232e187830d064a)) (q (w 0x24261908273060d 0xa045b0801d0595 0x69438382ca9277 0x10044f0494b803a) (w 0x26a624b8bd892bb 0x1922306cbcf0c19 0x2d8a324c28104e6 0xc9c4584a998646)))))) (q (q (q (q (q (w 0x35fc10d85ac9163 0x2e0e0e789d096c7 0x13325dec19f0475 0x6b41644bcf871e) (w 0x326e2188d4c991b 0x32ba667c03f07d5 0x1ea45d04cd3834e 0x12ec57186708f53)) (q (w 0x22ec3a187a715c7 0x245c2964ceb91ee 0x349e1ab8806922f 0x195a593c357164d) (w 0x34de583857b092a 0xb5c24b80bb134d 0xae613382b8934f 0x34e617182e70319))) (q (q (w 0xc2a6afcd730591 0x2ae45364d738646 0x361613a82c89573 0xd326c3c1030fed) (w 0x4546c34d89884e 0x319e01d8c669b0f 0x362e08581150fd9 0x1f626c6c1050fe1)) (q (w 0x1f2a6c7c0c70172 0x168a6c8c15b02ba 0x31943444d93871e 0x365601d87b698cb) (w 0x1c026cbc0c70575 0x359c18747018076 0x359e26681f90b66 0x33026ccc1f51381)))) (q (q (q (w 0x16a45194cc183e2 0x366e5d98449061e 0x197e33a865f14d9 0x21526cec06710a9) (w 0x17d45b14c6998d2 0x35c0a845f58b5a 0x368613282bc9b3f 0x368e1418c790595)) (q (w 0x177a63ccacb18f1 0xa5c0c243d787ae 0x12c2844da58376 0x15ca6d3c131025a) (w 0x10ec63045738e6e 0x36a61a0880498c3 0x95a44cc8991095 0x16dc6884dab8396))) (q (q (w 0x2040e682569b5b 0xa0430e4257810a 0x27f60c589fc9b5f 0x1c3a6d8c401130d) (w 0x17143394db389c2 0x2d5e2018b568b8b 0x1c526dac28516a1 0x16ca6dbc4e509c2)) (q (w 0x127453a4db9875e 0x36ce2728db294eb 0x150a6ddc6011a55 0x6bc55b4dbd8eb2) (w 0x36fe1ba8656956f 0x256c48881ad1705 0x37062c38c249707 0x27426e1c2790615))))) (q (q (q (q (w 0x1aa26e2c5691a66 0x4b26e3c2d505a6 0x6b44764dc98086 0x26ae4d583ea9b97) (w 0x6b462b8a0f1aed 0x37361e085e89aef 0x16826e7c4d71185 0x13542974dd19376)) (q (w 0x37561d484c89ba7 0x359a456c8ad11a5 0xeac1f54d67875e 0x376612782389baf) (w 0x18726edc5a90999 0x44434c4ddd8892 0x34560d18d149bbf 0x37446ca4de18a8e))) (q (q (w 0x841e34de38b6e 0x8f460c80031bcb 0x1884567844c9bcf 0x19cc2ce84bc9bd3) (w 0x25144af8ae28b3b 0x37ae0d1823a95c7 0x374a6f6c4111549 0x30c34c4dd38816)) (q (w 0x37c6208890e9bdf 0xec08a84d50ded 0x116431a45138a26 0x1bde0b5814c8c6b) (w 0x2126e7c03b1b9d 0x64415b43d587aa 0x50415e4df385aa 0x377e0868dde9beb)))) (q (q (q (w 0x1a826fbc5b70bd5 0xc640cb81911bbe 0x2a2417e8c7d1bea 0xec34486b10df2) (w 0x37be05e8dee9beb 0x272a6fcc5450ab1 0x15024e5c03b03c6 0x183a6fdc6a10dae)) (q (w 0x1e542a0860b0c6a 0x18402d86a48c6b 0x18d63ad86349bfb 0x2b8a6ffcdfd0309) (w 0x2b12700c4d5022a 0x151c6574e0382a6 0x4544998e009c0b 0x86c2d849338076))) (q (q (w 0x109c6874e01841e 0x381e0f182fc9a1f 0xe741a983f707c5 0x183a1a9c71d0e2a) (w 0x334004439d8a7e 0x38262678a3c8e3b 0x3f2556c1d31559 0x151c58d4e0b8052)) (q (w 0x1dee3bd85ca9c1b 0x14fc52e876d0b49 0xa7c15282c89c1f 0x384e01d88ba9c23) (w 0x34aa5a8c28316a1 0x297c2d14e15833e 0x38661708d429c2f 0x3e270dc0a7065d))))))) (q (q (q (q (q (q (w 0x2a044214e1d870e 0x28e41384e1f90a2 0x225426a886c84e3 0x388602a88049473) (w 0x14bc24883ff10bd 0x9244cb4e238a5a 0xc3c1088334932f 0x329c0c64e258616)) (q (w 0x1a7c35d811c9c4f 0x38a62188c848d77 0x110408e86bf0e59 0x8ec40c411d8122) (w 0x8fc0c782290d7f 0x9c604782709c57 0x8e2716c4d50ce1 0xd5c4d84e2f8492))) (q (q (w 0x38ce01380fc9c63 0x1f3a71acc8f1031 0x12443e84e3780aa 0x2f02711ce230a5a) (w 0x2f023dfc7fd0f7e 0x1efc27488951aa6 0xff43e747bf9c46 0x15aa3e3ccc50f8e)) (q (w 0x124c3ed47cf8b16 0x13541ff88529783 0x8ea662c52d0a62 0x13545a64e238396) (w 0x27564ea87da969b 0x38e66c780bb0fad 0x20524fac9f50f89 0x2ef271dc86100ce)))) (q (q (q (w 0x2aa411d4e3d849a 0x390602a87c49c7f 0x1b0656384d70d81 0x390e3a184790975) (w 0x2cf2722cb910b55 0x390c5744e478352 0x120a721ca3d11ee 0x28f457487370966)) (q (w 0x169c5944e4991ee 0x1d444214b29807e 0x13543e44e4b900a 0x344c40a4e4d8fa6) (w 0x139c27187149a27 0x139e08a8e4289c7 0x1c02721c0550f85 0x69c6954e4f84b6))) (q (q (w 0x394e346884a9ca3 0x208272ac17113e9 0x43c4cc4e57818e 0x396e0d38b609cb3) (w 0x19b433883c30b8d 0x35a61298d688b8f 0x257c72ec3bb0979 0x397e2698a5d1186)) (q (w 0x9406981b11959 0x39860248132995b 0x398e0c687071ae5 0x20b2732c2a30319) (w 0xa40404e679502 0x39ae025812e9cd3 0x4ba730c32d1cc1 0x4ba70dc1331c36))))) (q (q (q (q (w 0x39be27c8e6d8152 0x3ea6fcc6d71bf1 0x9fc1854e71814e 0x301405f8ae89ce7) (w 0x20273ac0611bfa 0x17441114e778086 0x1c02111c04903e2 0x16dc42d45d184ce)) (q (w 0x1643e94e7990b2 0x2a407d405990c2 0x183a73ec4a51cf7 0x1c5273fc2670876) (w 0x3a0e2698e8189a2 0x219a44bc1c7112d 0x4ba742c88b09aa 0x22743c32f043a))) (q (q (w 0x4643524e898086 0x24543f94e8b822e 0x3a3e3128b7a9d1b 0x174e1a685d31c89) (w 0x132a363c6c705bd 0x10d44cc44cb899e 0x20bc0f18aa09c8b 0x1212550c25b0502)) (q (w 0x2a8a599c4831666 0x13443c987150aee 0x2a0451e8e750d4e 0x16c599813f017e) (w 0x22ec3cc849100c2 0x39723c9c7b5126a 0x134c51e852b027a 0x29743a4895f0f26)))) (q (q (q (w 0x1fca3c9c4911176 0x78c5604e5d82b2 0x39d626b87f29583 0x3a460898399097d) (w 0x353a749c20f0319 0x1543e64e958332 0x3a6600e80f89d2f 0x1b0274dc7a7139d)) (q (w 0x1d0c39746c182b2 0x38de71b88109d3b 0x392274fc15d0fb5 0x632724c4930172) (w 0xd5c43f432b8656 0x1f7424f885e9d43 0x1f4424f87bc9d47 0x14b42978ea307fe))) (q (q (w 0x2fec10a8b168fa3 0x1fac24f8894842b 0x14b426a8d529d47 0x13547514d538a62) (w 0x124c3f54ea38fa2 0x354e7518d529d4b 0x3a8e0af81650fad 0x3a8c3e0815d0f79)) (q (w 0x3a8e24987e28f83 0x2102753ce7910c1 0x117c5df4ea980ce 0x2f643628a4e88bf) (w 0x3aae1fe88c48d8b 0x39344378ccd1989 0xfb23e8c7d11aa6 0x4543e14cc59a46)))))) (q (q (q (q (q (w 0x33360a380550f92 0x39426a9c3e50989 0x7e42d94e518312 0x264e45d89929d5b) (w 0xa8c1454eaf8ae2 0x3ac612081848547 0x1e64201840708bd 0x22ec4628a3d119a)) (q (w 0x2f6c3a4445f8ae2 0x28da5edc3fd0a62 0x9142f74a37819a 0x6d2759c5710816) (w 0xea45c94eb58042 0x3ae62db8d049d6f 0x1fda75dc24517ad 0x272275eca53149e))) (q (q (w 0x16dc3d94ebf83c6 0x3b0e21f86ba9d83 0x3b160d381cf0ad1 0x1f9a763c3a51715) (w 0xfb43e347e78926 0x124c3ea4ec987e2 0x2141c3802c8fab 0x8841eb402d80fe)) (q (w 0xe1e11288988443 0x24f21ebc3211b85 0xac471c48998492 0xbfe01d82fe9b87) (w 0xc0a180c03b0601 0xec17e43038076 0x1eee01d87ba85fb 0x3a4266bc51719ad)))) (q (q (q (w 0x26c1854e398a32 0x2ae61398ab89d23 0x366a53ac51114e9 0x1463c4d9b850a) (w 0x374e2868dd298f3 0x1b02111c2530445 0xec54442538a1a 0x1eae01d87aa8d83)) (q (w 0x2bc2399c50d0e65 0x6243434a898076 0x143e28787be8d0f 0x24ca3dfc5151665) (w 0x151c30c49338a1a 0x2cce19f8d9695e3 0x37ca15cc03b0571 0xcfc3a94d97867a))) (q (q (w 0x88e19282228ea7 0x381a28bc5171a19 0xec5604d0d8076 0x145628a8d309583) (w 0x3b1a286c50d1699 0x14441a94b4d965a 0x144628c8aa086a7 0x2d7a28cc51b164d)) (q (w 0x336422784650696 0x9142b88bd68a37 0x2c9e2db88729543 0x2bb257fcaff08fd) (w 0x2032576c95f0f12 0x40c7214b5f9a4e 0x2f641ab886497af 0x241466a4d27890a))))) (q (q (q (q (w 0x33562db8dad120e 0x22389c10b0e25 0x6b44e84d3184fe 0x381e24888329be7) (w 0x21ea377c0010ddd 0x67c1194e438922 0x3b1e26787a88467 0x1c4a70ac1891c29)) (q (w 0x203c3f6880909be 0x35ea389c8111006 0x381c41e4d7b89be 0x381e26b886c907b) (w 0x1fea765c18f1841 0x288a3fdc80d14a6 0x3a7c4024a5382be 0x212c55087c49d9b))) (q (q (w 0x5fa550c819108e 0x20e04380830086 0x1f120dac1c70369 0x2a2c76641c782ca) (w 0x3b4655c8d029d9f 0x3b4e1408a730a92 0x3b5614089fb1435 0x16c41f5821b0ff1)) (q (w 0x3b5e0fb83ad0472 0x2df276cc6250a19 0x24c6066897d1262 0x121276dced30011) (w 0x2cd47164edd8162 0x148434b4b3589aa 0x1ccc52b8e749dbf 0x27ec5be4ee18162)))) (q (q (q (w 0x3b8e0a8897293f7 0x210c655892518e5 0x2c406a8ee10012 0x21344238aa11dc6) (w 0x12444b98a8b12e6 0x37a434084c89543 0xc3c2a4803f14da 0x24340ca730616)) (q (w 0x2a841408ed501aa 0xc3a550cedf12e6 0x22c60f98d3b1162 0x325c0cf8e230591) (w 0x22c45658d73061e 0xc341938e629163 0x388e0f989c11957 0xfc41fe83ed1081))) (q (q (w 0xb4446388b7069e 0x9fc5be82cb031e 0x15c44588e230012 0x1cca458cecf0fb6) (w 0x35cc64b48b789ae 0x22c442348c7861e 0x33471180089163 0x7cc0cf8caa9c47)) (q (w 0x67c4634ee3859a 0x3b8c004827f058e 0x22711c9491c46 0x3b8e5f98e739ce6) (w 0x388c4584ee58652 0xb1411e48b18922 0x3b7c4588aa09c47 0x22c6425803b105e)))))))) (q (q (q (q (q (q (q (w 0x31cc1d58eab1081 0x2a8642688b71086 0x2a84340c2810d01 0x3540048a570fe6) (w 0x106c1f44ee78162 0x21044e688429dd3 0x27459f80671c92 0x201406c800704fe)) (q (w 0x15c475d87c51dce 0x20643ed849f108e 0x29dc0da80829dcf 0x3abc46289f907e2) (w 0x15c475d87c50a42 0x20643ed849f108e 0x20e773800902a2 0xc2c1d486830991))) (q (q (w 0x20147248843167e 0x9fc5ed884102a2 0x3b542a58083000e 0x211c2b888191dce) (w 0x20e76787db093e 0x5dc0218e090265 0x6d655087f30652 0x2c406680090d02)) (q (w 0x2cc420387148d07 0x28f4462876d0c4e 0x212429f8a5d119a 0x31442086a71b02) (w 0x1f140da8bdb017e 0x213442385711d76 0x3b544988009005e 0x15c475d87c50d06)))) (q (q (q (w 0x211c40c8c7b100a 0x1a0e7208818836b 0x398a4fcc2e51c65 0x6d2550ccab03de) (w 0x228442041b58922 0x4cc26785070f5e 0x9fc0048043007e 0x1fcc194830d0616)) (q (w 0x2b144028c8702b2 0x6d424881530a42 0x20e4588edf0106 0x1a120dac0070d01) (w 0x20c42546818b6a 0x1f14770845e8107 0x206442385711d76 0x2104267894c98f7))) (q (q (w 0x210c5ed8a3d129b 0x211c2b88c7b17b7 0x148469288190cca 0x1c06c88b11dbe) (w 0x15c447c8bda98f7 0x1244423882f100a 0x10c4267874c97b7 0x2f6a3a6c4cd0992)) (q (w 0x20640588c7b01a2 0x3a025edc0831162 0x14b43538c7b880e 0x32ae24f80b30a62) (w 0x5dc0218e6104ad 0xfc426784d70fe6 0x1f6c24885310a5a 0x1d243e280611956))))) (q (q (q (q (w 0x23e445d80551cbe 0x20bc4028843022a 0x3982655c02f1032 0x20412b80290a0e) (w 0x22c40a88caa9c13 0x2f6e76f808317b6 0x124451e8eab1299 0x2f6e4588bdb129b)) (q (w 0x10542838e6d0699 0x323c0218e090836 0x3b3440281590fe6 0x1dfc75987c5029a) (w 0x54c40c88471176 0x71e0e387da9957 0x22c476f8cab17b5 0x139c63d853097b7))) (q (q (w 0x18402d86a70922 0x45445d8e5f0e92 0xea475f884898f7 0x117c26784c9071e) (w 0x1db445d87490a5a 0x210c2488c8f14ba 0x19946b8880518f6 0x24044882f1032)) (q (w 0x3984195813098f7 0xcae01380290a0e 0x634024832d0259 0xcac07b82e105ca) (w 0x3340ac87f30146 0x2f847668c87100a 0x211c0048c7b02a6 0x20c4588edf0a42)))) (q (q (q (w 0x5dc07b408397b6 0x397440241598146 0x20e041884a865b 0xd3c22f83ed10ad) (w 0x1cdc1f8848517b2 0x2f6e47b88c51d56 0x133c4218ae70905 0x23dc51e8bdb0e6e)) (q (w 0x2c40688d250cca 0x22c476f852102a2 0x7cc4e0818c97b7 0x7cc1868323064e) (w 0x134435a894698f7 0x28f45118069080e 0x22ec3a48eab118a 0x4540068e5f0922))) (q (q (w 0x210a35ac82f11f2 0xbc40286b5129a 0x36e235acc7b044a 0x2f6c35a494d83ee) (w 0x1ad604188b11dbe 0x12445118e3d0f89 0x1d24004827f118e 0x36140c64bdb9176)) (q (w 0xd3c4ba818f197e 0x21043e28e3d07da 0x3aac51182d107e2 0x22ec3a48eaf118a) (w 0x2424887b50ebe 0x32ae0bb812c98f7 0x3b7c5ed8c7b108d 0x1ad635a80831162)))))) (q (q (q (q (q (w 0x7d45edc27f061d 0x36e673a884298f7 0x3b3c7018ee50659 0x5346e4832c9c07) (w 0xa2c14f82a102a6 0x12444b884829b93 0x382627f84c692e3 0x2c424189710862)) (q (w 0x14846438dc90596 0x17226e4c491065a 0x100c29e852b1662 0x10c422c8bbf0c32) (w 0x2c476e848306aa 0x180431184910ae2 0x2b6c60b8e7a9663 0x39840c64e338c32))) (q (q (w 0x14f47198b1b09fe 0xb340c7819f0ab2 0x3b343328dc91662 0x54c0a6832d190e) (w 0x22ec3cc877f0e92 0x29743b688f70e6e 0x15c429087b50ebe 0x23343118eaf05a2)) (q (w 0x244238e030922 0x37261948e729663 0x3abc168832b02b1 0x148464380a30922) (w 0x2f8476680cd065a 0x3b7c598884702a6 0x20e35a80831162 0x2124421859b1081)))) (q (q (q (w 0x3ec1c580f68657 0x270470082588717 0x1ad6019839a8b37 0x3b4a041c0831095) (w 0x20c42748b1836a 0x2cc638288b68107 0xc1a701c843109a 0x1ccc12d84d5122a)) (q (w 0x54401f80b10a2a 0x1c82719c2f30d36 0x210465983ff072a 0x10ec423853f1c66) (w 0x1aca719ca570f8a 0xc4448a838f09aa 0x16b45a485b30b6a 0x2122359c2f303f2))) (q (q (w 0x380c3f986b31c66 0x2134421843b0922 0x5ac56246b38a96 0x54401f8c4a9c07) (w 0x201445886b29897 0x12440828a608d67 0x29c2530c84d0fe6 0x2982538c7f30922)) (q (w 0xd547414a619162 0x2fc3d1852d0d4e 0x21342488bd9018a 0x38ce48d8737108e) (w 0x31405f83551331 0x1cdc3c98bd90f46 0x246c29684d309a2 0xdb44cc4e5d91ee))))) (q (q (q (q (w 0x2f643d180c5017e 0x231439b8e5d1102 0x246c29684d309a2 0x25cc40c849111ee) (w 0x3032440c139005e 0x10ec29f88510f1e 0x21344248ee51c66 0x22c40178881108e)) (q (w 0x12445408e3a8f1f 0x376409c89731032 0x36046458909031a 0x29843c781f90b9a) (w 0x22c42a586b30106 0x2bb43a545cd9086 0x124421d86250a5a 0x1ace426884910a2))) (q (q (w 0x3543c7c27f13f5 0x2a02440c9730012 0xe72458c8510922 0x3724458439d8876) (w 0x22062e6888114e2 0x1a3442884d50d65 0x26540c646b38106 0x242663d80089163)) (q (w 0x1ace44085cd0d66 0x211c42683331091 0x3b544cf89729103 0x15243468ed0933f) (w 0x27ee140830f03ea 0x2cd43f58e491029 0x24c406a86230922 0x267c346800918f2)))) (q (q (q (w 0xc2c18889fb1daa 0x173404186b30502 0xec41745cd9086 0x214401d8a808d67) (w 0x20c346882f0922 0x93c5de45cd8b9a 0x7dc2fa833a933f 0x29861c78a928beb)) (q (w 0x210a119c24f0465 0x1c63945cd8b9a 0x39cc549c03f14e3 0xd5c4924bbd861a) (w 0x10c44b68aff0012 0x2cdc26784c70992 0x212429f8bbd0622 0x76462f4925909a))) (q (q (w 0xe3c30482330f1a 0xc842648431031a 0x1fcc26784c7064a 0x3b8c1888be3166e) (w 0x2134424853f124a 0x28f464d8b7a8f1b 0x212429f878d124b 0x1e3642688470106)) (q (w 0x131c59589b90011 0x2ef41888b37099e 0xebc6394aff92e6 0x2f8e63d8909166f) (w 0x10c42a8c55108fd 0x1e6439b84c70cae 0x22ec47b8925099e 0x18945f18aff147a))))))) (q (q (q (q (q (q (w 0x211c2e6878d109a 0x2144248884d0c4a 0x1c6258c728f1b 0x19bc2b789ac924b) (w 0x1c59b49ad8cae 0x20c346878c95ff 0x10c42a88b7a8f1b 0x28f432b84cf098e)) (q (w 0x20bc70987990c4a 0xec42388f70e6e 0x21342488851105e 0x2aae04f8aaa8aa3) (w 0x1a342e6878d0aa1 0xe0407e45518106 0x3104420438186fa 0x23dc39b847f1966))) (q (q (w 0x2cde65988408f1b 0x124476d86b30f19 0x131c26484310892 0x36ba3c6c5cd0aa2) (w 0x3b6c18584491432 0x124451e4be38502 0x1aca606c78d099e 0x1e3460685cd17c6)) (q (w 0x1546041868d0aa2 0x173642884e90fe5 0x211c42685d71081 0xe061c083688f1b) (w 0x25c25f1ca8b12e5 0x1e3442149718162 0x2040148aee8f1b 0xcb4021878d0842)))) (q (q (q (w 0x25c40a58ecd190e 0x1ed449a81530a42 0x1244041800917c6 0xdf462e49718aa2) (w 0x1e3421083ed06d2 0x25cc06680a30922 0x2f847668c87065a 0x54c041852112e2)) (q (w 0x3b64428478d8aa2 0x369c188884d1086 0xcb42908c8702a6 0x210c3c9880492e3) (w 0x2aea3c9c8470c02 0x2a2c3c94aef8842 0x15445f188190aa2 0x3b1c48a478d8f1a))) (q (q (w 0x113c5de84c70622 0x10c737884d05e6 0x1484643800912e6 0x2a2c19681531d9a) (w 0x10841d583e68f27 0x1ea25f0c34f166e 0x15dc16e8db7062a 0x189451d86570382)) (q (w 0x214216ece130f32 0x1bec16e8be39c12 0x1474062869d0d4e 0x113c2488be1090a) (w 0x21343da8935005e 0x20c1588805105e 0x39bc4b9884701c6 0xcb40a98ecd0086))))) (q (q (q (q (w 0x2a2c64380090f26 0xb762a885210f1a 0x1bee54589311d99 0xc4403c80771359) (w 0xa45b28131025e 0x189451d82d102b2 0x1e643d3868d10a2 0x20bc42684911c26)) (q (w 0x25cc2908c8702a6 0xcb476680a3019a 0x1e3416e86fb1516 0x1d8a03bc0830aa2) (w 0x133427f83af0a92 0x2f8423f42dd898e 0x10c424887b5126a 0x54c0218e6f05ba))) (q (q (w 0xcb42908c871d9a 0x1bee0668b4a85bb 0xb7400484490506 0xcb4766808300ee) (w 0x15443c68a8b12e6 0xb7629f88aa80ef 0x210c424878d9082 0x289c2844793909a)) (q (w 0x1db43c9868d1c36 0x1acc213842114ba 0x7ac0f980850a92 0x303c021833b03b2) (w 0x211c1968ecd02a6 0x7ae2908c8704a2 0x3a3a213c94912f9 0x213442488510a7e)))) (q (q (q (w 0x37240508431084e 0x334423890904fe 0xcb476680090146 0x12444758656884f) (w 0xc5418c83bf0f27 0x18943d48a590f66 0x25c4428845309aa 0x210c4178115109a)) (q (w 0x257c45d8799100a 0x28c34686b314ba 0x109c1968ecd0012 0x1dc545884703d6) (w 0x17fa498c0830aa2 0x14241a383cf0b2a 0xcbc024821f025e 0x111c0cf82e11b4e))) (q (q (w 0xa0c05082cf0596 0x28c498868d13f6 0x9440f58009019a 0x2a2c7668c87065a) (w 0x1dc2a881530a42 0x58c3e241eb8106 0xa46c441638fe6 0x10c4c68e6f010a)) (q (w 0x109a10fc251181e 0x321c196821f13f6 0x7ac5458ecd0a42 0x20c2a8815300ee) (w 0x9c67f818c884f 0xb4429f81591092 0x96c3128a3b0c16 0x334050827517c6)))))) (q (q (q (q (q (w 0x2eec59b45958146 0x1654218847f069e 0x21343da89350f16 0x87c004854b0922) (w 0x321c196884702a6 0x20c03b8ecd0a42 0x7ac54584270d66 0xa0c05044278aa2)) (q (w 0x33405184270892 0x54c041821f0012 0x14846438ecd00ee 0x15440f58a8b065a) (w 0x39120f5c84f00ef 0xd3c5dd4427887e 0x165633a893a8aa3 0x4d233ac1f3061d))) (q (q (w 0xe9c26440ad815a 0x1ace5568e50874f 0x1daa498c23f1a59 0xeac538476b83b2) (w 0x25c65fc88189293 0x13a4c6c443098d 0x20404389ad8432 0x289e0f98c1893f7)) (q (w 0x2ba5a5c92f1319 0x2be07c80ff054e 0x210a4eac9d51039 0x45425d4be1822a) (w 0x293c39e8c0d9256 0x1f846c8880a9897 0x55440247c18f82 0x3a6a0aac7f30fb6)))) (q (q (q (w 0x393c6754c5d8622 0x1f1262fc92b0076 0x34b64028ceb80ae 0x36261ff8a570f89) (w 0x317e18d810b18bd 0x1f126c8c1151009 0x24844994dd99ba6 0x336e66d88109267)) (q (w 0x212a593cb2710e9 0xff44344e1b8f5e 0xe5439d4e3390a6 0x2754546881c9c77) (w 0xcb44224e459256 0x71e0e388449c9f 0x325a70dce1b1081 0x2fcc5ef4e5184f6))) (q (q (w 0xc34728830a97bf 0x3946469895097e7 0x3976021804903f9 0x16826d3c3111b4d) (w 0x398e43088591cf2 0x21ea3e7c1a30f9d 0x69c164487b964e 0xc32593c2811a72)) (q (w 0xe5433687a70ed6 0x664414476b8b6e 0x24ac4604e6d90fe 0x39be172818c9183) (w 0x35ee6bd86ff0f75 0x51a45ac92b1169 0x24ac23f41479256 0x14c6495853088ff))))) (q (q (q (q (w 0x12f2296c92b0a59 0x24ac25d44bd9256 0x12e649584b88977 0x14aa297c92b0a5d) (w 0x24ac242452b9256 0x121e4958486890b 0x12fa241c92b0905 0x24ac24044bf9256)) (q (w 0xf8e49583e28903 0x288a51ec92b1479 0x24ac51d4a239256 0x2a364958a8c9477) (w 0x22ea547c92b151d 0x24ac48e48bb9256 0x233e49588ce923b 0x1ed2344c92b0d11))) (q (q (w 0x24ac52e47b59256 0x23de49588f694bb 0x2c8a3dbc92b0f6d 0x24ac3604b239256) (w 0x2c964958b248d83 0x2a22574c92b15d1 0x24ac58f4a899256 0x1eb649587ac963f)) (q (w 0x384a597c92b165d 0x24ac5cd4e139256 0x4e49580129737 0xce2462c92b1189) (w 0x24ac5f443399256 0x237649588dc97d3 0x2dea199c92b0665 0x24ac4614b7b9256)))) (q (q (q (w 0x233649588cc9187 0x1ea23d9c92b0f65 0x24ac38047a99256 0x36c64958db08e03) (w 0x378a6cac92b1b29 0x24ac2ce4de39256 0x272e49589ca8b3b 0x2b8a4c3c92b130d)) (q (w 0x24ac6fa4ae39256 0x373e4958dce9beb 0x3192707c92b1c1d 0x24ac2734c659256) (w 0x397e4958e5e89cf 0x39223d5c92b0f55 0x24ac2e84e499256 0x117e495845e8ba3))) (q (q (w 0x3b0273ac92b1d5d 0x24ac6934e799256 0x39ee4958ebc9a4f 0x3222666c92b1999) (w 0x24ac3e84c899256 0x264e49589928fa3 0x2bb253ec92b14f9 0x24ac48b4aed9256)) (q (w 0x1de4958076922f 0xcaa440c92b1101 0x24ac59a432b9256 0x20e4958082966b) (w 0x237a740c92b1d55 0x24ac47c48df9256 0x1d36495874c91f3 0x1fea529c92b14a5)))))))))) (q (q (q (q (q (q (w 0x24ac48f47fb9256 0x7ae49581ea923f 0x1212495c74311ed 0x370c4004e838e6e) (w 0x5bc3f94d8f9b1e 0x2b6c31d818c9b87 0x20bc18d8d0c8c77 0x343642888490fe6)) (q (w 0x121a747c0671031 0x17c453c4e9b86ae 0x1c0c5f444238846 0x1b0c4af84ba8be3) (w 0x51c5278d8c8e07 0x8de11b881897d3 0x17b26c6c043025d 0x1d243bf852f078a))) (q (q (w 0x134c29743c58806 0x133c4e74eab87e6 0x3ace0fb896a9d5f 0x36275dc1cb1c29) (w 0x14c275ec003000e 0x2444cc4ebf8e92 0xb9459d4ec188ae 0x52a2c3c1a70b0e)) (q (w 0x246c2954b3b82da 0x1212763c49111ee 0x13c0404ecf869e 0x3b4e4a28a5c9da3) (w 0x1b0276ac3ed0761 0x13045794ed983c6 0x16b451a83ec9db7 0x28aa51ac1f5047a)))) (q (q (q (w 0x39221c1c38306fa 0x5dc07c4edd9b52 0x3b86348884a9dbf 0x36a43f98b311089) (w 0x1fcc26b88449663 0x257c0a1832a9dcb 0xf640a284870e62 0x5d40b68ee48287)) (q (w 0x25840a18805029a 0x16642578357072a 0x1fcc08484da828b 0xfec0298845184e) (w 0xc40a287c507fe 0x257c66b8b1f0656 0x258439a87310e46 0x50c40283d9090e))) (q (q (w 0xd5c2578599072a 0x50c382880480a7 0x1a2c4274109895e 0xd5c2cc8108828b) (w 0x96c28a405380a6 0x42653989b5109a 0x125c2498a0d109d 0x2c429e810907f7)) (q (w 0x2bfc42180d10fb6 0x35c06a800914e6 0x136e0688d2e8213 0x7e434a868f18d5) (w 0x42406a80d70012 0x214426a84b88a2b 0x34042d9867d071e 0x1cc44af8515108a))))) (q (q (q (q (w 0x10ec08484db17b2 0x21341868aff1086 0x35c0048a7303f2 0x32ea084c0b101aa) (w 0x20bc4b98515932a 0x2f6442149618076 0x281e01d8a0694e7 0x335e1a789691965)) (q (w 0x256a697c1050fe5 0x335e6598cd7039e 0x201466b88ed0285 0x2d84426843b095e) (w 0x20bc31e8973033e 0x27044b941438076 0x244454e836899af 0x15346998d35078e))) (q (q (w 0x210466b81f303ea 0x67c5b084af0286 0xec417863d12e6 0x18f40cf82cc8287) (w 0x67c6af4a9d92e6 0x7cc54e863d12e6 0x2a764b9803b105e 0x27842b8814510a1)) (q (w 0x16944c0877f0bde 0xdec1f8884b071e 0x332c4d1823f049e 0xb24166809b0012) (w 0x213429f81f303b2 0x18f44b9819f16c2 0x15b4423803b105e 0x21240a18843153a)))) (q (q (q (w 0x18f40cf8b610a9a 0x2a764b9803b105e 0x33626afc27f0a35 0x357c1644ee5813a) (w 0x67c5b081f3153a 0xec417863d12e6 0x23b466b81431086 0x25cc0cf803b105e)) (q (w 0x7cc71141438c7a 0x7cc31e830f153b 0x335e4b9803b105e 0x3b8a10ec21d0081) (w 0xb2c3838003137e 0x50c31e897319ae 0x152266bc03b105e 0x6b45f68a3318f6))) (q (q (w 0x31ee49d8b610012 0x211a711c43b00a5 0x3b9e2a68e230ada 0x50c16382731939) (w 0x18f44b9803b105e 0x6ac3dc8008993b 0xec4178cd7193a 0x32761288cea8f73)) (q (w 0xb2266bc5311089 0x6ac11e81e90e0e 0x20bc4b9863d0286 0x8c46c24eeb8076) (w 0x20bc4b98c970c7a 0x3282776c1430076 0x213a777c64d00ee 0x3bbe7778ef18d22)))))) (q (q (q (q (w 0x3bce31e897312b6 0x131c757c3111d5d 0xd6c3774bbd977a 0x10ec71c84870c1e) (w 0x1d0c3d38bbd1086 0x1dcc4c089350f16 0x212c2db85a10ede 0x256c423853f1de6)) (q (w 0x76464b828d1dda 0x2134402833f0c7a 0x214400480891092 0x50c01d882f118e) (w 0x2b2c04e8bdb12e6 0x31ec0588eeb0012 0x18f401d882f12e6 0x7d45ed8cc88287))) (q (q (w 0x25cc01d882f0286 0x19d44b941438c7a 0x8f4162803b105e 0xec417814303e6) (w 0x21120a1c63d12e6 0x50c3dc433f8106 0x281c0a1c63d12e6 0x67c01d882f192e)) (q (w 0xb3c187863d12e6 0x1dbe31e803b105e 0x25ca3b9c9391411 0x1dbc15f82731976) (w 0x50c01d882f0c7a 0x14c6148848857f 0xec41784af0876 0x1894428476f9082)))) (q (q (q (w 0x26a431287728f73 0x1e6449b84848ee7 0xafc16189609273 0x30620a1c1430c7a) (w 0x1dbc57282bf83ea 0x255401d882f108e 0x37dc425476f9086 0x15a411f856f0b06)) (q (w 0x137c6e145838476 0x13dc4284961908a 0x180c1f686710836 0x251424285a5069e) (w 0x1d243a589371302 0x60c249852d19c2 0x1f6c4268537108a 0xc4409584cf02a6))) (q (w 0x21247728a210c3a 0xe3c0ec81f503d2 0x1334187830b0256 0x26c00380b1098e) (w 0x2b340658955013a 0x50c01d882f01aa 0xa6f 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,103375185313602399072010312),(21,896308694488260742),(22,53198934889711963091337350),(29,516155),(40,132503701938349),(41,3948067152568745844799),(44,1135020365459718191),(59,9150620989088540336225),(61,103371422700243763445039126),(65,9150666050926625734753),(85,65289853396423623583121544),(86,544757697290793402271456706700),(87,534854175943384603354314457224),(109,100066162573463),(111,1540284404378034201),(132,1058448729051488407),(142,282277532887434866873424109578),(148,8633913996643820191879),(161,1294399),(162,2072696),(163,10551816850933027127318),(164,10738720791),(170,86871888822305),(172,55616380669045303061651592),(176,596757527387959531282957123718),(177,85771571437601),(194,222104838832168),(205,31131758528153741401669642),(218,9335147002462872199307),(219,128106460790951),(227,123155504037921),(232,900821639964467334),(242,32340684347767820887670790),(245,1117019163707097185),(262,128452353101016640017219596),(265,1974396),(266,1094503917571096749),(270,909831040188891275),(271,596753294081258281509347008651),(272,138554573168781),(273,8892389092256384262289),(281,1085468127255675049),(283,96768433111086),(297,3579078226247946592285),(299,72543223806133317556904076),(312,34456525915544701768908806),(332,7707625170669437038695704552898632),(337,1103514962096447634),(348,11437499272096421175318),(351,8671005645374336917638),(366,109412029908202684592807978),(382,1414163272303001642),(383,1414163272303001626),(384,1414163272302936090),(385,1414162721943142426),(405,12766200861180406939674),(406,86871888371745),(408,138551150198940),(409,4243233078742872473638),(411,138544975421531),(412,3394610777814538248221),(413,129204428857483),(415,9150666050929377599622),(418,220457719136328),(425,67797402372312750923445173886997069834),(435,8043735295270669844679),(445,14698537162),(447,128108541304966),(448,69520577260728968090386566),(449,1058466323519627465),(451,131951059410991),(452,1094503917571219657),(453,455612715245090992391564951686),(461,32039633624114613744893962),(462,13651108587333000847410),(467,120960977576075),(482,15200626076826045120544),(483,1053962173465280650),(489,130306826453197),(490,8154397742013869195409),(491,102816485187731),(497,1504246261309063238),(509,729113),(518,33853465102418673280843848),(519,29017319088589939268976656),(521,132505379938511),(524,1135037413930393772),(529,596758131924656327539518218446),(530,123709286916241),(531,4243124977508542398470),(559,2515318406800869481697668424515616),(565,1058466323519676623),(566,133605831155925),(570,73752592536779443454320793),(575,188022394601542),(576,1540279456575832086),(577,188022394601494),(578,188022394503190),(579,188021991850006),(598,136354476007629),(604,1558296054712647754),(605,1558296054712647706),(606,1558296054712582170),(607,1558295504352788506),(613,120410617757789),(621,100615985487961),(625,1837521980522823709),(627,29319845736425974954983455),(630,37480131907821365445066780),(632,129207717552333),(635,139103053766856),(637,1139531116342493384),(643,139103053611165),(645,1135028616763613340),(646,4612208489316584243260),(647,871585959134056323021737304096),(648,601694174053358496465805500447),(649,309514329630138465305336471574),(650,102816753770662),(651,12765628834750780792858),(652,6937411062853300212682058814324815),(653,8929278094398576541834),(654,1540294299177181203),(655,27506088018085959281655839),(661,1585320401323098192),(662,1585320401323098144),(663,1585320401323032608),(664,1585320401054597152),(667,120406657884223),(680,132505043869767),(687,1049465722005741770),(697,129666223386726824151810070),(700,13208413748962376736809),(701,37783396483989687744757812),(702,931000429492393648415188647990),(704,36271648864101102147436584),(705,911199133069724564779887992939),(707,72846303851798961763590289),(714,76171477315281164759916679),(717,72544220056416837224972432),(718,7708172341677700124820318760296474),(727,8670987641972487217325),(738,14020088496555383291949),(739,7707625169460437423097580949741640),(740,61147003124512628533347499552801423432),(742,138548934877277),(743,8892398125847945208020),(744,517946946456313882),(745,9335110971468507898056),(747,4243215057748501323838),(760,11621863147636018077725),(762,1135036313881665675),(774,1544798451580682290),(776,1139545412208287850),(783,299606879753503323454850826265),(794,8276139231400080858977336694308914),(797,75264598406563865749192872),(798,12215107647),(803,136355885244595),(804,9298262511619103187123),(815,9298253512116429856951),(826,102816284008587),(832,1139544860908814445),(833,11678122015),(835,623996742166819330510323900585),(836,3539006),(844,213856219643910),(845,126457730384006),(846,216055242899462),(847,218254266155014),(848,213308745809960),(849,34456525915544702910005266),(850,222652312666118),(851,224851335921670),(852,224853617901608),(853,3449143),(854,3481969),(855,3514655),(856,3547451),(857,8929264587446643253417),(858,3911088088881178435656),(860,3547417),(861,27202970889757340920266758),(863,11812519982),(864,32438948806682),(866,34759975017691208860557334),(867,4427475311459307946008),(868,3547423),(870,3318049),(871,2103172047373022330904),(872,218256548134952),(873,220455571390504),(874,216059672625224),(875,3187043),(876,102816082608267),(877,3186983),(880,3350823),(881,3187015),(883,3481903),(884,3547439),(885,1918682085339255078928),(887,17531416866987303042629638),(889,168780672630856),(890,3088695),(891,10671595673),(892,3547447),(893,7748456767556892696723),(895,3121467),(896,32989308665882),(897,1292583676697788442),(898,1302551),(899,842273747646120104),(900,218258695880776),(901,195168951697480),(902,3285347),(903,222656742391880),(904,1288059732145463322),(905,4868357726708106529163214493966366),(906,224306009833544),(907,27808651491856696322809878),(908,30830486416546749686562822),(909,6936754982421794029713),(910,824242854582894726),(911,1612413468148555846),(912,3246996296128092782662),(913,3481935),(914,3514703),(915,123708951314577),(916,3357681261970483920902),(917,186372858675272),(919,12765561280205473407007),(921,34760196396652087828807702),(923,3514711),(925,13356005721448725102666),(926,2842911),(927,3039579),(929,3514715),(930,222108463186019),(931,9150404784419448447030),(934,8080583684741732237334),(936,37782510941179012079419423),(937,1396146674501828639),(938,48383209693215),(939,74961665795165546028154912),(942,119311240388806),(943,3449191),(944,3481959),(945,9298276039463033012434),(949,3813556032844418788472745779486799),(950,3416427),(951,569520730423683300146809823295),(952,32342381650910976496230442),(953,37783396492986988106031126),(956,3911169165215450349574),(957,37480832969660159670714408),(958,111225787617547597250273360),(960,120410416398475),(961,1135030266030686301),(962,222659225526348),(963,3023201),(964,3416435),(965,3449203),(966,109415387251655096578826282),(967,69520134534379144305860742),(969,7626485627525184376429470749720620),(971,114363101438023),(973,1040440377856114857),(974,123709286916174),(975,37783396492986990253883448),(977,1540294300586934342),(978,12322906983029065515087),(980,4612231017210392854588),(981,32989308600346),(982,37782916796570231252451357),(983,4169401060405654708286),(984,3357681263619953197062),(985,563013732344234046),(986,3440702),(987,3473470),(988,138546586230899),(989,11585118278274758623261),(991,846782120068758964697514983430),(992,1008893188151312417),(995,1080977169931051089),(999,1121523314097250473),(1000,7140032177226632345236223594078240),(1002,702645111263797276),(1010,1053965468308422745),(1011,1080947480969617497),(1018,1135033563760001095),(1020,1135039063399211180),(1021,708171221535739103332985470998),(1023,1134992874514653275),(1035,500184299868538469886584078382),(1054,1117015865373171770),(1085,9298240005718076661856),(1088,8929278100436763000870),(1099,126455515504777),(1100,96218878451851),(1101,12322934001327489499206),(1102,14832836817),(1103,13893189713),(1104,13893189833),(1105,13872496542763753201720),(1106,9150621011627119288416),(1107,129206509478033),(1108,3449209),(1109,13355924648408021327914),(1110,73450914497707145518538886),(1111,1094503917638443206),(1112,102816753746088),(1113,13577312604388730871887),(1114,36574286124867380446691360),(1115,34760196392146835175874582),(1116,13872496542763753201752),(1117,3383358),(1118,1058466873409683663),(1119,63145794036037720617211347521329856569),(1120,414381199000584218),(1121,436899746759032864),(1122,436897547735777312),(1123,1139513522008744104),(1124,1044962120431952007),(1125,842273747042107549),(1126,4464634545523806371902),(1127,544999332492329016),(1128,4243165518151660650518),(1129,1094477525801844870),(1130,13893189703),(1131,9150666051479267770566),(1132,123708951281809),(1133,113813212455110),(1134,4612194984016132833342),(1135,4464621029225822404656),(1136,123705729663121),(1137,116562259992721),(1138,1094475876802961555),(1139,8523418188582915293334),(1140,73450766883216111613165715),(1141,36573880323514957748928556),(1142,129205167055014),(1143,1058448729051619463),(1144,91277699689437103546294314),(1145,13893156945),(1146,1094478076094898346),(1147,3506238),(1148,3357586677029776121878),(1149,13960339527),(1150,113812943978641),(1151,108205613165563492789141574),(1152,87971601784967),(1153,1135043461982617785),(1154,14020088512500382261301),(1155,13577348635934796931113),(1156,8670811988390866665606),(1157,88521223381088),(1158,121504357154906),(1159,123709622419609),(1160,1044962122311065775),(1161,8338468814851498491950),(1162,103914385932346),(1163,309521584070576447957808676896),(1164,139100771729565),(1165,3514721),(1166,4612208486017445355549),(1167,29319845736440270149992480),(1168,3416379),(1169,1013431426891784399),(1170,73148092602863097230909579),(1171,120960977592525),(1172,139102919450829),(1173,2842686),(1174,123709286916303),(1175,123709890977992),(1176,96218407903275),(1177,1032515439619671655611281924127),(1178,3449175),(1179,3383639),(1180,207263847989270),(1181,1094477526137757831),(1182,96768768712843),(1183,1040432131183337622),(1184,1117015865104736310),(1185,2892119),(1186,3416445),(1187,213310893555784),(1188,133055605497995),(1189,6899911046515666509959),(1190,1058470171944280203),(1191,87971601784979),(1192,1053945129088696458),(1193,842269349062525062),(1194,12215238719),(1195,1062978718233223343),(1196,1094504467595583658),(1197,127005875372207),(1198,111225787599529898527817745),(1199,3416411),(1200,5940567732801147478107),(1201,1094503917571162290),(1202,2941271),(1203,8265069165717538734161),(1204,1044962120432017583),(1205,127005875364010),(1206,1053958323832209555),(1207,15100354663),(1208,129205167079470),(1210,13208413754460270542886),(1211,8633787858466026315806),(1212,8634085096041432768608),(1213,102816149790859),(1214,842274297670213779),(1215,1080987070167130256),(1216,3383659),(1217,1634873192169013304),(1218,127007553347719),(1219,4612194984014522073136),(1220,14698496083),(1221,11745411121),(1222,133605428519125),(1223,87421711753366),(1224,136351858475181),(1225,544992735422562360),(1226,12550873269),(1227,102816082665617),(1228,3099395317538511470598),(1229,1918659564040838266886),(1230,9298275992726473170974),(1231,132503433502889),(1232,100615985488010),(1233,114363102060679),(1234,13651153631026661179442),(1235,4464580474287509782553),(1236,12618117945200270843926),(1237,936862534497353867),(1238,918831641232777354),(1239,12282224787),(1240,13208332681418425950255),(1241,129207314800838),(1242,129205167079563),(1243,129205167063215),(1244,14161272979),(1245,3481963),(1246,12416573609),(1247,12685009069),(1248,11745444009),(1249,134706416476306),(1250,132505044328583),(1251,87421443301514),(1252,13355960682153647882282),(1253,481918149437308975),(1254,129207314825423),(1255,14020088508102268911676),(1256,9150666051479267508390),(1257,123709756268691),(1258,136351656902713),(1259,1085494518957596873),(1260,127007553347785),(1261,11208482951),(1262,9664323631),(1263,1013397337399746607),(1264,13577366650333239574576),(1265,1058469622188753101),(1266,85770296074299),(1267,15101206687),(1268,121510599155912),(1269,1040432130981437511),(1270,15101304991),(1271,123709756620959),(1272,1843324),(1273,1080963428250878096),(1274,13825605679),(1275,11409866798),(1276,65288746528713412862705809),(1277,62871669612204502599942280),(1278,136351858401432),(1279,102261762416683),(1280,121510196502728),(1281,1843320),(1282,123703447691379),(1285,128658296430691),(1286,2039904),(1287,129204361674891),(1288,1914089222441615402),(1289,123709756686495),(1290,8486326530506415587462),(1291,1135043461982617789),(1292,136355885326525),(1293,1094477526070509718),(1294,133603213631658),(1295,15100797073),(1297,12987016787981636993041),(1298,129207382008013),(1299,8486344547104015343750),(1300,133605831172309),(1301,1058466322915647686),(1302,123709756686493),(1303,14698561741),(1304,10551816850933027127321),(1305,1094498968359362743),(1306,73148720008348131512508591),(1307,828762948898070675),(1308,9298276025712023183453),(1309,4612231017210124419128),(1310,436899747295903776),(1311,8670983144970466771151),(1312,3948017612972844769342),(1313,4612122917624525439038),(1314,27506161805062804009533446),(1315,127007620407462),(1316,7505387856700126030729720984199195),(1317,109412682498185),(1318,3579064711052024610838),(1319,10551947470165694996502),(1320,73448995856160252103032966),(1321,12987016787981636984849),(1322,123153624793184),(1323,10671595665),(1324,12765709902292852490266),(1325,1013413832088191132),(1326,3407934),(1327,13960339531),(1328,113812741693515),(1329,32039412254177976394006534),(1330,1139539913509396685),(1331,1139539913509298381),(1332,87421443293329),(1333,120410416455825),(1334,1099011914909311159),(1335,13577312604388663763017),(1336,133055605457035),(1337,1540350927046377494),(1338,12987052816778052313120),(1339,1035925232752582790),(1340,8707921672962785788108),(1341,8966176068551625236614),(1342,4612122915973915475997),(1343,100616656593031),(1344,4612122917624927993888),(1345,1855551773738893372),(1346,56221766037669437796352171),(1347,68008792693332682669703302),(1348,940939013525403965817992208413),(1349,1302561),(1350,279253966913945622),(1351,544969643463688217),(1352,132506252337350),(1353,133055605203083),(1354,113813010128967),(1355,8302025743848535433361),(1356,139100906021032),(1357,37783396492986988576038937),(1358,6899906540717217079435),(1359,8486331036855090659496),(1360,1139513522344231051),(1361,931043344219167655751412547668),(1362,120410483581133),(1363,13208413754460270772294),(1364,824256049930616982),(1365,116010826260627),(1366,1040455771153162409),(1367,1121523315976364201),(1368,1121529913046130869),(1369,8966176093294126809288),(1370,1044962122311344334),(1371,1040455772629491847),(1372,1094498966815826101),(1373,129206576603275),(1374,13892198475),(1375,1058469621718966472),(1376,94904624852840169098043423),(1377,1121496923670519958),(1378,100616052662425),(1379,10551947467966671740957),(1380,12322934004627232383050),(1381,98416425255046),(1382,12215124031),(1383,133605831123122),(1384,1841989291568349190),(1385,224852208443402),(1386,109412145684615),(1387,3099408830539973672970),(1388,995412079841763528),(1389,1099011914909565140),(1390,133604757094499),(1391,195164521971718),(1392,186368428949510),(1393,1032515441575152628765896966170),(1394,8634112174271025463430),(1395,14765744211),(1396,279240771163602966),(1397,36574249208860681309470745),(1398,1032479775976032704315389599826),(1399,1085496716705276043),(1400,1099011915513651410),(1401,9298240006267967611082),(1402,76171292834334579537576138),(1403,76171182131347190535807180),(1404,12987016787981905813536),(1405,1657454962584387664),(1406,36271648783040158756298792),(1407,133056679338123),(1408,100616052662407),(1409,10551816850382935760913),(1410,1040445877024604298),(1411,37783101318056363772248104),(1412,13577366650333239771216),(1413,12765709898993713274909),(1414,931039717331005828323848421448),(1415,113652604392412726822567977),(1416,14020088509751939129436),(1417,824258249557745814),(1418,76171477315286115515269330),(1419,1094504467595583690),(1420,1139544311555596466),(1421,1139544311555612853),(1422,1842015680384352262),(1423,1504253408134668358),(1424,224851671531530),(1425,123624987840968476690931730),(1426,103375628089504463544025158),(1427,75264598429064819509657769),(1428,130305953980587),(1429,129207382007947),(1430,1085496717980950733),(1431,6774587278111916776881606179225670),(1432,554644289949976346594648645664),(1433,1396146674501730335),(1434,37783211944481459865616416),(1435,15436726343),(1436,114852565094406983399596124),(1437,87421711728785),(1438,127008761258150),(1439,9335106446426121814154),(1440,1089975025887764626),(1441,8929066404873313271954),(1442,1089973926376063122),(1443,1139544311555645621),(1444,129205234262155),(1445,1094498419207741640),(1446,1135036313882026189),(1447,225330477507074490446970544146),(1448,1094498968963309715),(1449,8929278090550621724846),(1450,8597196169225585631392),(1451,13577366650333038387277),(1452,13577366650333038239821),(1453,133603280773303),(1454,14765744203),(1455,1035941174596657182),(1456,1094477526137757862),(1457,9298240006267967250602),(1458,121510733349021),(1459,8560329705972183711912),(1460,8929061901822569136274),(1461,8929264565456209174663),(1462,120960977551443),(1463,436893149017923609),(1464,1085496717980852429),(1465,1121523315976511686),(1466,1585335794821406800),(1467,136903761952921),(1468,1089973926376104075),(1469,522480785270915134),(1470,842273746773524627),(1471,134706416558269),(1472,10671538209),(1473,9150666051479267631279),(1474,14698537099),(1475,111225787599529900205940815),(1476,6494033124652764766344),(1477,9298240006267967594698),(1478,129207314809039),(1479,1040445877025063113),(1480,1058462474557808840),(1481,8670987639222433071242),(1482,13893156939),(1483,62569216638713534616322110),(1484,9298240006267967594703),(1485,34156139337730741036646417),(1486,120410080870557),(1487,76473708738656327737770163),(1488,14020088512500852293692),(1489,13356379571894910541922),(1490,129207314800721),(1491,36272091640008665385730100),(1492,100615985504401),(1493,127006881923177),(1494,1116992773347287094),(1495,2434178864865948489930935166894132),(1496,1121529913046376658),(1497,133605361270931),(1498,1058460275534569670),(1499,87421443252359),(1500,133603213525139),(1501,132505044304017),(1503,7626493056676983223126425174900808),(1504,10201342041),(1505,127007486197895),(1506,120960977641619),(1507,1040455772629557383),(1508,133605428519059),(1509,1044962121035997319),(1510,9150666051479267909830),(1511,14698561611),(1512,1121523315976560841),(1513,130306356682952),(1514,114363102470279),(1515,6862837339606898417691),(1516,1540294300586934294),(1517,102816619511955),(1518,13577348635934461657136),(1519,1094478076094832774),(1520,119850727104539),(1521,120410617389180),(1522,37783396502006285545832488),(1523,111611974123661),(1524,708157923277643610149401911318),(1525,74962367014719950362837190),(1526,116009685147786),(1527,8375664079363223412871),(1528,1058472920723611783),(1529,1094478076094832808),(1530,851283145454321821),(1531,103916399558813),(1532,129205167079599),(1533,1094503917571096746),(1534,70730204169238078947467402),(1535,14020088505352482938909),(1536,1842004685268148230),(1537,14020088496554242416693),(1538,1824007878944710662),(1539,123709890822301),(1540,103916399665322),(1541,12550840490),(1542,12765561280206010277919),(1543,132502896590993),(1544,129205234262191),(1545,1094503917571219669),(1546,10671562899),(1547,119861331779730),(1548,1035927981598785670),(1549,8671005642625087791238),(1550,3911061066183835009030),(1551,109413152407687),(1552,1053944579131490442),(1553,132502896558225),(1554,1044962122311000233),(1555,15100797085),(1556,71032730812578761746538634),(1557,133603280773267),(1558,8966176092743431471308),(1559,1121529913046163637),(1560,1040428282691272873),(1561,66498447071048940081250442),(1562,1040448076048335047),(1563,9335092953221707718855),(1564,11745443879),(1565,127008761233447),(1566,1896072624640639014),(1567,114363102445643),(1568,986402131471908998),(1569,132506184548448),(1570,896344759033901351275193958474),(1571,1135011021960085660),(1572,1135011021960126620),(1573,27808651527885493341773846),(1574,8966135548799832473746),(1575,1121496924475826326),(1576,554660008236449403129769853064),(1577,14020088509751536091181),(1578,1080994218401956011),(1579,1040432681274695830),(1580,1121493625538412688),(1581,8523413684433464967302),(1582,15200968365793304469596),(1583,8965680620359905665053),(1584,13651113095329869160503),(1585,1878064824006098994),(1586,279249568330498086),(1587,11437499272096421175334),(1588,1008919575893114927),(1589,9298240006267967332522),(1590,13651396827605965365330),(1591,1040455769877831815),(1592,1657439569421631536),(1593,133055605457042),(1594,100065759912075),(1595,828762947891486858),(1596,1099011909875818634),(1598,11585118260682304167978),(1599,9335174031210079281335),(1600,129207784546474),(1601,113260302041135),(1602,1540279456575709215),(1603,123155906691105),(1604,12987070831177165439005),(1605,1085496717980573866),(1606,1040432681274720431),(1607,13825720367),(1608,2877899250978227568646),(1609,100617059385479),(1610,213862662881379),(1611,842272098110234792),(1612,824256600088977543),(1613,14697603155),(1614,1085464828720046111),(1615,10671562887),(1616,1974368),(1617,16174227545),(1618,100616522227758),(1619,12550791341),(1620,136351858450599),(1621,6936682920978861400204),(1622,8523328107792261324935),(1623,1040455772562309254),(1624,1094503917571063974),(1625,15435685959),(1626,1094503917638443174),(1627,139100771688618),(1628,127008760971335),(1629,842274847224881318),(1630,121510666330258),(1631,837765749569536138),(1632,1139539913509134509),(1633,1139539913509036205),(1634,9150666052577504313512),(1635,123705729687702),(1637,100617126535303),(1638,5801308944721869720671272428625942),(1639,114363102224523),(1640,6862999539571422969994),(1641,8523413688831578546310),(1642,4237642543515028428393852329292736487647207468),(1643,1585390220042960928),(1644,1053962723422486666),(1645,8855491084563197567006),(1646,927841585709244470),(1647,8486321992267675230262),(1649,96768768680071),(1650,127005338452103),(1651,124258908258418),(1652,2072672),(1653,9664323615),(1654,1058470170803527855),(1655,1058448728514551943),(1656,134154512908402),(1657,127005405601927),(1658,788223404620783751),(1659,96768768532615),(1660,130304208887976),(1661,1085466478122492072),(1662,132503232192687),(1663,1085496717980590253),(1664,129758144512139),(1665,9298276039463032750258),(1666,13577348635934797389872),(1667,132503232192657),(1668,65289410570967669760229521),(1669,139100771664029),(1670,94909975052706117683920943),(1671,132505379938449),(1672,13355929156955920621615),(1673,9298140884736309698590),(1674,1121523315976298665),(1675,614090803558139179633424580776),(1676,5030631863957386563715866889134251),(1677,127008761045161),(1678,1094498968963481800),(1679,76171477315281164491440278),(1680,1035941725225443462),(1681,1117024664621293736),(1682,136354475475033),(1683,103371644061172647422713878),(1684,927825092632322126),(1685,8929061902373466046630),(1686,10604380239),(1687,85768014127131),(1688,842273747645841542),(1689,15637799081),(1690,1053962173465305226),(1691,7626495532557135621407211329585192),(1692,136901614297260),(1693,846779546028138630),(1694,1135030265493815389),(1695,8117490741968861659293),(1696,918845935957803149),(1697,65288783476248604570755208),(1698,75263159357832243644145800),(1699,73146875099735434166681735),(1700,1058469622188728465),(1701,1044962118284271751),(1702,14698561629),(1703,13208386729564038815782),(1704,15772377295),(1705,8117553796213345214663),(1706,824257699667894444),(1707,623995531137845708197954027668),(1708,8264537705774250721302),(1709,1094475325906346131),(1710,13356577678601401155626),(1711,599233709255173257482537951370),(1712,14027071584),(1713,85768416796697),(1714,9298276032309361516649),(1715,1058472370967634059),(1716,8892267487368991449233),(1717,8707921672960638042284),(1718,6789226074074862731402),(1719,12282224778),(1720,100615985381510),(1721,139100771754162),(1722,100616052662410),(1723,8671010147324763955334),(1724,1053967119656853683),(1725,37783396492986988307562525),(1726,129207314800841),(1727,9298240006267967209642),(1728,129208052998283),(1729,2039932),(1730,828762948898177171),(1731,981870484633411611),(1732,716158658924912719),(1733,711654509138894875),(1734,8117288054694178070667),(1735,100066162573335),(1736,86867525984283),(1737,1630414672786972714),(1738,3473467),(1739,11437526291494759424041),(1740,129205167055017),(1741,8966176086144348250259),(1742,1008919572671488031),(1743,12282224775),(1744,93694038682141518159069203),(1745,1099011912090706067),(1746,1819518574713471015),(1747,5111721883152100106344666978459709),(1748,10603716655),(1749,1080965627274182828),(1750,109412398870107956040917039),(1751,1099011913835569335),(1752,37783101309046415067316241),(1753,1824026575072108616),(1754,1094498968963342483),(1755,1837537373954220104),(1756,119857237205085),(1757,6863017558368784269427),(1758,222109000056931),(1759,13872496542762075299913),(1760,1085494518957334697),(1762,9150666051479267565734),(1763,1842038771873669164),(1764,9334894775043202564230),(1765,1058472918575931567),(1766,13577312604388730839117),(1767,3579078221850168524829),(1768,1914089222441812010),(1769,106390084321065885076029457),(1770,129207382008015),(1771,120410483581067),(1772,106390785351392678063595552),(1773,1058470721700380843),(1774,1099011914439475347),(1775,1751932692720738310),(1776,9187573052624927580329),(1777,4612194984015730008106),(1778,8634058125025498710151),(1779,70730646931628243549544618),(1780,1094498968896159890),(1781,127005405601961),(1782,123709756661965),(1783,1751930493697449994),(1784,1013429227197423769),(1785,74962256293718160435437736),(1786,37781108826483329887191071),(1787,13577366650333239771184),(1788,117581244339748101895807014),(1789,3911169165217732329512),(1790,222654258995218),(1791,1918673077040220200978),(1792,129206173704365),(1793,100615985537177),(1794,8966176092742692946054),(1795,9150566911255912357917),(1796,139102919475357),(1797,65289410679054060817121425),(1798,9335147005214604058805),(1799,4243233078743140909098),(1800,103916131229862),(1801,3383355),(1802,8929061902373466005673),(1803,13356379571894910541866),(1804,65288746582760457151651976),(1805,8855364950236311781438),(1806,65289705903524282327285908),(1807,9298140851200600817696),(1808,10603585553),(1809,4243233078744281899071),(1810,1135009922515615900),(1811,102816418226344),(1812,1540347076943470623),(1813,401447),(1814,14020088509750865256508),(1815,96218878656657),(1816,13208332681419029930031),(1817,8855419053355559501905),(1818,13825851550),(1819,1080950781652107311),(1820,12765628834200420605963),(1821,109412398870107956041179215),(1822,100617059377297),(1823,824254950418989206),(1824,9664061471),(1825,1135030259722166361),(1826,9150404799259163901974),(1827,1040455772226789511),(1828,3579078211952751927321),(1829,65892286903127867344273440),(1830,9298140877039728304144),(1831,123155906789409),(1832,8966171564951662051462),(1833,2072688),(1834,927830044595920943),(1835,981884780364947479),(1836,225330477396380492665574211590),(1837,8966158054153451397289),(1838,8633859946850014077069),(1839,3579078220201102409754),(1840,9335043388333549133969),(1841,896344759624742151614636867626),(1842,134702188298408),(1843,623976789503702350425024282656),(1844,7674750846159474008204),(1845,8117490718327281189009),(1846,8855473083357954695207),(1847,833266548458487961),(1848,65288783476248604570755222),(1849,846779546564903046),(1850,4464621029226359275576),(1851,7674566196924947456136),(1852,4612208498113751253054),(1853,86446239585456102966550550),(1854,75263491412736369298186390),(1855,13651108582384392953911),(1856,4169401058206027333664),(1857,235851150311446),(1858,9298212975316300472413),(1859,623988277693617491513454076052),(1860,707145415577936006),(1861,1824007880823758854),(1862,103912170799132),(1863,11677589535),(1864,103366643605651),(1865,98967926169768),(1866,108203104088588605979025455),(1867,1053921484755820575),(1868,65288156192370657376403591),(1869,1540287702913114134),(1870,15827720796441258975263),(1871,83569393541151),(1872,1080990361922953287),(1873,1035911484024823897),(1874,1134990677303369817),(1875,9298240005716868702286),(1876,13824811039),(1877,12986944727088460570656),(1878,1058470170803527819),(1879,14020520895449146466411),(1880,14905478146905801613352),(1881,1058472918307430539),(1882,1035937327380496551),(1883,71032730817082911062605962),(1884,111225787635561995961163824),(1885,8929061901823307538601),(1886,86871620378763),(1887,1855536378696826912),(1888,28110587807869520008265734),(1889,284753412928999532792377327622),(1890,1040455771018895529),(1891,544988887400448062),(1892,1080972771884539985),(1893,1053944579131260967),(1894,86871619936289),(1895,188029843734550),(1896,515044717905919163514049609864),(1897,3121214),(1898,8043717277023668322442),(1899,9298240006266692165771),(1900,481917599077490714),(1901,76171182131347190670123219),(1902,47756148952981558815612953),(1903,65287787225962336526409864),(1904,2039920),(1905,846779546565206150),(1906,8634062628074296598666),(1907,4908922539870042708493290447691839),(1908,932356187030601873),(1911,132506587684998),(1912,1974392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fcc4228493116d 0x34540c683d70d26 0x14426854d0ede 0x2b340a98955000e) (w 0x1d2e421803b105e 0x1a4c42284931669 0x1874311863710a2 0x210c56681530e96)) (q (w 0x255418781e917f2 0x22aa3a5c03b105e 0xd3c1e3884115ba 0x1e6449b8981090a) (w 0x210c30e86230cb6 0x231a45bc84f1092 0x1dcc3b788511a36 0x125c45b884d0a9a))) (q (q (w 0x7643a5884f13aa 0x1f6c0038005061e 0x20bc4aa8bf91086 0x25823a5c3110076) (w 0x1d2c185476f89aa 0x26c04e80cb0a6e 0x50c01d882f01aa 0x1ab42c145378162)) (q (w 0x12e4423884f0e82 0x10ec7118a9b0a9a 0x160e42483950c02 0x15b40ec853d0ee1) (w 0x1d060298847047a 0x26045f98c5d1095 0x15ac4558d330bf2 0x152467b823d03b2)))) (q (q (q (w 0x7c00e88490a7a 0x212a3a5c03b105e 0x634182824f0ed6 0x25546538cf7047a) (w 0x20bc566876f003a 0x9ec31181430076 0x1d0421886210c32 0xec4178acd0ede)) (q (w 0x255400e801f0286 0x1dbc2c1884d0e96 0x210c4248acd103a 0x210406787db003a) (w 0x14dc004801f078e 0x196a2c1c9550286 0x213c4ea84971272 0x32cc30c86230c6e))) (q (q (w 0x1f6c00e80b10ada 0x7c1e38841019e 0x21440a185370012 0x3b9c42646218b06) (w 0x10c402946379092 0x21242b68621108e 0x7c1e388410c6e 0x14dc4218009003a)) (q (w 0x2754692898280a7 0x1a3c2d2856f109e 0x8f40ec856b0d16 0x2144029853d0a92) (w 0xf1c42083950b06 0x2400e801f019e 0x21240a1853712aa 0x270471340539086))))) (q (q (q (q (w 0x7cc187827b0b07 0x2de401d882f0c43 0xec417895500a6 0x2d944e28cd880a7) (w 0xc2c15081350982 0x20bc0c682590642 0x245209acbe70076 0x212c1858b9b0b6e)) (q (w 0x4d40c4824f0512 0x54c6538cf7047e 0x2b345bc80091092 0x1f144aa803b105e) (w 0x2de400480cf0306 0x255401d882f159a 0x113a31bc8450286 0xfb466c83b30696))) (q (q (w 0x1d3467b863700fa 0x54c05888450926 0x2406787db003e 0x20bc566805316f2) (w 0x50c29b89550076 0x2429c89a28c6f 0xec4178acd16f2 0x2de431b851b12aa)) (q (w 0x20bc02989550a6e 0x26343ce46378076 0x10c45f145358a6a 0x1ab442580df13c2) (w 0x1d243a7824f126e 0x60c2498531026a 0x1f411f8535108a 0xdec6538cf707e2)))) (q (q (q (w 0x255440e83d91346 0x14c4248acd02a6 0x1f6c31b803b105e 0x50c29b8009019e) (w 0x1f14128884a826b 0x1d2429883ff07fa 0x124c06f893719ee 0x2b340a98955103a)) (q (w 0x14d60a180cf0fb6 0x1d0642289e113e1 0x24dc24388c9166d 0x100469987410efe) (w 0x8fc34a884b04b2 0x25540588ca719ee 0x5d43e2801f1092 0x33642188535108a))) (q (q (w 0x2409a884100a6 0xec4178acd0a6e 0x7cc2c140538286 0x18dc3108052826b) (w 0x14e01d882f12aa 0x27045a0827b0319 0x7d46088bf9194e 0xec417895500a6)) (q (w 0x4ac26440538a6e 0x15240da8de9066a 0x15fa0dacb5b0502 0x1d940c286330b86) (w 0xd1436a870f0f22 0xa6c1bc83bf08c2 0x16942d0865d0cb6 0x26ec3cc80e901d6)))))) (q (q (q (q (q (w 0x1ce439a89370d72 0x213c29e8497090a 0x2d8416882e7155a 0x153c3cd81a7069e) (w 0x2c40c681b9036a 0x42442480d10fb6 0x764140860102a6 0x84429b8009007e)) (q (w 0x50c06b8b5b143a 0x3a6029803b105e 0x322442189ef1089 0x24dc4dd87491156) (w 0x212405884830e6a 0xec41780530212 0x213a075c14302a6 0x3ac24484970cc6))) (q (q (w 0x21441f784311082 0x15842b287f31b5e 0xab41918a9f0a7a 0x38444ca8ab90642) (w 0x7cc01f80e90312 0xa0450e8b5b03b2 0x35c004803b105e 0x14c06887db0a6e)) (q (w 0x136c02940e98286 0x29c442140eb8286 0x14dc06b80091c46 0x20bc02981091092) (w 0x6d642681430076 0xe54398895f0971 0x2c45ec876f0876 0x20bc02981091092)))) (q (q (q (w 0x2a8214dc1430076 0xa6c423885119a6 0x15344268841036a 0x29c442180eb0212) (w 0x14c06b800901d2 0xec41785370286 0xfc45268d60836b 0x6d41f783eb069e)) (q (w 0x3ae0a980b101d6 0x245440c868f1661 0x2144550830d1382 0x1cc44af84b90ede) (w 0xec41780b117b2 0x3ac01f838f02a6 0x50c02980d70012 0x3a4426843b0a6e))) (q (q (w 0x14c06887db07f6 0x8b42ae41b58286 0xfec24287350ec2 0x32bc4238b370a7e) (w 0xeac1878819058a 0xfc0da8843124a 0x3a4426854d01d6 0x14dc06b80090162)) (q (w 0x42442480d10fb6 0x50c01d882f00a6 0xb2a029c143029a 0x6b42b640e985ce) (w 0x14c0a8814281d7 0x42634a884a80a7 0x23020a1cc490471 0x41474641b58876))))) (q (q (q (q (w 0xfc41f1422d822a 0xc8e21d84be8537 0x34821bcc73d097d 0x632230c1fd0006) (w 0x10226dc2ed05d6 0x2a4c0fe4535999e 0x1f6c05d881c8a6f 0x82c10283008ac3)) (q (w 0x160e2128cea8aff 0x2062310c73f0975 0x10ec2434633937a 0x39ec5f488308c6f) (w 0x1b5624988c48d73 0x182c39ac78b0f69 0x1cfe35687b68e7b 0x1d0624b80b90905))) (q (q (w 0x38ba3a5c4df18bd 0x318c52e474d83da 0x12fc71c8e588e9f 0xd444af84dd09b2) (w 0x147c52e8a4106b2 0x121a3b2c43b072a 0x21a3b5c4bf07c2 0x28443db476f804a)) (q (w 0x140e2818e6a8ee3 0x1eda3b9c4d50a59 0x22ec541479d9376 0x86c4db48ab8b6e) (w 0x231e0b8814c916f 0xfac1f6839f1869 0x27c144491591c6 0x24e6205852e924b)))) (q (q (q (w 0x12f24aac3fd0a61 0x181c25f496189ae 0x260639288f692e7 0x230a3b8c3950ee1) (w 0xfc4461498389aa 0x26f65538846936f 0x1fe24f7cd9f0011 0xeb458b82150be6)) (q (w 0x35c0048d811576 0x1c523fcc15101aa 0x20aa503c48b091e 0x26043d2457d8afa) (w 0xfe41fa87148f4b 0xfe6249853087eb 0x25824c0c4e91185 0x189448e49618216))) (q (q (w 0x282674188f6923b 0x26e466c4a1186ae 0x293601d88c49443 0x251a538c6250f65) (w 0x27a2202c4050812 0xdf61f583ed06fa 0x28ca204c53f16f5 0x2d840d68bed0a92)) (q (w 0x2972541c1f303ea 0x23444214a9380a6 0x31e454fc84d1537 0x39dc00480b10552) (w 0xa41b080f91a86 0x14ec2678c0709ea 0x6340538503121e 0xfb41a78727071e))))))) (q (q (q (q (q (q (w 0xeac7684503883e 0x2a861e4850b0052 0x2b3607d829d0141 0x2b340788acb055d) (w 0xda45788a350662 0xfb400d83b50012 0x28d61878d568663 0x3ec51a82c501c1)) (q (w 0x24ac25c4a35800e 0x187442688430876 0xfc11e8a35053a 0x3504040801b0662) (w 0xd342378471031a 0x2a842ef892f1402 0x1a3c26783c906fa 0x107c1f68727071e))) (q (q (w 0xcc6281814d00a6 0x11fc281c73711ed 0x9f613e884c946b 0x28d4218843b0142) (w 0x6c07a80f30012 0xf340c688430102 0x12244878a6b0746 0x1c9c02983310a76)) (q (w 0xcc620f83ed069e 0x14ea3cec79d0b49 0x395c4044a35921e 0xcc2535c7a3090a) (w 0xcc6126824904a2 0x3432389c7131029 0x11fc21880a104b6 0x23dc34487370d62)))) (q (q (q (w 0x4dc186848900a6 0x85c00480f301ea 0x2041a7801b041e 0x206420f83ed04ae) (w 0x27a434a83a1079a 0xcc434784a7121e 0x864603804e81e7 0x941f6808106c2)) (q (w 0x1cbc3f84137883e 0x21aa3f6c7ed0fee 0x20ea3fbc60f0972 0x11e442187a30672) (w 0x28412d8a9f0fee 0x1ed43c5873701e2 0x14c47b87430fda 0x3ec0588a9e81e3))) (q (q (w 0x16b4186853d01e2 0x20410d820f042e 0xda457889ad04ae 0x28041a6846f08e2) (w 0xed4267838f180e 0xd3c40c853b0792 0x40410c8daa81e3 0x142c01480a30102)) (q (w 0x240a6833101e2 0x14ec1e48695026e 0xfb4347841f01e6 0x41425e40f1883e) (w 0x29744af88430fda 0x95c10b830d0e26 0x301c267881900a6 0x243c01486950a76))))) (q (q (q (q (w 0xf41d183ad0102 0x107c0a680f1007e 0x2061c783310d1e 0x13d449789ad1cd1) (w 0xe7c1d5890f0a76 0x206393841f0102 0x2d0a078ce9f1089 0x1b02079c9b503f2)) (q (w 0x1154220413784ce 0x16ca10cc485090e 0x364a198c3ad03ee 0x25b466c43398b6e) (w 0x250c29843c9800e 0x1322389c4830a17 0x5dc68447ed89fe 0x1c76069871c8fef))) (q (q (w 0x1ed241dce9102a1 0x33ec11a49ad987a 0x1cf2119c2730466 0xff44c342358a7e) (w 0x183630684828e7b 0x217442c839d10ad 0x3c4405485d90a6 0x25e443849e99d9a)) (q (w 0x16c761848292f3 0x29f43da8ae9126a 0x1f7c40488630926 0x2e1c40a4a019b52) (w 0x2a7e40788071022 0x201a3dec4930f79 0x124c74088c511e6 0x1f5e6d487d71022)))) (q (q (q (w 0x24d451e8c9b0905 0x3b345e08aa18f6a 0x35c6d480d30162 0x1f92566c8451a62) (w 0x3b345508ea513c2 0x1ab41f885ed10f6 0x8fc6af87b71346 0x1a44665868b1096)) (q (w 0x2b34029881911da 0x35c16280b10502 0x3a92566cd3101a6 0x23142f68e850b6e) (w 0x1ab476683fd15f2 0x14c47b891b0f6e 0x21cc3b28a5495bb 0x2b74405887710c6))) (q (q (w 0x15b43da878b10ba 0x332c425854d047e 0x217602988ed078e 0x1dcc43bc6a7140d) (w 0x28044354a55821e 0x1f9c2018a5490d7 0x2ba443587510ee6 0x3b3402d88f71236)) (q (w 0x3a945ec475180a6 0x24d43a8889310de 0x3b343eb80530f6a 0x1a2c42e8819108a) (w 0xbcc12d864d0d22 0x34c00582c50162 0x35c1408acd003e 0xd5c31b47519a62)))))) (q (q (q (q (q (w 0xf361e68d408c6f 0x1d423ebca731099 0x2ddc06c47518d26 0x21ae02988f690bb) (w 0x21aa3f3c7e710e9 0xfec3eb48939d06 0xa043ed886b0e6e 0x3a02500c0d10162)) (q (w 0x1f6c420884507f6 0x284442d4a5580a6 0x32bc52a887f0fce 0xb1405880530d26) (w 0x54c001854d01a2 0x2bfc3488949029a 0x21fe3a882811402 0x323a500cd131015))) (q (q (w 0x36346434a5590fe 0x1d42566c1531c9e 0x19243314a9d953a 0x36416080a901da) (w 0x21fc3a8800304fe 0x2a7452a881881db 0x7540e7807e8c93 0x393c64388cb0086)) (q (w 0x259c43a4a5582a6 0x1fc64347c78f8e 0x230c422407f82a6 0x230a56ec05312cf) (w 0x162c1bf4aff9402 0x7bc01f818d07de 0x19243a8800304e6 0xdfe76989ce84e7)))) (q (q (q (w 0xe3c1d588d110d1 0x22341f683eb069e 0xdfc428488d8162 0xc34188888d1092) (w 0x2236029896707e2 0x133c4218c410991 0x2234428884509aa 0x223634586930006)) (q (w 0xeb4756855f0a95 0x9fc1408273111a 0x9ce32486910ea2 0xeb42d882210081) (w 0x1924348875103f2 0x10c21742218d16 0x22841f58041008e 0x87462340418d26))) (q (q (w 0x1a4432487510082 0x16dc43440418d16 0x19bc43d8e8509aa 0x198c3118ed30ce2) (w 0x1041d583a310ba 0xc160827f0622 0x214413986930ea2 0x192434580530442)) (q (w 0xc32020c69110fe 0x15342b480031a42 0x1d44324822104e6 0x102023c281058a) (w 0x198a020c047060a 0x3b45668b7f113a 0xc141928a5504ae 0x1a2c34882c10502))))) (q (q (q (q (w 0x321c0218153153a 0x21fc34980411c9e 0x14dc28440478ea2 0x7bc66783cf08e2) (w 0xc345a48133025a 0x393c6438043008e 0x1a2c54e804102a6 0x21fc3a882810d26)) (q (w 0x7d42d640418c92 0x1f9c1fe8d28808f 0x21442db884881db 0x1354273421d8bd2) (w 0x95e1738e5a8443 0x2aac48180e90c75 0x28cc6f48acf013a 0x22c2074c28114da))) (q (q (w 0xe3c39d4273838a 0xdb41b885e88583 0x14de05d8484879f 0x34cc2c9455f8926) (w 0x26847598d808c93 0x72c14e818c8ea3 0x1f9e11d8cbf059e 0xfb242ec8db07dd)) (q (w 0x104166487f9d6a 0x63417287da911b 0x2b3c2b28b611c22 0x84401f841307de) (w 0xc3c5ad8281199e 0x3343ed489d8502 0x3a2458c281127e 0x22c44a88d9b0a8e)))) (q (q (q (w 0x28745ad82110502 0x7ac346889d0012 0xb3a074c8450d22 0xa0463c8da304e6) (w 0x22765ad8a1d0422 0x1f140b2c1651189 0x22c64d583f10842 0x210c06a8ecd1669)) (q (w 0x119c2398bc90142 0x188c156864b1432 0x245ad889d0622 0x1a3469288511162) (w 0x3a407186910502 0x17dc4c240e9908a 0x119e0d883630ad6 0x54c0018d75190d))) (q (q (w 0xb84111818c8bef 0x2c04766832d14fe 0x17de49d81530bee 0x192e010801f1435) (w 0x1fe44d983f11c95 0x21440d281ab10fe 0x34944d98e1e9163 0x15244588a1b01a6)) (q (w 0x15242fb864b0b2a 0x1a34348859508ce 0x1a54420884501d2 0x19842cb40e980a6) (w 0x119e3cd856b148e 0x186c32f867916b5 0x17de49d82810a92 0x37a4458c5a9061d)))))))) (q (q (q (q (q (q (q (w 0xfbc23385f71366 0x14140801d07da 0x22c2233c64b1276 0x184432f48b18502) (w 0x17dc2cc88b10c36 0x119c16781b107de 0x119e325893b0502 0x21022fbc4971325)) (q (w 0x3a42233c0e908ce 0x335a308cbdb0422 0x10c424089370e92 0x349434b86791b5e) (w 0x192c6138a5a8c97 0x2d6c70880b11d7a 0x3af2325cb611a72 0xd3c737864b1516))) (q (q (w 0xfc4108803f07de 0x38445b082811356 0x192e140830f16b6 0x632458c41f0f89) (w 0x1a6c0d385651572 0x2874108803f07de 0x9ca2b2cb5b0c96 0x197a108ca1d0422)) (q (w 0x192e140861b0cf2 0x84616782110595 0x15961408b5b0aca 0x8465ad82810421) (w 0x2d8232fce910011 0x192e519864b17da 0x7f4468c5a90d35 0x2f6c5b08a83034e)))) (q (q (q (w 0x22741568611031a 0x84432f864b0012 0x151c46848db8aca 0x236c1618cbb03fa) (w 0x22745ed8611055a 0x84432f864b0012 0x3a423388410aca 0x21341ce884281d3)) (q (w 0x2132161c849108e 0x8d64248847046a 0x22e2233c24f1bd5 0x32dc2ed45658922) (w 0x6bc59e461198aa 0x197e248852c8c97 0xb2244ec4910a61 0xf2c2ed488d911a))) (q (q (w 0x13240f486470d0a 0x1a34186830b098e 0xb9416343cb8d16 0x22322edc0d3034a) (w 0x393a468c1a505ce 0x69443f48db9c12 0x20140ab87c490ff 0x1c63c41578fe6)) (q (w 0x24ee20b89d89207 0x322a078c0e301e1 0xb8451b496783e2 0x95612a85869357) (w 0x1e3a19ec33d11e1 0x1c7724587800a 0x2060be80808f1f 0x333245bc8b7008d))))) (q (q (q (q (w 0x29945a643418682 0x2206029888091e3 0x176247cc03b11f1 0xec27345d98c22) (w 0x139e0ae8e488077 0x3ca308c1391db9 0x14c11a40f3800e 0x87e0bb821e846b)) (q (w 0x1da288c0530a21 0x107421140778c9a 0x5760ae86108847 0x532308c0531c89) (w 0x124445a49d982e6 0x33cc0e78cc4916b 0x3a6a51bc3631192 0x2f4c1f54a55818e))) (q (q (w 0xc6462948a19142 0xa6e1c7829a9507 0x1f523d6c5b70f59 0x1f564628ea51302) (w 0x1f7a54ec3f90fb5 0x14bc2498ea509aa 0x4c40aa4acd8a62 0x3a1c0984b3182a6)) (q (w 0x2d0616b88ce966b 0x30c25a1c32917bd 0x2aa25a6cc25039e 0x18f457f4aa98386) (w 0x21cc43d87708c7b 0x230a57fc86310aa 0xa3c1384b7f87fe 0x54c0998e4e84e3)))) (q (q (q (w 0x2ef602b8e4c8267 0x218231ec63d1015 0x37725e9c85309aa 0xd5c23f4be3850a) (w 0x2fa60b68b0097cf 0x137c29d890b0fe5 0xe6a612c845099e 0x30943ed439b8776)) (q (w 0x16ca618c489092e 0x187a2d9c5ab19f2 0xb6624d84a105b2 0x16ac1c7843b0971) (w 0x2ce453888490b6a 0x1a4c42884cf109e 0x153c2a5868f0a76 0x257c45d87a71086))) (q (q (w 0x126e029860114ba 0x309425e8d2f1009 0x1f6c1c7817302f2 0x170c42482d90b56) (w 0x14842da85b70b82 0x29c426c88be8943 0x189446688a30942 0x1dfc421854f0a96)) (q (w 0x257c45d87a70f32 0x126c029860114ba 0x126e4f8884f0ae2 0x179c1f4834f0ab5) (w 0xfa61f8833d0332 0x333a250c1eb1089 0x5ac5e0461f883a 0x14c46289810fe6)))))) (q (q (q (q (q (w 0x30540044c2582a6 0xfc46124c3d993e 0x31264d18150984b 0x13040c183290795) (w 0x308442883ef00fa 0x276c612801f19ee 0x24624884502a2 0x26cc61043cb9372)) (q (w 0x30961a78e8293b7 0x284c42284931541 0x30f405881530fb6 0x284e0298151029a) (w 0x7c4d985390795 0x246248151187a 0x5345c28a131372 0x284e26a82128797))) (q (q (w 0x96261eca8b190d 0x1f42cd81ed1552 0x3a8442d459b829e 0x2094063880c90b7) (w 0x209405d87e29893 0x2112629cbe70906 0x3b6c30c416382c6 0x212c1fe884098bb)) (q (w 0x318e60c881898bf 0x31e61f183bd165d 0x11fc6428cdd1891 0x2d7e23f8b5f0906) (w 0x207263dca0f0011 0x329e4028b370eaa 0x14b429883f71b6d 0x324060899a998b)))) (q (q (q (w 0x9340c64cc985aa 0xd3c23f4ccd8492 0x335e0128b8899a7 0x1bfe33986ff0601) (w 0x35ea0dbc1b707d9 0x105c1f64cdd84ce 0x15f65d6857c99c3 0x212c4238bdd109d)) (q (w 0x24ae495851697bb 0x33ee1ab853f154d 0xa9e07f82a701f1 0x20c40828d8b0fe1) (w 0x1c0c0a347f19b0e 0x34260f187aa8e07 0x34864258e75108d 0x34be1a78beb166d))) (q (q (w 0x212c3e2838712b9 0x35060608da092bb 0x350e1dd83c30b3d 0x355e0e081bb0ab1) (w 0x357e3ed8d631089 0x358641b853f1069 0x231266fccdf104d 0x78c19e4d638922)) (q (w 0x11ac1c1834c9aeb 0x35ee029868888d7 0x6326c3c0531175 0x10741c34d8b85c2) (w 0x5346434d93883e 0x129c20b853a9b37 0x36866a88842882f 0xe2660983890699))))) (q (q (q (q (w 0x3b1a609c5cd0a5d 0x361c75f4da389aa 0x213c6d5c4911b53 0x37761f88daa9b87) (w 0x21141f88c871b85 0x37ae34886951b87 0x21143488ddd109d 0x388e5458ddd8d2a)) (q (w 0x28ec6784deb9bd6 0xb4465482a908c6 0x3dc01180f9031a 0x338c67b8cd706ca) (w 0x213c0298cf3004a 0x7ac65343658152 0x329e422884f0922 0x3214654cae71085))) (q (q (w 0x3b1c39b84cf09aa 0x2074248805311ee 0xfc411d8ca7035a 0x393c4f48365100a) (w 0x124468781531c46 0x214434a8845109e 0x108434885fd0d1a 0x131a1b2cdeb0856)) (q (w 0x36a2215c44516ca 0x1a44427849106ca 0xd961f88695108a 0xfc4653c0531305) (w 0x37ae0128e9899af 0x20642108a8b191d 0x1a540a98d9b06ca 0x14c4c043659bba)))) (q (q (q (w 0x5961ff81649b37 0x34c3ed89e90da9 0x3776422813900a6 0x2f72078c0f10da9) (w 0x156442885e50d16 0x14fc0c7873b0b3e 0x32b401288470046 0x1d844dd80f10fb6)) (q (w 0x14c45d87b70efe 0x212c6ee8845071e 0x3984383830a81e3 0x36e40d2882f02ee) (w 0x8c08a822d099e 0x1d0c01284bf0972 0x139c47b88510fb6 0xea4421843b1486))) (q (q (w 0xe3c02980f11092 0x107c4268ddd108a 0xfbc1f683f10842 0x2ac3ed40f18012) (w 0x11fc24384890172 0x210c21d88f70e6e 0x14c4538b8d069a 0x14740f240ab909a)) (q (w 0x383c47b81930e6e 0xa3405588491102 0x2ae423884d00a6 0x15bc2da8d070bfd) (w 0x1d844dd85570b3e 0x3b7a0c9c53f0f6e 0x4143ed87f30152 0x121c25f84890172))))))) (q (q (q (q (q (q (w 0x23dc39b87430f46 0xd340d2c8430876 0x64c42488a7171a 0xe3c61188190156) (w 0x2134005842107d6 0x692055c053108e 0x14c1f58b8d071e 0x27e46c54193909a)) (q (w 0x16ac23485d501fa 0xd345cc846b09f6 0x1244561884e81fb 0x69428187a2834b) (w 0x2dbc3ed80fd1086 0xfc420f83e5108a 0x2134453834d0326 0x7c05580530a96))) (q (q (w 0xd8c1b080210036 0xfec24240fd869e 0xb3417487db0172 0x1cdc3b08aa7109e) (w 0x212429f88f70f6e 0x211c055884b01fa 0xd84010801b003e 0x14c078834f06c6)) (q (w 0x201200dc84d0012 0x2400d80ab9b3e 0x210c6f68d1c8037 0x20640a888050a22) (w 0x3a42cc8c210a92 0x3a72078c2cf07b2 0x264c40288f71862 0x23844218851109e)))) (q (q (q (w 0xea4347869312de 0xb3416880f11092 0xfb41c78361003e 0x3a4417805307d6) (w 0x107c4c2884707b2 0x6ac43f40f1908a 0x211420f898501e2 0x20145f487f281e3)) (q (w 0x2edc0a98a9c81fb 0x18e433141939602 0x1224248884f05d2 0xb44690884e89f7) (w 0x3e407b84fb16ee 0x9453f80a90b26 0x27a47278cad01a6 0x1b56290805302a6))) (q (q (w 0x32b453f859309f5 0x14c227dc3fb0fb6 0x64e27d81930daa 0x238c0c98d870e91) (w 0xfc4210841b082a 0x84c69041938012 0x6941748a59109e 0x139c47b87db0e86)) (q (w 0x27bc4218805022a 0xe3c074882f171a 0xf64029898507d6 0x7c01082cd05a2) (w 0x24078819307da 0x28a41da41a58036 0x26141a581a50a92 0x6c078819307d6))))) (q (q (q (q (w 0x258407e41a58012 0x23dc40c87430a22 0xe7c4248c211086 0xb3c0d2834d0742) (w 0xe3c1b08021003e 0x3c40c983eb07da 0x14c00d80e9105e 0x12fa00dc00907b2)) (q (w 0x2782078c43b022a 0x206207ec84b070e 0x367c71041938252 0x240c981a58f8a) (w 0x2ae08a80aa8327 0x176c16382e11d25 0xc0c3ed825b01a6 0x76436486b11606))) (q (q (w 0x27bc40282c78d12 0x14c1d488430156 0x8f411d882f0f8a 0x139e0c980090356) (w 0x20bc3e28053058d 0x240d5823d0476 0xfac1b2859a858f 0x240d5823b01ae)) (q (w 0x13ec163880489f7 0x3682163c4e70326 0x20bc00482c70156 0x1fe440242c78326) (w 0x2f7434584e780aa 0x15bc5e5854b09f7 0xe1c45d877f0bde 0xfac1f883651096)))) (q (q (q (w 0x20643e28eb70752 0x13ec3e2451180a6 0x199c46644fb870e 0x213c42885eb1862) (w 0x1a4c347896f097a 0x102c1f58845071e 0x14c42384fb07e2 0x20bc42180ab0f8a)) (q (w 0x32c227dc84b070e 0x13ee27d81b106c6 0xfbc010801f16d1 0x213421d84bf071e) (w 0x23dc3bf874309f6 0x210c05580531176 0xd941f544fb905e 0x23dc3a184bf071e))) (q (q (w 0x10ec41780ab00a6 0xd944c240ab909a 0x2ac34684e68b37 0x210c40c87c509f6) (w 0x240c982c70a22 0x64e39f85ee8157 0x15bc1f8884b070e 0x14c5e589850b36)) (q (w 0x126c24487a2858f 0xfb4422834f0d26 0x126e42183f10816 0x211461e898310a1) (w 0x126c5ee86930d16 0x1dfc42388430f8a 0x14c47b87371176 0x3a442683871096)))))) (q (q (q (q (q (w 0xdcc206449b87b2 0x12e43d18a4309ba 0x1a341c7834f10a2 0x10ec1f883eb07da) (w 0x14c47b87430e6e 0x230a206c5e107b2 0x32842908c3d1426 0x2dc41a68453081a)) (q (w 0xb1c2a5849b138a 0x14c40c80e9109a 0x6c055800907b2 0x3a463942c79086) (w 0xf6447782c70752 0xb1e00d80ab0012 0x6c40c81a50011 0x22c46a8486834b))) (q (q (w 0xe3c1cc87370dde 0x2f1c4238e0f11ee 0xac4029884d0a9a 0x210c42482f30016) (w 0x7641ec80e90526 0x3a2206c1ab047a 0x1cd4161449b87b2 0x103424d854d178e)) (q (w 0x1024423440d80a6 0x14c426854d178e 0x213421d840d1092 0x31ca204c8430936) (w 0x2f1c4238e0f071e 0x1024074884d0a9a 0x6940d5823d03b2 0x6c05582c71092)))) (q (q (q (w 0x2ae1ec80530012 0x31120d2c46301f1 0x102643a887312f2 0x103647b88c50ae5) (w 0x126e441889d10e1 0xb3416781d30e0d 0xc00280aa89cf 0xe861d08b9289f7)) (q (w 0x351a288c7370905 0x288c4254573800a 0x6922cdc8450f8a 0xc09441a588d2) (w 0x37a404e82108253 0x222edc2811466 0x2744e6466797b6 0x1cd60018a268dab))) (q (q (w 0xa4057800713f5 0x54c1a38349094e 0x1cfe0ab81551c9e 0x21fe72788d902ad) (w 0x9fc4d287f10c41 0x213421d80a104b6 0x2144232847111d2 0x1a4c42784cf0d1e)) (q (w 0x393c29d892f1086 0x1cfc43f836902a6 0x54c29d8ad9000a 0x243a13fce4f0e7e) (w 0x107c0a9827f07aa 0x393c0ab8081019a 0x31b416543d582aa 0x1e7c39882d10f12))))) (q (q (q (q (w 0x249c421843b0f46 0x239c68f4465909a 0xd3c1b484650506 0x554002868f019a) (w 0x12a442788d91c9e 0x1cfc1ea8489121e 0x334347885104fe 0x55c727841f02aa)) (q (w 0xe8c022853484ff 0x940408086808b 0xf41f543d5883e 0x9fc00d8081010a) (w 0x5547278153083e 0x311c608427f82ae 0x140c243446597f2 0x12a60c489f288e3))) (q (q (w 0x6bc11d85f90ad1 0x131c33b87628a6b 0x18862248a290c32 0x371233bc01d18dd) (w 0x74c4e84731835e 0x14c3db473f8ad2 0xe340ea85968f3f 0x15c4248899283ab)) (q (w 0x21fe0698572871b 0x36f246ac8b71afd 0x23860f1833d1bfa 0x904473c2431bfd) (w 0x3022470cdad11c2 0x23a669d813503e6 0x542477cea310e1 0x3ac6578961803e)))) (q (q (q (w 0xa747494983835a 0x27be6b682cf1552 0x37a248fc493123d 0x8c44f749f384ee) (w 0x23560fa88d493df 0x23124fdc4911911 0x26ec70b48c587be 0x3b3c2b54a138f6e)) (q (w 0x2ba404684be9447 0x289e47b8743021e 0x2b0e1ab84910909 0xfb456cc34f0ea9) (w 0x2dbe16b82ba9607 0x14da4c0c3fd1301 0xbac1574537892e 0x10f405f876a855f))) (q (q (w 0x2f2e14e893e8ed7 0x2f6e1f7803f078d 0xda434d803f1a69 0x256c665807686d3) (w 0x30260d68b7c97d3 0x308e0d581ad00ed 0x15aa0dbc1b70475 0x8620e1c1cf0386)) (q (w 0x2cc45274c318e5a 0x1ce457586c9099e 0x201442187d7022a 0x1f5e42687db092e) (w 0x1f5c6a88ddb195d 0xaa4708884f15e2 0x8ec0e5818d05c6 0x268404e80cd012a))))))))) (q (q (q (q (q (q (q (q (w 0x25ac0f681f70012 0x2c46e5882f035a 0x213a04acc8d127e 0x1f6c2b78d390bee) (w 0x7c0698cbf0ad6 0x323416880950006 0x372c0d68053127e 0xaa60298992812b)) (q (w 0x17ac17e820b0d41 0x1b043bf86b11bbe 0x32744258e130d12 0x7642b782a905b6) (w 0x324c420823f0ad6 0xa340058cf7003e 0xa2c5b48009058e 0x96c41781ad00a6))) (q (q (w 0xbc2105cdcb012a 0x26c69582c79c7e 0x2546e581ad04ea 0x3af410542db81c6) (w 0x6b409c82db16d2 0x82e32680e31b96 0x2b2c63b829d058d 0x82c4028b6b141e)) (q (w 0x372c04a81ad0c9a 0xb9c668420b81c6 0x6b400382751a56 0x82c4278dcb012a) (w 0xbf4334860a853b 0x1ac43c486350bd6 0x1a2452e8c010efe 0x15bc29e86c11c26)))) (q (q (q (w 0x20142b5856d03b2 0x35b4005801f1926 0x212c507823f0012 0xa34171869112b6) (w 0x213c14e828b16d2 0x6b42a780530416 0x25412d882f0b32 0x82e1fd8dcb109a)) (q (w 0x25413a8e9312d5 0x31ec40c8dcb1d76 0x82c3ed887f035a 0x20644ad88191b96) (w 0x63410d89588417 0x9dc4ad81cf1d26 0x82c04a81ad196a 0x6b465740959032))) (q (q (w 0x1dfc44f85ee8417 0x1934489820b1176 0x15bc2a780530562 0x8fc04a854d1222) (w 0xc40c81ad0476 0x82c0b089d08417 0x8ec6108003007e 0x153448881ad0d66)) (q (w 0x33da105c819012a 0x1c1c2738d3b1d8a 0x6b410581e9060a 0x206404a854d1222) (w 0x325c7088d3a8417 0x2406689fc8437 0xfc0b041ff83fe 0x244439f81ff0476))))) (q (q (q (q (w 0x323400f8aad0436 0x1534075820b127e 0x3ae40c81ad012a 0x6b41718e930475) (w 0x15341058c8d155a 0x25ac0758819012a 0x27ac24240eb9032 0x12242db8b9a82c3)) (q (w 0x213c345866310a2 0x21142058c3d1ac6 0x35620ffc7c500a6 0x187c0a983f1069e) (w 0x125c0a683eb07de 0xc05887db01b2 0x2d82105c03f000e 0x362a10dcc210a2a))) (q (q (w 0xdec5f042758396 0x9d4646825b0d82 0x201406c80571082 0xc11d820f03b2) (w 0x7cc417803f000e 0x6b407587c50436 0xa2e04a881912d6 0x73c4b48c2511ed)) (q (w 0x3ac0298c8d14a2 0x20640d6823b12d6 0x1e741f08484851b 0x32bc47b853d0e6e) (w 0x72c12c820b1082 0x3443ed8497051a 0x212402980b10516 0xc11d820f03b2)))) (q (q (q (w 0x25ac0d680eb0436 0x2942105c0951032 0x25ac075893f1552 0xa2e40c81ad0476) (w 0x3234309869303fd 0x267c0e781cb1096 0x82c4278c591d8a 0x212410d80030516)) (q (w 0x25ac10780eb012a 0x20640d6823b047e 0x264c39b816083ff 0x1f6c427849711ee) (w 0x2c4168827505c6 0x63413b893f191a 0x20640298249049a 0x20644ad81ff01d6))) (q (q (w 0x358c50f884482c3 0x1c001805301b2 0x21ac39b8a2281b3 0x1f6c05881d3092e) (w 0xb220ffc84f034e 0x1f1475e801b0506 0x5844028c8f00aa 0x36200dc1a703fe)) (q (w 0x2aec1f8814d02a6 0x287c32f884481b3 0x484105c1251236 0x212476c89cb10d6) (w 0x1fcc417816101b2 0x82c43540d994ae 0x20bc4248ed91396 0x3b6409089ca8417)))))) (q (q (q (q (q (w 0x3814424820b0437 0x58452b87f301b2 0x35e06b882f034e 0x1e7206cc9f502c1) (w 0xfbc2b6838f0a7a 0x21ac39b8485069e 0x1a3c217420b83c6 0xd942c68d6b07a2)) (q (w 0x32d42a38abb0ff2 0x35c06c820b1092 0x2c40b0822500a6 0x125c41781a7030e) (w 0x31dc164825b0fb6 0x213c0ff8b610036 0x378c425401b834e 0x1a2c428853d0d22))) (q (q (w 0x2abc2a3884903c6 0x61c00d8b27105e 0x125c449401b82c2 0x36608587f281af) (w 0xc320ffc38f1491 0xe3c0ec84c91d5e 0x82e2db873b0b42 0x1c2413184390c1d)) (q (w 0x1dec3ba87770d32 0x8240df85e50b96 0x31941b880330022 0x1e243db87611a9e) (w 0x14fc3ce83bf14ba 0x9d602988cc84c7 0x22aa145c31b0f51 0x14fc71d428d8c4a)))) (q (q (q (w 0x151c5968c2c853b 0xb6e658884c858f 0x123c29487b107c5 0x1c941ab8a11090e) (w 0x251a178c8f70e6e 0x14aa1b2c4d109a6 0x37d21dfc4d307e6 0x99447043d183c6)) (q (w 0x1ba44dd826704ba 0x97634487b707a2 0x10e61338ae70e9d 0x21b2273c9331099) (w 0x121c21d87df092e 0x2f5c5744515890a 0x1b9449a87be8b1b 0x17de27984c68b97))) (q (q (w 0x10c429e860719cd 0xc344df818c8c0f 0x389a309c9c11816 0x187e0fa8c0b1b32) (w 0x285a31acbb91099 0x186c5678c2b0cf2 0xa3442546e5850a 0x1872384c8511092)) (q (w 0x188c42485b10982 0x2ffc33889cf0b6a 0x2d2a39fc31b099e 0x21223bac4250852) (w 0x18744f186231156 0x58468488488eef 0x207413f8b371a5e 0x1ddc218847f190a))))) (q (q (q (q (w 0x24d424484a7121e 0x1c0412d80530f6a 0x214418d88050206 0x212c3f981550d1e) (w 0x1cfc29d44a79c9e 0x1e9c0a984a70eea 0x1c0412d80531176 0x214418d87ab03b2)) (q (w 0x201408181570d1e 0x1a4c727884b0fe6 0x1d2c42144a79c9e 0x393c3478851094e) (w 0x129e72786950fe6 0x2c3a39fc6951c9d 0x34dc3bac53b07e2 0x19bc26784eb121e))) (q (q (w 0x1c243128ba109e2 0x2a244218693109e 0x1e9c490895f04c2 0x297438088a90efe) (w 0x1cfc42587b51176 0x40c0a98053109a 0x1a3c428831b100a 0x129c3f98e4f02aa)) (q (w 0x13ae3498e4e894f 0x7542cb81d30201 0x44019872883a7 0x36bc40e8755079e) (w 0x75621886230cd2 0x7543d9857b0cad 0x1dfc3da88a90866 0x29744af84bd1176)))) (q (q (q (w 0x48418e84a7105e 0x14c52e895f1616 0x393c34788510fe6 0x25bc578884683ab) (w 0x1ecc2f488490c46 0x7541dd85c10726 0x214458584bd0862 0x22ec3bf8e4f0d1e)) (q (w 0x4840298a5d12be 0x19443a941d58fe6 0xf5445688488e7f 0x2d642f488411a86) (w 0x207429e825b0e7e 0x10c46d786190c3a 0x20723bbc6230b82 0x1ecc3bb8c8516b6))) (q (q (w 0x24d435581530b82 0x26ec45d877f0f6a 0x20723bbc3110f6e 0x120c64280b10422) (w 0x1cec1ee88408ef7 0x212439f83d511ba 0x207429e825b11a6 0x36bc30c861d15e2)) (q (w 0x187621881530c46 0x21242bd84531629 0x187473c87b30cae 0x22a4427877b0862) (w 0x26ec3da89350d56 0x1876428831d0f6e 0x6143aa83cf0e1d 0x19a468281bd0d9e))))))) (q (q (q (q (q (q (w 0x19a64668e750c5a 0x207401f89891909 0x211c30e8b5b061a 0x24d442780e30cd2) (w 0xc4445d877f0f6a 0x1ddc428831f063a 0x55c02981d51086 0x2144275884f02aa)) (q (w 0x129c4178e4f0d1e 0x20720eac7f31096 0x186c536825b0ea6 0x168431186530a7a) (w 0x1ed435585b71cf2 0x323a18fc7b71376 0x21240fa88191a92 0x187602981d9063e))) (q (q (w 0x194c45f82d5160d 0x96c40e87530caa 0x1874329c30911ea 0x21440ab8495091a) (w 0x129c4178e4f0d1e 0x1e9c3bf87b50d56 0x194a30ec0531176 0x1c9c6474653892a)) (q (w 0xc7c42481f51032 0x1ed4355865303b2 0x14c45d87a70efe 0x2c2c25e838f08aa) (w 0x4840ea861d1086 0x213c0ab8311063a 0x393c347885109d6 0x29744af84a7105e)))) (q (q (q (w 0x48602987f31096 0x29ec40c83d5191d 0x2b8c1c785b112ae 0x7564af8105097a) (w 0x18644238b370e3d 0x2c4057431f95e2 0x2f9c24380250912 0x359c4238b370012)) (q (w 0x28d2057c84102a6 0x151c58b8c5d074a 0x10c42218425015e 0x210c5f18d49063e) (w 0x21242da857b03aa 0x19cc311862d0c5e 0x54c0908671139e 0x13ac427815502ae))) (q (q (w 0x20bc727868f10a2 0x1d7c49a8a5d094e 0x212c45d87a70f6a 0x32ca057c0530fe6) (w 0x240748a1b0362 0x120c1d3881d0162 0x12244878c8508fe 0x10c422184250a76)) (q (w 0x210c2638bc902a6 0x24d405784cf09be 0x5540ab80530f6a 0x20bc727868f10a2) (w 0x1a5440287f3094e 0x129c41740af9c9e 0x10ec3128b7a8243 0x13742e087b283ab))))) (q (q (q (q (w 0x129e087876a863f 0x2bc2275c9bd1095 0x21322bdcb150c82 0x9dc426461d92b2) (w 0x9ee13d884c84ef 0x2132317c63f1099 0x1864426461b8c36 0x151e2a3884c8c33)) (q (w 0x213231fc6010c85 0x18042a6464191a6 0x185e30b884c8a9b 0x2132144c6010511) (w 0x111c42644438886 0x112e300844a888f 0x1142227c601089d 0x112442644518c02))) (q (q (w 0x185630a884c8893 0x1912140c2811099 0x18e442646438c02 0xa16142884c8c73) (w 0x270a141c2831099 0x18042a546458c02 0x194e519884c8a97 0x213232aca291099)) (q (w 0x29ec42646698ec6 0x1c7e50d884c8ce3 0x213239fcb151099 0x2b3c4264763915e) (w 0x1dde58b884c8ed7 0x21323bdc60116d5 0x2ecc426478995b6 0x1ece5f5884c8f57)))) (q (q (q (w 0x2132236c46d1099 0x31fc42647d79792 0x21fe57a884c8ff3 0x2de244fcc2f1099) (w 0x30b442648a98c02 0x22be681884c915b 0x213245fcab31099 0x2d8442648cd91ea)) (q (w 0x1a1e343884c91a7 0x2132470cb191099 0x2ae442648f5989a 0x244e5a3884c9223) (w 0x2132499cdb51099 0x2ac442649039206 0x2566706884c92af 0x21324b4cb1b1099))) (q (q (w 0x2b8c42649939bd2 0x270e5fd884c937b 0x21324e7cd1f1099 0x378442648e591ca) (w 0x85610a884c93c7 0x38524f5caf11099 0x180444049fd8c02 0x286e5a8884c9103)) (q (w 0x1aca2cac5951099 0x18044a446b38c02 0x288e5ef884c9293 0x21324c6c98d1099) (w 0x2fcc4264a2996b6 0x1d2e3a5884c9467 0x2d4a527ce511099 0x28744264a518c02)))))) (q (q (q (q (q (w 0x146e300851a943b 0x213231dc63b1099 0x32d4426496392c6 0x3ce30080f294db) (w 0x2132074c0e91099 0x1804161425784ae 0x8d630082348587 0x2d12108c2111099)) (q (w 0x2ec44264a7b8c02 0x2ab63008c729553 0x2132558cb431099 0x27cc4264ab39a5e) (w 0xe261c4884c93e7 0xa8a2b9c6010ae5 0x180449242a38c02 0x176e2ed884c924b))) (q (q (w 0x2132206c6010819 0x356c42646218c42 0x3ae30080ea9573 0x213200dc01b1099) (w 0x1b9442642c7858e 0x2be057884c8c03 0x382a2bdc57b1099 0x381c43c44ab8956)) (q (w 0x211c3c688428dcb 0x14c26f892a8f1b 0x24ae2448662909b 0x2b3e45d87490b35) (w 0x137c18d859d0601 0x17c43dd410b8216 0x16760018c1a8603 0x37422f8cb7f1081)))) (q (q (q (w 0x21b23dbc7b70a7e 0x207a3ddc8630922 0x395a56dc8270ee2 0x20d249fc0b1127e) (w 0x353a571c8370666 0x3c0ce4aeb8ae2 0x206a36dc6a10db6 0x206e41b88351d2a)) (q (w 0x2bc640e82670469 0x211c4248e951039 0x2c1e1338ed895eb 0x113a587c4e90515) (w 0x140c5ec4b158132 0x2c66212853a962f 0xbba197c217065d 0x3d458c42a5854a))) (q (q (w 0x3d60148c070152 0x301c02580791469 0x96c678404b8052 0xbbe218861880f3) (w 0x235251ac38f10fd 0x10642ff4b198a8e 0x6de21083eb036e 0x230c6b186e50ff9)) (q (w 0x36606c88428833 0x6ca372c4030a55 0x6ce00481890676 0x51a19dc5f711b5) (w 0x188c03c414780a6 0x17de3b38b0c80f3 0x17da3b3c43b0025 0x17de4158db30e8e))))) (q (q (q (q (w 0x1d9e1b286e30ecd 0x6323fec119026d 0x25c14448db9a66 0x25e18581310542) (w 0x2bfa150c4630895 0x1f1c02981631186 0x14c57f444b8f06 0x230c0768a3c9637)) (q (w 0x21b416b8a3a964f 0x2cc605d8b1710de 0x189451d82b30e9d 0x1fac3f4843b162e) (w 0x2cf2159c7d90fbe 0x23b42a647d98a7a 0x1ef63de87ca9687 0x2bfe3c18b2715fd))) (q (q (w 0x210c21d80df1089 0x2d1621d80de964f 0x2e0a51cca3910f1 0x1a340d6868b1686) (w 0x1a345a18dc4968f 0x20ea5a5c8190d16 0x68c0d780091532 0x20645a388a91696)) (q (w 0xf2c3c18a9a968f 0x295c03e83eb071e 0x2c42fc825902ea 0x73c1a7814d02a2) (w 0x153411d85690ada 0xf941188c5082eb 0xc2c4f6812b009e 0x131c51784cd061e)))) (q (q (q (w 0x3054525814d000e 0x13e0a8809d0346 0x13c421843b08e1 0x1c0a880b11596) (w 0xd3c2a68ab700a6 0x13c4548008809f 0x13e0ba854d156e 0x5342fd807d0951)) (q (w 0x211203ec3ed12f6 0x13bc21581530faa 0x30540a689b9098e 0xd3403e8009078e) (w 0x217446d838507e2 0x2adc027856707da 0x632027c0530a9a 0x1f60fa8d991816))) (q (q (w 0x30244a9404f809e 0x13ec4b586d91342 0x1d3a027c04f035a 0x137c3d441758876) (w 0x73e42888430fe6 0x2fe41c2c9b90a35 0x137c4218675098e 0x213c3f987a9099e)) (q (w 0x339400445fb90a2 0xc8414f85fa8db3 0xa7e02780530622 0x6346928467159d) (w 0xcd4613816d02d6 0x14c0a68153053e 0x17ee384884e853f 0x1b62384c0331991)))))))) (q (q (q (q (q (q (w 0x1b660fa8b491076 0x6bc46dc83b0011 0xaf428788229373 0x1ed445d86ab0e92) (w 0x5ac0b9817104b6 0x31d418380b102a6 0x26e40f98151029a 0x2822183c053031e)) (q (w 0x271c69289b99972 0x7cc36c854d00a6 0x96c18549ed847a 0x27544dc8bad151a) (w 0x153402989ed13b2 0xc1c0a880b10db2 0x1b6668d818c860f 0x2d1c027829f060d))) (q (q (w 0x32bc4b0856c853f 0x3162183c54d009e 0x25ec0a68c7502e2 0x112c0b88afe92c3) (w 0x236c0ec86930642 0x1a440a980531816 0x25845f6814d19b2 0x63418381af02a2)) (q (w 0x1f4027854d1a2a 0x260a03ecb47053e 0x13c03e81ad1686 0x2142027c819168e) (w 0x19ac3a7407d93ca 0x99c21d85d1036a 0x112e2db87b6860f 0x1142335c0b11701)))) (q (q (q (w 0x236e1ec80e91292 0x204c24885030905 0x54c09781568a07 0xd0408a83789293) (w 0x2a4a1a0c7c90f86 0x110c1a6437992be 0x268c42e854d148e 0x2aa3e1c56d1366)) (q (w 0xf40974961813a 0x54c05783ef025f 0x32f4226845108d2 0xb144c9497b8f02) (w 0x11444b5823d0a92 0x258401f83ad013a 0x257c25f884292d7 0x1b0e35c87f10d86))) (q (q (w 0x4bc0bb80550681 0xe3c4b588190d86 0x25ec21880b100a6 0x11a465e88051d7a) (w 0x2744b088db089a 0xd064b0878107de 0x2a5a361c1771b19 0x14c2384781883e)) (q (w 0x2c44b5c4310fe3 0x2f721a0c341069e 0x1dfc20e83f11b26 0x1afa4bdc0531176) (w 0x14c25489950b1a 0x25ec319818c8b1b 0x26440ab87f30b1a 0x11a429c81011866))))) (q (q (q (q (w 0x37c420f892d083a 0x2c44d1885d1246 0x5c00e800301b6 0xd0404e80e1003e) (w 0x7c00e87c3100a 0x1a4c1a0809d01c2 0x1074348842e883b 0x38400f885d1346)) (q (w 0x27422783490682 0x30841758cba8a73 0x163600186490cc6 0x25440fe818b0511) (w 0x393c609463394f6 0x198c07782eb166a 0x221c7368d4e81df 0x54c0bb821d0ff6))) (q (q (w 0x164c40d82ed0202 0x206431980ef0ade 0x1d7c3b684090b1a 0x2974357891b0efe) (w 0x1a2c47b88bb0f6a 0xd2423485390842 0x2c4029844f0c8a 0x26cc00b801d0006)) (q (w 0xe3c4d183f1083a 0x36c5bb83ef0982 0x274070801f10ba 0x261c3e940ef8682) (w 0x201474b80551c6e 0x212a0bbc819070e 0x74029898b130e 0x5dc424885107e2)))) (q (q (q (w 0x110c34588e30826 0xfc44d9805301de 0x274070801f1346 0x390c44a40ef8682) (w 0x21146b1884e82ef 0x3846e189a2843b 0x10740778341013a 0x16362fe8cf68a73)) (q (w 0x268a03ec07d105d 0x1244389458d8b1a 0x10222c9c88910e6 0x213c09883290922) (w 0xb4415c883d1c9e 0x10264a081530202 0x183c1338a7b0ead 0x126c707853f03b2))) (q (q (w 0x120c4a084090b26 0x1cdc37c878b0eda 0x1a243da8a5d0e92 0x11a422188bb11ee) (w 0x14e421088e308c6 0x10c4058805301de 0x10744d9801701b6 0x13041c789a307e2)) (q (w 0x274070801f07de 0x7c00e87c30682 0x3be1a0809d01c2 0x252408081790d71) (w 0x83c12c804d0396 0x14c67b823d19de 0x5c00e80030162 0x11a447b86af0d06)))))) (q (q (q (q (q (w 0xfbc1a583b5100a 0x1134070801f0006 0x3bc04e8c17197a 0x5e029834101b6) (w 0x38400b842f1345 0x11341a583490682 0x14ba00bc09d01de 0x1543a487cb1c9a)) (q (w 0x268c1f88c871176 0x1a54029858d1032 0x38407780170d1a 0x2e5a026c341013a) (w 0x202c404881500a6 0x5c34a868d009a 0xd04070801f0862 0x140a00bc09d01de))) (q (q (w 0x202452188150d16 0x21da026c0b11016 0x12fc2698113021e 0x1cdc3a184830972) (w 0x13400580b111ee 0x1e0400f83ef071e 0xd0407080db002e 0x305c65e80530862)) (q (w 0x210c422809d01de 0x32f406d80170f02 0xd0404e80ef182e 0x20645ed823c802f) (w 0x36e4f38016809b 0x11c2077c14d002d 0x2a1c0a64179869e 0x36c00b809d1346)))) (q (q (q (w 0x1f6c06b884e81b7 0x1a4c1f6834f01af 0x5c06d80d10162 0x113206dc01713ce) (w 0x1eb4428420f970a 0x2114424884b105e 0x8721a0cd5f07e2 0x14c3f983410d16)) (q (w 0x357c04e88db07e2 0x5c06880db14ae 0x256400d8cf88683 0x11444e1887f0eee) (w 0xd046a883ad1b02 0x5c0688415013a 0x6c4bf820e8037 0x6e4b080db013a))) (q (q (w 0x83e29889430901 0x10c4058817907d9 0x1c4a00dc01b00a6 0xfc421081c70f7a) (w 0x295c72643418862 0x24dc3a4852d0f06 0x54c3488d250902 0xfb40a6834f0d1a)) (q (w 0x10c405883411bae 0x258400d80d101b6 0xcdc48f4341802e 0xe3c1d588430d1a) (w 0xd3c10743378862 0xcdc1f583ef07e2 0x1ac0e387db0926 0x10c405889610682))))) (q (q (q (w 0x6c00b80d101b6 0x32f200dc0db108a 0x36c422420f8982 0x268c1f8850a866f) (w 0x207406e849301be 0x6c04e84310fb6 0x664423401b866e 0x27843c38dd2866f)) (q (w 0xf2e1e588188683 0x1e0c291868b0831 0xd3c24183ed136e 0x23dc23888450e6e) (w 0x5340b5843100a6 0x5c00d80db0162 0x6c04e80cf1882 0x14c0bc83ef002e))) (w 0xbc4310162 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(9,103375185313602399072010312),(11,116012369502240),(21,896308694488260742),(22,53198934889711963091337350),(29,3579082731497109848095),(32,1121499123834839191),(34,936862535705043083),(35,1062978719843836079),(37,68007981018575742002372745),(38,8634058125027579314222),(39,8523238029752802369582),(40,132503701938349),(41,63),(44,1135020365459718191),(59,1035928528602734689),(60,115456573587507),(61,103371422700243763445039126),(62,138550948626493),(63,8264934065427111280673),(64,1013423727491358865),(65,9150666050926625734753),(74,129208119910446),(75,66497856896849516015362163),(85,113811735593098),(86,544757697290793402271456706700),(87,86871888511009),(107,136349642965014),(108,119857236893723),(111,1540284404378034201),(116,102816619053134),(117,127005874872366),(118,72543814246047864993816657),(119,116012369576087),(120,12765664862996902928415),(121,1058448728984215667),(122,68007981018575742270840969),(126,111230030490288337657135151),(132,1843312),(133,940939013525403961419945697309),(142,282277532887434866873424109578),(144,102265185861665),(148,1053944579668435079),(151,8117481711128026448011),(153,8265132240304597991457),(154,102816418226315),(155,517946396431958042),(161,9298010291897223168156),(162,2072696),(163,1288047087694594070),(164,10738720791),(170,86871888822305),(171,86871888756769),(172,55616380669045303061651592),(174,436899194788372505),(176,15503646766),(177,123155772473377),(178,3579064710501731868689),(186,522480784800989234),(187,1135043460572610649),(194,222104838832168),(201,508963937866727472),(205,31131758528153741401669642),(210,7859263322892843270280),(217,71031107332450595076456582),(218,517964540789899290),(219,5111763977948954719381432126767249),(225,127006882013353),(227,123155504037921),(231,76170370118765845412298812),(232,900821639964467334),(233,614090803631881119930512515220),(234,4612231017210795745342),(242,32340684347767820887670790),(245,1117019163707097185),(255,7505387883296789250697935456788507),(261,940943845724080279005808124002),(262,128452353101016640017219596),(263,121510196502674),(264,102816619348082),(265,1974396),(266,1058472919582482546),(268,103375628089504462335557650),(269,3947868971642803986461),(270,1117015858259410976),(271,72845861093901949281116299),(272,37782510941169116273442847),(273,8892389092256384262289),(278,851248505401106459),(281,72844680538322124993282214),(282,1053968764427460658),(283,96768433111086),(297,3579078226247946592285),(298,8892371075658583056529),(299,9187518983037898793074),(302,309519165923631669388991914015),(305,20605366681673887102344423472401563686),(312,34456525938062699905761286),(313,102816753746087),(314,544999334170386520),(315,100617462112370),(317,102816485367922),(318,99517816004722),(319,7637776292119451017247),(320,102816619585650),(321,100617327632498),(322,102816350888050),(324,819754100241612915),(325,37783396492987538264776733),(326,37783396492999086156791868),(332,7707625170669437038695704552898632),(333,1504317188130594886),(334,896306371617738378730550288463),(335,5030609566527761580877169369702446),(336,119861331779699),(337,1103484175300837491),(338,1116996623853338792),(339,7969808679346279465096),(340,66527433523256),(343,75264635128894884081246356),(345,5111781304272878963901548772966424),(348,11437499272096421175318),(351,8671005645374336917638),(352,13356357008817132494946),(353,13651644583316340760626),(355,72846451641947976275443826),(364,4464512927989814886425),(365,1058472919313989746),(366,109412029908202684592807978),(375,134155586125907),(376,255044967901577231259482112006),(382,1414163272303001642),(383,1414163272303001626),(384,37782326473739374294351901),(385,1414162721943142426),(387,37783175023955769817489434),(399,4612208498112677388350),(401,1558308699096301594),(405,12766200861180406939674),(406,86871888371745),(407,1135011022429913265),(408,1058470171138973835),(409,4243233078742872473638),(411,126447528566823),(412,13356357008817132494890),(413,1139531116342132769),(414,11142297321521979711530),(415,9150666050929377599622),(416,2535581007247682051848713466544145),(418,220457719136328),(425,67797402372312750923445173886997069834),(434,1747449987975569480),(435,8043735295270669844679),(436,70730646931628244690362502),(444,347),(445,14698537162),(446,121510599196879),(447,4612194984015327379516),(448,69520577260728968090386566),(449,1058466323519627465),(450,70730241071732873248194675),(451,131951059410991),(452,1058472920589369458),(453,455612715245090992391564951686),(454,4464621029226963255352),(461,32039633637626512138633226),(462,13651108587333000847410),(464,71032730763038616022532234),(467,120960977576075),(479,12986944727089064566861),(482,15200626076826045120544),(483,1053962173465280650),(484,8634062628076712738963),(485,120410416078894),(486,111611974221965),(487,1657386792527667271),(488,37782879731931553494065183),(489,130306826453197),(490,8301967166263362986119),(491,102816485187731),(497,1504246261309063238),(500,59489078611643519304379446552884011050),(506,1837530776011939919),(508,1585320400517333017),(509,729113),(514,1747449987371507729),(518,554663028300166858149860737046),(519,29017319088589939268976656),(521,132505379938511),(523,8302025738900263403673),(529,72846451650959024357851345),(530,123709286916241),(531,4243124977508542398470),(533,986405429805555859),(540,66499000275189672247255095),(545,120410819158130),(547,117112149532786),(548,120410684416114),(549,37783175123059703584112682),(551,116562393710707),(559,2515318406800869481697668424515616),(560,8634112168221497196715),(562,9298217461878128738460),(563,132506654728361),(565,1058466323519627468),(566,124259378307186),(568,45084674867222),(570,73752592536779443454320793),(575,188022394601542),(577,188022394601494),(578,188022394503190),(579,188021991850006),(592,1117019166458962054),(595,12766687180112651345939),(596,131953543487632),(597,75263048690874751508447377),(598,136354476007629),(604,1558296054712647754),(605,1558296054712647706),(606,1558296054712582170),(607,1558295504352788506),(613,120410617757789),(621,136901614207129),(625,1837521980522823709),(627,1032479775902164654429017956383),(629,13208949747138566045766),(630,37480131907821365445066780),(632,129207717552333),(635,139103053766856),(637,13893034119),(643,139103053611165),(646,4612208489316584243260),(647,871585959134056323021737304096),(648,235851150409750),(649,309514329630138465305336471574),(650,103372308143979643743551510),(651,12765628834750780792858),(652,6937411062853300212682058814324815),(653,8634062628073960980595),(654,1540294299177181203),(655,27506088018085959281655839),(661,1585320401323098192),(662,1585320401323098144),(663,1585320401323032608),(664,1585320401054597152),(666,1085494518957334663),(667,1540297597712261145),(675,129208120270962),(677,15436898419),(678,15705333875),(680,132505043869767),(687,1540284403572727833),(688,12215058455),(690,13872496542763753201761),(697,6863013050369096867955),(700,13208413748962376736809),(701,76171477279255118063509618),(702,931005871429744086342015844406),(703,1414190210337841178),(704,36271648864101102147436584),(705,1013426478417305631),(707,8486344547653704138899),(714,76171477238698530349047922),(717,12987588814957059964960),(718,1058472368484507787),(727,8670987641972487217325),(729,1058470170803470504),(738,14020088496555383291949),(739,7707625169460437423097580949741640),(740,61147003124512628533347499552801423432),(741,750222797004499303255383293958),(742,138548934877277),(743,8892398125847945208020),(744,517946946456313882),(745,9335110971468507898056),(747,4243215057748501323838),(748,1080994218401956027),(749,1017933375104016498),(760,7600495458113886093329),(762,1135036313881665675),(763,4192877687674215211631825992392432482469347382),(765,76171477301774759091486780),(768,1117016964952383602),(771,97863179329587),(774,4280162587441778540566),(776,1116992773346967574),(777,12550791338),(778,134704335839346),(779,124808731189362),(780,134155586912370),(781,134155586650226),(782,1062978720179241074),(783,15772115119),(784,1117016967099867250),(791,139104664068210),(794,102815746908274),(795,12618090917005437296662),(796,136905641074802),(797,75263971181233261386203250),(798,623989487689330235919275655198),(799,1135043461982617715),(800,842271545871089778),(801,1135043461982355571),(803,136355885244595),(805,1040455772226838663),(809,1017928977057505394),(810,124259512524914),(815,1585333595798208544),(819,842273747041861766),(820,9298276030116244635762),(821,10670579735),(824,8670811986191574941810),(826,102816284008587),(827,127008760848519),(832,1139544860908814445),(835,623996741834566266351730892914),(844,213856219643910),(845,126457730384006),(846,216055242899462),(847,218254266155014),(848,213308745809960),(849,34456525915544702910005266),(850,222652312666118),(851,224851335921670),(852,224853617901608),(853,3449143),(854,3481969),(855,3514655),(856,3547451),(857,8523413677836462268531),(858,3911088088881178435656),(861,27202970889757340920266758),(863,11812519982),(864,32438948806682),(865,8117274541696272703627),(866,34759975017691208860557334),(867,4427475311459307946008),(868,3547423),(870,3318049),(871,2103172047373022330904),(872,218256548134952),(873,220455571390504),(874,1058466322848080019),(875,3187043),(876,1040455770817552556),(877,3763370003509092352039),(880,3350823),(881,3187015),(882,12987016787981905887309),(883,3481903),(884,3547439),(885,1918682085339255078928),(887,17531416866987303042629638),(889,168780672630856),(890,3088695),(891,10671595673),(892,3547447),(893,7748456767556892696723),(895,37782916774041237999403034),(896,32989308665882),(897,227808473316451472254693490710),(898,1302551),(899,842273747646120104),(900,36572773311689007787507735),(901,195168951697480),(902,3285347),(903,222656742391880),(904,1288059732145463322),(906,224306009833544),(907,27808651491856696322809878),(908,30830486416546749686562822),(909,6936754982421794029713),(910,100615582834826),(911,842273746773524594),(912,3246996296128092782662),(913,3481935),(914,3514703),(915,123708951314577),(916,3357681261970483920902),(917,186372858675272),(919,12765561280205473407007),(920,9150666051479267565703),(921,34760196396652087828807702),(922,1035930730847658123),(923,3514711),(925,13356005721448725102666),(926,37783101309056311812931632),(927,76171477279255118197964914),(928,1540297598517370905),(929,3514715),(930,222108463186019),(931,9150404784419448447030),(933,563012631691485213),(934,129204361732241),(935,522480784197009458),(936,8670902060383414247575),(937,1396146674501828639),(938,48383209693215),(942,119311240388806),(943,3449191),(944,3481959),(945,1058473471284658290),(946,37783175096029308116254751),(947,6936868841489094409861329377149000),(949,124259109585010),(950,3416427),(951,7674638256168789745799),(952,3984978655114472964138),(953,12987070831177367224352),(954,62481180285764706409408955042008801321),(955,1062978720179503218),(956,3911169165215450349574),(957,8523233532200489115763),(958,111225787617547597250273360),(960,8302025743848468324497),(961,1135030266030686301),(962,222659225526348),(964,1099002568523808882),(965,3449203),(966,109416273159295822887477290),(967,1053962723153600659),(969,7626485627525184376429470749720620),(971,114363101438023),(973,1040440377856114857),(974,481939041164967978),(975,424),(977,1540294300586934342),(978,3948067152568611627070),(980,4612231017210392854588),(981,120410080436338),(983,4169401060405654708286),(984,3357681263619953197062),(985,74962256311735308865028210),(986,3440702),(987,4243237584543737692202),(988,138546586230899),(989,1117015867520663641),(990,1008889889079107600),(991,846782120068758964697514983430),(992,1008893188151312417),(995,1080987069696835665),(999,1121523314097250473),(1000,7140032177226632345236223594078240),(1002,76168082704473110430072864),(1003,120960977100914),(1004,127007083249763),(1010,1053965468308422745),(1011,56221876731642479375466634),(1014,139102919409821),(1016,5503500310),(1018,1135033563760001095),(1019,65289410557456870878118033),(1020,9335174021861613166706),(1022,4243160996958571937803),(1023,1134992874514653275),(1035,500184299868538469886584078382),(1053,103366643671187),(1054,1117015865373171770),(1062,4612167953620597448730),(1069,1080990368231456839),(1070,13893214406),(1077,428),(1085,9298240005718076661856),(1087,76171182131349938308202610),(1088,1053968764359983142),(1094,1121499123901980838),(1097,5906153494),(1099,126455515504777),(1100,96218878451851),(1101,12322934001327489499206),(1102,1585333595798110240),(1103,1121520564580032626),(1104,130306356666570),(1105,13872496542763753201720),(1106,9150621011627119288416),(1107,129206509478033),(1108,842273197621600371),(1109,4612208498113751007292),(1110,8671010165468249555058),(1111,9298276030114096889970),(1112,123709085573136),(1113,13577312604388730871887),(1114,4464634536726974890016),(1115,1058470169796796589),(1116,13872496542763753201752),(1118,1058466873409683663),(1119,8671014676764458287218),(1120,414381199000584218),(1121,436899746759032864),(1122,3579064710502336151584),(1123,10671562897),(1124,1044962120431952007),(1125,842273747042107549),(1126,846779546565165170),(1127,544999332492329016),(1128,1121499123834757255),(1129,842274297670320242),(1130,9298240006267967332527),(1131,9150666051479267770566),(1132,123708951281809),(1134,4612194984016132833342),(1135,4464621029225822404656),(1136,1139534962686836850),(1137,116562259992721),(1138,828762947018973298),(1139,34154073086199163196268562),(1140,842269347720290438),(1141,36573880323514957748928556),(1142,129205167055014),(1143,1035951069798907993),(1144,129207784661197),(1145,13893156945),(1146,8338874179505261527154),(1147,3506238),(1148,409860003831472150),(1149,13960339527),(1150,113812943978641),(1151,108205613165563492789141574),(1152,87971601784967),(1153,134150553231474),(1154,14020088512500382261301),(1155,13577348635934796931113),(1156,8670811988390866665606),(1157,88521223381088),(1158,121504357154906),(1159,123709622419609),(1160,1017916332405334130),(1161,1139534963089514610),(1162,1040451924674601105),(1163,309521584070576447957808676896),(1164,139100771729565),(1165,3514721),(1166,37783396492986989851140125),(1168,3416379),(1169,1013431426891784399),(1170,950359589014364275),(1171,120960977592525),(1172,139102919450829),(1173,1121530463204606041),(1174,123709286916303),(1175,123709890977992),(1176,96218407903275),(1177,1017933924859535474),(1178,3449175),(1179,3383639),(1180,12987016787981905428497),(1181,127008694198473),(1182,96768768712843),(1183,69823509664897919183216663),(1184,1117015865104736310),(1185,2892119),(1186,3416445),(1187,213310893555784),(1189,6899911046515666509959),(1190,1058470171944280203),(1191,87971601784979),(1192,1053945129088696458),(1193,842269349062525062),(1194,12987016787981637378080),(1195,1121520564311597170),(1197,127005875372207),(1198,111230030490288337657126959),(1199,3416411),(1201,1058472920119394418),(1202,2941271),(1203,1085496717980688557),(1204,1139534962821079154),(1205,14160543766),(1206,1053958323832209555),(1207,15100354663),(1208,129205167079470),(1209,104576326593708772664172570),(1210,13208413754460270542886),(1211,8633787858466026315806),(1212,8634112177563386011744),(1214,842274297670213779),(1216,37783101264010418793480221),(1218,127007553347719),(1219,4612194984014522073136),(1220,14698496083),(1222,120960977641586),(1223,87421711753366),(1224,136351858475181),(1225,1017933374499733618),(1226,12550873269),(1227,102816082665617),(1228,3099395317538511470598),(1229,1918659564040838266886),(1230,9298275992726473170974),(1231,132503433502889),(1232,100615985488010),(1233,114363102060679),(1234,13651153631026661179442),(1235,4464580474287509782553),(1236,12618117945200270843926),(1237,100617461899411),(1238,468430992672538662),(1239,12282224787),(1240,13208332681418425950255),(1242,129205167079563),(1245,3481963),(1246,1032495794575179479632694444058),(1247,12685009069),(1248,11745444009),(1249,1058472919582457970),(1250,132505044328583),(1251,87421443301514),(1252,13355960682153647882282),(1253,481918149437308975),(1254,129207314825423),(1255,76171477238696330990370930),(1256,9150666051479267508390),(1257,123709756268691),(1258,136351656902713),(1259,1085494518957596873),(1260,15100797081),(1261,66196326467762455615684746),(1262,9664323631),(1263,1013397337399746607),(1264,13577366650333239574576),(1265,9187537021625127215218),(1268,123155906756641),(1269,1099007517198532722),(1271,453139555803097756709925568650),(1272,1843324),(1273,8338910206652945940594),(1274,13825605679),(1275,11409866798),(1276,65288746528713412862705809),(1277,12987070844371908952093),(1278,6863017558368448749683),(1279,102261762416683),(1280,9298167939323516395550),(1281,1843320),(1282,123703447691379),(1283,224306882355276),(1284,48383209750550),(1285,128658296430691),(1286,2039904),(1287,129204361674891),(1288,463919145432891414),(1289,7674777839166848221226),(1290,8486326530506415587462),(1291,1135043461982617789),(1292,136355885326525),(1293,1017933924591100018),(1294,102816619511922),(1295,15100797073),(1296,8634062628074833469578),(1297,846779546027999346),(1298,129207382008013),(1299,3357640721874572009491),(1300,103366643867762),(1301,1058466322915647686),(1302,123709756686493),(1304,10551816850933027127321),(1305,846779546028277874),(1306,76171182131349938307481675),(1307,9150666051477992497287),(1308,9298276029017134923869),(1309,4612231017210124419128),(1310,436899747295903776),(1311,8670983144970466771151),(1312,3948017612972844769342),(1313,4612122917624525439038),(1314,27506161805062804009533446),(1316,7505387856700126030729720984199195),(1318,436897547735752736),(1319,8633918495293162176626),(1320,8634031105628100214899),(1321,12987016787981636984849),(1322,12618036862264231256095),(1323,10671595665),(1324,12765709902292852490266),(1325,1013413832088191132),(1327,13960339531),(1328,113812741693515),(1329,32039412254177976394006534),(1330,1139539913509396685),(1331,1139539913509298381),(1332,87421443293329),(1333,103371201177208933120147526),(1334,1058473471284396146),(1335,13577312604388663763017),(1336,4612231017211466842174),(1337,1540350927046377494),(1338,12987052816778052313120),(1339,1035925232752582790),(1340,8707921672962785788108),(1341,842273197286113395),(1342,4612122915973915475997),(1343,100616656593031),(1344,4612122917624927993888),(1345,14020088509751536082989),(1346,56221766037669437796352171),(1348,940939013525403965817992208413),(1349,1302561),(1350,279253966913945622),(1351,544969643463688217),(1352,132506252337350),(1353,416),(1354,113813010128967),(1356,139100906021032),(1358,1585350638228340768),(1359,7464550728467797728603775821422622),(1360,8080110801831311179798),(1361,931043344219167655751412547668),(1362,120410483581133),(1363,13208413754460270772294),(1364,1121520566325100658),(1365,116010826260627),(1366,120410080428147),(1367,1121523315976364201),(1368,9334894770645156020338),(1369,74962256311721564968992839),(1370,1044962122311344334),(1371,1040455772629491847),(1372,824250001945419890),(1373,129206576603275),(1374,13892198475),(1375,1058469621718966472),(1376,94904624852840169098043423),(1377,12618117938603604172822),(1378,100616052662425),(1379,10551947467966671740957),(1380,12322934004627232383050),(1381,98416425255046),(1382,106394770266968805148852256),(1384,1841989291568349190),(1385,224852208443402),(1386,109412145684615),(1387,3099408830539973672970),(1388,109407312994335),(1389,579418204780369403677260562474),(1390,123151476981792),(1391,195164521971718),(1392,186368428949510),(1393,579425458482892557694504747046),(1394,8634112174271025463430),(1395,14765744211),(1396,279240771163602966),(1397,108203325485551235583762470),(1398,1032479775976032704315389599826),(1399,1085496716705276043),(1400,8634112154473709068347),(1401,9298240006267967611082),(1402,108207494967663784778072111),(1403,76171182131347190535807180),(1404,12987016787981905813536),(1405,1657454962584387664),(1406,36271648783040158756298792),(1408,100616052662407),(1409,936862527852568607),(1410,1040445877024604298),(1411,4243233054552609906714),(1412,13577366650333239771216),(1413,12765709898993713274909),(1414,931039717331005828323848421448),(1415,37783396492990287043846173),(1416,14020088509751939129436),(1417,824258249557745814),(1418,116562393735283),(1419,517963990832758806),(1420,76171182131349937167130738),(1421,623994323983093688972834766890),(1422,1842015680384352262),(1423,1504253408134668358),(1424,224851671531530),(1425,123624987840968476690931730),(1426,103375628089504463544025158),(1427,12618581872588349693977),(1428,130305953980587),(1429,129207382007947),(1430,1085496717980950733),(1431,6774587278111916776881606179225670),(1432,623996741243946144035175325721),(1433,1396146674501730335),(1434,76170444040882567685316756),(1435,15436726343),(1436,114852565094406983399596124),(1437,87421711728785),(1438,127008761258150),(1439,9335106446426121814154),(1440,4464634531777159290905),(1442,12618090913706902216729),(1444,129205234262155),(1446,1040455770481967273),(1447,225330477507074490446970544146),(1450,8597196169225585631392),(1451,13577366650333038387277),(1452,13577366650333038239821),(1454,14765744203),(1455,103371644007166290231492690),(1457,9298240006267967250602),(1458,121510733349021),(1459,8560329705972183711912),(1462,120960977551443),(1463,93696215411453014768295958),(1464,1085496717980852429),(1465,1121523315976511686),(1466,1585335794821406800),(1467,136903761952921),(1469,522480785270915134),(1470,842273746773524627),(1473,9150666051479267631279),(1474,14698537099),(1475,111225787599529900205940815),(1476,6494033124652764766344),(1477,9298240006267967594698),(1478,129207314809039),(1479,1040445877025063113),(1480,1058462474557808840),(1481,8670987639222433071242),(1482,13893156939),(1484,9298240006267967594703),(1486,120410080870557),(1487,76473708738656327737770163),(1488,14020088512500852293692),(1489,13356379571894910541922),(1490,129207314800721),(1491,36272091640008665385730100),(1492,100615985504401),(1493,127006881923177),(1495,2434178864865948489930935166894132),(1498,1058460275534569670),(1499,87421443252359),(1501,132505044304017),(1502,76170370064709454268063775),(1503,7626493056676983223126425174900808),(1504,10201342041),(1505,127007486197895),(1506,120960977641619),(1507,1040455772629557383),(1509,8523229028602338467990),(1510,9150666051479267909830),(1511,14698561611),(1512,1121523315976560841),(1513,9298140911124588765262),(1514,114363102470279),(1516,1540294300586934294),(1517,1053962173465280683),(1518,13577920662914648899632),(1522,37783396502006285545832488),(1523,1540287703315791951),(1524,824255500577087585),(1526,116009685147786),(1527,8375664079363223412871),(1528,1058472920723611783),(1530,851283145454321821),(1531,103916399558813),(1534,70730204169238078947467402),(1535,14020088505352482938909),(1536,1842004685268148230),(1537,14020088496554242416693),(1538,1824007878944710662),(1539,123709890822301),(1541,12550840490),(1542,12765561280206010277919),(1543,132502896590993),(1544,129205234262191),(1546,10671562899),(1548,1035927981598785670),(1550,3911061066183835009030),(1551,109413152407687),(1552,1053944579131490442),(1553,824254950284402785),(1555,15100797085),(1556,71032730812578761746538634),(1560,123323051687098433394622482),(1562,1040448076048335047),(1563,9335092953221707718855),(1564,11745443879),(1565,127008761233447),(1566,15033565217),(1567,114363102445643),(1568,986402131471908998),(1569,132506184548448),(1572,1035927980457377815),(1573,27808651527885493341773846),(1575,1121496924475826326),(1577,103371643899063401802514511),(1578,1080994218401956011),(1579,1040432681274695830),(1581,8523413684433464967302),(1583,131955220553809),(1584,13651113095329869160503),(1585,1035927981262946350),(1586,279249568330498086),(1587,11437499272096421175334),(1588,1008919575893114927),(1589,9298240006267967332522),(1592,1657439569421631536),(1594,100065759912075),(1596,6774587279018832520536411041497158),(1598,11585118260682304167978),(1600,129207784546474),(1601,113260302041135),(1602,1540279456575709215),(1603,123155906691105),(1605,1085496717980573866),(1606,1040432681274720431),(1607,13825720367),(1608,2877899250978227568646),(1610,213862662881379),(1612,824256600088977543),(1613,14697603155),(1615,10671562887),(1616,1974368),(1617,16174227545),(1618,100616522227758),(1619,563003285842821152),(1620,14764687443),(1621,6936682920978861400204),(1623,1040455772562309254),(1627,139100771688618),(1628,127008760971335),(1632,1139539913509134509),(1633,1139539913509036205),(1634,123323420671523352985853984),(1635,123705729687702),(1637,100617126535303),(1638,98967926202513),(1639,114363102224523),(1641,188029843734610),(1642,4237642543515028428393852329292736487647207468),(1643,941321048107474976),(1644,1053962723422486666),(1645,8855491084563197567006),(1646,37783396492986988307603485),(1647,8634112154473641828406),(1648,123708951306438),(1649,96768768680071),(1650,127005338452103),(1651,124258908258418),(1652,2072672),(1653,9664323615),(1654,1058470170803527855),(1656,134154512908402),(1657,127005405601927),(1658,788223404620783751),(1661,108203325485551235583762511),(1662,132503232192687),(1663,1085496717980590253),(1664,129758144512139),(1666,13577348635934797389872),(1667,132503232192657),(1668,481918149437284378),(1669,139100771664029),(1670,94909975052706117683920943),(1671,132505379938449),(1672,13355929156955920621615),(1673,9298140884736309698590),(1674,1121523315976298665),(1675,614090803558139179633424580776),(1676,5030631863957386563715866889134251),(1681,1117024664621293736),(1682,136354475475033),(1683,103371644061172647422713878),(1684,927825092632322126),(1686,10604380239),(1688,842273747645841542),(1690,1053962173465305226),(1694,1135030265493815389),(1695,8117490741968861659293),(1696,11437260581316103290899),(1697,1630361895557537869),(1698,75263159357832243644145800),(1701,1044962118284271751),(1702,14698561629),(1703,13208386729564038815782),(1704,15772377295),(1705,8117553796213345214663),(1706,824257699667894444),(1707,1612345298024603689),(1710,13356577678601401155626),(1711,123155772538913),(1712,8634112156672665083962),(1714,9298276032309361516649),(1716,8892267487368991449233),(1717,8707921672960638042284),(1719,12282224778),(1720,100615985381510),(1721,139100771754162),(1722,91277847448039477437923375),(1723,8671010147324763955334),(1724,1053967119656853683),(1725,432),(1726,129207314800841),(1727,9298240006267967209642),(1728,129208052998283),(1729,2039932),(1730,828762948898177171),(1731,413),(1732,716158658924912719),(1735,100066162573335),(1736,86867525984283),(1738,3473467),(1739,11437526291494759424041),(1741,563003285104230429),(1742,1008919572671488031),(1743,12282224775),(1745,4612231007314721243198),(1746,1819518574713471015),(1747,5111721883152100106344666978459709),(1748,53332220182560),(1749,66526963695648),(1750,109412398870107956040917039),(1752,37783101309046415067316241),(1753,1824026575072108616),(1755,1837537373954220104),(1756,119857237205085),(1757,6863017558368784269427),(1759,13872496542762075299913),(1760,1085494518957334697),(1762,9150666051479267565734),(1763,1842038771873669164),(1764,9334894775043202564230),(1766,13577312604388730839117),(1767,3579078221850168524829),(1769,106390084321065885076029457),(1770,129207382008015),(1772,106390785351392678063595552),(1775,1751932692720738310),(1777,4612194984015730008106),(1778,8634058125025498710151),(1779,70730646931628243549544618),(1781,65288156192370657376477319),(1782,123709756661965),(1783,1751930493697449994),(1785,74962256293718160435437736),(1787,13577366650333239771184),(1788,117581244339748101895807014),(1789,3911169165217732329512),(1790,222654258995218),(1792,129206173704365),(1793,100615985537177),(1796,139102919475357),(1799,4243233078743140909098),(1800,103916131229862),(1801,3383355),(1804,65288746582760457151651976),(1805,8855364950236311781438),(1806,65289705903524282327285908),(1807,9298140851200600817696),(1810,1135009922515615900),(1812,1540347076943470623),(1813,401447),(1814,14020088509750865256508),(1816,13208332681419029930031),(1817,8855419053355559501905),(1818,13825851550),(1820,12765628834200420605963),(1821,109412398870107956041179215),(1822,100617059377297),(1824,9664061471),(1827,1040455772226789511),(1831,123155906789409),(1833,2072688),(1834,927830044595920943),(1835,981884780364947479),(1838,8633859946850014077069),(1839,3579078220201102409754),(1841,896344759624742151614636867626),(1842,134702188298408),(1843,623976789503702350425024282656),(1848,65288783476248604570755222),(1849,846779546564903046),(1850,4464621029226359275576),(1852,4612208498113751253054),(1854,75263491412736369298186390),(1855,13651108582384392953911),(1856,4169401058206027333664),(1860,707145415577936006),(1861,1824007880823758854),(1863,11677589535),(1865,98967926169768),(1871,83569393541151),(1875,9298240005716868702286),(1876,13824811039),(1877,12986944727088460570656),(1878,1058470170803527819),(1880,14905478146905801613352),(1884,111225787635561995961163824),(1886,86871620378763),(1888,28110587807869520008265734),(1891,544988887400448062),(1892,1080972771884539985),(1893,1053944579131260967),(1894,86871619936289),(1898,8043717277023668322442),(1899,9298240006266692165771),(1900,481917599077490714),(1904,2039920),(1905,846779546565206150),(1908,932356187030601873),(1911,132506587684998),(1912,1974392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e00b815301dd 0xd0200dc34f0fe1 0x2cc440e40db8816 0x4b2077c0530566) (w 0x2ec5b74179814e 0xd0629e8de28567 0x1102204cbed02a1 0x11c422a809115c2)) (q (w 0xc403183571422 0x324242441995d2 0x230425e87b107b6 0x1d0c39b852707ee) (w 0x252c446441d91ee 0x2612217c18b05c6 0x33c2220ccf30bfa 0x2d9409844519432))) (q (q (w 0x151c5b883888903 0x140e61c855c8937 0x632285c1a905b5 0x7d44898cc1169a) (w 0x258a291c5471632 0xcc40a880171596 0x2aa229cc547156e 0x250c32f458d8886)) (q (w 0xb1e24d82c68b27 0x39ca24dc5471705 0x24c42f745fd9692 0x253448445a58b4a) (w 0x23440c646338356 0x113439f442f885e 0x1a5434987b30692 0x21fa322c68f000a)))) (q (q (q (w 0x165c69183471daa 0x1a54349868f0bea 0x316c16d87630392 0x2aa2324c6450a8e) (w 0x108c6918683888e 0x241d883ed125a 0xd2439f44238392 0x322c2ea86930f66)) (q (w 0x151c30c8ce71cca 0x187416d87630392 0x1a4c64587b28bab 0x151c1a489f3031a) (w 0x192416d87630392 0x175600385d5089a 0x173c2cb834710fd 0x9dc4ab89690ed6))) (q (q (w 0x175401f87770b66 0xb6c3b181c90a8e 0x108c5c945b38c92 0x151c2cb83470bb6) (w 0x6b432287630392 0x1a542d982db0c92 0xa0c00444238d26 0x1a4c39f45b38ed6)) (q (w 0xec4003844d0d1e 0x32044e1834d06be 0x22fa1d8c4230a8e 0x165c0108009075a) (w 0x151c2ef818713a2 0x270c30e86950043 0xec41a484231902 0x345a2cbc6930a8e))))) (q (q (q (q (w 0x177c5b18239030e 0x18742cb82830d2a 0xec43b583491902 0xec634786930a8e) (w 0x1cfa2cbc35f1721 0xd1c1b3c69306ce 0x108c2a3859714f2 0x2a122cbc7770d1e)) (q (w 0xa0c13e8d190db2 0xd8c33880090d26 0xd2c3b58a790d2a 0x1ddc01f85970692) (w 0x165e1d884230a8e 0xd2c2eac69510fd 0xec42cb85a70d1e 0x1a3c1b384228c3b))) (q (q (w 0xd1c2ea43678c3a 0xec42cb85a70d1e 0xd1c4508366868f 0xec42cb85a70c3a) (w 0xd9e5fa8a32868f 0x16640298a0b0f39 0x108e27a853a8763 0x9c22cbcec10905)) (q (w 0x1c4415e8b330062 0x20122d3c6c90df2 0x56e3ed87c502b6 0x22ba2eace671045) (w 0x32041a6461d8a8e 0x19402f86988c8b 0x19c653084bc8c93 0xc408780110e31)))) (q (q (q (w 0x2c5c5748471091e 0xdbc32b44718876 0x33622bbc5770aae 0xd3c4ba4385870a) (w 0x15ec31789ea8d13 0x18be0b5850e8af7 0x12fc0188b1f1331 0x12542468a450972)) (q (w 0x14c4d646b98876 0x1c4e1ff83f88db3 0xc6e274831b122d 0x93c2ff868d0bb9) (w 0x36146dd45dd830e 0x1d5e0298a428bff 0x1e1e19281f10619 0x1eb60fc854718d5))) (q (q (w 0x28523d9c1f918d5 0x240c0a847c3844a 0x14c4628a088f97 0xccc15a84868fa7) (w 0xe3c1bd42b580a6 0x2894222834c8ff7 0x253a40dcb65098e 0x14c51e487782e6)) (q (w 0x22ee0d68ab89143 0x22fe02981990565 0x204043804b0109 0x14c467404b883e) (w 0x21e3fb834c8103 0x231600380051b91 0x233e0668283189d 0xaea117c053045d)))))) (q (q (q (q (q (w 0x14c15b42bb80a6 0xaf602982bc856f 0x28ea468c0531461 0x14c54048db80a6) (w 0x24260298a8c91ef 0x147a48fc053151d 0x14c3d7451f80a6 0x1ed602987b48f5f)) (q (w 0x2ba2498c0531481 0x14c2eb494380a6 0x237602988dc8baf 0x2dea199c0530665) (w 0x14c461494980a6 0x252e02989a69187 0x36c23d4c0530f51 0x14c4c3495980a6))) (q (q (w 0x258e0298e0e92c3 0x14324b4c05318c9 0x14c72f450d80a6 0x117e029845e92f7) (w 0x39e24bfc0531ce9 0x14c53e498380a6 0x262e0298e80930f 0x387a46fc05311bd)) (q (w 0x14c70d49a780a6 0x230602988c0935b 0x3b1a0dac0530369 0x14c53849b380a6) (w 0x26e60298a10936f 0x22aa3b2c0530ec9 0x14c3ce48ab80a6 0x1dc602987708f3b)))) (q (q (q (w 0x2a823d2c0530f49 0x14c11049c380a6 0x1f5602987d48443 0x2d023a7c0530e9d) (w 0x14c38149e580a6 0x279e0298d408e07 0x64a4f6c0531b45 0x14c0b2419380a6)) (q (w 0x1036029840c82cb 0x289a504c0531425 0x14c4c04a1180a6 0xbc602982f09303) (w 0x1cf212ec05304b9 0x14c18f473d80a6 0x98e0298262863f 0x75221cc0530871))) (q (q (w 0x14c14641d580a6 0x73e02981ce851b 0x2c3a10ec0530439 0x14c1c64a1380a6) (w 0x17c602985f0871b 0xa2a225c0530895 0x14c1bf428b80a6 0x1ede02987b686ff)) (q (w 0x2b6a50ac05315c5 0x14c2fd4a1980a6 0xc1e02983068bf7 0x1062159c0530565) (w 0x14c20e441980a6 0x169e02985a6883b 0x2c5a2eac0530ba9 0x14c0ba4a2780a6))))) (q (q (q (q (w 0x14e029847082eb 0x24221bcc3791615 0x9fa03cc08100f2 0xc474427f8272) (w 0x23a603086a688e3 0x321a2b9c5731031 0x174440e4a2f8d2a 0x74407d45d1905e)) (q (w 0x7462318469034a 0xaf2231c3f11185 0x308440c4a3184d2 0x21ac30285109477) (w 0xb5c05d89e51212 0xdb41e08ec08a23 0x1dfc2a985ea8c0b 0x20624f2cd8712d2))) (q (q (w 0x125c4bf4a3d9996 0x290e03381609483 0xb340d580030fcd 0x26e20d5c1ab11da) (w 0x58442387db07f6 0x1400180ab1082 0x6ac06980b1044a 0x1f9e39b886a8357)) (q (w 0x14f447f48ed8906 0x17d429e850291ff 0x23fc4e741f783ee 0x140e0fb80090506) (w 0x22e45f3862305dd 0xbf401a82fe85df 0xc642bf867285ff 0x22e64ff88488aff)))) (q (q (q (w 0x29a247fc41d13d9 0xa8405049cf8196 0x23d62a388f48543 0x26f24ffc0cb1675) (w 0x6d43808a9304b6 0x26f6417885109aa 0x9f613e871b0319 0x111c38dc63919e1)) (q (w 0x291e4f6884e948b 0x321c0a9827d148a 0xcb476680a90a42 0x26f418881b507fa) (w 0x291a4dec85109aa 0x11bc0c68279055e 0x321c09681310092 0x54c24088430a42))) (q (q (w 0xcb476680a90692 0x20bc6c889bc8093 0x120442188510092 0x2a41a481530622) (w 0x1261fe832d1d9a 0x107440e8a4303d5 0x1442789ed0922 0x9f438d8805022a)) (q (w 0x148464381b5088e 0x454346885109aa 0x54c2408843100a 0xcb476680a90692) (w 0x2143b78e8884fb 0x321c1968ecd02a6 0x14846438d0f0a42 0xabe48d850e810b))))))) (q (q (q (q (q (q (w 0x1dc2196c4cf0369 0x98c3db441d8b6e 0x111e0c7833284c7 0x182a237cc571031) (w 0x2f2c62b45538aa6 0x1dbe20383648e37 0x1a924adc95b1031 0x1d3440c40b38166)) (q (w 0x210c08a882e937b 0x9261248c86948b 0x20bc024827d1095 0x9f6054834c8093) (w 0x2062042c2510109 0x33743f94a47946e 0x365c6fd860a9497 0x29866d9818494bb))) (q (q (w 0x8ec11e81cb1d25 0x8f647183ea8397 0x1b0a538cc0f1031 0x6ec36346c38152) (w 0x29f6666881894f3 0x2142540c2511031 0x133c3d44a8592c2 0x290e5218840950f)) (q (w 0x19ca324c6490d41 0x17ac0c28527040e 0x2d5c5f2870f0bd2 0x1df44d942078c5a) (w 0xb4c32b8207080e 0x25143bf879905aa 0x12445498d870552 0x54c0d2844c840f)))) (q (q (q (w 0x26141b18bfc8a4f 0x5c0a7477d8006 0xc642e28344951b 0xb7e16f86c70dfa) (w 0xb7e16f82951805 0x10d4314848b0c19 0x10d600782bc868b 0xd722e2c4911141)) (q (w 0xaf21aec9470dc6 0x18c600460d84b6 0x1be476582bc8c53 0x43c4a146fd9af6) (w 0x3c0088332951f 0xd401b879c952f 0xde13382bc806b 0x2a6e0de81bb045d))) (q (q (w 0x2a8605f847b1645 0x2062125c24b1031 0xd5c47741e983d2 0x1f3e3e788189573) (w 0x2b3e52281b51085 0x38c415e825b0c0d 0x175c41246078332 0x206256dc81f1042)) (q (w 0x187c40c47318e62 0xd9c1928a328c3f 0x148e291881886cf 0x4401883c10b2d) (w 0x250c450873706da 0x1034431886b1126 0x18146d4440d944e 0x250c01880111142))))) (q (q (q (q (w 0x121443587370906 0x21ac4dc873710aa 0x215c3e988708b2f 0x135462545978b2e) (w 0xdb43b346058876 0x22846d487370f46 0x175c404476790d6 0x2c92449c80d100e)) (q (w 0x2c7c27083f70e56 0x22846d489350e46 0x214a395c7b50f3e 0x24d4570ca271a4e) (w 0x2b6e56d87b50176 0x72a571cced1031 0x1c6e0d68c570e36 0x1a960ce86a50dbd))) (q (q (w 0x67436e805d0d39 0x99c15c82bd05aa 0x39c234ecd7b0df2 0x24d453946dd85d6) (w 0x1ace3598df28dbf 0x23da01bc0c7006d 0x31c3624ae98922 0x25ec5698a068d8b)) (q (w 0x184a569c76700a6 0x14a57fc00903e6 0x2c2e40688651892 0x109a387c70f1b49) (w 0x101c6d443c5878a 0x209c3b28820961f 0x4ec196853a8ecb 0x54c3d187f10912)))) (q (q (q (w 0xcb621d886b0e6e 0x20aa58bc49108bd 0x81a58cc82508be 0x1e92591c84b0ae2) (w 0x24c442f4b2587fa 0x112414186fa9663 0x1bee063881c8507 0x2cee57c865f10bd)) (q (w 0x206256fcadf0a89 0x44c39442398472 0x230c1ee84bc9683 0x250c058871a9687) (w 0x20f641e8772968f 0x211452c83dd13d9 0x213c549895f022a 0x210c417868d10a2))) (q (q (w 0x124436243dd8d2a 0x9bc6fe86f08d8b 0x1bc6148808b04df 0xeb44f982150319) (w 0x20ca10ac547000e 0x361c3a48695107a 0x328241ec68d107e 0x1a3441e88510442)) (q (w 0x2964650483d9086 0x21ac3a183eb071e 0x210c522868d10a2 0x210409c8a2f0842) (w 0xc8a1eec3dd107a 0x35a40db483d94be 0x206252fc42104a2 0x1a825a5c067168e)))))) (q (q (q (q (q (w 0x16c5694b4d9bde 0xf642a78b471032 0x1d0c41e4b47822a 0xd725a8c11510d6) (w 0x289c1b78011091a 0x12fc1de80670fe2 0x6d421d886b0e86 0x2d2c37d435d827e)) (q (w 0x2914421884111f2 0x1b1440e4b4b905e 0x20bc4218845168e 0x15445846c59696) (w 0x22c641780eb16a2 0x2d4640e80c711f1 0x210c5a586c51162 0xd7407546c5905e))) (q (q (w 0x210c3628a450a9e 0x1244513435d909e 0xc1c42846c5908a 0x207406386c50d1e) (w 0x2914417884f06ba 0x1dbc01d435d9086 0x214201dc845043a 0xd1c34788491b5a)) (q (w 0x1a643ac85430076 0x18402d80bf1bfa 0x58454988f90eda 0x20bc421835d0a9e) (w 0x20bc5a883dd1096 0x38440bc403b9086 0x1c6c66680431d7a 0x5e60d6823b1842)))) (q (q (q (w 0x29b459e827d03a5 0xe8211dc3890a8e 0x121213ec415008a 0x134409f805d15ae) (w 0xff424883bf0a56 0x1d0c2538d870e92 0x38ea1dfc86b0e6e 0x1a3c3ad88510a86)) (q (w 0x2124031805d0d4e 0x129c1df8845068e 0x2a4c39b87430eda 0xd742a7884110d6) (w 0x213c1ee884b1086 0x28c04343bf8076 0x85400485b3019a 0x9f41c4823b034e))) (q (q (w 0x2bc0a9849b09f6 0xd1c64389e90a8e 0x2b6447e88d6810f 0x21142488087103a) (w 0x4e41a38547190e 0xec42783dd06ba 0x10f41374087877e 0x342409f82910906)) (q (w 0x1cdc15881611db2 0x133c097426f90d6 0x238c1da852b0152 0xfb41f7885d07e2) (w 0x1244137881d15b2 0x54c4f48c87108a 0x1d244248843015e 0x1f6a097c1391b0e))))) (q (q (q (q (w 0x15424b87c50096 0x2bc0a9816104de 0x1bc542426f8272 0x1c63e2868f00e2) (w 0x12c1a785370fb5 0x9bc40e807111b2 0x21244358737025e 0x213c42583bf010e)) (q (w 0x2bc4218a45105e 0xf741ae803b02a6 0x1394297403b8272 0x3004503807187e6) (w 0x361c4a180630e92 0x35f427b40878fa6 0x58437d87d2825f 0x211442784911d52))) (q (q (w 0x317c10e426f9082 0x3544137427d908a 0x83c39f426f8076 0x83e2a384ef15e6) (w 0x274401081871ad5 0xe940d882db167a 0x151c50d8b930012 0x151c32a40218936)) (q (w 0x24bc4918b8e830f 0xefe1d48dd506bb 0x13cc486807d1741 0x148425784cf09ea) (w 0x105657389a487bb 0x1e2c1ee868f10a2 0x9bc70987b50f4e 0x2074133884f0076)))) (q (q (q (w 0x126e75480eb105e 0x2acc4a6864b0011 0x10c422487f11c6a 0x1a54063868f0e7e) (w 0x151c521881d030e 0x4e401d826f0936 0x9be01d826f077e 0x69224dc35f1dd1)) (q (w 0x2d946ea41a5804a 0x8ea279c3a90936 0x151c01081b114ca 0x37ac6a580f88363) (w 0x10ac0e98009004a 0x14ec21484250152 0x3e627a8b2b121e 0x3aa010c68f0041))) (q (q (w 0x1a720e9c139191e 0x1d546428359087e 0x3aa4075881d018e 0x153c420886b0e6e) (w 0x213c4228491105e 0x48401d84f30853 0x10ae09c826f190e 0x173c39b8cd30ec5)) (q (w 0x13043bb887f10d6 0x13fc27e873f0862 0x10fe427849109f2 0x38646838b890319) (w 0x38a447a44c184aa 0x21ac39b84c1103a 0x213c2488153058e 0x1f5c5958009004a)))))))) (q (q (q (q (q (q (q (w 0x10ac0908845087e 0x9bc4f48c870076 0x1f9c64242c78272 0x6c440e88f50862) (w 0x2cac3eb8009058e 0x4840a9803b087e 0x2114248813913d2 0x6c6215884f04de)) (q (w 0x14ec30587d90859 0x214407c890f0c4a 0xdc3478611031e 0x74c40e80c704ce) (w 0x54c3da86ab0f16 0x13d434a884f105e 0x9bc27881390242 0x13d46ea81b10076))) (q (q (w 0x9bc0d881390242 0x2f345aa40f98076 0x1fc41a78ab30ec6 0x8437d88f50862) (w 0x151c34a8b2b02a6 0x6c427a80f90fae 0xec09c826f0242 0x3e43eb800917e2)) (q (w 0x4840d884f51656 0x8601d813904de 0x223a07cc0c7010d 0x197a0d8c65f1676) (w 0x126466241d3899e 0x9be0388a750e2a 0x13b2163cdbf0bed 0xfb2215c91508a6)))) (q (q (q (w 0x38242228413186e 0xd3c573847e885b 0x1cdc1f881d307da 0x21ac6d584910e92) (w 0x213c01d84291b0e 0xc4468441d3908a 0xd7c24284810276 0x21ac39b83ed069e)) (q (w 0x206209dc15301d6 0x99c4288a5f07a2 0x28c09d881d085a 0x124421089850012) (w 0x54c4f48e4f190e 0x10a45c2813903a6 0x2124427882f0076 0x109a0e9c8450042))) (q (q (w 0x121423f80c500b6 0x101c20183ed069e 0x2114248821d07e2 0x3ac4358737109e) (w 0x2d942228d5281d7 0x4ec20d88e311ae 0x3ac4f48e4f0146 0x15345c281390156)) (q (w 0x213c2488a530f8a 0x21244258d870e92 0x30ec01b40eb908a 0x1be4075881d15b2) (w 0x21140e98d7b0922 0x1534214882f109e 0x22075c0210076 0x12444e1413b8506))))) (q (q (q (q (w 0x2f3c3ce41d3818e 0x112450d853d0507 0x78c5218b850156 0x20bc01d80eb02c2) (w 0x250a20dc0211092 0x2f435344278c52 0x1f4a061c4270186 0x210440e8491018e)) (q (w 0x133c1ef852a8853 0x10b63aa8d870e92 0x26343eb80851d1d 0x20746438841085a) (w 0x4e420d84290922 0x213c422803b01d6 0x212c6a687ae810b 0x12446428431010a))) (q (q (w 0xec420886b0e6e 0x106c40e8845109e 0x74e0e9884e810b 0x106c40e8429908a) (w 0x14f43ce442d8076 0x20641c78c5b03c6 0x108452f83e7130a 0x10fe0a988490d1a)) (q (w 0x3214218833b0075 0x2114248886b0e6e 0x106c216881d109e 0x2984336433b8272) (w 0x81c1e786511506 0x212c19d88510b6e 0x1e416a82d3087e 0x1e9c39b8c850862)))) (q (q (q (w 0x21ac56c87550efe 0x212441780eb1b0e 0x321c72780850042 0x213c42284910272) (w 0x106c40e842d018e 0x212075c695010b 0x109464142078d1e 0x16dc5ae85a28677)) (q (w 0x212442883dd03c6 0x1e9c3b6882f109e 0x212c40c8d871526 0x21410380eb0d66) (w 0x106e010854d0076 0x21440f183411435 0x21240b080ab1096 0x840758207105e))) (q (q (w 0xec20d8a43170a 0x17b402b82468683 0x371c36883f50dda 0xc6422b875305aa) (w 0x16dc59c89a5062a 0x1a3c42885fb04ba 0x213c417808504ce 0x1dfc40e88411092)) (q (w 0x1e2c3558d870f4e 0x212c1a080210f6a 0x40c388424781d6 0xb0220dc82f0fe6) (w 0x109c3ad84c90a86 0x214420d84f5018e 0x3ac42582470d1e 0x21ac54986af0eda)))))) (q (q (q (q (q (w 0x20bc4248841103a 0x214010803b0a9e 0x31c37e40eb8682 0x81c42883d11032) (w 0xec0758b8504ce 0x20740108849105e 0x14f455b42078682 0x1f5c1c780090e76)) (q (w 0x1abc20d837b09ea 0x365443588191376 0x214434a884b04ba 0x212440e82070d1e) (w 0xec0758b85105e 0x3ae1a080850042 0x1e02103cdc51031 0x1b6c01b42478912))) (q (q (w 0x1ed448486ab05aa 0x99c12e83150632 0x2124428884b0bf6 0x1a3c34a882f109e) (w 0x31c04280210a9e 0xb021e8c341103a 0x10c45e684c30a7a 0x12243aa8c85069e)) (q (w 0x26342c188408583 0x2e1451b80088837 0x1cdc160853b0836 0x365443588191376) (w 0x2124428884b04ba 0x1f5c34a868f105e 0x20741e880af09ea 0x2141a080eb02a6)))) (q (q (q (w 0xee09c803b0042 0x3072042c43103fd 0x6d407880bf077a 0x12642e440eb801a) (w 0xff44c58af914ea 0xe3c5088c9081e3 0x8941e383ef005e 0x169440c41ff87b2)) (q (w 0x21546ce83df07c2 0x2fa2160cd870efe 0x171a128c81904a2 0x329c47b8499093a) (w 0xd066c387a709aa 0x16821dec0d30ae5 0x36da0efc1df0b7e 0x2d3436743d194de))) (q (q (w 0xe417c82031286 0x1d7c6ab859f0f6e 0x291220dc2950f6a 0x2d4059442d8992) (w 0xbe41018943030a 0x167c3db841b0072 0xa543da875f1aae 0x2ce1f8821c8073)) (q (w 0x213c275834f07da 0x2d642087b50ebe 0x1b02101cd511489 0x7644218a4512e6) (w 0x16ac2d6838f0752 0xa564358743105e 0xfb41a78e2b12e9 0x16d468285e907e2))))) (q (q (q (q (w 0x3c442080b5052a 0x212c2b8854b108a 0x1dfc3a48847109e 0x84c3da875f1b0e) (w 0x2d64f885990076 0x13fc70480850859 0x20bc52281030fe6 0x2a4c3b687b50f16)) (q (w 0x324424e8a52810b 0x78c0f3869906ca 0x1d241d88a110e5e 0x2e5443587431b0e) (w 0x21244178b3707b2 0x282c2ac8015069e 0x1ed43af88470ae2 0x79e5ca83b0802b))) (q (q (w 0x2e140f381e31475 0x20bc00a8843166e 0x15640c784eb069e 0x1d7c423884b0ae2) (w 0x33a450588490f6a 0x213c4288213016a 0x2a1c26340158076 0x2524305843105ee)) (q (w 0x2d63da878b0c4a 0x19bc26782f70829 0x20720f3c625136e 0x1a9c061800b03d6) (w 0x16d414a884104de 0x44408680b503ce 0x54427882f0a96 0x1e2c6c387a70e92)))) (q (q (q (w 0x331205ac03b0f6a 0x35442488841163a 0x1d243128949011a 0x1e4a17cc00d1b0e) (w 0x241427284e10632 0x189441789b70cde 0x10566c387a70f32 0x9bc02e826b0d4d)) (q (w 0xa540ec88410d82 0xbe420a85b50b5a 0x210c05a8943001a 0x211c417854b0682) (w 0x1d2442780150c4a 0x17842cc803b1b0e 0x1e642b240b59942 0xec423884b1b0e))) (q (q (w 0x9ae42780150c4a 0x98448587750d9d 0xb644d287db04ce 0x131c2e085c30862) (w 0x40c1ee87f303ce 0x1dfc312882f148a 0x1e2c6c387a70f32 0x79e42284890f6a)) (q (w 0x3d43e2805701d5 0x1fcc48580fb01fe 0x1e9c41788431512 0x35ec35887431b0e) (w 0x250c058886b108a 0x634052800881d7 0x1d340138025084a 0x5f407d80ff0a76))))))) (q (q (q (q (q (q (w 0x15c40c87c5129a 0x15e09c8841191e 0x15c57b84111719 0x3943ed80eb07ba) (w 0x21140f389430162 0x228c24482d104d6 0x166405a884b04ea 0x189433288470a96)) (q (w 0x1e9c3cc884f002a 0x23aa02bc03b1b0e 0x1244296865709c2 0x1d2442384150b7a) (w 0x1e9c3128a830f32 0x328441782611b0e 0x189402b82351092 0x29601d884f002a))) (q (q (w 0x17ec45185b70071 0x282c42480a51096 0x2a4c3cc876d00ae 0xec423882f1b0e) (w 0x213c00a86250cca 0xe661182cc802b 0xd3202bc1410831 0x308c0e540a5882e)) (q (w 0x9dc16740398072 0x2c4a01ccc230072 0x38f40c640b584ee 0x4a440c40e58e9a) (w 0x3d60638ac281d7 0x1a9a07dcba51139 0x4a603b826f0016 0xd5c40c81ab0a05)))) (q (q (q (w 0x2c43da875f00ce 0xe3c39341ab9286 0x12bc02b41e78b46 0x21ac3a18b4280af) (w 0x2af438b42619082 0x20ba135c4d50a26 0x84c65088430442 0x213c00a8b168427)) (q (w 0xec109884b108e 0x126435a4277908a 0x23dc52c8af9093a 0x21144bd827709aa) (w 0x212c2cc8a45109e 0x1d0c6c387491086 0x1bea13bc21310d6 0x211c42081ab8356))) (q (q (w 0x20bc42188f9148a 0x5401d82770d1e 0x12fc23c897e84ef 0x1a6c472838f05a2) (w 0x2ac05c80050fb6 0x291442188471b02 0x9dc37d886b0e86 0x54109884b11f2)) (q (w 0x210c01d884f105e 0x210c11088508173 0x1a3458b884a8427 0x5410982218cca) (w 0xec4178847109e 0x1e941fa810884ef 0x17404684570d4e 0x2914420832b0a2e))))) (q (q (q (q (w 0x210c47c800d1092 0x364358743105e 0x5ec02588d10fb5 0x1fcc68280730f8a) (w 0x214408585b711ba 0x1a5442585710d1e 0x1ac413b8845001a 0x1dfc3d386af0e86)) (q (w 0x21246c3886b1af6 0x20bc4218a450172 0x3601d8847109e 0x9bc09480c31039) (w 0x434346807390a2 0x361c3a4882f0222 0x30c1378850811b 0x17401c881d0d1a))) (q (q (w 0x250c03380b11032 0x20bc6c38749011a 0x211400a803b109e 0x124452640399082) (w 0x213c417803918be 0xe60068d51108a 0x1a3c02b81ab1285 0xec42380151082)) (q (w 0x346a88039001a 0x10c42488be68073 0x4343f980731c12 0x211c41781030222) (w 0x21ac39b8d870e92 0x2144568826e80e7 0x250c031805d0442 0x34423884f00e6)))) (q (q (q (w 0xec6c38749002a 0x207450d80aa80e7 0x12444e180c7011b 0x213c0398841170a) (w 0xec2a48015001a 0x13d43f940738072 0xfd205cc103098e 0x25bc58482ef091a)) (q (w 0x1a9c347884b10a2 0x2fc062805d0d2a 0x12bc42388410832 0x1cdc6c387990efe) (w 0x242c052410990d6 0x1d0426487db073e 0x1fcc218844309ea 0x29642281030172))) (q (q (w 0x2e1405287110119 0x1cdc03988450212 0x1524424886b0d5e 0x20bc427800d0072) (w 0x1ae2006c03b002a 0xd5c2538637018a 0x1d0c39b87250bae 0x1254394401590d6)) (q (w 0x4fc031805d1372 0x12545a74039897e 0xe42588be70fe2 0x1cdc25384dd09b2) (w 0x1ce1ab886b0e86 0x10cc1c887851545 0x361c3cc88c1097a 0x1e443ac886b0e86)))))) (q (q (q (q (q (w 0x12c45f3408d8e1a 0x23458f80390f0a 0x1d0c39b87250eb2 0xe2046c35710d6) (w 0xd5c28b8395163e 0xd0c1e085c88073 0x2e62dc8dcc814b 0x11dc394800f12e9)) (q (w 0x4fc4dc4109892a 0xe404685448253 0xe643587430e4a 0x2d641cb81090251) (w 0x1d7c2b88d870efe 0x1d0c25e88c10f6a 0x694004408d90d6 0x24c3538c308213))) (q (q (w 0x1cdc031848700ba 0x108c14d84c282f7 0x121424384890862 0x54c1ab813f09ea) (w 0x4fe43587370e4a 0x7aa0d2c4910251 0x88642281ab89f6 0x394a13bc6711365)) (q (w 0x134c4288bbf0ae2 0xd54219827709aa 0x1b7c3aa8c85069e 0x2104110881d018e) (w 0x1e6439b8743034a 0x29146c3886b0f6a 0x124401d88471086 0x696006884f108a)))) (q (q (q (w 0x21142488129108d 0xec094c841109e 0x276c40c4277801a 0x20bc01b818f0332) (w 0x88440e8b85108e 0x212214dc34f0076 0x2efc45e86e50172 0x9d4428845909fe)) (q (w 0x2eec4258b230ae2 0xd5464284310536 0x1e6439b86ab069e 0x1ed43aa87490efe) (w 0x211c0908d8710d6 0x21142488139190e 0x88440e81a5109e 0x2e601d800d04ee))) (q (q (w 0x15c401c80730119 0x1a543af884b09d6 0x210c52280150f6a 0x210405c8847109e) (w 0xe601d800d166e 0x210401c813f108d 0x4e400681210076 0x2bec14a40398172)) (q (w 0xfac0ea83f11416 0x1a3c4b7884b10a2 0x152c191838f0d2a 0xe405c8847109e) (w 0x361c3bf8a451086 0x1ce01d886b0e86 0x10c4275853d0cd1 0x14cc28088c111f6))))) (q (q (q (q (w 0x1ed43af884f099e 0xfc40378bdc811b 0x105c55f84a30a76 0x56c3e2868f011a) (w 0xe409c812102a6 0x1cc34a8d870efe 0x3442180b9148a 0x11b4334406f8076)) (q (w 0x133c275853b0a7a 0x12fc25e843111f6 0x1a3c20f83eb071e 0x1d0c01c815300de) (w 0x1a543da875f10d6 0x2e4522884f00e6 0x1be01d800d1086 0x2c242db80750bd5))) (q (q (w 0x1d63e2868f10a2 0xdac2198393081d 0x133c60388c1097a 0x23643587430a42) (w 0x11b413a86230f11 0x2c24046853b0912 0x1ac347841f10a2 0x1bc2a4884900ea)) (q (w 0x1cc34a884b0ae2 0x210c5228d870efe 0x34090884f02a6 0x2e401d88470272) (w 0x378a037c03907b2 0x282c424823505ea 0x152c5cc85fb0c4a 0x1ce428884b109e)))) (q (q (q (w 0x2364ea8a410fb5 0x24055807507aa 0x1cc6a887d71092 0x1a3c4b78d950d5a) (w 0x13d45c286951096 0x54c05c803900de 0x34090884f105e 0x3601d88470272)) (q (w 0x2ef45e940398d22 0x329c41f406f9186 0x22646aa40739062 0xb9c4fe4075999a) (w 0x4860dd86a48173 0x4fe29887731c65 0x6320d2c05d0185 0x48415e41a98352))) (q (q (w 0x48613382b9021a 0x9d656c88f31b51 0x2eac15442778922 0x10c40094295831e) (w 0xa6e25683888027 0x3fa154c70b0a81 0x7400c8e7d0eba 0xc0200cc56d18b6)) (q (w 0x26470e42d989be 0x126c4e68a2b0f82 0x54c5b2835f0706 0x3fa04cc6d50752) (w 0x96c1688ce717da 0xa40c782bd0576 0xe94456834d167a 0xd32177c547075e))))))))) (q (q (q (q (q (q (q (q (w 0xbe62a38187165a 0x3062180c4310995 0xa62195c3ef183e 0x132426788c30806) (w 0x361c3d385a3071e 0xd0e2db8a930eda 0x36dc57c893900d1 0x1a634f86a70d6e)) (q (w 0x230a1aac38f12c5 0x2c62052c403014a 0x127458743839282 0xbc603182f08713) (w 0x3b6468486f11285 0x24e41b884e28723 0x1a9c35d8a151a9e 0x3084134818f1922))) (q (q (w 0x1d242578b850dfa 0x8943da875f1b0e 0x20dc54b8d61006a 0x79201ac3d9106a) (w 0xaf4030826904be 0x260a1b8c7b50d56 0x10c43118c850a4a 0xaf413882ba872f)) (q (w 0x9c6018819900c2 0x2966c3877f0149 0x1b2437c8271028d 0x3243bc8e7e84e3) (w 0x103e3fd85a287eb 0x1a02202cdf90809 0x12d43a785a30c46 0x2a4c3b684cf0966)))) (q (q (q (w 0x105631283408823 0x1d1220bc43b0ead 0x106e1838e7f1d16 0x335418c806d0419) (w 0x133c3eb8b0480db 0x91406d420d87e2 0x2be41ab8c78848b 0x10b6247848b07fa)) (q (w 0x10fe00383af1559 0x224218dc4910635 0x28e4248813f1316 0x5d209fc1b117a6) (w 0x19220bac2670c4a 0x2c1c1898317020e 0x251a0d8c2671396 0xe2422f8499014a))) (q (q (w 0xc4e37c88be814b 0x181c3f843178e72 0x17c4f38adf0192 0x16640cc83571c62) (w 0x1ed43af8d7b0df2 0x117e33b814e88a7 0x11b642f8bd30cbd 0x1e7223cc58f0699)) (q (w 0xf6c1ab87590a86 0x124432f872b1b66 0x21ac48d8a751b56 0x120647b872a87b7) (w 0x2ffa097c12f1ba9 0x366a246c5b709d2 0x2d1443744998816 0x10c4141449d8fd6))))) (q (q (q (q (w 0xa0e3da878b0c1e 0x128e06f8c530fb9 0x189463385530cb1 0x125c28844a784ce) (w 0x12c62b8894a895b 0x20620cfc19f1031 0x7d440c41ed83da 0x6be0d7881883eb)) (q (w 0x20620d0c1a11031 0x93c40c44b39192 0x7ee11281fa849f 0x20620fec22503f9) (w 0x6b440c41f383e6 0x68e0d18818835b 0x2062126c24d1031 0x16bc40c42318462))) (q (q (w 0x130e4df88188983 0x2062265ca0f1031 0x8944b644e39382 0x13c61128b6689db) (w 0x2e4a279cbef1031 0x22a440c44f7844a 0x140e1128b3e8a03 0x2062288c22518b5)) (q (w 0x30a440c451399ea 0x14b667f88188a2f 0x2062298cc991031 0x370440c453399c6) (w 0x15061128d6a8a77 0x20622a9c9e31031 0x265c40c45659c7a 0x163e76b88188b07)))) (q (q (q (w 0x20622c3c2250b0d 0x267c40c459f9dc6 0x16be2fa88188b4b 0x29da10fc21f1031) (w 0x89444b45b3844a 0x171e51188188b7b 0x20622e4ca331031 0x8944a845cf9a2a)) (q (w 0x17de1128a4e8beb 0x3972303ccf31031 0x8945284629844a 0x118611284608c93) (w 0x2062325cc111031 0x22dc40c41438286 0x4d609a88188ca3 0x2062023c0471031))) (q (q (w 0x119c40c46599986 0xcc6198881888cf 0x20621e4c2250791 0x19d440c466d99ca) (w 0x19c66aa88188cdf 0x206233acc8d1031 0x1d4440c42338466 0x1a766bb88188d03)) (q (w 0x206234fccfd1031 0x27bc40c46a59bce 0x1ace39a88188d5b 0x2062238c4711031) (w 0x8941d046b591aa 0x119623288188743 0x206229ac5351031 0x2ac440c46138c26)))))) (q (q (q (q (q (w 0x1ae64a988188d6f 0x206235dc93f1031 0x14440c46c1956e 0x6de0db881880a3) (w 0x2062362c93d1031 0xa7c40c459d8b3a 0x11062208818853f 0x206229cc5391031)) (q (w 0xd9c40c46338c66 0xafe15f881886cf 0x20622eec5dd1031 0x72c40c46cf9176) (w 0x1b4637e88188397 0x2062124c2491031 0x2bfc40c41f783ee 0xd601a88188db7))) (q (q (w 0x2062072c0e51031 0x7fc40c40b98172 0xcae195881883ff 0x2062376ca5f1031) (w 0x5e440c407580ea 0x66112801882f3 0x8963658c950db1 0x48e09381230e01)) (q (w 0x29740ed831905f9 0x1be4358878b05a6 0x99c6bd87b511b6 0xa561a78294824f) (w 0x375236cc00d1009 0x152c1d485ab0cf6 0xfb40cc86888cf7 0x17ac1f8823f0472)))) (q (q (q (w 0x15c42d685b50bd2 0x5ac05886108b5b 0x3642dac14d02a2 0x1d7c2d681d9026e) (w 0x99c70987b50efe 0xac441788471096 0x213c33d854b0db2 0x2b243848ac2826f)) (q (w 0x1cdc45982d30412 0x64c1c6877f0e4a 0x2104709886b0ae2 0x211c422884b18be) (w 0x1a344278137105e 0x5340a98b16826f 0x1d7c6fc4209908e 0x2962b887b5014a))) (q (q (w 0x213c42282091095 0x4de36c81370cca 0x4da104c4951331 0x335c42141378d1a) (w 0x125624889a6871b 0x1d2424880fb134d 0x16b609b88451b0e 0x2754308c9c7131d)) (q (w 0x211c50984a70fe6 0x1be46c38799108a 0x21443da878b1af6 0xac42ce882f026e) (w 0x124424044a78db2 0x21142538481966e 0x16b4420813710a2 0xaec0458b20894f))))) (q (q (q (q (w 0x6646bd86f9056e 0x994353408b80be 0x76c18c82fd00ca 0x129c02f808b1b8e) (w 0x35ec3a486b104de 0x21442d688411b0e 0x4dc4178847108a 0x19654586d880bf)) (q (w 0x2202fc84f00be 0x63c4fb408b90ee 0x276424b87da826f 0x27644ea426592fe) (w 0x1b6402f884704ca 0x17c34a884b0562 0x80c388405f909e 0x996345805e8407))) (q (q (w 0x2102101c2031009 0x9be417884708a6 0x80a253c18f0d7d 0xd4a101cd7b0d92) (w 0x17465384e10186 0x210462f807115f2 0x212c42888050406 0x9942cc8847108a)) (q (w 0x21ac3928d870e92 0x5b43e240c3905e 0x2a246e9816d8fe6 0x212c428814d1086) (w 0x9945cc8353908a 0x1e9c3a480c30a96 0x1d0c6bd86b11b0e 0x10b22cec82f10d6)))) (q (q (q (w 0x210462f898b194e 0x211c422884b10a2 0x21ac3928d870e92 0x9942cc859d0b5b) (w 0x210c6c883068b3b 0x2bcc5b6467b90a2 0x226c063838f0fe2 0x1c94422884b100a)) (q (w 0x21041ab868990d6 0x211c417867b1732 0x54c0a6854b04ca 0x167602f86930b3a) (w 0x30e02f86930185 0x9942cc83cb0b59 0x1d2c0b645ad8186 0x2144421814d1ba6))) (q (q (w 0x99441788451096 0x361c3a480c30b3a 0x167413740c38b5a 0x156a0b6cd510186) (w 0xfb414c834f0bc6 0x13541f884070806 0x269c4218199194e 0x1e9c423884b10a2)) (q (w 0x16b63da875f1b0e 0x214462f8ca71085 0x21140b685ad0de3 0x17c132864d0186) (w 0x30e02f86930b3a 0xcc648800b0d35 0x3034397843d071e 0x1d0c422880509aa))))))) (q (q (q (q (q (q (w 0x210c41783d910d6 0x9944288c8700d6 0x54c0a680c31aa2 0xb7c484416d8186) (w 0x123c2ae817b032a 0x1464063853d0a4a 0x317c402868916ea 0x361c3d38749108a)) (q (w 0x1d7c43587370e4a 0x27a407188510f6a 0x1934257884106ae 0x31c178417b908e) (w 0x210c0cac845100a 0x211c417884102f6 0x17c061859d04ca 0x30c0a9814d02da))) (q (q (w 0x1b1c17a8a9a82db 0x2ccc2bf82bd062a 0x135409e80c709ce 0x1e9c5498845100a) (w 0x1ac437c86e91b0e 0x27a407181991af6 0x114c4208d511086 0x1934423882f10a2)) (q (w 0x17c061859d04ca 0x3544137417b82da 0x33c2178c16d0b3a 0x1b1a229c25b151a) (w 0x32456f82971aae 0xaf417f82b70176 0x19cc31185c308a6 0x1ac46c387a70a1a)))) (q (q (q (w 0x279c26a87b50ebe 0xa5e6bd86f90332 0xe3c07383e90a55 0xbdc54d8a590d8e) (w 0x1d2415e82bb05ea 0x35ec37c86e91b0e 0x1ed43af886b0e86 0xc5418c84d50332)) (q (w 0x214442182970cd6 0x166442388451096 0x99441781530c9a 0x5b402f80c30b3a) (w 0x5b413782f102f6 0x30e02f86930b3a 0x1ff2073c1130735 0x1814421416d83c2))) (q (q (w 0x5ee40280c7108a 0x1f6c2b084930e65 0x35120f0c7f30dee 0x1a440614265804a) (w 0x3e4428405f80be 0x30e4228841100a 0x149424781bb05bd 0x1d5401b8753068a)) (q (w 0x38c4228805018e 0x1be46c387a713d2 0x98207cc2671af6 0x210c522885109aa) (w 0x1f12130c845100a 0x263c53485cd0be2 0x2214063841884df 0x435e4297902a))))) (q (q (q (q (w 0xbfc06080c90236 0x35ec35889090e02 0x46e1e588048003 0x211442184910ecd) (w 0x17c2a782f1909e 0x201217acd5107b2 0x1f6a17bc05f0042 0xe6e3f983458dee)) (q (w 0x210c4c58dcf093e 0x21144258c5f1082 0xbd413e43e9909e 0x10660588cc685eb) (w 0xaf40c784cb0115 0x1f6c0b989010832 0x99c6bd891f0df2 0x2ec3f4408b909e))) (q (q (w 0xbdc045882e8177 0x375220cc2f50117 0x2a2c17b40998132 0x18442b044198832) (w 0x210c37c843f0572 0x22d432d84d50f42 0x1a3442886250922 0x1bdc4ea42b98562)) (q (w 0xae642782b10572 0x1fcc346831b10a1 0x106442788450572 0x16d215cc2f7105e) (w 0x231c6af431b8562 0x20bc133831b02c6 0x22e04582f70572 0x211452b84910b35)))) (q (q (q (w 0x262c07d82f08573 0x2114427849104fa 0x36e42e242f79096 0x210c2188a2c8637) (w 0x1a3c4288175134a 0x1e2c42782f504ce 0x32a220cc82f0f6a 0x292c14589a5099e)) (q (w 0x10643f9868f10a2 0x99c42787b50f16 0x120a145c2f5105e 0x13fc26384310292) (w 0x3040b683f48293 0x26b2060c84314e6 0x1fcc09189b3174a 0x49a091c8450922))) (q (q (w 0x524093c8510c4a 0x211424880c10246 0x21ac39b82670b32 0x3060a987b50f16) (w 0x5d442183dd0871 0x30434788510c4a 0x20bc4278e130f4e 0x8404588050a9e)) (q (w 0x2ab2060c28b00be 0x1a3409341238752 0x22c2a785990922 0x17c427882f0182) (w 0x1a54060408b908a 0x65c15e408b8116 0x5c463a40c18192 0x53412c8151024f)))))) (q (q (q (q (q (w 0x238404f80090366 0x81c0d1818d0af6 0x151c34687310cb2 0xac402f8021100a) (w 0x4c4f541498116 0xd9439b86230dc6 0x21ac1c488a10102 0x153c1ec8d511086)) (q (w 0x1a34425827d0922 0x4e02f808b108a 0x179c6e381db045d 0x8ec5df8715031e) (w 0x134c3cc86e902d6 0xe2418d88a109a2 0x210c6d58d871af6 0x212c3328d5114ce))) (q (q (w 0x52424885470d1a 0x17c0458021100a 0x1442040c2b113aa 0x2c40678485069e) (w 0x5b472a814e82db 0x21044aa8749126e 0x124400989d50102 0x151c346884b108a)) (q (w 0x17c01088050292 0x213c417808b0562 0x102465740138d1e 0x14ec0c685390af6) (w 0x2062a3852d0a6a 0x1a5c0048621068d 0x151c2d780810e62 0x52605889c28103)))) (q (q (q (w 0x12444d3816d82a2 0xa1c30e4175908a 0x161422484f10312 0x151c0c382f90e7e) (w 0x6ce01088050102 0x17c01081751009 0x2cf20bac84f0026 0x13dc1d2834d0812)) (q (w 0x1cfc224820f1656 0x5d41a381870366 0x8440280130102 0x22c158805f0a8e) (w 0x2060e2818c8027 0x22e07f82a71322 0x844028a8b0025 0x86345801380be))) (q (q (w 0x30e01080c3105d 0x241a78b731035 0x9643e3860707c6 0x210417e807d14ae) (w 0x2e64061882f04ce 0x1a446bf85cf03b2 0x35ec358802100be 0x30e009886b0e4a)) (q (w 0x2418880490699 0xbf433b8029108a 0x29c5bb86dd0202 0x393c420826705d6) (w 0x2a2c4178c8713d2 0x35ec35880c302a6 0x16ac1c781d91732 0x150468085cf031a))))) (q (q (q (q (w 0x843488d7f0bbe 0x126478805f0026 0x1e2c13389890c1d 0x30e41780a78f6a) (w 0x30a080c53d0b52 0x16a405340c38752 0x4dc15e40a78a7a 0x2114425889b08fa)) (q (w 0x210405385b1071e 0x1be441782670c1e 0x1e2c43587251af6 0x29e29e80c30f6a) (w 0x2e141d481fb0b61 0x226c23b89548187 0x1d24422884b1082 0x183c43587251b0e))) (q (q (w 0x2a2c3da878b04ce 0x7ec2d8838f105e 0x29c0618c8f087e 0x393a053c0490a7a) (w 0x177c05340c38132 0x29e00986910042 0xe9402481010b61 0x99c4174101814e)) (q (w 0x10c43da878b0c1e 0x12429e810107a6 0x105c4184049814e 0x80a053c833107e) (w 0x1e9c3a4802106a6 0x1d0c6bd86b11b0e 0x5ec428410190d6 0x5ee378884482eb)))) (q (q (q (w 0x58a080c101105d 0x5ea0b1c1c70dee 0x135456741b38042 0x19ea0e2c805108a) (w 0x37c1a241c78042 0x210c183843b01b2 0x1cdc06cc84510a2 0x8441781c710d6)) (q (w 0x22024c049038f 0x1f6c55d898513fe 0x19ec41741db8f8a 0x2c400d41fb8042) (w 0x29c1c7814b07de 0x29e0a988310876 0x304428841b1085 0x35ec3da86f90f16))) (q (q (w 0x4040fd80a704ce 0x8402f854f0b32 0xea47008238814f 0x782080c04903da) (w 0x13540ba843b05b2 0x2114428884304ce 0x40401082b1105e 0x4046a880a68203)) (q (w 0xaa2053c0130d22 0x131c218860f091e 0x116c3c584cf09ca 0x317c4c587b51186) (w 0x2114428884b1082 0x20bc133854f0b32 0x6cc053802100be 0x29e0098691014e)))))))) (q (q (q (q (q (q (w 0x2f0c54580c30011 0x17c05383a9170a 0xb7c3708db68187 0xd641a881bb033a) (w 0x3e407180370ea6 0x211454589e9100a 0x361c3d3826710a2 0x64a080cd7b0df2)) (q (w 0x5d616f81bd0382 0x6442c08b57165d 0x242415b831508f6 0x123c24981750002) (w 0x1be43d3877f0f5e 0x2dd443587251af6 0x2c52000cd870e92 0x133c2638b3508d2))) (q (q (w 0x19342cc811f0002 0x54c02482010316 0x99c4208845095e 0x844288c8f0272) (w 0x4c05380c3105e 0x281a000c05f0a9e 0x26b408386a70b82 0x1fcc2e882ff0ce6)) (q (w 0x304000807d0b9a 0x1be43588b750202 0x361c6bd87490f4e 0x212c4208c5f04ce) (w 0xac4417884510a2 0x84009864d0a9e 0x1a44061805f014e 0x4c34981c70026)))) (q (q (q (w 0x214413588428003 0x13041a64021908a 0xcc400486830c76 0x2f445cc85530d82) (w 0x21c42040498a8e 0x80c417884510a2 0x4c3458805018e 0x102c24981da810f)) (q (w 0x329c4d387f307e2 0x214442588430e96 0x211441785471732 0x402f80130d16) (w 0x124c1a240a7810e 0x21044c0898b0fe6 0x30e42288511096 0x30a080c44919cd))) (q (q (w 0x29c04380130d16 0xd32043c0130d26 0x29e00386830742 0x62c1a585df0a81) (w 0x23d44c98287089a 0x2e645e88049014e 0x2e2a024c5470d16 0x151c345818705de)) (q (w 0x31c4f48c8702a6 0x1246bd86f9100a 0x21c158805f0002 0x123c3d840c38026) (w 0x30340318a590f5e 0x30c4218a4509aa 0x2114425886b0e86 0x21043458851105e))))) (q (q (q (q (w 0x201415880130092 0x54c0a6800100be 0x1a440098693010e 0xd438840018026) (w 0x20e44198803018e 0x4e0008d7b0d92 0x1a8201ac68b0db1 0x1d4c6ef862b0376)) (q (w 0x2bc40ef8711006e 0x214408d88491416 0x35ec37c86c90562 0x1261338a930eda) (w 0xd402480c90da1 0x45c2801304ce 0x6941e88af88027 0x210440288490b6e))) (q (q (w 0x211c42288511096 0xd46c3877f0e92 0x4e0008013105e 0x1cc024cabd0e75) (w 0x20e4419868b107e 0x2a4c3b68d61106e 0x17e00986d90002 0x43da878b0585)) (q (w 0x17e02f801304ce 0x4c02f803504c1 0xdc53c87528027 0x20141338d7b0df2) (w 0x1db431281df0c56 0x1e2c29f860b1526 0x214202fc2670f6a 0x27a4071805f006a)))) (q (q (q (w 0x4c4248847105e 0x7c1b440138002 0x17e3528bdb02a2 0x1ce00082b10796) (w 0x282c4618c9b0c1d 0x1ed43c5884518be 0x2164078887c810f 0x1d2443988871112)) (q (w 0x21a061cd870efe 0x4c417826700e6 0x1a2c1f440878002 0x20bc0098073010e) (w 0x183c1c7830080e7 0x2124505873b15f2 0x2114428884b1082 0x1ed43c58d870e92))) (q (q (w 0x17a064ca930eda 0x21c00980010562 0x2a2c039808702f6 0x1ce34780138026) (w 0x1cc4288a0515e1 0x20bc00980010562 0x210c14e88488027 0x211c428884b1082)) (q (w 0x35d42f28d1080e7 0x212c4248a0b15ea 0x1ba441782b1108e 0x1db43da875f1af6) (w 0x4e00980011526 0x153c1ec811b05e1 0x4c01d868f04fa 0x4440078120810f)))))) (q (q (q (q (q (w 0x3e01b80c70e22 0x2012043c68b010d 0x1a2c01d80f19516 0x2012043c013010e) (w 0x1b24009854f001e 0x3e4178d7b0df2 0x1fcc62f86f71539 0x211406c848d0236)) (q (w 0x4e4428884b1092 0x361c3d38749010e 0x3c000886b0e6e 0xd1403e40d9905e) (w 0x442785fb123e 0x99c0078693010e 0x3e2007c0d9105e 0xdc326818f1972))) (q (q (w 0x1be42a68805001a 0x4c42880011af6 0xde007882f010e 0x1a4c009803b1009) (w 0x3e0078a8b006e 0x201412e8d830019 0x3c417884b1092 0x10ac17840378002)) (q (w 0x166c3b383c1024a 0xf6424885c51b52 0xe246c387490a9e 0xee4258845109e) (w 0x21040d882b90fe5 0x4c4278d970076 0x35ec37c8d870e92 0x21244e58b07006e)))) (q (q (q (w 0x3c41782670002 0x4e34786650d16 0x212c3e2840b01f9 0x2114043ca570077) (w 0x343401b8d870efe 0x21441338d7b0d62 0x441788490026 0x131442140d9801e)) (q (w 0x269426784b50862 0x280c07cc38f1672 0x2c1c2db85a301b2 0x212c424885103c6) (w 0x1ed43c58d870f4e 0x40078a930eda 0x4e009882f04ce 0x4c423480a3089d))) (q (q (w 0x251a06cc4ff1c12 0x1b9434c862706da 0x45c63087a31366 0x36442181190822) (w 0x1d24248891f0fb6 0x1e2c43587371b0e 0x51467482670f6a 0x86c06083110fe6)) (q (w 0x99c0f18b071396 0x1be4417884b1092 0x54c000800f1af6 0x1b340b340138026) (w 0x1dfc04340c18abe 0x3e44278a0d1b0e 0x2c1c2db8d0d0b46 0xdc428826703c6))))) (q (q (w 0x1e9c417884b1092 0x1e2c6bd86b11b0e 0x3c549876d0f6a 0x18c2007c0130002) (w 0x4e4c188a108ba 0x1f6a01bc14d1009 0xc6c1a786f70abe 0x9f41f8811b07da)) (w 0x213c43587371b56 0x21e36c800d108a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15772106807),(6,16644522015),(7,131953878523959),(9,61811637402339112532626403767691411488),(10,4464630036425815482399),(11,14161666199),(12,338959623495970136505510162163166673575983),(13,13355335702),(16,623989487689442771480913109014),(21,896308694488260742),(22,53198934889711963091337350),(26,16980066462),(27,1310750),(28,16174759967),(29,111230030490288337657274415),(32,1121499123834839191),(34,936862535705043083),(35,1062978719843835950),(36,109415424190182539075010641),(37,8301967166263631487121),(38,8634058125027579314222),(39,8523238029752802369582),(40,132503701921838),(41,284757040223115857019598528534),(43,66192894945463947569127451),(44,1135020365459718191),(47,70730646931628243549413422),(50,16644522017),(52,58488567395540522852730430733863174150),(54,174853943860758045621876286740250413507149857870457325592967987217),(55,623987673857707785885539631135),(56,12987070831176561827872),(57,896344759624742164816830513267),(58,824257697587224622),(59,1035928528602734689),(60,63473070155292609173970966),(61,103371422700243763445039126),(62,138550948626493),(63,8264934065427111280673),(64,101716906573991),(65,9150666050926625734753),(66,76471420797393502849982491),(67,74962256262170964220297248),(69,614083548195174838264646516872),(70,9150404799263123841127),(74,129208119910446),(75,66497856896849516015362163),(76,4766938252864218899970120836341793),(82,2515318406800869495211766445293600),(83,5050901891439676725387322205290543),(85,113811735593098),(86,544757697290793402271456706700),(87,86871888511009),(89,136354475941920),(90,824258247879999602),(92,9187316318854703898670),(93,1116976278525108247),(96,8215222669784831639347868056387600),(97,5030631863655118206320157563633696),(100,41875550224955186282685226167164092448),(107,136349642965014),(108,76472638611294281496993907),(109,309519165923789312967666040849),(111,1540284404378034201),(114,1058446529826791470),(115,2150160748464657939917601346150427),(116,102816619053134),(117,1053944579668107310),(118,72543814246047864993816657),(119,76171477202666982470475864),(120,270366),(121,1058448728984215667),(122,103367622153040725384028191),(125,106394143082204136831983648),(126,111230030490288337657135151),(128,1017933924255555698),(132,527426233476203905599208038538),(133,940939013525403961419945697309),(141,120410415153182),(142,282277532887434866873424109578),(145,1058466322848039027),(147,6715340009791592472715),(148,9150621011633359822879),(151,139103993290959),(153,8265132240304597991457),(154,102816417931310),(155,11408883751),(157,66195440839381188409868402),(159,7140032177227444083076548151484448),(161,9298010291896887509038),(162,2072696),(163,1288047087694594070),(164,986371338032316448),(170,86871888822305),(171,86871888756769),(172,55616380669045303061651592),(173,86871620321313),(174,436899194788372505),(176,15503646766),(177,123155973799969),(178,436897547668365329),(182,986375736078827552),(187,1135043460572610649),(188,4746655831774443565964706851201070),(189,9298240000220116664352),(194,222104838832168),(202,67705675533467320702132257),(205,31131758528153741401669642),(207,100616656707630),(208,92919940833326),(209,127004935774254),(210,15089792469104259760159),(212,1040430481513177223),(213,1117019165318111329),(214,127005875298350),(215,127004801294382),(218,63228093358106),(219,5111763977948954719381431925219374),(225,127006882013353),(226,67707889516591771647107163),(229,101716906524718),(231,9298140883638408863804),(232,527426234951974958342899630214),(233,9150571402208336936991),(234,563016481593114715),(242,32340684347767820887670790),(243,109416088642281954316476458),(244,102815948431406),(245,1117019163707097185),(246,129204227498030),(249,102815813951534),(250,129205167022126),(251,108208159072944796153200686),(254,1053936882281431087),(255,38884340954569406796321739558629801990),(259,9150666051479267491886),(260,36573289942131804184068102),(261,940943845724080279005808124002),(262,69823546688970116442071121),(264,102816619348082),(265,9298140851198654414879),(266,581901641973924235914247233650),(268,103375628089504462335557650),(270,136354474885152),(271,72845861012834956428271662),(272,1117019166459158711),(273,8892389092256384262289),(274,10662731543242737508390),(278,851248505401106459),(279,1360113478899417126),(280,97318256042030),(281,72844680538322124657705006),(282,1053968764427460658),(283,96768433111086),(284,11812552750),(286,116562125734033),(290,309519165923789312967598931985),(291,8302025738897042055257),(292,8264938577274283081761),(293,132503030833198),(294,97318121644078),(295,132503030800430),(296,8892154881982526660654),(297,3579078226247946592285),(298,8892371075658583056529),(299,9187518983037898793074),(302,37783101309035419481268255),(305,307043890308155370335036063782),(306,616555801459361739932842467463),(311,76169927410436469800312864),(312,8782565639842110285384908540207126),(313,102816753746087),(314,7637388944061812178975),(315,7637497035400671395871),(317,102816485367922),(318,1117024664017289248),(319,932345738648887327),(320,102816619585650),(321,8080191877072380379178),(322,102816350888050),(324,819754100241612915),(326,4612231017211802509372),(330,8522940745992001486887),(331,5111736720295437402529134136451104),(332,7707625170669437038695704552898632),(333,9150643533480996839538),(335,614088081851533394453029871662),(336,65894463857648486944235635),(337,1103484175300837491),(338,1116996623853338792),(339,7969808679346279465096),(343,1062228725184004885356202434592),(345,1396182408629633049),(346,846785747436581176239911788595),(347,1396146674501828646),(349,1396146674501730326),(350,1396146124410372118),(351,8671005645374336581678),(352,492766089863988281340797067516580282818591),(355,281379258510763385941133587263205122780148179197894710),(365,1058472919313989746),(366,109412029908202684592807978),(376,74961665939299978242015264),(379,871584749913219444983852744736),(385,1414162721943142426),(393,15975425360015923732505),(395,12655011426748204441625),(397,981870488794701856),(399,563013732679770189),(401,1558308699096301594),(405,8486434630092149047342),(406,68009751716821543875256351),(407,1135011022429913265),(409,517972787932479526),(411,126447528566823),(412,13356357008817132494890),(413,8301989711203091595311),(414,11142297321521979711530),(415,9150666050929377599622),(416,309521584107537497796823965728),(417,298108125044347670227690239915037972316192),(419,1058472921126355058),(426,914293953456300074),(430,8523409193480704614602),(434,1747449987975569480),(435,842265499832041518),(436,70730646931628244690362502),(440,2332742040212813377453618920415254),(444,562999986703556637),(445,14698537162),(446,121510599196879),(447,563012083009683516),(448,69520577260728968090386566),(449,41210733378193380244164358285149257760),(450,8634062628074833395827),(451,131951059410991),(452,544997683828957216),(453,455612715245090992391564951686),(454,981899626121273376),(456,282282669899700414925699801114),(459,56829466532606527905631151221182308383),(461,10670538776),(462,13651108587333000847410),(467,120960977576075),(472,1035891143395065898),(478,6863013038273462165550),(479,1058472921126363343),(482,68457574539831355788750216222407213062),(483,1053962173465280650),(484,8634062628076712517679),(485,120410416078894),(486,111611974221965),(487,1657386792527667271),(490,8301967166263362986119),(491,102816485187731),(493,2535600816404299764167284502118432),(508,1585320400517333017),(509,729113),(514,59485265268544525803150469104295788561),(518,67707889196797708955017238),(519,13356429111490811617322),(521,132505379938511),(522,309521584070644009649404862496),(526,4612194984015260409898),(529,8302021240248908120221),(530,123709286916241),(531,15089792469102716248086),(532,9150593987276683083807),(534,58492806419150407278871016666615636000),(535,1121499123834781831),(538,1396146124410241031),(543,129207314243699),(544,1085494517681938478),(545,120410819158130),(547,752164366870962246),(548,120410684416114),(549,4612203994514123972650),(552,9150580471538992431218),(559,1040455769475244167),(560,8634112168221362970671),(561,114905475416096),(562,9298217461877927280686),(563,132506654679086),(565,1058466323519627468),(566,871585959134110393701902172192),(567,1040432681274490926),(568,102814471774254),(570,73752592536779443454320793),(572,1085495617529675945),(575,188022394601542),(576,569514682363216096517067235360),(577,188022394601494),(578,188022394503190),(579,188021991850006),(582,114852565058373787259985949),(586,1135026960985759776),(588,4612194978513742438417),(589,1040445326933696657),(590,846827157241300861127171514423),(592,1117019166458962054),(593,6937153599133337569513121891631159),(595,11811536935),(596,131953543487632),(597,75263048690874751508447377),(598,66528171450393),(600,4464621029224144486425),(601,1044962120431624238),(604,1558296054712647754),(605,1558296054712647706),(606,1558296054712582170),(607,1558295504352788506),(609,12684992558),(613,129203757473838),(621,136901614207129),(625,11409891374),(629,13208949747138566045766),(630,1053958323831988271),(633,8375664079362954682414),(637,13893034119),(640,842273195205484590),(641,9335106446426121519151),(643,139103053611165),(645,8671010155020405497970),(646,563013731606028348),(647,871585959134056323021737304096),(648,8523413684433464639535),(649,765704855117422638),(650,103372308143979643743551510),(651,71032730812578761746235438),(653,8634062628073960980595),(654,1540294299177181203),(655,3357676760020258701343),(657,8855495628299160141870),(659,65894242384129611611045921),(661,1585320401323098192),(663,1585320401323032608),(664,824256598612434990),(665,96768365748270),(666,1085494518957006894),(667,1540297597712261145),(669,1085494518957285422),(675,129208120270962),(677,15436898419),(678,15705333875),(680,132505043869767),(687,1540284403572727833),(688,12215058455),(690,100616656527406),(697,6863013036624194723886),(699,113652235457531251960594505),(700,13208413748962376736809),(702,931005871429744086342015844406),(704,36271648864101102147436584),(705,102815948218414),(707,8486344547652093501487),(710,1121520566727778418),(711,9298240006266691870766),(713,1544801199151874080),(714,76171477238698530349047922),(715,69521499696976103322411030),(717,12987588814957059964960),(719,846779546564870190),(722,132503433453614),(723,8782565626241584057686447997763590),(726,343044507361673531910620238909192190418976),(729,1035925232282550319),(734,126455045496879),(738,66526963793952),(739,846779543276372014),(740,846779545558073390),(741,750222797004499303255383293958),(742,138548934877277),(743,1121523315976249390),(745,9335110971468507898056),(746,76170591596771825752129568),(747,517970588104065103),(748,1080994218401956027),(749,1017933375104016498),(750,72846414752957380297039918),(762,1053945129088401455),(763,8633918475501684277295),(765,9298276037814301646908),(766,1058449279075934342),(767,6863017558367844589683),(768,1117016964952383602),(771,127005405274158),(774,1396214294466838550),(777,12550750254),(778,134704335839346),(779,124808731189362),(780,134155586912370),(781,134155586650226),(783,15772114990),(788,8633846428353745231919),(791,58491143595836943734540863309653745696),(793,71032730817071915744944174),(794,102815746908274),(795,12618090917005437296662),(796,136905641074802),(798,623989487689330235919275655198),(799,1135043461982617715),(800,842271545871089778),(801,1135043461982355571),(802,1058470171474722986),(803,136355885244595),(804,8634031105628099731503),(805,129205234262062),(808,1058470169796780078),(809,1017928977057505394),(810,124259512524914),(815,1585333595798208544),(819,842273747041861766),(820,9298276030116244635762),(822,127005002620974),(823,102816283713582),(824,824257699667869742),(826,1040432681274720302),(832,8670902060382340440110),(835,623996741834566266351730892914),(844,213856219643910),(845,126457730384006),(846,8671010147324763619374),(847,132503232192558),(849,34456525915544702910005266),(850,70730646931628243549503534),(851,224851335921670),(852,224853617901608),(853,3449143),(854,453139555655469755976649883694),(855,3514655),(856,3547451),(857,1035930730847363118),(858,9298240006267967332398),(859,9334894760748007702574),(860,842267148361449518),(861,69823509664851186986246167),(863,11812519982),(864,1040455772629164078),(865,8117526745474764251275),(866,96768634216494),(868,3547423),(870,3318049),(871,8523220008206661992494),(873,220455571390504),(874,1058466322848080019),(875,3187043),(876,16644522142),(877,102814136188974),(879,1896135297608646678),(882,12987016787981905887309),(883,3481903),(884,3547439),(885,1918682085339255078928),(886,5111763977948954719372634825564206),(887,17531416866987303042629638),(888,9298239996920775581728),(889,168780672630856),(890,3088695),(891,10671595673),(892,3547447),(893,12214067223),(895,37782916774041237999403034),(897,27808651527870649867649046),(898,1302551),(899,842273747646120104),(902,3285347),(903,35364179619045444489150503),(904,1288059732145463322),(905,12986944720488236261393),(906,224306009833544),(908,30830486416546749686562822),(910,100615582834826),(911,842273746773524594),(912,3246996296128092782662),(913,3481935),(914,3514703),(916,3357681261970483920902),(920,9150666051479267237934),(923,3514711),(925,13356005721448725102666),(926,4612194984015663063088),(928,1540297598517370905),(929,3514715),(930,222108463186019),(931,9150404784419448447030),(935,63779392602162),(937,1396146674501828639),(938,48383209693215),(939,563003285842837578),(943,3449191),(944,3481959),(945,1058473471284658290),(946,579421831557904821953730363423),(947,34760380886610823061553184),(949,124259109585010),(950,3416427),(952,486447589735653418),(953,12987070831177367224352),(957,8523233532200489115763),(958,8634116677870652891271),(960,8302025743848468324497),(961,1135030266030686301),(963,129205167038621),(965,3449203),(966,109416273159295822887477290),(967,1053962723153600659),(971,114363101438023),(973,1040440377856114857),(974,58830449360938),(975,424),(980,563016481593065532),(981,120410080436338),(982,76171182131349937166835826),(985,9298240006267967332491),(986,420),(987,517973337956999210),(988,138546586230899),(989,1117015867520663641),(990,1008889889079107600),(991,846782120068758964697514983430),(993,8486326530504804843567),(995,1080987069696835665),(997,134151090102386),(999,1121523314097201198),(1000,7140032177226632345236223594078240),(1002,9297861658260877738016),(1003,120960977100914),(1010,1053965468308422745),(1011,343),(1014,139102919409821),(1016,5503500310),(1018,1135033563760001095),(1019,65289410557456870878118033),(1020,9335174021861613166706),(1021,14698537035),(1023,1134992874514653275),(1035,500184299868538469886584078382),(1053,103366643671187),(1054,12766083761536674521114),(1062,4612167953620597448730),(1069,1080990368231456839),(1070,13893214406),(1077,428),(1085,9298240005718076661856),(1088,1053968764359983142),(1094,1121499123901980838),(1097,69521278336085707285266462),(1103,1121520564580032626),(1104,53332488683552),(1106,9150621011627119288416),(1107,129206509478033),(1109,563013732679901244),(1111,9298276030114096889970),(1116,128655343083563),(1119,11437526317883374034969),(1120,50583642456090),(1121,53332488618016),(1122,1139513522344140947),(1123,10671562897),(1125,842273747042107549),(1126,846779546565165170),(1127,1121496922798055538),(1129,842274297670320242),(1131,9150666051479267770566),(1132,123708951281809),(1133,563016481593032760),(1134,563012083009781840),(1135,544997684231667760),(1136,1139534962686836850),(1137,116562259992721),(1138,828762947018973298),(1139,34154073086199163196268562),(1140,1841998088198307850),(1142,5906251798),(1143,1035951069798907993),(1147,563003285842886688),(1149,13960339527),(1151,2535600811265774694456306232991770),(1153,134150553231474),(1155,13577348635934796931113),(1156,30790016974870),(1158,121504357154906),(1159,123709622419609),(1160,1017916332405334130),(1161,1139534963089514610),(1162,1040451924674601105),(1163,309521584070576447957808676896),(1164,139100771729565),(1165,3514721),(1166,37783396492986989851140125),(1168,3416379),(1170,950359589014364275),(1171,120960977592525),(1172,139102919450829),(1173,1121530463204606041),(1174,123709286916303),(1175,123709890977992),(1176,481935743771099215),(1177,1017933924859535474),(1178,3449175),(1180,12987016787981905428497),(1181,127008694198473),(1184,1117015865104736310),(1185,17594266632214),(1186,3416445),(1188,63779392733266),(1191,87971601784979),(1195,1121520564311597170),(1196,4612194984014454849553),(1197,127005875372078),(1198,111230030490288337657126959),(1199,3416411),(1200,563012083009585200),(1201,517972787932512298),(1202,2941271),(1203,1085496717980688557),(1204,26391433527334),(1205,14160543766),(1208,129205167079470),(1211,8633787858466026315806),(1212,8634112177563386011744),(1213,436899196801646618),(1214,842274297670213779),(1216,4612194978516896579613),(1217,563013732679901276),(1218,127007553347719),(1219,563003285641101341),(1221,508960090113040416),(1222,120960977641586),(1223,87421711753366),(1225,1017933374499733618),(1226,12550873269),(1229,1918659564040838266886),(1230,9298275992726473170974),(1232,100615985488010),(1233,114363102060679),(1234,13651153631026661179442),(1235,1135026959375073312),(1236,12618117945200270843926),(1237,100617461899411),(1239,12282224787),(1240,13208332681418425950255),(1241,66526963794000),(1242,129205167079563),(1244,56630755057686),(1245,3481963),(1246,129204227285038),(1249,986341650613927958),(1250,132505044328583),(1252,13355960682153647882282),(1255,87421443268753),(1257,123709756268691),(1258,136351656902713),(1259,1085494518957596873),(1260,15100797081),(1262,9664323631),(1263,1013397337399746607),(1264,13577366650333239574576),(1266,34156139364758386114945066),(1267,1396148323769171987),(1268,123155906756641),(1270,563016480385097808),(1273,8338910206652945940594),(1274,13825605679),(1275,11409866798),(1276,65288746528713412862705809),(1277,12987070844371908952093),(1280,9298167939323516395550),(1283,224306882355276),(1284,936862529195171882),(1285,128658296430691),(1286,2039904),(1288,409868250168680467),(1291,1135043461982617789),(1292,70729761325728686972256298),(1293,1017933924591100018),(1294,102816619511922),(1295,15100797073),(1296,8634062628074833469578),(1298,129207382008013),(1299,63228026224662),(1300,103366643867762),(1302,123709756686493),(1303,132501755527201),(1304,11437499269896189689875),(1306,76171182131349938307481675),(1309,1053944578527281198),(1310,100617126207534),(1311,8670983144970466771151),(1314,119859249930267),(1315,9150666051477992169518),(1316,7505387856700126030729720984199195),(1318,436897547735752736),(1321,12987016787981636984849),(1322,12618036862264231256095),(1323,10671595665),(1324,12765709902292852490266),(1325,1013413832088191132),(1329,32039412254177976394006534),(1332,87421443293329),(1333,103371201177208933120147526),(1335,13577312604388663763017),(1336,132502560841774),(1337,1540350927046377494),(1338,12987052816778052313120),(1341,842273197286113395),(1342,98967925956654),(1343,100616656593031),(1344,132503030603822),(1345,14020088509751536082989),(1349,1302561),(1351,409845160357314579),(1352,132506252337350),(1353,416),(1354,113813010128967),(1355,63229100089351),(1356,139100906021032),(1357,1360118426701742121),(1359,7464550728467797728603775821422622),(1360,123624987881501423697125399),(1361,931043344219167655751412547668),(1362,120410483581133),(1363,13208413754460270772294),(1364,1121520566325100658),(1365,116010826260627),(1366,120410080428147),(1367,1121523315976364201),(1370,1044962122311344334),(1372,8486511163791781781575),(1373,129206576603275),(1376,94904624852840169098043423),(1378,100616052662425),(1379,10551947467966671740957),(1381,98416425255046),(1382,106394770266968805148852256),(1385,2332729673507765100704551145783306),(1386,109412145684615),(1388,109407312994335),(1389,69521278336098901424799769),(1390,123151476981792),(1392,103371644061222677013790742),(1393,1058470170803527726),(1394,8634112174271025463430),(1395,14765744211),(1396,563016480385097760),(1397,108203325485551235583762470),(1398,1032479775976032704315389599826),(1399,1085496716705276043),(1404,12987016787981905813536),(1406,36271648783040158756298792),(1408,100616052662407),(1409,936862527852568607),(1413,4665494005708967104870682232209440),(1414,931039717331005828323848421448),(1416,14020088509751939129436),(1419,37481165033591828967596064),(1420,41210733274188887150868609200074178592),(1421,623994323983093688972834766890),(1425,72540161407888364140945441),(1426,4169446102449846444111),(1427,12618581872588349693977),(1428,130305953980587),(1432,74961001415156162498355282),(1433,1396146674501730335),(1435,15436726343),(1436,114852565094406983399596124),(1438,127008761258150),(1440,27506124898062205689487366),(1443,4685749180932399450771056817864735),(1444,129205234262155),(1455,103371644007166290231492690),(1458,121510733349021),(1464,1085496717980852429),(1466,1585335794821406800),(1467,136903761952921),(1470,842273746773524627),(1474,14698537099),(1475,111225787599529900205940815),(1477,9298240006267967594698),(1478,129207314809039),(1482,13893156939),(1484,9298240006267967594703),(1486,120410080870557),(1487,76473708738656327737770163),(1489,13356379571894910541922),(1491,36272091640008665385730100),(1492,100615985504401),(1495,2434178864865948489930935166894132),(1498,1058460275534569670),(1499,87421443252359),(1503,7626493056676983223126425174900808),(1504,10201342041),(1506,120960977641619),(1507,1040455772629557383),(1512,1121523315976560841),(1514,114363102470279),(1516,1540294300586934294),(1517,1053962173465280683),(1518,13577920662914648899632),(1523,1540287703315791951),(1531,103916399558813),(1538,1824007878944710662),(1539,123709890822301),(1541,12550840490),(1542,12765561280206010277919),(1546,10671562899),(1555,15100797085),(1562,1040448076048335047),(1566,15033565217),(1567,114363102445643),(1568,986402131471908998),(1569,132506184548448),(1575,1121496924475826326),(1578,1080994218401956011),(1583,131955220553809),(1585,1035927981262946350),(1588,1008919575893114927),(1589,9298240006267967332522),(1592,1657439569421631536),(1598,11585118260682304167978),(1602,1540279456575709215),(1603,123155906691105),(1607,13825720367),(1608,2877899250978227568646),(1615,10671562887),(1616,1974368),(1617,16174227545),(1618,100616522227758),(1619,563003285842821152),(1621,6936682920978861400204),(1623,1040455772562309254),(1627,139100771688618),(1632,1139539913509134509),(1639,114363102224523),(1644,1053962723422486666),(1645,8855491084563197567006),(1647,8634112154473641828406),(1648,123708951306438),(1651,124258908258418),(1653,9664323615),(1656,134154512908402),(1661,108203325485551235583762511),(1666,13577348635934797389872),(1668,481918149437284378),(1669,139100771664029),(1673,9298140884736309698590),(1682,136354475475033),(1684,927825092632322126),(1686,10604380239),(1688,842273747645841542),(1690,1053962173465305226),(1694,1135030265493815389),(1695,8117490741968861659293),(1697,1630361895557537869),(1702,14698561629),(1703,13208386729564038815782),(1704,15772377295),(1710,13356577678601401155626),(1711,123155772538913),(1714,9298276032309361516649),(1719,12282224778),(1720,100615985381510),(1721,139100771754162),(1724,1053967119656853683),(1725,432),(1728,129208052998283),(1730,828762948898177171),(1731,413),(1732,716158658924912719),(1735,100066162573335),(1738,3473467),(1739,11437526291494759424041),(1741,563003285104230429),(1743,12282224775),(1747,5111721883152100106344666978459709),(1748,53332220182560),(1749,66526963695648),(1753,1824026575072108616),(1755,1837537373954220104),(1763,1842038771873669164),(1769,106390084321065885076029457),(1770,129207382008015),(1772,106390785351392678063595552),(1777,4612194984015730008106),(1778,8634058125025498710151),(1782,123709756661965),(1787,13577366650333239771184),(1790,222654258995218),(1793,100615985537177),(1796,139102919475357),(1801,3383355),(1810,1135009922515615900),(1813,401447),(1814,14020088509750865256508),(1817,8855419053355559501905),(1820,12765628834200420605963),(1821,109412398870107956041179215),(1824,9664061471),(1827,1040455772226789511),(1831,123155906789409),(1835,981884780364947479),(1841,896344759624742151614636867626),(1854,75263491412736369298186390),(1871,83569393541151),(1875,9298240005716868702286),(1876,13824811039),(1877,12986944727088460570656),(1878,1058470170803527819),(1880,14905478146905801613352),(1884,111225787635561995961163824),(1892,1080972771884539985),(1904,2039920),(1911,132506587684998),(1912,1974392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11fc2f18457177d 0xfb41c7834f0b46 0x197c1f8840307d6 0xe242488dab04fa) (w 0x2124422884f03c6 0x1cdc332882f001e 0x361c3cc886b1236 0x40438a930eda)) (q (w 0x1a2c00680f11096 0x82078c697010f 0x86043882f018e 0xd0c03482fb0869) (w 0x9d40868031091e 0x3c01080c70e22 0x212c078864d105e 0x1d2442288511092))) (q (q (w 0x35ec37c86c91b0e 0x1c52010c001010e 0x1c40d284e106ee 0x21044c58af9170e) (w 0x2124425882f0042 0x1dfc3a4884510a2 0x8600080871b0e 0xfe44d3811b18bd)) (q (w 0x201437b87db0926 0x1e9c24687f30042 0x212c4178d870e92 0x21c42880011092) (w 0xc643754021908a 0x25841bf8575062a 0x1a6294852511ba 0x15241f68aa911c5)))) (q (q (q (w 0x10c459b8c870002 0x1a43aa8c85069e 0x20bc007813902be 0x2144424884b01e2) (w 0x844358737108a 0xdc4238001010e 0x11d2034c02102a6 0x18e427c84a50886)) (q (w 0x123c56c4071922a 0xe4c18a83ef174e 0xdfc4c18433071e 0x291426a8c0d14b2) (w 0x193400780711086 0x1fcc435874301e2 0x20bc6c387a7091a 0x21c42880011092))) (q (q (w 0x211474f80691096 0x3e60108139190e 0xdfc18a83190b01 0x2bf2083c525091e) (w 0x41c3aa852b09ca 0x1cf45c38b75037e 0x20bc07c884118be 0x212442580f10c9a)) (q (w 0x1dfc3a4884510a2 0x404380211b0e 0x54c01b80690a9e 0x1e4400940218042) (w 0x9040c286d31b66 0x27945378c7d0486 0x35ec6f1877f0d62 0x193400788471b0e))))) (q (q (q (q (w 0x21442db884501e2 0x840f1884b010e 0xde0008849105e 0x36cc421836b1739) (w 0xe3c3c8801309aa 0x168c3ac870d0fe6 0x1db42a1848d18fa 0x2a4c6f187a70d62)) (q (w 0x78c2db8d871af6 0x20bc00780370a9e 0x212442580f10c9a 0x211404388510002) (w 0xd6c06040138042 0x90c120899b030a 0x6644f289e70066 0x21ac39b8d7b0df2))) (q (q (w 0x1b9422c8ba6806f 0x157c1e78db31306 0x1b340b3849301be 0x1ac01b85430eb2) (w 0xec2468c7d0b46 0x1e9c35887370eda 0x9746f187490efe 0x361c6bd886b1526)) (q (w 0x16dc01081e30026 0x212c4248851108a 0x4043882f001e 0x2764007c0f10c9a) (w 0x8661387f28027 0x212c42380130119 0xac40068805109e 0xde4ec88048027)))) (q (q (q (w 0x125c034c2950a6d 0xdc3ed89d50566 0x1be439b8013006f 0x344278d7b10d6) (w 0x3c349800f0562 0x3f4682806c801f 0x16dc0f183870f8a 0x2e143eb80088027)) (q (w 0x1a34007406d930a 0x213c3dc8234810f 0x21c4178267011b 0x30600786910002) (w 0x3c01cc0391009 0x127c085839a81bf 0x3c642889a71086 0x3c41e584811081))) (q (q (w 0x1ac46c387a70182 0x20bc43587431af6 0x2144000884901be 0x3c4228ef1010e) (w 0xe6a060c00f0d2a 0x361c3a488bf13f6 0x35ec42880df0df2 0x21140608087108e)) (q (w 0x1a540078691109e 0x3c3488065001e 0x17346c488408183 0x874078865f0796) (w 0x361c3d38749108a 0x21ac3a18d7b0d62 0x20144278037109e 0x1be400680c1105e)))))) (q (q (q (q (q (w 0x212443587371af6 0xde1588001010e 0x36a432b83751619 0x2a0c35487690922) (w 0x178413386251b2e 0x1e64060854f001e 0x31f437c8d870f4e 0x20bc6bd86b103c6)) (q (w 0x1b206fc08710a2 0x36a4036c4cf07e2 0x21c24885c5134e 0x12bc1ed40c18182) (w 0x304420849503c6 0x21c428882f01be 0x3c424884f1942 0x603280370002))) (q (q (w 0x1be416b80690565 0xde43587371af6 0x600786910001 0x20743408573067d) (w 0x2072007c0010db2 0xeac02640698002 0x63c1a78a3b07de 0x2294575804d8aae)) (q (w 0x21c443c897910e6 0x1a4075808310ea 0x3e00787b50ebe 0x202c34b8665162d) (w 0x34408880d1026 0x1ab44fb400f801e 0xc0028ca5147a 0x3c40e8681067e)))) (q (q (q (w 0x3ac19f400f8002 0x1a2007c00f00d2 0x3e007808782c2 0x2014060c213105d) (w 0x3c345854b1732 0x163c6b740df908a 0x37c03480f18d16 0x1a9c3ca40df801e)) (q (w 0x3f6345800e81f3 0x21ac3a18a490645 0x2a4c3b687b50f16 0x30442241078876) (w 0x2144505873a8183 0x1db4085c84b1092 0x13ec34d838f1526 0x37e06f806901fa))) (q (q (w 0x201207ecb851ae1 0x1a6c1d4810d8182 0x1a400784fb0d16 0x2e1450d80088223) (w 0x4663628670822f 0x21243e280db1085 0x152408b810c81b7 0x1a434584fb0222)) (q (w 0x2b2086c00f01be 0x33c40c186390a12 0x27dc00b80d1058a 0xe8c0a8832f14fa) (w 0x53408c803f007a 0x255c34d8ae5000e 0x1a2c07e80f10a92 0x37c086806909f6))))) (q (q (q (q (w 0x202a007c087001e 0x54c0068083029a 0x3c000881d09f6 0x244d580e4807b) (w 0x2b627d8c8713d2 0x2b406fc681029d 0x3c40e81531b02 0x9240c640ad8002)) (q (w 0x76462082391356 0xe3c08389631086 0x27a4423853f0d36 0xda41e340f189f6) (w 0x63412486c50472 0x1594078811712ae 0xf45458549190e 0x13ec41780ad1092))) (q (q (w 0xf6000800f103a 0x27a407282e10d39 0x54c06f84fb190e 0x321c0bc8e4e815b) (w 0x440e80ad02a6 0x3c0a9803d029a 0x1b6401ec693001f 0x37e3408150815b)) (q (w 0x353a072c069015a 0x15c429f875f009a 0x203c40688110f6a 0xf4072800d1026) (w 0x3c6347800e809b 0xf4078807d0bf5 0x394007804d184e 0x21244558850807b)))) (q (q (q (w 0x33c4311804d9096 0x5444fb8017058a 0x1f434d8ae5007e 0x1a3c0568c2701fa) (w 0x3c03480eb007a 0xe4007c08701ca 0x218c0838872807b 0xe3c0f5883312f2)) (q (w 0xf203ec0eb0d36 0x1f2043c06901be 0x21c075869501fa 0x1a4401e8069001e) (w 0x92c08c407d801e 0x27cc00785a5031a 0x152407e8ae5000e 0x1f401e80df01d6))) (q (q (w 0x3e034816100d2 0x35c201ec34f1521 0x1b6403484fb1b02 0x21e1f8879680fb) (w 0x1efc2dc83930b45 0xbc5c284971086 0x35c00487db06b6 0x54405880d501a2)) (q (w 0x211c424884b0db2 0x1cdc03e88b9109e 0x3c549876d10d6 0x1a436c8d9f00d2) (w 0x1a2017c0691dde 0xbc00280030156 0x1b643bd8d70805f 0x2b65c2807d805e))))))) (q (q (q (q (q (q (w 0x1f65c2807d00d1 0x153c1ec87671085 0x213c03e802f0922 0x8346d4407d908a) (w 0x124403e8b850b8a 0x1f6422884f005e 0x35e2cd8a570635 0x1f436c886b1236)) (q (w 0x1a344d340df8922 0x213c03e849101be 0x2474010407d908a 0x1b6442188510876) (w 0x1a3c1df882f0043 0xd1a06fc02f00fa 0x1f401780df1aa2 0x2b43478020805f))) (q (q (w 0x2b667088d68043 0x1a403e8021105d 0x4c2db81e68043 0x212c42488b910a2) (w 0x1e9c3b6882f001e 0x361c549879f0efe 0x1f4010868f005e 0x4e427807d0d2a)) (q (w 0x8652b8ac51abd 0x4a017c153187a 0x196345801380ca 0x30203ec6910025) (w 0x354400988050d16 0x21145a388428183 0x37e034882f100a 0x30600986930181)))) (q (q (q (w 0xe044718bb50699 0x5640518e7d0052 0x13ec6c08009019a 0xba46438e4f02a6) (w 0x26400440e593d2 0x39472784fb170a 0x2142075c01300d2 0x3c64218065038a)) (q (w 0x22083c0c101d6 0x2abc5e880a7042a 0x39407581070a8e 0x4c03484fb001e) (w 0x29e00986930182 0x250c12d80b10f85 0x214449080850606 0x22e4505844b1526))) (q (q (w 0x20bc42388051092 0x13ec425800f014e 0x13ec08b408580d2 0x29141c840c18a92) (w 0x3c000882f1092 0x8ba060c0c101cb 0x1a2075c19b11ce 0x201404280a70182)) (q (w 0x11fc6278bc0810b 0xd3c2188017013e 0xe3c5b283ef098a 0x16dc24685a30fe6) (w 0x2e1434580ab10a2 0x1a42a680df17a2 0x2124425882f010a 0x25143b688451172))))) (q (q (q (q (w 0x29c43587371526 0x2142042c013001e 0x112429e8e091bc6 0x2e143f980091436) (w 0x2141c880e50206 0x20bc03484fb0002 0x29c45c88491096 0x5040294085801e)) (q (w 0x11461a40ab95a6 0x2012022c8e307da 0x2160098693010a 0x240668e7d0479) (w 0x321c0a984fb170a 0x212a060c9e905d2 0x214407880c10672 0x4c549876d00ca))) (q (q (w 0x21240f1806904fe 0x214417800f014e 0x230421e80ea8183 0x211452c84d50732) (w 0x342414883191096 0x45c42181151582 0x257c374868b10a2 0x211c5498d7b1242)) (q (w 0x21240f184fb0a92 0x27a45c2813a81bf 0x27a4467800881cb 0x1a400984fb010a) (w 0x1140548caa81d7 0x27a464380eb0086 0x135442240eb810a 0x78c2db86ff01e3)))) (q (q (q (w 0x45407583111096 0x1a2c42880e51086 0x20bc42480c101be 0x29c00984fb001e) (w 0x1a4c034808504fe 0x1f603e88050026 0xec042ca570fe5 0x212c4248851091a)) (q (w 0x1e9c03e800f105e 0x1946c388450efe 0x35441c68aba801f 0x211427d88510012) (w 0x19600980690d16 0x374c3ed8a690f89 0x35444d388430926 0x246c03e868b10a2))) (q (q (w 0x354425801310d6 0x1f4034884500ca 0x1a4c0098691001e 0x1a4c017400f8026) (w 0x3c017c001103a 0x10b2007c01300fa 0x361c4c587230e92 0x20bc25785991b2a)) (q (w 0x211400788411096 0x1bc40348095108e 0x323c01a800f108a 0x2a842134013801e) (w 0x237439283771b6e 0x20bc435898b1186 0x317c42488411096 0x3c0098851108a)))))) (q (q (q (q (q (w 0x36402800d0d16 0x9ba009c00f191d 0x213c3ed868b01a2 0x317c52684910926) (w 0x3c000882f103a 0xb8c0e5400d801a 0x360068844806b 0x1d842f78e2b0ab5)) (q (w 0x1e7c2b884010efe 0x213c3e28b371c26 0x3c4178841108e 0x1b640068a1f00cb) (w 0x1f600686931096 0x27d204aca1f13e9 0x58403e40a7801e 0x254006407d80d2))) (q (q (w 0x1a4c007807d0db2 0x2c0419f400d801a 0x3440e86d902a6 0x19436c8a1f0002) (w 0x1b640a9802080cb 0x287c000800d103a 0x29c0b040218db2 0x84000881d00ca)) (q (w 0xd5c0fb40219096 0x1912032c68b108e 0x63473e84ab03da 0x2406680a31356) (w 0x393c420815300ca 0x3c3cf876105d2 0x841de80b90a96 0x344f48001103a)))) (q (q (q (w 0xa8c49589b880cb 0xb242ff856f0162 0x14fc0c78557059a 0xba403288490666) (w 0x1d84420835713d2 0x8400788470f3e 0x196000800d103a 0x1f60698ca50599)) (q (w 0x1a2c46781f70011 0x2564f482e900fa 0x1f4004895700e9 0x2542a489e905d2) (w 0x21041ab879f0ec2 0x440e800f108e 0xba403288e5001a 0x4006881d13d2))) (q (q (w 0x16cc03f40658042 0x4c03240758b7a 0x321a032c0210d26 0x25600680210d26) (w 0x240c684cb1af1 0x32bc124824d019a 0x256c237867500fa 0x254032800f035a)) (q (w 0x3440e89e905d2 0x1a4c00980210002 0x34010802f0042 0x2006c68d0003) (w 0xffc6d540138072 0x222442c87cd0043 0x213c6cf8076805f 0x210c4d487da8073))))) (q (q (q (q (w 0x256545801280cb 0x21143ed87130f89 0x1f8a007c00f1082 0x29e3ee87df0c6e) (w 0x2e6435873715c1 0x361c3a48a57001d 0x3e00980691c06 0x213c42289fb10a1)) (q (w 0x1d24034c7f30027 0x3c00680c19b0e 0x3e346850e801b 0x32069cd251385) (w 0x1a4404a80010d2a 0x3617980018002 0xcaa04ac2bf0001 0x3a400081f50752))) (q (q (w 0xf641d48ae30a96 0x187c00040df8002 0xd3c05983e681cb 0x282c1d884eb071e) (w 0x1e7c3b08849109e 0x191c2ec868481d7 0x246427f8e091252 0x3aa081c0010652)) (q (w 0x13aa083c1d901ca 0x282c1d8884107c2 0x30c3cf8761109e 0x2ca45cf40c38cca) (w 0x1fb448c84ff1c12 0x30a086c0010652 0x30e0ec80e5020e 0x30c72781030219)))) (q (q (q (w 0x4dc57540c381ca 0x213c424884b108e 0x30c081c79f0ec2 0x112c44a40c381ca) (w 0x1eda086c88f1106 0x1a5a088c87110f6 0x1fec4b140c38186 0x14044928cd8822b)) (q (w 0x45e0008c0b061e 0x103a061c68b0185 0x26ec08a88850b6e 0x112c40a41158f3e) (w 0x45608a884a8233 0x21ca08dc53f1109 0x112c42841118222 0x30c4258849108e))) (q (q (w 0x2061c1d901ca 0x9ec000412184f2 0x4de1908000824b 0x209cc1f10001) (w 0x7d4000413b83f2 0x5663208000829f 0x20afc3090001 0xc2c0004167861a)) (q (w 0x5e6194800082eb 0x9b20c1c30f0001 0xa040004187801a 0x66e0f480008327) (w 0x20cec1f30001 0xc1400041a5850a 0x6ce0f780008363 0x20ddc3270001)))))))) (q (q (q (q (q (q (q (w 0x25f400041bd864a 0x7163298000837f 0x20e3c71f0001 0x2d2400041db89da) (w 0x786279800083bf 0x20f1c6350001 0x31ac00041e78ff2 0x7ae44f800083d3)) (q (w 0x20f6c5010001 0x145c00041ef8a06 0x7ce685800083e3 0x20facb7d0001) (w 0x1c1c00041f7932a 0x7ee40b800083f3 0x2100c8cd0001 0x1a1c000420391a6))) (q (q (w 0x83e6b98000841b 0x2109c9110001 0xf5c00042159226 0x8d649980008437) (w 0x47211cca990001 0x160c000411d801a 0x88e11180008477 0x211ecbf70001)) (q (w 0x165400042498b0e 0x9662cf80008497 0x212ec5c70001 0x172400042619452) (w 0x9ae712800084cf 0x2136c5f50001 0x1924000426f8bee 0x9e6756800084eb)))) (q (q (q (w 0x213dca1d0001 0x26d4000427f8c96 0xa164b880008503 0x2143c6510001) (w 0x232c0004135826a 0x11e02380008517 0x214ac3c90001 0x3a400040f381e6)) (q (w 0xa76337800081d3 0x2151c9190001 0x95c00042a99982 0xac6446800084af) (w 0x2020c0410001 0x9cc00042338466 0xace41d800084e7 0x2108c2110001))) (q (q (w 0x3435142b994f6 0xb0e4b38000857f 0x2162c6b30001 0x199c00042c988e2) (w 0xb5e00686ee859b 0x216cc6b50001 0x176c00042df88ca 0x82e105800085c3)) (q (w 0x2175c6010001 0x302c00042ef8c26 0xbd635b800085e7 0x217cc6b90001) (w 0x1440004097812e 0xa7e14f800080a3 0x2027c04f0001 0x18cc00042fb8a46))))) (q (q (q (q (w 0xbfe698800085fb 0x2180c42f0001 0x342d3430386ce 0xc1e2fe8000860b) (w 0x2184ccb70001 0x1eb4000430b8f0e 0xc3e3d98000861b 0x218ac8c50001)) (q (w 0x3413840018db6 0x9c6271818c801b 0xcaa061c0c305dd 0x18543424319871e) (w 0x13fc4948e0918aa 0xe0a18dc1790546 0x2114425866503a6 0x4020e9c0c3100a))) (q (q (w 0x1a5a080c2f902b2 0x353446141d383a6 0xd840118ec9002e 0x8e1bd839f069a) (w 0xe3c439887b0b45 0x1e7c4dd837b0046 0x934345858d03b2 0x2429981a1039a)) (q (w 0x74c0f5818d046a 0x66c06180e50a92 0x9342994023833a 0x215402b87108643) (w 0x216202bc80b10e2 0x215a192c87d085a 0x82c2d1855507c2 0x4418283250b6e)))) (q (q (q (w 0x10c43f8885b0fea 0x12bc063859719b2 0x35ec6c387a70e92 0x20143cf89bb0e46) (w 0x15c4114325903a 0x7646bd86c9064a 0x8c0e9868b033a 0x8e17780c301ca)) (q (w 0x1a5c057831b03e5 0x15e07280230186 0x8c02b81291009 0x16440d081d680af) (w 0xe3c3d58b9d0012 0x16dc3cf89bb0b46 0x212c26d824d004e 0x214405789e9190e))) (q (q (w 0x66c0ce818d0d16 0x4a60f5884903b2 0x3841d38b7701fd 0x9c28984cf02b2) (w 0x6f40c6837f05da 0x59c0c181e30622 0x321c42581f310a2 0x7ac09480af13d2)) (q (w 0x8c0a9884900ae 0x8e07285490186 0x7641ec80eb01d1 0x15e0ce851a804f) (w 0x36a2061c083000a 0x3ae1fe85311a4a 0x20c06180e90326 0x33ec43840c39096)))))) (q (q (q (q (q (w 0x3fe3cf876110e6 0x14c421887410fc1 0x64c50d81c50012 0x2154435873701fe) (w 0x9c061880b10f2 0x8c42580e50a92 0x13ec1664027833a 0x32944fb40c3970a)) (q (w 0x63c16040ff8106 0x22944bc8aeb154e 0x202c43c887110e6 0x1e7c3b089bb01fe) (w 0x3ac04140ff9096 0x14c469240eb9096 0x3ac438800917ce 0xa74218886b0e6e))) (q (q (w 0x3a40c98a1b038a 0x152401380c301fe 0xac2013c0e50046 0x1ef2075c2e7033e) (w 0xf34450840b005a 0x8c42668d3d0faa 0x3614555811102fe 0xb8c107821b1356)) (q (w 0xbe417f8a1b031a 0x7640cd819d0602 0x3ac072884b0a92 0x60c016c023004e) (w 0x30c18480c881ff 0x39407581f904b6 0x8c01380ff005a 0x85c65282368193)))) (q (q (q (w 0x255c14e83350012 0x64c0f38a1b0402 0x3ac016828b0192 0x8c0728549004e) (w 0x393c1518696804f 0x21040ec80c2805b 0x64c29f8cfb0506 0x212c427802d04b6)) (q (w 0x211c3cf87611092 0xb60728023004e 0xa2c0df807d05f1 0x393c01680eb05d2) (w 0x8e011802713d2 0x249c2ee844508f1 0x36ac26783f1098e 0xd5434d40278cbe))) (q (q (w 0x63401388831112 0x53c0ec8051026e 0x1a46c3874905f2 0x5d43468d870e92) (w 0x93c29940278046 0x361c3a48012805b 0x63409b80c08027 0x144013868d005a)) (q (w 0x217a013c1750046 0x1244409888314aa 0x1822016cb5f1282 0x1f666f882d0e8e) (w 0xb643587370059 0x21140138cd90862 0xd32013c14f033a 0xb420989c5154a))))) (q (q (q (q (w 0x112422188450012 0x6740118ce70862 0x9e0a78549004e 0x1a34016c25b0119) (w 0x2360118027029e 0x494133869f0a65 0x9c0d8808d02b2 0x9c2013c023033a)) (q (w 0x8c013805105e6 0x53c5388c86804f 0x1a340db408d8046 0xd5c4b540c19502) (w 0x31c060884119b2 0x321c423821f100a 0x207404689e91c9e 0x9e0118051004e))) (q (q (w 0x9e01386910045 0xbf2046c3b11091 0xa1413d82330a96 0xe3c04640c9829e) (w 0x30c07481d906f6 0x8c01380c907b2 0x146c0028eee811b 0x30e17780c9033a)) (q (w 0x1a340c98213115d 0x3242a480c30d22 0x9c011808d0187 0x9e6f286be8047) (w 0x393c0bc8507012d 0x7b469a810702a6 0x394081802301ca 0x7643c68848811b)))) (q (q (q (w 0x7c404bc79f1376 0x8c0f6854b011a 0x1ca046c69705de 0x2c62064c79f1376) (w 0x20141a784910eaa 0x212c1628665078e 0x99a07fc84f029e 0x321c17a81790642)) (q (w 0x3fc42241039c9e 0x3fe04681030046 0x27dc0dd81a10319 0x78c17981670012) (w 0x23604682c501fe 0x211c4218b251095 0x23401188491082 0x1a5c1778845029e))) (q (q (w 0x7640a78b1a811b 0x41e1a78bda81ff 0x395a088c489054d 0x21ac4a187430646) (w 0x10ec1e288688253 0x9c1a7823f0fe2 0x123c57283c70016 0x361c063840d0062)) (q (w 0x25ec5038a5282ff 0x3144148c910d4e 0x1c440198e57017e 0x35ec3648129028e) (w 0x23205fcd870e92 0x76418c41298d16 0x21bc29f844b0e76 0x26ec434886510ce))))))) (q (q (q (q (q (q (w 0x51e2a582d90f3e 0xa4c0c383930de5 0x1cec304848f0916 0x337c41685d5073a) (w 0x5fc0878829104e 0x51c05f8b0b0876 0x1e7c4dd82c507b2 0x152c16c87b50f16)) (q (w 0x25dc1f88ba2817f 0x205431e880f19b6 0xb643cf89bb101a 0x4a401180bf0a96) (w 0x1fc41dc8728817f 0xfac005834f076a 0x43e0638ae5078e 0x209c20185b70531))) (q (q (w 0x44c08741479052 0xfc424781470e22 0x214465388f709aa 0x35ec4a286c91086) (w 0x43e32682c51526 0x100c20389450531 0x18f466d8a931142 0x43c4088a01102a)) (q (w 0x193401180bf01ca 0x4a40bd8129011a 0x99413840bf8046 0x26f40a788a7012a) (w 0x2540ca8840812b 0x210c4f48e4f190e 0x54c0468023108e 0x1d52046c0bf103a)))) (q (q (q (w 0xd3c00f8a7d0222 0x2b941e38027004a 0x321c0ca8841058a 0x234423884313d2) (w 0x2fc0a9881d100a 0x1a34012c8450046 0x23424a884e811b 0x211401286910046)) (q (w 0x9402880c1190e 0x3d4423408d81ca 0x1cdc427881d1082 0x2114046880510d6) (w 0x111a012c0250d22 0x884012408d869e 0x210467d884e812b 0x2fe4258849108e))) (q (q (w 0x1f2207ac79f0ec2 0x24c2010c8530042 0x1a6438a8365086e 0x17453a8a110d4e) (w 0x8442083951d56 0x866c38749005e 0x2c01084911125 0xbba010c07704a2)) (q (w 0x217c44482dd03b2 0x1e7c4dd888310da 0x9446438020805f 0x9401180f5005e) (w 0x2152010c09501ca 0x21c44318879002a 0x8c04a80211016 0x8c072854905c2))))) (q (q (q (q (w 0x1a4416c4015804a 0x2344fb40218d16 0x112c1c781d907de 0x219c437853f0e76) (w 0x84424402f90ca 0x2a5c0ff405d8a96 0xac40c78333069e 0x1ac11d818d05c6)) (q (w 0x3764428408d81d6 0x1a2c0468d870e92 0x2b940fc829c811b 0x25627d80eb0476) (w 0x1e7c4dd808d005d 0x152c010868b1096 0x14ba017c84700ba 0x25dc68988150092))) (q (q (w 0xbc3a489bb101a 0x1a2c6c3879f00ba 0xbe2a580211096 0xba024c095190d) (w 0x152c01080490d22 0x21140118025002a 0x10ec1ca851e805f 0x210c420880506ae)) (q (w 0x840178849108e 0x5600a80230a96 0xb82010c1930509 0x5401180210a92) (w 0x4ac16f4015804a 0x26c33e84c70296 0x9fc15c82f3124a 0x53c1438285008e)))) (q (q (q (w 0x8e1e580148043 0x152c01081ed070a 0x135c0da4021802a 0xbe072805e804b) (w 0x9f2023c0150042 0x105444540498d1a 0x1bdc24e405d9112 0xe5449887570f06)) (q (w 0x210c21d807d00ba 0x124236813f0bc2 0x1e2c6c38749126a 0xad202ec0e50f6a) (w 0x21541ab839d0876 0x21c4431887300bf 0x24d43c5805d1046 0x8407280470f6a))) (q (q (w 0x2b545724047802a 0x2e202ec2c5078e 0x3940a9805d0e0a 0x149421d8b30811b) (w 0x212404687bb0922 0x394023815300ba 0x218a046c0150042 0x1e2c046887100be)) (q (w 0x207402e87b5126a 0x394023884902a6 0x2010c0150042 0x11240b68d25193e) (w 0x8c32a80490cd2 0x8400a80e50a92 0xbc00a8a8b108a 0x2cdc2424001802a)))))) (q (q (q (q (q (w 0x327c0a88d250162 0xbe2011c86b0e6e 0x1524010802305d6 0xbbc00a80e50002) (w 0x8669288a08003 0x367c07e80c3067d 0x289a011c001002a 0x54405880d11a4a)) (q (w 0xf6407481ab10c6 0x155c3278948808f 0x14fc3b0843b0bae 0x1524439879f05c2) (w 0x394438835710c6 0x11c01c887910aa 0x600080150046 0x26ec3f289c911dd))) (q (q (w 0x3054673879f1386 0x318c0048acb03b2 0x2c406f8549170a 0x54400b837b071e) (w 0x118c4d14023802a 0x5c26384cf0046 0xbe2011c01502a2 0x5408b81ed1442)) (q (w 0x50a01cc02301ca 0x3740c1816b0d16 0x5440a6878f05f2 0x54000803904ba) (w 0x34a201cc02301ca 0x2c43f889c31572 0x327c66c81510862 0x8c07280390006)))) (q (q (q (w 0x2b6a011c845002a 0x54400a40398926 0x32c17c82b8808f 0xe402380b1014e) (w 0x8c017886b0e6e 0x1bdc0a14039802a 0x11e06582f91326 0x3740d2809d19cd)) (q (w 0x9740a8868b008e 0x3942a480010072 0x1ffa01cc0150046 0x1f1c71988a114ae) (w 0x1a443458acd01da 0x361c01c8749193e 0x8c00a8001005e 0x600a8a8b108a))) (q (q (w 0x40a882c91341 0x4544244001802a 0x560ec86950d1e 0x8e63180df0002) (w 0x8c00280150571 0x17ea00ac00101be 0x5d4188868f0d2a 0x53c17c8cd9013e)) (q (w 0x8e000801503da 0xa1c52d89251459 0x45c17981670306 0x542a580010046) (w 0xa0c4d2811a8047 0x17ec188817504b6 0x1ed43c58849021a 0x3364218868f0d2a))))) (q (q (q (q (w 0x1415c81d9029e 0x40f680150046 0x24b45ea834c802b 0xe6277898c8047) (w 0x15240808ded0045 0xe45c280df05de 0x67408040238002 0x54072854905de)) (q (w 0x17650b861a808f 0x1a3c2a4803902ea 0x17e00a800101ca 0x3a9c2db82971059) (w 0xa643278b10811b 0xdcc6b284c9099e 0x17b42f5838f0776 0x21245af808d0b46))) (q (q (w 0x1e9c39b89bb1096 0x361c435879f0efe 0x14cc34a823f095e 0x10c402f8125031a) (w 0x1a3c0cd81d919b2 0x8c07280470006 0x11e1778001002a 0x203a02fc68f0001)) (q (w 0x17ea046c80d0232 0x25607281750622 0x2194437844b10cd 0x17c01680948137) (w 0xb6000869501ca 0x286204dc09b10d1 0x494107409d83f6 0x53c0ce8ae4813f)))) (q (q (q (w 0x16dc42840a7808e 0x1cb410c84b70b46 0x1fc401880910d4e 0x1cdc35780c70e22) (w 0x212c3cf89bb10d6 0xd3c40e88051092 0xb4053800b17b6 0x53c023805f03b2)) (q (w 0xc1403188408017 0x20b2031c4a7018e 0x17204ec821013a 0x18c6bd405d8362) (w 0x764016884b013a 0x11c00583b700be 0x1dc2016c19d029e 0x2054403880919b6))) (q (q (w 0x3ae44284063901e 0x1dfc425884f108e 0xb411f88491b0e 0x11c02f800b00c6) (w 0x434a814f03b2 0x234408400b85de 0x212c505820a805b 0x1e7c3d389bb10a2)) (q (w 0x11e34a88491b0e 0x10ec39b8107090d 0xb404d886b018e 0x11c34a81d9103a) (w 0x1a9400080e50d1e 0x394000868f008e 0x18642398668805b 0x301c0ad85270262))))))))) (q (q (q (q (q (q (q (q (w 0x34d40e6824d003e 0x6c4013818d078e 0xbac4c98009024a 0xbbc011819b015e) (w 0xb14072854902a6 0xb4000800b0d1e 0x1d8434a80be804f 0x39401380010f3e)) (q (w 0x17469f83b2805b 0x132434782ef033a 0x54c000803909ea 0x39401380af0a92) (w 0x632005c00b005a 0x11e0cd82f90642 0x4944208d2d05de 0x152400582eb1326))) (q (q (w 0x1a4c01680e5004e 0x158428a400b8002 0x5341e38173069e 0x1cc435873701ca) (w 0x1a3c0f6879f1376 0x400a80e50d2a 0x2cdc3f840158016 0x1a3c33484310e0a)) (q (w 0x8c07280390a92 0x5600a800b0002 0x5600a802f0015 0x14da011c57d1051) (w 0x9e3ed884f166e 0x1e644ec89d50046 0x44358d870e6e 0x434a80150016)))) (q (q (q (w 0x2142005c0010d26 0x210442187f3109a 0x1a3c2fd40159092 0x13ec00082590622) (w 0x39400583d901d2 0x434a80010d26 0x2aac13982ce8047 0x2c17c82ff0f1e)) (q (w 0x3940ce8cd90336 0x146c125402d8046 0x67402f802d000a 0x39401185490016) (w 0x25c170402d85de 0x8c01685490016 0x32413d402f81ca 0x8c016802f00be))) (q (q (w 0x4349800b01ca 0x872000c0010d2a 0x9343e288450816 0x17ea005c1a30d7e) (w 0x66c005818d041e 0x5d418882850002 0xa8c14688508017 0x2c4248e4f109e)) (q (w 0xa1442581750622 0x10ec06387f08017 0x1cdc53587bb1282 0x1a3c04a402390d6) (w 0x20745638842805b 0x2e016800a805f 0xb60c681a3040d 0x201443586af005d))))) (q (q (q (q (w 0xa8c33f87f30fae 0x1a5a01cc1750d2e 0x212201cc0390206 0x1e7c4dd805f9aba) (w 0xa1429e81d900e7 0x1a3c42582eb011b 0x2c52382f90072 0x1cc417c400b8002)) (q (w 0xb201cc54d0002 0x15340cd8001041e 0xa1418885fb050a 0x1074421409582ea) (w 0x25e424884110a2 0x1ca005c00b04f9 0x1ce42587310a7a 0x17a04dc44919b1))) (q (q (w 0x1cc17c82eb0a7a 0x7643cf89bb1096 0x2c000868f050a 0x76402f400b812a) (w 0xa8c04688ae80e7 0x212c0ba80af026e 0x2e0c180950016 0xb201cc14f0071)) (q (w 0x66c00080390242 0xb6005814f0a9a 0x1e7c4dd8ceb1cc5 0xe613e868f00c6) (w 0x321c425868f012d 0x14f430b8cd90072 0x6945238731008e 0x6740168159024a)))) (q (q (q (w 0x2c00081d9029e 0xb608288428017 0x245a005c00b05dd 0x214442285cd0922) (w 0x63410d884f0073 0x236188819b08ce 0x250441184e9122d 0x256415882d0fde)) (q (w 0x1b0417c86950119 0x4005814f0a9a 0x119c0c6820f02ea 0x2360cd800b0002) (w 0x53c35f856317b5 0xbe4090808c812f 0x4233818d0d82 0x53c2a6819b0016))) (q (q (w 0x15e0a78056811b 0x31c6cd83df0fe1 0x204c43c889510be 0xc4404a87f30072) (w 0x153429d818d026e 0x10c434a819b029e 0x2c0008cd90d1a 0xe60a7808d033a)) (q (w 0x83c046c4670319 0x73c42740958336 0x20b43b2881e813b 0xe409b809c814f) (w 0x14ec0c681750622 0x2c0a7854d012a 0x5201cc19b0002 0x5640287f3005a)))))) (q (q (q (q (q (w 0x634090853505f1 0x4005854d0a76 0xe60a780390336 0x119c17c821b0319) (w 0x393c6438a810c0e 0x40cd80390d2a 0x1f5a01cc2ef0016 0x120a04ac44908a2)) (q (w 0x363c69288450b26 0x33c448184310716 0xab415587830302 0x66c0c682a50606) (w 0x53c060869508ce 0x25434684410336 0x3dc69282528173 0xac3f981811206))) (q (q (w 0xa9418182ad0556 0x21e4233818d17b6 0x1a5405c882b10da 0x11040cd814f0182) (w 0x9740ac8805012a 0x401c844105f2 0x12ca015c19d0016 0x31c0f085f90036)) (q (w 0x25044c388228037 0xc0c3f9801b105a 0x119c402868d0d2a 0x10c422182f900ba) (w 0x43468cd90136 0x53c015819d0016 0x23200dc03902ea 0x5d400d8015026e)))) (q (q (q (w 0x53c00580010d1a 0x99a00ac02b0336 0x6e00081b108ce 0x14f442183950f39) (w 0x11c45788410136 0x212464381370dda 0x5d400a8153015e 0x7640a7819d0036)) (q (w 0x2c01c868d0d2a 0x94411400b85de 0x250c06386bb0fde 0x40b0800a802b) (w 0x111469e8adc8017 0xfb442e83f1069a 0x1a4c1078567012e 0x173c0c681210436))) (q (q (w 0x40058bd10336 0x2f1200dc14f0a9a 0xe7c331834d06fa 0x1afc1bd856307ca) (w 0x5d415681f70002 0x173c0c682f90242 0x40058bd10336 0x12243f38a6a804b)) (q (w 0xac04b86628057 0x7dc00d834f004a 0xbe40908175055a 0x53c2a685cf031a) (w 0x6e0cd80010016 0x17a2012ca0710f5 0x1a9c012884107be 0x120c4a180110062))))) (q (q (q (q (w 0x21ac39b86fb0fe2 0x202a012cd870efe 0xd341dc8025153e 0x2c000856f0b12) (w 0x198a012cd870efe 0x10c42228025156a 0x2240ce8cd91096 0xab40fb8693041e)) (q (w 0x63417c812102ea 0x4005854d0b9e 0x960a7801b0336 0x5446181051c65) (w 0x943c1806301fe 0x1a4c10d87f30036 0xbe4090820f03b2 0x53c2a685cf031a))) (q (q (w 0x6e0cd80010016 0x1fc44dd860300bd 0x284058879f009a 0x7644258915088a) (w 0x5d41558311041e 0x15342e7818d0242 0x66c000800b029e 0x940168014804b)) (q (w 0x86c25488050fe6 0x63417c81210d26 0x15b41a7819b0b9e 0x1534005801b0462) (w 0x8c46578001029e 0x40a7854d0036 0x21bc6fb8868802b 0x31c3f8843b10ce)))) (q (q (q (w 0x361c031877f014e 0x15c11f856f069e 0x1b0430385690ada 0x2c3458005035e) (w 0x53c2a681d90002 0x1a4c10d8e4e8037 0x53c2a685cf031a 0x54005819b0002)) (q (w 0x56177801b05f2 0x4741168e2d1089 0x72c33184550c46 0x1c4401884890fe2) (w 0x1abc3d38755018e 0x1a4c4358d87103a 0x68c00dc8050622 0x2c3e7834f0b16))) (q (q (w 0xcd408f8001002a 0x63400a868b04ba 0x5d2012c00b0336 0x2c6a00dc6170036) (w 0xae3e3880500de 0x185c00d811f04d5 0xd8c190802b19b2 0x68c2c5834f004a)) (q (w 0x6740c685cf0f9e 0x1a4c34581d90336 0x400a82fb0016 0x6f412e401b85de) (w 0x168429e85ce804b 0xbbc01281d9031a 0x11c4fb40258002 0x940008005035e))))))) (q (q (q (q (q (q (w 0x212c2db879f1376 0x2bc643884910a2 0x2c349868b0036 0x6e000801505f6) (w 0x1e7c4dd805f1095 0xbcc0ec82fb004b 0x7ac29e80010d16 0x1a4400a800b0036)) (q (w 0xd415840158016 0x40058015035a 0xbd461386968017 0x2c000819b053e) (w 0x78400f81c2802b 0x1f2a00dc73102a2 0x97400a826b0cf2 0x63400d82f902b2))) (q (q (w 0x40cd819d053e 0x130c0b340158016 0x2c00a804f0037 0x4d4004401f8002) (w 0x19b400f802b83c6 0x9200ac001002a 0x76430d801f8a7a 0x49413382f3055a)) (q (w 0x62c14f82fb013e 0x2c00080150312 0x13c0cd801a802b 0x9200dc0010016) (w 0x6342e7853d03b2 0x6c17d80150d16 0x7aa012c19b0002 0x1a2c0ec8025003e)))) (q (q (q (w 0x400d82fb002a 0x19b4179802a802b 0x5600d8001002a 0x2c0008051009d) (w 0x66c046401f802a 0x22012c0150002 0x4d4012866d03c6 0x4a012c01f0002)) (q (w 0x99c09b87f30d2a 0x1a3434880250312 0x2c5458015003e 0x56157886a8027) (w 0x71c6cf82c90011 0x4c0d6801b0d9e 0x323a000c0010016 0x1b7a005c0011aa2))) (q (q (w 0x213c40e8491018e 0x393a009c7b5108a 0x1fca00dc153025a 0x323c000401f8096) (w 0x2a6c6fe8eb0804b 0x6643cf86e712d2 0xac0ec81828057 0xaf412d826904be)) (q (w 0x1aac42381991666 0x440e80c70f6a 0x362015c84b100a 0x1a34015402d82f2) (w 0x31c65186de8063 0x1ed40158c8f1aa2 0x2074402884f0002 0x97c16982b6806b))))) (q (q (q (q (w 0x1f142a888808073 0x211c0cc8055191e 0xcc4cd40478002 0x1edc3ce8a970b7e) (w 0xcc00881e48067 0x26c4305803904d2 0x20544bb81990af2 0x20344ce8813101e)) (q (w 0x1aac3cf8761008e 0x4600087b50f16 0x208c1488db70f51 0x16c34a82d70d4e) (w 0x182c2bb809300c2 0x20b466f882b0e8e 0x44412880100fa 0x1ed43cc87610f16))) (q (q (w 0x401a8d870f3e 0xac34880310056 0x25a4121884a8023 0x30fc3ce402b8322) (w 0x237c115834f07e2 0x1e7c3b08aeb154e 0xce05e8a308063 0x1c4201ac2630665)) (q (w 0x8e201ccd7b0d92 0x7641b8815f0372 0x35ec37c82bd04b6 0xac758822e808f) (w 0xaec6fe828f008e 0x1ba437c8033057a 0x31c4504402b9af6 0x512019cd870efe)))) (q (q (q (w 0x266c12f890905a6 0x6440a0806100b6 0xdbc38740478002 0x2424241874f08ba) (w 0x11c04780910a3a 0x8ac01985bb0b72 0x21ac39b802b0452 0xe442581410002)) (q (w 0x1a340008ea91092 0x2362015c81d100a 0x1a3c1784033869e 0xac1ec854f025e) (w 0xae34580250022 0x1c0c25c80e70a5d 0x2832023c4d50916 0x7a025c84300a6))) (q (q (w 0x1f14017806502fa 0x1abc1ec884f05e2 0xf64025886b0e6e 0x3544017c00100aa) (w 0x942a780390282 0x7042f5404d8022 0x8ac11383710576 0x21241c785b70b46)) (q (w 0x1be41ec804b06f6 0x1db46c3877f1af6 0xdc2025c0011526 0x16dc48385a30456) (w 0x361c3bf8849109e 0xba027ca930eda 0x4025804f0ff6 0x13401c81411096)))))) (q (q (q (q (q (w 0xac01288510a9e 0x2a3c38c402b8022 0x103401187bb06de 0x2114574884e805f) (w 0x5dc5ec40399086 0x10ec023404b90de 0x1a543488428808f 0x31c1ec802e809b)) (q (w 0x13434a806100b6 0x9401586910a9e 0x207440280010022 0x36ac163865e8057) (w 0x1d1c41588231282 0x1360338000805f 0x13e17381a70561 0xd611382290069))) (q (q (w 0x3544028c0ab1085 0x41ec854f00b6 0x11a029c693108a 0x329c1b982490162) (w 0xc3c42189a70012 0x2114029854b1732 0x1a442cc83d90002 0x21ac48d87430d26)) (q (w 0x9427d868b10a2 0xbfc13640478056 0x144029c001170a 0x153c02d8693108a) (w 0x14627d83d90002 0x89c4408a9513c1 0x211c1c7844b0456 0x442580510216)))) (q (q (q (w 0x2a4c3b68d870efe 0x11c348884910a2 0x11e345802b004a 0x4bc6ea835d0d2d) (w 0x30143a240518752 0x213c428884303aa 0x1f14347841f107a 0x1d0c2cc82f71086)) (q (w 0x154028886b1236 0x153c023800100c2 0x5041914057804a 0xfac1a7838f0fe2) (w 0x1f1421d841f11b2 0x1d0c1ec884305e2 0x2f1c02a805310d6 0x42a780570a9a))) (q (q (w 0x15e023802b004a 0x2e646ea86651219 0xeb413c405d895e 0x1f6c06687c280c7) (w 0x210c004843b0e82 0x21ac39b8001109e 0x18c041805d05fe 0xc202ec4fb0a96)) (q (w 0x21244278665006a 0x8ac02f40319096 0x212c5058aeb0062 0x1d7c4278849108e) (w 0x4549876d0f6a 0x94023805700ba 0x3ec42140318056 0x213c4288845082a))))) (q (q (q (q (w 0x21ac48d85990bc2 0x21b43b98894806b 0x1a3401a405790f2 0x1a5417840358d2a) (w 0x2f1c2a783d900a6 0x11c01580350a9a 0x88201ac0250062 0xac01880350d2a)) (q (w 0xb2a015c047004a 0x2436a81f504e6 0x2e1417f82cd0272 0xd601c88508063) (w 0x4ec2d885f31575 0xac4024039875a 0x393c01689e88057 0xb601581530d1e))) (q (q (w 0x2e72023c2e90561 0x5c084405d8936 0x2d941a684c7088a 0x393c6438b8502a6) (w 0x2f4434b401793d2 0xea41cf854d002e 0xb4643802500ba 0x14a02fc02b1c9e)) (q (w 0x152c0088b9909f6 0xb4012805f00cb 0x2124267898280bf 0x213c02887810c4a) (w 0x55c4258693121e 0x17c6f6885102aa 0x14601680250056 0xd24004836311ad)))) (q (q (q (w 0xea42a6827503b6 0x1a4c51684f50992 0x945c2800100a2 0x94016806500be) (w 0xac04c8122805b 0x198c2c5818c80a3 0x96c0ba84db026e 0x14f4304860f0c46)) (q (w 0x64330856680bf 0x1e2c0a9830b00be 0x10ec3f8834f0f6a 0x1d0c5ca84be8033) (w 0x1df4288405f90d6 0x12241a780190a9a 0x20740638c850fe2 0x27a47278c87004a))) (q (q (w 0x21ac39b88430876 0x66016802b0002 0x11402180a90035 0xba40df823d0012) (w 0x9400c84fb009e 0xac4f48e4f190e 0xd3c09e805e8033 0x210c21d80230037)) (q (w 0xc540ef80088047 0x13e727869702f2 0x2402285050d85 0x27a47278c87062a) (w 0x3c459c405f89f6 0x13c424805f10a2 0x361c3d3802309f6 0x210c00c884f1096)))))))) (q (q (q (q (q (w 0x66012802d0056 0x144446b80031a69 0x1fcc21d83788047 0x1a3c016884310a2) (w 0x10ec00d87f0809f 0xb440e80c71086 0x11d200dc02b004a 0x107c496815b03a2)) (q (w 0xcb460380b10912 0xd3c1af87f108fe 0x21ac39b802502a6 0x1e6a032c02b0876) (w 0x14f40c6860f04b6 0x15b40d3818c80df 0x4dc321806500de 0x1a4c3478307037a))) (q (q (w 0x10ec3da878b09f6 0x64027801b1086 0x4c2037c025005a 0x18fc3218473026e) (w 0x54c1af8065180e 0xac01286930d1e 0x1bc2a68843015a 0x640278693005a)) (q (w 0x6600d802509f6 0x16f42d9804300fd 0xba402381bf0012 0x94000801b09f6) (w 0x27a47278c870032 0x88400d40438056 0x6e0218019004a 0xce20f80330659)))) (q (q (q (w 0x2f741f888fb0659 0x1a4c4218033070e 0x361c3bf80250036 0xb401580010032) (w 0x15344eb80168033 0x28bc02e8051073e 0xac7278019004a 0x6c34880128037)) (q (w 0x26ac0c640138032 0x393c1118aef0012 0x314104402d93d2 0x1cdc3f8851d08fe) (w 0x136426e88fb10d6 0x2a4c3a18e3915da 0x2144312843b10d6 0x954016884900be))) (q (q (w 0x213c00d88430026 0x28bc21089850d22 0xac4f48019004a 0x1fda008c0110027) (w 0x5c23580cd0146 0x108455280530246 0x393c00c8a2f13d2 0xac012801109f6)) (q (w 0x63415089f8802f 0xbfc09b80cd0146 0x360411183070012 0x96c15188508037) (w 0x21244bc839d03aa 0x1dc00b88430036 0x1ed43c58691109e 0x4c423801109f6))))) (q (q (q (q (w 0x28bc0128e4f13d2 0x6434a802b0032 0x26044224011900a 0x212c042884110a2) (w 0x532009c68b0022 0x7f200bc151024e 0x9b415c82890316 0x4c4fa80008033)) (q (w 0x1f6c1fd89868027 0x6e52b89cf0fe6 0x21242678dd51085 0x1f1401d89391ba6) (w 0x361c3bf886b1236 0x5c1c380da8057 0x211400480f3170a 0x4345884b10a2))) (q (q (w 0x1182016c0130022 0x6c01540338366 0x1a2c4258851108a 0x4401680130002) (w 0x124c4e18b268037 0x21ac39b85610fb6 0x544067881d108a 0x14a00dc0110036)) (q (w 0x2ea43ed402b8062 0x269c6e984930f8a 0x212c42888451086 0x13ec015886b1236) (w 0x6c00980110d16 0x54c0a680108027 0x9f4009c0130037 0x1f6c4e7859a805b)))) (w 0x2443584ad1236 0x20740168011170a 0x2114009884f0922 0x5b)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(5,15772377246),(6,1072090532207275337998464704534),(7,871584749949982291360628875296),(8,1294451),(9,136905305620595),(10,76171477148609492753850400),(11,100066229624971),(12,8633895961901862379567),(13,942113),(15,8301967166263362986012),(16,9150593950445862617120),(17,41210936227063030651470699544855363631),(18,1687710),(19,12618689965582584053815),(21,120410416275590),(22,72543814304611155307290656),(23,511843170911498219201274289049696333119520),(25,8634112168221295599663),(26,1135043460573380640),(27,1040398040282095641),(28,132506923425931),(29,111230030490288337657274415),(30,132506252337223),(32,136901480046743),(34,1040448076047851659),(36,1139547060200652832),(37,846827158348429816400565919766),(38,647199),(41,1053962723220971654),(43,871585959134137421898279747616),(44,1135020365459718191),(49,129207784562827),(52,12987642871352097210400),(54,8523382164179311632465),(56,616563963110808357464184070258),(57,13356577745126149726306),(58,569520124079097512022302384161),(60,63473070155292609173970966),(61,103371422700243763445039126),(64,101716906573991),(67,113804889907271),(69,614083548195174838264646516872),(78,9298276025714439249980),(82,2515318406800869495211766445293600),(87,86871888511009),(89,136354475941920),(90,824258247879999602),(93,1116976278525108247),(105,74961665943823918498578454),(107,7140002459412134366735622896025632),(116,12281856078),(119,76171477202666982470475864),(121,129204831215731),(124,205060126621702),(146,12148170866),(153,8265132240304597991457),(156,15772000427),(157,15771984011),(164,986371338032316448),(172,98415552807026),(174,436899194788372505),(175,12617924778),(177,123155973799969),(178,436897547668365329),(186,1540274),(188,16980091037),(193,1458346),(194,222104838832168),(201,12282388594),(210,12013690994),(212,1040430481513177223),(227,100616455241842),(239,15772123275),(242,32340684347767820887670790),(244,1135039063265132714),(245,136904365744242),(247,1139539360531693615),(249,16979935389),(257,101167352037490),(262,76171477274725678100848754),(264,12282151026),(266,139103388999794),(270,136354474885152),(274,10662731543242737508390),(282,124259511984242),(286,12684951709),(290,309519165923789312967598931985),(291,8302025738897042055257),(299,1121523313090568306),(304,12617965682),(310,128654806958127),(311,1053918188100534319),(315,7637497035400671395871),(316,129207784521867),(317,12282314866),(318,1117024664017289248),(320,15772041355),(330,1053962723153567791),(333,9150643533480996839538),(340,139103993348269),(345,12617769107),(348,100066967830643),(349,1396146674501730326),(350,1396146124410372118),(351,4206091864026900660242),(353,132506923581613),(365,1058472919313989746),(373,136354609651826),(376,74961665939299978242015264),(390,9298240006268302483570),(393,15975425360015923732505),(395,12655011426748204441625),(399,563013732679770189),(411,126447528566823),(413,8301989711203091595311),(414,11142297321521979711530),(416,309521584107537497796823965728),(419,1058472921126355058),(447,563012083009683516),(451,131951059410991),(459,56829466532606527905631151221182308383),(490,8301967166263362986119),(509,729113),(514,59485265268544525803150469104295788561),(529,8302021240248908120221),(530,123709286916241),(543,129207314243699),(545,120410819158130),(559,1040455769475244167),(588,4612194978513742438417),(589,1040445326933696657),(592,1117019166458962054),(593,6937153599133337569513121891631159),(598,66528171450393),(600,4464621029224144486425),(604,1558296054712647754),(605,1558296054712647706),(606,1558296054712582170),(645,8671010155020405497970),(646,563013731606028348),(647,871585959134056323021737304096),(648,8523413684433464639535),(650,103372308143979643743551510),(653,8634062628073960980595),(675,129208120270962),(688,12215058455),(717,12987588814957059964960),(726,343044507361673531910620238909192190418976),(741,750222797004499303255383293958),(742,138548934877277),(745,9335110971468507898056),(774,1396214294466838550),(781,134155586650226),(788,8633846428353745231919),(791,58491143595836943734540863309653745696),(810,124259512524914),(815,1585333595798208544),(820,9298276030116244635762),(853,3449143),(855,3514655),(875,3187043),(890,3088695),(906,224306009833544),(910,100615582834826),(912,3246996296128092782662),(923,3514711),(925,13356005721448725102666),(929,3514715),(937,1396146674501828639),(938,48383209693215),(943,3449191),(945,1058473471284658290),(949,124259109585010),(950,3416427),(958,8634116677870652891271),(961,1135030266030686301),(974,58830449360938),(986,420),(1000,7140032177226632345236223594078240),(1003,120960977100914),(1014,139102919409821),(1016,5503500310),(1077,428),(1104,53332488683552),(1107,129206509478033),(1121,53332488618016),(1123,10671562897),(1132,123708951281809),(1133,563016481593032760),(1135,544997684231667760),(1136,1139534962686836850),(1140,1841998088198307850),(1142,5906251798),(1147,563003285842886688),(1151,2535600811265774694456306232991770),(1165,3514721),(1174,123709286916303),(1175,123709890977992),(1178,3449175),(1181,127008694198473),(1185,17594266632214),(1191,87971601784979),(1196,4612194984014454849553),(1198,111230030490288337657126959),(1199,3416411),(1200,563012083009585200),(1202,2941271),(1204,26391433527334),(1217,563013732679901276),(1218,127007553347719),(1221,508960090113040416),(1223,87421711753366),(1225,1017933374499733618),(1232,100615985488010),(1235,1135026959375073312),(1239,12282224787),(1241,66526963794000),(1249,986341650613927958),(1255,87421443268753),(1257,123709756268691),(1258,136351656902713),(1260,15100797081),(1262,9664323631),(1263,1013397337399746607),(1268,123155906756641),(1270,563016480385097808),(1274,13825605679),(1283,224306882355276),(1286,2039904),(1295,15100797073),(1298,129207382008013),(1299,63228026224662),(1302,123709756686493),(1306,76171182131349938307481675),(1311,8670983144970466771151),(1323,10671595665),(1329,32039412254177976394006534),(1332,87421443293329),(1337,1540350927046377494),(1343,100616656593031),(1349,1302561),(1351,409845160357314579),(1353,416),(1361,931043344219167655751412547668),(1366,120410080428147),(1379,10551947467966671740957),(1381,98416425255046),(1388,109407312994335),(1395,14765744211),(1396,563016480385097760),(1399,1085496716705276043),(1409,936862527852568607),(1414,931039717331005828323848421448),(1425,72540161407888364140945441),(1435,15436726343),(1438,127008761258150),(1440,27506124898062205689487366),(1458,121510733349021),(1464,1085496717980852429),(1474,14698537099),(1477,9298240006267967594698),(1478,129207314809039),(1495,2434178864865948489930935166894132),(1499,87421443252359),(1518,13577920662914648899632),(1539,123709890822301),(1546,10671562899),(1555,15100797085),(1562,1040448076048335047),(1569,132506184548448),(1583,131955220553809),(1588,1008919575893114927),(1602,1540279456575709215),(1603,123155906691105),(1607,13825720367),(1615,10671562887),(1619,563003285842821152),(1639,114363102224523),(1651,124258908258418),(1656,134154512908402),(1666,13577348635934797389872),(1682,136354475475033),(1697,1630361895557537869),(1704,15772377295),(1711,123155772538913),(1719,12282224778),(1725,432),(1731,413),(1735,100066162573335),(1743,12282224775),(1747,5111721883152100106344666978459709),(1748,53332220182560),(1763,1842038771873669164),(1790,222654258995218),(1793,100615985537177),(1821,109412398870107956041179215),(1824,9664061471),(1827,1040455772226789511),(1854,75263491412736369298186390),(1904,2039920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1f6c0588a690b35 0x21ac2568a271236 0x213c248802d1086 0x4c0088845103a) (w 0x21144e18a72805b 0x33c692886b0e6e 0x4401681510162 0xac178402d8026)) (q (w 0x153c248827d1316 0x212c2508845109e 0x446cf802d0026 0x1a44009c01b005a) (w 0xae07980088037 0x53406e816b001d 0x44004801702a2 0x6c435891b0026))) (q (q (w 0x3c00b8c68801f 0x3e00880010012 0x270a016c68d0025 0x305400d8d250ac2) (w 0x3ba018c011001e 0x4c69280310d1a 0x440078c150036 0x133c57384a28063)) (q (w 0x207443588a10e6e 0x310a021c68d01de 0x3494018887911b6 0x6c0078c1513aa) (w 0x34a007c0130022 0xc60a88bb70162 0x34944e188db0175 0x143c017816b13aa)))) (q (q (q (w 0x21ac6c3891b0f32 0xbe018814d00b2 0x52018cd250085 0x5340188bb702d6) (w 0x4016802f0a9e 0x4c00785e10022 0x349407740158036 0x2edc317814c805f)) (q (w 0x21ac48d868d005e 0x4c008801b002a 0x35ba007c845001e 0x560078011087e) (w 0x5340b887830041 0x380c287402194ae 0x21ac48d80210fa2 0x4c00886910d1a))) (q (q (w 0x564228015001e 0x10469289c31089 0x5440c180b101a2 0xa5428d8aad007e) (w 0x5400780110002 0x1ec01087d0802b 0x4405880d11a4a 0x544435891b0e6e)) (q (w 0x5434680110036 0xd2007c013001e 0x3c6a8802d0036 0x456581ee802b) (w 0x333c34580b28043 0x3c01080070572 0x1e0088151002a 0x45c28acb04d9))))) (q (q (q (q (w 0x6c1ec82f08043 0xb600780150042 0x153c00c80330571 0x3c00a8001005a) (w 0x275446d8056805b 0x12c01680cb1a4a 0x4405880210036 0x21ac48d8737001e)) (q (w 0x440a88007002a 0xc0028018800f 0xe0008015000e 0x4406a80390011) (w 0x1e009801102a2 0x3494435873714e5 0x4405880d10d22 0x3c00380530026))) (q (q (w 0x367c00881510006 0x4454580110006 0xc4e9802a8007 0x4421f8d6f0022) (w 0x3e3478002800f 0x3c00186930139 0x4401582b30622 0x10404e4013800e)) (q (w 0xa040ef831102a2 0x26bc008800f0012 0x1e00880070026 0x1a009c4ad109d) (w 0x1e0018011184e 0x212a00ac6930005 0x21443e2884912b2 0x287c1c380199082)))) (q (q (q (w 0xc003800f0d2a 0x1f6a00dc0010022 0x4e00a881d0026 0x1d0c3f880870971) (w 0x10ec26f89610162 0x1fcc425815110d6 0xe1c42888491086 0x2c40b78515007a)) (q (w 0x1cdc0298151029a 0x4c00a800f10d6 0x44001801b143e 0x4a003c001000e) (w 0x1e00880071b3e 0x1c00889d90005 0xc02680e88007 0x360068d7a800f))) (q (q (w 0xc5c013400f816e 0x2012008c7db108e 0x124c6d44013800e 0x317a00ac7db108a) (w 0x9454580150d22 0xdc0084015908a 0x21142498015109e 0x4640e87db0002)) (q (w 0x940008a1f13b9 0x2572008c0111082 0x124034401b943e 0x246c3e28a571abe) (w 0x213c24f886b02ca 0x21040128845002a 0x26844ef40158fb6 0x64c42080010502)))))) (q (q (q (q (q (w 0x1a3c00a40218006 0x9c00d8850804f 0x361c3bf88491082 0x4401280150042) (w 0x4600a86950002 0x241a68e470319 0x8d432a83a50272 0xc345c581e903d6)) (q (w 0x144200ac0030a8e 0x174c1af8b3d0352 0x151c470876b0552 0xc1ec80e90002) (w 0x6341b1850a8037 0x85403182a902b2 0x6e00185470036 0x211c42781990961))) (q (q (w 0x863ed881d1096 0x1f6c40e800f108d 0xf640748001100a 0x270a007c0030022) (w 0x363c3ed88450926 0xc00883d901d2 0x15446c87c4804f 0x1f5c402800906c6)) (q (w 0x2e14013893b125e 0x9e00180110002 0x1f6c421815d1419 0x3c0138001100a) (w 0x213c24b8036804f 0x3a440e80270057 0x1f6c001801107b2 0x1dac61a400f801e)))) (q (q (q (w 0x3a400081590a22 0x632013c00307b2 0x1d8c16d81250392 0x9c00283631326) (w 0x3a401b881c800b 0x125c001801107b2 0x27a4349884f0fb6 0x1a54010402d801e)) (q (w 0xf640748001005a 0x27a434980030022 0x270c4d3400f801e 0x1f6c1fd88450ac2) (w 0x1a4c34583d901d2 0x1f6a010c0030022 0x3a440e80210056 0xae001801107b2))) (q (q (w 0x44228d510b59 0xc4c6bd402d8006 0xf64074881d109e 0x1f6c42380010006) (w 0x46008802b0042 0x440a9814d001d 0xc0068000801f 0x4627e8a24801b)) (q (w 0x32010c3af04f1 0x2074006c847018e 0x281c08988e88057 0x23dc4a18a8f0806) (w 0x214442180c7194e 0xbe40e88451096 0x2c018c001100a 0x6c01740338d16))))) (q (q (q (q (w 0x20140058001004a 0x211c0cc80a4806f 0xc40e8845109e 0xcc01b80010b32) (w 0xbc00040338cca 0x212c0198030805f 0x1a34018c0130016 0xde34880308067)) (q (w 0x214c4308ae910bd 0x2c000806710aa 0x12019c0370066 0xb0c0198b7100c6) (w 0xc400580030a8e 0x201400388050056 0x24b42218a3e800b 0x140018025171a))) (q (q (w 0xc41a3802a8063 0x4c40280050006 0x400d8c8e800b 0x317c59b87208027) (w 0x3544218838f1082 0x13fc26387ed0d1a 0x1a2c42788450922 0x6e0028003015e)) (q (w 0xae32e86f50575 0x10f42ac89651909 0x6143ad8dfd0a8a 0xb4c16a80031b8e) (w 0x31c00081990056 0xc66c3877e8057 0x8141e185cb0679 0x9040188d050bde)))) (q (q (q (w 0x15c4030805b0056 0x210c0008491018e 0x211400988470036 0x212c345884f0b32) (w 0x4e402881d0d1a 0x4f44538a350979 0x1354549895f191e 0xc00080151086)) (q (w 0x140098851190e 0x1a5a00ac691108a 0x22a00dc0150026 0x2459e8029003a) (w 0x8432a82eb069a 0x2bc0a9800f0022 0x1414d8547190e 0xd645a040118006))) (q (q (w 0x1d5447683f307ee 0x31c42088ff13da 0x2614013401d8922 0x742108aef16e2) (w 0x213c00d80111086 0x321c0018547002a 0x140098851103a 0x188c18f4011908a)) (q (w 0x10c421e8a6319e2 0x12ec25e806100b6 0x1aac15e825b027a 0x135443587b50e86) (w 0x941ec8d511086 0x31c00988510b32 0x444238199108a 0xc0008005103a))))))) (q (q (q (q (q (q (w 0x2c8c42840159dc2 0x1440e88450026 0x942108b028027 0x5442784910026) (w 0x321c4228011108e 0x464028005103a 0x202009c71d001d 0x4c0e382cb016a)) (q (w 0x64c13d813b0272 0x42009c00f0006 0x5a200ac0130d26 0x1540cc8571044a) (w 0x44258847109e 0xd1c00780e30006 0x207408f85990016 0x4c00886950a42))) (q (q (w 0x540018005015e 0xc745d74005900a 0xdfc461848f0916 0x173406389c31306) (w 0xc425868b10a2 0x1fcc00288490c9a 0x1c401d400b8d22 0x21446c38c8f0efe)) (q (w 0x211400780030d16 0x1a4400080051092 0x207400688450016 0x2014348868b005e) (w 0x213c13b8c8e8017 0x2074000800b108a 0x2e4028007100a 0x321c0078071191d)))) (q (q (q (w 0x40058003015e 0x339c1cb884a801b 0xaf412d86910c36 0x342a488470332) (w 0x214442280c71092 0x1a2c3da89350d56 0x207400280010006 0x14f4039400d8016)) (q (w 0x39f2008c61b02be 0x1d4c070804505a2 0x4412d81a502b2 0x260c3be83110c46) (w 0x1a444258c8f06fe 0x321c4248153001e 0x1ed43558a930eda 0x3442184d50002))) (q (q (w 0x2bc40e868b10a2 0x211400580050006 0x28c6d3850c8023 0x186c3b589930c46) (w 0x211c0cc82bd04b6 0x3442180110a92 0x1a2c42887b50d56 0x2bc0a9800f108a)) (q (w 0xc0028001190e 0x2014005881d018e 0x4cc31481f2801b 0x14000817909fe) (w 0xc00580af190e 0x1c543168b0c8023 0x350c0ee8dc70ed2 0x19a429e879d0e76))))) (q (q (q (q (w 0xc000854f00f2 0x1832009cd870f32 0x15244238ce70332 0xe3c4d9836b0026) (w 0x133426784f916ca 0x12446428431098e 0x344278849108a 0x1aac549876d018e)) (q (w 0x1400087b5126a 0x214400180af103a 0x3e2008c00b0022 0x15bc3ce8aa30732) (w 0x63c0cb856b03ca 0xc6c387990002 0x9040ee89688027 0x14f400982bd057e))) (q (q (w 0x21244258c8f0046 0x10f43aa834f0d56 0xb5400888430866 0x3214218807905a6) (w 0x211424887b5126a 0x31c00280010006 0x1a34006884f103a 0x96c0ba40138cca)) (q (w 0x4c4238199057a 0x43da86ab018e 0x2c0578179103a 0xfb400e40138006) (w 0x4442189ed07e2 0x1d541a7801310a2 0x3442788450922 0x36402800b103a)))) (q (q (q (w 0x2bc006817904c1 0x832008c0030016 0x3c001825705ca 0x5600182608027) (w 0xb9400980750405 0x9ec314800f14fe 0x2bc0028001001a 0x440058c870006)) (q (w 0x4411e80148023 0xc00580af001a 0x2006c6930017 0xf5413740119c82) (w 0x945c2801102fa 0x1400780030002 0x7c64740118016 0x1abc7208ac702fa))) (q (q (w 0x440e884310d6 0x2014008800b001e 0x108c496833a8023 0x10c422188ed0912) (w 0x440578153145a 0x4e000800b0006 0xf9c603824715b1 0x21041c7841f0936)) (q (w 0x1b5c2a18e3b0e76 0xc03581690d96 0x47c40e852101c6 0x212c34788510a9e) (w 0x210c720800f0d2a 0x4c549876d1092 0x2bc40e8005018e 0x400580030022)))))) (q (q (q (q (w 0x10941c38bdc8027 0x23b4244842307e2 0x54c51684310886 0x346c3877f018e) (w 0x2bc34a881d0026 0x4008800b0006 0x1aac19b82bc8017 0xbac4c940118f6a)) (q (w 0x34005801104b6 0x207406380130a92 0x201400280010006 0x22002c805000e) (w 0x151c007894f08be 0x1f12003c003061a 0x211442588510932 0x1c0b8816b0fe6))) (q (q (w 0x1e002800f0d16 0x361c3bf88c70075 0x3c422884910a2 0x9ba005c001000a) (w 0x2a006cb85193e 0x1f12003c0070d16 0x21444218245118e 0x442288491096)) (q (w 0x22005c005001e 0x1b432f4009802e 0x2114427821d04fa 0x1c0018d870e92) (w 0x1d2424880d68023 0x14422884f1b0e 0x3a003c011000e 0x263a008c005118e)))) (q (q (q (w 0xd403484910292 0x21144278d870e92 0x14348868d001e 0x340004007800e) (w 0x1a006c00f0006 0x237a003c0051516 0x213c42587c50816 0x441c38845108e)) (q (w 0x4e00380010d16 0x440e802d13e9 0x1c00980110c9a 0x2a00ac0130d2e) (w 0x62005c0150026 0x441c3800b001a 0x140008013002a 0x22005c0051516))) (q (q (w 0x1400789cf176e 0x4600089f50013 0x1012009c68d0015 0x329c327845d0ebe) (w 0x6641a087b511ee 0x354442788511086 0x207442288470f8a 0x4400485e10002)) (q (w 0xc34885990026 0xd2000c0070016 0x1a44000800d0026 0x58c002800b0022) (w 0x144ec80050012 0x3441084001801e 0x3c00180050002 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h32 h55 h59 h61 h77 h95 h96 h107 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u43 := (R (R (R Z4068 u32 32) u96 96) u107 107)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3964,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1076,Z2021,Z2912⟩,⟨⟨(R Z401 u71 71),Z4155,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1274,(R u43 Z2192 43),Z3222⟩,⟨Z617,(R Z1471 u61 61),Z2368,Z3591⟩,⟨(R Z827 u96 96),(R u98 Z1829 98),(R Z2671 u50 50),Z3828⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4040,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1121 82),Z2047,(R (R Z2964 u123 123) u125 125)⟩,⟨(R Z455 u77 77),(R u82 Z1322 82),Z2243,Z3323⟩,⟨Z674,Z1532,Z2435,Z3683⟩,⟨Z949,Z1881,(R (R Z2722 u55 55) u61 61),Z3864⟩⟩,⟨⟨⟨(R (R Z244 u71 71) u77 77),(R (R Z4067 u32 32) u96 96),(R (R Z244 u71 71) u77 77),(R (R Z244 u71 71) u77 77)⟩,Z1186,(R Z2089 u33 33),Z3001⟩,⟨(R u43 Z528 43),Z1370,Z2307,Z3460⟩,⟨(R u7 Z735 7),(R u63 Z1573 63),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3738⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),Z2767,Z3897⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4113,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1242,(R u34 Z2137 34),(R u128 Z3115 128)⟩,⟨(R Z564 u107 107),Z1423,Z2341,Z3506⟩,⟨Z790,Z1779,Z2624,Z3789⟩,⟨Z1037,(R u7 Z1971 7),Z2859,Z3931⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3971,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z1089 18),Z2029,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z406,Z4160,Z406,Z406⟩,(R Z1285 u81 81),Z2223,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z625,(R (R Z1495 u95 95) u125 125),Z2376,Z3620⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),Z2681,Z3835⟩⟩,⟨⟨⟨Z185,Z4046,Z185,Z185⟩,(R u7 Z1135 7),Z2055,Z2971⟩,⟨Z498,(R u82 Z1329 82),Z2268,Z3328⟩,⟨Z712,Z1536,Z2453,Z3691⟩,⟨Z953,Z1892,Z2745,Z3874⟩⟩,⟨⟨⟨Z287,(R (R Z4074 u32 32) u96 96),Z287,Z287⟩,Z1211,Z2109,(R Z3016 u114 114)⟩,⟨(R u43 Z532 43),(R (R Z1389 u95 95) u123 123),(R (R (R Z2326 u77 77) u111 111) u125 125),Z3467⟩,⟨(R (R (R Z771 u71 71) u77 77) u95 95),(R u98 Z1736 98),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3758⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),(R Z2778 u50 50),Z3908⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4129,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1251,(R u98 Z2152 98),Z3195⟩,⟨Z588,Z1430,Z2345,Z3543⟩,⟨(R Z803 u32 32),(R (R Z1796 u97 97) u107 107),(R (R Z2642 u119 119) u123 123),Z3800⟩,⟨Z1051,(R (R Z2006 u71 71) u111 111),(R (R Z2880 u55 55) u64 64),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3977,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1107 82),Z2039,Z2946⟩,⟨⟨(R u1 Z424 1),Z4164,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1293 18),(R u43 Z2229 43),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z632,Z1500,(R u63 Z2390 63),Z3637⟩,⟨Z922,Z1854,Z2693,Z3847⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4055,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1156,Z2064,(R Z2989 u50 50)⟩,⟨Z512,Z1341,Z2281,Z3339⟩,⟨(R Z720 u77 77),(R Z1549 u96 96),(R Z2460 u64 64),Z3718⟩,⟨Z963,(R Z1900 u97 97),(R (R Z2750 u119 119) u125 125),Z3881⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z4078 u32 32) u96 96),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1218,(R (R Z2116 u97 97) u107 107),Z3086⟩,⟨Z544,Z1394,Z2330,Z3489⟩,⟨(R (R (R (R Z776 u71 71) u77 77) u95 95) u111 111),(R u43 Z1751 43),Z2597,Z3762⟩,⟨(R u82 Z1010 82),(R u98 Z1943 98),Z2783,Z3916⟩⟩,⟨⟨⟨(R u7 Z362 7),Z4135,(R u7 Z362 7),(R u7 Z362 7)⟩,(R Z1260 u17 17),(R u98 Z2161 98),(R (R Z3200 u61 61) u64 64)⟩,⟨Z599,(R Z1446 u96 96),Z2357,Z3560⟩,⟨Z808,(R u34 Z1802 34),Z2652,Z3806⟩,⟨Z1058,Z2011,Z2897,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z4019 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1114 82),Z2043,(R (R Z2959 u123 123) u125 125)⟩,⟨(R u65 Z441 65),(R u18 Z1306 18),Z2235,Z3317⟩,⟨Z638,Z1509,(R u63 Z2398 63),Z3651⟩,⟨Z935,Z1872,Z2700,Z3858⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4061,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2074,Z2994⟩,⟨(R u43 Z519 43),(R Z1364 u59 59),(R Z2297 u61 61),Z3439⟩,⟨Z724,(R u63 Z1568 63),(R u128 Z2481 128),Z3724⟩,⟨Z970,Z1905,Z2756,Z3885⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4109,(R u7 Z310 7),(R u7 Z310 7)⟩,(R Z1234 u96 96),(R u34 Z2125 34),(R (R Z3093 u59 59) u64 64)⟩,⟨(R Z560 u107 107),Z1410,Z2335,Z3496⟩,⟨Z781,(R u43 Z1764 43),(R (R Z2616 u55 55) u59 59),Z3773⟩,⟨Z1023,Z1958,(R Z2800 u114 114),Z3923⟩⟩,⟨⟨⟨Z392,Z4139,Z392,Z392⟩,Z1267,(R u43 Z2174 43),(R u128 Z3216 128)⟩,⟨Z613,Z1455,Z2362,Z3579⟩,⟨Z816,(R u34 Z1815 34),Z2656,Z3816⟩,⟨Z1069,Z2017,(R u128 Z2903 128),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3965,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1081 18),Z2025,Z2920⟩,⟨⟨(R Z402 u71 71),Z4156,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1277,(R (R u43 Z2193 43) u59 59),Z3223⟩,⟨Z621,(R Z1473 u61 61),Z2370,Z3595⟩,⟨(R Z829 u96 96),(R u98 Z1836 98),Z2678,Z3829⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4041,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1126,Z2051,Z2965⟩,⟨Z486,(R u82 Z1323 82),Z2262,Z3324⟩,⟨Z675,Z1533,Z2446,Z3684⟩,⟨Z950,Z1882,(R (R Z2724 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨Z275,(R (R Z4069 u32 32) u96 96),Z275,Z275⟩,Z1189,Z2096,(R Z3012 u114 114)⟩,⟨Z529,Z1375,(R (R Z2323 u111 111) u125 125),Z3462⟩,⟨(R u7 Z738 7),(R u34 Z1719 34),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3739⟩,⟨(R u82 Z997 82),(R u34 Z1917 34),Z2768,Z3902⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4124,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1245,(R u98 Z2145 98),(R Z3121 u123 123)⟩,⟨Z565,Z1424,Z2342,Z3531⟩,⟨Z792,Z1791,Z2630,Z3791⟩,⟨Z1038,(R Z1979 u55 55),Z2871,Z3934⟩⟩⟩,⟨⟨⟨⟨Z88,Z3972,Z88,Z88⟩,(R u18 Z1094 18),Z2031,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z420 1),Z4161,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1286 u81 81),(R u43 Z2224 43),(R u128 (R u127 Z3291 127) 128)⟩,⟨Z628,(R (R (R Z1496 u77 77) u95 95) u125 125),Z2380,Z3632⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),Z2682,Z3837⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4048,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u7 Z1141 7),Z2056,Z2972⟩,⟨Z501,(R u82 Z1331 82),Z2269,Z3333⟩,⟨Z713,Z1545,(R Z2456 u64 64),Z3697⟩,⟨Z960,Z1893,(R (R Z2747 u119 119) u125 125),Z3875⟩⟩,⟨⟨⟨Z288,(R (R Z4075 u32 32) u96 96),Z288,Z288⟩,Z1212,(R (R Z2111 u97 97) u107 107),(R Z3017 u114 114)⟩,⟨Z539,(R (R Z1390 u95 95) u123 123),(R (R Z2327 u77 77) u125 125),Z3469⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),(R u98 Z1739 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3759⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),(R Z2779 u50 50),Z3909⟩⟩,⟨⟨⟨Z353,Z4130,Z353,Z353⟩,Z1254,(R u98 Z2154 98),Z3196⟩,⟨Z590,Z1436,Z2348,Z3546⟩,⟨Z804,Z1799,(R (R Z2645 u119 119) u123 123),Z3801⟩,⟨Z1052,(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z2881 u55 55) u64 64),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3979,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1108 82),Z2040,Z2947⟩,⟨⟨(R u1 Z426 1),Z4166,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1297 18),(R u43 Z2230 43),(R u128 (R u127 Z3296 127) 128)⟩,⟨Z633,Z1506,(R u63 Z2392 63),Z3639⟩,⟨Z924,Z1860,(R Z2696 u114 114),Z3848⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4056,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1176 u71 71) u95 95),(R u43 Z2065 43),(R Z2990 u50 50)⟩,⟨Z513,Z1344,Z2283,Z3341⟩,⟨(R Z721 u77 77),(R Z1550 u96 96),(R u128 Z2475 128),Z3719⟩,⟨(R Z964 u81 81),(R Z1901 u97 97),(R (R Z2752 u119 119) u125 125),Z3882⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4104,(R u7 Z307 7),(R u7 Z307 7)⟩,Z1224,Z2117,Z3087⟩,⟨Z546,Z1398,Z2331,Z3491⟩,⟨Z777,Z1752,Z2598,Z3763⟩,⟨(R u82 Z1011 82),(R u98 Z1948 98),Z2787,Z3917⟩⟩,⟨⟨⟨(R u7 Z363 7),Z4136,(R u7 Z363 7),(R u7 Z363 7)⟩,Z1262,(R u98 Z2163 98),(R (R Z3201 u61 61) u64 64)⟩,⟨Z600,Z1447,Z2358,Z3561⟩,⟨Z810,(R u34 Z1810 34),Z2653,Z3808⟩,⟨Z1063,Z2013,(R u128 Z2899 128),(R (R Z3946 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4034,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1115 82),Z2044,(R (R Z2960 u123 123) u125 125)⟩,⟨(R u65 Z446 65),(R u18 Z1308 18),Z2239,Z3318⟩,⟨Z640,Z1510,(R u63 (R u43 Z2399 43) 63),Z3661⟩,⟨Z936,(R Z1875 u33 33),Z2706,Z3860⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4062,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u43 Z2076 43),Z2995⟩,⟨(R u43 Z522 43),(R Z1366 u59 59),(R Z2299 u61 61),Z3445⟩,⟨Z725,(R u63 Z1569 63),(R Z2483 u111 111),Z3733⟩,⟨(R u18 Z972 18),(R u34 Z1906 34),Z2757,Z3886⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4110,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1235,(R u34 Z2128 34),(R (R Z3094 u59 59) u64 64)⟩,⟨(R Z561 u107 107),Z1414,Z2336,Z3498⟩,⟨Z782,(R u43 Z1766 43),(R (R Z2619 u55 55) u59 59),Z3774⟩,⟨Z1025,Z1959,(R Z2802 u114 114),(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨⟨Z393,Z4140,Z393,Z393⟩,Z1268,(R u43 Z2179 43),(R u128 Z3217 128)⟩,⟨Z614,Z1464,Z2363,Z3582⟩,⟨Z818,(R u98 Z1826 98),Z2664,Z3817⟩,⟨(R Z1070 u81 81),Z2018,Z2904,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3966 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1083 18),Z2026,Z2922⟩,⟨⟨(R Z403 u71 71),Z4157,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1280,(R (R u43 Z2195 43) u59 59),(R Z3228 u125 125)⟩,⟨Z622,Z1478,Z2374,Z3596⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1837 98),Z2679,Z3830⟩⟩,⟨⟨⟨Z172,Z4044,Z172,Z172⟩,Z1129,Z2052,Z2966⟩,⟨Z495,(R u82 Z1325 82),Z2265,Z3325⟩,⟨Z681,Z1534,Z2448,Z3686⟩,⟨Z951,Z1886,(R (R Z2726 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨Z277,(R (R Z4070 u32 32) u96 96),Z277,Z277⟩,Z1192,Z2097,(R Z3013 u114 114)⟩,⟨(R u43 Z530 43),Z1381,(R (R Z2324 u77 77) u111 111),Z3463⟩,⟨(R u7 Z741 7),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3745⟩,⟨(R u82 Z998 82),(R u34 Z1922 34),Z2773,(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4127,(R u7 Z319 7),(R u7 Z319 7)⟩,Z1247,(R u98 Z2148 98),Z3177⟩,⟨Z575,Z1428,Z2343,Z3539⟩,⟨Z795,(R (R Z1793 u97 97) u107 107),Z2636,Z3794⟩,⟨Z1039,Z1985,Z2872,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3975,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1100,Z2032,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z421 1),Z4162,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1288,(R u43 Z2226 43),(R u128 (R u127 Z3292 127) 128)⟩,⟨Z630,(R (R (R Z1497 u77 77) u95 95) u125 125),(R u63 Z2385 63),Z3633⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1841 98),Z2683,Z3839⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4049,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u7 Z1146 7),Z2060,Z2977⟩,⟨(R Z509 u66 66),(R u82 Z1332 82),(R Z2270 u107 107),Z3335⟩,⟨(R Z718 u77 77),Z1546,(R Z2458 u64 64),Z3706⟩,⟨Z961,Z1894,(R (R Z2748 u119 119) u125 125),Z3878⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4076 u32 32) u96 96),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1214,(R (R Z2112 u97 97) u107 107),Z3071⟩,⟨Z541,(R (R Z1392 u95 95) u123 123),(R (R (R Z2328 u77 77) u111 111) u125 125),Z3473⟩,⟨(R (R (R (R Z774 u71 71) u77 77) u95 95) u111 111),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3760⟩,⟨(R u82 Z1008 82),(R u98 Z1938 98),Z2781,Z3913⟩⟩,⟨⟨⟨(R u7 Z357 7),Z4131,(R u7 Z357 7),(R u7 Z357 7)⟩,(R Z1256 u17 17),(R u98 Z2157 98),(R (R Z3198 u61 61) u64 64)⟩,⟨Z595,Z1440,Z2354,Z3547⟩,⟨Z805,(R u34 Z1800 34),(R (R Z2646 u119 119) u123 123),Z3803⟩,⟨Z1053,(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z2883 u55 55) u64 64),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3980,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1109 82),Z2041,Z2948⟩,⟨⟨(R u65 Z434 65),Z4167,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1299 18),(R u43 Z2231 43),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z634,Z1507,(R u63 (R u43 Z2394 43) 63),Z3641⟩,⟨Z926,Z1866,(R Z2697 u114 114),Z3849⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4059,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1177 u95 95) u119 119),(R u43 Z2067 43),(R Z2991 u50 50)⟩,⟨Z517,Z1355,Z2285,Z3382⟩,⟨(R Z722 u77 77),(R Z1552 u96 96),Z2476,Z3721⟩,⟨(R Z966 u81 81),(R Z1903 u97 97),Z2753,Z3883⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4105,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1227,(R u34 Z2119 34),Z3091⟩,⟨Z550,Z1403,Z2332,Z3493⟩,⟨Z778,(R u43 Z1754 43),Z2610,Z3765⟩,⟨(R u82 Z1012 82),(R u98 Z1949 98),Z2788,Z3918⟩⟩,⟨⟨⟨Z373,Z4137,Z373,Z373⟩,Z1264,Z2166,(R u128 Z3214 128)⟩,⟨Z606,Z1452,Z2359,Z3572⟩,⟨Z812,(R u34 Z1811 34),Z2654,Z3810⟩,⟨Z1064,Z2014,(R u128 Z2900 128),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),(R (R Z4035 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1119 82),Z2045,(R (R Z2961 u123 123) u125 125)⟩,⟨(R u65 Z447 65),(R u82 Z1316 82),Z2240,Z3319⟩,⟨Z643,Z1519,(R u63 (R u43 Z2401 43) 63),Z3670⟩,⟨(R Z940 u17 17),(R Z1877 u33 33),Z2710,Z3861⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4063,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u43 Z2077 43),Z2997⟩,⟨Z524,(R Z1367 u59 59),(R Z2300 u61 61),Z3446⟩,⟨(R u7 Z726 7),(R u63 Z1571 63),Z2488,Z3735⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),Z2761,Z3895⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4111,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1236,(R u34 Z2131 34),(R (R Z3096 u59 59) u64 64)⟩,⟨(R Z562 u107 107),(R Z1415 u32 32),Z2337,Z3500⟩,⟨Z784,(R Z1769 u33 33),(R (R Z2620 u55 55) u59 59),Z3784⟩,⟨Z1027,(R u7 Z1962 7),(R Z2804 u114 114),Z3928⟩⟩,⟨⟨⟨Z399,Z4153,Z399,Z399⟩,Z1271,(R u43 Z2185 43),(R u128 Z3218 128)⟩,⟨Z615,(R Z1469 u61 61),Z2364,Z3585⟩,⟨Z821,(R u98 Z1827 98),Z2665,Z3823⟩,⟨(R Z1072 u81 81),Z2019,(R u128 Z2905 128),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3969,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1087 18),Z2028,Z2932⟩,⟨⟨(R Z404 u71 71),Z4158,(R Z404 u71 71),(R Z404 u71 71)⟩,(R Z1282 u81 81),(R (R u43 Z2196 43) u59 59),(R u63 Z3246 63)⟩,⟨Z624,(R (R Z1494 u77 77) u95 95),Z2375,Z3613⟩,⟨(R u82 Z906 82),(R u98 Z1838 98),Z2680,Z3831⟩⟩,⟨⟨⟨Z184,Z4045,Z184,Z184⟩,(R u7 Z1132 7),Z2053,Z2968⟩,⟨Z497,(R u82 Z1328 82),Z2267,Z3327⟩,⟨Z687,Z1535,Z2450,Z3690⟩,⟨Z952,Z1887,Z2736,Z3873⟩⟩,⟨⟨⟨Z282,(R (R Z4073 u32 32) u96 96),Z282,Z282⟩,(R Z1203 u32 32),Z2100,(R Z3015 u114 114)⟩,⟨(R u43 Z531 43),(R Z1388 u95 95),(R (R (R Z2325 u77 77) u111 111) u125 125),Z3465⟩,⟨Z747,(R u98 Z1735 98),Z2525,Z3756⟩,⟨(R u82 Z999 82),(R u98 Z1932 98),(R Z2776 u50 50),Z3906⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4128,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1248,(R u98 Z2151 98),Z3194⟩,⟨Z584,Z1429,Z2344,Z3540⟩,⟨(R Z798 u32 32),(R (R Z1794 u97 97) u107 107),(R (R Z2641 u119 119) u123 123),Z3799⟩,⟨Z1043,(R (R Z2005 u111 111) u119 119),Z2878,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3976,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1103 82),Z2033,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z423 1),Z4163,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1290 18),(R u43 Z2228 43),(R u128 (R u127 Z3293 127) 128)⟩,⟨Z631,(R (R (R Z1499 u77 77) u95 95) u125 125),(R u63 (R u43 Z2388 43) 63),Z3635⟩,⟨Z917,Z1852,Z2692,Z3840⟩⟩,⟨⟨⟨Z194,(R (R Z4050 u32 32) u96 96),Z194,Z194⟩,(R Z1151 u55 55),Z2063,Z2978⟩,⟨(R Z510 u66 66),Z1337,Z2276,Z3337⟩,⟨(R Z719 u77 77),(R Z1548 u96 96),(R Z2459 u64 64),Z3716⟩,⟨Z962,Z1898,(R Z2749 u119 119),Z3880⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4077 u32 32) u96 96),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1215,(R (R Z2114 u97 97) u107 107),Z3085⟩,⟨Z543,(R (R Z1393 u95 95) u123 123),Z2329,Z3488⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1746,Z2594,Z3761⟩,⟨(R u82 Z1009 82),(R u98 Z1942 98),Z2782,Z3914⟩⟩,⟨⟨⟨(R u7 Z361 7),Z4132,(R u7 Z361 7),(R u7 Z361 7)⟩,(R Z1259 u17 17),(R u98 Z2160 98),(R (R Z3199 u61 61) u64 64)⟩,⟨Z597,(R Z1442 u96 96),Z2356,Z3559⟩,⟨Z807,(R u34 Z1801 34),Z2647,Z3805⟩,⟨Z1057,(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2884 u55 55) u64 64),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4017,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1113 82),Z2042,Z2958⟩,⟨(R u65 Z440 65),(R u18 Z1303 18),(R u43 Z2233 43),(R u128 (R Z3316 u96 96) 128)⟩,⟨Z637,Z1508,(R u63 Z2396 63),Z3642⟩,⟨Z934,Z1867,(R Z2699 u114 114),Z3854⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4060,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1178 u71 71) u119 119),Z2070,Z2992⟩,⟨Z518,(R Z1363 u59 59),Z2294,Z3385⟩,⟨Z723,(R u63 Z1566 63),(R u128 Z2477 128),Z3722⟩,⟨(R Z967 u81 81),(R Z1904 u97 97),Z2755,Z3884⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4108,(R u7 Z309 7),(R u7 Z309 7)⟩,(R Z1230 u96 96),(R u34 Z2122 34),(R (R Z3092 u59 59) u64 64)⟩,⟨Z555,Z1404,Z2333,Z3495⟩,⟨Z779,(R u43 Z1763 43),(R (R Z2615 u55 55) u59 59),Z3771⟩,⟨Z1021,(R u98 Z1950 98),Z2789,Z3919⟩⟩,⟨⟨⟨Z391,Z4138,Z391,Z391⟩,Z1265,(R u43 Z2172 43),(R u128 Z3215 128)⟩,⟨Z612,Z1453,Z2361,Z3575⟩,⟨Z814,(R u34 Z1813 34),Z2655,Z3813⟩,⟨Z1065,Z2016,(R u128 Z2902 128),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4038,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1120 82),Z2046,(R Z2962 u123 123)⟩,⟨(R u65 Z452 65),(R u82 Z1319 82),Z2242,Z3321⟩,⟨Z671,Z1520,(R u63 Z2402 63),Z3680⟩,⟨Z948,Z1880,(R (R Z2721 u55 55) u61 61),Z3863⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4064,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1182,(R u43 Z2080 43),Z2998⟩,⟨(R u43 Z525 43),Z1369,(R Z2302 u61 61),Z3449⟩,⟨(R u7 Z729 7),(R u63 Z1572 63),Z2499,Z3737⟩,⟨(R u18 Z983 18),(R u34 Z1911 34),Z2762,Z3896⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4112,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1239,(R u34 Z2134 34),(R u128 Z3110 128)⟩,⟨(R Z563 u107 107),(R Z1420 u32 32),Z2339,Z3505⟩,⟨Z786,Z1778,Z2623,Z3787⟩,⟨Z1032,(R u7 Z1965 7),(R Z2805 u114 114),Z3930⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4154,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1273,(R (R u43 Z2191 43) u59 59),(R u128 Z3219 128)⟩,⟨Z616,(R Z1470 u61 61),Z2365,Z3589⟩,⟨(R Z826 u96 96),(R u98 Z1828 98),(R Z2670 u50 50),Z3826⟩,⟨(R Z1074 u81 81),Z2020,(R Z2908 u119 119),Z3960⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
