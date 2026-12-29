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
private def s2564255 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 119857371365406) (lf 141838208024582) (lf 141838208024582)) (lf 3154468903) (lf 63227623530515) (lf 1666395641519816754)) (node (node (lf 1220755) (lf 133056342933606) (lf 1220755) (lf 1220755)) (lf 11437260579666835947558) (lf 48934106505241) (lf 1974497)) (node (lf 14698373277) (lf 1745101) (lf 9298167940976811344028) (lf 3260741)) (node (lf 56628003266567) (lf 7315529805) (lf 136904835915977) (lf 3424627))) (node (node (node (lf 614411) (lf 126456051843126) (lf 614411) (lf 614411)) (lf 97318524493969) (lf 981902380739747986) (lf 68727597867093)) (node (lf 30238650343447) (lf 11511025036863824265240) (lf 136903762026649) (lf 3211535)) (node (lf 10478164998020239958036) (lf 117661570236615) (lf 53332555800609) (lf 3342675)) (node (lf 11879653543) (lf 5436465227) (lf 1062978719843958954) (lf 3506557))) (node (node (node (lf 5301985297) (lf 1753174) (lf 5301985297) (lf 5301985297)) (lf 11289920813158069854226) (lf 14832836821) (lf 66528305946681)) (node (lf 118209782161559) (lf 1414163272303001642) (lf 120960977617098) (lf 3260709)) (node (lf 53328528793625) (lf 15638143177) (lf 194620672491619) (lf 3408225)) (node (lf 10994520702001000833034) (lf 62128917192783) (lf 139104396091627) (lf 123154966773776))) (node (node (node (lf 114908697043081) (lf 119861129461846) (lf 114908697043081) (lf 114908697043081)) (lf 7852204085) (lf 119311441649815) (lf 1711436585663037500)) (node (lf 119309428072601) (lf 139100906021021) (lf 123709890978005) (lf 3424567)) (node (lf 123705863938193) (lf 129207314784459) (lf 127008828350631) (lf 3342697)) (node (lf 4094042157) (lf 132505178595473) (lf 1657386792527921232) (lf 86871887822876)))) (node (node (node (node (lf 319495) (lf 131951999451166) (lf 319495) (lf 319495)) (lf 96768768688294) (lf 63228026183699) (lf 134706483585203)) (node (node (lf 14161207443) (lf 136355146301546) (lf 14161207443) (lf 14161207443)) (lf 101717107957927) (lf 66526963769369) (lf 3195139)) (node (lf 14698143883) (lf 56630151028807) (lf 6510338139) (lf 3211591)) (node (lf 127005338443943) (lf 14832738507) (lf 1117024664621220008) (lf 3342709))) (node (node (node (lf 13624254603) (lf 138550679928886) (lf 13624254603) (lf 13624254603)) (lf 132503030800529) (lf 1744981) (lf 139104933028083)) (node (lf 47830836371475) (lf 101717107875993) (lf 9150593986187843240136) (lf 3490077)) (node (lf 14832607389) (lf 5436416071) (lf 12986944728738600517664) (lf 3473751)) (node (lf 12416589993) (lf 114912858300615) (lf 1941613) (lf 3441023))) (node (node (node (lf 3154370567) (lf 1917034) (lf 3154370567) (lf 3154370567)) (lf 133603213615283) (lf 16443416725) (lf 1693419988130136120)) (node (lf 118209782210711) (lf 1548349) (lf 68725987057755) (lf 3211559)) (node (lf 53328528777233) (lf 50033081294923) (lf 15705358563) (lf 3514795)) (node (lf 129204361732267) (lf 53331750395921) (lf 139104127639725) (lf 136349106503696))) (node (node (node (lf 792721505079361672) (lf 123159932829786) (lf 792721505079361672) (lf 792721505079361672)) (lf 12148170901) (lf 118761685926038) (lf 16980549853)) (node (lf 7969822190145161576596) (lf 1135011022027194524) (lf 139103053766869) (lf 3277113)) (node (lf 1008894837687255184) (lf 120410416439435) (lf 127008761233574) (lf 3244397)) (node (lf 11879686315) (lf 123709085524113) (lf 132507057856721) (lf 113260167282716)))) (node (node (node (node (lf 4765048839) (lf 100067235512366) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 133605092925651) (lf 134156727763122)) (node (node (lf 86321931657363) (lf 138554572243056) (lf 86321931657363) (lf 86321931657363)) (lf 101167352135846) (lf 119311441764505) (lf 3326211)) (node (lf 837756402579685514) (lf 56630151012359) (lf 6376087639) (lf 3359055)) (node (lf 126455515512999) (lf 15906513101) (lf 59930564976683) (lf 3424633))) (node (node (node (lf 86321394720907) (lf 119859250413626) (lf 86321394720907) (lf 86321394720907)) (lf 32439284441139) (lf 6241853525) (lf 139104664576181)) (node (lf 47832447049751) (lf 1116994424628740264) (lf 12765570287955625001034) (lf 3490079)) (node (lf 4228112407) (lf 7047159881) (lf 15101305041) (lf 3391835)) (node (lf 15637881001) (lf 13960339654) (lf 68726792478797) (lf 83572547584016))) (node (node (node (lf 9961593097067841011718) (lf 2064508) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 133602945163411) (lf 48934106587159) (lf 136905641107641)) (node (lf 1253401) (lf 68723570860077) (lf 68725718605901) (lf 3309867)) (node (lf 88521357631641) (lf 58829174300683) (lf 57731273482279) (lf 3309923)) (node (lf 129204361715851) (lf 123709085573325) (lf 1135039063399416012) (lf 102264782405656))) (node (node (node (lf 936845490254913672) (lf 136354072559706) (lf 936845490254913672) (lf 936845490254913672)) (lf 16443187381) (lf 1777753) (lf 1139544861982818492)) (node (lf 10671595667) (lf 4228309039) (lf 139103053766813) (lf 3506491)) (node (lf 1482925) (lf 1053955576194228362) (lf 62129454243881) (lf 3375473)) (node (lf 12685025453) (lf 8855446076609906966672) (lf 132506789224625) (lf 128653330300956)))) (node (node (node (node (lf 109962438312073) (lf 113261912113206) (lf 109962438312073) (lf 109962438312073)) (lf 62125695639569) (lf 133605361377491) (lf 68727597867123)) (node (lf 954862087519248530) (lf 1515577) (lf 136903762043081) (lf 3514795)) (node (lf 981886983818330250) (lf 118211393167559) (lf 6376054815) (lf 3490127)) (node (lf 7046766631) (lf 15906480269) (lf 1630361895557480490) (lf 3219847))) (node (node (node (lf 918828892453707914) (lf 131953878499386) (lf 918828892453707914) (lf 918828892453707914)) (lf 32439284424723) (lf 14564368595) (lf 1135043461982617780)) (node (lf 100615582834835) (lf 34638576115755) (lf 121510733439179) (lf 3293473)) (node (lf 18144022470681) (lf 13490512009) (lf 15101206689) (lf 3539291)) (node (lf 32438747504683) (lf 62127843434573) (lf 68726792233005) (lf 102264245534736))) (node (node (node (lf 3288604689) (lf 128656685744206) (lf 3288604689) (lf 3288604689)) (lf 1089973376486105234) (lf 12617996333166656897046) (lf 68727329366109)) (node (lf 119307280507029) (lf 103916399665309) (lf 68725987057741) (lf 3211569)) (node (lf 123705863954585) (lf 12175328519691929477130) (lf 1612345298024710182) (lf 3424615)) (node (lf 1417261) (lf 132505178595529) (lf 1974385) (lf 119856968712216))) (node (node (node (lf 3422740499) (lf 131956428636256) (lf 3422740499) (lf 3422740499)) (lf 31339772796967) (lf 53332287348809) (lf 2072817)) (node (lf 12550643859) (lf 630857) (lf 139103053717661) (lf 3547567)) (node (lf 56628003282983) (lf 5436448843) (lf 66528037642281) (lf 3482023)) (node (lf 15906218125) (lf 50033618231379) (lf 64329148555347) (lf 102265185058846))))) (node (node (node (node (node (lf 1204363) (lf 123155906297886) (lf 1204363) (lf 1204363)) (lf 11142112670088899674150) (lf 63228026216531) (lf 1666395641519685682)) (node (node (lf 12013707411) (lf 136354877866086) (lf 12013707411) (lf 12013707411)) (lf 11437260579666835947542) (lf 66526426882073) (lf 138555110064352)) (node (lf 12550660243) (lf 14228750536) (lf 9298167940976811278492) (lf 3293509)) (node (lf 56628540137479) (lf 5436448781) (lf 136904835915945) (lf 3506547))) (node (node (node (lf 5033517067) (lf 128655075131446) (lf 5033517067) (lf 5033517067)) (lf 132503030849705) (lf 1089988771796639890) (lf 68727597867061)) (node (lf 47830836387863) (lf 11511308765289616048152) (lf 123709622395033) (lf 3244303)) (node (lf 10478164998020239958028) (lf 126457663258823) (lf 53332555735073) (lf 3359063)) (node (lf 12416524455) (lf 5436465223) (lf 129758144315562) (lf 3359103))) (node (node (node (lf 3154370571) (lf 1785946) (lf 3154370571) (lf 3154370571)) (lf 102816619602099) (lf 16443449557) (lf 66527500640313)) (node (lf 100615985488019) (lf 1414164371814629418) (lf 1810525) (lf 3309861)) (node (lf 53328528793617) (lf 14564270217) (lf 194621209362531) (lf 3440993)) (node (lf 10994736874783114616842) (lf 53331750412305) (lf 132507057873101) (lf 126453501706256))) (node (node (node (lf 114910844559501) (lf 128657222615126) (lf 114910844559501) (lf 114910844559501)) (lf 7852236853) (lf 118211661586583) (lf 1711436585662906428)) (node (lf 119309428007049) (lf 139100905971869) (lf 123709890977997) (lf 3473719)) (node (lf 123705863905425) (lf 120410282221707) (lf 127558852821190) (lf 3391851)) (node (lf 7315267629) (lf 132506252353741) (lf 1657386792527921200) (lf 100066027552796)))) (node (node (node (node (lf 581639) (lf 133051511095326) (lf 581639) (lf 581639)) (lf 11812593834) (lf 12470512451469814947858) (lf 133605898215603)) (node (node (lf 1466515) (lf 138554169589866) (lf 1466515) (lf 1466515)) (lf 101717107859607) (lf 103972048106303450790821912) (lf 3227907)) (node (lf 14698373279) (lf 56630687899719) (lf 6510338135) (lf 3342663)) (node (lf 127005875314855) (lf 15906480331) (lf 1925227) (lf 3252619))) (node (node (node (lf 1400971) (lf 1523770) (lf 1400971) (lf 1400971)) (lf 1080961229026328744) (lf 5973385299) (lf 136905641320661)) (node (lf 47832446984211) (lf 136901614297257) (lf 9150593986187708924056) (lf 3359007)) (node (lf 8117414157133615890572) (lf 5973286983) (lf 12986944728738600452128) (lf 3490135)) (node (lf 11879653513) (lf 114363102478534) (lf 68727060930667) (lf 3473791))) (node (node (node (lf 5301854215) (lf 1966192) (lf 5301854215) (lf 5301854215)) (lf 133602810945683) (lf 9003002018649834406036) (lf 1693419987324829752)) (node (lf 819742003801809042) (lf 33539064504349) (lf 53332555816989) (lf 3326247)) (node (lf 53328528744465) (lf 58829979623499) (lf 16242229475) (lf 3539297)) (node (lf 129205167038635) (lf 62128917192777) (lf 130307900154029) (lf 138548129792016))) (node (node (node (lf 936836693155217544) (lf 126458467762266) (lf 936836693155217544) (lf 936836693155217544)) (lf 16443154611) (lf 972895731106496662) (lf 16980549821)) (node (lf 7969822186296669536392) (lf 4228341815) (lf 121510733455517) (lf 3359035)) (node (lf 160532187676712) (lf 129206509461643) (lf 1908841) (lf 3309933)) (node (lf 12684992683) (lf 132505178546321) (lf 16175177937) (lf 117658213859356)))) (node (node (node (node (lf 92919001391241) (lf 1425454) (lf 92919001391241) (lf 92919001391241)) (lf 62125695688749) (lf 118211795902611) (lf 1099011914909499570)) (node (node (lf 117110136283283) (lf 136355683172466) (lf 117110136283283) (lf 117110136283283)) (lf 101167352135830) (lf 123709622509769) (lf 3350935)) (node (lf 981871590655541386) (lf 56630687883271) (lf 6376087631) (lf 3408207)) (node (lf 126456052383911) (lf 14027432077) (lf 1630362445917470794) (lf 3449251))) (node (node (node (lf 112709673787531) (lf 123157785346106) (lf 112709673787531) (lf 112709673787531)) (lf 63225610018867) (lf 7852466261) (lf 134706483601589)) (node (lf 47832446984199) (lf 1116994424494424216) (lf 1558297154291458130) (lf 3522847)) (node (lf 10551960982613844549654) (lf 14027399367) (lf 15101304993) (lf 3440987)) (node (lf 15637749897) (lf 13893189830) (lf 68726792478765) (lf 85771570872336))) (node (node (node (lf 9961593105863934033926) (lf 117661569302606) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 133603213598867) (lf 48934106488855) (lf 16711884985)) (node (lf 48932092846103) (lf 68723570860061) (lf 51133398229021) (lf 3457325)) (node (lf 88521357631633) (lf 58829979607051) (lf 1612345848116297798) (lf 3342691)) (node (lf 129205167022219) (lf 132505178595533) (lf 1135039063399415980) (lf 1245208))) (node (node (node (lf 7674638256168252833928) (lf 138553095848026) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16443220149) (lf 53332287348821) (lf 778303)) (node (lf 10671595659) (lf 4228309023) (lf 123709890928797) (lf 3522875)) (node (lf 12081004712) (lf 1053962173263995018) (lf 66527500755017) (lf 3408241)) (node (lf 11879686285) (lf 8855446076609906933904) (lf 16174948529) (lf 136349911810076)))) (node (node (node (node (lf 1138699) (lf 117659958689846) (lf 1138699) (lf 1138699)) (lf 11215841098488869093392) (lf 120410953375891) (lf 66528306159701)) (node (lf 1237015) (lf 66524279136309) (lf 119311441666201) (lf 3547567)) (node (lf 981886983952547978) (lf 127007486189767) (lf 6375989279) (lf 3244369)) (node (lf 3825606697) (lf 8707854109071898132620) (lf 130307900137643) (lf 3375485))) (node (node (node (lf 2080514059) (lf 136351925076026) (lf 2080514059) (lf 2080514059)) (lf 63225878470707) (lf 14832804051) (lf 2039929)) (node (lf 118207768879251) (lf 11584834534455804051498) (lf 14832853203) (lf 3178789)) (node (lf 18144022470673) (lf 14564335817) (lf 1013430876934635680) (lf 3244381)) (node (lf 32438747488267) (lf 44535523155985) (lf 13429734148749316948012) (lf 1179664))) (node (node (node (lf 5436088337) (lf 131955220676686) (lf 5436088337) (lf 5436088337)) (lf 1482805) (lf 12617996333166656798742) (lf 68727329366077)) (node (lf 101715631349911) (lf 139100906021045) (lf 68725987057693) (lf 3244337)) (node (lf 123705863954577) (lf 120410416455883) (lf 128108608643271) (lf 3457383)) (node (lf 3288703019) (lf 114912858284177) (lf 62129722695761) (lf 123155503644696))) (node (node (node (lf 5570224147) (lf 136354475212896) (lf 5570224147) (lf 5570224147)) (lf 31339772796951) (lf 66526963769431) (lf 2072801)) (node (lf 14698127507) (lf 178126521466952) (lf 139103053652125) (lf 3178821)) (node (lf 56628540153895) (lf 6241755211) (lf 13282196222757367775272) (lf 3506545)) (node (lf 1433647) (lf 63227757764691) (lf 64329148424243) (lf 1294366))))) (node (node (node (node (node (lf 1196170) (lf 126454441230366) (lf 1196170) (lf 1196170)) (lf 97318524510375) (lf 50033618214931) (lf 1666395090623021106)) (node (node (lf 1237139) (lf 138553901154406) (lf 1237139) (lf 1237139)) (lf 11437260579666835849238) (lf 66526963769429) (lf 3162371)) (node (lf 14698143891) (lf 1630279) (lf 9298154428528259072156) (lf 3342661)) (node (lf 10847144907794660253702) (lf 7315628109) (lf 1080992019110232232) (lf 3277173))) (node (node (node (lf 1155211) (lf 131953610063926) (lf 1155211) (lf 1155211)) (lf 132503030849681) (lf 1089990970819895442) (lf 13724918087124272185396)) (node (lf 47832447000599) (lf 101717107974297) (lf 136904298930329) (lf 3162391)) (node (lf 14832378013) (lf 126458200129735) (lf 53332287299617) (lf 3408215)) (node (lf 11342766217) (lf 5302214727) (lf 1062978719843958954) (lf 3383707))) (node (node (node (lf 5301854219) (lf 1835104) (lf 5301854219) (lf 5301854219)) (lf 100617462112403) (lf 14564368533) (lf 1693419988130267224)) (node (lf 118208171532435) (lf 12550824107) (lf 53332555817045) (lf 3326245)) (node (lf 18143888220177) (lf 15638012041) (lf 194621209395299) (lf 3473761)) (node (lf 102816082665643) (lf 62127843434513) (lf 132507057873069) (lf 128652524994576))) (node (node (node (lf 114910844559497) (lf 133055269191766) (lf 114910844559497) (lf 114910844559497)) (lf 12416622771) (lf 118761685926086) (lf 1711436585126035516)) (node (lf 6789122479188201341064) (lf 139100905906333) (lf 139103322218715) (lf 3522871)) (node (lf 1008894837821505688) (lf 129206375243915) (lf 127558852821158) (lf 3457387)) (node (lf 7315365933) (lf 123709085556881) (lf 1657386792527724592) (lf 102265050841116)))) (node (node (node (node (lf 2617434119) (lf 136350046027806) (lf 2617434119) (lf 2617434119)) (lf 11812593830) (lf 12470512453668838203410) (lf 134156727894226)) (node (node (lf 1728659) (lf 133057014022256) (lf 1728659) (lf 1728659)) (lf 100617327796375) (lf 123709622509781) (lf 3260675)) (node (lf 14698373267) (lf 56630687948871) (lf 6510338127) (lf 3162443)) (node (lf 127005875364007) (lf 13758980237) (lf 59930565173323) (lf 3375481))) (node (node (node (lf 1663115) (lf 113262180548666) (lf 1663115) (lf 1663115)) (lf 1080961228892078224) (lf 6241820755) (lf 136905641320629)) (node (lf 30238650327047) (lf 136901614297241) (lf 1794139) (lf 3408159)) (node (lf 1302559) (lf 7047028807) (lf 12986944728738332016672) (lf 3211609)) (node (lf 15637815465) (lf 114363102478534) (lf 62129722712141) (lf 3506559))) (node (node (node (lf 5301985287) (lf 1982578) (lf 5301985287) (lf 5301985287)) (lf 102816619585683) (lf 1761367) (lf 16712114393)) (node (lf 963857191877664914) (lf 68723570860085) (lf 68725718605909) (lf 3162411)) (node (lf 10625473221738958618640) (lf 58829979639883) (lf 16242262243) (lf 3162467)) (node (lf 102816082649227) (lf 62128917192721) (lf 139104396091597) (lf 86871619387416))) (node (node (node (lf 936845489248239752) (lf 128657491050586) (lf 936845489248239752) (lf 936845489248239752)) (lf 12685090997) (lf 118761685827734) (lf 16980484317)) (node (lf 7969822190145161576584) (lf 4228341807) (lf 139103053766861) (lf 3391803)) (node (lf 1417385) (lf 129207314768011) (lf 66528037642343) (lf 3342701)) (node (lf 11611234445) (lf 132506252353681) (lf 16175177905) (lf 119857237147676)))) (node (node (node (node (lf 110511187435657) (lf 102266795671606) (lf 110511187435657) (lf 110511187435657)) (lf 62125695688745) (lf 133605361361107) (lf 133605831098546)) (node (node (lf 99516339658901) (lf 138554706460786) (lf 99516339658901) (lf 99516339658901)) (lf 101167352037526) (lf 136904298930391) (lf 3449251)) (node (lf 981886983952629906) (lf 12027664488512367419398) (lf 6376087583) (lf 3440975)) (node (lf 126456052433063) (lf 15906611405) (lf 1630362445917470762) (lf 3506553))) (node (node (node (lf 95118293082253) (lf 126456320278586) (lf 95118293082253) (lf 95118293082253)) (lf 63225878454323) (lf 7852499029) (lf 1117027414004367540)) (node (lf 84023517546404981246148614) (lf 1531963) (lf 1558297154291458122) (lf 3178785)) (node (lf 10738720918) (lf 14564270279) (lf 123709622460577) (lf 3473755)) (node (lf 8560118009301034123400) (lf 1712209) (lf 68727060930637) (lf 86871082516496))) (node (node (node (lf 1187857) (lf 119860592590926) (lf 1187857) (lf 1187857)) (lf 837769598330101906) (lf 47834326425623) (lf 1121530463204868280)) (node (lf 48932092911641) (lf 68723570810909) (lf 68725718605853) (lf 3440943)) (node (lf 123705863954589) (lf 12175256455500821782538) (lf 1612345848116297766) (lf 3359079)) (node (lf 837765199746654346) (lf 114912858316945) (lf 1135037413930401964) (lf 113259898847256))) (node (node (node (lf 1204243) (lf 126458870415456) (lf 1204243) (lf 1204243)) (lf 9002857885867424759956) (lf 66526426882133) (lf 25636356158)) (node (lf 12550660253) (lf 4228243487) (lf 123709890863261) (lf 3162431)) (node (lf 1368103) (lf 1053962173398212746) (lf 66527500754985) (lf 3441009)) (node (lf 15906250925) (lf 8855446076609772716176) (lf 1085497268139327664) (lf 138548935098396)))) (node (node (node (node (lf 106507) (lf 119858981978166) (lf 106507) (lf 106507)) (lf 97318524526737) (lf 133605092909203) (lf 66528306159669)) (node (lf 17044108140563) (lf 66524279136297) (lf 136903762043033) (lf 3383707)) (node (lf 1286173) (lf 127008023060679) (lf 1843297) (lf 3162451)) (node (lf 7046832169) (lf 1695823) (lf 129758144512202) (lf 3391869))) (node (node (node (lf 3154370577) (lf 138550948364346) (lf 3154370577) (lf 3154370577)) (lf 63225610002451) (lf 16443416787) (lf 66528306077785)) (node (lf 100615985504407) (lf 1414164371881812018) (lf 14832853195) (lf 3195173)) (node (lf 53328528793629) (lf 15638077641) (lf 1859683) (lf 3318163)) (node (lf 58827831894059) (lf 53331750412361) (lf 13429788191944845393964) (lf 113259361976336))) (node (node (node (lf 5436219409) (lf 136353267253326) (lf 5436219409) (lf 5436219409)) (lf 4094074931) (lf 12617996332616565440534) (lf 68727329235005)) (node (lf 119307280507017) (lf 103916399599773) (lf 68725718556701) (lf 3309875)) (node (lf 88521223381137) (lf 129206509478091) (lf 128108608643239) (lf 3506535)) (node (lf 4094009387) (lf 132506252353743) (lf 62129722695729) (lf 136349643374616))) (node (node (node (lf 5570453523) (lf 138553498501216) (lf 5570453523) (lf 5570453523)) (lf 31339772698647) (lf 53332287348761) (lf 2040049)) (node (lf 12550643851) (lf 1679561) (lf 9298167940976811344076) (lf 3195205)) (node (lf 30239724199943) (lf 7315497035) (lf 132506789404873) (lf 3359091)) (node (lf 3288719403) (lf 63228026200147) (lf 63228563054643) (lf 113260301500446))))) (node (node (node (node (node (lf 188423) (lf 128653464518686) (lf 188423) (lf 188423)) (lf 96768768688294) (lf 63227757748243) (lf 134706483716307)) (node (node (lf 12013723795) (lf 131957099724906) (lf 12013723795) (lf 12013723795)) (lf 11437260579116744491030) (lf 66526963769417) (lf 3187075)) (node (lf 12550660235) (lf 47834058006599) (lf 9298167940976408625308) (lf 3162439)) (node (lf 100617059377319) (lf 14027432139) (lf 1117020816129196200) (lf 3309941))) (node (node (node (lf 11476770955) (lf 136351656640566) (lf 11476770955) (lf 11476770955)) (lf 132503030833297) (lf 1089990970954113170) (lf 13724936101522781667380)) (node (lf 30238650327059) (lf 136901614297269) (lf 136903761928345) (lf 3277079)) (node (lf 14832345229) (lf 1646665) (lf 12986944728738600517712) (lf 3424599)) (node (lf 15637749927) (lf 12322848423588720623686) (lf 129207784521898) (lf 3408255))) (node (node (node (lf 5301985291) (lf 1884262) (lf 5301985291) (lf 5301985291)) (lf 133602945179827) (lf 16443482325) (lf 1693419988130267192)) (node (lf 118209782145171) (lf 103366643826858) (lf 53332555817037) (lf 3162407)) (node (lf 53328528777241) (lf 1663051) (lf 133606435250403) (lf 3490145)) (node (lf 96218878664843) (lf 62128917192781) (lf 139104127639757) (lf 131951059927056))) (node (node (node (lf 114910844690577) (lf 138552827412566) (lf 114910844690577) (lf 114910844690577)) (lf 12685058227) (lf 972895731106496662) (lf 16980549869)) (node (lf 7969714099905612644488) (lf 1135011022429913260) (lf 123709890977949) (lf 3211577)) (node (lf 1008894837821505680) (lf 129207314800843) (lf 127558852591782) (lf 3178861)) (node (lf 90673421238059478307651596) (lf 132505178579089) (lf 1657386792259289136) (lf 1277980)))) (node (node (node (node (lf 4764917767) (lf 138549069316126) (lf 4764917767) (lf 4764917767)) (lf 11745444006) (lf 120410953392339) (lf 134156727894194)) (node (node (lf 14161436819) (lf 136355548954736) (lf 14161436819) (lf 14161436819)) (lf 828762948696850582) (lf 136903762043093) (lf 3293443)) (node (lf 14698373259) (lf 47834057990151) (lf 6510338079) (lf 3342667)) (node (lf 100067236446375) (lf 14832771277) (lf 59930565173291) (lf 3408249))) (node (node (node (lf 13624500363) (lf 117660227125306) (lf 13624500363) (lf 13624500363)) (lf 1466419) (lf 7852433491) (lf 139104664576213)) (node (lf 47830836371463) (lf 136901614280857) (lf 51133398278219) (lf 3440927)) (node (lf 2214846487) (lf 5973352521) (lf 15101305049) (lf 3359067)) (node (lf 12416524425) (lf 13960339658) (lf 62129722712109) (lf 3539327))) (node (node (node (lf 5301985311) (lf 2031736) (lf 5301985311) (lf 5301985311)) (lf 133603213631667) (lf 48934106587207) (lf 16712114361)) (node (lf 963870386419851410) (lf 33539064438813) (lf 51133398294557) (lf 3244331)) (node (lf 10625756950164750401552) (lf 50033081278475) (lf 1892455) (lf 3260771)) (node (lf 129205167055019) (lf 101553310987325458780586000) (lf 132507057627309) (lf 100065759117336))) (node (node (node (lf 936845490254913676) (lf 131956025983066) (lf 936845490254913676) (lf 936845490254913676)) (lf 12416622741) (lf 118211594469526) (lf 16980353213)) (node (lf 7969822190145161560200) (lf 4228341791) (lf 121510733389981) (lf 3473723)) (node (lf 1482921) (lf 981897982156300426) (lf 62129454243913) (lf 3285391)) (node (lf 15906218155) (lf 8855446076609906966728) (lf 132507057660081) (lf 123155772080156)))) (node (node (node (node (lf 109962438246537) (lf 1490998) (lf 109962438246537) (lf 109962438246537)) (lf 62125695688721) (lf 133604958691475) (lf 2007157)) (node (node (lf 117108525703317) (lf 138555109113976) (lf 117108525703317) (lf 117108525703317)) (lf 100617260679318) (lf 123709622509721) (lf 3482023)) (node (lf 981886983952629898) (lf 12027736546106405347334) (lf 6376054863) (lf 3457359)) (node (lf 3825541159) (lf 14832738445) (lf 1630362445917274154) (lf 3187075))) (node (node (node (lf 112710479126669) (lf 128655343566906) (lf 112710479126669) (lf 112710479126669)) (lf 63225475784723) (lf 7852433429) (lf 1135041812513849524)) (node (lf 87421443301523) (lf 33539064487979) (lf 1558297154224275530) (lf 3211553)) (node (lf 1318945) (lf 15638012103) (lf 15101272225) (lf 3490139)) (node (lf 1400875) (lf 53331750412365) (lf 68727060930605) (lf 100065222246416))) (node (node (node (lf 5435957261) (lf 123159127523406) (lf 5435957261) (lf 5435957261)) (lf 1089971177462849682) (lf 12617996333166656897094) (lf 2072701)) (node (lf 84122774184073) (lf 68723570745373) (lf 68725987057749) (lf 3522863)) (node (lf 88521357598865) (lf 12175328513094859710474) (lf 1612345848116068390) (lf 3408231)) (node (lf 1053944578930204810) (lf 123709085573321) (lf 1135039063399170220) (lf 117657945423896))) (node (node (node (lf 1543675923) (lf 128657893703776) (lf 1543675923) (lf 1543675923)) (lf 1499191) (lf 48934106603545) (lf 2072825)) (node (lf 14698143901) (lf 11732412989545260630046) (lf 139103322218653) (lf 3350935)) (node (lf 30239724216359) (lf 1679437) (lf 66528037642313) (lf 3457393)) (node (lf 15906349229) (lf 1728595) (lf 1990771) (lf 100066161770526)))) (node (node (node (node (lf 352267) (lf 123157516910646) (lf 352267) (lf 352267)) (lf 132503030849709) (lf 133605361344659) (lf 68727329415253)) (node (lf 17044108140551) (lf 66524279136281) (lf 123709622493337) (lf 3162383)) (node (lf 51131384602653) (lf 127008023109831) (lf 53332555800657) (lf 3293523)) (node (lf 7046897705) (lf 44535523139655) (lf 129758144512170) (lf 3416479))) (node (node (node (lf 5301854225) (lf 1687630) (lf 5301854225) (lf 5301854225)) (lf 63225878437907) (lf 14295916693) (lf 66528306077753)) (node (lf 118208171548823) (lf 1414164371881812010) (lf 14698569931) (lf 3227941)) (node (lf 18144022437905) (lf 14027399305) (lf 63229100089443) (lf 3375457)) (node (lf 58827831861259) (lf 62127843434569) (lf 13429788193594314162220) (lf 119856431841296))) (node (node (node (lf 44533509529617) (lf 138552290541646) (lf 44533509529617) (lf 44533509529617)) (lf 4094107701) (lf 119311441748167) (lf 1711436585663037532)) (node (lf 119307280490633) (lf 139100906021037) (lf 105181121517887267174711324) (lf 3359031)) (node (lf 123705863938201) (lf 113813212455051) (lf 128108608413863) (lf 3309929)) (node (lf 7315234859) (lf 123709085573265) (lf 62129454063665) (lf 138548666662936))) (node (node (node (lf 10134659219) (lf 128658296356966) (lf 10134659219) (lf 10134659219)) (lf 30239992635415) (lf 66526426882121) (lf 2040033)) (node (lf 14698127499) (lf 1745097) (lf 8265136760400524181660) (lf 3227973)) (node (lf 56628540203047) (lf 6241787981) (lf 132506789404841) (lf 3391859)) (node (lf 3288719399) (lf 50033483997203) (lf 1666395641519816786) (lf 117658348077086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x204a44cc41908c9 0x22763dd889b842e 0x227e1e0850d074d 0xd74450c33b0605) (w 0xeba451c3b30762 0xccc1d748a5876a 0xc142a948a78766 0x22ae20e80049153)) (q (w 0xd74181831908ca 0xc1423248ad86d6 0x167429e86070aa6 0x199c4248841115a) (w 0x1e943aa48af8c5e 0x1aae3d286aa9163 0x22ce43a856d10f5 0x1e4245ac3d5075d))) (q (q (w 0x1e4c3ba48b78f26 0x22ee2f388b98f22 0xec245ec5470ac5 0x228c23248bf867a) (w 0x230624d83029147 0x181c2ce835d115a 0x228e31786671146 0x22b63c887930e85)) (q (w 0x231632488c38a5a 0x1cfa463c56d0c89 0x1e8c33a48c98d56 0x1e943c648cb8d3a) (w 0x233e3d2873e919b 0x19d439f87a50f45 0x1e32469c52d11a3 0x231c2a988d59162)))) (q (q (q (w 0x1e9437548d78ada 0x1c0c39e86c28dd7 0x1e3246cc2fb02d6 0x237632488db9196) (w 0x156446fc6970eb5 0xc6c45f856291c3 0x236e46d88c691c7 0x1302466c8cd0dbd)) (q (w 0xa6414948e586ce 0x23a60d3858891cf 0xec2475c4190981 0x23b618c84650676) (w 0xec4477c3871141 0x23ce1c383b091e3 0x1e8c47ac7a50ee1 0x15b433a85e711ef))) (q (q (w 0x23ee1ed830291f3 0x94414948fd87aa 0x158414b48ff8172 0x240e12886151203) (w 0x1aca482c6990f29 0xd9c21046b38d36 0x23ea483c59d0c2a 0x23ee1d983b106ba)) (q (w 0x16f437f878b0ed1 0x73c10745bd85f6 0x242e0bf82029213 0xa4a45dc8bb118d) (w 0x181c2ce490d849e 0x19a433383670982 0x24461da83b0921f 0x19d2489c24f058d))))) (q (q (q (q (w 0x245e34c89158f5a 0xc141d849198d62 0x247604281349237 0xa5a48fc3db0761) (w 0x19d2490c55902ea 0x248e40b882b05d6 0x241c492c08d0c29 0x9441298922920f)) (q (w 0x1a743d18907000a 0x185c42388c70f1a 0x210c28486791096 0x199c2ce836b121e) (w 0x11ec226862f1092 0x19ec4228677109e 0x16741ae830311c6 0x238e31788490cce))) (q (q (w 0x52e1e6814b0a59 0x1d0c0a588fb0f75 0x122446387910d2a 0x228c2b187d3108e) (w 0x238c4208319117e 0x185c2ce835d0606 0x19e4425862f0cce 0x210c2848677109e)) (q (w 0x19ec4228849121e 0x22fe17688129147 0x179c108820d1135 0x5d447d87bb079a) (w 0x1a543aa87750aaa 0x1e343c883050d3a 0x14f430b88c711ae 0xbcc33a47758ada)))) (q (q (q (w 0x1a5440b87fb0f52 0x11a43ac80c1017e 0x122442088af0fa6 0x15b43ba847108f6) (w 0x228c2a38607108e 0x213c48788430a12 0x19dc42288491096 0x1dd6317867b0cf2)) (q (w 0x1e4640b82f30ff5 0x1f4c23480c1017e 0x11c423d84891082 0x142428588609137) (w 0x22be47883b29147 0x1f5c26581510fd5 0x14ac23d848910c2 0x1246bc1370a5a))) (q (q (w 0xf7c1d848e384a6 0x23ee0ad813491e3 0x241e19b855f0b0d 0x1982487c2710c71) (w 0x178a491c623059a 0x11b2493c2150af2 0x1d5219dc3330676 0x87c105475591ea)) (q (w 0x952494c1c911eb 0x57c422492b84ca 0x21142728850925b 0x10e4477492f9086) (w 0x24c63c586fe91df 0x1d02499c18d0ac9 0x4d249ac79d0f3e 0x1d243a34937817e)))))) (q (q (q (q (q (w 0x1c5e3bc87169273 0x1b8238cc7490e31 0x2324295493b8d2a 0x24fe07f8004927b) (w 0x1e94397494181f6 0x1bc24a2c73f1287 0x1e7c37649478d32 0x1cda4a5c6ad1293)) (q (w 0x25044184947928e 0x3e407e8004929b 0x1e6a4a6c94d129f 0x3cc00249519286) (w 0xc0a4aac0f112a7 0xc7c1d5495787ae 0x255e271895692b3 0x23023d4c7a90ce9))) (q (q (w 0xc08a48c18922 0xf441814115822e 0x21024adc83f022f 0x124aec7fb0a32) (w 0x2586082895f8212 0xaf2482c9050c91 0x1e4c3934963845e 0x116c4b2c6af0e4f)) (q (w 0x25a63d2872292cf 0x1fea4b5c93b0d5d 0x214067496d85de 0x1b5e34d86d692df) (w 0x1c52482c9050e55 0x71c10547158e4e 0x25ce0c6829692e3 0x209a276c4ed0605)))) (q (q (q (w 0x25d640f881b08f6 0x1e724bbc9690e7d 0x1a6435849798f3e 0x1408488428d33) (w 0x1ac61fb808d0966 0x5ac37387990d79 0x25f637d82fa92f7 0x1a4e0b586930d89)) (q (w 0x1b161638289041d 0x124bfc02b058d 0x106c2344981839a 0x261608180049307) (w 0xbc44094987820e 0x262e0e785a29313 0x183a4c6c0c90269 0xac00246298c52))) (q (q (w 0x26462a3859e931f 0x14aa4c9c18d0419 0x1e9438849958a16 0x26663cf8730932f) (w 0x2676259899b8e4a 0xec24cfc5470c29 0xc641d849a1863e 0x1a543ac85569347)) (q (w 0x269e2718114934b 0xc0c1af83d1075d 0xda426049a9800a 0x26b60c6820e9357) (w 0x1a04427856d1095 0x100c42649af8cfe 0xbd440949b19086 0x106c4d442f58ff6))))) (q (q (q (q (w 0x15b42ab49a9881e 0x26d629f88069367 0x9a404c49b79016 0x26ee0e6820a9373) (w 0xd740e485cb0b41 0xf4c2e785f4937b 0x124420984688b9f 0x1eb63a487ac937f)) (q (w 0x2e44e0c24d0525 0x1dde34b87769387 0x271601685a30a99 0x1fbc43e84d510d1) (w 0x7ac0fb85a2938f 0x272e1c885d69393 0x273617f830107e9 0x1e0245cc8b90c95))) (q (q (w 0x1e943be47818f26 0x273e3c6864a8efb 0x1e3a4e8c0c50009 0x714105478f92f2) (w 0x27563cb868493a7 0x275e0b580010d76 0x20324ecc4890c91 0x1e7c3bf49db8c32)) (q (w 0x111622280988eff 0x203a4eec343002d 0x1a1400049db93b6 0xccc19246858d0e) (w 0x277e06180048d0f 0x180a4f0c9790ee5 0x233432549e38c32 0x1a1c1d749e5850a)))) (q (q (q (w 0x7a40eb46878766 0x27a61ec830293cf 0x276234dc69b0de5 0x5fc2ac46f3853e) (w 0x27ae375879a93b3 0x169a4f6c36b0765 0xeca4f7c02b005a 0x73c10549f186ce)) (q (w 0x22e645c85e693e7 0x1304276c4e909d9 0x27de01e87c093eb 0x1de43b249f99006) (w 0x82a377c6ef0ecb 0x7ae0f589fb83e2 0xafa4fec1a10415 0x1d8a377c5970dde))) (q (q (w 0x2dc00247638f3e 0x280629f859893ff 0x1bec38ec7970e39 0x1c363cb870c9407) (w 0x6d24abc4e112ad 0x19920dac339066e 0x25844ae4a058b56 0x281e42085111086)) (q (w 0xc0a504c29f109d 0x11bc2348319091a 0xd6c002841b1417 0x1fec28a884306d2) (w 0x14541b48842941b 0x32406387fb000a 0x28464b08842941f 0x146c2898a138ff6))))))) (q (q (q (q (q (q (w 0x284a50bc83f142b 0x12509c5090a1e 0x286e0168a19811a 0x124c50ec31908d9) (w 0x14dc50d8468943f 0x285c5078a0d026a 0x28365038a13108a 0x1d62507c5ab0bc9)) (q (w 0x14e41d747598f26 0x285409a883f141a 0x14244228a070192 0xeca3c9c9611086) (w 0xf5c4ad4a21863e 0x288e1d7895b907e 0xc0a512c83f081e 0x138c1d68a278632))) (q (q (w 0x138c1814a299356 0x28b627084c09457 0x282c517c4e30981 0x28b45148005018e) (w 0x28a4516895a9453 0x14544228843144a 0x20fc3c987fb0a1e 0x1e4e5038a0d142a)) (q (w 0x82a506c2d30fcd 0x64c0d08a258056 0x2744232831f032a 0x28a61ce895b091a) (w 0x1e4c5148469140d 0x14543fd8a07091a 0xe744ad8a2d1086 0x28b622083029453)))) (q (q (q (w 0x28c61c7833b08d2 0x2112519c9610ff5 0xebc5148a139426 0x28d629f88e09453) (w 0x4d2514ca29142d 0xecc2318a378a72 0x145441f87fb075e 0x281c20788430a26)) (q (w 0x288c41f4a299452 0x214250aca151452 0x28545094a238cf6 0x28a65058844942b) (w 0x75c421835d0a12 0x274450d8987020a 0x281c105802f000a 0x2142344a1b942a))) (q (q (w 0x14181848d1473 0x210c4d4836906b6 0x1fec2878515108a 0x64c0b681a11436) (w 0x281c18f8319032a 0x65650b8a150f26 0x20fc246835b0605 0x1fec287851b108a)) (q (w 0x106c2378465018a 0x1e4e0ca8a15140e 0x256c209848d08cd 0x142441f88450762) (w 0x274408288430a26 0x26a60028195140e 0x1fec28a87931085 0xec23c9c0051352))))) (q (q (q (q (w 0x21144d4c83f12b6 0x285e0ca850f0a36 0x119a50dc33b0761 0x143420d88450926) (w 0x274450d883f06de 0xbf417f8a170ff6 0x285450380050f26 0xb450a4195832a)) (q (w 0x5c41164195832a 0x23be477846c8f27 0x80c2aa858f0bc5 0x2856020883e8b1f) (w 0xc0a50bc20f1025 0x205a50dc48d0926 0x28ee14c829f052a 0xb451ec10d0009))) (q (q (w 0x14544c387fa947f 0x46251fca3f1086 0x14dc0aa8469011a 0x210442287fb026a) (w 0x210c28885090a2a 0x25742878a289483 0x12fc1ad89610ff6 0x28a60168a3f1482)) (q (w 0x4d429b84bf08d1 0x1fec42288431082 0x146c28685130a2e 0xa5a514ca29107e) (w 0x5b41594a3f845e 0x290e0de882a9483 0xc0a522c5a31091 0x256c1d64a478876)))) (q (q (q (w 0x292e51483ae9493 0x28ca526c4e11455 0x210c525883f0a36 0x144c1d7883e9497) (w 0x28dc514ca291496 0xf442078a0a9497 0x146c421883f12b6 0x292c3fd895d0a2a)) (q (w 0x27424aeca131452 0x143c509c7fb0212 0xeb2514c95d108a 0xf5c18c84650972) (w 0x138c50d84e10606 0x14fc4244a4b9452 0x146c5094a4f908e 0x284e4ae8a4b107e))) (q (q (w 0x2574525c0850009 0x294401684c094a3 0x292441f4a139426 0xb408487fb0a36) (w 0x103c4ae84631452 0x146c4d44a499426 0x103c52489d10ff6 0x25745148a1308c6)) (q (w 0x284e01683ae9353 0x1dc436a875b0b1d 0x1b8c34e86950d2e 0x15b414286df0dc2) (w 0x163e0bf8673053e 0x274434aca13107d 0x210c28a87fb0a26 0xeca34bc95d1352)))))) (q (q (q (q (q (w 0x1fec4e886d5805a 0x144c41f895d0a2a 0x155a36fc9a91086 0x2112370c5e70eaa) (w 0x1d6e28486e38cfe 0x83a2c7c2170b1d 0x163c4098a298056 0x26c0ca875b109e)) (q (w 0xf7c3dd87d312ba 0x144c41f83dd1096 0x83a2c7c509108a 0x26bc370475b83a2) (w 0x1d6c409889d02fe 0xc7c423858f1092 0xf7442586df060a 0x205c34b83b507be))) (q (q (w 0x1fec06489d1017e 0x142428a883f108a 0x6544d488430a26 0x165a0caca0712ba) (w 0xf5c08b458f8eca 0x1a5e0d18190822f 0x1b8614b86df8526 0x1a7634e879b0cc9)) (q (w 0xbec00089d50df5 0x8c411c89d68df7 0x26a6139863892bb 0x140a4eac24f052d) (w 0x14b2280c5010602 0x1d243bd4503879a 0x292620c8468940f 0x11a2528c4470c19)))) (q (q (q (w 0x1eda529c46f066a 0x12408c811007a 0x110c31c4a55818e 0x4cc464852894af) (w 0x1464051813294b3 0x2976127861494b7 0xa4a52fc5610a95 0x1e7c3564a61848a)) (q (w 0x299630c88dc94c7 0x1e9a533c8d10a51 0xd3c37d4a699332 0x12542344a6b8692) (w 0x1304016837094db 0x9ac304863486e3 0x12c434e872e94df 0x118c230844a8d3b))) (q (q (w 0x29c62d585928e5f 0x6bc539c3390031 0x116c4bb852c94eb 0x29de177813292ef) (w 0x29dc398ca630e61 0x24c438d4a63896a 0x1bea1e7c3cf05f6 0xc0a38dc40507f2)) (q (w 0x12d2498c4a3093e 0x71c0b94a79869a 0x9cc1634a7b800a 0x23242964a7d84d6) (w 0x1224461864a94ff 0x54c48e48c38ada 0x2a0e18f846e9503 0x1842542c4c90969))))) (q (q (q (q (w 0x27f410747758eea 0x2a1e33d82e893fb 0xeba544c7a70ce9 0x25142944a8b868e) (w 0x245c39b4a8d8966 0x1a4437b870e922f 0x1672547c00106ae 0x4d2548c35d0b8e)) (q (w 0x281c3a34a9382ae 0x2a56127860e940f 0x2a5e2b783cb0bc1 0x178253fca7f0265) (w 0x259c0994a998782 0x2a6e17980b112cf 0x2a760c5857f0ac9 0x14a254fc3bd0a59))) (q (q (w 0x6840c84aa18912 0x1d442a285528343 0x19d43d6872a9547 0x29da552c45b0f5b) (w 0x136c53349199232 0x2aa62648a66954f 0x19d43ce879f0f4d 0xbea3d3c65f0f3b)) (q (w 0x1e6c33047058e0a 0x1eae3d586749557 0x149a556c3dd075d 0x1caa3d1c7a3119e) (w 0xbcc552472b8e92 0x74c47148cf8162 0x95400181d4954b 0xb0c34d87ae955f)))) (q (q (q (w 0xdac0024ab18cea 0x2ad63cd865e9567 0x1ebc372c6f90dc9 0xa7c37cc6750506) (w 0xed41d54ab7814a 0x14ea55dc3051573 0x1e843324abd82c6 0x14a43d0c7470e92)) (q (w 0x2b0616982bc957f 0x1192561c6e5050d 0x6441484ac58646 0x2b264a2852a958f) (w 0x189a565c391075d 0x2c40994acd84c2 0x23de47b8674959f 0x169a568c56d0aa5))) (q (q (w 0x62c2b24ad3868e 0x183a56bc58315ab 0xbea56cc62d048e 0x23a42b446ff8dfe) (w 0x1e7c54448e98ac6 0x1e7e15f86ed8dda 0x2a2a56dc36b075d 0xd1c2d14add876a)) (q (w 0x2b861ae83ae95bf 0x28ba571c303022e 0x1cf45514a2f86c2 0x438d868f0ade) (w 0x116c1a78405000e 0x1c44391889f08ae 0x1cfc3a487a50eba 0xc3428585270e8e)))))))) (q (q (q (q (q (q (q (w 0x69c2c247118782 0x1c8e30b86628b0b 0x119423780c10955 0x1c0e38182fa8e8f) (w 0x183430a826b0c71 0x2a8e0f185bc8f4b 0x29aa3d1c7a30ce9 0xbea572c40507f2)) (q (w 0x1d2439b4a039406 0x2b9e05882828e6f 0x2b12225c0970895 0xbc1b74ae9891a) (w 0x4d2575c59f0b3a 0x1bb415e4aed817a 0x19d453484b28ddb 0x2bbe27088e494d3))) (q (q (w 0x227a578c30d074d 0x21c0024af3861a 0x2bde18f846495eb 0x155257ccaf508d1) (w 0x69400c4afb82ea 0x26e604189b895fb 0x29da4dfc0bb137d 0x14245424aff8a2a)) (q (w 0x2b3e1798ace950b 0x269a451c8a311ad 0x142c4bb48d789ea 0x269e2848aa892ef) (w 0x2a3253fc50f14fd 0x6543584a8d8a12 0x1a3e34780008d63 0x2348c6910001)))) (q (q (q (w 0x1a2c00046898d12 0x634680008d17 0x5aa346c6bb02d5 0x1afc0b546bb8d7a) (w 0x1afe360816a8d7b 0x79a0b5c6c302d5 0x1bd417b41e78da6 0x1b0637e82fa85ef)) (q (w 0x19d217dc70105f5 0x1de40f346758f5e 0x1aa63a486a883cf 0x1c1a361c7970e99) (w 0x1e5c34f46d38f2e 0x1a963cb86a48d3f 0x1b32363c7970d8d 0x1e5c17b46cd8f2e))) (q (q (w 0x1a263cc868885ef 0x1b0235dc7990d75 0x1e2c34546c18f32 0x1af63c586bc8d17) (w 0x1d3a37ac78b0dfd 0x1dbc00046fd8ede 0x1afe3b786be8003 0x1ae217dc76f05f5)) (q (w 0x1cf438f46b98e7a 0x1a3e39e868e8dff 0x1b2a380c73d0e05 0x1bdc34846cb8dee) (w 0x1bde0d389068d23 0x2b3a381c43d14dd 0x145453147078a32 0x1cf601589c48e3f))))) (q (q (q (q (w 0x17823a4c519119d 0x11d438046598cb2 0x266425b474d88fe 0xd34578474f9512) (w 0x1c4e4cc87128edf 0x23623bcc32f11b1 0x1b823c5c5730aea 0x23dc2f247978112)) (q (w 0x1ebe1ad83ae8f33 0x1852467c43b14a1 0x1a42483c60f087a 0x12d24e2c0af0152) (w 0x13543328a5192a2 0xc1c37d4a6385a6 0x135453c4a6f861e 0x2b3e1c483ae9553))) (q (q (w 0x1d4a578c08f0841 0xfdc3084b018d22 0x2c16108806e9607 0x2c1e12880c30525) (w 0x11a23ccc5ab0f31 0x1a640994b098182 0x10245354b0b922a 0x1c4e38984b0961b)) (q (w 0x1162587c9510965 0x28c588c4b31336 0x12ca589c4030906 0x1d7258ac7830e6e) (w 0x2c3c3314b178e6e 0x17ec2594b0f85a6 0x175a2fdc6631582 0x2c6e2d38b1983de)))) (q (q (q (w 0x29422c4b1d8b3a 0x2c862d485e0963f 0x1d7a591c09b0269 0x1c043b5475f8e02) (w 0x15022ddc1e50b76 0x56449b476b9602 0x2c3e26a8b0e964b 0x2c9e2db85b511b1)) (q (w 0x178247bc8f70bc1 0xd9c58e4b298b56 0x2cae1fb8468963b 0x12ca2fdc4d50bf5) (w 0x23c3cb4b2d89aa 0x2cbe3c087328f2f 0x102a598c30508dd 0xf043d14b339406))) (q (q (w 0x2cd605f84688f47 0x2cde27c84fb0605 0x12c259cc53d0c09 0x10442254b3b87ee) (w 0x1a4c3b64b3d8c5e 0x179c0cd86468edb 0x16ac32f4b3f8af2 0x119404484249683)) (q (w 0x15f42b14b4388da 0xc742b14b45863a 0x2d162a38b44968f 0x1d425a4c0bf08d9) (w 0x1bfe2a1840b0dfe 0x16725a5c5470f49 0xc742364b4d8a8e 0x2b36566864a969f)))))) (q (q (q (q (q (w 0x2d4631784110c19 0x11b2566cacd0c89 0x18c43074b538182 0xe9a5abc24716ab) (w 0x1a425acc37f06f6 0xe9c0108b5b800e 0x116c03d840c96bb 0x2d743904b5f88ae)) (q (w 0x115c22d807b081a 0x1bd439d84de96c3 0x170c1b0859c89bf 0x130420d893e8e77) (w 0xe9c010835896c7 0x2d9e20d800496cb 0x17842f383851545 0xdec2c94aa38ada))) (q (q (w 0x1a4c3b04b69870a 0x2dae46787a48ec3 0x3aa5a0c6191681 0xcdc2b24b6d9372) (w 0xe245754b6f8ad2 0x4ca5b8c547169a 0x924307493d927a 0x2ec0024b738c62)) (q (w 0x108e046842296eb 0xa4a5bbc301145e 0x1e743314b798116 0x2cee1a38b3a96f7) (w 0x115a5bec0af14d5 0xfdc22b4b7f861a 0x2e0e2da85e09703 0xc745a14b858772)))) (q (q (q (w 0x93c4bf4b8785fe 0x2e2e04d8b2a9713 0x2625c6c24f0521 0x1fe07680ef00fe) (w 0xc0a5c7c2df02e5 0x2c625c8c4ef09d6 0x2c662ce85a7072a 0x1b3e35e86cf0385)) (q (w 0x25f25c9c8d10a55 0x15ea5cacb650e1a 0x1e84295475f8ebe 0x15923d0c4db05a6) (w 0x99412c4b97831e 0x13025ccc297052a 0x2a422e4b9b87ee 0x170c2ce4b9d880e))) (q (q (w 0x12642478302973f 0x2e8e2c085629743 0x149a5a3c581168d 0x22825d2c4d708e6) (w 0x1302450c441071e 0x22c12b44238846 0x1a443874257858e 0x2e745b280450096)) (q (w 0x1b340e04ba7861a 0x1e042ff4ba98d1a 0x15ac2b145ff8f52 0x2eb612682969757) (w 0x3b25d7c1370269 0xff45864bb18026 0x14a44a284b4961b 0x1eb42018b7e928b))))) (q (q (q (q (w 0x93c0e582c68f5b 0x2ece20f861496ff 0x13025dac0a10265 0x2ca25dbc3950716) (w 0x9243084bb98782 0x2bc43074bbb8c5a 0x93c5634af18c1a 0x2ef62a38b46958f)) (q (w 0x108a2fdc2d30bf5 0x2efe58e8b190602 0x158a5e0c367075d 0x10e44724bc3863e) (w 0x108e1ad8422978b 0x7525e3c35d0605 0x14fc2a94bc983de 0x26fc0024bcb860a))) (q (q (w 0x1b6635d86d8979b 0xd5a5e7c3470765 0x23921abc97d0e1a 0x2c7a386c447087a) (w 0x156c1d94b1f88fa 0x2f4e180842297a3 0xc5a5dfc367177d 0x3e22c8457001e)) (q (w 0x2f5617f83191685 0xeaa5e2c4411789 0xd745cf4bd78636 0x2f6649a8662973f) (w 0x14a25edc6190cc5 0x1c2418a48ad915a 0x2f762aa86c10022 0x1c225efca8b0b25)))) (q (q (q (w 0xbfc27f4be18d82 0x15d40bd855497c7 0x22961b388a497cb 0x2f9e38087870c49) (w 0x28b25f4c0bd1525 0x15ac2b34a2d8712 0x245439b84b497d7 0x98c2198be697db)) (q (w 0x1074063846884c7 0x2fc6315860c97df 0x98c32f4bf38822 0xd7445a42638cca) (w 0x2fd61ae83aa916b 0x11a24f4c3d313d1 0xc042544bf7883a 0x2c457f44a985fa))) (q (q (w 0x2fee133825497f3 0x291a5fec3e10761 0x6dc2cc4a478712 0x1c043c34bff8a7a) (w 0x300e0df85989803 0x27b2602c4390849 0x2145414c07863e 0x121c5514c09811a)) (q (w 0x158c1a088e89817 0x303e3958782981b 0xc0a5d1c31b1745 0x281c2f34c118722) (w 0x1162503c3cd0a06 0x23045a44c138806 0x305620184569693 0xec260bc56d0bcd))))))) (q (q (q (q (q (q (w 0x251c15f4c19822e 0x307618c84649837 0x1c4e1a687130edd 0x1e82567cacf0605) (w 0x136c55f4c1f879a 0x22ee2b688ba957f 0x30860ba853d0aa9 0x308e3118621164d)) (q (w 0x175a612c54711d1 0x199e333863902e2 0x82a613c0890009 0x11b2614c5a30bda) (w 0x19ec4ba4c2b892e 0x151c2d34c2d8cee 0x30c61698664985f 0x15e62bb8579164d))) (q (q (w 0x5ca619c3e1075d 0x198a61ac2dd05b2 0x13cc1814c3784c2 0x132c5464c3989ea) (w 0x110c21c860c9877 0x30fe112820a987b 0x30f2620c5ef0415 0x18643224c438a8e)) (q (w 0x311e21c8420988b 0x83a2f9c5f30415 0x744624c9fd0326 0x3054201899c9897) (w 0x2a3e0108a8e933b 0x28aa626c5f714bd 0x279c1074a2b8882 0x18645ec49e7841a)))) (q (q (q (w 0x313e04684c097b3 0x1592628c2250419 0xe1c1b94c538312 0x12dc4cd845698ab) (w 0x167c1c5836e9337 0x30045664c578b4e 0x1bc0d58a729803 0x23542ab4a7380d6)) (q (w 0x31662b688d58c96 0x64a62dc0810255 0x151c58d4c5d834e 0x18b43074b1b969a) (w 0x18f432f4c5f8492 0x318e0c4820898c3 0xc0a632c08b058d 0x5d41074c678636))) (q (q (w 0x31ae0a487e098d3 0x195222fc45f115d 0xd1c1d54c6d8c2e 0x31c61b4800498df) (w 0x11b2639ca4b08d1 0xeba63ac465184e 0x9ac12a4c77871e 0xa4a63cc6150c1a)) (q (w 0x31541d84c7b855a 0xab40b44c558766 0x31fe01589e698fb 0x23bc1d84c81841e) (w 0x320e2d9866091df 0x11bc23483350645 0x1852643c41b190b 0x9ac30a4c898832))))) (q (q (q (q (w 0x1852645c4190c1a 0x322e20c8c8b04aa 0xa524f0c9e11409 0x3840b44c8d831a) (w 0x15a40d3818e991f 0xf843e0418f8ac6 0x169c5e4859c8ac7 0x32464e887d69793)) (q (w 0xc0a649c31f0ad1 0xfdc3024c95863a 0x68c12c8292992f 0x32665cc819102de) (w 0x5e60c0817913ad 0x6061a385a90b45 0xfd25f0cbe10629 0x1dfc30143f5871e))) (q (q (w 0x327636b82029937 0x2a0a64fc23b0501 0x23be18f8a2111de 0x278a22fc43908bd) (w 0x12ac2344ca1845e 0xcee19d89a29947 0xa424d1c9e1141d 0x329614a89e195ea)) (q (w 0xc923c7c78f0cc1 0xb3415d43d987b2 0x4d2653c2eb0462 0x5d451f4ca99496) (w 0x32ae1ef83ae947f 0x169a656c53f0c01 0x1ed2657c59f0716 0x1ef2020c041009e)))) (q (q (q (w 0x10602087fd007a 0x200a4c4c989102d 0x2c422c4cb1809e 0x1fec0a187ba9967) (w 0x136c2944cb5908a 0x32e62e2859e996f 0x1fea65dc02d06dd 0x32fe41f8cbd809e)) (q (w 0x19cc2658ac90969 0x70434786d09593 0x1e0e49c87829983 0x2a32661c47b1519) (w 0x10ec2124cc58806 0x294450244bb8976 0x191a528c673069a 0x7140b9478f8f1e))) (q (q (w 0xa9415486c5198f 0x1e444b6882b05ea 0x332610782f48d8b 0x1e3e2d5856d0f1d) (w 0x332e3078907121d 0x331c0b989fb0d89 0x1e4415282a91056 0x2b22362c96d05ea)) (q (w 0x83a666c34d0786 0x205c175882b1302 0x20ac0818ccf9312 0x3346362881705d6) (w 0x11ec669c6811089 0x11c44258b351082 0x1e3432386490ada 0x186429f86010efa)))))) (q (q (q (q (q (w 0x8bc128808f109a 0x213c42386c50532 0x2f414b8cd1055a 0xa5a66accd10d8a) (w 0x2f414b4cd78116 0x336e10f820c99b3 0x1f9c30184d51629 0x42c07a884d1086)) (q (w 0x2ad258ac67313aa 0x12cc42589430b56 0x204c4218cdb0992 0x20ac5cc82ed0832) (w 0x210459a83f7162a 0x2f4339847108f6 0x1e3c0a88a0c956b 0x204c66d884b026a))) (q (q (w 0x32b4426478f85da 0x1df43c7882b13aa 0x2f455a86490f1a 0x1f9c60f87ba8efb) (w 0x16ac09b815102ae 0x204c66d884b026a 0x21344ea882b05da 0x2f4339877d0c32)) (q (w 0x2cd407081348efb 0xfdc20188410f1f 0x42c58a884d1086 0x2ad636280bd13aa) (w 0x1df409a81591089 0x213c66a8cd9045e 0xab415480bd02e6 0x1b1414c8cd1054a)))) (q (q (q (w 0xa24665477d908e 0x1864426863b0cae 0xac41328cca962b 0x195c30c884d162a) (w 0x1df40d1858b0a92 0x68c0c94b158c76 0x22b43244c1f8efa 0x2cd426a884108f6)) (q (w 0x56407087e7108a 0xa64339813702a2 0xb5446c48ad8d8a 0x14ac33185750792) (w 0x22dc39f879b0c8e 0x1ccc4a18487090a 0xfdc26a84b3151a 0x22b43f387bb108a))) (q (q (w 0x4dc0a8815702b2 0x2f414c8673026a 0xa940b981d90d8a 0x2c543be8c1f0346) (w 0x22b63628a11108e 0x213c58ac2ad0325 0x1df63be81a3115a 0x68c13282890561)) (q (w 0x261c176882a915b 0x32b60c68c1f9026 0xbac668c9871055 0x32b66568cd5902e) (w 0xb023bec77d0d8a 0x205c2c88297045e 0x20ac17582d30f42 0xd1c1d783b5130e))))) (q (q (q (q (w 0x1cfc34d8943150a 0xb0641f86730e96 0x279c66cc8bf1055 0x3376509898719b7) (w 0xed429582c11421 0x162c339883f19ba 0x42466d42c189b6 0x162c66688430216)) (q (w 0x4dc0ab87bb0582 0x56442281510fce 0x36e3be86c501b6 0x333a160cb6f0641) (w 0x2132666c0bd016e 0x333409a4ccf8c32 0x36e362877d01b6 0x186414b822f1569))) (q (q (w 0xbb441589d5109a 0x2624156884f1026 0x1a0429388448efb 0x1884425878b0702) (w 0x19942b6863d0c46 0x1cfc3cd85550cc6 0x12d439a894311be 0x27242cf83470a7a)) (q (w 0xb240ec884f0ce6 0x1f9c26a884703ee 0x32b408580f51086 0x1df40ba8289058e) (w 0x5cc0e582ad0d8a 0xbb441582a9054a 0x36c42489891026 0x18f608288428217)))) (q (q (q (w 0x151c2b4477d89aa 0x211c18688409313 0x33362a38564956b 0x5cc17582a5102d) (w 0x7240d48cdb9056 0x3376107820d039e 0x1f9c421877d0969 0x1d7407881050e6e)) (q (w 0xd1c0168555000a 0x167c2d1856d0a7a 0x5cc10f81f51096 0x36c4248673054a) (w 0x32b442381a302ea 0x1df608582050d8a 0xbac13682c71055 0x8143be88170562))) (q (q (w 0x22b442781a30216 0x73c0e48cda8efb 0x32b458a877c99b7 0x68c66d820b0d8a) (w 0x42c06d884919ba 0x36c05e8cd481b7 0x9b416340db8d8a 0x19dc45682b10217)) (q (w 0x214440b82eb1056 0x33740d18cdb01b6 0x22b604686108efb 0x191c0168617000a) (w 0x152c2aa88b10f1a 0x167c2d1856d0a7a 0x211c10f81f51096 0xa240c68173109e))))))))) (q (q (q (q (q (q (q (q (w 0x82c3be82a5055a 0x33740ba81a319b6 0x68c104477d8532 0x1df460f4b158352) (w 0x261c362477d8d8a 0x33561828568983f 0x5aa66dc8b10aa9 0xdf42f387010432)) (q (w 0x1eec2ca8599079a 0x4d430281570572 0x121c242861d07ee 0x1e3432586471136) (w 0x22c43b1877f0ee2 0x15b429f85550eae 0x11ec23688408433 0xf342ab852d060a))) (q (q (w 0x1e543dd88b11272 0x4dc0ab80e10f1a 0x183c30b81350c8e 0x15242b68219109a) (w 0xa5c0ba818d108e 0x1df442482990ce6 0xab442786c5017a 0xa94154817303b2)) (q (w 0x19ec42282ed1026 0x36c42886791096 0x36c1448c8081b7 0x20ac17688130efa) (w 0x100c66140db983e 0x866470873481c3 0x83c10681a9198d 0x95e16f82568573)))) (q (q (q (w 0x205c1758c1f1055 0x7244f340db81b6 0x17242cf46c5841e 0x42a60fc1c90efb) (w 0xf3442d410b84ca 0x132c3fa485b8786 0x56409a47f58992 0x1e3e05e878e9987)) (q (w 0xa5c66eccad0dc1 0x337e06480050116 0x33860b484950565 0x32414b81350346) (w 0xf545d04ce382e2 0x7b4671806d0566 0x81453a81a302e2 0x32414b818d0646))) (q (q (w 0x230c4254ce3866a 0x1b442783b507c2 0x211c01c8ba1108a 0x4dc45a815b0fa6) (w 0x282c29a8ae099cb 0x3394064846902d2 0x8141918ce303ae 0xa643398cdf031a)) (q (w 0x29d4234833501e2 0xa5c09a808d08de 0x32406d80050116 0x89429b8c8e8a6b) (w 0x31644254ae188d2 0x5cc153884f15c2 0x5d40788299108e 0xc1423484710346))))) (q (q (q (q (w 0xa5c0c6808d08de 0x2b8606481350116 0x2b840b8821d19c1 0x68c07880db0416) (w 0x234234808b052e 0x32409a8535000a 0x14045829719ba 0x32466e45358192)) (q (w 0x30ec29b884495c3 0x1f9c1fb813708e2 0x26bc2ab45379086 0x1ac426a8a2298b3) (w 0x210c62c875d0e6e 0x213c153817298b3 0x30ec0368489043a 0xccc62c884502d2))) (q (q (w 0x11b41828a750646 0x1f9c42188470a6e 0x9407980db0fa6 0x14d409a81370212) (w 0x32141fb81a302ea 0x3241448ae1031a 0x19c29c81688a6f 0x2b8429b8a130416)) (q (w 0x4d4079802b01b6 0x14de14480c90a6a 0x1f6643884890fb1 0xac29b820f19b1) (w 0xbac40b45358a6a 0x1f9253ac82b0a6f 0x150a570c8330996 0xe9a62cc6930ea6)))) (q (q (q (w 0x10746424c8f869a 0x261c29a8a7499bb 0x33862648a8c99bf 0x21ca671c4130605) (w 0x1fb63fa87ed09b6 0x20823fac6731621 0x11140724b118a7e 0x73c62b444581da)) (q (w 0x339630a884c98af 0x169a673c67b1089 0x185c5814ce9839e 0x33ae308884c9607) (w 0x33b617e82ff0a09 0x201a4e3c7ed138d 0x261c3c84cef8b56 0x33ce065846899e3))) (q (q (w 0x33d61f283e90605 0xb1a67bc1ef02e5 0x72465c49fb93f6 0x94412281730a96) (w 0x97c1bf877899f3 0x197c2f081e10336 0x16723bcc5e30cc2 0xfca67dc59f005e)) (q (w 0x14aa1f8c3f105fa 0x15b42f143f38782 0x33fe00a80e699fb 0x1c5622b8715074d) (w 0xc0a088c02d0221 0xc8c5a143eb87d6 0x23de2d588f69a03 0x2002681c1bd0b29)))))) (q (q (q (q (q (w 0xcd445e4d058992 0x160c2b243418682 0x34262c48b969a0f 0x832685c16d0392) (w 0x34360c48565035a 0x952687cccb0525 0x15f41814d11852a 0xb408d4d138b86)) (q (w 0x345e01380389a2b 0x238629f88e10f55 0x1622176c2ed17d9 0x120c3ed433d867a) (w 0x11f443d47db88f6 0x335a3edc7db0fba 0x23c12c47dd8186 0x222a304c26b0c12))) (q (q (w 0x18241494bed869a 0x2342344cd788d2 0x346e2a486149a33 0xa54148808704b1) (w 0x195419b85849a3b 0x11b414a8cd7031a 0x210466f867d0192 0x2114244847d109e)) (q (w 0x12ca66bc4710fa6 0x210c2ab84d5162e 0x1f9c4238961135e 0xc141fb8175031a) (w 0x11b4234829502aa 0x21040648535131a 0x21443e9884f0906 0x1fec66b867b0cfe)))) (q (q (q (w 0xbbc33982b508e2 0x14d615a8cd90a6e 0x23d442785850ca9 0x10fc224802b1136) (w 0x26e40b9800505fe 0x20e23882690106 0xf3433189351329 0x212c30b84db05a6)) (q (w 0x19dc33e865510a2 0x2d24420847b109e 0x5c17e83450672 0x1eec3f3808301d6) (w 0x4dc0ab8151108a 0xa4c0c3818d026a 0x11c440b80bd052a 0xbac29a8cd901b6))) (q (q (w 0xcfc00b4083856a 0x29d405e8cc285d7 0x1fec29a82b50106 0x3043ff408385de) (w 0xcfe0e8820a85df 0x11260d681a70419 0x14d6509802b0be5 0x17ce03388c102d1)) (q (w 0x226e17e8373114d 0x25da49ac1391769 0x6240b94977861a 0x14fc10c84b6932b) (w 0x1d7a10cc673069a 0xce400b475f860e 0x20941e08818962f 0x335e04a80ee976b))))) (q (q (q (q (w 0x347e38280430d21 0x12ea515c4931455 0x145425a44bb811a 0x32ce28c8cb29a43) (w 0x29e2609c5111825 0x124459e4a798a26 0x1dbe289876e967b 0x2aa2596c5151659)) (q (w 0x142c5d24aa98a26 0x2e7628c8b9c974b 0x1eb2589c5111625 0xc343af47ad8a26) (w 0x266e288899a8ebf 0x1d3a38ac5170e29 0x146c5d3474f8a36 0x13e627c8b3c8a37))) (q (q (w 0x3052285c50b163d 0x12645ea4b1f8a22 0xfce28683f28933 0x1e8a456c2531159) (w 0x14444ce47a38a1a 0x1c4e28b8712933b 0x2cf634586a300a5 0x2e9e01684bd06e5)) (q (w 0x18e648386390c1d 0x24125eac3671955 0x30ea482cb1f0c32 0xc8445e4c158806) (w 0x33160418cc49a47 0x3172692c53f0aa9 0x19cc55f4c5d8abe 0x217c1e187ca957f)))) (q (q (q (w 0x2afe1698abe9a4f 0x166c01781ef03ad 0x298a694c3af0416 0x61c0b94a63869a) (w 0x2bf2696c20d1a57 0x1b403782fd02ae 0x7bc0eb80270baa 0x1eea013c20d0416)) (q (w 0x34a4013883f0786 0x54c68b4027876a 0x1c403682fd03da 0x1eec1058587068a) (w 0x1bdc1d8883f0786 0x8341da818d030e 0x211401385f503db 0x14dc33c86810cfa))) (q (q (w 0xad466c896d076a 0x14dc0f68cd2804f 0x7b615a8cd912da 0x1237bc0c314c1) (w 0x2afa68bc20b03a2 0x2a0448e87e7026e 0x211441f83c30f76 0x1a042d48d2910a2)) (q (w 0xed404185f50cf2 0xad466c80271a2e 0x19f40f6402792da 0x2ebc2964027804e) (w 0x25b406180830ce6 0x186467541ed8a6e 0x36c159864904e2 0x61c67c82930532))))))) (q (q (q (q (q (q (w 0xad466c8083031a 0x213c29b896d0186 0x9446678648957f 0x2afc65282970532) (w 0x7b43a188b7011a 0x19e4422884f10a2 0xc04186810cfa 0x9c29b896d0186)) (q (w 0x4dc26480e0804f 0x2474422884f10a2 0x210c340867d0cf2 0x36c33e82b281c3) (w 0x258407041ed960e 0x75c0b881ed109a 0x3364106820b030e 0x14dc4b68003056a))) (q (q (w 0x337c5bc4027804e 0x14dc06180271082 0xf641d9402792da 0x263c10540e1875e) (w 0xad466c802703db 0x140478c84804f 0x22121ecccdf0526 0x11b2324c85f061a)) (q (w 0xdf43884abf8646 0x30c12882968e23 0x15240468d16999f 0x8340c686110c1e) (w 0x71e0e3800499f3 0x29ee123825114f5 0x193c0b98b07038d 0x82c53d8cf90c5a)))) (q (q (q (w 0x25b466c820d030e 0x16520e3c537056a 0x263a53dc8510b56 0x33e64b685370186) (w 0x212415381c902e5 0x22c20182190526 0xac4b080051086 0xc340c3817512da)) (q (w 0x336429b818d108e 0x28d44244219856a 0x30c22d8d170e52 0x19cc18682190136) (w 0x71c426896d0106 0x63442381750416 0xad466c8537041a 0x32401583d8838f))) (q (q (w 0x25b41ce81c71082 0x14dc106818d0416 0xc920e3c2b519b2 0x28d662a82199136) (w 0x337c15381730392 0x2584002808b0526 0x61c0c6896d0056 0x345e15a8cd90a6e)) (q (w 0x324002802f0d0d 0x71c41f8d170186 0x8340c6820b12da 0x71e15a8cd90a6e) (w 0x210a662c4cb1989 0x4140024d1781ee 0x34be4b0896c9a53 0xa4c698c08b03d9))))) (q (q (q (q (w 0x14e44224d3399be 0xec409a83b51146 0x155c182830d107e 0x1e343ca88b11272) (w 0xa64423856d0c96 0xa5c1498175195a 0x34c442780831a5e 0x9c4258d331082)) (q (w 0x25b415a8cd9038e 0x51c3f340278a6e 0x9c06181ec838f 0xad466c896d0a6e) (w 0x15945b78588804f 0x1e561e089768a73 0xa8635d86e70541 0x1b9e442856d112d))) (q (q (w 0x1092451c0c316f1 0x3214236843912c2 0x1ba4bbc18d0192 0xbc0ea4035806a) (w 0x15ea656c59f0b3a 0xc2c38d457b8ec2 0x34c601680048ec3 0x34c24a2c4cb1289)) (q (w 0x5cc4b685370dee 0x9c45f8221043a 0x1844662884c8def 0x1f9c082808d1086) (w 0x1448e8a81026e 0x337c13888411426 0xebc0b986f704ca 0x1eec41f8221043a)))) (q (q (q (w 0xf0445f802712da 0xaca37bc3b5079a 0x68c11681710cfe 0x140458293052e) (w 0x14dc42289df1986 0x2a0637b85d9004e 0x21140ad89df0269 0x2a0637b85371502)) (q (w 0xd0c29d867b19d9 0x1eec110806b0032 0x2f41d7883f078a 0xb408480f3004a) (w 0x1a52662c3b5026a 0x33140ad87bb078a 0xed40138537108a 0x1bde54088bf0dee))) (q (q (w 0x2a063e083c510ad 0x153237bc6f712d9 0xb4c5ed4cc5848e 0x34d61b388a69a67) (w 0x34de2cf8caf0bad 0x2206440856d1125 0x9c10880831175 0x20c45c48938dee)) (q (w 0x22e637b80270422 0x1dec49c814b0dc5 0x36c3e980830ce6 0x5cc45f821d0f76) (w 0x9c0d48537054e 0x212401685a28297 0x84433b8851141e 0x7a400281f50dee)))))) (q (q (q (q (q (w 0x6a429b82a702e6 0x15a20a5c14b004e 0xd3452242c18582 0x19fc63e4569868e) (w 0x52c061813501e2 0x213c1538173043a 0x22fc01385370352 0xdac343414b92da)) (q (w 0x144ef8b789177 0x5c24e8b6c96f3 0x28dc0338169139a 0xcec09a8a1301e6) (w 0xac4fe80c90526 0xb43434a3796f2 0x20fc5bc8a3716db 0x176445f80270a6e))) (q (q (w 0x19dc4284a3792da 0x1dbc4cb8771141e 0x31f637b80270422 0xfdc3f38c3b0dc5) (w 0xf64642813701e6 0x14dc04180c9026a 0x1c442f24d3992da 0x25a43bb8af3163e)) (q (w 0x149c39f8745132e 0x19dc42288510992 0x84404186730cfe 0x31f418686f7004e) (w 0x28dc1ce8d391082 0x26b2388c8430a9e 0x1c444238c8d19f2 0x213c4b088bf0a6e)))) (q (q (q (w 0x12da0a5c14b12da 0x21241fb8711869a 0x7d442085a308de 0x56c41f822d061a) (w 0x14b401688450766 0x228c09b8843000a 0x26cc18281351a5e 0x1dec4a188b11272)) (q (w 0x8142b685e70ee2 0xa544238175030e 0x14dc0418673191a 0x176445f80270422) (w 0x8160a5896d0dee 0x15b414b818d108d 0x6a415988b904ca 0x14dc102829901b6))) (q (q (w 0x52c31d88bf004e 0x1451488be840b 0x25b429b82050186 0x14f4309884c8e8b) (w 0x11642aa83f70bf2 0x179c3b889691162 0x211c449856d0c2e 0x1d140ba818d051a)) (q (w 0x84404186731082 0x52c37b88bf004e 0x14dc10280c90136 0x277c14b414b92da) (w 0x5cc29b8ca504ca 0x52c4258223043e 0x1662102c027117e 0x28a410245f9869a))))) (q (q (q (q (w 0x81645f8537031a 0x210c3f381371591 0x211408280f1026a 0xed41ee800513be) (w 0xecc1d88347005a 0x1bde0a5884b0a6e 0x3cc0b485f301d5 0xa4c5bc813504d2)) (q (w 0x38400b8cdf0192 0xf741d4833307a6 0x5cc11282050a6e 0x52c4258223043e) (w 0x38637b8027117e 0x334c1d4c6731289 0x4d442187e7026e 0x277c1a3810501e2))) (q (q (w 0x38450983af000a 0x212c29b8083107e 0x19e442840e18296 0x20c4ce84d50be7) (w 0x5a237bc14b1096 0x9c430847458d02 0xc3437b884d160e 0x3c442088430fce)) (q (w 0xf641228105011a 0x8144238537000a 0x212c111821f02e6 0xe7401388bf0296) (w 0x1d1409a43d981c2 0x14dc123829301b6 0x88c10f8173044a 0x9c45f814b1096)))) (q (q (q (w 0x25dc17f83228e8b 0x22fc29b8427084a 0x224e18686f68ef7 0x224c45ccc851081) (w 0x1f9c3a2884d0ef6 0x424079820f1086 0x22fc1ec80030056 0x3841ce8205108e)) (q (w 0x1ac430b861287b3 0x214416984d50cc6 0x25e42ac853d16aa 0xa3442688df1332) (w 0x1bdc394872502ea 0x116c10788430fce 0xac08480f3061a 0x26c06489df1082))) (q (q (w 0x20c33980e107b2 0x5cc10288470a6e 0x52c4258223043e 0x9e4b68027117e) (w 0x44a041c1c511e9 0x21406540e1810a 0x8161c585d48297 0xe2e0428191051d)) (q (w 0x1f321ecc0c10525 0x93c66542ef85de 0x175627a8a1a8a6f 0x5ca358c4d51625) (w 0x10f431b46f78486 0x1fcc26a8870887b 0x319401681128c6f 0x1d162b686468e53)))))))) (q (q (q (q (q (q (q (w 0x183236cc6d90435 0x27c348477b8832 0x22fe1fb8b089127 0x25162d38a5f0765) (w 0x2a124b6c9ad0a95 0x19cc550497795be 0x265e26a8a508ce7 0x180a4cec4bd0e51)) (q (w 0xb6c5c74603981e 0x28de3bf86009453 0x294669b81f50b3d 0x83252fc1ad0a71) (w 0x31c1494aa1830e 0x2b7e0c682909593 0x2f6a584c02f075d 0x2c0c331479d8f3a))) (q (q (w 0x1cdc3cd8b038966 0x14a2589c9151196 0xc345b04b8f97b2 0x15e423f864496c3) (w 0x2944f24bd9964e 0xa0a4f2c29f0906 0x2c540b94c0f8476 0x11346484c7d8216)) (q (w 0x32960e28c649923 0x1bba665c2450521 0x21a2377c027037a 0x1f5a66fc857069a) (w 0x208a3ebc0b10142 0x11a267cc815037a 0x9c64f4d2f8136 0x1f3c051881a993f)))) (q (q (q (w 0x122429347cf8fae 0x206e1a385968faf 0x1eaa64ecc9d0ce9 0x2c41424d39804e) (w 0x1bb601386ec9a77 0x1df269ec1cf13f9 0x193c54a477d8396 0x193c30845378a6e)) (q (w 0x3506221890e9a7f 0x2942658ccb110ad 0xa1a2f6c59f0bda 0xe642eb4d438472) (w 0xabc15380ca8733 0x2dc09a4d458006 0x227644e884a9a8f 0x340a6a4c1a90455))) (q (q (w 0x6ac1154d4b8b56 0x18426a6c06f00d6 0x5c45204d4f849e 0x306e60d84b49483) (w 0x35460fc81f500dd 0x19926a9c4d70e01 0x17b410545b98b72 0xf1c5c14d55839e)) (q (w 0x355e48d85569707 0x1c126acc02b14f9 0x169a6adc4d909ae 0x121c54f4d5d86da) (w 0x354e26c8d52953f 0x150a6afc5f71a39 0x63452f4d618ea2 0x612499c9931266))))) (q (q (q (q (w 0x112429c400d801a 0x318429344498aca 0xa7414d869294bf 0x27ee0e689fa98c3) (w 0x178a6b1c3471a41 0x6344844d658cb6 0x35a61b488a69acf 0x634646875b13c1)) (q (w 0x35ae1bf85e093c3 0x16526b6c4cb1725 0x13242954d6f8eca 0x35ce1b38c4e9ae3) (w 0xd9c58e8acb0b39 0x12142438be09597 0x309e1b48c269aeb 0xaca6bbc369075d))) (q (q (w 0x107c3084d798216 0x151c0c48d069af7 0x16ac6b78d389a0f 0x170c1ae85a29afb) (w 0x185448384209aff 0x19942c884b49b03 0x25e44cc8b028b23 0x1ebe1e887ae9607)) (q (w 0x108e18084e30845 0x35c26c1c175040d 0x2b43424d71879a 0x1c19786fa9b0b) (w 0xe0c00e843700ee 0x4cc294852b0cc6 0x24e43cd81230242 0x1bc437586a90d32)))) (q (q (q (w 0x9c16984db057a 0x132449e401d8a1e 0x12ca03bc50f004e 0x55409a41218996) (w 0x229c1fa83ae8247 0xfd60138d6c8707 0xa0221bc39700dd 0x2ac2354c29d02ee)) (q (w 0x29c6c246eb804e 0x35b62a285549563 0x15026c2c4870a4d 0x1a3a6c3c68d0d86) (w 0x1ffa6c4c0490086 0x36240b54d8b8f9e 0x363e2648b029b1b 0x169a6c8c13715d9))) (q (q (w 0x258c6c74d938056 0x1cb42454963804e 0x7d42d1448b8d82 0xf9c1f546c183d2) (w 0xc241de83a687cf 0xd66387870506b2 0x3aa1f5c1b115a9 0x1db42df472d802a)) (q (w 0x2a243b185988edb 0x9b41484ad58a7e 0x9c4654d8f84ce 0x2ece1288bb29b2b) (w 0x210a68ec1871a39 0x21c26cbc851134e 0x274a6ccc8970992 0x13c42f49d3843a)))))) (q (q (q (q (q (w 0x367610688129b37 0x367e108817503fe 0x82a2e5c5cb0b45 0x13c42c4da1843a) (w 0x369618689d89b47 0x204a0e5c1cb0b95 0xf043e345cb997e 0x159a3dec85b0f7a)) (q (w 0x11f43e945678b06 0x13241e188548b07 0x8323e3c5290a5a 0x13245bd485b8352) (w 0x282650487d296f7 0x11343e780a50f99 0x285650a87ba9b4f 0x36a642f804f101d))) (q (q (w 0x20426d5c2211541 0xf43dd4dad8162 0x12ca6d8c7fb1b5f 0x347a6d9c73708a2) (w 0x102421583790092 0x266419784b3096a 0x132c5448b9314ce 0x336e66d873e9a3f)) (q (w 0x299c48a8db31615 0x29662658a589b67 0x1efe3e584c90f7d 0x1fe23e5cd05101d) (w 0x1bb2682c82d009e 0x19e44254db5845e 0x36e60ab8a149b6f 0x36ee43080b11039)))) (q (q (q (w 0x197c33183810b75 0xd611380348b77 0x26646dec3790969 0x36fe2638a891726) (w 0x21843f58d1f10c9 0x219613581728fd7 0x34526e0c01500d5 0x35b26e1c39b18b6)) (q (w 0xaa45d84d6d8d86 0xa9412383d88553 0x36240548b0a9763 0x3941a18b369b8b) (w 0xc4035434381d2 0x372611d86ec9b8f 0x12ca6c2c3bd1b09 0x3a2586c4b5161a))) (q (q (w 0x37362508dcb812e 0x373e11d84030c09 0x6426e8c4c50e09 0x13244364191834a) (w 0xc40024dd39116 0xc145d58a989bab 0x25ee4bd82a29757 0x1c126ebc3fb0df5)) (q (w 0x12409786911b7e 0x1d8422d4dd98086 0x15cc566476188b2 0x1a4426287870e0a) (w 0x2a44d38a671b8a 0x1240218761025e 0x1c9c465878d08f6 0x36f429345738f52))))) (q (q (q (q (w 0x1cfc4cc8573098e 0x15ce23d88cb1512 0xb0a3c3c13d0fcd 0x132c3f34dbd837a) (w 0x376e2658a789b8b 0x5ca6eec353096d 0x5fc6924ddf83d2 0x378e02788069bc3)) (q (w 0x21626f2c47b11b9 0x1d144444de39bc6 0x20ea6f3c87f110e 0x37a641a88390e8a) (w 0x1ece09e81430f65 0x1ece3d98c6b0f69 0x1fba3dac13d14ed 0x5043e94c6b8276))) (q (q (w 0x37ae0518b0a8283 0x21726f6c2e302e5 0x20ea3eac7d50912 0x12243d84def8912) (w 0x14ac3ea83c30f92 0x7bc5a647b18a52 0x122444b41ef985e 0x37bc3e847d58fbe)) (q (w 0x1fce26d87f28fa3 0x37be3f484db10bd 0x14b429484c91a4d 0x1ec426487d49a4f) (w 0x1fce3f988969be3 0x20fa6f8cdf11a4d 0x10d46004df3809e 0x304c4b28afe886b)))) (q (q (q (w 0x37de1e088d29beb 0x1f1a6fcc9cb0b45 0x37c43df88730fb2 0x303423647b18f62) (w 0x14744e38a669be3 0x2244532888c9bf7 0x37c618f8df0911b 0x2bdc5c38c2712b1)) (q (w 0x2f0c60688e9067a 0x1e5c64c4c27863e 0x2236446888e9bfb 0x11b2603cc0714a9) (w 0x232c4e74dff863e 0x11bc19a84aa939f 0x15b44e74e0188d2 0x381613582589c07))) (q (q (w 0x10d2570cae11061 0x236c3c683c70796 0x15b446588d314ce 0x298605c8a60886b) (w 0x11a4074843f1371 0x179a703c0c107b2 0x38262b683cd042e 0x1f22705c3671791)) (q (w 0x281a3e4c85d007e 0x6f45004217842e 0x16ac3d34a01868e 0x3836502886e940f) (w 0x174c2e883911aa1 0x354639f87b08ba3 0xe625d3c389174d 0x7ec44e41f983f2))))))) (q (q (q (q (q (q (w 0x227605f8c908733 0x369a648c21d12e1 0x9c15e4da784ee 0xafe01382be857b) (w 0xaea161c0270585 0x9c17b42bb804e 0x2b060138ac085ef 0x482647c513191d)) (q (w 0x143c3da41218a12 0x145628a8ddc8f6b 0x2a7a49ac2f31269 0x14246b84a9f8a1a) (w 0xe2e045838a9ae3 0x2a6a60dc0271835 0x143c49e45198a32 0x7609e801c8a1f))) (q (q (w 0x1e7a49ec50914b1 0x9c2fd479f804e 0x144628887608bf7 0x347a3b0c50912c5) (w 0x151c30649638a12 0x2a6e1798d3a94b3 0x1aa2607c027181d 0x14346c246a985e2)) (q (w 0xbce1798ae69a3f 0x2dea573c0271b79 0x4f449e45098a12 0x144e2898b0c927b) (w 0x2d821acc50d06b1 0x4f44b1450d8a2e 0x258e5a087c48a2f 0x1662586c5ab10ed)))) (q (q (q (w 0xc144f84b618bfa 0x1304128811096f7 0x13543f24d3b8c2a 0x29943734d859062) (w 0x248c62c46e7939e 0x249e2d58d4b124e 0x1262cc1f71a6d 0x11ec4194dbd849a)) (q (w 0x1b9c440482f905e 0x192447046e7939e 0x2254433888b110a 0x1f04635880290cf) (w 0x1b9c44647b38f66 0x283c3aa85588dcf 0xebc1d983b5060a 0x1c2e38583148eab))) (q (q (w 0x10645178a1b1589 0x22060b78d1c8f83 0x324c6f881a7184d 0x11c4595488d9786) (w 0x309e26a8d329657 0x2dae20c8b6b1a75 0x20ea635c1bd0dd5 0x5d44d9482f905e)) (q (w 0x28fc2ac483b860a 0x11b41fb83050c0a 0x5d44f34a3f88d2 0x34ce1268ac89a3b) (w 0x2b4269dc1430a05 0x2140664ddd860a 0xdac6fc8ada819b 0x28fe29f8a3e9be3))))) (q (q (q (q (w 0x38026fcc2511591 0x94406386110886 0x260a700c41d17de 0x5043fd4983818e) (w 0x1b401881649c1f 0x261c707416580e2 0x93c36f89d49c23 0x86610c83b09c27)) (q (w 0x1f7645186970fb9 0x228e12680c70dc1 0x168c1d781f51395 0x38560e8836b0416) (w 0x2e44e186971759 0x28fe0608a3e9c2f 0x26c060845b1081 0xa5c0478b989c33))) (q (q (w 0x387628e86829c37 0xbd236fc6df1759 0x2bec1074e1f930e 0x19cc29f873f1162) (w 0x210c2d384cb1092 0x3f4087802d0fce 0x2bee525856d039a 0x1cfc23788b11151)) (q (w 0x19cc42083f70a7e 0x132c60a8c3b1092 0xb43f388430b4e 0x15b40e680fd021e) (w 0xf041d8883e8ce7 0x23544618305076a 0x2eb414981750532 0x2bec3398005049a)))) (q (q (q (w 0x19ce70887d30ada 0xa3a454cb6d107d 0x1f9a42dc18710b6 0x43407c8843182a) (w 0x19ce33988469187 0x210400287951151 0x211c04d80c10172 0x14a429f8cda8f2b)) (q (w 0x210c2d384cb1092 0x3f4087802d0fce 0x22a614a81cd02ea 0x1469988c31081) (w 0x36c42387951152 0x22a6423856d0ce6 0x61c0b38c9102e5 0x270c7038243000a))) (q (q (w 0x30406d8293052a 0x122442087d3130e 0x253c28e847108f6 0x364409e87fa9187) (w 0x230c33988a91387 0x152c426894f0fce 0x22a6146820e8ce7 0x5cc0c38b151719)) (q (w 0x73448982db05be 0x2343188d4e85bf 0x334486885b0566 0x261c16f80051c02) (w 0xa4a066c24f0a3a 0x93c06680db0f2a 0x1f4c06d83d8819b 0xace23d84891082)))))) (q (q (q (q (q (w 0xacc06689c31c21 0x253c33987e7049e 0x9c4158e1d1c3e 0xf6c1d640cd9096) (w 0x1f9c49e884285bf 0x19ce00280fd021e 0x1fec04d87d30912 0x5923cac987010a)) (q (w 0x28ec1da81a10322 0x1eec28e8e0311a6 0x1224423856d042e 0x144c388130fa6) (w 0x145c42141658f2a 0x3f408781918fce 0x261c6f587fa8343 0x1f4c0b288a31082))) (q (q (w 0x2e433941659c22 0x3e40c842178136 0x21340d08005021a 0x261c3fd82171c26) (w 0x68442641919026 0x385c06080051c26 0x1fec0c8847b1082 0x1f9a0c8c813130e)) (q (w 0x261c3fd813d129e 0x3340c881648343 0x6463f587fe82cb 0x37420b2c1651095) (w 0x14a434882178796 0x145e244809d0a5a 0x11ec6d982170a59 0x1a4400086a7016a)))) (q (q (q (w 0x1cfc02480430a2e 0x648c88cb1b7e 0x85e048815d01c9 0x2b6c1d68bcb1091) (w 0x10d46fb83b5107e 0x1ea43ac856d11a6 0x17842c68aa28a2f 0x15b425b84b30a3e)) (q (w 0x32622c6c487090a 0x154c2c688430832 0x11b4234830507ee 0x122442087d30182) (w 0x1d6428b847108f6 0x24543d487710e6e 0x211c2b686571196 0x1f9a339c02d0006))) (q (q (w 0x132c3fd86a781e2 0x2122000c0750002 0x210c4728c4f1402 0x37dc261883f0002) (w 0x23432b8a67086a 0x2102000ca890ec6 0x11c423d879588d2 0x21404680010fd7)) (q (w 0x204c13b8673000a 0x1f4a000c8471056 0x4d43f380bd028e 0x19c20a3c13701e6) (w 0x35340f88015166e 0xed42d4806f00d6 0x232c3b888f919fa 0x85410982a08ce7))))) (q (q (q (q (w 0x236c13086170ce6 0x3442b68277139e 0x232c3b88e090f76 0x12ca339c8471026) (w 0x11ec2908841117e 0x245439b867308e2 0x210c09e87e7026e 0x1fec09e87e701fe)) (q (w 0x401281471c1e 0x210420181208ce7 0x2c1c4c687e7109a 0x4c1c5485b81e2) (w 0x216c7078115042e 0xe2e04281371086 0x3ec3c3c7870ff5 0xe2c3dd485b820a))) (q (q (w 0x1dc439b82991c12 0x216c4658915139e 0x14042808d0fd6 0x211c2b680010ce6) (w 0x21437040019026 0x594000438b8116 0x64258e1d019a 0xf2c262869f12f9)) (q (w 0x234c533850300a6 0x596465873f1bee 0xfdc236858d1bb9 0x11c423d87eb1082) (w 0x26c0038dbf02ca 0x232c3b8882b1232 0x1ea43ac89150e6e 0x11b441d8b9882cb)))) (q (q (q (w 0x1f4457f87d88b1b 0x19ce04d80c10f9a 0x211a34fc1d11ab9 0x245c09047cd8a2e) (w 0x1fac1fb87e71086 0x1f3423d88410192 0x1f3601680f30212 0x2e4c1da83c10d29)) (q (w 0x3f43f388430996 0x2c2c1774695821e 0x10642c642ef8136 0x11c423d87eb1082) (w 0x210c3ac809b0a2e 0x1fec0b287a91616 0x1a5400d8003108e 0x33470e86570f9a))) (q (q (w 0x596016800103f6 0x5d43628ccb02e5 0x36ac1d883051366 0xa641da883f0f76) (w 0x380c4698df70a06 0x1ea43ac88cb0e7e 0x11b441d8e1a8a07 0x21040638bef0fd6)) (q (w 0x14281847108f6 0x140e42387a90eb2 0x299c28bcdc51085 0x1c35280b48b1b) (w 0x1ffc6df8b0b12fa 0x1214243846910c2 0x1634238847b0912 0x43407c810304ee)))))))))) (q (q (q (q (q (w 0x14046808500ea 0x33428180cd02ca 0x116205ac1650002 0x2a8a0b2c47b1362) (w 0xf1c29e852716d2 0xfdc2178c010c1a 0x26c70c84590616 0x17dc30b847b0ada)) (q (w 0x2bc46238dca8a07 0x3f43c3458d8c1a 0x59234ace111b22 0x383c32b809b0a06) (w 0x232c3c687710e7e 0x2a243b189150e56 0x140e420847b11b6 0x99c13483430255))) (q (q (w 0xc09b829304b2 0x163212cc7871c1e 0x140c12c82951842 0x380c46d82990c2e) (w 0xc09b884108f6 0x1d642b687871c1e 0x1c4441f42598f52 0xfdc134c8491086)) (q (w 0x14f423783b30b4e 0x5d42ab8555060a 0x383c0608299052a 0x8446c185568687) (w 0x149423685e7060a 0x3041a18e0308e2 0x1dc439b875904b2 0x15b446589150f52)))) (q (q (q (w 0x1e1c07f88471c1e 0x940158695028e 0x27740724259805a 0x239c701434381d2) (w 0x21404687eb108e 0x387412c80050116 0x605a8001019a 0x212a05ac02106ad)) (q (w 0x1ec59940018002 0x299c59584b2819b 0x29aa12cc9150e6e 0x26c12c45038096) (w 0x11c4697458d9616 0x1a9604586e08d2b 0x1fb2000c001109d 0x10e455f46c58cf2))) (q (q (w 0x3052388c42505fe 0x213442087e708f6 0x1f4623d88408f9b 0x4b417a86c50b19) (w 0x1f6606087d28d8b 0x1f4a3ffc9a70be5 0x211c4268849147e 0x1b7e12686de9077)) (q (w 0x214242dc8a30009 0x212245fc84d14ca 0x230e423884d11c2 0x214249ec0271055) (w 0x32433949c3934e 0x27762448c990ce7 0x26c0648919101d 0x280633c8c99107a))))) (q (q (q (w 0x2802388c7111909 0x1a644ee8003134e 0x27760018001122a 0x1682468c8d11a4d) (w 0x7441b583af1882 0x280624487d28b43 0x222a51dc573101d 0x1ffc0004a3f95ce)) (q (w 0x1e46ec47ff99b2 0x1a6c51f880f1232 0x2b6c6cd4a3f8cea 0x2bee46983b5101e) (w 0xcfc1d785ef0b45 0x2a822f7c1d106d6 0x17b419f42238446 0x1e5c30a433f83a2))) (w 0x19222f6c00504a2 0x225458f83050762 0x234c4d3872b076a 0x324c47b122a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9150666050926625431646),(6,10847144907794660253719),(7,6937391252185562137352696987500616),(14,4612122900030191558685),(19,516155),(26,8892267487368991449233),(32,113260302041135),(59,309514329630138465305336471574),(63,534854176828936409132123234440),(65,132503701938349),(90,3911088088881178435656),(102,34457559077345613054541847),(109,12416393279),(112,981871590655582346),(133,102816753819818),(136,914332989542072466),(138,119859250970780),(139,123709286916303),(144,1558298803491717149),(145,123705729720470),(160,83569393541151),(163,824246152312135713),(165,100066162573463),(178,846824134926612198120969920534),(181,222104838832168),(188,31131758528153741401669642),(192,129204025663563),(199,1040455772025569454),(200,329429556983180462975640956334409767051296),(202,95),(208,12550152225),(218,7416487435123968778406),(227,85768416796697),(229,1058458625931436205),(243,128452353101016640017219596),(245,12685009069),(246,11812593810),(247,1094503917571096749),(252,138554573168781),(258,1135037413930393772),(267,55616380669045303061651592),(268,70730646931632093585334410),(273,132503433502889),(299,76473487157030168680571050),(300,532359555190040806048943030304),(305,7707625170669437038695704552898632),(308,12766200861180407038034),(336,2103172047373022330904),(340,65288746528717261354746001),(345,6752310038238331609151),(348,842274847224881318),(349,1414163272303001642),(350,172627352576050),(351,172627352576042),(352,1040455773099507878),(353,172627285393450),(367,932356187030601873),(373,114910240571529),(374,3468402267055859392559),(375,453133812519664054373898780696),(377,11437373169657520209951),(378,11678236735),(379,1751934893287653406),(381,220457719136328),(413,118211393167510),(414,1117024664621293736),(415,1135036313881665675),(416,1094503917571219657),(417,55616786528941771532173456),(427,32039633624114613744893962),(428,67797402372312750923445173886997069834),(440,8634067138824709456076),(449,8855446083207043825808),(453,126456119541907),(460,131951059410991),(468,29319808829433625991970845),(487,29017319088589939268976656),(492,968375087236792473),(499,132505379938449),(501,1040455771153162409),(504,1080987069898670224),(505,12987016787981905813536),(506,29319919523412165397839901),(529,8929237562002467578061),(538,20605488388512722794067303033911885856),(539,8154397742013869195409),(542,1135041812513841332),(546,455616342022563348727372857480),(548,9150666051479267565734),(549,73752592536779443454320793),(559,119311441748175),(581,36271058496239748084465688),(588,9187568539678377894089),(596,1117015867454570701),(605,16242155731),(623,37480131907821365445066780),(630,139103053766856),(636,9335146994218279608473),(640,1135030266232520860),(641,27506161805062804009639954),(644,4612208489316584243260),(645,12618009843415447429145),(646,56831271426894235342291427456484769871),(647,29319845686886377241960470),(648,6936839127603273488371326264623110),(649,104576326562183575608295430),(650,12765628834200420605963),(651,119857237205085),(652,3247018808627060539423),(653,465561775549407417097021457150760446427167),(666,132505044115595),(667,9298253512116429856951),(668,9150666051479267508390),(689,8892339564757392293904),(691,1121523314097201318),(692,1062942976655351883),(697,20106885885986636880410164416496394271),(700,37783396483989687744757812),(701,36271648864101102147436584),(705,83569393999959),(706,1080992019110232231),(710,532343536812241440019163906079),(711,1914089222441615402),(712,7708172341677700133828069851365419),(720,8892389113699142852747),(732,14020088496555383291949),(733,7707625169460437423097580949741640),(734,37480722275689318188646444),(741,13825851550),(743,8892375592454766067885),(744,9298240007368015610001),(746,1013431426757615773),(758,8966153571994233585802),(759,1085496716705521803),(761,1974396),(764,13355924648408021327914),(765,7708172398800109287982643586490397),(767,4280162592940142247998),(769,1544798451580682290),(772,134704335896755),(788,1139547611231699122),(795,9150566931049000927325),(796,9298276039463032750258),(798,10671513690),(804,41875590779837925357122525318017957920),(812,111225787617547597250273360),(819,9150688574425945243852),(825,389324238247520598628920235367629267927064),(826,28991799358),(834,213856219643910),(835,126458200187082),(836,216055242899462),(837,218254266155014),(838,213308745809960),(839,222652312666118),(840,224851335921670),(841,224853617901608),(842,118211593576471),(843,126456253759655),(844,3514655),(845,3547451),(846,309517654286876930768894509116),(847,1058470171944280203),(850,1035928531287326867),(851,10671513628),(852,11437526291494759424041),(853,3383583),(856,309521584070549423607439925273),(857,3547423),(860,3318049),(861,216057524879400),(862,218256548134952),(863,220455571390504),(864,129206173704365),(865,3187043),(866,40047415470680997657067414611837583391),(867,3186983),(869,3350823),(870,3186987),(871,32038452888361113923944458),(873,3187015),(874,13893157003),(875,3547439),(876,1918682085339255078928),(879,8486344547653704138899),(880,1035928531555958934),(881,2039904),(882,3547447),(883,41875712504042078660083253263066447928),(885,51681006338090),(886,51681073520690),(887,3984978645767349035055),(889,13872496542762679066649),(890,218258695880776),(891,842273747646120104),(892,3468267139824309649430),(893,3099395317538511470598),(894,3285347),(895,34458149440711615975153682),(896,222656742391880),(897,136355885244595),(898,224306009833544),(899,1288077325875019807),(901,15052930516600733884422),(902,1103511116020621519),(904,73148498570861901555875986),(905,264950301641537240492568870991),(906,26599578134329822517215302),(907,3481935),(908,3514703),(909,27506272503542194532073478),(910,3187027),(911,27808651491856696322809878),(913,1711502556964552764),(915,3449175),(916,65893947393870761792094364),(917,3514711),(918,65289410679054060817121425),(919,73752592532275843088703636),(920,2842911),(923,3514715),(925,1085496717980950733),(926,133056746512523),(930,13872496542763753201720),(931,614085967264501865862003212471),(932,396364600662482975),(934,1824024375511933004),(935,3357676760020258635807),(938,4198958953514868380447751885160486),(940,3449191),(941,129204361674891),(943,297137346941367964621597106216),(944,1032536902406527520764768780347),(945,3416427),(946,3481963),(949,3911169165215450349574),(950,37480832969660159670714408),(951,100949254004974105169363023),(954,9335146991469098057834),(955,3481969),(956,63145794036037720617211347521329856569),(957,1099011914909573335),(958,1139539913509134509),(959,3416435),(960,3449203),(961,3039585),(963,86871888371745),(965,36573880323514957748928556),(967,7933045809333962793113),(968,12215107647),(969,1080963428250878096),(970,118761349890134),(972,37783101309054662612598832),(974,37783396492988639789695036),(975,51681073520682),(976,309517654397566396361548759069),(977,4169401060405654708286),(978,9298276039463033012434),(979,4612208495364099768382),(980,28186492990),(981,28454928446),(982,34760417753075723381891134),(983,123709756661965),(984,58491143595840572172175143682689450016),(985,1008893188419747873),(986,10551974491763392094230),(990,1080977169931051089),(991,9298140877039728304144),(992,601709891971112877298493800648),(995,7139947984606808248101965163397137),(996,1117005966950203423),(997,9298140884736309698590),(998,73147907995776681591398432),(999,963870386016215063),(1000,117655865139289),(1002,9298275989428407902297),(1003,106389936675054052161749017),(1004,118209782145048),(1005,1117015863091470423),(1006,1035928531287400595),(1013,945838393240854617),(1014,1135026963334570077),(1017,9298275991627162722397),(1018,27808651554922487624491030),(1023,41210733284110241334528196781636517920),(1032,819750799357165599),(1037,1630414672786972714),(1047,9150593984536695742522),(1053,7505377991567892587995547869569048),(1069,8486470650642897944714),(1074,134702188298408),(1075,41875590789774393217032600710933889062),(1088,8929061902373466005673),(1094,74962330121229603585056975),(1097,15089576277628300705802),(1100,1094495120471548102),(1101,1053962173465305226),(1102,968361341193633816),(1103,12322934001327489499206),(1104,14832836817),(1105,8486470650642897944723),(1106,129207314800721),(1107,13893189833),(1108,824257149844930711),(1109,133605092909194),(1110,134156727574675),(1111,119311240388806),(1112,3383655),(1113,9150621011627119288416),(1114,129206509478033),(1115,3449209),(1116,1035943376841785430),(1117,1058472370632253579),(1118,1094503917638443206),(1119,76171255404840551293894712),(1120,119311441690777),(1121,73148646198791157179727910),(1122,299616551934922587820161171488),(1123,13872496542763753201752),(1124,2892063),(1125,27716730942),(1126,3088695),(1127,133605831188693),(1128,5111677294941315121373314363670560),(1129,3579091737048506679328),(1130,36573843430029008950460454),(1131,1013431425952071838),(1132,3099395317540793450536),(1133,36574286196931022201487422),(1134,4464634535077439062072),(1135,3481959),(1136,34760565381074805980643366),(1137,133603213598858),(1138,1058466873409683663),(1139,100617260548153),(1140,9150666051479267770566),(1141,1094495670428688586),(1142,118211594543305),(1143,127008023109782),(1144,123708951281809),(1145,113813212455110),(1146,132502896615594),(1147,37783101309060161110409278),(1148,36574175471425634928410672),(1149,123705729663121),(1150,116562259992721),(1151,1094475876802961555),(1152,8523418188582915293334),(1153,73450766883216111613165715),(1154,309521584070549424160954171448),(1155,133605831123122),(1156,129205167055014),(1157,91277699689437103546294314),(1158,1094477526137757846),(1159,1135043461982617785),(1160,13893156945),(1161,1094478076094898346),(1162,28723363902),(1163,23287545918),(1164,3468267141472033431574),(1165,13960339527),(1166,10738720915),(1167,113812943978641),(1168,108205613165563492789141574),(1169,14020088512500382261301),(1170,133605830836371),(1171,4237642543515028428393852329292736487647207468),(1172,132506923163821),(1173,837771247731761298),(1174,88521223381088),(1175,121504357154906),(1176,123709622419609),(1177,9150666051479267631279),(1178,10551960978765486727193),(1179,118208238706841),(1180,3514721),(1181,3449143),(1182,1523775),(1183,14698127506),(1184,1794205),(1185,3383643),(1186,8929282591400865906855),(1187,2842939),(1188,3416379),(1189,2580767),(1190,10536828986),(1191,1532061),(1192,3121499),(1193,10671595666),(1194,1302685),(1195,1013431426891784399),(1196,1040449725382910154),(1197,123709286916174),(1198,17833685210871661313736710),(1199,14698143890),(1200,1794207),(1201,7707895048851962056212470370631696),(1202,2810143),(1203,232759326963731768409265004566),(1204,3383639),(1205,2547999),(1206,1089995916675768490),(1207,117659959279767),(1208,96768768712843),(1209,1040432131183337622),(1210,9150593984536427307062),(1211,104580791318307593830277211),(1212,3416445),(1213,4427475311459307946008),(1214,213310893555784),(1215,103366643826827),(1216,102816082649234),(1217,986407080079843475),(1218,12550660234),(1219,1532063),(1220,1094503917571063974),(1221,1062978718233223343),(1222,118209782218911),(1223,1400978),(1224,1094504467595583658),(1225,127005875372207),(1226,1040430481714544807),(1227,309519165923762284773838913565),(1228,3416411),(1229,3357703786016606339142),(1230,66800641758581733673123996),(1231,1094503917571162290),(1232,127008023118031),(1233,37783101309053563100954672),(1234,1896072624640409638),(1235,4612122917624927993888),(1236,1135043461982617789),(1237,990912328639307915),(1238,127005875364010),(1239,15100354663),(1240,133055537406035),(1241,13208413754460270542886),(1242,8633787858466026315806),(1243,8929278060856559296542),(1244,116560246309013),(1245,102816149790859),(1246,8670987641972487217325),(1247,118211795427475),(1248,842274297670189203),(1249,9297595912347154104352),(1250,1842020078430904330),(1251,1135030266030686301),(1252,129206173802669),(1253,1135039063399211180),(1254,1080987070167130256),(1255,4464580491881910616120),(1256,118208171532426),(1257,102816082665617),(1258,1094477526070509718),(1259,1918659564040838266886),(1260,13208332681418425950255),(1261,9298275992726473170974),(1262,1520416683449350706218770462419896941180300135362722250784),(1263,100615985488010),(1264,1058472918374604975),(1265,13651153631026661179442),(1266,36573843357957120254591001),(1267,1053944579131490442),(1268,132505379938511),(1269,3121467),(1270,129206509420683),(1271,15772434571),(1272,129207314800838),(1273,129205167063215),(1274,1139531116342493384),(1275,1008885487811026975),(1276,1008893187614048303),(1277,842270998598623371),(1278,11745444009),(1279,87421443301514),(1280,83571004678233),(1281,186372858675272),(1282,14020088508102268911676),(1283,37783212016547850399481918),(1284,136349642858551),(1285,8302003222551797006486),(1286,85770296074299),(1287,13577366650333239574576),(1288,1302618),(1289,13960339595),(1290,13825605679),(1291,11409866798),(1292,1728650),(1293,123709622509772),(1294,972895730905194646),(1295,1013428127551529110),(1296,127008023109834),(1297,1843324),(1298,11812593803),(1299,968390482010407111),(1300,139100906021032),(1301,1013431426891849943),(1302,121510599155912),(1303,1058469622188753101),(1304,995413729243439254),(1305,1794078),(1306,8634112174271495790730),(1307,1878064824006230066),(1308,118761685926035),(1309,2810108974076240937452109613249415555507011631),(1310,14698373258),(1311,23021260190229009940209862686961574469212322521120),(1312,136351858401432),(1313,102261762416683),(1314,129755929460842),(1315,121510196502728),(1316,1094495120471548054),(1317,1237130),(1318,123709890977992),(1319,128658296430691),(1320,9298240006267967250602),(1321,118211594494102),(1322,118209782145162),(1323,1135043461982658740),(1324,1099011915513651410),(1325,10551929457416452956185),(1326,1094498968359362743),(1327,63145469517485573163278127267844948048),(1328,828762948898070675),(1329,309517654766501283884396142621),(1330,37783396492988639521259576),(1331,3579091739248066805792),(1332,423388948615282750),(1333,27506161805062804009533446),(1334,1121520016703504534),(1335,26297235985448724523532298),(1336,13356005721448725102666),(1337,7674741838960152158348),(1338,12483739711),(1339,10551960980964577107990),(1340,1558304301117038671),(1341,13356577678601401155626),(1342,134702725243050),(1343,29319698112933787565547542),(1344,8265069165717538734161),(1345,1040449725517127830),(1346,1558314197057232970),(1347,1013413832088191132),(1348,27918057534),(1349,13960339531),(1350,3579082731499056414752),(1351,3911061066183835009030),(1352,1139539913509298381),(1353,87421443293329),(1354,1099011914909311159),(1355,13577312604388663763017),(1356,13577312604388730871887),(1357,11437373169657520111647),(1358,1085494518957400233),(1359,12987052816778052313120),(1361,61147003124512628533347499552801423432),(1362,1094503914618118315),(1363,37782510954694209008042013),(1364,12765709907790410670109),(1365,1855551773738893372),(1366,132506252337354),(1367,56221766037669437796352171),(1368,1751930493697449994),(1369,129206509461650),(1370,126458199138375),(1371,36573474423075646063656985),(1372,113813011087441),(1373,113813010128967),(1374,8302025743848535433361),(1375,8486475169637231820950),(1376,1414199006430904349),(1377,15975159621249294188566),(1378,8486475169637500305608),(1379,73450729886136926427529384),(1380,968375087236792467),(1381,9298240006267967594703),(1382,931043344219167655751412547668),(1383,995412079841763528),(1384,13208413754460270772294),(1385,129207784259659),(1386,34760565381074806249078826),(1387,1121523315976364201),(1388,1121529913046130869),(1389,129206576603275),(1390,13892198475),(1391,1040432681274720431),(1392,8265123232005697019962),(1393,1058469621718966472),(1394,27506272503543844001349638),(1395,1414189110826254383),(1396,69521536631065378811396296),(1397,8707921672962785788108),(1398,100616052662425),(1399,8670983144970466771151),(1400,9003105606939157643476),(1401,100949475365906288218857546),(1402,12013723786),(1403,1040450275608510671),(1404,972895731106341002),(1405,343043675133647055263012916114257466482720),(1406,109962371203209),(1407,10551947470165694996502),(1408,195164521971718),(1409,1032515441575152629865475956796),(1410,936836693155217457),(1411,1094475876803010707),(1412,114363102224523),(1413,423372451981025302),(1414,8634085101539662078048),(1415,37783211930970660580843549),(1416,8486321992267675230262),(1417,601692660903777071975251820604),(1418,101716571013289),(1419,109412682432649),(1420,9298240006267967611082),(1421,76171292834334579537576138),(1422,76171182131347190535807180),(1423,12618090910408166268998),(1424,1657454962584387664),(1425,10738720791),(1426,123709487833241),(1427,37783101318056363772248104),(1428,13577366650333239771216),(1430,12765709898993713274909),(1431,3039579),(1432,118211594076231),(1434,972895731106177177),(1435,139103053611165),(1436,1666456664415027250),(1437,12766097270135124099163),(1438,2877899250978227568646),(1439,113652604392412726822567977),(1440,114852565094406983399596124),(1441,8929206035155875692742),(1442,8966203116541158547657),(1443,1121523315976626377),(1444,968386083359547545),(1445,76171477315286115515269330),(1446,1094504467595583690),(1447,1040450275608436886),(1448,1139544311555875029),(1449,972895730301067417),(1450,1139544311555596466),(1451,1139544311555612853),(1452,12322848430735546228806),(1453,224851671531530),(1454,1012735900909727103666564030482),(1455,6937420966373282454330931436748870),(1456,109412029908191688335450154),(1457,990912328974811293),(1458,6775141880085588885621298107613254),(1459,120410953375882),(1460,1630361895557636173),(1461,41875712506513727092880381938026922140),(1462,126458200187019),(1463,127008761258150),(1464,73450951463264434129682638),(1465,1139544311555645621),(1466,118207768879242),(1467,8929282601297611768013),(1468,101167351980170),(1469,129207314800711),(1470,1845914700889494800027447644577810),(1471,8966176069101918019757),(1472,12618523257621661278278),(1473,13577366650333038387277),(1474,13577366650333038239821),(1475,8929264583050610270409),(1476,1094478076094898315),(1477,118761684885527),(1478,1094477526137757862),(1479,2535600816706162270679768838406176),(1480,121510733349021),(1481,3579091739247529934880),(1482,55497418992198156086805039802011418694),(1483,8560329705972183711912),(1484,8929061901822569136274),(1485,120960977551443),(1486,12618090908207934595091),(1487,1085496717980852429),(1488,136903762043084),(1489,1121523315976560841),(1490,12987070831177098764368),(1491,15705284811),(1492,17531343052985563827470346),(1493,911193692718559914615343013959),(1495,10671538209),(1496,1094492919233421465),(1497,1094498968963309715),(1498,8855364996965891448886),(1499,130306826453197),(1500,111225787599529900205940815),(1501,1121529911972421813),(1502,9187573052624927908041),(1503,623994928667413969166757707983),(1504,129207314809039),(1505,1044962122311327951),(1506,1058466323519676623),(1507,1058462474557808840),(1508,8670987639222433071242),(1510,118211795427466),(1511,13893156939),(1512,1049465722005741770),(1513,8929215044004330725581),(1514,1058469622188728465),(1515,1040445877025063113),(1516,62476251402708055010567876863376916520),(1517,14020088512500852293692),(1518,59485062437019035034756677438475403335),(1519,13356379571894910541922),(1520,25995004526041467670028294),(1521,8265136760399987286172),(1522,13208413748962376736809),(1523,36272091640008665385730100),(1524,100615985504401),(1525,127006881923177),(1526,9298212923638247186507),(1527,1094493471136735379),(1528,1121529913046376658),(1529,1121529913046393045),(1530,1058460275534569670),(1531,1094493471136465043),(1532,86441553801713007995387935),(1533,851282596369686674),(1534,132505044304017),(1535,1630427871154364490),(1536,7626493056676983223126425174900808),(1537,13355924648406880313355),(1538,1089990971155439762),(1539,8671010164368804864151),(1540,127008023109779),(1541,500916249596007452945182734355896176640080),(1542,9150666051479267909830),(1543,11437499272096421175318),(1544,130306356682952),(1545,12618090910408166268950),(1547,13577348635934461657136),(1548,123709286899910),(1549,28413151371721600211050538),(1550,972895731106570441),(1551,1139539913509036205),(1553,37783396502006285545832488),(1554,74962367014719950362837190),(1555,114852565094406981922807837),(1556,1085496716369977514),(1557,1013428126947156118),(1558,1139528365683449910),(1559,1094503917571096746),(1560,14020088505352482938909),(1561,132505044336785),(1562,103916399558813),(1563,14020088496554242416693),(1564,123709890822301),(1566,133605831155925),(1567,132502896590993),(1569,1094503917571219669),(1570,13872514559911175979096),(1572,126456052441258),(1573,1058472368484507787),(1574,124807925784691),(1575,120960977551507),(1576,132502896558225),(1577,1044962122311000233),(1578,1053962173465280650),(1579,71032730812578761746538634),(1580,76171182140359338062487722),(1581,8117414157133615882380),(1582,128106460790951),(1583,1121529913046163637),(1584,1842038771873669164),(1585,1040428282691272873),(1586,103366643761299),(1587,1040448076048335047),(1588,11745443879),(1589,481936841134981167),(1590,1121523865061097589),(1591,114363102445643),(1592,120410416439442),(1593,118761685926026),(1594,118761685827722),(1595,121509928083658),(1596,8966135548799832473746),(1597,1121496924475826326),(1598,842274846889312426),(1599,1053944579131531430),(1600,128655344132262),(1601,14020088509751536091181),(1602,1035946125889749142),(1603,8486488680436113522835),(1604,1094498968963571890),(1605,73450582456316567458594962),(1606,1040432681274695830),(1607,12322906976431257542726),(1608,96218878451851),(1609,1040455773166624934),(1610,1040449725651321031),(1611,1666447868322136114),(1612,73148498426729119146492050),(1613,1878064824006098994),(1614,3468267135425726201894),(1615,11437499272096421175334),(1616,13651396827605965365330),(1617,614085967264501865862002835606),(1618,846779546028318867),(1619,11585118260682304167978),(1620,10738720906),(1621,123708951314577),(1622,8707921672960638042284),(1623,129207784546474),(1624,1008919576832639023),(1625,12617969311018801094687),(1626,123155906691105),(1627,106390084249006641569333277),(1628,1085496717980573866),(1629,119860593524939),(1630,10603847727),(1631,13825720367),(1632,17531121683048928624328710),(1633,123705729687702),(1634,1053967119656853683),(1635,842272098110234792),(1636,93469629726783),(1637,828762948898177171),(1638,1094503917638443174),(1639,1094475325906346131),(1640,1302586),(1641,1974368),(1642,127008760971335),(1643,65288783476248604570755208),(1644,12483674175),(1646,8966153565948462940307),(1647,8265123242997524987979),(1648,4612122917624928157728),(1649,968389932053233811),(1650,124258908258418),(1651,2072672),(1652,1058470170803527855),(1653,134154512908402),(1654,1135028616763613340),(1655,8633787863964255625246),(1656,12550848575),(1657,65289927304997658451706002),(1658,123709286916241),(1659,130304208887976),(1660,8633913996085943459883),(1661,129758144512139),(1662,13577348635934797389872),(1663,65289410570967669760229521),(1664,599232500292505206097327014088),(1665,13355929156955920621615),(1666,927843788423381039),(1667,9187573052624927580329),(1668,614090803558139179633424580776),(1669,5030631863957386563715866889134251),(1670,127008761045161),(1671,76171477315281164491440278),(1672,56221839824645732097507474),(1673,8892398125847945208020),(1674,981896331680530578),(1675,10671595610),(1676,118761685434515),(1677,1094503367748239538),(1678,1053944579131260967),(1679,12987052816778924777545),(1680,1558296054712582175),(1681,73450914556265487358607560),(1682,13208386729564038815782),(1684,14698143882),(1685,824257699600760999),(1686,824257699667894444),(1688,1663122),(1689,968376736571383955),(1690,129207314800841),(1691,9298240006267967209642),(1692,28454928443),(1693,106389641527148872540086289),(1694,129205167055017),(1695,1121529911972405426),(1696,1135043461982658745),(1697,93694038682141518159069203),(1698,9187311814154826997899),(1699,87971601784979),(1700,1080965627274182828),(1701,109412398870107956040917039),(1702,72543223806133317556904076),(1703,1099011913835569335),(1704,68460353564227441218953696634792034336),(1705,1824026575072108616),(1706,1135036313881764015),(1707,13208805619304965660710),(1708,134702725243019),(1709,1837537373954220104),(1711,6863017558368784269427),(1712,222109000056931),(1713,1558357077675171871),(1714,111225787617547597250011184),(1715,1058472918575931567),(1716,120410416423051),(1717,13577312604388730839117),(1718,117581244339748101895807014),(1719,1914089222441812010),(1720,106390084321065885076029457),(1721,1058466873409659027),(1722,299610809242095478857383075846),(1723,120410483581067),(1724,9150427335406491336856),(1725,1099011914439475347),(1726,37783101309056862575353898),(1727,1085496716705767594),(1728,8966135553199758000274),(1730,8043618171438351753274),(1731,3911169165217732329512),(1732,222654258995218),(1733,7896026205551489368087),(1734,1918673077040220200978),(1735,103916131229862),(1737,129207784521867),(1738,27716730939),(1739,9298140851200600817696),(1740,9298276025712023183453),(1742,11812519982),(1743,401447),(1744,96218878656657),(1745,1053955569616281631),(1746,108202661326189092844003375),(1747,711652309847171095),(1748,1135020366399242287),(1749,100617059377297),(1750,6715398548336115179543),(1751,9664061471),(1752,10604380207),(1753,240188780772735502077600727071),(1754,98412599410747),(1755,2072688),(1756,927830044595920943),(1757,8043744286519219970071),(1758,102816619585674),(1759,3579091738697572794400),(1760,7674750846159474008204),(1761,321263112565330333312722423503567937839244),(1763,7674566196924947456136),(1764,517965638221127735),(1765,65289853400915678606860438),(1766,75263491412736369298186390),(1767,111829881506892948957519927),(1769,9298212975316300472413),(1770,86321461862541),(1771,284752506234715910802440798214),(1773,12765628837499559862301),(1774,13208765039629923311714),(1775,98967926169768),(1776,108203104088588605979025455),(1777,1053955573106425903),(1778,36574286124868479891259448),(1779,931005871798913197877985361976),(1780,931005871798895159290219675704),(1782,1139514621117661341),(1783,9298086840441269624910),(1784,76171182131336742020923531),(1785,13824811039),(1786,284753715345052498618726211606),(1787,34155733495850322625019936),(1788,1094492919300546707),(1789,623987672012821707683367731232),(1790,73148498539320759702372502),(1791,1040450275608486038),(1793,36574175471425635465281592),(1794,1103514962096447634),(1795,65289927187904618030137497),(1797,71032730817082911062605962),(1798,940906973449409311594649436220),(1799,86871619936289),(1801,8966153550553756844182),(1802,9298240006266692165771)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2564255,get4 s2564255 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2564255 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d223cbc3471571 0xce40754895860a 0x2ad441f40eb866a 0x2ae64f483aa9543) (w 0x12240c882ef08d1 0x204c533847108f6 0x41c07e82f50fda 0x3e417a8dfa8323)) (q (w 0x216c3e880050206 0x1fec362884285df 0x41c07e8191084e 0x64600082ef0006) (w 0x12243f586731081 0x19cc6fe42ef88f6 0x11ec24482ef1082 0x336448a86991b2e))) (q (q (w 0x1f3442141918322 0xff41a5878a8d8b 0x12d412d864505ae 0x1f9c30c8bdb151a) (w 0x210c428884902e6 0x1cfc4a18847109a 0x1d0c45b874112f2 0x23d43a1c7ed0a52)) (q (w 0x64401580fd0446 0x3e436247cd8002 0x29043a146c5800a 0x1fb40c38a6701b6) (w 0x21407c8d33052e 0x1f3436280050116 0x1f6423447438322 0x1d0c24484710fa2)))) (q (q (q (w 0xacc2c688428f9b 0x23d43f686f70ff6 0xac08380fd0446 0x1f340468427000a) (w 0xace00081910e86 0x1a1c49e89a710cd 0x5d401682b31086 0x109e0158191041e)) (q (w 0x24f409989c31001 0x3043d8874b0d66 0x14d4388809b0192 0x30fc00182b3084e) (w 0x109e000802b0322 0x19cc06086ab1aa1 0x210429a858d8e22 0x30fc213847b0912))) (q (q (w 0x40c880030056 0x86443341918566 0x24f446989a7076a 0x22fc14c828f02ea) (w 0x14042808b127a 0x2b2210cc2b30322 0x210c45f82190532 0xacc49e80050116)) (q (w 0x2343f542198322 0x864159c0051496 0x43c00241918322 0x1f9a213c10d0433) (w 0x299c3a1c85109b6 0x1ec607f893d0e97 0x24f400280fb0e95 0x1f3621387b10e97))))) (q (q (q (q (w 0x1ea43ac87811075 0x11ec420848908e2 0x64421387cd127a 0x27bc6aa885a8323) (w 0x152c0c889ef0d8a 0x6442a589ef147a 0x210432488428d8b 0x210a324c6c5127a)) (q (w 0x1924362893d13ba 0x1b1449e8d968c93 0x30fc2d0858c8f9b 0x11ec24488410c92) (w 0x152c001802b0f9a 0x163636280010322 0xace2c682b30f99 0x16362a589ef0e95))) (q (q (w 0x168642089830009 0x27bc2c6847108f6 0x152c0c886c50566 0x21343d6883e8323) (w 0x3ac19242b3908e 0x433c819081d7 0x29f433c86388323 0x2a5404680050056)) (q (w 0x644000824f14ba 0x3cc51d458d8a92 0x192600287ed110a 0x1b165708c6b0fe1) (w 0x269c2fb86790c91 0x3364409884314ce 0x37923a5c84108f6 0x234309861711ce)))) (q (q (q (w 0x33643a5808b010a 0x2342309c8410a92 0x140158c3f16da 0x214687474b927a) (w 0x184c33c874b0116 0x4421884108f6 0x184e2c685490322 0x1b84079822f0d89)) (q (w 0x204c2a480c90bda 0x16343ff88428bdb 0x19e451f883c8d8b 0x96426484cb0bda) (w 0x433a86b30ce6 0x210c66c851d0c26 0x12242c688130322 0x17b63628487090a))) (q (q (w 0x270c50987c710e5 0x299c39f83b50f7e 0x1f52362c8cb11a6 0x9623a5c1731762) (w 0x1acc33988430992 0x1b14244874b0cea 0x88c61f88f5127a 0x19e430980050056)) (q (w 0x163400081910bda 0x1636045892484b3 0x9662a4819104b2 0x1ec400245ed8432) (w 0x17b4420867908f6 0x2daa2f6c00104b2 0x297400280ff0cf2 0x42f6841912c2)))))) (q (q (q (q (q (w 0x6442a482590b1a 0x5bc0858ac684b3 0x3f44bf89c905d2 0x19e4002802d0056) (w 0x192453342e9849e 0x168c2e08843134e 0x11ec002802d0056 0xba466c88131082)) (q (w 0x64412c80010bee 0x184e47388dc8bdb 0x21436f8cd90fd6 0x22c04686110c2e) (w 0xba22f6c1910bda 0x54c4c646499146 0x299c3628afb0fda 0x182c37046c5934e))) (q (q (w 0x19d435982ef0ce6 0x210c362848913de 0xb401585a30b82 0x192466c8813000a) (w 0x64412c80010bda 0xac61442ef8716 0x24a40b9438b805a 0x184413881870bdb)) (q (w 0x2140468293052e 0xbbc1c580050116 0xbbe0c882590002 0x37bc2608ab51701) (w 0x1ea453387270986 0x192645d884108f6 0x2b142f5c5eb1781 0x130428382ff0882)))) (q (q (q (w 0x17042e186490832 0xb401580ff0b46 0x14741748cd9000a 0xbbc0c882590002) (w 0x1fac30b861285d3 0x234086893d0c22 0x644174808b010a 0xed42fa42e985de)) (q (w 0x161c10f85c5118a 0x243c0c382ff02e6 0x1fac30b829904e2 0x2343088293052e) (w 0xe2c002808b010a 0x64412c82e90cf2 0x29e43fe41918002 0xacc4214259900e))) (q (q (w 0xba60a380048567 0x644177c137123a 0xce404080e68b83 0xec40028325066a) (w 0xacc04d83e116da 0x4dc420816508f6 0x1c9c28e8cb51c1e 0x284a0b2c2f50f52)) (q (w 0x32d4002871107c2 0x1a9470780c10a3a 0x170470781650182 0x1fea0b2c1910002) (w 0x21042fb88430ae6 0x30cc64242b3908e 0x2a14259834707ee 0x122b9c5f30992))))) (q (q (q (q (w 0x210a0a3c1470fba 0xacc06080010ae6 0x266428e8cb51c1e 0xbd440981911512) (w 0x51e0c88165028e 0x1e1a0b2c10505d1 0x51c0b2c1651282 0x14fc2fc41478322)) (q (w 0x13f2174c83f0567 0x1e2c3224573919e 0x1f9c0a487ba8b83 0x2a141bc878a8293) (w 0x266431186210a4e 0x2a2446e89cf0e7e 0x7642e2c4c91196 0xa94421885102e6))) (q (q (w 0xa5c14981870532 0x21404687eb0cf2 0x89449e81ed0116 0x383c65a88470342) (w 0x51c0c8851d05de 0x51e0c881650002 0x101c6eb4165909e 0x7661f08d768323)) (q (w 0x282a0f6c47108d1 0xbbe1e881170822 0x184e128841d0c29 0x192650f8ce31415) (w 0x321a1b1c3630981 0xd8c1b84673818e 0xdc41b684c086c7 0x1b161ad8a1a8d4b)))) (q (q (q (w 0x2a0a3a5cda71b15 0x10541b847b18136 0x3145fb47c78602 0x1f460f980388f9b) (w 0x22623eac06b00e2 0x73462447d9992a 0x1fb61b983b28fbb 0x2623ffca4d0f8d)) (q (w 0x26607380ed04de 0x21ca137ca09102d 0x20ee445885f14f2 0x21b242dc91714f1) (w 0x266441d84b31c1a 0x298a433c19512f2 0x212441f88510b56 0x65442587e71086))) (q (q (w 0x12ce0ca84b2917f 0x231657f87318e62 0x1f4c4228489139d 0x23460ca826f109e) (w 0x1f9c3e981390ff5 0x6541698c1a8273 0x9c42d48e7869a 0x36d45894917832a)) (q (w 0x1412492c195004e 0x2dc42a38395119e 0x24a601f87ba919f 0xbfc27e493d8ff6) (w 0x54449b494385fa 0x27261fb8a689387 0x15ca49ec93d107d 0x15ce5b88547072a))))))) (q (q (q (q (q (q (w 0x20fc42dc85b1091 0x65401384c313bb 0x27264e48ac49413 0x9c2618a090ae6) (w 0x210c0ca86811286 0x654013885a9417 0x2824421485b907e 0x32409281349477)) (q (w 0x28fe1698924824b 0x1f9a531ca0b1095 0x2c6a546c4c3147e 0x2ad60ca8b4b1676) (w 0x1e94182853d15a1 0x12cc42383f708ca 0x2a3427984f5156a 0x266451d84c314c6))) (q (q (w 0x282c3d487591512 0x13d64278195004e 0x1214593865b167d 0xf043d18d1f1532) (w 0x212c42388450ada 0x1e3449282cd107e 0x245446589390ee2 0xfca531c195004e)) (q (w 0x298c4274a8d8e82 0x282c26184f50ae6 0x15ca27ac8431476 0x28245de88cf1872) (w 0x35c43dd4a0b89ea 0x65401389c894c7 0x19fc4a189c98986 0xf6227ac4f51416)))) (q (q (q (w 0x254453c4a0b855a 0x25243b04951940a 0x2ad667788088ec3 0x13d642884f51085) (w 0x15cc5044ac78a5e 0x21e22b9c843158e 0x216c4214a09961a 0x11044e184aa90b7)) (q (w 0x205c13c85589387 0x348429383d9073e 0x266449c8759045e 0x24543d486eb0532) (w 0x1fec42385c51512 0x9c49282d1108a 0x168c29e81b7032a 0x20fc4e1884f0b3a))) (q (q (w 0xe241ca84710986 0x216c42184410956 0x13f44a185010986 0x15cc56384f50882) (w 0xf660798ca8873f 0x19f427ec7a31095 0x211423880270986 0x13d4563839f107e)) (q (w 0x21541e0886e873f 0x15ce1a68a7089eb 0x29a21cfc39f10a1 0xe7a2e2c195004e) (w 0x1e1c422485b8cf2 0x31e40438614924b 0x2ec073408788d2 0x19b45b849c38122))))) (q (q (q (q (w 0x13de27b8844958f 0x151c1ca8b5109fd 0x19ec4344ae196e2 0x2c3617e8be295f7) (w 0x2c4e3fe83c11011 0x2b1c4e4867b1619 0xe7c27b8a3b073e 0x210a27bc39f15f6)) (q (w 0x2c3456283f70b8a 0xe7c51d84c3158e 0x23422e2c4f70a3a 0x212c2b68ad1112a) (w 0x2bac29e8847109e 0x4943d487590cda 0x2b1c27d851d004e 0x28ec27b85c50cf2))) (q (q (w 0x16f2092c195073e 0x179c69081e30692 0x1dc439b84851532 0x24541e087a30ada) (w 0x1fec427884b1196 0x20fc4238195004e 0x162c32b84c3024a 0x19e459b8ac7064e)) (q (w 0xe7c51d84f70b8a 0x4961cf86771086 0x21141cfc4fd107d 0x216c23880270986) (w 0x2772092c1250a5e 0x1a0428044f7832a 0x212c4a8884889f7 0x13da27ecda9107e)))) (q (q (q (w 0x2a1a2dec4c319e2 0x25fc0c689fb1b1e 0x171427e88128b8b 0x93c002897f0592) (w 0x20ac4c385bd17de 0x14bc261812509f6 0x356400244fb8a02 0x16f41278a950c72)) (q (w 0x13ec2a48ac5083a 0x14bc092882b19da 0x14cc28044fb8a02 0x496092882a89fb) (w 0x12299c43b15d1 0xe2408185a303a6 0x102081c505072a 0xe3c34081cb1a9a))) (q (q (w 0x262c27e8813072e 0x14141ca8389024a 0x33b428088cf0a66 0x14cc092810309f6) (w 0x33b428084fb119e 0x2cb43fe40419086 0x5fc3db41038fd2 0x19fc02043978f86)) (q (w 0x253c09240418a02 0x29a2020c04109f7 0x1d942b944fd832a 0x6242b345018e6a) (w 0x14ce504887c8a0b 0x159e1ca83891315 0x110621d84411589 0x1f4a2dec67b0081)))))) (q (q (q (q (q (w 0x13dc42145c5966a 0x13de0928cf10986 0x1cd6020867b15c1 0x1f5c238889d157d) (w 0x1d7449c8cbf0a4e 0x5fc2b683c10aaa 0x213c40b88451096 0x74c29e883f108e)) (q (w 0x159c2d1859d1026 0x19b422084ff0712 0x49402084c30cf2 0x16f458684f70e6a) (w 0x10433b84fb032a 0x25fc4558d4e89ef 0x494127866f0cd2 0x3402020c4f70082))) (q (q (w 0x2b02092c0410882 0x2e1a27bcc2713d6 0xa5a27dcc390baa 0x65409944ff94aa) (w 0x115e0ca84568267 0x14a2296c1950a59 0x65425a4529832a 0x12c60ca84b0896b)) (q (w 0x149a295c1950a55 0x65422d4527832a 0x11760ca845c88b7 0x12da22cc19508b1) (w 0x6541d344b7832a 0x159e0ca869c874f 0x29922dec19514cd 0x65453b45d5832a)))) (q (q (q (w 0x19b60ca86f88cd3 0x232a337c195156d 0x654587469d832a 0x1cd60ca88dc8df3) (w 0x1ea233ac1950ce9 0x654544475d832a 0x1ede0ca89148f53 0x2d923d5c1950f55)) (q (w 0x6545ae47d7832a 0x1bae0ca86ea8fd3 0x2c2a42dc19516bd 0x6542fd4895832a) (w 0x22760ca8b588bf7 0x2e523d0c1950f41 0x6546ca48ab832a 0x3e0ca800e9197))) (q (q (w 0xbb2467c19511a5 0x65447b42ed832a 0x234e0ca88e091a3 0x2e4a2ffc1950bfd) (w 0x65446d48dd832a 0x23860ca893491b7 0x1e723d3c1950f4d 0x654376479d832a)) (q (w 0x23de0ca8d388ddb 0x164248ac1951af9 0x6543cc4591832a 0x24d60ca8b028f33) (w 0xfd24a8c19514bd 0x65456a43f5832a 0x27760ca8c9c9393 0x36fa504c1951b65))))) (q (q (q (q (w 0x6543cf4a3b832a 0x297e0ca8dc88f3f 0x1b9a21ac1950869 0x65470146e7832a) (w 0x281e0ca8a0694cb 0x273a533c195196d 0x65455349cf832a 0x29de0ca8b8e94d3)) (q (w 0x230a0a3c195028d 0x65413448c3832a 0x60ca800084d3 0x23e2544c1951bed) (w 0x6544b348f9832a 0x24660ca891892cf 0x592553c1951a75 0x1cdc3db4165832a))) (q (q (w 0x2ade5268124832b 0x1fda55fc72b08b5 0x5ca3a5c7cf0e96 0x204a563caf10c5a) (w 0x259422e4ad5809e 0xf8c2f48aea92cb 0x17a64a384b287c7 0x217c42a84030205)) (q (w 0x1ca42d34ae190a6 0xd6c4ac4ae9839e 0x13ee27384fa95f7 0x2c0e1db84c70a55) (w 0xa4c234826b0879 0x26b2135c6550cee 0x6a4440443d83a2 0x2c3639f852c9617)))) (q (q (q (w 0x149a587c41b1505 0x2cae23d87b71272 0x168a031c0630255 0x37c0354b338722) (w 0x25e43d44b358256 0x7e40fb812a9677 0xec41b741f98bae 0x2d660de86ea9693)) (q (w 0x1174392899904d1 0x4c61ce813116bb 0x12b42c5839d16b9 0x285417b4b5d861a) (w 0x266c052848112fa 0x1fec04d8cc30fa6 0xe7426984cf05ef 0x1206256813100aa))) (q (q (w 0x20ac24080f50fcd 0x12b409887fb004e 0x11ec33b884e8903 0x13241e188510e2a) (w 0x162c1a68481108a 0x2112240cb5d061a 0x3d43f384cb11f6 0x9c41584810f76)) (q (w 0x12b42c581310ff6 0x3d65ae809b061a 0x56c0ab85831089 0x162c09887fb026a) (w 0x115c5ae809b095a 0x3d425887330e4e 0x1f4a0adc30d069a 0x211466182f708ee)))))))) (q (q (q (q (q (q (q (w 0x56c3dd83bb0786 0x1c4c399872708ae 0x2d7404d80f50962 0x162c1a681310ff6) (w 0x3d6256830d073a 0x210a098cc131085 0x874494415b947a 0x346400242f7840e)) (q (w 0x142388d188777 0x14fc59885588787 0x1cfc0e588b11092 0x132c1d48529068e) (w 0x12546a78845109a 0x29041dd86511742 0xf0c0c6884702ea 0x4e43f3810d1086))) (q (q (w 0x20ac69980db01f2 0x1e44002808d004e 0x26bc46a41cb85ea 0x211c0ba846f060a) (w 0x23414c83c3031a 0x72c0b982a7109e 0xbd40028d33030e 0xea6013882b0f22)) (q (w 0x213c1d481471089 0x34cc0e58173054e 0x634013882b000a 0x72e3c882f5030e) (w 0xa421d4c9fd05e9 0x1e4417a8187058a 0xea61d480271056 0x265c4258c3f1251)))) (q (q (q (w 0x9c41581cd0ff6 0x28a442843bb85ea 0x9c41582c90776 0xa3417b86f68777) (w 0x3f43f383bb058e 0x20ac0e687910ff6 0x210a17bc2f5004e 0xea417bc2f7021e)) (q (w 0x20aa1ddc0271056 0xb1a1e1c02701fa 0x11de013882b1452 0x27ba240c1cd1151) (w 0x1e441dd884912da 0xbd4013882b039a 0x12562808aa88777 0x12c61fb84031171))) (q (q (w 0x12c43028b2f096d 0x169c424853f069a 0xe74087802d1086 0x8bc646854b108e) (w 0x73442683bb0526 0x1e4417a80271056 0x9c17b882a8777 0x26bc1e0884485ef)) (q (w 0x84442585550bca 0x28941c5853d0b52 0xbdc42485a71316 0x135449a87570ee6) (w 0x1f9c42888471086 0x5d40c6810f005a 0xb2414983c308ee 0xeec5c4824f171a))))) (q (q (q (q (w 0xbd4013882b039a 0x3d217bc3a90f22 0x315c42088490806 0x14423854b1a66) (w 0xbd4013882b031a 0x12b417b839d0f22 0xbdc52540f5909a 0xeec14987908777)) (q (w 0x93c07a82948963 0x9c41583bb0962 0x270400240f58f22 0xbdc07a815a8777) (w 0x211207ac0271056 0x51c669415b8a5a 0x19f442742f78c76 0x17bc70a42f785ee))) (q (q (w 0x212c26a89a28963 0xb2429a8843076a 0x734163810f1426 0x20fc17a89bb0422) (w 0x12c442480271056 0x11dc1e188510fce 0x292c0e6820f051a 0x1e4417a80271056)) (q (w 0x12c607a883f0752 0x19ec267c0011089 0x14fc3aa88510cee 0x212c2cf802d1092) (w 0x152c37b88f503ea 0x5d44868293109a 0x7344dd8211041e 0x20fc1d480271056)))) (q (q (q (w 0x12c4646884701ea 0x12c41dd879105ea 0x3d63c880271056 0x1f9c42886b11085) (w 0x20ac07c867b021a 0x36c3e987fb004e 0x3d43c882a7109e 0x2a540a3884d108a)) (q (w 0x15241538271109e 0x9c41581cf198e 0xbd40c6818701ea 0x18ec6bc43a98f22) (w 0x3d406d80271056 0x1fd423e86e28777 0x36c3e988410146 0x36e26a87fb01ea))) (q (q (w 0x100c426864f1a9d 0x434046884301b6 0xeec42780f90fce 0x21041d4847710a2) (w 0xa5c0c381cb000a 0x1e4417a80271056 0xae417a40db81ea 0x1e4406d82890486)) (q (w 0x36e07a80271056 0x20fa0e5c61910a1 0xb429f84950eaa 0x7ac4258913109a) (w 0x5d44d6884711ea 0xf0c3f3820b0422 0x83c144847710a2 0x73407a8b150f22)))))) (q (q (q (q (q (w 0xbd4013882b01b6 0x90c08581728487 0x73407a8b151086 0xbd4013882b01b6) (w 0x9c41580db021e 0xa244fd81728487 0x90c42489090216 0x20ac06d81cd162a)) (q (w 0x3d43c882f5004e 0x36c1458cc881b7 0x36a07ac0f50f22 0x3d40e68005010a) (w 0x36e17a80271056 0x334207ac1cf1891 0x212a06dc0db004e 0x100c27e42438d02))) (q (q (w 0xae61da83a68513 0xdba17ac403096d 0xd1c17a43a98712 0x7940ef82be8777) (w 0xf0e67a892883cb 0x117223bc4030965 0xe1c57544958806 0x1e043ae44b18b3a)) (q (w 0x1ddc3d544d38c02 0x120c05184588a03 0x194626a8a3e8b07 0x3682358c4d51269) (w 0x326c3d446e38392 0x100c1a6874e8def 0x12dc1d2845c8e27 0x163e2c787aa8e2b)))) (q (q (q (w 0x2eea399c4c90a51 0x5c4115474f9432 0x1d943d5422b82de 0x16ac34e8aaa8eab) (w 0x1dce0fa89f28eaf 0xebc1d8835b18cd 0xf3429547f591fa 0x22c61e0852c9153)) (q (w 0x1eda45cc5fd096d 0xd342c748d58e32 0x23d626488dc8b1f 0x12da486c9b104d1) (w 0x25b62018929869a 0x262e40e88191046 0x2004403896d1015 0x12d4421496d8ffa))) (q (q (w 0xebc1da88dc932f 0x2b4442349a381b6 0x11cc23c87049363 0x1dbe46a876e9377) (w 0xee61df83b90e09 0x1be21dfc4db11b9 0x2afc3db46f98c32 0x233a50cc30d1383)) (q (w 0x18643d34a3f804e 0xec419a8a2c9553 0x4442604335875e 0xb5416b868c8223) (w 0x2cbe06d87a89557 0x2132598c72b0f6d 0x13543f8424b8496 0x1d542cc4b5d9116))))) (q (q (q (q (w 0x24c408580e88b33 0x29f23aac8b5039e 0x2d74308861517fe 0x1d9420184b5109a) (w 0x1edc3d5899b0e6e 0x14ec23884971082 0x2040468755174e 0x45407081730116)) (q (w 0x19ec06d81131086 0xec41828cab068e 0x4d23aac3df1426 0x24c429d499b93fe) (w 0x2d7e25e835b13ff 0x2c7c22d8dbb1001 0x18444268b3116cb 0x9cc0028a61011a))) (q (q (w 0x1ac09580e304ce 0x125c4988841006e 0xec418284710a5e 0x32ac5af80db1426) (w 0x30e2071c09507be 0x38c29d81271b82 0x266c5af875502e6 0x38e65583df1426)) (q (w 0x38a093c7490ff5 0x32a2071c221043a 0x319408a4267805a 0x7c400280df0256) (w 0xf7c6a6806b03d2 0x24c45168681071a 0xe3613380e30946 0x7a40f8899d0229)))) (q (q (q (w 0xe2461c87d11a9a 0x7cc6a441e98a76 0x54048806b01de 0x99c07181e919da) (w 0xe3429d8681000a 0x265a071c67b07be 0x130c06d87a91332 0x38c1af89310a76)) (q (w 0x3702071c34707be 0x14ec2738a4d0fa2 0x38c1ad83691262 0x2112071ccab07be) (w 0x2b0c33a41e98282 0xd7e11d86ea84cf 0x10321c6c94b1581 0x103622d845d0856))) (q (q (w 0x14be1b581d10b4d 0x364a3aac5ab1035 0x57467f47d186ce 0x18e03380629037) (w 0x1e62269c53f09a5 0x180c22c494b8782 0x383c0f488028c07 0x12561868494932f)) (q (w 0x2cca098c1311081 0xf84036499b870e 0x267606d87b680db 0x41c6de4abf957e) (w 0x2cce3e588029587 0x24925afcac3197d 0x12046de4b6b81fa 0x12045af88128903))))))) (q (q (q (q (q (q (w 0x1ef454088788903 0x2a0644a87fa8f7b 0x2d7e09b80691969 0x23725b8c8dd1089) (w 0x2cec5024b819666 0x2dc41da8a129677 0x3f44e34b7181b6 0x4044214b8d821e)) (q (w 0x214442284c90e86 0x36f433b867f16e2 0x26c54041018902 0x2dac080448181b6) (w 0x4065618dbd0cfe 0x2cba540c8951005 0x202c40289b7146e 0x26de0e7859e9017))) (q (q (w 0x29c251bc4c91411 0xcb42f04ac3868e 0x29422d4b6b8652 0x22ea5c7c47d16e3) (w 0x10f606489df087a 0x2e4e01589ad16d9 0x19e51280671425 0x19a2479c8f30765)) (q (w 0x23cc181438d871a 0x157e2af8584972b 0x11ba080c1010529 0x2eb618f841d018e) (w 0x143a5dec08d1a9d 0x214433d88450996 0x1f9c09986ad0d62 0x1eea5e5c7fb1086)))) (q (q (q (w 0x4ec4928be387be 0x43c3fd87e71796 0x2e2416480fd020e 0x26c1278a13076a) (w 0x183c33585369797 0x27ec34b4537849e 0xecc29b856102e6 0xa4c0d1826d005a)) (q (w 0x93c5c48bcb052e 0x267c2b087ec8a6f 0x5cc30381eb1c26 0xa5c08681a304e2) (w 0x193c335890f0602 0x93c1498005177a 0x158462a46078a6e 0x32945bf810d1c26))) (q (q (w 0x2ef413881730c0e 0xa4c0d18537000a 0x12303c24f052e 0x292c29b86070b1a) (w 0x14de06d883f0a6e 0x212442384d31099 0x95e0b8825689a7 0x14a2303c47b118d)) (q (w 0x11ec296469788f6 0x40608082908fdb 0x2dfe31784150c21 0x1f9c3fd813b0f75) (w 0x7a606881e88277 0x242a530c2a514c1 0x26ac1b1490b85e2 0x1a964d586a486c7))))) (q (q (q (q (w 0x38a473c4d511cd 0x1dcc4db40e382c6 0x230e06d88c28ee7 0x110248cc0271231) (w 0x9c504444185fe 0x26ae2268b64804f 0x51a269c0db09a5 0xf741f141478c76)) (q (w 0x1b9e31d86e687c7 0x28264538c11075d 0xae25b2c2d11905 0x185c39a42b9868e) (w 0xcde19b855e9713 0x2baa2afc5ab0f41 0x940954bbd8bae 0x318a08ac11b022a))) (q (q (w 0x18525e5cc53035a 0x2e0230ac41d04a6 0x2fb443947918f22 0x21dc299858e9703) (w 0x281a299c86910ae 0x2a244474bed8992 0x1efe01f87be97ef 0x200a5ffc8c11385)) (q (w 0x59c22247918f22 0x2154264885e888b 0x94e1298d7a9823 0x169a60ac30d08ad) (w 0x167260dc59d19ee 0xea629d8cfb0752 0x177c1d683050aad 0xeb61da890b02fe)))) (q (q (q (w 0x279a610c1651089 0x1b540024c2993e2 0x169a619c91d0dab 0xac3ad8c490ac2) (w 0x10f46198005005a 0x2112619c135123a 0xf0441f41498292 0x31244094c3b9096)) (q (w 0x311e24e84689883 0x23ac20c836d18e5 0xe9c1bd88aa98a7 0x318e3ad80049157) (w 0x14a429683bd1ab5 0x2cc05589d698cf 0x8840b94c6b853a 0x27ac15f4c73843a))) (q (q (w 0x2eb468d49eb8cca 0x30625d6c251083a 0x306618f8af70876 0x13da62ecc5d0761) (w 0x305c42744f78476 0x29e260bc84b108e 0x14fc5684c83832a 0x1cc40994c87861a)) (q (w 0x6560ca890c8e63 0x12da486c1bd0f3d 0x30945504c9b874a 0x2c44134c9d860a) (w 0x2184643886a996f 0x154a430c87110da 0x2fdc43d4bdd97ba 0x2ac6a14bf790ba)))))) (q (q (q (q (q (w 0xde41c08592990f 0x67c0cb85548703 0x331e2a3858c833f 0x3326208849108d1) (w 0x10444838c3d15f1 0x1f4c0e3884495f3 0x2c465888822838f 0x242a668c47b119d)) (q (w 0x36c33a4cd9837a 0x338e06d889499b7 0x1f4c050851d03d2 0x36c34e41e9902e) (w 0x30fc05b898e99df 0x114c1424a939526 0x15143a98c61139e 0x1b943d588df0aaa))) (q (q (w 0x3dc65a4cf18cea 0x15b46f04cf78292 0x128c1eb853a99ff 0x310c1a083029a03) (w 0x310e2648b2a8683 0x11ec586ccef1619 0x349e07880049a37 0xed447ac0db11e9)) (q (w 0x34ce07d87429a5f 0x2d6269cc0db077d 0x33bc39f4d3b845e 0x212c1cc8a0e9a87) (w 0x140628085e69a93 0x2f2221cc43901cd 0x10fc21c4d5186ba 0x29740468d808873)))) (q (q (q (w 0x2c242d14d55849e 0x10b42054b0986d6 0x1cdc02781029ab3 0x5cc64888130f6e) (w 0x210c3fd800510a2 0xf9418189bf081e 0xaa406d83df07d2 0x19ec23483f70276)) (q (w 0x4dc0608e07054a 0x40e09c8925092e 0x14ec06084bb08d1 0x4dc09c84970206) (w 0xebc0204d5d924a 0x14ec5268a471aba 0x125c08180c108d2 0x291e49281370272))) (q (q (w 0x33b418e86730131 0x10ec52383190672 0x125c29d84690cf6 0x4dc08180c11856) (w 0x1f52081c139124a 0x128c00a80990006 0x249409b82fd05fe 0x4ea04cc13b0272)) (q (w 0x2132339c92511e2 0x36c21d89030512 0x293442184c31082 0xc9409b89250a76) (w 0x2b3c08180990ce6 0x249404c81370a76 0x19cc21b89308ce7 0x38c05c83df026e))))) (q (q (q (q (w 0x10de09c89250276 0xa643bf8ca10525 0x100c58f89050e4a 0x21044268bd31086) (w 0x9444808d0e8e4b 0x2e418283250e4a 0x23c449281390cf6 0x11c449884a5109e)) (q (w 0x21443398099086e 0x40c09c80b90cf6 0x26609d892507be 0x38c0378029075d) (w 0x4dc1ef8099000a 0xa609d8139124a 0x2666fc865317dd 0x1e4a21bcb3108b9))) (q (q (w 0x6c429c44a582de 0x36c3d545658aca 0xd140d985888ca7 0x15b423d89ce8367) (w 0x19ce62c859e868b 0x3582392c7731a6d 0x1dce0de890b1b12 0x84c3c9c2151b19)) (q (w 0x31e23b9cd4b0ee6 0x29623eac18f08c6 0x17c41d849018c9a 0x2bfa2f8c31f1786) (w 0xc7c5ca49038142 0x242e1238d80920b 0x291e43b8c8310ad 0x299a392c1cf0e49)))) (q (q (q (w 0xe8c4674a6788f6 0x2bfe3e88e0a959f 0x1cdc44a807b096d 0x11ec22d48958f6e) (w 0xa7c1424b95861a 0x2fbe0db879e97a7 0x2dc21dfc3c1077d 0xabc13a4b718906)) (q (w 0x2a438a4275812a 0x9944b942af880a 0xecc0178c548e2b 0x1a1c017889a98b3) (w 0x6340a3489b864a 0x317662e820c9943 0x10326aec3d117e9 0x7445254d618e42))) (q (q (w 0x273a6bbc973135a 0x377c4d649cf81b6 0x359c5858d77048a 0x204c0c68c631026) (w 0x2642122c8131326 0x6b46ef817303ea 0x63466682471326 0x6b640982451aee)) (q (w 0x204c0d6818d18fd 0x7345254245858a 0x1405c8a409617 0x377c10641d783ae) (w 0x2b7c1f5818d054e 0x204c0d6854d048a 0xfac01581d687d7 0x9144b98adf1616))))))))) (q (q (q (q (q (q (q (q (w 0x204c4d68813035a 0x279c52589d483af 0x26b40c681d70056 0x26b2122c1ad1026) (w 0x120c55f43eb8056 0x8dc200860493ab 0x1d9c3b486850dea 0x6742ee85bf0eda)) (q (w 0xcb4010800b03c6 0x1eac46f8d2513ba 0x16641be87a90efe 0x36c46d42378a7e) (w 0x1006169879c86fb 0x18422dfc6190ead 0x323a21dc4470876 0x13843ec46f591aa))) (q (q (w 0xeba3b3cc190082 0xb4c37647699ac6 0x23564c4884c8edb 0x11e42928ae5074d) (w 0x1c641868a1908ba 0x12d246dc7b70e56 0x25f21d3c3a70a46 0x149a4c4c4c5098e)) (q (w 0x29ca525c4c7076e 0x29ce1ea88f3006e 0x8ec11882390ee5 0x1eac5ac86d70eca) (w 0xd0462942318cea 0x1d863b0884c8ceb 0x33923b9c0a10fa5 0x17f61fb853d0bfa)))) (q (q (q (w 0xb2e16582350579 0x212a572ccdd1099 0x16fe42888490b7e 0x44442388d70ecd) (w 0x14f405d830515a2 0x322452488990832 0x19443ac822f1086 0x213c425875d0dda)) (q (w 0x36c24b867f0d02 0x19ec42882d3056a 0x1d9e3f389250272 0x21242d184b90c21) (w 0x198c50285a90c2e 0x12e616984c31862 0x32744cf853d1361 0xfa43ff8415120e))) (q (q (w 0x213c4258cf507be 0x185c3ab88488fff 0x2122308c611145e 0x2a8464e8245121a) (w 0x115c65988170052 0x128c498861107ee 0x1c9c3b3884108e2 0x1bb411780db0eba)) (q (w 0x19ec42882d30ff6 0x249442587e70272 0x1ffc25c853a8947 0x1d643b381370946) (w 0x36c34e879b0eba 0x1e7c0db86ed045e 0x4ec33d885105a6 0x19fc492884b0fce))))) (q (q (q (q (w 0x194442144a3924a 0x249433d88510946 0x128e49286810fce 0x2cfa25cc6811249) (w 0x24c45ec853b076a 0x2ddc33084c309ba 0x213c2df861917b6 0x40c42188410cfe)) (q (w 0x266411a88170bf6 0x22dc3b8879b1292 0x1a743d486ed14be 0x213425c884b0eba) (w 0x2144169813701b6 0x1f9c49281390cf6 0x19fc49244a38946 0x16240d880ee8973))) (q (q (w 0x8438d40ef8366 0x205c3a48b6b0016 0xfdc30b865b1a9e 0x1e9c2bc86448363) (w 0x1d7445b83f90362 0x266425a869d0ee2 0x359432241b18f52 0x1a141ff87050aee)) (q (w 0xa740048d9f1556 0x8bc141828718c2 0x26c5ba801b12fe 0x125c0818469102e) (w 0x20ac09c81b11082 0x1d7449d88b70946 0xb54164869d0ee2 0x266459683f705ae)))) (q (q (q (w 0x21443f380db0f52 0x211a0d8c9250cf6 0x212430b89af14b2 0x16d41a587a70bc2) (w 0x12d41fb81b106f2 0x249433d8851165a 0x1ea44cc869d0ee2 0x2dd20d8c7e701b6)) (q (w 0x210a16bca49021e 0x213c0d88379884e 0x212c251882b0972 0x8bc17988168363) (w 0x190429e860f152a 0x16ac50385950c2e 0x1eac3b2875d1276 0x204c5ea8cbe87ff))) (q (q (w 0x6dc1ff8849039e 0xa7459344dd81b6 0xbcc32186410ef2 0xb1c489822f102e) (w 0x11fc23a84dd0aef 0x4e409d82d71082 0x20ac492867b10a2 0x1dc43ae893b0946)) (q (w 0x11c406d869d0f36 0x137623f857685af 0x73c4098cab197d 0x13740db83ff1092) (w 0x1e6c3b8875d1276 0xffe21580db0d3a 0x367c593832f0bcd 0x190c3208779053a)))))) (q (q (q (q (q (w 0x25fc1178283050e 0x11a440b809b16ea 0xd1c1ff88410206 0x2cb425a83f70856) (w 0x6c423882d71086 0x4e409d82c905aa 0x19ec42884b9109e 0x24ec251882b124a)) (q (w 0x1a743cd87710eba 0x1f9c42587a91332 0x2a942d1410381b6 0x266425a8935068e) (w 0x210c12982188363 0x185c42485a90362 0x40c3318a050cca 0x20ac492867b10a2))) (q (q (w 0x1a743cd87a90946 0xde2081c0db1096 0x19ec428810309aa 0x1f9c251882b124a) (w 0x40e49286810ff6 0x20aa0d8c3e51975 0x22fc41542198946 0x100c30c85fe84a7)) (q (w 0xde64d8884a85af 0xffe5a5863314b1 0xd7c11d820104cd 0x2644426426785e2) (w 0x106620c884c85e3 0x2132123c2471099 0x18b442642498492 0x128e318884c8857)))) (q (q (q (w 0x213226ec60f1099 0x151c42645778c1a 0x15e62fb86348a8f 0x15322cac8e31099) (w 0x182c426454d8bee 0x10962fb84248b6b 0x2132305c62f1099 0x105442644118822)) (q (w 0x105e20b884c882b 0x213220fc41f1099 0x93c426441d883a 0x1836315884c849f) (w 0x1cf2128c2511099 0x17dc2a5460f8bee 0x184652e884c8a97 0x2132315c7a51099))) (q (q (w 0x1dd4426462d954a 0x18c65a5884c8c5f 0x2132319c5f71685 0x2d14426463596a2) (w 0x190e45e884c8c83 0x213227cc4f91099 0x241c4264663960e 0x1d5e5f9884c8e7b)) (q (w 0x2e1a3b3cb4d1099 0x2bc442647758bee 0x1e96612884c8ef3 0x12623d3cc3d1099) (w 0x17dc5df44998bee 0x2266645884c8fff 0x2e6245bc5f71931 0x2c6c42648bd8bee))))) (q (q (q (q (w 0x235e62f884c917f 0x213225dc5f70975 0x18a442648ad915a 0x18e631c884c8c53) (w 0x2132471cd231099 0x244c426477b8ef6 0x244e5aa884c920f 0x21324bfcbbb1099)) (q (w 0x2924426499198f2 0x26c65b9884c933f 0x2132502cad91099 0x36044264a4996ae) (w 0x24d649a884c94bb 0x2132211c5f70845 0x343c4264a95985e 0x23fe47f884c954b))) (q (q (w 0x2132555cd071099 0x7bc4264ad99762 0x1b9e2fb86e683df 0x2132446c5f71119) (w 0x1f044264a5994b2 0x22062fb88808f83 0x2132461c5f71185 0x2ecc42646138c26)) (q (w 0xbbe177884c95e3 0x2132388c5f70e21 0x104426458d8b1a 0x21e043884c8083) (w 0x21323e3c7c71099 0x1f6442648eb91d6 0x1f363e6884c8fb3 0x9aa328c6511099)))) (q (q (q (w 0x34fc426426b8bee 0x2b1e563884c960f 0x21323a7c74f1099 0x17dc4b64b0b999a) (w 0x14de29b884c92db 0x2132269c5f709a5 0x17dc60246b18d62 0x202e2fb880a9637)) (q (w 0x95a593cb7f1099 0x2fc442642578bee 0x6562fb8194967f 0x21325a1cc531099) (w 0x18544264b45975a 0x242e485884c8c2b 0x21325a5ccc71099 0x1f5442643418682))) (q (q (w 0x2be657c884c8fab 0x38125a6ccc91099 0x2644264b518bee 0x2d566aa884c8133) (w 0x2132480c9011099 0x17dc4a24b57999e 0x13ee2fb84fa928b 0x21320ebc5f703ad)) (q (w 0x19d4426443b8876 0x40e081884c8bef 0x1cb21ffc3ff1099 0x13f443444a7894e) (w 0x210a33ac0db0b7a 0x320a174c84705d2 0x1952396c0db09aa 0x164415f484d88e2))))))) (q (q (q (q (q (q (w 0x1f9a2c8c4d505a6 0x1cdc4a4859101e6 0x1a743db87a90f36 0x210c4c3882b14ea) (w 0x2dce4b0884910a2 0x1a743cd85910d4d 0x1ea44a487b70e6e 0x1431e89871056)) (q (w 0x214453a884916e6 0x17a4560463d930e 0x29b439988448bd3 0x11c4378884f1272) (w 0x8ec2348ac109ee 0x3c45a5808d0fce 0x20ac42881051086 0x41600289d1130e))) (q (q (w 0x3cc3f382d314bd 0x41442889871056 0x13dc2a3833e89ef 0x1f9a082c63d020a) (w 0x8ec33644f78bf6 0x1eac29f8d6e8c7b 0x21a423d88708d3b 0x20fc47387e68d4f)) (q (w 0x25cc6dd47a99092 0x316c08d47ab8136 0x239e2b68d248237 0x1a3436380090309) (w 0x20d46f088148d8f 0x378440b4a6d906e 0x2d6253ac8471092 0x2e246754b738476)))) (q (q (q (w 0x24e468f851296ef 0x1002289c7b70e6e 0x1140c847b789b6 0x2cc65988c128323) (w 0x33aa5bfc02105e9 0x33d429d4b878116 0x2e660f882e69713 0x2e225d6c26d0561)) (q (w 0x5461c809701be 0xdc03089fe9763 0x33aa4ffc0151872 0xfdc2bb4bb3845e) (w 0x2efe3928b969777 0x17d25eac5470e49 0xf841d78c5d040a 0x2f661e38526840b))) (q (q (w 0x36141800d0501 0x22625f8c67b1249 0x36c09948998b1a 0x2ece30b8bb297e7) (w 0x3a5fdcbfb0ce1 0x30164c486d30806 0x21ea299c0db0a65 0x100c37b4c139b32)) (q (w 0x16fe2df884e9833 0x5ca612c02118d5 0x28344284c2f9a1a 0x30f626a8476941b) (w 0x297c144865d0ded 0x1a72629c23b0806 0x26c5d74c5b8b56 0x317e4cc8b2e98bb))))) (q (q (q (q (w 0x2af2044c0890da9 0x36c21b46d587be 0x26c1fb8841086f 0x2260448463060a) (w 0x2af64228cd1109d 0x338a506ca0d1055 0x7a43fd4c638136 0x1f2c503880e83d3)) (q (w 0x204c62c820e98d7 0x31fe06b8dc698f3 0x27563e989d5109d 0x212c415855f10a1) (w 0x1f9c2afc8451092 0x32260bf88469907 0x22ba1b9c02d06e5 0x3072230c4610922))) (q (q (w 0x2242324c1d8112 0x2960528bd29917 0x21025e9c53d1229 0x2246ff4c8f91de) (w 0x2f1455c4af795ee 0xc0c22385f69573 0x151c320873b0ef6 0x2bdc18f8ab88bef)) (q (w 0x26c287464186ce 0x31a42ac477b9462 0x2ae62a38afe9463 0x2bdc18f88f31741) (w 0x1df45e58172978b 0x151c5ea81cf1362 0x26c66ae8a1a8efb 0x1dee26183b50ef5)))) (q (q (q (w 0x1672499c5471265 0x25622f5c3670bd6 0x22ba5eacaf71142 0x123618f8af7091a) (w 0xcf417e8b49117d 0x19fc33d833f0b12 0x235432181a70d02 0x2cfa457c547031e)) (q (w 0xf8c19e8b49882e 0x141b783b1022e 0xbfc318433d834e 0x32e42e4867f0f4a) (w 0x151c2bb8ce510ca 0xbc446a8643034e 0x19fc65c87a487c7 0xbfc208890b02e6))) (q (q (w 0x235432181a70a8e 0x13722e4c8af07c6 0x11b42c0828d0cce 0x172421083031a26) (w 0xbc4657834107c6 0x22bc32188d50a8e 0xbf445f43e38006 0x292439e8d130b12)) (q (w 0x1d9c60d8247140a 0x69c2a383e3005e 0xf8e45788d50c86 0xbf45aa833d1791) (w 0x151c606858918ea 0x22bc0c68643034e 0x19fc34083e311aa 0x1cf41288004834f)))))) (q (q (q (q (q (w 0x19ec33f8630867b 0xc741b780030842 0x32bc54a83030636 0x238a1f1c1a70a8e) (w 0x5b42c4800506d6 0x104434085c98bae 0x32bc54a82f1082e 0x19fc2a383e305fe)) (q (w 0xa345df89908ccf 0x5b423485390b12 0xbc434085d70b92 0xbfc6578341152a) (w 0x19fc2a383e30e7a 0x5b4684428d8cce 0x1a042eb8a510416 0x32bc178828d04a2))) (q (q (w 0x151c1f1873d05fe 0x2f1a146c67b0cfe 0x107400243e38636 0x19fc31883210a73) (w 0x151c1f18aeb05fa 0x1d9c017867b034e 0x30bc55743e3851a 0x19fc128824b1a16)) (q (w 0x1cf4340862d000a 0x1d9c01783e305fe 0x22fa017c28d0a8e 0x19ec18083e38d02) (w 0x1726146802f0b36 0x151c0b78247172d 0x306c0c582548c5b 0x18b62a38b0b0c5a)))) (q (q (q (w 0x16242b2816f1a21 0x15962a3862d066e 0x18e4552816f1a11 0x1419f81d30aca) (w 0x18c41908463083a 0x151c18185c30cfe 0xbc2cd867b034e 0xf8a0d3c5c9051a)) (q (w 0xbc2cd867b05fa 0x28240d343e3851a 0xbc2cd85c907c6 0x274449402f851a) (w 0x36c5278598834f 0x145c673428d8b16 0x21441a684ad05da 0xe742c581bd0f52))) (q (q (w 0xf8e57b8cbe85db 0x14ea0cac1951081 0x4fc3fd446389ce 0x2fb209fc7d30f76) (w 0x210c42888490c32 0x1d244204565909e 0x2c3a2c4c305063e 0x151c31c459b818e)) (q (w 0x18b665783028b93 0x18e61818341169d 0x32b229cc53908d1 0x199e33c8d0b132a) (w 0x16f446784cb09e9 0xbf433c8d0a8f53 0x5cc2bf844890cb 0x199c5858865195a))))) (q (q (q (q (w 0x18543098ce50496 0xd9433b8005083a 0xbf465785c70ece 0x92e2a386350c72) (w 0xc20e8af90c61 0x1044234457f8a8e 0x263a309c3410c72 0x151c3098caf0afe)) (q (w 0x184e2a389ee8aff 0x1429c841d1201 0x92e125857f0c26 0x14e64228ce11085) (w 0x12d22bfc09b11dd 0xc144d946358f2e 0xffc2518a588c73 0x8bc30b84dc87ff))) (q (q (w 0x11d453584b68947 0x29da333c40308fe 0x26223cbc4db05a6 0xef402288659562) (w 0x224e06d88cf0b7a 0x147c4c4832b0de9 0x332c6af451f81b6 0xa0c4b58132915f)) (q (w 0xc7c606413381b6 0x2bdc24e888c8507 0x270c0d780e8917f 0x6be048849702be) (w 0x33aa370c1fb0dc1 0x1ab411789790e46 0xb4c0588669071a 0x232646486968e47)))) (q (q (q (w 0x233e06d8acf1381 0x16f20acc1591a8d 0x31412545bd81b6 0x23561fb8b38818b) (w 0x162c04c862f1a81 0x198c1288b4519d6 0x292331c41d0f9a 0x1ba471c0db02fe)) (q (w 0xf7c071807113fe 0x1cd606d873480e3 0x30aa480c81b0605 0x270c0d780170672) (w 0x2e41288c7a92d7 0x265605d8468931f 0xa12101c0db0405 0x36c140428581b6))) (q (q (w 0xa1e06d82868503 0x17524e0c0db14b5 0x36c4d345d581b6 0x19b606d866c934f) (w 0x29fa337c0db0cdd 0x36c3d149ff81b6 0x1d7606d875c8f47 0x23423d6c0db0f59)) (q (w 0x36c46948d181b6 0x17fe06d85fe91a7 0x143a46ec0db11b9 0x36c4f2450f81b6) (w 0x1e7606d879c93cb 0x27223ccc0db0f31 0x36c4ee49c981b6 0x142606d850893bb)))))))) (q (q (q (q (q (q (q (w 0x10d251dc0db1475 0x36c373443581b6 0x292606d8a648dcf 0x29a2503c0db140d) (w 0x36c5444a5b81b6 0x23e606d88f894cb 0x365a4b3c0db12cd 0x36c1cf4a6981b6)) (q (w 0x13f606d84fc873f 0x2caa144c0db0511 0x36c5544a6b81b6 0x286606d8a1894ff) (w 0x1662389c0db0e25 0x36c2c7459981b6 0x1dbe06d876e8b1f 0x28da540c0db1501))) (q (q (w 0x36c37b4a3781b6 0x2a2606d8bf68def 0x321a398c0db0e61 0x36c5234aa981b6) (w 0x2abe06d8c42948f 0x2252280c0db0a01 0x36c678489581b6 0xefe06d83be959f)) (q (w 0x8c246dc0db11b5 0x36c4a5423181b6 0x8de06d82369297 0xb5a37ac0db0de9) (w 0x36c55e42d781b6 0x1ede06d87b6957b 0x316a1a2c0db0689 0x36c6354af981b6)))) (q (q (q (w 0x100606d84009657 0x144a31ec0db0c79 0x36c59d451381b6 0x1a7606d869c9673) (w 0x16fa59dc0db16ed 0x36c00645bf81b6 0x2d3e06d8c52801b 0x1dea052c0db0149)) (q (w 0x36c0ca477b81b6 0x159606d8564832b 0x1ea2598c0db1661 0x36c60c47a981b6) (w 0x2cb662f8b2c81b7 0x2dde39a8bb30cd9 0x412014c12d0051 0x2c6c541410584ee))) (q (q (w 0x1fd46d84bb395ee 0x2e4c4098109082a 0x2efe20c8b6d0832 0x21125e3c33900d5) (w 0xaf437889390a56 0x293426181031056 0x8bc1da89f5141a 0xe3c181844719d6)) (q (w 0x4446b48369075e 0xe7429b800301fe 0x2af2088cbbf0212 0xed44208cf70cfa) (w 0xda455683af1442 0x1134343438f83b2 0x1a0465a46f186d2 0x56e238815a977f))))) (q (q (q (q (w 0x51c46e867d0fe5 0x1fcc0648a808fe7 0x24e40ad84690136 0x3fc0a4840f133a) (w 0x2ab41d783b513d2 0xe3c378884103b2 0x161c2e7415b86d2 0x38540ba88c2871f)) (q (w 0xecc4d6820f060a 0xac0ad811106d2 0xed40fe85e48b0f 0x21242d18bc10b52) (w 0x23dc3cf890d0eee 0x161c409884b1056 0xac506815b06d2 0x161e1b4868682b7))) (q (q (w 0x56a2e7c089116d 0x13b20adc10f01fe 0x130225dc4bb11da 0xc51084bb0b9e) (w 0x43c0ad811106d2 0x19ec4928abc8977 0x3fc08483b50cee 0x284c25d815b1082)) (q (w 0x5d43e888c282b7 0xac4d6820f0a96 0x4440ad83b3060a 0x297c40b411186d2) (w 0x312225dc82b02b7 0x4441b48a210056 0x1bc63d98c828b9f 0x11143e787db12cd)))) (q (q (q (w 0x1bc433b82b10ff6 0x23f43d98017094a 0xebc1da8305114e 0x33c08780ff1082) (w 0x27f408880030212 0x15843e88a250a6a 0x1a1c1d9802b041e 0x2afa00bc3690b9e)) (q (w 0x27d421c874b0fb6 0x157a21cc8410d06 0x19449284390cee 0x229c00b89cd00ce) (w 0x43c1d783b5060a 0x4440018109019e 0x289407f87e70a6a 0xac10785610fa2))) (q (q (w 0xda42e786870766 0x28342df8414802f 0x293408b867b0982 0x15843e880170cfe) (w 0x229c1d9820f0a6a 0xac1b48687075e 0x5e2e7810f01fe 0x10e605889650e0d)) (q (w 0x27da222c97508ad 0x2374401455f8ef6 0x272c0ec87b30abe 0x10ec261825502e2) (w 0x23ac20c8aef09d2 0x22ec2a58a09076a 0xc3e885a31782 0x5c409811106d2)))))) (q (q (q (q (q (w 0x42408780ff0056 0x1f8469c880e8877 0x234c3e144e99006 0x13a401e87c5072e) (w 0x27a444c840f13ea 0xebc3438305076a 0xecc55687b3114e 0x3fc088836903b2)) (q (w 0x10ec2a48109021e 0x1ee20ecc0171026 0xf440887c516e6 0x22645b643979026) (w 0x444087843b0a92 0x1c3c2d6835489d3 0x20543488d030b32 0x2c44411882519f2))) (q (q (w 0x2cbc3b180b10152 0x157e088881686ab 0x1a442b7870b11a5 0x20e441a8a6d02fe) (w 0x29c424856f96e6 0x1d6400383550abe 0xe74274875d19c6 0x5c409801b095a)) (q (w 0x444087843b03b2 0xc4c003840c86ab 0x2104346895d0e3a 0x8e40f0872b042a) (w 0x26744ee889904ba 0x5fc5b986eb121a 0x20143fc8809037a 0x152425687f7100e)))) (q (q (q (w 0x15bc11e8286881b 0x20d441b804902fe 0x1d6466d86e504ce 0x161c226812f0eba) (w 0x10341aa881709d2 0x6c1ce843b03b2 0x43c00b88130222 0xf7c41941d98212)) (q (w 0xf43f287b9027a 0x3fc1d7810f04ce 0x205c05880171026 0xda40ec8a211082) (w 0x3fc081423d8222 0x325c4fa43558212 0x1e043e8880f0a7a 0x8ec3ae88070eda))) (q (q (w 0x8f43f087f916e6 0x5c409881706aa 0x229c084810f01fe 0x1fea11ec11106d2) (w 0x36b467143558212 0x288442080170fea 0x8f4088836903b2 0x1c8c3f8440d86aa)) (q (w 0x10ee5ac88231116 0x10ec41785bd1065 0x33ac117892b0caa 0x130c52688a1088e) (w 0x27d44c883630ab6 0x204c001840d082a 0x229c08780ff002e 0x288442083af0766))))) (q (q (q (q (w 0x2a541aa823d0222 0x10360ec802b06d2 0xf7c39586770889 0xfdc21c8397133a) (w 0xebc453801713ea 0xd5411e83b3060a 0xda40ec8a211082 0xe5e087840d0222)) (q (w 0x205441482d30f3d 0x10ee4098cf90fc6 0x10ec222c0b119c5 0x43c07f8017072e) (w 0x28844208355047a 0xe5e088836903b2 0x20cc43e823b0719 0x2bbc261850f0fde))) (q (q (w 0x10e41fb89f511ca 0x229c08780ff0162 0xebc1da83b3060a 0x21042068355047a) (w 0xac2d18a091442 0xe360ec8369072e 0x2c32206c3df1021 0x207c3d08829185a)) (q (w 0xe343f18815081a 0xd541cb85a30b52 0x28841d783b5047a 0xac07f810f03b2) (w 0x5e1b48111002e 0x5c088cd730009 0x164c0ef8cc083b3 0x204a0efc34d0bf2)))) (q (q (q (w 0x1b041c7423d93ce 0x2c240ea867d02da 0xf4c2e18d7f12b2 0x178a1aac35d05fa) (w 0x33bc4ee87710aa2 0xe3e0278244871b 0x2482104ca510411 0x14f451843978a7a)) (q (w 0x2a921e9c1d1067e 0xf4c0028251072e 0x305430b8bba872f 0xd44601440d918e) (w 0xb440f286648873 0x10ee521884883cb 0x18a223c5471321 0x18e3c38c7305c6))) (q (q (w 0x33aa274c22f1269 0x1ba20bc4170c1a 0x32d43c381371baa 0x147465a83e70a3a) (w 0xafc4a384768abf 0x15be2d5858e857f 0x33a11bc2370d39 0x25466b80e5092e)) (q (w 0x3960ba88d2819f 0x18022c3cc8d1025 0x28409945518aa2 0x1c546464133853e) (w 0x4ce11d81328b9f 0x24e40228a9f10c9 0x1bc64f988128bf3 0x204a385c3cb1311))))))) (q (q (q (q (q (q (w 0x27434747159326 0x1c763718812813b 0x25f2391c4c914fd 0x1145588893090a) (w 0x1dee10e8cb48eef 0x157a3c3c0970605 0x994675455f844a 0x6ec4eb426584e2)) (q (w 0x6ec4ae42718372 0x1a6c15e879f0372 0x151c5cb47a199b6 0x1c2634487088f67) (w 0x303a3dcc2671a09 0x180234ac5d50d2a 0x2bda3e1c6a91b0e 0x5aa230c8ef08c2))) (q (q (w 0x10745c347c59aa6 0x11b458d846e883b 0x1eec0a287e68f9f 0x267439b8268828b) (w 0x83c0d48dde8fa3 0x2d8c492420d841a 0x1f9649f89248fb7 0x2445c888c11035)) (q (w 0x1f6c27787e50176 0x13be65a8925132e 0x13bc69880fb1249 0x1f6e49f821889df) (w 0x106c09c84971329 0x106e27787db01f6 0x106e20d81091a52 0x297a277c2ed1091)))) (q (q (q (w 0x23f41d747db941a 0x4dc49b81c68fcb 0x1fce2388af68fe3 0x1fc4408c13707b1) (w 0x20564e88bae8fe3 0x1ac03781ab0031 0x6ae52983028033 0x204459281450fa5)) (q (w 0x30fc40941458fe2 0x213c20088509023 0x2b12200c82b0fce 0x94c25d8411005e) (w 0x33d41f483ed0836 0x4dc4c680f3141a 0x20541f28a1b0cf6 0x23ea41ac7f1028a))) (q (q (w 0x9400c4837817e 0x6241cc53b19da 0x20e42498a1b0066 0x4dc33d883701e6) (w 0xcc1ef88348067 0x106c3f88145102a 0x183c25885be8067 0x10fc08a81f90592)) (q (w 0x106c09b8cf30822 0x51601981390006 0xb2430785a50b7d 0x104421f811503f2) (w 0x106c68a8139026e 0x12c601580030066 0x26b42d2ccbd1025 0x20fc01584b1158a))))) (q (q (q (q (w 0x13cc33f81450066 0xfb401981390cf6 0xf9450d8cf507d2 0x378c4868d04828b) (w 0x11b419189ad1026 0x25c08a82c90182 0x106c2798033026e 0x39c0098bac8963)) (q (w 0x243440340e781d2 0x1bd441647f18ff2 0x1fc46d1890d129a 0x1ee42088465060a) (w 0x33a3f8c8170066 0x2894173806504da 0x33e33d80031922 0x26c06787f11025))) (q (q (w 0xac2d184b101ce 0x6c408a81f90592 0x4dc279867f012e 0xfb41da80330836) (w 0x286c67a800307d2 0x8640a2867b07ca 0x104c51c40cf8066 0xf940028cf51436)) (q (w 0x6bc17540cf819e 0x125c09b80bb1386 0xcc067893c81cf 0x5161728dec819f) (w 0x11920d7c6f51091 0x314440941b18822 0x1946a28cd685cb 0xbc4424406598e6)))) (q (q (q (w 0x12dc103834d0326 0x541f783910056 0x4dc03280690026 0x2494018883f132e) (w 0x2ec68c4065996a 0x81e1c784ba80d3 0xc8c1038b4b035d 0x20fc42183b5060a)) (q (w 0xb2424d87fb0836 0x23041c988a10256 0x24944cb8091026e 0x2342378033019e) (w 0x33c4cb80bb00d2 0x2542bc42078066 0x214416481150ce2 0x1e8c3a384c90976))) (q (q (w 0x210c49281371636 0x126c238841b108a 0xb9e0198997093a 0x37c5af8c730b95) (w 0x265c09b8115012a 0x37e65a89250062 0x2572175c7a50fa1 0x14040cd81db0096)) (q (w 0x292440b86ed0f3e 0x213c42380010ada 0x21440318b5e85e3 0x1e8c48684c91026) (w 0xfdc23780dd01b2 0xbc43d282eb1092 0xed417380df0592 0x106c42288431056)))))) (q (w 0x20fc1f3884b0ff6 0x81c00280310036 0x126c2388cb5124a 0x23041c8849d1142) (w 0x18e01980cf132e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117024664419754081),(6,767611684168065468537604784168),(7,846849518089030855946956030024),(11,14698537099),(12,7674746342559779528844),(14,4612122900030191558685),(19,29319845736439718850330655),(20,932345738648887327),(23,1058472921126355058),(25,118209983537185),(26,8892267487368991449233),(32,995415378846400626),(49,537330964635020178462317428769),(50,17376544148718819406509364998167433357086266760711873013366817),(51,932341340938838155),(52,118761685459091),(54,8892262985417624748168),(56,8301967166263631487121),(59,309514329630138465305336471574),(63,534854176828936409132123234440),(65,132503701938349),(67,68312278770055771986509938),(68,14161666199),(76,1121514516997365874),(78,14942002325038624227334),(82,11437526309087280939033),(90,3911088088881178435656),(98,8671010164365583343730),(102,34457559077345613054541847),(103,8302003222001973936161),(109,522480784801194034),(112,981871590655582346),(113,1013423727491358865),(114,752164366870962246),(115,557138005152671582097341808673),(117,69521130730622216419066004),(119,614090803631881119930512515220),(122,1058472368820109487),(128,1121499123901980838),(129,86871888511009),(130,76170849999853829642182688),(133,102816753819818),(136,1058466873409659018),(138,544759510679549847462653100178),(139,123709286916303),(141,4462669911486872350414054800588938),(144,1558298803491717149),(145,123705729720470),(146,69521389070625237620080840),(147,711617125475205175),(152,12618554848791562485782),(153,36574249060222102464094233),(156,86871888822305),(157,86871888756769),(159,86871620321313),(160,83569393541151),(162,139100905865373),(163,126456119107681),(164,123155772473377),(165,100066162573463),(172,123705729687699),(173,100063276138555),(178,136354878382177),(181,222104838832168),(188,31131758528153741401669642),(192,129204025663563),(199,1040455772025569454),(200,284752506234729423803970215942),(202,1053962173935108211),(207,1612345298024603689),(208,12550152225),(211,1841989291702673418),(213,968390482211733654),(214,129208119910446),(215,1053892345953116230),(216,972895731307823218),(217,136355549880457),(218,7416487435123968778406),(227,123155772538913),(229,138546586230899),(235,127005874872366),(236,129207382008015),(239,60149737269758787654810196241998233606),(242,14020939695027904798765),(243,128452353101016640017219596),(244,100066162573409),(245,12685009069),(246,118211594076249),(247,1058472919582482546),(252,623994324093756131316914692244),(257,1360113478899417126),(258,5111763977948954719381432126767249),(259,7933041317279408742433),(260,76171182131347187582714022),(262,101716906598566),(267,55616380669045303061651592),(268,102265185861665),(273,132503433502889),(277,131953543487662),(280,37783101309035419481268255),(283,307043890308155370335036063782),(286,1053944578527281198),(289,1843312),(290,15503646766),(291,100617462112370),(292,102816485367922),(293,1058472920454709362),(295,102816619585650),(296,100617327632498),(297,76171182126839191989338268),(299,9334894774494520754291),(300,104580717400720310513917982),(305,7707625170669437038695704552898632),(306,115461137539186),(307,517946396431998998),(308,1558374128562061394),(309,616564265231618840321659682931),(311,136351656902713),(312,17833574512392270791196678),(314,75264635128894884081279129),(320,1396146674501828646),(321,74962256293718162717466831),(322,1396146674501730326),(323,1396146124410372118),(324,63228093358167),(326,1035891143395065898),(336,2103172047373022330904),(340,65288746528717261354746001),(343,104584701379487241093767187),(345,109412029908202684592807978),(348,1504317188130594886),(349,1414163272303001642),(350,172627352576050),(351,34760011924705550203838506),(352,1040455773099507878),(353,172627285393450),(357,1414193508872790045),(363,4612231017210795745367),(367,932356187030601873),(370,132502292406318),(372,109416273159295822887477290),(374,5755866086190589894703),(375,8302003222002040750194),(377,11437373169657520209951),(378,1558308699096408138),(379,16175120567),(381,220457719136328),(410,121510599196879),(411,131957033328807),(413,118211393167510),(414,1017930626056142962),(415,1135036313881665675),(416,1058472920589369458),(417,55616786528941771532173456),(418,4464621029226963460152),(426,72846451569883784362279086),(427,32039633624114613744893962),(428,67797402372312750923445173886997069834),(431,63225878470698),(433,1053963273782313099),(440,8634067138824709456076),(441,128657491853515),(444,13208949747138566045766),(446,544999334170386520),(448,1630361895557537869),(449,8855446083207043825808),(453,132506923163787),(454,34156139364758386114945066),(455,127005874577439),(459,59488064592684396163139719852358164550),(460,131951059410991),(463,1080977166776893528),(467,856755456070499193067701583905),(468,4787230566592869173743951543910560),(470,59489078611643519304379446552884011050),(476,1837530776011939919),(477,1558357079218675799),(479,4612194978516896579613),(481,1013426478417305631),(487,29017319088589939268976656),(489,108208159072964589778690118),(492,10738720925),(497,1040450275608084527),(499,132505379938449),(501,127005875363979),(504,1080987069898670224),(505,12987016787981905813536),(506,3579078221850168524829),(511,9150643533480057020530),(512,9298276008122253205596),(518,62480652945560966867165760774480781391),(520,118211795902578),(522,120410819158130),(523,1121513417150193778),(524,120410953375858),(525,120410953170977),(526,134154848198770),(527,120410684416114),(529,8302021239149329752179),(530,981901281160478835),(531,1794235),(533,136905640812658),(538,307045703955184262902547415072),(539,47834259308566),(540,13355924648407215857675),(541,128655343083563),(542,8670902060383414247575),(544,1035949424760234190),(546,47832447057951),(547,71032915243979706371031154),(548,9150666051479267565734),(549,73752592536779443454320793),(555,1540279456911474758),(556,1540279456911474710),(557,1540279456911376406),(558,1540278906820018198),(559,119311441748175),(560,127008023109785),(561,8302021240248908120221),(571,1558308699163549783),(576,10604437536),(581,36271058496239748084465688),(582,127008694264015),(586,103367400792108542871592982),(588,9187460451637516640371),(593,124252666609715),(594,131953543487632),(595,75263048690874751508447377),(596,1117015867454570701),(601,190221686366290),(602,190221686366282),(603,190221619183690),(604,136899802136609),(605,102266796138556),(615,1117024664420090039),(617,1053968764427460658),(622,134155586650226),(623,37480131907821365445066780),(628,126035128894304460013535283),(630,139103053766856),(631,8633778838071021101103),(634,8855419053355559501905),(635,940939013525543582905609707579),(636,9335020892325443477618),(637,8523409193480435769459),(638,6174761042),(639,968374537145335946),(640,62129386946608),(641,27506161805062804009639954),(642,1121523314097250473),(644,563013731606028348),(645,12618009843415447429145),(646,56831271426894235342291427456484769871),(647,3579082725447983947798),(648,6936839127603273488371326264623110),(649,36574249231379233229103110),(650,12765628834200420605963),(651,119857237205085),(652,3247018808627060539423),(653,465561775549407417097021457150760446427167),(655,117269752542751101043810383),(659,1585320401323098192),(660,1585320401323098144),(661,1585320401323032608),(662,1585320401054597152),(663,1058470171138973835),(665,623994323983093688972834766890),(666,132505044115595),(667,102816619053134),(668,8265123198466028879904),(675,129208120270962),(677,15436898419),(678,15705333875),(680,111829918476949987696984103),(687,596751178461064942661185314849),(689,8892339564757392293904),(690,76171477274744365234659425),(691,37782916774058281973399612),(692,1062942976655351883),(695,4612194984015260409898),(697,109412398870107956041179215),(699,134155586912370),(701,36271648864101102147436584),(703,127008023109655),(705,12618117929806504124441),(706,1080992019110232231),(707,1040432681274490926),(708,8523328116583991533599),(710,15167807602),(711,486447589735653418),(712,940939013525403961419945697309),(714,102816350814322),(716,58830449360938),(717,8523382168583600005267),(720,986407077931991126),(722,11678236751),(730,124808731189362),(732,14020088496555383291949),(733,7707625169460437423097580949741640),(734,53332488683552),(735,9298276037814301646908),(736,7626485627525184335897074103386156),(738,972895731106177048),(740,76171477279255116050219122),(741,13825851550),(743,1040432131384664214),(744,9298240007368015610001),(746,563016481593032760),(756,37782326473739374294351901),(757,1085496717980950735),(758,1085496714893582504),(759,1085496716705521803),(760,8892371099301170503857),(761,1974396),(763,8892389116448727556210),(764,71282305685716634040921000708099268631),(765,940939013525403965817992208413),(766,97863179329587),(767,63779392733266),(769,35063091916325800731099158),(771,113643491678320666228826199),(772,134704335896755),(773,139104664330354),(774,136905641074802),(775,129757606928499),(776,1017928977057505394),(777,129208119550066),(778,1017931725836279922),(788,1139547610090455154),(789,9298276030116244635762),(790,1058470171474722986),(791,9334998371030180708458),(792,76171477279255118197964914),(793,8043753311868605218931),(794,12766079252987701321809),(795,9150566931049000927325),(796,13208765039629923311654),(798,517946396499173398),(800,8892389116448727556303),(801,1058473471284658290),(804,8302003220902327795859),(808,563012631691485213),(809,424),(812,111225787617547597250273360),(817,7933032297433958342770),(819,7018013339112960050922479337750534),(820,1288061931168718870),(822,30790016974870),(823,544983387359035417),(825,9298240006267967348906),(826,8265123180324087021600),(834,213856219643910),(835,126458200187082),(836,216055242899462),(837,218254266155014),(838,213308745809960),(839,222652312666118),(840,224851335921670),(841,224853617901608),(842,6288079354822128305727094372368439),(843,12987052816778924843040),(844,3514655),(845,3547451),(846,517973337956999210),(847,1058470171944280203),(850,990912328639283339),(851,9150593986729276547159),(852,11437526291494759424041),(853,3383583),(856,126037084298727963754987549),(857,3547423),(860,3318049),(861,216057524879400),(862,218256548134952),(863,220455571390504),(864,129206173704365),(865,3187043),(866,8302021240799134081227),(867,3763370003509092352039),(869,3350823),(870,3186987),(871,32038452888361113923944458),(873,3187015),(874,8302025743848468324497),(875,3547439),(876,1918682085339255078928),(879,8486344547653704138899),(880,1035928531555762223),(881,129204361732241),(882,3547447),(883,76171182108771461058199608),(885,3959832618),(886,4027015218),(887,3984978645767349035055),(888,129205167063086),(889,13872496542762679066649),(890,481935193277063238),(891,63779392602162),(892,37783396492986989851140125),(893,3099395317538511470598),(894,3285347),(895,34458149440711615975153682),(896,222656742391880),(897,136355885244595),(898,224306009833544),(899,1288077325875019807),(900,179771359182854),(901,14315182361289060737105),(902,1103511116020621519),(904,69521278376644494559953011),(905,4243233072146943696927),(906,127005875372078),(907,3481935),(908,3514703),(909,27506272503542194532073478),(910,129204227285038),(911,27808651491856696322809878),(913,4612231017211466883163),(914,9298240006267967332527),(915,3449175),(916,65893947393870761792094364),(917,3514711),(918,563008783400951837),(919,73752592532275843088703636),(920,3394610782210772688918),(921,12987070831177367224352),(922,66528238829624),(923,3514715),(925,1085496717980950733),(926,124259109585010),(929,138548934877277),(930,13872496542763753201720),(932,396364600662482975),(933,963870386419859479),(934,1824024375511933004),(935,1121499123700285554),(938,13356357008817132494890),(939,1121520566459342962),(940,3449191),(941,129204361674891),(942,420),(943,297137346941367964621597106216),(944,126035128894307208792604731),(945,3416427),(946,3481963),(947,1062978720179503218),(948,12766083761535131017247),(949,3911169165215450349574),(950,68723436568605),(951,3948067152569081397327),(953,83566574952471),(954,8523377665534265466995),(955,20106541055307373028807192243696033815),(956,9003029041347177382002),(957,8264938578374802260001),(958,8855495628299160641650),(959,3416435),(960,3449203),(961,3039585),(963,918844285683703957),(965,36573880323514957748928556),(967,7933045809333962793113),(968,623989487689330235919275655198),(969,34154073086199163196268562),(970,118761349890134),(971,309521584070576445756839034909),(972,563012083009585200),(974,563016481593065532),(975,4027015210),(976,2213875031462885261318),(977,508960090381549647),(979,124259378307186),(980,72543592885088743304986653),(981,571994192503022884788084400151),(982,4243215057748501389391),(983,123709756661965),(984,1040449725517127703),(985,71032952232041246404968562),(986,10551974491763392094230),(987,4612231017210728374301),(988,62266542610580789185077270),(990,1080987069696835665),(991,76170370064709454268063775),(992,581901340000777810079152406642),(993,4126059831970073725397927969633190445918314540),(994,37782510950181812616658984),(995,8634067138824910782578),(996,1117005966950203423),(997,9298140884736309698590),(998,972895727683526770),(999,8043748798918967836787),(1002,4685796232327918672648607372558450),(1003,827043686533867342118183862342),(1004,69823546729544850863652978),(1005,9297996768449929895991),(1006,1035930730847658123),(1010,116562125734033),(1012,123624987840968476690931730),(1013,945838393240854617),(1014,12987052816778589241376),(1017,127008023109721),(1018,1040451924674601105),(1023,623994324019996184869802205299),(1029,70730646661362233630933022),(1032,132502560841774),(1037,65289410557456870878118033),(1047,9150593984536695742522),(1053,104581381609640746623664220),(1062,1121530463204606041),(1069,846853145309220565352855535686),(1072,59487983428382150590640564383324520527),(1075,8458388799046729633446774136520764),(1088,6863017558368448749683),(1094,74962256293718162583183475),(1097,240187873930742777726315520023),(1098,409868250168680467),(1100,8338914727845095194738),(1101,70730646931632093518160043),(1102,1504253408134668358),(1103,12322934001327489499206),(1105,8486470650642897944723),(1106,129207314800721),(1108,12987016787981905428497),(1109,6774587279018832520536411041497158),(1110,134152969150578),(1111,6863017558367844589683),(1112,12987016787981637378080),(1113,9150621011627119288416),(1114,129206509478033),(1115,69520097640890996886749299),(1116,12765664867396090413107),(1117,1058472370632253579),(1118,6863013045421294633075),(1119,72544072590571531473723507),(1120,119311441690777),(1121,1053968764359983142),(1122,27808651527885493341773846),(1123,13872496542763753201752),(1124,10588976087196683132960),(1125,3383355),(1126,3088695),(1127,3579064714900919287830),(1128,563012083009781840),(1129,517972787932479526),(1130,1666456670857748530),(1131,1121520564580032626),(1132,3099395317540793450536),(1133,255044967901613269402349912070),(1134,53332488618016),(1135,3481959),(1136,1288059732078338073),(1137,93696215596118192817561625),(1138,1058466873409683663),(1139,108203325485551235583762470),(1140,9150666051479267770566),(1141,990912328974811250),(1143,127008023109782),(1144,123708951281809),(1145,13893214406),(1146,563003285842821152),(1147,3473467),(1148,544997684231667760),(1149,123705729663121),(1150,116562259992721),(1151,828762947018973298),(1152,534854177566702585440382386321),(1153,86441553675610017862246425),(1154,1040449725651345608),(1155,846779546565165170),(1156,129205167055014),(1157,68312352552513623454531698),(1158,58827899101231),(1159,1135043461982617785),(1160,13893156945),(1161,1139534962686836850),(1162,4612194984015730008106),(1163,481935743771074619),(1164,32437740757014),(1165,13960339527),(1166,10738720915),(1167,113812943978641),(1169,14020088512500382261301),(1170,123155906789409),(1171,4237642543515028428393852329292736487647207468),(1172,1558304301049856079),(1174,88521223381088),(1175,121504357154906),(1176,123709622419609),(1177,74962256311735307723989106),(1180,3514721),(1181,3449143),(1182,13825720464),(1183,14698127506),(1184,1794205),(1185,1135030266232520905),(1186,8670902070828439232627),(1188,3416379),(1189,4612194984015663063088),(1191,1532061),(1192,7708187196958688130282974519984208),(1193,10671595666),(1194,1302685),(1195,1013431426891784399),(1196,1040449725382910154),(1197,123709286916174),(1198,17833685210871661313736710),(1199,14698143890),(1200,1794207),(1201,7707895048851962056212470370631696),(1204,3383639),(1205,4564077015904263599206057362219152),(1206,856725237389638850566653927454),(1207,117659959279767),(1208,96768768712843),(1209,1040432131183337622),(1210,9150593984536427307062),(1211,104580791318307593830277211),(1212,3416445),(1213,4427475311459307946008),(1214,213310893555784),(1215,1121511768487010418),(1216,102816082649234),(1217,986407080079843475),(1218,12550660234),(1219,1532063),(1220,1747449987975569480),(1221,856725237389638863760793460790),(1222,118209782218911),(1223,1121496922798055538),(1224,8338874179505261527154),(1227,123155906756641),(1228,3416411),(1229,129206643695786),(1230,428),(1231,986407080079573106),(1232,127008023118031),(1233,932356180050411552),(1234,1896072624640409638),(1235,563003285842886688),(1236,1135043461982617789),(1237,846816880043695580120248672326),(1238,127005875364010),(1239,15100354663),(1240,8670983143871089336518),(1241,13208413754460270542886),(1242,8633787858466026315806),(1243,1062978719843836079),(1244,116560246309013),(1245,1837521980254511180),(1246,8670987641972487217325),(1247,118211795427475),(1248,1288077324331507737),(1250,1842020078430904330),(1251,1135030266030686301),(1252,517972787932512298),(1253,1135039063399211180),(1254,1080987070167130256),(1255,66527433523256),(1256,118208171532426),(1257,102816082665617),(1258,1116976276310638614),(1259,1918659564040838266886),(1260,13208332681418425950255),(1261,9298275992726473170974),(1262,26391433527334),(1263,100615985488010),(1264,1058472918374604975),(1265,13651153631026661179442),(1266,4464580488031405129753),(1267,1053944579131490442),(1268,132505379938511),(1269,4612172457768705810474),(1270,129206509420683),(1271,15772434571),(1272,129207314800838),(1274,1139531116342493384),(1276,1008893187614048303),(1277,842270998598623371),(1278,11745444009),(1279,3579064711049474465814),(1280,83571004678233),(1281,186372858675272),(1282,1121520564311597170),(1283,563013732679901276),(1284,130306356666570),(1285,1121514516997619865),(1286,138550948626493),(1287,13577366650333239574576),(1288,1302618),(1289,13960339595),(1290,13825605679),(1291,11409866798),(1292,463919145969901590),(1293,123709622509772),(1294,972895730905194646),(1295,1013428127551529110),(1296,127008023109834),(1297,1843324),(1299,968390482010407111),(1300,139100906021032),(1301,1013431426891849943),(1302,121510599155912),(1303,1058469622188753101),(1305,1794078),(1306,8634112174271495790730),(1307,4612122917624860639263),(1309,53332421484576),(1310,14698373258),(1311,436897547735752736),(1312,136351858401432),(1314,129755929460842),(1315,8634085146068742013019),(1316,544997684231733304),(1317,12986944727089064566861),(1318,123709890977992),(1319,128658296430691),(1321,118211594494102),(1322,118209782145162),(1323,1135043461982658740),(1324,1099007517198532722),(1325,563003285641101341),(1326,8338910223695174844530),(1327,63225945612343),(1328,100617461899411),(1329,106390785351392678063595552),(1330,508960090113040416),(1331,106390084357094681826557981),(1332,1135026959375073312),(1333,544988887400505424),(1335,26297235985448724523532298),(1336,13356005721448725102666),(1337,7637875372410832879761),(1338,108207494967663784778072111),(1339,309521584070576447957808676896),(1340,1558304301117038671),(1341,13356577678601401155626),(1342,134702725243050),(1343,563016481593196636),(1345,1040449725517127830),(1346,1558314197057232970),(1347,1013413832088191132),(1348,74962256262181963698995232),(1349,13960339531),(1350,15348200029416728420384),(1351,3911061066183835009030),(1352,1139539913509298381),(1353,1085463728135282833),(1354,1058472919582457970),(1355,13577312604388663763017),(1356,13577312604388730871887),(1357,11437373169657520111647),(1358,1085494518957400233),(1359,12987052816778052313120),(1360,126458200178759),(1361,61147003124512628533347499552801423432),(1363,12987016787981636984849),(1364,11437373171306787553299),(1365,9187537021625127215218),(1367,4612231007314721300560),(1368,1751930493697449994),(1369,129206509461650),(1370,8855491084563197567006),(1371,69521536658088626178605256),(1372,71032915284523648158122098),(1373,113813010128967),(1374,1117015858729320480),(1376,1414199006430904349),(1377,13356357008817132494946),(1378,8486475169637500305608),(1379,616562451916671906465533198450),(1380,968375087236792467),(1381,9298240006267967594703),(1382,931043344219167655751412547668),(1383,20106885893416393068330141798646513702),(1384,13208413754460270772294),(1385,129207784259659),(1386,11677589535),(1387,1121523315976364201),(1388,968374537346556018),(1389,129206576603275),(1390,13892198475),(1391,1040432681274720431),(1392,7018337710537631101633530939990094),(1393,1058469621718966472),(1394,8486470661086043594866),(1395,1414189110826254383),(1396,581900130816564151434351984796),(1397,8707921672962785788108),(1398,100616052662425),(1400,1017933924591100018),(1401,100949475365906288218857546),(1402,12013723786),(1403,127008090284239),(1404,4612203994514123972650),(1405,8523382168583667310797),(1406,109962371203209),(1407,8670987648569691291822),(1408,195164521971718),(1409,12986944727088460570656),(1410,936836693155217457),(1411,1121511768352768114),(1413,1058473471284396146),(1414,53332220182560),(1415,8523382168583599734931),(1417,8855364983771751915550),(1418,101716571013289),(1419,109412682432649),(1420,9298240006267967611082),(1422,76171182131347190535807180),(1423,12618090910408166268998),(1424,1657454962584387664),(1425,10738720791),(1427,1139531116543623282),(1428,13577366650333239771216),(1429,623987672086694262817761796126),(1430,562999986703556637),(1431,416),(1432,517963990832963606),(1433,9298167939323516395550),(1434,4462667441651496664702395689869452),(1435,139103053611165),(1436,563012083009683516),(1437,7748434218219788238904),(1438,2877899250978227568646),(1439,1121520566325100658),(1440,114852565094406983399596124),(1441,8670960626972531286130),(1442,8634044614227690414194),(1443,1121523315976626377),(1444,1121520566324584562),(1445,129208119615602),(1446,968391028141899890),(1447,4612203982418153529399),(1448,1103484175300837491),(1449,972895730301067417),(1450,8338910223695779127410),(1451,824250001945419890),(1452,58827831918639),(1453,224851671531530),(1454,9298212941231439978587),(1455,8264934065427111280673),(1456,109412029908191688335450154),(1458,14020088509751536082989),(1459,120410953375882),(1460,1630361895557636173),(1461,1657386792527667271),(1462,126458200187019),(1463,127008761258150),(1464,12618117929805699014681),(1465,517972784979566639),(1466,118207768879242),(1467,63473070155292609173970966),(1468,101167351980170),(1469,129207314800711),(1470,1845914700889494800027447644577810),(1471,1558308699096408075),(1472,9298212975317508284491),(1473,13577366650333038387277),(1474,13577366650333038239821),(1476,8302025743848803926161),(1477,118761684885527),(1478,1135030263950172253),(1479,12618009843414642122777),(1480,121510733349021),(1481,963884131993116811),(1482,103367622153040725921095702),(1483,8560329705972183711912),(1484,1135011022429913265),(1485,120960977551443),(1486,12618090908207934595091),(1487,1085496717980852429),(1488,136903762043084),(1489,1121523315976560841),(1490,12987070831177098764368),(1491,15705284811),(1492,17531343052985563827470346),(1493,911193692718559914615343013959),(1496,68007981018575742270840969),(1497,69823509831548701609443443),(1498,8855364996965891448886),(1499,130306826453197),(1500,111225787599529900205940815),(1502,623994324019996184319509495980),(1503,132501755527201),(1504,129207314809039),(1505,1044962122311327951),(1506,136904701567183),(1507,7674750867600420511884),(1508,8670987639222433071242),(1509,1040455770481967273),(1510,118211795427466),(1511,13893156939),(1512,1049465722005741770),(1513,8375384821547145846826),(1514,1040453024387555530),(1515,1040445877025063113),(1516,12987016787981905887309),(1517,14020088512500852293692),(1518,7261360160768925175141195976376392),(1519,13356379571894910541922),(1520,25995004526041467670028294),(1521,123709085573136),(1522,13208413748962376736809),(1523,36272091640008665385730100),(1524,100615985504401),(1525,127006881923177),(1527,11476107323),(1528,139098825392161),(1529,157232310509590),(1530,1058460275534569670),(1532,86441553801713007995387935),(1533,626471413061253008454340468882),(1534,132505044304017),(1535,64987289796530653948436616),(1536,7626493056676983223126425174900808),(1538,56826829549478661405584010258208637000),(1539,8671010164368804864151),(1540,127008023109779),(1541,500916249596007452945182734355896176640080),(1542,9150666051479267909830),(1543,11437499272096421175318),(1544,9298140911124588765262),(1545,9298276029017134923869),(1546,12618036865563303231567),(1547,13577920662914648899632),(1549,1058470170803470504),(1550,972895730905194647),(1551,1139539913509036205),(1552,136354878718135),(1553,37783396502006285545832488),(1554,299607786410906991185390567447),(1555,114852565094406981922807837),(1556,66196326467762455615684746),(1557,1013428126947156118),(1558,1139528365683449910),(1560,14020088505352482938909),(1561,1058459723630903455),(1562,103916399558813),(1563,14020088496554242416693),(1564,123709890822301),(1565,131955220553809),(1566,12765709912188457246749),(1568,126456052400174),(1570,13872514559911175979096),(1571,1121514518809354390),(1572,126456052441258),(1573,1058472368484507787),(1574,124807925784691),(1575,120960977551507),(1578,1053962173465280650),(1579,71032730812578761746538634),(1580,1053962173465280683),(1582,10670579735),(1583,347),(1584,1842038771873669164),(1585,10133700639),(1586,103366643761299),(1587,123323420671523352985853984),(1590,1121523865061097589),(1591,114363102445643),(1592,120410416439442),(1593,98967926202513),(1595,121509928083658),(1596,8634058125027579314222),(1598,842274846889312426),(1599,515031419168469552435939123339),(1600,128655344132262),(1602,1035946125889749142),(1604,126447528566823),(1605,972895730905170071),(1606,1040432681274695830),(1607,127007485771862),(1608,96218878451851),(1609,1040455773166624934),(1610,1040449725651321031),(1611,1666447868322136114),(1613,1558295504352829511),(1615,11437499272096421175334),(1616,824254950284402785),(1617,614085967264501865862002835606),(1618,846779546028318867),(1619,11585118260682304167978),(1620,10738720906),(1621,123708951314577),(1622,8707921672960638042284),(1624,1008919576832639023),(1625,12617969311018801094687),(1626,123155906691105),(1627,9150404781668655423511),(1631,13825720367),(1633,123705729687702),(1634,1053967119656853683),(1641,1974368),(1642,127008760971335),(1644,91277847448039477437923375),(1645,432),(1647,8265123242997524987979),(1649,2147737622),(1650,124258908258418),(1651,2072672),(1652,1058470170803527855),(1653,134154512908402),(1654,1135028616763613340),(1655,413),(1658,123709286916241),(1661,129758144512139),(1662,13577348635934797389872),(1663,886401642377635721902182293551),(1664,8302025738900263403673),(1665,13355929156955920621615),(1675,10671595610),(1676,118761685434515),(1677,544988887064903712),(1678,1053944579131260967),(1680,1558296054712582175),(1682,13208386729564038815782),(1683,10671595658),(1684,14698143882),(1685,824257699600760999),(1686,824257699667894444),(1687,941321048107474976),(1689,1135027512486404189),(1690,129207314800841),(1691,9298240006267967209642),(1692,563003285104230429),(1693,98413471817775),(1694,129205167055017),(1697,353),(1700,111230030490288337657135151),(1701,109412398870107956040917039),(1702,72543223806133317556904076),(1704,71032730763038616022532234),(1705,1824026575072108616),(1707,13208805619304965660710),(1708,12470512455318239862802),(1709,1837537373954220104),(1712,1010262439420710375717817466898),(1717,13577312604388730839117),(1718,117581244339748101895807014),(1720,106390084321065885076029457),(1721,1058466873409659027),(1722,299610809242095478857383075846),(1730,8043618171438351753274),(1732,222654258995218),(1737,129207784521867),(1742,11812519982),(1743,401447),(1746,108202661326189092844003375),(1749,100617059377297),(1751,9664061471),(1755,2072688),(1756,927830044595920943),(1757,8043744286519219970071),(1758,102816619585674),(1761,321263112565330333312722423503567937839244),(1763,7674566196924947456136),(1765,65289853400915678606860438),(1766,75263491412736369298186390),(1767,111829881506892948957519927),(1769,9298212975316300472413),(1770,86321461862541),(1773,12765628837499559862301),(1774,13208765039629923311714),(1776,108203104088588605979025455),(1779,931005871798913197877985361976),(1780,931005871798895159290219675704),(1784,76171182131336742020923531),(1785,13824811039),(1786,284753715345052498618726211606),(1802,9298240006266692165771)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2564255 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x266a06cc767035d 0x13c424881303a2 0x230403183050dea 0x106c4218997076a) (w 0x81c00287fb107e 0xa1a031c033019e 0x97c37286cf032e 0x18f40ee8cdb0dea)) (q (w 0x12ec11d87b906be 0x11a404d80c1102e 0x364019841b084a 0xc8c18183870722) (w 0x265c1da83050666 0x106c41f88431056 0x33c10380050036 0x2b4a06cc0630066))) (q (q (w 0x12dc409854703a2 0x267439b8cbf04d2 0x81c002841b1086 0x18c23283f70066) (w 0x14f41bc40df81b2 0xe9403285a7109e 0x12dc40981d1068e 0x1cdc3ac8cbf04d2)) (q (w 0xfdc06f899d0eba 0x106c421846d08ca 0x1441f8cb507ce 0x18c06c8b53040e) (w 0x18cc01980cf132e 0x18e20d806301b2 0x213c20484870a05 0x19f425984b50a4e)))) (q (q (q (w 0x19649c88430986 0xfdc23480c10975 0x2d7a06cc9970966 0x21440a280130452) (w 0x45416480d90992 0x21144218997026e 0x249400280310836 0x267206cc033196a)) (q (w 0x106c42280d900ca 0x26fc62f80330ff6 0x25c2488429107e 0x1960198925132e) (w 0x112c16486170a11 0x10444df811510a2 0xfbc032804109f2 0xbfc1808491012e))) (q (q (w 0x2494421884500c6 0x106c09b80cf132e 0xd5a031c3b50066 0x15b424388d11706) (w 0x96c0cb897a80cb 0x8bc12a866d050e 0x194427860d19d6 0x1b94542852703ca)) (q (w 0x24e44a489790ee2 0x2cbc6778cdb0e6e 0x132400d8817133a 0x214404d8b750182) (w 0x13e42088b4d137e 0x20ac492839d076a 0x23f421480d11086 0x212c20d8845108e))))) (q (q (q (q (w 0x265c1ea88c115ee 0x18c0198cb507c2 0x99c0c18b3c80cb 0xc142d388171186) (w 0x11a4232809b0182 0xd1c1fb84090056 0x1324542801b09fa 0x19dc4df8851000a)) (q (w 0x32d402a88431056 0x152c20d8845132e 0xcc423899d0e6e 0x21444bb8564819f) (w 0x2ffa06cc8451086 0x2cdc08a812b00c2 0xb242d481b701b2 0x205c25d85e106be))) (q (q (w 0x33c42780010ada 0x33bc4ce87710e6e 0x4dc422884b00ca 0x20ac1ce83b50836) (w 0x23f404b83db07c2 0x230457b8847124a 0x18c4cb8cb507aa 0x234452240618066)) (q (w 0x21443cf89af036e 0xb4164882b108e 0x30e404b811503f2 0x2bdc00281170cf6) (w 0x4ec425849701ce 0xf741e883d7027e 0xed4031806107be 0x186019841b026e)))) (q (q (q (w 0x30e4031cc1d143d 0x4ec24b80658a76 0x33e09b813f196a 0x14ec0318c390431) (w 0x18e0198061026e 0x3664ce87370ed1 0x210c03084c30ff6 0x2b3206fc0330836)) (q (w 0x1a4c164878914be 0xa742d481e30ce2 0x29242f086170536 0x212c60b856d118e) (w 0x131429088510cf2 0x1dc43c685230992 0x59440b8cef01b2 0x20ac03087fb108a))) (q (q (w 0x211c427841b1086 0x18e06f803300c6 0x36603184971841 0x22d44248b0519b1) (w 0x336c36b80d9102e 0x211c41581371026 0x126c2488303006e 0x125c4928061019e)) (q (w 0x1a0a06cc03300c6 0x1dec08d817305c6 0x1bc19a8013044a 0x4dc50980d900d6) (w 0x124418180370836 0x249403080cf0936 0x18e0198063092e 0x4e45398a1b00c9)))))) (q (q (q (q (q (w 0x4dc0678063132e 0x211a031c0610066 0x19630c8645135e 0x379c26189171085) (w 0x11c406a853b1bd2 0x1864677878d00ca 0x62067c681026e 0x3662498a1b006e)) (q (w 0x33c06fc0410a76 0x1f4c428883f0836 0x4e409b80610cf6 0x213c0318997027e) (w 0x106c06f40cf8066 0x4e409b806100c6 0x37e0198997027e 0x130c073c5a914fd))) (q (q (w 0x194238853b0752 0x37c2a58cef0f1a 0x19ec428884f019e 0xcc20d8137132e) (w 0x1aa032c06300c2 0xfc4b140cf9baa 0x2b5206fc83b0f92 0x1fec00280df067e)) (q (w 0x2ffc067883f1096 0x2cbc19c873712f2 0xbf46768633133a 0x19ec2618ab70882) (w 0x4dc24b853b0d02 0x18c03080330836 0x2112067c54b00ca 0xc8c31940df8e46)))) (q (q (q (w 0x152c57582fd0602 0x18c42880df0b52 0x33c20d8843109e 0xadc2848844822f) (w 0x212429f82b30c02 0x1864597877f0ec6 0x89c656411b909e 0x15ac34185f5044a)) (q (w 0x18408b84710c8a 0x16a430c8cb50a96 0x214442780df0236 0x20fc4238cef0f1a) (w 0x20ac20d884300c6 0x236208bc033019e 0x2f94300861d0c36 0xc245a988170476))) (q (q (w 0x16b42d78ad1060a 0x46e3ae87590a7e 0x2dd4191808d08cd 0x2bac1b282fd000a) (w 0x46c2c941af8b3a 0x211208dc53f069a 0x21240d785a91532 0x210c2a5856d0236)) (q (w 0x1d8c6778771109e 0x20fc4238b2f0efe 0x18c03280cf1056 0x1ba08dc84b0836) (w 0x204c6e182e318e6 0xacc2c981bd0b52 0x4dc424853f069a 0xdc41f88431056))))) (q (q (q (q (w 0x32120d7c925196a 0x33ec0028b75011a 0x230459b81af0b8e 0x45c33c811b0936) (w 0x24944238b2f0ec6 0xcc20d854b019e 0x33e032806300c2 0x1a0a08bc0bb15c9)) (q (w 0xd941cd85c70b86 0x46c49488488237 0xc44ce87371182 0x2f1c191411b996a) (w 0x32141fb811b08da 0x210c0208061026e 0x14018883f0836 0x40c0318065022e))) (q (q (w 0x46e0198cb5019e 0x17820d7c0d700d5 0x170c43c88b30742 0xc0c1cd84c90b52) (w 0x12dc27e834d1092 0x1cdc42183f70822 0x21446778771133a 0x7e406e8ac483f3)) (q (w 0x1ac0098015028a 0x46c63f812b005a 0x32d441f80050062 0xcc0818061026e) (w 0x33c08b841b0082 0x14ea08bc06300ca 0x33c0208117092e 0x106c09b806300ca)))) (q (q (q (w 0x2e64037406380c2 0x33e018811500cb 0x64c06b820f0456 0xac1918b5308da) (w 0x4c00a806f1426 0x265c24e841b1b8e 0x1401886770cfa 0x18c33f8cb5124a)) (q (w 0x45e019813700c2 0x45c4a18a130249 0x265c24e841b000a 0x19dc01980610cfe) (w 0x265c24e806900c6 0x18e01980630cfe 0x15ac3228cef0f19 0x1a0c11284710bea))) (q (q (w 0x45e42788510c32 0x104034849d0b96 0xc0c1ca838917aa 0xcc20d8c39166e) (w 0x46e03189bf00c2 0x1bfa092c49b1035 0x12d425b8593085a 0x267459787370ec6)) (q (w 0xdd41a6839b0b52 0xc2a78b4b1092 0x64e41f884300ea 0x37c42885cd1a99) (w 0x7dc52f881712e6 0x7e616481370b52 0x1c6439b83a71961 0x25cc0ad4207933a))))))) (q (q (q (q (q (q (w 0xe6c1a382071026 0x20fc182819303f2 0x20ac421884f08de 0x2340458c090592) (w 0x1a40958497093a 0x494181811b006e 0xcc20d8137089a 0x18c4df80bb00c2)) (q (w 0x125c4b540378122 0xcc09b8037196a 0xde01982190176 0x14ec02084fb0431) (w 0x184019841b026e 0x22f205dc06315ee 0x2d4c156826b066e 0xcc42f0411b8182))) (q (q (w 0xd242b4848b0b52 0x1cdc3b883fd096a 0x33bc27e87a3036e 0x46c40b835f133a) (w 0x1a0c4258c3b0c76 0x20fc421882b01a2 0x1043ba8b370986 0xcc20d8925089a)) (q (w 0x2bdc01b80bb108a 0x12c289411b80c6 0x49642287fb109e 0x104092867d0235) (w 0x20fc20d88430986 0xcc0318af70176 0x371c06b84688237 0x33a06bc097084a)))) (q (q (q (w 0x3a408a826d028a 0xaa42348425012e 0x18420d81370182 0x2ec0028cb5124a) (w 0x33e08d8033006e 0x35c08a82c914bd 0x20ac030841b026e 0x32d44928037000a)) (q (w 0x205c08d80330176 0x1cbc0d840cf819e 0x496112881281af 0x16a42e8812b8dde) (w 0x3a406b83030736 0x5cc1a6827304da 0x540f88849028a 0x1ac0378a950026))) (q (q (w 0xb408a802b0592 0x210c4158061026e 0x18c57b883f0836 0x249401b80050062) (w 0x46c01980bb196a 0x4dc0d740cf819e 0xdc002803100c2 0x2ec49280cf196a)) (q (w 0x6a407640d78066 0x192039c01300e6 0x4dc06b8073028a 0xdc002803100c2) (w 0x24940678095196a 0x370a032c0330176 0x540b9830303ea 0x194035806f0026))))) (q (q (q (q (w 0x46c0678095012e 0x249465a80050062 0xcc20d81370176 0x2cd2032c03700c2) (w 0x1ce65a8925026e 0xe5465a81170b49 0x2f5441f84910606 0x249424d8b37145a)) (q (w 0x2f540208497093a 0x18c0308073145a 0x14018841b0936 0x125c65a8925006e) (w 0x174a039c03300ca 0xe6c1a685a90256 0x104125802d1092 0x32d449280311086))) (q (q (w 0x16a406f4095907e 0xc4016839a819f 0x33c0948cb5124a 0x7c40a28851012a) (w 0x1ac037801301ba 0xc403982c9120a 0x210c0028303109e 0x12744928cb51056)) (q (w 0x19424b84910936 0xcc20d8137006e 0x2ea01bc06300c2 0x265c09c813f01b2) (w 0x4dc0198061006e 0xde492894f0067 0xca030c79910a1 0x125c034406381fa)))) (q (q (q (w 0xca032c037000a 0x14032813901f2 0x1ae1c7883e80cb 0xcc06880fd0271) (w 0x18c032407380ca 0x27bc073860e80c7 0x212c30c8a071092 0x214433f8681109e)) (q (w 0x18c08180650cf6 0x15a204ac4c3006e 0x135425a8a7f0b52 0x281a05dc10f1086) (w 0x74c42485bf023e 0x18644ce87370176 0x19fc425883f109e 0x1f9c04a86810daa))) (q (q (w 0x19ec42880630206 0x1f4c24b80650066 0x4ea01bc03700e6 0x194019803701fa) (w 0x18e0198107006f 0x18c0198985006d 0x11b422f846e8067 0x2b3c4d2875c806f)) (q (w 0x148c0f0866480c7 0x1c042f085e302d6 0x1963108b831846 0x1941e5865914d5) (w 0x1e3414e829b0c8a 0x33bc4e789790ee2 0xec2032c47b165e 0x2dc08c40738b12)))))) (q (q (q (q (q (w 0x338c5c584fc812b 0x1b4435481c2816f 0xb3c558868f0d1a 0xd7c52f82cb003e) (w 0x8ec3da80ad014e 0x246458187768177 0x338a067ccef0e7e 0x16e417d40d78eee)) (q (w 0xa8c4bd86e905a2 0x36412f8c3681b3 0x187c239860281b3 0x11ec2de40dd87f6) (w 0x25f4369831681bf 0x1b9468e828681cf 0x2c469410799b6 0x8ec14341178012))) (q (q (w 0x66c0cb82028237 0x2a422987e88253 0x51669e88128257 0x204a0adc21f1025) (w 0x14144094193838a 0x6a614488428337 0x3694143822f0bf9 0x7a442241af82fe)) (q (w 0x70e1da89fe8363 0x23120e2c77d1025 0x30120e9c4030992 0x2c343958b1f0652) (w 0x16f20f0c99d0b7a 0x280c42d41e98986 0x1c5c44e84d7077a 0x194c2de8b0d0e4e)))) (q (q (q (w 0x64460a41f98eba 0x1c9c38b889d077a 0x194c2de8b0d015e 0x6461868a190eba) (w 0x832103cce91025 0x83e0c68c8d0b9e 0x61436480450d11 0x8ec6078287053a)) (q (w 0x4c210fccdb0dca 0x233464f42278e4e 0x46a114c56b0c96 0x227428d411b8162) (w 0x8ae1f983c1061a 0x20c441789a71079 0x99e23d89a684b7 0x26ea135c0b11be9))) (q (q (w 0x7846718a3b138a 0xd4402586fa84db 0x2bcc115889d173a 0x2c32139c3f3061a) (w 0x1c4c40e42a38796 0x2dfc13642a99046 0x1c1c4ce8737103e 0xace420899d0d32)) (q (w 0x262a165c4030df1 0x11ec21a42cf8e0e 0x13244648bf885c7 0x208421a882685cf) (w 0x212c2b6806485d7 0xbee17e832085e3 0x205a17fc1670685 0x1a5c42e43098162))))) (q (q (q (q (w 0x2c042a2431787e6 0x82e10588128647 0xca646e83a10969 0x83e671809b041d) (w 0x20a2199cab10a3d 0xca460984c90bf2 0x83c422899d19c6 0x2b5433c8b2f1332)) (q (w 0x2a141d08aae8653 0x213c5978999108a 0x19e442880331082 0xca634088430652) (w 0x210219ac0451561 0xcde04d80b10496 0xd1c1368563075d 0xf4477884105ea))) (q (q (w 0x24644cc809b0086 0x20fa19cc54f165e 0x1fcc42043518652 0x204c19c882a86af) (w 0x1a041a88329041e 0x20ac2bf89188673 0xd9434082b286cb 0xca42a78339107e)) (q (w 0x9ae23d826a8567 0x9061208d890db9 0x5ca19cc25d00f2 0xc1b5890b03de) (w 0x15f432141ef8a8e 0x94439e83030636 0xd0457b81ef000a 0xd962a38a9d173e)))) (q (q (q (w 0x27e21bacc591359 0x1044541809b13fe 0x26841da83e113d2 0x123457b8471025a) (w 0xd9418f83751026 0x334a159c2b306a2 0xacc4208851146e 0x1ec428742b38cf2)) (q (w 0x268426483f7076a 0x2bdc23888450a72 0xd4433c868110a2 0x213c173884486a3) (w 0x19e4340881710a2 0xd4441582b31082 0x11c40ba82288567 0x8a657b8c931786))) (q (q (w 0x334a159c2b31085 0x1cdc1d78347150a 0x210c33c8851133a 0x20fc0968bbf07c2) (w 0xbd2159c3290566 0xd410242e79516 0x204a01ac3e1044a 0x1a32112c04f041e)) (q (w 0x121c44943299562 0x10fc08a40cf819e 0x5742348069084a 0x23bc136884080d3) (w 0x576409809b0086 0x5721a8cc0711dd 0xe742a78919041e 0x11ec57b884082bb)))))))) (q (q (q (q (q (q (q (w 0xc7c4d8420f88e2 0xeec420436595ee 0x267439b848d075e 0x2c23a80e686eb) (w 0x13c21b8b310656 0x267439b84b706f6 0x39e09782890806 0x1dd45068c3900d1)) (q (w 0x2104422867b092e 0x2c406782c90fa6 0x26c40b84bb1206 0x2464112893d0d66) (w 0x210c096883f19b6 0x118442040699056 0x205c09987d304d6 0x20ac421884502ba))) (q (q (w 0xf45f140cf80d2 0x2102099c1d706ea 0x205c48c80b1091a 0x210c03480cf0266) (w 0x39c0eb40699056 0x1a401988410a9e 0x2cc2067c84f1086 0xcc420884508f6)) (q (w 0x19ec5a7885081cf 0x33c40b80b101ce 0x213c03480331082 0x2bda034c8431056) (w 0x2c464740cf8506 0x4ce48c80e78136 0x9a453c87211ab1 0x29c05888490d22)))) (q (q (q (w 0x1cdc0258045066e 0xe3c40b899d1232 0x20ac4218069107e 0x211404d81c2844b) (w 0x11c424688ef0762 0x9a0e1caf7063e 0x9e4228abd0e16 0x19ec4248d4b10a1)) (q (w 0x1d442a18027005e 0x10c0548d890d0a 0x2cbc48c87630092 0x153c12281c31082) (w 0x212c415884300d2 0x205a013c2250566 0x20ac11280270266 0x6341f589e6804f))) (q (q (w 0x2dbc3c380ee8093 0x3be1a085471616 0x4ce1ea8a131aa1 0x4bc0228a6f08b5) (w 0x11ec5258527098a 0xabc677873f0782 0x21044ce872b0e6e 0x150c2b941c38066)) (q (w 0x1a4433d875310a2 0xbc424804b008a 0x1d8c15781c3108a 0x2674597872b0e6e) (w 0x210c034854f107e 0x210442782b31096 0x24020e1c0270066 0x1419e80b90122))))) (q (q (q (q (w 0xd04077818b03de 0xcc09b89330266 0x32d44cb85470206 0x247c4744133805e) (w 0x4cc40b818b8b12 0x151c65a884508f6 0xacc034812d005e 0x9c0198841109e)) (q (w 0x101412041338386 0x2434097825d08b2 0x210413b824516b2 0x8964ce872b0066) (w 0x16241d988f306e5 0x211423d8225102e 0xcc42088491086 0x1eec03887d28483))) (q (q (w 0x914112803d0906 0x21040968103026e 0x16403042258066 0x1863dd867b00b6) (w 0x1c41828b710fa5 0x89440b806111e2 0x21244ce872b0482 0x213c42581c30266)) (q (w 0x210408188431056 0x1a401381370066 0x14aa013c12d0566 0x13b2030c3b709b2) (w 0xfdc37b40699a6a 0x2e4424d831d08ca 0x214430c801d0fce 0x20ac40b823b0cf2)))) (q (q (q (w 0x7449f87e68267 0x4cc627867910a2 0x205c11d884f004e 0x1114420401d9056) (w 0x205c0d8801d0267 0x21140968df303ae 0x2dd45b38468803b 0x6c409988c10387)) (q (w 0xdb46f981d7102e 0x9c096801d06c2 0x91418488ce803b 0x17dc420847b1be6) (w 0x21144278027003a 0x13c0eb401d907e 0x1f9c07f81c2844b 0x1f4c11288170176))) (q (q (w 0x1a6449d88410d36 0x2af466d84710912 0x9c532899d0eba 0x30ec427882b0b16) (w 0x20fc00e884b108a 0x226455e88408177 0x30ec05d854700d6 0x764228027003a)) (q (w 0x1423d81e91ae5 0x211442783511082 0x2ee013801d002e 0x2c44ff8abb0a31) (w 0x6c4230884108f6 0x213c09680bb102e 0x9c00e8367108a 0x2ee5a58004803b)))))) (q (q (q (q (q (w 0x3fe20a8b4b088d 0x6c6526895717ad 0x2f6a0e1c36703b2 0x139c272892f141a) (w 0x7a628e84ad0986 0x1a94112c0fb0009 0x2b041fb87e7145e 0x7a433d885113c6)) (q (w 0x336c3cd87810d36 0x9c00e88cb0eba 0x20ac40b823b109e 0x12120cdf303ae) (w 0x18c420f85cb0d3e 0x151c03580ff0cf6 0x4b4013801d0482 0x76013801d0386))) (q (q (w 0x75a120c31b05bd 0xa0e096826b997e 0x4b400e89410431 0xc5c447401d804e) (w 0x2eac44e42b38d2e 0x121463342df870a 0xc5e0308a9f0e0a 0x191c64f81990019)) (q (w 0x2d6418b86cb18c2 0x17cc11d861916ca 0x1d7449d8283102e 0x33bc39f878d0f36) (w 0x20ac4278849107e 0x19a2006c54f003a 0xb7c0ccc97d066a 0x212c53283f3090a)))) (q (q (q (w 0x2a7c1418817001a 0x2114427882b0a9a 0x33bc3b8873f107e 0x744ce87190d32) (w 0xc3c5b9821e801b 0x2c46598749080e 0xcc420899d0e56 0x87c1358816843f)) (q (w 0x34019884108f6 0x213c4248845107e 0x742a7812d1056 0x5c2cd8004801b) (w 0xd1c5b08b58843f 0x34cc1fb81bd13ea 0xec4182831b08ae 0x1cac3b183b50b7a))) (q (q (w 0x26745978d1b08f6 0x75c10f80051082 0x75e424882b002e 0x2c3446083b515f5) (w 0x2bdc114847104de 0x11ec1da8072843f 0x9c10f8841157a 0x20ac006801d0a9a)) (q (w 0x1ce40b8845109e 0x8a45878b7504dd 0x87e40b884f002e 0x9c00681d700e5) (w 0x1ce422801d109e 0x1cc0ebc2251249 0x9c0068017025a 0x106452a8a82801b))))) (q (q (q (q (w 0x249434b4073802e 0xd1c62784c301f6 0x14f44ce85991272 0x1cc002884115e2) (w 0x9140de806b002e 0x20ac0968027001a 0x211400e8849109e 0x2b4053869080e7)) (q (w 0x2da40cc422999c6 0x212c53283f3090a 0x8a418b88510cf2 0x20ac44c853d0872) (w 0x267434c88171092 0x20fc54f8b2f0ec6 0x233a135ccef0e7e 0x9ac420847b0162))) (q (q (w 0x149a135c83f102e 0x33bc39f84c30746 0x157c56a42838e92 0x20fc14187c701f6) (w 0x11ec40b8cb5124a 0x1cc13580331082 0x9c00e800d025a 0x137a141c84f108a)) (q (w 0xddc1a3853d14e2 0x3ec1b884c11322 0x212c3d184c3085a 0x1d241fb83070506) (w 0x249409e847b1966 0x1d8c13580331082 0x20fc4ce8b2f0e56 0x4b4013800d095a)))) (q (q (q (w 0x211400e8849109e 0x11ba09ec073102e 0x9ae18f841918c6 0x1cc40b800d0266) (w 0x1662141c027027a 0x63c0de82df8a7a 0xd41d58813068e 0x4dc424867907c2)) (q (w 0x182c2d48bfa806b 0x14f43fa8593164e 0x3ec260818b068e 0x1d8c424802709e2) (w 0x1cac65983f7165e 0x11ec2c48035133a 0x213c42280331082 0xa0c4928cb5102e))) (q (q (w 0x344158073027a 0x197a0c5c12d003a 0x2dac31f8b650f8a 0x62c42885ab00ca) (w 0xa7414d80351096 0x1cac65983f716ee 0x16243a487710f36 0x20ac0068cef133a)) (q (w 0x249409e801d1092 0x211423d812d196a 0xcc42080b1109e 0x3603988170506) (w 0x19ec00640358d02 0x138c51587d880cb 0x3ec506407389c2 0x19401a80050b7e))))))) (q (q (q (q (q (q (w 0x1ac00e8027002e 0x6f45e98af0827b 0x914002884b10a2 0xd4032882b1092) (w 0x4f40358017003a 0x125c4cf4065804e 0x1f4c0b187ba80d7 0x1f9a09ec8e1007e)) (q (w 0x86a09ec13d02be 0xee436d85e5007e 0x57e14e8c610d7a 0xbcc04d84710f29) (w 0xfdc0af8c0f0baa 0x278c16682d1085a 0x16fc11885ab1682 0x3411d867b10a2))) (q (q (w 0x20fc424884f1056 0x33bc3cd8771102e 0x743ae87811276 0xd601a884b00ca) (w 0x57e40b877319c5 0x26c058806b1081 0x205c01a815f19c6 0xd6032800d004e)) (q (w 0x2bdc03986c511d5 0x2104058810680d7 0x2d644098005043e 0xd400b854d0476) (w 0x74424882b004e 0x4ca039c065102e 0xd440b807300d6 0xd6032800d004e)))) (q (q (q (w 0x1b52035c4491025 0x1b1c08d407388e2 0x1d74336893b053a 0x8ec11882cd05a2) (w 0x2124428884b0b7e 0x19ec340882b109e 0x2c4006801d0a9e 0xd440b80331082)) (q (w 0x14f4561410780ca 0xc141fb8c0d0982 0x62e23887491966 0x86e3e383c3107d) (w 0x86c10fc0170009 0x1d94395818b0a76 0x214442588f7133a 0x1a0433d882b1092))) (q (q (w 0x41c08184e701f6 0x4dc0198841102e 0x740068065006a 0x21a2006c12d004e) (w 0xdec5474027948e 0x1c14482f50152 0x1dc42428c0a806b 0x2a7c2428aa280cb)) (q (w 0x41e1e08a6507e6 0x6c1a388951679 0xe740fd8c550766 0x121424385ba8317) (w 0x1e6c26488f5134e 0x16b42f0421b99de 0xca415042838702 0x1a7401181dd19c6))))) (q (q (q (q (w 0x1d743ac819f0b26 0x27c04e42a184be 0x8c0ee8ce302d6 0x67c2c9869d0542) (w 0x8e12f875d0eb2 0x2c342f083851ae9 0xec41da8abd11ba 0xde42aa83050022)) (q (w 0x211c427884b0ada 0x1d743ac8cef0ee2 0x1baa04ec83f108a 0xd9c0db88431172) (w 0x20ac2ce859f068e 0x26ca04fc99d0e6e 0xed41d883051b3e 0x27c2d48cfd0bc2))) (q (q (w 0x2114083883f013a 0x213c425856d0a96 0x33bc3b8873f108e 0x342f9875d0eb2) (w 0x205a0cfca230b16 0x2a7c3bb81dd828e 0x97e677873f107e 0x262459e8487154d)) (q (w 0x34840de81bf0d0a 0x33bc39f828d112a 0xe745e7899d0e6e 0x2124141882b04be) (w 0x33bc3b88b2f0ec6 0x293c2aa8011060a 0x1d743ac88470ada 0x12140cc88168023)))) (q (q (q (w 0x20fc5328a9f028e 0x2f3c14641999056 0x6fc0de823c837f 0x444218199002e) (w 0x1d8c141873f1056 0xc146778771165e 0x15b42aa817506f2 0x1d743ac88471096)) (q (w 0x1a64527884919c6 0x17cc0cf8ce7133a 0x46006884f10a2 0x20ac300823b03b9) (w 0x6663ae87810c32 0x205c2ab830516a5 0x1f4c0b58c61032e 0x12244208d531ab6))) (q (q (w 0x1914238847b090e 0x135c168878b0c8e 0x29fc330892309b2 0x1e6c3c686191056) (w 0x67e3ae875919de 0xc5c022823f0d21 0x27c0db883f0dd6 0x6640cf85a90b3e)) (q (w 0x20ac2a58ce3000e 0x1cfc4278011108e 0x666669800d19de 0x16dc3828c6103b9) (w 0x67c5c18485090e 0x1e343a2856d0ee2 0x211c425837d19de 0x213c0088619001a)))))) (q (q (q (q (q (w 0xfc01a8794837f 0x25c5d884250f76 0x24b407480ed0122 0x20ac42185fb0fce) (w 0x1a6c39b8cef0f36 0x26c4ce884519b6 0x24c002403599c6 0x1b8c0098cf502e6)) (q (w 0x58c07480ed0a76 0xfc40987bb0d3e 0x4e096883f197e 0x4c58e83d11781) (w 0x34c3e9803503d2 0x6fc4228ce30136 0xdf43a284710532 0x152c2c581991096))) (q (q (w 0x4430c8657108e 0x33bc3cd878d109e 0x135c3c54013801a 0x26c3f585290c8a) (w 0x211c0cf85b119c6 0x18645b2878d0e7e 0x20ac11a8cef0f36 0x17fc4248cd307ee)) (q (w 0x186400984d3149e 0xd6006884f0022 0x16fc3a285ab0045 0x293c42480351096) (w 0x2cbc3c687630026 0x195c006884719de 0x4642780110c32 0x832009cca10529)))) (q (q (q (w 0xa5a009c0131942 0x4e6508013048e 0x8e3718dab02e5 0x32141cb83f71935) (w 0x1d743ac899d0e6e 0xfe20c8c84806b 0x12049caf1043d 0x130c5a140d386c6)) (q (w 0x58e45883f308e2 0x204a0ccc8a50fd9 0x1d64027830d072e 0x67e671809b0eba) (w 0x6fe2cb83471955 0x269c0eec471016d 0x2d3451341e98992 0x9940b94235806e))) (q (q (w 0x230450e8302847f 0xa541238d2a84bf 0x121c06642478526 0x269c51d84fd0c42) (w 0x132448c8a370436 0x1dc56e871e8527 0xa4c41540778992 0x334c2ec858b1086)) (q (w 0xa4e008884f0be6 0x151405b86c31311 0x2744208471090e 0x4408382e3086a) (w 0x162c4218847109e 0x33bc3b8873f1096 0x276422800d0526 0xfcc24384850169))))) (q (q (q (q (w 0x27426489a7150a 0x162c42788451476 0x33bc39f88431096 0x276149899d0e6e) (w 0xd60cf80351081 0x125c5a680411711 0x2c43b98841027a 0x32fc4098035102e)) (q (w 0x211c096883f127a 0x20ac42189190136 0x27433d899d0d32 0x1201ac011001a) (w 0xebc1ae836b0c92 0x114452440b585de 0x23fc1a38299096e 0x1405187d30d0e))) (q (q (w 0x211c05a88411176 0x267439b809b1086 0x2c405a88408147 0x27401a80a3102e) (w 0xa4c42589190136 0x34427882b0022 0x121406684fc806b 0x29a42648a37090e)) (q (w 0x210c51d891910a2 0xfdc28a8ab0813b 0x51c043897d102e 0x21042388487090a) (w 0x19e442582e3086a 0x4451d809d0cae 0x21242a48847109e 0x1cdc41588431232)))) (q (q (q (w 0x2760068035133a 0x102c3b783b90485 0x1ec21686910e42 0x20fc1348a79008a) (w 0x210c48c80071092 0x1ee4ce87371056 0x2104051cb450009 0x1dcc01889c1102e)) (q (w 0x584038806f0fa6 0xed4108805d0f76 0x16ac46887e719fa 0x15b433d88510b22) (w 0x211403d86811096 0x1a6439b869b013a 0x267466d87710f36 0xd4424891919de))) (q (q (w 0x213c41580111086 0x2142018c00d108e 0x205c33c8229062e 0x26c40980450026) (w 0x33bc39f8ce3009e 0x20fc4228011109e 0xd66a181628027 0x33bc532806511b9)) (q (w 0x19623d8a3e80bb 0x30ec03280351081 0x4441f80131096 0x2114018884f1056) (w 0x1a1c20e80048027 0xd61b380170e1a 0x27a447e83830221 0x5c1b38bc1006a))))))))) (q (q (q (q (q (q (q (q (w 0x34008801300cb 0x294c3e040138062 0x67c184406f8832 0x338c04d806f1082) (w 0x211c008883f0cf6 0x1be0098031001a 0xe745e0803512b5 0x44006801300de)) (q (w 0x10d442540138062 0x195c4cf84710cf2 0x21041718db6806b 0x205a01ac657006a) (w 0x214418b822902ca 0x338c04d8045006a 0x440188847109e 0xd60068cef0e7e))) (q (q (w 0x12037c0931131 0x2c4038c81715e2 0x5c037884119c6 0x440188035107e) (w 0xd6009800d0a92 0xfe671809b007d 0x2ca420684750771 0x19ec4258851135e)) (q (w 0x2bc02286810d22 0xfc4208ce30152 0x1e343b88847107e 0xfe4ce872b19de) (w 0x1bc420870700e1 0xd4422803f002e 0x1524424899d0d32 0x4442780310026)))) (q (q (q (w 0x2bc3334011801a 0x1cac3d682af092a 0x1992009c99d0e6e 0x1c6a018c4b50302) (w 0x12c0228a1908fe 0xcc42084b7025e 0x10dc23f8b7c806b 0x133401a84af182a)) (q (w 0x1cdc39582af09a2 0xcc420830d133a 0xd243a68acc807f 0x1e3427e84b507f2) (w 0x1d444ce873719de 0x3052037c6fd0f0a 0x227401a874d095e 0x1cac38c875100de))) (q (q (w 0x2104186899d0e6e 0x227401a406f8066 0x21041868a79069a 0xdfc55140358066) (w 0x16b46b5407185f2 0x1c6c00489b280f7 0x2862004c47f089e 0xcc420809d825e)) (q (w 0xd40378544816f 0x1be4ce87370e32 0x2e141a78009016d 0x33bc3b880331082) (w 0x13f43ae87590ada 0x264ce8737096a 0x11403e86911ac1 0x1f6395804b08ba))))) (q (q (q (q (w 0xfdc23182b90981 0x139c22d845d08e2 0x210409b830d025e 0x267439587190066) (w 0x210423d80b6819b 0x18d453540b78066 0x30042b68db68223 0x44426484c710a2)) (q (w 0x32cc182830b07f2 0x205c05882270e92 0x1cdc05b883f1842 0x26743ae878d0e56) (w 0x34423884319de 0x2104427884508f6 0x211a05bc0110066 0x213c422847b013a))) (q (q (w 0x34019883f1082 0x30a4409409d8022 0x20ac08d817502fe 0x5c0198841108e) (w 0x340088c21102e 0x1ec424412f860a 0x13c460088e517b2 0x15b41be8851085e)) (q (w 0x4bc5fe884b05e2 0xc141858cb307ee 0x1dc43c6872b1276 0x26743ae87490e7e) (w 0x32d4423821919de 0x213c422847b025a 0x205c05b80331082 0x34008809d1842)))) (q (q (q (w 0x1bc01f800880f7 0x1d6442583790ada 0x210c009875d0d02 0x1ec423884f1082) (w 0x440198aa1107e 0x293c1bc4009801a 0x2406688468027 0x4410c800d107e)) (q (w 0x27a004c07b025a 0xb5c1da8a4f1642 0x26bc4258851075e 0xbd41a386810cf6) (w 0x211c42788410a96 0x1dc4421800900f6 0xcc4ce873719de 0x18aa01fc00d0022))) (q (q (w 0x246c1fb83790a7a 0x130c29884f309fa 0x1be3ae8759109e 0x14ec1da8059182d) (w 0x1bc6808ae3093e 0x4dc09f87bb0cf6 0x1dc4004812d0432 0x1ec01f868119de)) (q (w 0x16600680111086 0x14ec29e87a70c55 0xfdc48d84c306f2 0xebc1a384b7096a) (w 0x4dc02c867b07be 0x1d644ce87370012 0x213c01f86810eba 0x34008884300f6)))))) (q (q (q (q (q (w 0x16ac02f85e280b3 0x1eec33d88511652 0xfe41a583ce80bf 0x30e427e84b5064e) (w 0x267439b851d0986 0xdf430b877880df 0x1bc29d84710f4e 0x19ec1ef88511652)) (q (w 0x1524424805f00aa 0x1a04425856d00b2 0x210c6778771007e 0x213c0198841026e) (w 0x211c09680110432 0x241ce807b001a 0x16600b8224807f 0x4410c8009007e))) (q (q (w 0x4633e8009825a 0x304201fc6770011 0x2b9202fc8dd0f7e 0x3244696406f818e) (w 0x26ec0c8407b98e6 0x27e1558880813b 0xfcc0b184c301a5 0x69c67140b78832)) (q (w 0x1ccc27a40c78916 0x11411440cd8a5a 0x11b42078c9481a7 0xed4586412f88d2) (w 0x16244888b0c827b 0x2bdc2478904827f 0x4fe23d813e82c3 0x6060ba8beb139d)))) (q (q (q (w 0x12007c3f7001d 0xd020c8c017161e 0x2bd4672419f8952 0x125c3b941a78112) (w 0x89624c81608433 0x101c130827106bd 0x1814300817d02ee 0x19b449d87810236)) (q (w 0x5de058823b0eba 0xc0a130c4d50bd1 0x9a62a380ff0e76 0x9c610a821312b9) (w 0x28dc149c1e91081 0xae61e382628543 0xbc643581e91109 0x356c1f988a900a5))) (q (q (w 0x14e34586910d46 0x14c010801f0b2d 0x1dc439f85ab152e 0x7e597876319de) (w 0x26ca029c48517b9 0x1d743ac81830016 0xf1c03888dc8307 0x130c4728c8480e3)) (q (w 0x10644cf84710b7a 0xa8e24382a285f3 0x236a185cb7b0ab1 0xc944f8431b8096) (w 0xce467143259a6a 0xc52193cb59121a 0x2c405680a70e12 0x33bc3b88070862b))))) (q (q (q (q (w 0x2304645825e80e3 0x1a8212fc3030632 0x14600380510d12 0xca6059876b1b9d) (w 0x1fd401082df0e79 0x6f402a839d00a2 0xd5a028c239045e 0x267449c85bd0d2e)) (q (w 0x86e30c821a85bf 0xcd6624802b1951 0x249c168805703cd 0x2474625800480af) (w 0xfcc18688aa83cf 0xce623c84730782 0xd7a19ec47b14c9 0x11ec3cb4341836e))) (q (q (w 0x2c4c59988dc8693 0x3345328890869f 0xacc6088c1308f6 0x1d4c6308694819b) (w 0xb441fb88410a82 0x297c4f180db0c02 0x1b9411d854f0c32 0x36e3ae878119b6)) (q (w 0xace0b183391081 0x10d4242807112f9 0x6bc21b40718546 0x11c55483230166) (w 0x162c0bf830d1b4a 0x1d743ac8cdb0dca 0x7e64d381f8835f 0x30c2034c06903b1)))) (q (q (q (w 0x271a191c5ab09b6 0x24e42948b0d114a 0x15443234357933a 0xd8e11d8619193e) (w 0x2f9a1b6c56d13c9 0x61c40942d585aa 0x7460e88812830f 0x204a0e4c1c91025)) (q (w 0x7ec0ea41cf839e 0x7360e6881283ab 0x204a0c6c18d1025 0x88440941898312) (w 0x87610e88128443 0x204a1b8c9bd1025 0x1d6c40941eb83d6 0xdd64fe881286e7))) (q (q (w 0x2f221bdc1fb172d 0x7ec45b437f83f6 0x63e0fd818e8703 0x204a1c1cb151025) (w 0x2424409438598ae 0xe2629a8812870f 0x204a1c7c9fb1025 0x31f44094391994a)) (q (w 0xe560fd8cac8727 0x204a1cbcaab1025 0x274c40943a19b56 0xe960fd88a28747) (w 0x204a1d3c1fb15fd 0x7ec36f43a99c2a 0xe2e1c58812876f 0x204a1dcc5ef1025))))))) (q (q (q (q (q (q (w 0x1a7c40942238446 0xcfe19f8812877b 0x204a1e1c5ed1025 0x26dc40943cf95d2) (w 0xf5660f881287a3 0x204a1ebc52f1025 0x2e4c409406780ce 0xf76696881287b7)) (q (w 0x204a1f2cadf1025 0x278440943e7887a 0xfae619881287d3 0x1f521f6cbcb1025) (w 0x2a4c40943ef83f6 0xff63ee881287f7 0x3542204c7251025 0x2604409440b83f6))) (q (q (w 0x103e3d58812881b 0x204a041c0831025 0x25c44094205840a 0x41608288128823) (w 0x204a209cc4b1025 0x3d440944199902 0xd560fd835481eb 0x204a106c20d1025)) (q (w 0xf4c409441b8ef6 0x10760fd87b287a7 0x2ae2104c2091025 0x8c40941fb83f6) (w 0x27e04f88128047 0x204a0c5c18b1025 0x79c4094247848e 0xcd619a881283cf)))) (q (q (q (w 0x204a03dc07b1025 0xcc42040498092 0x10b65bd89d88853 0x239221cc1371951) (w 0x1bb221ec3a711aa 0xb4415d411f823e 0x1e0414d87c30372 0x1d742ea86e50d36)) (q (w 0x1f9a21fc23b19b6 0x112626d844181ee 0xdfc0c782fb06dd 0xdbe23b884085f7) (w 0x1720c0c3050301 0x21021a2c3450852 0x243fd444d8332 0xec40bf863888a7))) (q (q (w 0x178c1da82110416 0x15b42cf85a90bc2 0x1d743b887590682 0x20ac423884b1196) (w 0x2e5222bc84f0a96 0xa6c0f18af3184a 0x1c643958a990852 0x17428083450ee2)) (q (w 0x20fc465899d0ada 0x211c422884b1876 0x115c32b858b1056 0x120f1c679109e) (w 0x10d442084710f9a 0x104c1f5813705c6 0x1d646b64345908e 0x1c62b6875d00e2))))) (q (q (q (q (w 0x80a22bc6570b16 0x18c36b81b90426 0x18e0bf856d19b6 0xd140bf84570852) (w 0x211c42788451096 0x78c32b858b04ee 0xc2a1a2c82b08a6 0x17441f430b8a7a)) (q (w 0x211c422884b1876 0x1761a286570b16 0x114c13b84130872 0x18c4254345909e) (w 0x174214882b108e 0x213c1a281e30b16 0x34bc421405d8cf2 0xd1602e868283c7))) (q (q (w 0xebc4e8835d0469 0x12241da88410fa6 0x29a447a821b08f6 0x162c20989611086) (w 0x3dc1ab435d90a2 0x8d43e9848914d2 0xd8c14283550136 0x1b94677878d108a)) (q (w 0x21443ae878119b6 0x210a1abc17f1056 0x162c2a5821b074e 0x2fc1aa823486c7) (w 0xd5613b835704de 0x210423d819914d1 0x1cfc1ae836306aa 0x1764229827719de)))) (q (q (q (w 0x21444228847068a 0x345c3f3435580ba 0x17642c587b70436 0x1744288845068a) (w 0x28021abc4531056 0x4d4534811902a2 0x104c4e88ae505f2 0x2a8423d81f88233)) (q (w 0x9dc1ab81191082 0x174428884508a6 0x2d6a08cc355107e 0x1b94140828500f2) (w 0x1e6023817f19b6 0xaec02682390d21 0x1e463081b905a2 0x1a6c18b8119008e))) (q (q (w 0x20fc6778cdb0e7e 0x211c422885106aa 0x10e2026c05d1056 0x53203cc2770826) (w 0x1aec4a886b70792 0xb4c32d865d0f16 0x188c05987a105a2 0x1cd414285750c42)) (q (w 0x1cfc0bf847b139e 0x1b944718cef0f36 0x52208cc42919b6 0x7e65e083e101ee) (w 0x14241da863f1aad 0x10a40fc8843155e 0x211c3ae875902fe 0x136432e85c083f3)))))) (q (q (q (q (q (w 0x53402d8a6b174a 0xb4416986bb0d6e 0x1e3439f842908f6 0x6e415d405b99de) (w 0x11c059827b13ae 0x16c0fc883f1432 0x2aa408c829d0536 0x336c372869b11c6)) (q (w 0x211c428807902fe 0x17422980091056 0x134214847b068a 0x19ec026c84f108a) (w 0x1760ac800480b7 0xa0203cc175142d 0x1d1464f81198946 0x336c3728cef0f1a))) (q (q (w 0x15b40bf85550a7a 0xc20acc75d0eb2 0x1e6c42184d517de 0x1f9c4ce873719de) (w 0x349c50689610063 0x114c20988511056 0x21020fcc05b04ee 0x26c22a847108d6)) (q (w 0x278c143837d07ee 0x336c372823b0c32 0x1d644d983050f02 0x2fc61542398eba) (w 0x9bc11c80631082 0x5fc4d9830502b2 0x9dc415884710a2 0x16c229804d0b16)))) (q (q (q (w 0x16e0fc875d0eb2 0x16c42586810099 0x16e33b804d909e 0x20fa031c7070ff5) (w 0x2fe4158847035e 0x5fc1438b23197d 0x1b9441588470476 0x15ac63641f999b6)) (q (w 0xc141fb85570dee 0xa1c04d846d08d2 0x1d743ac8cdb0dca 0x16c1a082088473) (w 0x1b9464f81750a96 0x12743e9420999b6 0x338c13e80a10472 0x1acc11d80631082))) (q (q (w 0x1fec423804d19b6 0x8a41ac427d8532 0xfcc02288f509ae 0xa0641f8c3b00c2) (w 0x826415827d0411 0xa763f381530f75 0xfac42185fb1ae2 0x2b2c422884b10a2)) (q (w 0x1cfc104854b00b6 0x336c34d8cef0f36 0xaee415899d0e6e 0xfcc47a8d170e85) (w 0x212c428883f1876 0xb4e677873f108a 0x826104805b0576 0x211c13e817f193d))))) (q (q (q (q (w 0x8244158cdb0dca 0xaee4aa87e684fb 0xe9c42888430bf6 0x1e6c415854b00b6) (w 0x1cdc66d869b19de 0x8e442042f9933a 0x327c23883390532 0x30ec0bf8a6511ea)) (q (w 0x211c4258851107e 0x1b94677873f0476 0xbe44ce871919b6 0x824422882b04fa) (w 0x82602d804d0b16 0x10a411ccb4f1085 0x2c645cd427d90a2 0x227c0588347086e))) (q (q (w 0x1c64422884b0ff6 0x20fc18682f9933a 0x10a4019827d0ffe 0x152c02d88471056) (w 0x258404a43178412 0x2e3c3e981351a4e 0xfac550899d0e56 0x25613b8413108a)) (q (w 0xc5a19cc1b71881 0x10a40198137012a 0xe9c11c43178412 0x21440fc882b0a96) (w 0x824214813700b6 0x55427b41f9862e 0x20ac56583eb1086 0x19fc0fc420990a2)))) (q (q (q (w 0x58c42041f9809a 0x18c149884282c7 0x1acc3fd884500ca 0x1cfc38c828119b6) (w 0x21443fd8cef133a 0x162c42388451096 0x200a031c1f900b6 0x19fc0314065869e)) (q (w 0xa064b08063809a 0xfac6b886510539 0x211442588511086 0x18c0fc805b1056) (w 0xb4c1408cef0e7e 0x211a031c06300b6 0x1d641d3853d085a 0xa7603182818eba))) (q (q (w 0x212c05f8163107d 0x33bc39f884503f2 0x155a0b1c29d00c6 0xec413183050bb6) (w 0x13241da83cb078e 0x29a4421817f11ea 0x1e6c423884b10a2 0xa763ae875919de)) (q (w 0x214461d88f51085 0x21140b1829d062f 0x13402d863b00c6 0xc4428406383f2) (w 0x13433f80628063 0x58e019832480c7 0x132469083470d0d 0x1cdc01988450ff6)))))))) (q (q (q (q (q (w 0x16c4288843133a 0x9dc0f3806302c6 0x19b20b1c063026e 0x156403e817b01b2) (w 0x2c429e852108f2 0x1fec17c8ba50a1a 0x1e6c39f88451876 0x2674395871919de)) (q (w 0x344428875d0eb2 0x10a441f830d132e 0x1f6423863b095a 0x21143fd80b10635) (w 0x1f4421817b8852 0x16c423882b107e 0x58c026806303f2 0x10a40198137012a))) (q (q (w 0xc2c1d3407d80c6 0x25ec15b8128812b 0x2a6c0f28287059a 0x1fec26480b10ec2) (w 0x1e6c5978429108a 0x1a6c37286d719de 0x265c068817f19b6 0x6bc41f80951086)) (q (w 0x211c415885102fe 0x10a40fc805b0c76 0x1343ae875900c6 0xa0403e409580fa) (w 0x18c21481f9017e 0x13a415e416380fa 0x336c264869b165e 0x3541d68526835f)))) (q (q (q (w 0x4a4542897b068e 0x1cfc1438285056e 0x336c37286d719de 0x1d743ac899d0e6e) (w 0xb3416884c902fe 0x214442181af18ba 0x18ec42388451096 0x18c0fc805b1056)) (q (w 0x58c04a807d009a 0x10a40fc807d017e 0x16e026867f00c6 0xd7a031c1e91085) (w 0x74c421407d8376 0x16a42b34095908a 0x2fe2d3859f068e 0x2563fd80b10129))) (q (q (w 0x136026867d00b5 0x36202dc4450ff5 0x3742908479032e 0x2c43a4811b05e6) (w 0x34421488450ff6 0x1b94677879b132e 0x1fea06ac23b19b6 0x23ba06ec0171a52)) (q (w 0xc7c4f687fb13a2 0x210c23d81e08253 0x153c0b1c84f108a 0x374420839d009a) (w 0x74094804d003a 0x743fd40dd809a 0xfd415d4129809a 0x25844228c3b1086))))) (q (q (w 0x3744158129035f 0x212c19e883e81bb 0x21040e9c84f108a 0x4a433d810483cb) (w 0x330a0f3c0dd009a 0xdcc02e41f98136 0x1f4c0fc828702ea 0x210466d866f0dca)) (q (w 0x20ac02ec84f0476 0x79e0f380dd0252 0x30ec535811f0575 0x4dc427884507d6) (w 0x1f98852 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1117024664419754081),(4,16644522015),(6,136354945515551),(7,846849522110484114960512827464),(8,16174759967),(9,108207716346633456483983430),(11,14698537099),(12,7674746342559779528844),(14,1117021915707818015),(15,2535581007247903439780502973857798),(17,1058446529826791470),(19,8634085152673193787484),(20,932345738648887327),(23,1058472921126355058),(24,9298217478919282982971),(25,1761313),(26,7018540703383674711204482638946335),(27,118211393142934),(31,16980066335),(32,995415378846400626),(36,1053969318881452078),(38,129208052826167),(40,2576034192180425337551266979949396744441413655),(41,487304456113845770582258270127587676749896),(43,174853943860758045621876286740250413507149857870457325592967987217),(44,14698537117),(45,86867257516064),(46,5030619481534051669790126303010862),(47,623987673857707785885539631135),(48,12987070831176561827872),(49,8043748758783235719199),(50,623994323614131779300587995166),(51,932333643283652654),(52,139103993290959),(53,9150666051479267491886),(54,8892262985417624748168),(55,8486470661088258187378),(56,2515318406800869495211766445293600),(57,8302025738897042055257),(59,512544958775088601273431482390),(60,11408883751),(61,824257697587224622),(62,517946396431998987),(63,534854176828936409132123234440),(65,132503701921838),(67,68312278770055771986509938),(68,14161666199),(73,1017933926202007666),(74,4543799540832284679522109958316064),(76,1121514516997365874),(78,8275507875632336085717309616029727),(79,9187316318854703898670),(81,8634044614227690340466),(82,11437526309087280939033),(90,8670983142771040370802),(91,7139950463207744752818166036029472),(93,129208119541874),(95,581900129045392941349270601788),(98,8671010164365583343730),(99,67959215394035584199972730625738399754),(102,58491143595847221928563082456961048608),(103,9150666051479267893455),(105,1842015681995079711),(106,4543650978053747954618348427730977),(107,2454411749915450809180565459435551),(108,63140865398117378243453527212329074712),(109,571966081546338682240187719735),(110,614090803705704117322767589408),(111,544988887400505376),(112,981871590655582346),(113,1013423727491358865),(114,752164366870962246),(115,1040445317067300887),(117,69521130730622216419066004),(119,41210936229538909918150507829535121522),(122,1058472368820109358),(127,71032915284526946693070962),(128,1121499123901980838),(129,86871888511009),(130,76170849999845026569764896),(131,61151627521332319459823603763085172768),(133,102816753819818),(136,856717076402103849366367985751),(138,544759510679549847462653100178),(139,63229100089351),(140,93700089475438910080737318),(141,93695994163116321102151711),(143,418867204294189085),(144,1558298803491717149),(145,123705729720470),(146,132503030603822),(147,711617125475205175),(148,1117021912687689783),(149,1012735900725291188677219966999),(151,8523382169133892862102),(152,12618554848791562485782),(153,117651435421727),(156,86871888822305),(157,86871888756769),(158,114905475383328),(159,571990864525559706897199923231),(160,83569393541151),(162,129205167005742),(163,126456119107681),(164,123155772473377),(165,100066162573463),(172,36574175471406391864254511),(173,132503030833198),(174,4685749180932399450771056817864735),(175,100065758937119),(176,1121523315238363336),(177,614085967374745421759193399328),(178,136354878382177),(181,222104838832168),(187,34760233267604642710544415),(188,31131758528153741401669642),(189,67705675533467320702132257),(192,8522940745992001486887),(193,544997684231462919),(195,100616656707630),(196,127004935774254),(197,38884340954569406796321739558629801990),(198,127005875298350),(199,1040455772025569327),(200,1040451924875927702),(201,102815948431406),(202,1053962173935108211),(204,871580820129416288927610495008),(205,1121523314097201198),(207,74962071826276326110314610),(208,12550152225),(211,1017927325373775986),(212,119854485700695),(213,968390482211733654),(214,129208119910446),(215,8855446074957484220448),(216,8523409193480704614602),(217,136355549880457),(218,7416487435123968778406),(223,109416088642281954316476458),(225,1058472921126363343),(226,8855495628299160141870),(227,123155772538913),(228,129204227498030),(229,138546586230899),(230,102815813951534),(231,129205167022126),(232,129204093018158),(233,9150666047629633970208),(234,837764100167647279),(235,1008926723658563617),(236,129207382008015),(238,7932514332894577295391),(239,60149737269758787654810196241998233606),(240,284757040223115862520848039968),(241,981899626121273376),(242,9150666047630171815968),(243,614090803705532941500238118944),(244,7932662954980949622815),(245,12684992558),(246,118211594076249),(247,4766938251050645703121184612245618),(252,5030631863957128007480135492419617),(253,71032915284523648157630511),(257,1360113478899417126),(258,5111763977948954719381431925219374),(259,1058470170803527726),(260,34714522342964818508067140423743672623717321433134),(261,11812552750),(262,101716906524718),(263,1040445321497026649),(267,55616380669045303061651592),(268,8302012232489628852247),(269,309521584070644009649404862496),(270,97318390079534),(271,14698537106),(272,97318121644078),(273,132503433453614),(274,9187519000082476818547),(275,15533140412437671641110),(276,1842002486312034314),(277,32156849903345165088026223914710504380701331423263),(280,37783101309035419481268255),(282,7933032308978427805810),(283,307043890308155370335036063782),(284,8043343429318543368247),(286,1053944578527281198),(287,945857638117474418),(288,1040445326933696657),(289,1843312),(290,15503646766),(291,6789226072424991047726),(292,102816485367922),(293,1058472920454709362),(295,102816619585650),(296,100617327632498),(297,76171182126839191989338268),(299,9334894774494520754291),(300,104580717400720310513917982),(301,5111781306087596138159009786445856),(303,968390482010407065),(304,4612095891077415190557),(305,7707625170669437038695704552898632),(306,115461137539186),(307,4612231007314721300512),(308,596758131850837812301245366386),(309,69823546725036846611693599),(310,2332729673507765141262236626706442),(311,136351656902713),(312,279792282563706816537764642822),(313,263428914408203592401049964223101294572569326965227551),(314,75264635128894884081279129),(318,9298140861094259253281),(321,111234531356220838533414989),(323,1396146124410372118),(324,63228093358167),(326,1035891143395065898),(329,4612122917624793530399),(336,563003285842427935),(337,544997683828957216),(340,579421831557859770564293869599),(343,104584701379487241093767187),(345,32156760565629833649086971817806241650558305427488),(348,517249969341432040698140380590894528208968),(349,1302556),(351,34760011924705550203838506),(352,1040455773099507878),(353,172627285393450),(357,37783396492986990186684445),(359,57494912166266088324436146942078353439),(361,9298240000219310972960),(362,2535598341431173753980246311804957),(363,4612231017210795745367),(367,8523328073703642333216),(369,307045703955184262902547406880),(370,132502292406318),(371,12766083761536674521175),(372,109416273159295822887477290),(373,41210733274188887150868609200074178592),(374,5755866086190589894703),(375,8302003222002040750194),(376,623991301078208245865556213791),(377,11437373169657520209951),(378,1558308699096408138),(379,16175120567),(381,39050758172415139412712453092930568239),(383,4543715363933145492492729298616464),(388,100061396852759),(394,23576710133417695275835402),(395,9298239996920775581728),(401,114852565058373787259985949),(403,34458333727990773306359839),(404,503637012845616319352831089184251855388682),(409,17780392067639157665472765989098807306),(410,1035927980592062510),(411,8671010108833265868823),(412,126456051384363),(413,118211393167510),(415,1135036313881370670),(416,94015962177591),(417,55616786528941771532173456),(420,309521584070576445207083221021),(423,5111761499046967536030421218492446),(424,1058472920455176375),(431,63225878470698),(434,1058472921126330575),(438,36574175471421784959795225),(439,1558363126532636763),(440,8670987641972487200814),(441,129203757473838),(442,11409891374),(444,13208949747138566045766),(445,8560329705972183662639),(447,8670987639222432776239),(448,69520097640877802478526511),(449,101716235460654),(450,71032730812578761746235438),(451,129205166981166),(452,132505043820590),(453,132506922868782),(454,34156139364758386114945066),(455,842270998464127022),(456,846779545893888046),(457,842274846687969326),(458,8707921672960638025775),(459,9187537021624724111406),(460,131951059410991),(463,1080977166776893528),(464,100616656527406),(465,102815948218414),(466,8486470650642897723439),(467,8670987648569691291695),(468,9298240006266691870766),(475,8486344547652093501487),(476,1085496716705226798),(477,1558357079218675799),(478,1058470171943985198),(479,4612194978516896579613),(481,1085496714893525038),(487,581900130816564151433211117614),(488,1062978719843835950),(489,108208159072944796153200686),(490,1139539913509019694),(491,1058470171138678830),(492,10738720925),(493,963884131992821806),(494,824257699667869742),(497,1040450275608084527),(498,1040432681274720302),(499,8670902060382340440110),(500,1058472918374604846),(502,1040455770146414638),(503,4685796232327918672635962653032495),(504,1080987069898670224),(505,12987016787981905813536),(506,3579078221850168524829),(509,1085454931639541806),(510,1035930730847363118),(511,9150643533480057020530),(512,9298276008122253205596),(516,9298240006267967332398),(517,71032730763038616022237231),(518,102815814008878),(519,571994192503022838055887429655),(520,96768634216494),(522,120410819158130),(523,1121513417150193778),(524,128655344058414),(525,8264938577274283081761),(526,71032952232041246001872943),(527,120410684416114),(529,8302021239149329752179),(530,981901281160478835),(531,1794235),(532,704545),(533,136905640812658),(538,307045703955184262902547415072),(541,128655343083563),(542,7505073451668582870645960121663535),(543,20771641892938202008934586470543843375),(544,14698143772),(546,47832447057951),(547,71032915243979706371031154),(548,986375737957949533),(549,73752592536779443454320793),(550,871580820129447861405612777504),(553,16644522142),(556,1540279456911474710),(557,1540279456911376406),(558,1540278906820018198),(560,127008023109785),(571,1558308699163549783),(576,10604437536),(586,103367400792108542871592982),(594,131953543487632),(595,75263048690874751508447377),(601,190221686366290),(602,190221686366282),(604,136899802136609),(605,102266796138556),(615,1117024664420090039),(617,1053968764427460658),(622,134155586650226),(631,8633778838071021101103),(634,8855419053355559501905),(638,6174761042),(639,968374537145335946),(645,12618009843415447429145),(647,3579082725447983947798),(648,6936839127603273488371326264623110),(651,119857237205085),(655,117269752542751101043810383),(659,1585320401323098192),(661,1585320401323032608),(662,1585320401054597152),(665,623994323983093688972834766890),(667,102816619053134),(675,129208120270962),(677,15436898419),(678,15705333875),(695,4612194984015260409898),(697,109412398870107956041179215),(699,134155586912370),(701,36271648864101102147436584),(705,12618117929806504124441),(706,1080992019110232231),(707,1040432681274490926),(708,8523328116583991533599),(710,15167807602),(711,486447589735653418),(712,940939013525403961419945697309),(714,102816350814322),(716,58830449360938),(720,986407077931991126),(730,124808731189362),(734,53332488683552),(735,9298276037814301646908),(738,972895731106177048),(740,76171477279255116050219122),(757,1085496717980950735),(760,8892371099301170503857),(764,71282305685716634040921000708099268631),(765,940939013525403965817992208413),(771,113643491678320666228826199),(772,134704335896755),(773,139104664330354),(774,136905641074802),(775,129757606928499),(776,1017928977057505394),(777,129208119550066),(778,1017931725836279922),(788,1139547610090455154),(790,1058470171474722986),(791,9334998371030180708458),(792,76171477279255118197964914),(793,8043753311868605218931),(795,9150566931049000927325),(800,8892389116448727556303),(808,563012631691485213),(809,424),(817,7933032297433958342770),(825,9298240006267967348906),(826,8265123180324087021600),(834,213856219643910),(835,126458200187082),(839,222652312666118),(840,224851335921670),(844,3514655),(845,3547451),(846,517973337956999210),(851,9150593986729276547159),(853,3383583),(856,126037084298727963754987549),(857,3547423),(860,3318049),(863,220455571390504),(864,129206173704365),(865,3187043),(869,3350823),(870,3186987),(873,3187015),(874,8302025743848468324497),(875,3547439),(876,1918682085339255078928),(880,1035928531555762223),(882,3547447),(883,76171182108771461058199608),(888,129205167063086),(889,13872496542762679066649),(890,481935193277063238),(892,37783396492986989851140125),(894,3285347),(897,136355885244595),(898,224306009833544),(899,1288077325875019807),(904,69521278376644494559953011),(905,4243233072146943696927),(906,127005875372078),(907,3481935),(908,3514703),(910,129204227285038),(913,4612231017211466883163),(916,65893947393870761792094364),(917,3514711),(918,563008783400951837),(920,3394610782210772688918),(922,66528238829624),(923,3514715),(926,124259109585010),(929,138548934877277),(932,396364600662482975),(933,963870386419859479),(935,1121499123700285554),(938,13356357008817132494890),(939,1121520566459342962),(940,3449191),(942,420),(943,297137346941367964621597106216),(945,3416427),(946,3481963),(950,68723436568605),(951,3948067152569081397327),(953,83566574952471),(956,9003029041347177382002),(959,3416435),(960,3449203),(961,3039585),(967,7933045809333962793113),(968,623989487689330235919275655198),(969,34154073086199163196268562),(972,563012083009585200),(974,563016481593065532),(977,508960090381549647),(980,72543592885088743304986653),(983,123709756661965),(990,1080987069696835665),(997,9298140884736309698590),(999,8043748798918967836787),(1003,827043686533867342118183862342),(1005,9297996768449929895991),(1010,116562125734033),(1012,123624987840968476690931730),(1018,1040451924674601105),(1029,70730646661362233630933022),(1032,132502560841774),(1053,104581381609640746623664220),(1062,1121530463204606041),(1072,59487983428382150590640564383324520527),(1075,8458388799046729633446774136520764),(1094,74962256293718162583183475),(1098,409868250168680467),(1100,8338914727845095194738),(1101,70730646931632093518160043),(1103,12322934001327489499206),(1106,129207314800721),(1108,12987016787981905428497),(1110,134152969150578),(1111,6863017558367844589683),(1112,12987016787981637378080),(1114,129206509478033),(1117,1058472370632253579),(1119,72544072590571531473723507),(1121,1053968764359983142),(1125,3383355),(1128,563012083009781840),(1129,517972787932479526),(1131,1121520564580032626),(1132,3099395317540793450536),(1134,53332488618016),(1135,3481959),(1139,108203325485551235583762470),(1143,127008023109782),(1144,123708951281809),(1146,563003285842821152),(1147,3473467),(1148,544997684231667760),(1149,123705729663121),(1150,116562259992721),(1151,828762947018973298),(1155,846779546565165170),(1157,68312352552513623454531698),(1158,58827899101231),(1159,1135043461982617785),(1161,1139534962686836850),(1162,4612194984015730008106),(1166,10738720915),(1170,123155906789409),(1175,121504357154906),(1176,123709622419609),(1180,3514721),(1181,3449143),(1182,13825720464),(1184,1794205),(1186,8670902070828439232627),(1188,3416379),(1189,4612194984015663063088),(1191,1532061),(1193,10671595666),(1194,1302685),(1196,1040449725382910154),(1199,14698143890),(1200,1794207),(1204,3383639),(1206,856725237389638850566653927454),(1207,117659959279767),(1210,9150593984536427307062),(1212,3416445),(1214,213310893555784),(1215,1121511768487010418),(1217,986407080079843475),(1219,1532063),(1220,1747449987975569480),(1222,118209782218911),(1223,1121496922798055538),(1227,123155906756641),(1228,3416411),(1230,428),(1231,986407080079573106),(1233,932356180050411552),(1235,563003285842886688),(1236,1135043461982617789),(1237,846816880043695580120248672326),(1241,13208413754460270542886),(1242,8633787858466026315806),(1244,116560246309013),(1245,1837521980254511180),(1247,118211795427475),(1251,1135030266030686301),(1252,517972787932512298),(1253,1135039063399211180),(1254,1080987070167130256),(1255,66527433523256),(1258,1116976276310638614),(1259,1918659564040838266886),(1261,9298275992726473170974),(1262,26391433527334),(1263,100615985488010),(1265,13651153631026661179442),(1269,4612172457768705810474),(1271,15772434571),(1279,3579064711049474465814),(1282,1121520564311597170),(1283,563013732679901276),(1284,130306356666570),(1285,1121514516997619865),(1286,138550948626493),(1287,13577366650333239574576),(1288,1302618),(1289,13960339595),(1290,13825605679),(1291,11409866798),(1292,463919145969901590),(1296,127008023109834),(1297,1843324),(1300,139100906021032),(1305,1794078),(1306,8634112174271495790730),(1309,53332421484576),(1310,14698373258),(1312,136351858401432),(1319,128658296430691),(1321,118211594494102),(1323,1135043461982658740),(1324,1099007517198532722),(1325,563003285641101341),(1326,8338910223695174844530),(1328,100617461899411),(1329,106390785351392678063595552),(1330,508960090113040416),(1331,106390084357094681826557981),(1332,1135026959375073312),(1333,544988887400505424),(1336,13356005721448725102666),(1338,108207494967663784778072111),(1339,309521584070576447957808676896),(1341,13356577678601401155626),(1342,134702725243050),(1343,563016481593196636),(1346,1558314197057232970),(1347,1013413832088191132),(1348,74962256262181963698995232),(1350,15348200029416728420384),(1352,1139539913509298381),(1355,13577312604388663763017),(1356,13577312604388730871887),(1360,126458200178759),(1363,12987016787981636984849),(1364,11437373171306787553299),(1369,129206509461650),(1370,8855491084563197567006),(1373,113813010128967),(1374,1117015858729320480),(1376,1414199006430904349),(1379,616562451916671906465533198450),(1380,968375087236792467),(1381,9298240006267967594703),(1384,13208413754460270772294),(1387,1121523315976364201),(1388,968374537346556018),(1389,129206576603275),(1390,13892198475),(1392,7018337710537631101633530939990094),(1395,1414189110826254383),(1398,100616052662425),(1400,1017933924591100018),(1403,127008090284239),(1404,4612203994514123972650),(1406,109962371203209),(1409,12986944727088460570656),(1411,1121511768352768114),(1413,1058473471284396146),(1414,53332220182560),(1419,109412682432649),(1429,623987672086694262817761796126),(1430,562999986703556637),(1431,416),(1433,9298167939323516395550),(1436,563012083009683516),(1437,7748434218219788238904),(1438,2877899250978227568646),(1439,1121520566325100658),(1443,1121523315976626377),(1444,1121520566324584562),(1448,1103484175300837491),(1450,8338910223695779127410),(1451,824250001945419890),(1452,58827831918639),(1454,9298212941231439978587),(1460,1630361895557636173),(1461,1657386792527667271),(1462,126458200187019),(1464,12618117929805699014681),(1468,101167351980170),(1472,9298212975317508284491),(1478,1135030263950172253),(1479,12618009843414642122777),(1488,136903762043084),(1489,1121523315976560841),(1490,12987070831177098764368),(1491,15705284811),(1492,17531343052985563827470346),(1497,69823509831548701609443443),(1498,8855364996965891448886),(1499,130306826453197),(1500,111225787599529900205940815),(1502,623994324019996184319509495980),(1503,132501755527201),(1505,1044962122311327951),(1506,136904701567183),(1510,118211795427466),(1512,1049465722005741770),(1514,1040453024387555530),(1516,12987016787981905887309),(1519,13356379571894910541922),(1520,25995004526041467670028294),(1522,13208413748962376736809),(1523,36272091640008665385730100),(1524,100615985504401),(1528,139098825392161),(1529,157232310509590),(1530,1058460275534569670),(1536,7626493056676983223126425174900808),(1540,127008023109779),(1543,11437499272096421175318),(1544,9298140911124588765262),(1547,13577920662914648899632),(1549,1058470170803470504),(1552,136354878718135),(1555,114852565094406981922807837),(1557,1013428126947156118),(1558,1139528365683449910),(1562,103916399558813),(1564,123709890822301),(1565,131955220553809),(1566,12765709912188457246749),(1568,126456052400174),(1570,13872514559911175979096),(1571,1121514518809354390),(1574,124807925784691),(1578,1053962173465280650),(1580,1053962173465280683),(1584,1842038771873669164),(1586,103366643761299),(1591,114363102445643),(1592,120410416439442),(1595,121509928083658),(1596,8634058125027579314222),(1604,126447528566823),(1611,1666447868322136114),(1617,614085967264501865862002835606),(1619,11585118260682304167978),(1620,10738720906),(1621,123708951314577),(1625,12617969311018801094687),(1626,123155906691105),(1627,9150404781668655423511),(1631,13825720367),(1633,123705729687702),(1634,1053967119656853683),(1642,127008760971335),(1644,91277847448039477437923375),(1645,432),(1647,8265123242997524987979),(1649,2147737622),(1650,124258908258418),(1651,2072672),(1653,134154512908402),(1655,413),(1661,129758144512139),(1662,13577348635934797389872),(1663,886401642377635721902182293551),(1665,13355929156955920621615),(1675,10671595610),(1676,118761685434515),(1677,544988887064903712),(1682,13208386729564038815782),(1683,10671595658),(1684,14698143882),(1691,9298240006267967209642),(1692,563003285104230429),(1693,98413471817775),(1700,111230030490288337657135151),(1705,1824026575072108616),(1709,1837537373954220104),(1730,8043618171438351753274),(1737,129207784521867),(1742,11812519982),(1743,401447),(1751,9664061471),(1756,927830044595920943),(1757,8043744286519219970071),(1758,102816619585674),(1765,65289853400915678606860438),(1766,75263491412736369298186390),(1769,9298212975316300472413),(1773,12765628837499559862301),(1774,13208765039629923311714),(1776,108203104088588605979025455),(1784,76171182131336742020923531)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2564255 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb40e8894506e5 0x20ac11d81f88503 0x1720fcc1e70252 0x7e409481e70066) (w 0x132468b405d9056 0x21441a4884083cf 0x25543f38679020a 0x174026884f108a)) (q (w 0x71a082c1291056 0x4144aa814907f6 0x172082c12900ba 0x58a02ec1050d02) (w 0x11ec0e98a650332 0x4164258845109e 0x145c1fa82df1875 0x345a094c7e71086))) (q (q (w 0x162c33d885101b6 0x20ac42780dd0ff6 0x214206dc04d003a 0x36c3f3867b0eda) (w 0x36e06e882b0476 0x4c4055807d0651 0x1f621480331086 0x47c53588a5073d)) (q (w 0x10a4422847b0fce 0x214430c843e8157 0x1f407b80aa81bb 0x10a42c5884508f6) (w 0x1e044ce872b0476 0x5f4347407d8eba 0xd7c14387510376 0x180420384510a82)))) (q (q (q (w 0x214430c89e3087e 0x1b943c0807d0cf6 0x213c11d8cdb0eba 0x1fec2a7858b1056) (w 0x10a4026801d00ba 0x11c42e2407d81b6 0x278c21f86f307ee 0x162c33c88510c32)) (q (w 0x1e3411d804d0a9e 0x1d743c0882b1196 0x11ec33c80dc8157 0x153c2c580ab1082) (w 0x213c415807d00ba 0x2114026801d0ff6 0x174340807c80bb 0x23c4f7800480bb))) (q (q (w 0x6240b983ff1226 0x151c33c83d500d6 0xfba035c05d009a 0x1f62a3824b018a) (w 0x185c369800f14b1 0x16f439a89890e56 0xe9c421899d0546 0x11ec2a3854f073a)) (q (w 0x211433c884b03a6 0x1fec035807d1082 0x9dc026805d003a 0x31840dc8202801f) (w 0x300438281750bbe 0x1e3436b815101de 0x4a42de84c5098e 0x346c6778cdb0546))))) (q (q (q (q (w 0x195c1d38a911086 0x11ec2a386791096 0x1fec035807d1082 0x9bc026805d003a) (w 0xc140c7408f84ee 0x4d2055c09b08b6 0x1cfc4b480ab1b72 0x9bc047883f1162)) (q (w 0x212c422847b001e 0x1f442085470cf2 0x13400e87fb00d6 0x213c415805d04ee) (w 0x1634002400f8cf6 0x3162a3833f011f 0x11ec52d844114d1 0x1f4420884510a2))) (q (q (w 0x5bc12a85c880fb 0x18c42be841f06f6 0x3142a380ff04d2 0x1fec03e80c481b7) (w 0x9dc026805d003a 0x5446e5407d801e 0x1cf41178ac10fce 0x1f603e884e81bb)) (q (w 0x18c408484bf06fd 0x1f4077c02f01fe 0x743fd800f018a 0x17413b804d0a8e) (w 0x1cd43728118801f 0x15ac585407d99b6 0x151c03e89cf02ea 0x2c2c0d2837a80fb)))) (q (q (q (w 0x3b208cc5470366 0x1cac14c826f0156 0x211423d899d00fa 0x4642148137109e) (w 0x67c03585470cf2 0x9dc026800f0066 0x1082035c67b00ba 0x3743f386310122)) (q (w 0x46406d88430ca2 0x9bc05580ed01d2 0x1a6c395807d0532 0x214466d899d08f6) (w 0x151c415884f108a 0x1ac0628429026e 0xcc0cf801d0ff6 0x17413b804d001e))) (q (q (w 0x151c03580c501de 0x9dc00e805d0ff6 0x11c42de400f809a 0x17633b800e803b) (w 0x1ae0db835f1055 0x3c02e867d1a6e 0x19542ad846480fb 0x181414c861707ee)) (q (w 0x14f411d8c0f0c02 0x1d743c08cdb0dca 0x4bc04d807d1056 0x2ae026800f1742) (w 0xd9c035c06b0b45 0x1e603c8286818b 0x2114425889f08aa 0x20fc1a085a3068e)))))) (q (q (q (q (q (w 0x1b94415823b0c0a 0x1e044ce871919b6 0x31629e80c50eba 0x5c1b381d50b45) (w 0x227c22787a281b7 0x2144425883f0892 0x20ac11d8605108a 0x4240ea85a3068e)) (q (w 0x1e0406280db197e 0x1744ce875d0e32 0x2ac420807d0a7a 0x3c33e805d0bae) (w 0x2ac1b0806a8157 0x181411d882a80d7 0x2edc1fb875d0f02 0x2ac03e853d00d6))) (q (q (w 0x1f604a885080d7 0x13204ac3171089 0x252055c00f044a 0x13240d440c580ba) (w 0x17413e40db908a 0x3b611c885081bb 0x338a06ec0dd1055 0x3be02687fb01ce)) (q (w 0x1f9c1da8adb1a4d 0x210c560811991ea 0x8ec66d869b10a2 0x17442280ef1056) (w 0x4be13e882a81df 0x3ba0bec4c90511 0x4bc06280ef81ba 0x3c33e806b00ba)))) (q (q (q (w 0xd9c360820a80d7 0x2ac035c06b0392 0x100c13082ba8157 0x8ec055884100fa) (w 0x17441588511086 0x1e0c296406b80d6 0x2f5423883b5087a 0x1f61b38af712b2)) (q (w 0xe9c29e81771465 0x20ac11d807d1082 0x13403580ef108a 0x1c1419587d680d7) (w 0x3dc3fd407d8e1e 0x1c6426c807d01a6 0x267446e87e70862 0x20fc61d83bf14ca))) (q (q (w 0x162c42288511096 0x314035805d095a 0x1ae007867d00d6 0x1ac00b896103ad) (w 0x3643658d5a80fb 0xc3c1838197030a 0x354068811b05e6 0x10a44b089970ff6)) (q (w 0x1e6c11d8851108a 0x2ae66d86e519de 0x31603e80f7197d 0x2ac0628a0d0975) (w 0x30ec677873f174a 0x20ac4228851107e 0x3c31d854f04ee 0x134035842900ba))))) (q (q (q (q (w 0x176007867d00fa 0x19fc02e80dd00d5 0x1dc421405d801e 0xc0a035c84510a2) (w 0x92c5a48ac706e2 0xe5c1eb8005034e 0x1de2a38ba31596 0x1743fd833719c5)) (q (w 0x194408c407d809a 0x151c56588511086 0x3c33b88451056 0x2ae03e805d009a) (w 0x1f4007867705a5 0x1f6007867f0156 0xc5a4840b0605 0x3162eb83948157))) (q (q (w 0x95421081710602 0x1dc055844714ba 0x151c33b8acb1746 0x19dc19f80ba80ef) (w 0x174026800f0a8e 0xcc03b8cbf0177 0x3c13b804d00ba 0x5b406240d980fa)) (q (w 0xd841818581083a 0x19dc07f810906fe 0x5c45de40c58a8e 0x297421082550602) (w 0xbea06ec547088e 0x3762a380dd0006 0x2ec06e80c501b1 0x19dc03e803300ee)))) (q (q (q (w 0x17413b804d001e 0x2be2007c00f0cfa 0x19dc229404d8672 0x1de56e8a7080bb) (w 0x1f613b83411881 0x222442c810710fd 0x1dc439f8877110e 0x1f441540bb99de)) (q (w 0x31607b87da80fb 0x29d466c85dd1a05 0x211c4258849149e 0x336c36b882b04ee) (w 0x2cbc3b1875d0eb2 0x210203ec07d001e 0xe74519888d02c6 0x19ec3fd81af0a9e))) (q (q (w 0x20ac03e854d001a 0x284206cc677001e 0x25543f3811f0512 0x20ac11d800d0ff6) (w 0x1f406c86770852 0x8a41988d5a81b3 0x2a6445883f3008a 0x1cfc4228161107e)) (q (w 0x19fc4258cef0ee2 0x243838841168e 0x212c42487fb0b56 0x36403e854d10a2) (w 0x3760078cdb0d66 0x2114077c3230575 0x364428884b1092 0x3740078cef0f36))))))) (q (q (q (q (q (q (w 0x255450640ff9056 0x19fc06c800f0b7e 0x35206ec0ff01ba 0x46c31d817519aa) (w 0x10a42a687fb0012 0x21440078cdb0dca 0x37441580d900fa 0x1f400687fa81ab)) (q (w 0x3b2006c0d50cfe 0x34214882b018a 0x3522006c0d901ba 0x1f642587bb079a) (w 0x3165c786b90299 0x281c2de84330c49 0x255409087e681ab 0x2264043884307ee))) (q (q (w 0xb8c21a884108e2 0x195c4238845109e 0x152400682770ff6 0x3c004899d0e6e) (w 0xcd43fd40879096 0x4dc004827701b3 0x10bc22c40dd810e 0x1e245ac862704f6)) (q (w 0x11ec14d821318c2 0x213c0ac860719b2 0x1e3432b8847108a 0x1cac66d86d719de) (w 0x374214800d133a 0x3c04388491056 0x255409440879096 0x21144278a3301bb)))) (q (q (q (w 0x114c04380091056 0x1584088839e81db 0x210c52e84cb08f6 0x211411787e7109e) (w 0x2584002828701e6 0x4d404d841902ea 0x3404387fb123a 0x1b942148033026e)) (q (w 0x3b44ce873719b6 0x1fea07fc009001e 0x144421410792aa 0x1cdc395812108b2) (w 0x17743224051933a 0x14f430b89dd1a06 0x2cec6728ceb04f2 0x2cbc3b18cef0f1a))) (q (q (w 0x9c2084c22f037a 0x9fc41f89dd008e 0xfdc22c80510166 0x5243f38b590212) (w 0x10a4422847b020e 0x21240de899d0e56 0x2441580ff109e 0x3c076800d010e)) (q (w 0x2bda023c6771096 0x11c3414051893a 0x2ce44c8062810f 0x2cc076c7071081) (w 0x2114428800d04ee 0x11c66d86b30a92 0x54c53140b3801e 0x9dc51983351086))))) (q (q (q (q (w 0xc8c3f380b30ff6 0x20ac677873f0f36 0x214400788491096 0x1aa059c845008e) (w 0x2cc023882b01ce 0x1ac13580ec80d7 0x336c35980b3001a 0x135c198870480d7)) (q (w 0xfcc5dc806101a6 0x212c035883f14ca 0x1cfc42288511092 0x3c0238cef0ee2) (w 0x1e6c19187e7020e 0x2124425882b19de 0x21140238851001e 0xb3416886d880d7))) (q (q (w 0x23443cc8b390ae2 0x23f2059c5250a42 0x3c2a483b1167e 0xc141fb8aa1196a) (w 0x50c05987491966 0x21c415800d025a 0x211442888491096 0xcc4ce872b0852)) (q (w 0x211c007804700d6 0x9dc035813701b2 0x128420a844a8167 0x34e3fa860d09d6) (w 0xecc5f384790b11 0xfe41a3834b059a 0x12cc5428b39140e 0x3406988430992)))) (q (q (q (w 0x1cdc21480870c76 0x1e6c19187e7133a 0x3c424882b19de 0x2cc425804710a2) (w 0x4b465a88450282 0xb442bd40d380d6 0x148423c8b39059a 0x13643af40d98852)) (q (w 0x67406c87490a4e 0x30ec4a58bb9174a 0x18ec41580d3107e 0x2144424884b010e) (w 0x1dc439f8429108a 0x3c023806b19de 0x1fea059c0b30a9e 0xc8c3f380b307b2))) (q (q (w 0x1ac09b8cef0f36 0x3c424884b1056 0x1ae422804710a2 0x1afc6a9878501a9) (w 0x329c10a821302d6 0x1dc434d838d152e 0x211c6778cdb122a 0x2114043863b001a)) (q (w 0x212c02388510b56 0x2124415806b037a 0x79c06a40b3801e 0x329c37e87e70f0a) (w 0x1a6c3fd85430646 0x336c11889150f36 0x2cc2a781bd19de 0x21c31d882b001a)))))) (q (q (q (q (q (w 0x214400788491096 0x2ce0358845008e 0x275c0b583130189 0x2aa401082150426) (w 0x1b94214817f071a 0x3164ce872b19b6 0x281c5ec842f17cd 0x142c5c78b6b1aa6)) (q (w 0x1d4435c814d08fa 0x165c02a80c50a86 0x1d8c03e8323194e 0x1dc43cd869b0e56) (w 0x2cbc11889150e7e 0x10a46778cdb133a 0x16ac03581bd0166 0x212c4248851108a))) (q (q (w 0x3c023882b001a 0x19ec006c0870c76 0x210c2c882ba808f 0x1f9c2c88a1080d7) (w 0x1f63fd884912aa 0x1f2043c18116e1 0x26743cd869b0e6e 0x20ac0048cef19b6)) (q (w 0x19fc0238851001e 0x5541ec400d801a 0x1f633f8452808f 0x1eec6a48cfd00ad) (w 0x15e2d581bd0732 0x134a059c6790019 0x1fea062c84f0396 0x3600680118022)))) (q (q (q (w 0x1e6c4b0806b10a1 0x1cdc66d869b19de 0x2124006882b133a 0x1d0a006c0b3001e) (w 0x21c052400f81ee 0x1cac66d86e5053e 0x133c40b406b933a 0x3440b4087801a)) (q (w 0x20340a38802814b 0x2ce004800d0fee 0x8f41d9836918f1 0x34e2a98175060a) (w 0x21c06ac2450149 0x2144150884281b3 0x152c56587fb01cf 0x3de42280d90cee))) (q (q (w 0x3fe153802302d1 0x25541d48b79055a 0x2941f38677026a 0x36207bc0d901ee) (w 0x1cdc17a41078cee 0x4f44224109933a 0x11c45d0835b075e 0x36400b80051306)) (q (w 0x39c4224111814a 0x446083811101cf 0x21244288a4f14e1 0x2cbc3b181199096) (w 0x3dc0838687068e 0x230a083c7fb0222 0x106401b8175060a 0xd1c08c41118192))))) (q (q (q (q (w 0x2cbc3b181110d0e 0x36408380f70cee 0x39c3fd40f7814a 0x2643438367020f) (w 0x3dc33b83a9000a 0xae204cc0a501b2 0x10441ee411b952e 0x16143048654823f)) (q (w 0x30424e829508d2 0x41a060ca0b055a 0x19dc04c85490126 0x26606c80f7014a) (w 0x2de448e895501fd 0x19dc1d48005131e 0x19c060816881ff 0x1409a89550676))) (q (q (w 0x28d2060c6630192 0x3fc060812196da 0x3dc04c80a512c2 0x200a04cc0d501b2) (w 0x4dc00480011952 0x30604c800d102e 0x265c0028a610045 0xf9c09a40d9996a)) (q (w 0x4dc45d80d901ef 0x3404c88170066 0xcc5b680c081b3 0x106c0b940c18132) (w 0x6dc638820b14c2 0xd1c08489c91086 0xcc4cb88470d0e 0x2db465440ff8852)))) (q (q (q (w 0x3152094c033026e 0x106c208820b1136 0x3fc0498a0502e6 0x4a42a48cb50742) (w 0xcc06c88490182 0x3060068099102e 0x265c01182a507d1 0x12409b80f7196a)) (q (w 0x304011c00d102e 0x26633f80498132 0x19ec10440c188a6 0x1e6c2a580c10092) (w 0x2674677869b0e6e 0x68c11f40d999b6 0x2de45ab808d1482 0x2d433f88bb000a))) (q (q (w 0x3041f38cc301b2 0x349206cc049014a 0x15b429f875901a6 0x201c40288090eba) (w 0x26406c8009101a 0x3fe33d804881a7 0x26407f8a0d0b7d 0x36402480d3008e)) (q (w 0x141778a12808f 0x258409086630192 0x12405280470182 0x2fa023c0d501b2) (w 0x440234049836e 0x2ce34080b28133 0xd1c0b2810910d1 0x11a05fc8410d0e)))))))) (q (q (q (q (q (q (q (w 0x17ac02340c18cf2 0xe4092806c81a7 0xa5c57e8a4102d2 0x1404589bf01e2) (w 0xc6418180f716f2 0xe614083e7006e 0x1fba036c25b1065 0x21ec43e88690596)) (q (w 0x100c02482be81ab 0x3540a3889710e2 0x140788a0d138e 0x34c03688410502) (w 0x294060854b0132 0xc043c78ca28093 0xe45bc8319011a 0x11c0248037000a))) (q (q (w 0x29404c83e70502 0x2fa01bc0470d02 0xdc34089610222 0x19f404c80a5008e) (w 0x56c08f4037808e 0xe6023822302e6 0xf0a024c0a31469 0x2345ab8265030e)) (q (w 0x1b61dc800516f2 0x4d4079806702d1 0xe448580c915b2 0x1a044b080490006) (w 0x264023806d0a92 0x29412280a5006e 0x11c09480b2806f 0x1a040114039806e)))) (q (q (q (w 0x19f402380370072 0x22c1c04023808e 0x1a1a01bc0c90dc2 0x210c01b88410776) (w 0xde011854b074e 0x114c052899d0e6e 0x48c06189528073 0x1944024c7e7008f)) (q (w 0x19ec42889611086 0x1b82033c82b108a 0x19a036c0c304a2 0xe405284530002) (w 0x19e69d86e08073 0xd2c2cb408b8192 0x120c42185110b5a 0x1f4c189801b002e))) (q (q (w 0x30c05e89d5000a 0x22c42080670136 0x2124425882b08a6 0xe421d884f108e) (w 0x2cbc3b1899d0e56 0x29417b80a50046 0xe64b084528037 0xe422980dd1055)) (q (w 0x19e453440998036 0xe400d820f0132 0x12204cc845109e 0x210c42884030df2) (w 0x2104415804988a6 0x26433d83650386 0xba051c0a50036 0x6c01180a303f6))))) (q (q (q (q (w 0x19ec02440a38132 0x153406788410072 0x26401cc82b0036 0x26434080a50146) (w 0x15c2d581be8167 0x212c424843b10a2 0x1d8c02bc82b0046 0x2cbc32987710f36)) (q (w 0x2cc33d80a319de 0x213c04c86810132 0x28e57681c68133 0x34a2059c13712aa) (w 0x1e7205fc453002e 0x124506883d1b0a 0x255405f802f0852 0x205c22980b30cf6))) (q (q (w 0x12600d800d0132 0x21c444b86370511 0x19ec21489550092 0x205c05980bf005e) (w 0x6c2298099001a 0x114c01c80b28037 0x3404c88170036 0xe433d80568073)) (q (w 0x194c3b8879b0ec6 0x6c0598cef165e 0x114c04c800d102e 0x205c0598681109e) (w 0x6e00684530132 0x19f400d40398cee 0x1fec33b80e68093 0x8c2a583a70036)))) (q (q (q (w 0x1d5c5048cfa80af 0x31dc283409986d6 0x14128841701f6 0x6c00b836703b2) (w 0xe40528057020e 0x21140ae884280af 0x2fe052882b0ff6 0x76426189a31089)) (q (w 0x2fc02b40c186ce 0x2acc60d40c18182 0x2b5c5d18a050156 0x15c06080cf8a8e) (w 0x19fc00d80a50046 0x2fd418140578036 0x373400a80eb11fa 0x1405c82170122))) (q (q (w 0x249401981371176 0x564cb82ad196a 0x2142060c0591249 0x210c214803901b6) (w 0x35602b80c101a7 0x2e8c05581ef0009 0x30406a854715ae 0x6c0528023002a)) (q (w 0x6c33f80570066 0x8bc04d86e0802b 0x2cbc4a482c319c6 0x5441587fb0876) (w 0x80a02bc0a50046 0x1f9a055c1790f26 0x14428832301f6 0x15c05f80170cee)))))) (q (q (q (q (q (w 0x2114424884b1056 0x6c00a8b2f12f2 0x2124415800d064e 0x284a02bc023002a) (w 0x15c3fd40bf91fa 0x1f9202bc01b0cfe 0x5c00280b91b9a 0x265c1568cb5026e)) (q (w 0x34e06980568183 0x34c06087551095 0x2cbc3b1803910a2 0x6f405280290036) (w 0x20ac01180151092 0x101405540c180ae 0x2a14264835309fa 0x974168884b108a))) (q (q (w 0x24c4218ae7121a 0x266436b867710a2 0x211c5978cdb1292 0x21240de84290a92) (w 0x265c4c780048127 0x2ae052801b00ae 0x4542bb8ba717a1 0x373404b86550112)) (q (w 0xc05f860d0942 0x32d409b80150156 0x15c02c8997055a 0x2112001c0a50036) (w 0x6f42d589eb0992 0x210c00182c91096 0x24c33b885100b2 0x8c41588490182)))) (q (q (q (w 0x15c01480150036 0x1fec00d867f014a 0x1cdc01b80038092 0x4c200ac0a5133a) (w 0x143e9801708fa 0x210404d80c3017a 0x2124422808b00ce 0x8c4ce872b0006)) (q (w 0x564158015014a 0x168c234848f1411 0xdac04c85b50056 0x198c06480050dc2) (w 0x22ec03680048057 0xc01180a50056 0x214200ac01b002a 0x20ac425884901de))) (q (q (w 0x33bc422879b0006 0x5600a802b8072 0x144b081e315b5 0x19dc422800310a2) (w 0x11c453440378036 0xa01ccaf70322 0x5f4421404992c2 0x214401c88410092)) (q (w 0xdc061801b0cee 0x5400180a5108a 0x6c01180a5019e 0x6c33e802b002a) (w 0x2ca00ac01b0cfe 0x8e00688170cfe 0xe00d8003002a 0x1cac11584710b41))))) (q (q (q (q (w 0x12b439f8b0d0e32 0x39c1de88cb133a 0x211461d854b108e 0x6b442587fb107e) (w 0x1742c580031056 0x1cfc1594015814a 0x23dc6778a650e2e 0x212c41584ad0b16)) (q (w 0x211c4228003107e 0xc5c00a80a5035a 0x32fc02e8003108a 0x31c6ad40158006) (w 0x16ac47a8a9704e6 0x10c4022803f10a2 0x1c64395876316d2 0x1cfc3b88b2f11ba))) (q (q (w 0x293c465899d161a 0x20fc4258245108e 0x18ec0018c3b1092 0x211465f87fb0012) (w 0xc00a882b014a 0x21040958ce28037 0x2bc419880b71ab6 0x39c46887191272)) (q (w 0x212c4ce8a6511ba 0x211461d8849107e 0xc00a88510a92 0x91433b801b014a) (w 0x263fd80a50012 0x2400ac003197d 0x205c12280008013 0x3c04a401b801a)))) (q (q (q (w 0xc004800f8cee 0xc61d88dd0036 0x55c3e9401b908a 0x299450a8489026a) (w 0xc00d883f109e 0x6e05280090192 0xfcc4aa86770e85 0x267449c8009107e)) (q (w 0x237200dc0030036 0xc61d81d3001e 0x212c00d88410012 0xa9c1064009908a) (w 0x26340a882ec801f 0x12244cf87d31086 0x324125884908e2 0x179c6cf85568037))) (q (q (w 0x15b41e2877111be 0x1eec55088cb0ca6 0x20ac41f8847109e 0x30c4af402b8006) (w 0x1f4004403791f6 0x20aa01fc9610073 0x19ec0238a0d0062 0x19ec12940318012)) (q (w 0xc4023c00312aa 0x2401c803f014a 0xc01b8a148013 0x20ac2fd8a228063) (w 0xe43288a228073 0x25244bc89550fce 0x210c4ce8b2f0e6e 0xc50a40399056))))))) (q (q (q (q (q (q (w 0x210c6138a22807f 0x20ac4aa80370fce 0xbc2774049909e 0xbe4aa80371086) (w 0x175c4e582fd0031 0x74401285a30cf6 0x23ec38e89df005a 0xdc023401997d2)) (q (w 0x4dc22980870032 0x660068009102e 0x3440b80310071 0x6622980870032) (w 0x2400c80330055 0x205c05984528033 0x1062012c00d0012 0x23ec0c689df06e6))) (q (q (w 0x2cbc4bc80488057 0x114c0068817004a 0x20ac017883e8063 0x94018802b0006) (w 0x3440b801908a6 0x6401f8244804b 0x212c012800d102e 0x211c18683d28033)) (q (w 0x18b2012c6770852 0x5cc6e684a70392 0x1405c809114c2 0x249441f8137004a) (w 0xc32988df055a 0x205c00c809f0a96 0x960048997001a 0x26c5a8884d1431)))) (q (q (q (w 0xa5414888af0ad6 0x234c29f81750aa6 0x265c15680251092 0x194c46f883f061a) (w 0x640018429108e 0x960068009102e 0x19dc4c783d30009 0x281403d402b932e)) (q (w 0x237c0158549000a 0x10a441f830d0ca6 0x3440b8003108e 0xab401288ff0012) (w 0x340048817132e 0x6433f80150032 0x6433f8cb4804b 0xdcc662402b8012))) (q (q (w 0x88405c800502e6 0x161c1f282c10836 0xcc001818d0e2a 0x265c156802b004a) (w 0x640068009102e 0x8c00c867f002a 0x44004c0090032 0x29200ac9610023)) (q (w 0x1d0c20040199842 0x4433c8955108a 0x8e00486810012 0x8a012c9550021) (w 0x2142011c0090cfa 0xae427884514ce 0x6600486810031 0x213c422874301bd))))) (q (q (q (q (w 0x2941228018805f 0xbc00d88408063 0x20fc427884514d2 0x8c33c80031056) (w 0x4405280090032 0x1a040188025002a 0x9405140038012 0xc40b8011026e)) (q (w 0x19f40048681001a 0x2615a80038012 0x14dc006c0f50005 0xe741b382070a96) (w 0x109c00140118006 0x2af40298b0c802b 0xc1414183ab076a 0xde4151856d068e))) (q (q (w 0x21144238a4f051a 0x1dc4424884f1096 0x194c3b288df19de 0x25044924019873a) (w 0x220c57c88968037 0x9657c880e8047 0xa017c2490005 0xb64001403185b6)) (q (w 0xe60e78002806f 0xa01fc5950005 0x4340014047821e 0x14e16280028093) (w 0xa02bc0fd0005 0xb1c001405981f2 0x19e170800280bb 0xa036c0090381)))) (q (q (q (w 0x64c001407b849e 0x21e0e6800280fb 0xa044c24d0005 0x261c001408b85ba) (w 0x24e30880028123 0xa04bca7d0005 0x235c001409998ca 0x28e1c28002813f)) (q (w 0xa052c8ad0005 0x42c00140ab870e 0x2de39480028167 0xa05ec0091751) (w 0x25fc00140bf920e 0x30e1c780028183 0xa063c3910005 0x28a400140c98726))) (q (q (w 0x34e1d18002819f 0xa06ac94f0005 0xe9400140d9986a 0x3761db800281b7) (w 0xa06fc1a10005 0x1d3c00140e7879e 0x3be1e8800281d7 0xa078c6f10005)) (q (w 0x14dc00140f3828a 0x3de080800281eb 0xa07ccb8d0005 0x185400140fb84ae) (w 0x3fe1fe800281fb 0xa080ca3d0005 0x2d5400141078812 0x42e20680028213)))))) (q (q (q (q (q (w 0xa041c0830005 0x36f4001410d838a 0x2600481de8007 0x22c087c37502e5) (w 0x44638388168117 0x16c40b41159082 0x4443fd405b9082 0x250408141118d66)) (q (w 0x5e00b8100823f 0x406155818701ed 0xaa090c0490215 0x204465a402b8e7e) (w 0x49433c82048247 0x4ae164805c8253 0x212200cc1b70031 0x2be4414412d85d2))) (q (q (w 0xc1462a412f9042 0x2cf2098c47b1356 0x12d46718021014e 0x211c28b81831152) (w 0x1cfc40b88430ff6 0x19c4ce873719de 0x4d428b83f2826b 0x4d6677873f00ce)) (q (w 0x210c3fd8b0301ad 0x33bc39f8817107e 0x212a06bc84b0546 0x23d44144135826a) (w 0x14ca09bcbb5103a 0x6209ec1b70072 0x377462a40198072 0x194c46f82f10a7e)))) (q (q (q (w 0x50e4ed8b2a8283 0x4c407f81411081 0x267439580ff0286 0x50607e810a8263) (w 0x210423d80b105d5 0xe42a48ce30282 0x50c65b88408287 0x1fec671884b0282)) (q (w 0x6401c85490cae 0xc1462c40198d06 0x11ec01c87490287 0x10a440b884f0ff6) (w 0x1200cc0150032 0x213c07f81350132 0x51e2a58107028b 0x51442481311095))) (q (q (w 0x644278015028e 0x5161da8c168263 0x4d40a3c03f00b9 0x4c400a884f01fe) (w 0x6606f86830032 0xcca051c9ef0145 0x21c467183f3008a 0x20344138a8910ba)) (q (w 0x2ec39f884b01ae 0x3400c865719de 0x17e441d40bb802a 0x1cdc00f887310be) (w 0x338c05680a7133a 0x35c00f889681af 0x212467180ad014e 0x4dc066884105e2))))) (q (q (q (q (w 0x1cfc42580bb069e 0x6400a800d19de 0x11ec1868126803f 0x10a44278847107e) (w 0x2154430886e814f 0x7c05388168177 0x36ea00cc8450032 0x2674671873705ea)) (q (w 0x26ec553401f9082 0x209459e86911476 0x846dd80a9015e 0x210400f8bf30e0e) (w 0x33bc39f8cdb0d66 0x860258008803f 0x21ca025c6770031 0x21bc435886d009a))) (q (q (w 0x2f7a026c54b020e 0x201c55a89b5076a 0x1d94402880f0f22 0x29e2a581070ca6) (w 0x143ef808d188d 0x7a404d88290142 0x29c026801f17e6 0x6400a8cdb0d66)) (q (w 0x7e07f839d0096 0x208c1e385ab04c5 0x132423c8707104a 0x210c42888f5134e) (w 0x2cbc66d89790d66 0x152431d81411082 0x16340458112809b 0x98a045c09f028e)))) (q (q (q (w 0x16f41e383cb12f2 0x203c3c88ab5165e 0x22c02688091666 0x3fc00f800d0a92) (w 0x12c00c863b002a 0x2644a80088033 0x76c4be86cd00d9 0x16ac4a584d7152e)) (q (w 0x1841f9804515f2 0x2154437886b10da 0x7e67787710e7e 0x5402580190129) (w 0x20fc07f8a348033 0x34423884302f6 0x5400c8033102e 0x18c0994019908a))) (q (q (w 0x1fec40b867910a2 0x12e42280150032 0x13600c80390246 0x62030c031021d) (w 0x16c446c40638cf2 0x8cc24384850b66 0x2144534869d17ca 0x211c4248a4f018a)) (q (w 0x2f2036c65311be 0x8cc391803b0b66 0x21443dd806d17ca 0x211c4248a4f018a) (w 0x4a4421865311be 0x643fd884f0106 0x205c00a804d00c6 0x1b607e80048077))))))))) (q (q (q (q (q (q (q (q (w 0x213c534847b1082 0x13403180ff0a92 0x6433e803b002a 0x20c0948cb5108a) (w 0x2201dc04d0032 0x22144458b810a7e 0x2602286530eca 0x149433e803510f5)) (q (w 0x26743a487190e6e 0x20fc3b787fb061a 0x205c42488471086 0x13401d804b0852) (w 0x39200cc0150032 0x308400c4035860a 0x21646e983f28077 0x19dc33e81068097))) (q (q (w 0xecc01a8a16809b 0x29c457c8347036e 0x21ac43688730a7e 0x152c0268848806b) (w 0xc1408b818a80c7 0xa9c07b817511a6 0x40402a80d302e6 0x1cfc53188508107)) (q (w 0x20e33b808319de 0xd2045c3db1469 0x212c32987650106 0x18c2a5804d0cee) (w 0x1dc2954035908e 0x20144da87cb101e 0x18c01a873f0eca 0x212c33b8cef0ca6)))) (q (q (q (w 0x22a01ac54b009a 0x19f401a40638066 0xec2a5804d00c6 0xd642280150032) (w 0x125404e82af0fd1 0x218c1e08b03061a 0x1cfc43f886d10b2 0x267439b872b0e32)) (q (w 0x7c439406399de 0x1de0f4885e803f 0x15cc37a83110011 0x1d9429f80770782) (w 0x1cfc025801f0ca6 0x12e1a782f119de 0x1de4298c1108ed 0x147c44a800b0d09))) (q (q (w 0xd3437a804507e6 0x1cdc03b83c114ca 0x12c031801f0e7e 0x19dc1a78cef133a) (w 0x13401a80151096 0x82005c03b0a96 0x19f4005401f8a7e 0x1c4c3fd400b8076)) (q (w 0x10a44248843107e 0x1d94022801e8043 0x337c42b88950ca6 0x200c43a886910ee) (w 0x13401a80210016 0x2e01d80150a96 0xfcc3a086b11085 0x21443f382c9138e))))) (q (q (q (q (w 0xe433b80bf01aa 0x19f4425807b01ea 0x271c4338a8c803f 0x42c05f80d50592) (w 0x424049806f07ee 0x5400f85490c52 0x212c07a839d00f6 0x6401d800b0cfa)) (q (w 0x354492400b908a 0xa22005c00b0033 0x244005401f8996 0x864d484dc8017) (w 0x201a01ac67b0015 0x21b2012c805004a 0x21bc435887315f2 0x200455a858e8077))) (q (q (w 0x116403880f0ffa 0x12e411812f1049 0x42a012c0251011 0x1dcc42084971a32) (w 0x2c67187070136 0xe4025899d0d32 0x6dc01a8025036e 0x310400586810072)) (q (w 0x152c33d81068097 0x452026c00b0d02 0x267434c85490282 0x3104006804b0ff6) (w 0x12e1848ce2801b 0x8402e40639082 0x1be06a81028043 0x1172026c00d009a)))) (q (q (q (w 0x2c4201872b0286 0x10a4012803b133a 0x9634081b7102e 0x24c465584bd0da9) (w 0x1ebc4a081390276 0x94620403b8016 0x3433d804d0076 0x14c62040258016)) (q (w 0x40c4a0805914ba 0x15240068033004a 0x2a840094025809a 0x1a04009c033109e) (w 0x34005865311be 0x1e2012c04d004a 0x2c452e822f00a6 0x16466d86e50ff6))) (q (q (w 0x152401281031282 0xcc2148817009a 0x244005867f001a 0xbd41a68b5c801b) (w 0x1cb442840258512 0x212441f88430fce 0x61c1c1828e8077 0x19c01880e102e6)) (q (w 0x41a026c03900ba 0x1740fb804d0d02 0x152c07783d70006 0x2c1ce801101ea) (w 0x91a008c039001a 0x3c40f880c90902 0x152c06a80bf0206 0xe400680150146)))))) (q (q (q (q (q (w 0x2b2400240118022 0x1e0038ce2809b 0x1b9a011c0231111 0xa64145808d03da) (w 0x3427f804d0216 0x28d2026c053010e 0x13409680870022 0x194c3b281210046)) (q (w 0xd4008884b036e 0x21c0088549011e 0x284a011c00b0d02 0x82c1088005028a) (w 0xd409585be809b 0x132033c0230022 0x22467787710046 0x202a026c00d00ce))) (q (q (w 0x1cb4431407793b6 0x2ec5708009004a 0x11c02b87e70e22 0x338c003809b0006) (w 0x194c46f899d0e6e 0x8bc03b804d0112 0x34008803500ce 0x194c46f804d0026)) (q (w 0x1cf401040098022 0x3401a800900f6 0x1a0401180110a92 0x244005867f0016) (w 0x2e53d88488013 0x14f40db86530eca 0x21442b78842801b 0x29da008c849107e)))) (q (q (q (w 0x2144422874308f6 0xe418f8c588027 0x8e15488188043 0x206440e872d0fc5) (w 0x2102012c8231052 0x25d40f040138026 0x2104222881d103e 0x22341ce854f0cf6)) (q (w 0x12401ac7fb0a9a 0x13600480390216 0x203c033c4d50511 0x1f9c02580779002) (w 0x164024804d00f3 0x2444688410216 0x338a026c0390a9a 0x339c022813d0432))) (q (q (w 0x11a423888170f52 0x21402c808d0fce 0xe402681b70216 0xb3c4b6407b8242) (w 0x1cdc090807b1082 0xe4026899d0d32 0x210c0338850809b 0x12402c8bf10fce)) (q (w 0x2fc2033c4290216 0xcc0ca807b9282 0x136033804c8107 0x103c3f1801f103d) (w 0x7e4208ce30162 0x1a9a033c6790099 0x1abc113899908ee 0x205c38380b10d5a))))) (q (q (q (q (w 0x1a043fd8841138e 0x84085805900ce 0x86090804d0012 0x271c234801d004d) (w 0x42c0428059011a 0x48402680390d02 0x8a00ec0670042 0x7442087fb088a)) (q (w 0x7601c81210042 0x1a0449280590215 0x2cf200ec04d003a 0xd4c616881f154e) (w 0x166449c80b1081e 0x1fec4ce800719c6 0x21041ce867b0c5e 0x1c01c800c800f))) (q (q (w 0x1634046884b0a7a 0x42c03a80491812 0x2400e8053036e 0x1c1c355802a800f) (w 0x1f9c42088170ff6 0x42c006c0d51812 0x2400386810cf2 0x11c43d48ce6800f)) (q (w 0x21404687e708d2 0x484003810b01aa 0x484008402180b6 0x1c01c81b71096) (w 0xb9417f40078042 0x158448784ab02de 0x11a4237844314ae 0x23404080a514a6)))) (q (q (q (w 0x35408980e10b1a 0x1c33c8681010e 0x16c0908009003a 0xeca003c01d00de) (w 0x39c05b8a17189a 0x4407d80608023 0x76003801501aa 0x82c00281f11be1)) (q (w 0x7ac478822c8043 0x285c0c48c4d01e2 0x4400e86730d06 0x1c004801501aa) (w 0x1dfc64b846e803b 0x4546718b2f0136 0x31344ce86990ff6 0x8e02e822f0156))) (q (q (w 0x54051853d019e 0xae003801d01e6 0x136042808d08dd 0x18cc23784970295) (w 0x183c2eb8301084a 0x134105811303e2 0x28c3418a17189a 0x5400380d5003a)) (q (w 0x8c3fd80630056 0x54051853d000e 0x5401a401d803a 0x29fa011c009003a) (w 0x20a440e85ab09aa 0x1dc22288251046 0x210406a80230fce 0x1534004884f111a))))))) (q (q (q (q (q (q (w 0x210a011c015003a 0x1cdc41f88451bb6 0x1402b87e7133a 0x5cc01888490132) (w 0x242a6867b07da 0x8c00a800701f6 0x36401d402b803a 0x15e06a803a806b)) (q (w 0xac00e8023002a 0x30241c58004803b 0x1a0400940238012 0x35400880138592) (w 0x213c00a86790046 0x285a011c007003a 0xe2c089804d189a 0x11da015c0a301aa))) (q (q (w 0x1ce202cc843138e 0x1a0402cc0590222 0x5406a802b1082 0x1c00e86790046) (w 0xae003820a8047 0x4c04c83890225 0x19e401585f101aa 0x1c00e884f002a)) (q (w 0x4e011854d0012 0x5402b86790039 0x82a009c0230026 0x249409c813b01c6) (w 0x76009800701aa 0xb5c011c0151085 0x41c428884f0a7a 0x10a406a89250cf6)))) (q (q (q (w 0x30f401140578026 0x10a406a87e710a2 0x15c4ce87370106 0x2efa00ec013003a) (w 0x1c009801d1022 0x158447886828027 0x25c02e84dd0062 0x34c50b810f005e)) (q (w 0x11ec3a589fe803b 0x30c4dc88450686 0xed44e6884112de 0x284c510810f0562) (w 0x1fec427802d06ea 0x19ac675402382ce 0xfc0028147011a 0x19ec10584a50046))) (q (q (w 0x4c003801d01aa 0x288403140238012 0x2a1a01fc7fb005a 0x129401f814703e2) (w 0x7401186830056 0x24009800701aa 0x1740188034803b 0x88410e8173005e)) (q (w 0x5400e80070056 0x8e0048013021a 0x52c18e849b08c9 0x1c0c30581ab0606) (w 0xfc4020839b0ce2 0x7d40f9867b03ca 0x5cc0f580b700ba 0xac2528a170312))))) (q (q (q (q (w 0x5406a801d0046 0xec00380130012 0x2408680d5002a 0x4c0378013003a) (w 0xe240068004800f 0x2400386790d02 0xac092893c801b 0x4c037800d000e)) (q (w 0x13d2003c009048a 0x4f446e87a903ba 0x3601c81b7008a 0x4e420801f00ed) (w 0x271c0098c090019 0x48408580d50fce 0x2433f80530cee 0x1c33f8019000e))) (q (q (w 0x2ecc45f80ca801b 0x19fc02c40139812 0x8460488410cee 0x2400386770022) (w 0x3600a80d5001a 0x153400980791081 0x19dc06a8015001a 0x962006c009000e)) (q (w 0x203c40087e109aa 0x313402687ce8023 0x4e671809b0156 0x4c4cc836f1b75) (w 0x41c0328b2f19c6 0x4e33b867f138e 0x9c46e81e909e9 0x267439b89c71076)))) (q (q (q (w 0x4438388410cfe 0x944ce86990e6e 0x3400a80d50026 0x43a006c0070cee) (w 0x35425c401181a6 0x3672006c007001a 0x17c29940138442 0x338a00ec7bd0ff6)) (q (w 0x19343fd80e90e96 0x2040528167160e 0x42c06a896f011a 0x62433f831f0026) (w 0x1c0cd800d00a6 0x8840da40138012 0x19342348321003a 0x2340528049160e))) (q (q (w 0x19fc33b810b010a 0x66c02981b7021a 0x4c0048189000e 0x4e03e8173001a) (w 0x1fc3a5850f1089 0x2c5c3bc864d0c9e 0xecc1da89cd0ac2 0xb450980f90ff6)) (q (w 0x31c0028a17008e 0x3540b38bc503d6 0x19dc008810f02da 0x2400680070cfe) (w 0x87449e40118026 0x44009810f0416 0x19d2008c00d00de 0x285c2ae865508e2)))))) (q (q (q (q (q (w 0x42c00a80f90166 0x2433f867701d6 0x2341fb842b013e 0x3400380110182) (w 0x265c01b82748027 0xbc21580130206 0x1c006867f0022 0x3da006c0070cfa)) (q (w 0x1c006818d001e 0x32fc003c0910012 0x205c67f88488013 0xc52006c847109e) (w 0x31bc2cc400f865a 0x23e41008305076a 0x194c46f88e715a2 0x22d45e6825e8023))) (q (q (w 0x27bc009c7bb0fa6 0x210467180a1007a 0x1c4ce86990e0e 0x1fec003854b197e) (w 0x3c4694015902e 0x8dc469400f9bc2 0x237c0078848803b 0x10c423817f0ca6)) (q (w 0x1fec0038ce3009e 0x20fa007c817002a 0x1c1c04d884111de 0x336c359804f19c6) (w 0x205c3fd8007001e 0x562648730801f 0x210c4228267109d 0x562018014803f)))) (q (q (q (w 0x72010c04f000d 0x210a00ec1fd03fe 0x2f14420801704da 0x1c1ce854f0086) (w 0x52011c67f108a 0x36c06e88410136 0x2b2c4f78843000a 0x1c42280230a96)) (q (w 0x19dc428867f0cfa 0x283a00ac00f0012 0x8040fe88c31576 0x464423834715f2) (w 0x1dc4003884b0046 0x2144597876319de 0x2400a867d1092 0x6c434140158cee))) (q (q (w 0x8e1b3806903b2 0x963dd83df05cd 0x24e439b81051086 0xd444208023133a) (w 0x153c00a8007007a 0x58a013c009001e 0xe744208843004a 0xf400b899d0e6e)) (q (w 0x153c013854d111a 0x9600a8009000e 0x2b2c0ec8657125d 0xdac6c94027895a) (w 0x1c06d80048057 0x1f4c05c86e0805b 0x210c00284030b06 0x1cac003884f1082))))) (q (q (q (q (w 0x9c0168003133a 0x62a5802b0002 0x213c32b801d0021 0x2a001c84b1092) (w 0x293c47380030402 0x213c42488471096 0x2cbc3b1875d0eb2 0x540128001000e)) (q (w 0x1132000c00f0012 0x211410d88430c82 0x162c2ec884f10a2 0x1a0433c899d1272) (w 0x213c62288508007 0x2bdc5e184710ad6 0x1e34001854d0cf2 0x1a040b1400399de))) (q (q (w 0x153c1ce8841002e 0x2400080150006 0x43408c208007 0x600780150006) (w 0x1fea001c01f10a1 0x1603d80018002 0x281a005c01b0001 0x1b5430c88490986)) (q (w 0x19fc498884f0046 0x214409c813b1096 0x400580330846 0x3e4a080050012) (w 0x212c014867f0019 0x1d743ac854b1596 0x40058007001e 0x164a080050012)))) (q (q (q (w 0x2cb2005c0190001 0x210c42887e70806 0x433d80050852 0x2a000c00b01aa) (w 0x2443fd80010d02 0x401080f48003 0x22005c7fb000b 0x5fc1b6400d8122)) (q (w 0x205c4258847109e 0x57c3fd400f8fa6 0x4006839d01ea 0x3d403588168023) (w 0x120c000800d073a 0x265c33f884f0fa6 0x3a00ac0110852 0x10a400380150d02))) (q (q (w 0x4006839d01ea 0x3600889970cfe 0x29a4264811b11e9 0x33bc3cd87710002) (w 0x214442485ab1086 0x36048800c801f 0x1b2008c0170011 0x184c03180010a8e)) (q (w 0x4a00ac0010ff6 0x21041da83cd15b6 0x2144421804b11ea 0x34442283171096) (w 0x1fec33b8011001a 0x211c0bf80708027 0x440b8845109e 0x4c00a80070b16)))))))) (q (q (q (q (w 0x12c14940138cae 0x56422884310a2 0x4442580130ff6 0x52009c6790016) (w 0x143fd80130022 0x26c05a40118ff6 0x24025884119c6 0x2c3fd80110002)) (q (w 0xb52004c00100de 0x2ce419783c70866 0x1d0c52d8d39140e 0x4425867710a2) (w 0x1f9c00488490c76 0x2e42289410cfa 0x1c0068051197d 0x3c423401180c6))) (q (q (w 0x18ec33b88451096 0x19f4004800b0022 0x118441f400b8ff6 0x3e003800d009e) (w 0x3c420813f197d 0x1c0058845109e 0x87c41f400f902e 0x152400080fd0042)) (q (w 0x205c099800f0012 0x26cc2428be08023 0x212c1bb84350546 0x2b44208679046a) (w 0xe743ac809b0162 0x5fc65f875d19c6 0x4422884f108e 0x2c0078007001a)))) (q (q (q (w 0xa4a007c8170cae 0x211442888430006 0x1fec008800f0016 0x211406f87fb000a) (w 0x33940468a5c8007 0x19fc001400b845e 0x3424b83e2801f 0x1a6407680070006)) (q (w 0x90a008c817133a 0x26c61583051366 0x12c0bf8ce31082 0x1c40b8847109e) (w 0x3c3ae8759001a 0x3e3fd80030022 0x1622008c001023e 0x9041d58c3900e6))) (q (q (w 0x29c441f834707be 0x1ad436185430ae6 0x3440008055029e 0x153c08e88170a3a) (w 0x1a04425867b10a2 0x21244218daf001a 0x240088b2f0ec6 0xc000800f0206)) (q (w 0x32241434003800e 0x44005875d1276 0xcc05880030a92 0x400788170852) (w 0x143fd8009000e 0x910ff6 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h32 h55 h59 h61 h67 h77 h95 h96 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u13 := (R u77 Z618 77)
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
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2564255 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3971,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u7 Z1141 7),Z2074,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4155,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,(R Z1363 u59 59),Z2232,(R u128 (R u127 Z3298 127) 128)⟩,⟨(R u77 Z654 77),(R u98 Z1739 98),Z2378,Z3637⟩,⟨Z936,(R u34 Z1917 34),Z2681,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4044,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1214,(R Z2112 u97 97),Z2977⟩,⟨Z518,(R Z1415 u32 32),Z2265,Z3384⟩,⟨(R Z694 u13 13),(R (R Z1794 u67 67) u97 97),Z2448,Z3706⟩,⟨(R u82 Z997 82),(R u7 Z1962 7),(R Z2749 u119 119),Z3878⟩⟩,⟨⟨⟨(R u7 Z310 7),(R (R Z4068 u32 32) u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,(R Z1259 u17 17),(R u98 Z2154 98),Z3087⟩,⟨Z548,(R (R Z1472 u13 13) u61 61),(R (R Z2323 u111 111) u125 125),Z3493⟩,⟨Z784,(R u98 Z1839 98),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3759⟩,⟨(R Z1044 u17 17),Z2019,Z2781,Z3909⟩⟩,⟨⟨⟨Z392,Z4114,Z392,Z392⟩,(R u18 Z1303 18),Z2205,(R (R Z3199 u61 61) u64 64)⟩,⟨Z610,Z1536,Z2356,Z3575⟩,⟨Z818,Z1886,Z2636,Z3800⟩,⟨(R u18 Z1087 18),Z2047,(R (R Z2880 u55 55) u64 64),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3977,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1177 u95 95) u119 119),Z2083,Z2948⟩,⟨⟨(R u65 Z447 65),Z4160,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1369,Z2242,Z3319⟩,⟨(R u77 Z659 77),Z1752,(R u63 Z2385 63),Z3644⟩,⟨Z950,(R u98 Z1936 98),(R Z2699 u114 114),Z3849⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4049,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1227,Z2117,Z2992⟩,⟨Z525,Z1428,Z2270,Z3456⟩,⟨(R u77 Z707 77),(R u34 Z1800 34),(R Z2458 u64 64),Z3721⟩,⟨(R u82 Z1007 82),Z1985,Z2753,Z3883⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z4074 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1268,(R u98 Z2163 98),(R (R Z3094 u59 59) u64 64)⟩,⟨Z557,Z1500,Z2332,Z3500⟩,⟨Z792,Z1854,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3763⟩,⟨Z1053,Z2026,Z2788,Z3916⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4124,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u82 Z1322 82),(R (R Z2219 u111 111) u123 123),(R u128 Z3215 128)⟩,⟨Z614,(R Z1552 u96 96),Z2361,Z3585⟩,⟨(R Z829 u96 96),Z1893,(R (R Z2646 u119 119) u123 123),Z3813⟩,⟨(R u82 Z1103 82),Z2055,Z2897,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4017,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,Z2093,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z486,Z4164,Z486,Z486⟩,(R (R Z1389 u95 95) u123 123),Z2253,Z3327⟩,⟨(R u77 Z665 77),Z1765,(R u63 Z2394 63),Z3680⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1943 98),Z2710,Z3860⟩⟩,⟨⟨⟨Z275,Z4055,Z275,Z275⟩,Z1236,(R u34 Z2128 34),Z2998⟩,⟨Z531,(R Z1442 u96 96),(R Z2297 u61 61),Z3465⟩,⟨(R u7 Z741 7),(R u34 Z1813 34),(R u128 Z2475 128),Z3735⟩,⟨(R u82 Z1011 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z2761,Z3895⟩⟩,⟨⟨⟨(R u7 Z322 7),(R (R Z4078 u32 32) u96 96),(R u7 Z322 7),(R u7 Z322 7)⟩,Z1277,Z2174,Z3113⟩,⟨Z565,Z1509,Z2337,Z3524⟩,⟨Z804,Z1868,Z2598,Z3773⟩,⟨Z1065,Z2039,(R Z2800 u114 114),Z3924⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4131,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u82 Z1329 82),Z2223,(R Z3228 u125 125)⟩,⟨(R u77 Z645 77),(R u63 Z1571 63),Z2365,Z3595⟩,⟨(R u82 Z910 82),(R Z1901 u97 97),Z2654,Z3826⟩,⟨(R u82 Z1113 82),Z2061,Z2904,Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4038,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1201,Z2102,Z2966⟩,⟨(R Z510 u66 66),Z1394,Z2257,Z3337⟩,⟨(R u77 Z669 77),Z1777,(R u63 Z2401 63),Z3686⟩,⟨(R u18 Z974 18),(R u98 Z1950 98),(R (R Z2726 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4061,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1247,(R u98 Z2145 98),(R Z3017 u114 114)⟩,⟨Z541,Z1458,Z2307,Z3473⟩,⟨Z778,(R u98 Z1829 98),(R u128 Z2481 128),Z3741⟩,⟨Z1025,Z2014,Z2773,Z3902⟩⟩,⟨⟨⟨(R u7 Z361 7),Z4109,(R u7 Z361 7),(R u7 Z361 7)⟩,(R Z1286 u81 81),(R Z2193 u59 59),Z3194⟩,⟨Z595,Z1532,Z2343,Z3546⟩,⟨Z810,(R Z1877 u33 33),(R (R Z2620 u55 55) u59 59),Z3787⟩,⟨Z1076,Z2043,Z2859,Z3930⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4137,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1343,Z2228,(R u128 (R u127 Z3292 127) 128)⟩,⟨(R u77 Z650 77),(R u34 Z1719 34),Z2374,Z3620⟩,⟨Z924,(R u34 Z1906 34),Z2665,Z3830⟩,⟨(R u82 Z1121 82),Z2065,Z2920,Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3972,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1151 u55 55),Z2076,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z440 65),Z4156,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1364 u59 59),Z2233,(R u128 (R Z3316 u96 96) 128)⟩,⟨(R u77 Z656 77),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2379,Z3639⟩,⟨Z937,(R u34 Z1918 34),Z2682,Z3840⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4045,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1215,(R Z2114 u97 97),Z2978⟩,⟨Z519,(R Z1420 u32 32),Z2267,Z3385⟩,⟨(R Z695 u13 13),(R (R Z1795 u67 67) u97 97),Z2450,Z3716⟩,⟨(R u82 Z998 82),(R u7 Z1965 7),(R (R Z2750 u119 119) u125 125),Z3880⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4069 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1262,(R u98 Z2157 98),Z3091⟩,⟨Z550,(R (R Z1473 u13 13) u61 61),Z2329,Z3495⟩,⟨Z786,(R u98 Z1840 98),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3760⟩,⟨(R Z1046 u17 17),Z2020,Z2782,Z3912⟩⟩,⟨⟨⟨Z395,Z4119,Z395,Z395⟩,(R u18 Z1306 18),Z2211,(R (R Z3200 u61 61) u64 64)⟩,⟨Z611,Z1545,Z2357,Z3577⟩,⟨Z821,Z1887,(R (R Z2641 u119 119) u123 123),Z3803⟩,⟨(R u18 Z1089 18),Z2051,(R (R Z2881 u55 55) u64 64),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3978,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z2088 u33 33),Z2958⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z4161,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,Z1375,Z2247,Z3321⟩,⟨(R u77 Z660 77),Z1754,(R u63 Z2388 63),Z3651⟩,⟨Z952,(R u98 Z1937 98),Z2700,Z3854⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),(R (R Z4050 u32 32) u96 96),(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,(R Z1230 u96 96),(R u34 Z2119 34),Z2994⟩,⟨Z528,Z1429,Z2275,Z3460⟩,⟨Z723,(R u34 Z1801 34),(R Z2459 u64 64),Z3722⟩,⟨(R u82 Z1008 82),(R (R Z2005 u111 111) u119 119),Z2755,Z3884⟩⟩,⟨⟨⟨(R u7 Z318 7),(R (R Z4075 u32 32) u96 96),(R u7 Z318 7),(R u7 Z318 7)⟩,Z1271,Z2166,(R (R Z3096 u59 59) u64 64)⟩,⟨(R Z559 u67 67),Z1506,Z2333,Z3506⟩,⟨Z795,Z1860,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3764⟩,⟨Z1058,Z2028,Z2789,Z3917⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4127,(R Z401 u71 71),(R Z401 u71 71)⟩,(R u82 Z1323 82),(R Z2220 u123 123),(R u128 Z3216 128)⟩,⟨Z615,(R u63 Z1566 63),Z2362,Z3589⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1894,Z2647,Z3816⟩,⟨(R u82 Z1107 82),Z2056,(R u128 Z2899 128),Z3950⟩⟩⟩,⟨⟨⟨⟨Z184,(R (R Z4019 u32 32) u96 96),Z184,Z184⟩,Z1186,Z2094,(R Z2962 u123 123)⟩,⟨⟨Z495,Z4165,Z495,Z495⟩,(R (R Z1390 u95 95) u123 123),Z2254,Z3328⟩,⟨(R u77 Z666 77),Z1766,(R u63 Z2396 63),Z3682⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1944 98),(R (R Z2721 u55 55) u61 61),Z3861⟩⟩,⟨⟨⟨Z277,Z4056,Z277,Z277⟩,Z1239,(R u34 Z2131 34),Z3001⟩,⟨Z532,(R Z1446 u96 96),(R (R Z2299 u13 13) u61 61),Z3467⟩,⟨(R Z747 u13 13),(R u98 Z1826 98),(R u128 Z2477 128),Z3737⟩,⟨(R u82 Z1012 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z2762,Z3896⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4103,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1280,Z2179,(R u128 Z3116 128)⟩,⟨Z575,Z1510,Z2338,Z3531⟩,⟨Z805,Z1872,(R (R Z2615 u55 55) u59 59),Z3774⟩,⟨Z1069,Z2040,(R Z2801 u114 114),(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨⟨Z405,Z4132,Z405,Z405⟩,(R u82 Z1332 82),Z2224,(R u63 Z3246 63)⟩,⟨(R u77 Z646 77),(R u63 Z1572 63),Z2368,Z3596⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1903 u97 97),Z2655,Z3827⟩,⟨(R u82 Z1114 82),Z2062,(R u128 Z2905 128),Z3959⟩⟩⟩,⟨⟨⟨⟨Z194,Z4039,Z194,Z194⟩,(R Z1203 u32 32),Z2103,Z2968⟩,⟨Z512,Z1398,Z2258,Z3339⟩,⟨(R u77 Z670 77),Z1778,(R u63 Z2402 63),Z3691⟩,⟨(R u18 Z981 18),Z1955,Z2736,Z3873⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4063,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1248,(R u98 Z2148 98),Z3071⟩,⟨Z542,(R Z1469 u61 61),(R u77 Z2309 77),Z3488⟩,⟨Z779,(R u98 Z1836 98),(R Z2483 u111 111),Z3745⟩,⟨Z1037,Z2015,(R Z2776 u50 50),(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z362 7),Z4110,(R u7 Z362 7),(R u7 Z362 7)⟩,Z1288,(R Z2195 u59 59),Z3195⟩,⟨Z597,Z1533,Z2345,Z3547⟩,⟨Z812,Z1880,Z2623,Z3789⟩,⟨(R u18 Z1077 18),Z2044,Z2871,Z3931⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4139,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1344,Z2229,(R u128 (R u127 Z3293 127) 128)⟩,⟨(R u77 Z651 77),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2375,Z3632⟩,⟨Z926,(R u34 Z1910 34),(R Z2671 u50 50),Z3831⟩,⟨Z1129,Z2067,Z2922,(R (R Z3966 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3975,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,Z1156,Z2077,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4157,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,(R Z1366 u59 59),Z2235,Z3317⟩,⟨(R u77 Z657 77),Z1746,Z2380,Z3641⟩,⟨(R Z940 u17 17),(R u34 Z1922 34),(R Z2696 u114 114),Z3847⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4046,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,Z1218,(R Z2115 u97 97),(R Z2989 u50 50)⟩,⟨Z522,Z1423,Z2268,Z3422⟩,⟨(R u77 Z701 77),(R (R Z1796 u67 67) u97 97),Z2453,Z3718⟩,⟨(R u82 Z999 82),(R u7 Z1971 7),(R Z2751 u125 125),Z3881⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4070 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1264,(R u98 Z2158 98),(R (R Z3092 u59 59) u64 64)⟩,⟨Z551,(R u77 Z1490 77),Z2330,Z3496⟩,⟨Z788,(R u98 Z1841 98),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3761⟩,⟨Z1051,Z2021,Z2783,Z3913⟩⟩,⟨⟨⟨Z398,Z4121,Z398,Z398⟩,(R u82 Z1316 82),(R (R Z2217 u111 111) u123 123),(R (R Z3201 u61 61) u64 64)⟩,⟨Z612,Z1546,Z2358,Z3579⟩,⟨(R Z826 u96 96),Z1888,(R (R Z2642 u119 119) u123 123),Z3806⟩,⟨(R u18 Z1094 18),Z2052,(R (R Z2883 u55 55) u64 64),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3979,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R Z2089 u33 33),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4162,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,Z1381,Z2250,Z3323⟩,⟨(R u77 Z663 77),Z1763,(R u63 Z2390 63),Z3661⟩,⟨Z961,(R u98 Z1938 98),Z2706,Z3858⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4053,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,(R Z1234 u96 96),(R u34 Z2122 34),Z2995⟩,⟨Z529,Z1430,Z2276,Z3462⟩,⟨Z724,(R u34 Z1802 34),(R Z2460 u64 64),Z3726⟩,⟨(R u82 Z1009 82),(R (R Z2006 u71 71) u111 111),Z2756,Z3885⟩⟩,⟨⟨⟨(R u7 Z319 7),(R (R Z4076 u32 32) u96 96),(R u7 Z319 7),(R u7 Z319 7)⟩,Z1273,Z2170,(R u128 Z3109 128)⟩,⟨(R Z560 u67 67),Z1507,Z2335,Z3517⟩,⟨(R Z798 u32 32),Z1866,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3765⟩,⟨Z1063,Z2031,Z2793,Z3919⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4128,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u82 Z1325 82),(R (R Z2221 u111 111) u123 123),(R u128 Z3217 128)⟩,⟨Z616,(R u63 Z1568 63),Z2363,Z3591⟩,⟨(R u82 Z906 82),Z1898,Z2652,Z3817⟩,⟨(R u82 Z1108 82),Z2057,(R u128 Z2900 128),Z3951⟩⟩⟩,⟨⟨⟨⟨Z185,Z4034,Z185,Z185⟩,Z1189,Z2096,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z497,Z4166,Z497,Z497⟩,(R (R Z1392 u95 95) u123 123),Z2255,Z3333⟩,⟨(R u77 Z667 77),(R Z1768 u33 33),(R u63 Z2398 63),Z3683⟩,⟨(R (R Z969 u67 67) u81 81),(R u98 Z1948 98),(R (R Z2722 u55 55) u61 61),Z3863⟩⟩,⟨⟨⟨Z287,Z4059,Z287,Z287⟩,Z1242,(R u34 Z2134 34),(R Z3015 u114 114)⟩,⟨Z536,Z1447,(R (R Z2300 u13 13) u61 61),Z3469⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 Z1827 98),Z2479,Z3738⟩,⟨Z1021,Z2011,Z2767,Z3897⟩⟩,⟨⟨⟨Z353,Z4104,Z353,Z353⟩,(R Z1282 u81 81),Z2185,(R Z3121 u123 123)⟩,⟨Z584,Z1519,Z2339,Z3539⟩,⟨Z807,(R Z1874 u33 33),(R (R Z2616 u55 55) u59 59),Z3784⟩,⟨(R Z1070 u81 81),Z2041,(R Z2804 u114 114),Z3928⟩⟩,⟨⟨⟨Z406,Z4135,Z406,Z406⟩,Z1337,Z2226,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u77 Z647 77),(R u63 Z1573 63),Z2370,Z3606⟩,⟨Z917,(R Z1904 u97 97),Z2656,Z3828⟩,⟨(R u82 Z1115 82),Z2063,(R Z2908 u119 119),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4040,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1211,Z2106,Z2969⟩,⟨Z513,Z1403,Z2259,Z3341⟩,⟨Z671,Z1780,Z2435,Z3697⟩,⟨(R u18 Z983 18),Z1958,(R (R Z2747 u119 119) u125 125),Z3874⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4064,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1251,(R u98 Z2151 98),Z3085⟩,⟨Z544,(R (R Z1470 u13 13) u61 61),(R u77 Z2311 77),Z3489⟩,⟨Z781,(R u98 Z1837 98),Z2488,Z3756⟩,⟨Z1038,Z2016,(R Z2778 u50 50),Z3906⟩⟩,⟨⟨⟨(R u7 Z363 7),Z4112,(R u7 Z363 7),(R u7 Z363 7)⟩,(R u18 Z1293 18),(R Z2196 u59 59),Z3196⟩,⟨Z600,Z1534,Z2348,Z3560⟩,⟨Z814,Z1881,Z2624,Z3791⟩,⟨(R u18 Z1081 18),Z2045,Z2872,Z3938⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4140,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1349,Z2230,(R u128 (R u127 Z3295 127) 128)⟩,⟨(R u77 Z652 77),(R u98 Z1735 98),Z2376,Z3633⟩,⟨Z934,(R u34 Z1911 34),Z2679,Z3833⟩,⟨(R u7 Z1132 7),Z2070,Z2932,Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3976,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1176 u71 71) u95 95),Z2080,Z2946⟩,⟨⟨(R u65 Z446 65),Z4158,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1367 u59 59),Z2240,Z3318⟩,⟨(R u77 Z658 77),Z1751,Z2381,Z3642⟩,⟨Z948,(R u98 Z1932 98),(R Z2697 u114 114),Z3848⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4048,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1224,(R Z2116 u97 97),(R Z2990 u50 50)⟩,⟨Z524,Z1424,Z2269,Z3427⟩,⟨(R u77 Z706 77),Z1799,(R Z2456 u64 64),Z3719⟩,⟨(R u82 Z1000 82),(R Z1979 u55 55),(R (R Z2752 u119 119) u125 125),Z3882⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4073 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1265,(R u98 Z2160 98),(R (R Z3093 u59 59) u64 64)⟩,⟨Z554,(R (R Z1495 u95 95) u125 125),Z2331,Z3498⟩,⟨Z790,Z1852,Z2525,Z3762⟩,⟨Z1052,Z2025,Z2787,Z3914⟩⟩,⟨⟨⟨Z399,Z4123,Z399,Z399⟩,(R u82 Z1319 82),(R Z2218 u111 111),(R u128 Z3214 128)⟩,⟨Z613,(R Z1548 u96 96),Z2359,Z3582⟩,⟨(R Z827 u96 96),Z1892,(R (R Z2645 u119 119) u123 123),Z3810⟩,⟨Z1100,Z2053,(R (R Z2884 u55 55) u64 64),(R (R Z3946 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3980,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2091,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z452 65),Z4163,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1388 u95 95),Z2252,Z3325⟩,⟨(R u77 Z664 77),Z1764,(R u63 Z2392 63),Z3670⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z1942 98),Z2707,Z3859⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4054,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1235,(R u34 Z2125 34),Z2997⟩,⟨Z530,Z1436,Z2281,Z3463⟩,⟨(R u7 Z729 7),(R u34 Z1810 34),(R u128 Z2473 128),Z3733⟩,⟨(R u82 Z1010 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2757,Z3886⟩⟩,⟨⟨⟨(R u7 Z320 7),(R (R Z4077 u32 32) u96 96),(R u7 Z320 7),(R u7 Z320 7)⟩,Z1274,Z2172,(R u128 Z3110 128)⟩,⟨(R Z564 u67 67),Z1508,Z2336,Z3521⟩,⟨(R Z803 u32 32),Z1867,Z2594,Z3771⟩,⟨Z1064,Z2033,Z2795,Z3923⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4129,(R Z403 u71 71),(R Z403 u71 71)⟩,(R u82 Z1328 82),(R (R Z2222 u111 111) u123 123),(R u128 Z3219 128)⟩,⟨Z617,(R u63 Z1569 63),Z2364,Z3594⟩,⟨(R u82 Z907 82),(R Z1900 u97 97),Z2653,Z3823⟩,⟨(R u82 Z1109 82),Z2058,Z2901,Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z4035 u32 32) u96 96),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1192,Z2100,Z2965⟩,⟨⟨Z498,Z4167,Z498,Z498⟩,(R (R Z1393 u95 95) u123 123),Z2256,Z3335⟩,⟨(R u77 Z668 77),(R Z1769 u33 33),(R u63 Z2399 63),Z3684⟩,⟨(R u18 Z972 18),(R u98 Z1949 98),(R (R Z2724 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨Z288,Z4060,Z288,Z288⟩,Z1245,(R u34 Z2137 34),(R Z3016 u114 114)⟩,⟨Z539,Z1452,(R (R Z2302 u13 13) u61 61),Z3470⟩,⟨Z777,(R u98 Z1828 98),(R u128 Z2480 128),Z3739⟩,⟨Z1023,Z2013,Z2768,Z3901⟩⟩,⟨⟨⟨(R u7 Z357 7),Z4105,(R u7 Z357 7),(R u7 Z357 7)⟩,(R Z1285 u81 81),(R Z2191 u59 59),Z3177⟩,⟨Z593,Z1520,Z2341,Z3543⟩,⟨Z808,(R Z1875 u33 33),(R (R Z2619 u55 55) u59 59),Z3786⟩,⟨(R Z1074 u81 81),Z2042,(R Z2805 u114 114),Z3929⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4136,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1341,Z2227,(R u128 (R u127 Z3291 127) 128)⟩,⟨(R u77 Z648 77),(R Z1574 u32 32),Z2371,Z3613⟩,⟨Z922,Z1905,Z2664,Z3829⟩,⟨(R u82 Z1120 82),Z2064,Z2912,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4041,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1212,Z2109,Z2971⟩,⟨Z517,Z1404,Z2262,Z3382⟩,⟨Z687,Z1789,Z2446,Z3704⟩,⟨(R u18 Z985 18),Z1959,(R (R Z2748 u119 119) u125 125),Z3875⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z4067 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,Z1254,(R u98 Z2152 98),Z3086⟩,⟨Z545,(R (R Z1471 u13 13) u61 61),(R u77 Z2320 77),Z3491⟩,⟨Z782,(R u98 Z1838 98),Z2499,Z3758⟩,⟨Z1043,Z2017,(R Z2779 u50 50),Z3908⟩⟩,⟨⟨⟨Z373,Z4113,Z373,Z373⟩,(R u18 Z1299 18),Z2198,(R (R Z3198 u61 61) u64 64)⟩,⟨Z606,Z1535,Z2354,Z3572⟩,⟨Z816,Z1882,Z2630,Z3799⟩,⟨(R u18 Z1083 18),Z2046,Z2878,Z3939⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4153,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1355,Z2231,(R u128 (R u127 Z3296 127) 128)⟩,⟨(R u77 Z653 77),(R u98 Z1736 98),Z2377,Z3635⟩,⟨Z935,(R u34 Z1916 34),Z2680,Z3835⟩,⟨(R u7 Z1135 7),Z2071,(R (R Z2933 u59 59) u61 61),Z3970⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
