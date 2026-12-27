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
private def s2566992 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 1490998) (lf 141838208024582) (lf 141838208024582)) (lf 129205167038635) (lf 114363102478534) (lf 132506789224625)) (node (lf 114910844559501) (lf 100617462112403) (lf 16443449557) (lf 25636356158)) (node (lf 101715631349911) (lf 1116994424628641944) (lf 123709890977997) (lf 3211591)) (node (lf 123705863938201) (lf 7047028807) (lf 62129454243913) (lf 3473789))) (node (node (node (lf 13356032135) (lf 136351925076026) (lf 13356032135) (lf 13356032135)) (lf 12684992683) (lf 132505178595533) (lf 134156727763122)) (node (lf 5570453523) (lf 7852204085) (lf 1777753) (lf 3449251)) (node (lf 50031738724379) (lf 103366643826858) (lf 9298167940976811278492) (lf 3408225)) (node (lf 56628540203047) (lf 1663051) (lf 1117020816129196200) (lf 123154966773776))) (node (node (node (lf 5033517067) (lf 136353267253326) (lf 5033517067) (lf 5033517067)) (lf 11812593834) (lf 1728595) (lf 1135043461982863540)) (node (lf 954862087519248530) (lf 11437260579666835947542) (lf 16711884953) (lf 3195173)) (node (lf 121506572181645) (lf 1135011022429913244) (lf 12986944728738600452128) (lf 3359083)) (node (lf 1035927981531652230) (lf 120410416439435) (lf 1941613) (lf 131951596797976))) (node (node (node (lf 5301739527) (lf 133056342933606) (lf 5301739527) (lf 5301739527)) (lf 1080961229026328720) (lf 133605361344659) (lf 1121530463204868280)) (node (lf 12282175639) (lf 66524279136297) (lf 120960977617098) (lf 3424567)) (node (lf 10738720918) (lf 56630151028807) (lf 16242262243) (lf 3391859)) (node (lf 15637749897) (lf 14832738507) (lf 130307900154029) (lf 100066161770526)))) (node (node (node (node (lf 9799024774) (lf 126456051843126) (lf 9799024774) (lf 9799024774)) (lf 129205167022219) (lf 1712209) (lf 64329148424243)) (node (lf 936836693155217544) (lf 133602810945683) (lf 16443416725) (lf 2040049)) (node (lf 119307817394325) (lf 33539064487963) (lf 121510733455517) (lf 3490127)) (node (lf 1008894837821505680) (lf 7047159881) (lf 66528037642313) (lf 3441023))) (node (node (node (lf 110510650499207) (lf 1835104) (lf 110510650499207) (lf 110510650499207)) (lf 11879686285) (lf 114912858284177) (lf 66528306159701)) (node (lf 12013723795) (lf 12148170901) (lf 66526963769417) (lf 3383707)) (node (lf 50029859659787) (lf 68723570860077) (lf 6510338127) (lf 3539297)) (node (lf 96218610196615) (lf 50033081278475) (lf 59930564976683) (lf 136349106503696))) (node (node (node (lf 111062084059275) (lf 128657491050586) (lf 111062084059275) (lf 111062084059275)) (lf 62125695688749) (lf 63228026183699) (lf 2039929)) (node (lf 17044108140551) (lf 101717107957911) (lf 1794139) (lf 3326245)) (node (lf 990879889489035404) (lf 4228341807) (lf 15101304993) (lf 3178861)) (node (lf 3825606697) (lf 981897982156300426) (lf 68726792478797) (lf 102265050841116))) (node (node (node (lf 3154370571) (lf 133056611369066) (lf 3154370571) (lf 3154370571)) (lf 32439284441139) (lf 6241820755) (lf 1711436585663037532)) (node (lf 100615985488007) (lf 11511025036863824265240) (lf 53332555817037) (lf 3359035)) (node (lf 18144022470673) (lf 13893181639) (lf 1612345848116297766) (lf 3309941)) (node (lf 58827026571307) (lf 15906513101) (lf 1135037413930401964) (lf 119857371365406)))) (node (node (node (node (lf 581639) (lf 138550679928886) (lf 581639) (lf 581639)) (lf 1417261) (lf 62127843434569) (lf 1666395641519685682)) (node (lf 7674638256168252833928) (lf 133603213598867) (lf 14564253847) (lf 3162371)) (node (lf 6789122479188201341064) (lf 11584834534455804051482) (lf 123709890928797) (lf 3359067)) (node (lf 1417385) (lf 13490512009) (lf 13282196226605859799080) (lf 83572547584016))) (node (node (node (lf 110512261243017) (lf 1982578) (lf 110512261243017) (lf 110512261243017)) (lf 15906218125) (lf 123709085556881) (lf 68727597867061)) (node (lf 86321931657363) (lf 16443187381) (lf 12691900403601361141784) (lf 3522841)) (node (lf 1286173) (lf 103916399665309) (lf 6375989279) (lf 3342691)) (node (lf 127004935774343) (lf 12175328519691929477130) (lf 1630361895557480490) (lf 100065759117336))) (node (node (node (lf 112710479093899) (lf 126458870415456) (lf 112710479093899) (lf 112710479093899)) (lf 97318524526737) (lf 16309199059) (lf 1693419988130267224)) (node (lf 10256632912558071889926) (lf 101167352135846) (lf 12765570287955625000986) (lf 3309867)) (node (lf 8117414157133615890572) (lf 4228243487) (lf 1859683) (lf 3285391)) (node (lf 12416524455) (lf 5436448843) (lf 13429734148749316948012) (lf 123155772080156))) (node (node (node (lf 5301854215) (lf 136355548954736) (lf 5301854215) (lf 5301854215)) (lf 32439284424723) (lf 7852499029) (lf 16980549869)) (node (lf 6715326495144419672198) (lf 101717107875993) (lf 68725718605853) (lf 3350935)) (node (lf 53328528793617) (lf 13490512007) (lf 128108608413863) (lf 3424633)) (node (lf 58827831861259) (lf 15906480269) (lf 62129722695729) (lf 131951999451166)))) (node (node (node (node (lf 11208302727) (lf 123157785346106) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 62128917192781) (lf 134706483585203)) (node (lf 3422740499) (lf 1482805) (lf 14497235094) (lf 3260675)) (node (lf 7969822190145161576584) (lf 103366643826858) (lf 139103053652125) (lf 3490139)) (node (lf 1368103) (lf 15638143177) (lf 136904835915977) (lf 102264245534736))) (node (node (node (lf 106507) (lf 123159127523406) (lf 106507) (lf 106507)) (lf 3154468903) (lf 132506252353681) (lf 136905641320629)) (node (lf 117110136283283) (lf 1499191) (lf 15101272265) (lf 3408159)) (node (lf 85837127663781805736280076) (lf 139100906021021) (lf 53332555735073) (lf 3506535)) (node (lf 127005875298439) (lf 129207314784459) (lf 129758144512170) (lf 119856968712216))) (node (node (node (lf 918828892453707914) (lf 136354475212896) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030849681) (lf 133604958691475) (lf 16712114393)) (node (lf 87421443301511) (lf 100617260679318) (lf 120960977617098) (lf 3277107)) (node (lf 2080595991) (lf 1745097) (lf 194621209395299) (lf 3457393)) (node (lf 11879653513) (lf 7315529805) (lf 132507057873101) (lf 133051376877596))) (node (node (lf 1187857) (lf 11289668611578937106450) (lf 14832804051) (lf 16980353213)) (node (lf 84628054252200188107210772) (lf 136901614182553) (lf 53332555702301) (lf 3227973)) (node (lf 123705863954589) (lf 15503777927) (lf 127558852591782) (lf 3219847)) (node (lf 102816082665643) (lf 5436465227) (lf 1657386792259289136) (lf 1425454))))) (node (node (node (node (node (lf 1138823) (lf 113261912113206) (lf 1138823) (lf 1138823)) (lf 102816082649227) (lf 13960339658) (lf 16174948529)) (node (lf 114910844559497) (lf 133602945179827) (lf 14564368533) (lf 2072825)) (node (lf 119307817394327) (lf 1116994424494424216) (lf 139103322218715) (lf 3162443)) (node (lf 123705863938193) (lf 5973352521) (lf 62129454243881) (lf 3359103))) (node (node (node (lf 891803995751907463) (lf 138550948364346) (lf 891803995751907463) (lf 891803995751907463)) (lf 11611234445) (lf 114912858316945) (lf 133605831098546)) (node (lf 10134659219) (lf 7852236853) (lf 66526963769429) (lf 3482023)) (node (lf 32437673615379) (lf 12550815914) (lf 9298154428528259072156) (lf 3440993)) (node (lf 56628540137479) (lf 50033081294923) (lf 1117024664621220008) (lf 126453501706256))) (node (node (node (lf 11476770955) (lf 138552290541646) (lf 11476770955) (lf 11476770955)) (lf 11812593830) (lf 63228026200147) (lf 1117027414004367540)) (node (lf 954862087519273109) (lf 11437260579666835849238) (lf 123709622493337) (lf 3227941)) (node (lf 121508719730837) (lf 1135011022429847708) (lf 12986944728738332016672) (lf 3391851)) (node (lf 1384489) (lf 129206509461643) (lf 68727060930667) (lf 133051108442136))) (node (node (node (lf 3154370577) (lf 136354877866086) (lf 3154370577) (lf 3154370577)) (lf 1080961229026295952) (lf 1089990970819895442) (lf 2072701)) (node (lf 100615985488019) (lf 66524279136281) (lf 14698561738) (lf 3506487)) (node (lf 1302678) (lf 56630151012359) (lf 1892455) (lf 3424627)) (node (lf 8560118009301034123400) (lf 15906480331) (lf 132507057627309) (lf 102265185058846)))) (node (node (node (node (lf 1105927) (lf 128655075131446) (lf 1105927) (lf 1105927)) (lf 837765199746654346) (lf 53331750412365) (lf 63228563054643)) (node (lf 936845489248239752) (lf 102816619585683) (lf 9003002018649834406036) (lf 2040033)) (node (lf 119307280490633) (lf 33539064422427) (lf 139103053766861) (lf 3162451)) (node (lf 1008894837821472912) (lf 14027399367) (lf 66528037642281) (lf 3473791))) (node (node (node (lf 110511187370119) (lf 1884262) (lf 110511187370119) (lf 110511187370119)) (lf 15906250925) (lf 132506252353743) (lf 66528306159669)) (node (lf 14161207443) (lf 16443154611) (lf 53332287234073) (lf 3162383)) (node (lf 50031738740763) (lf 68723570860061) (lf 6510338079) (lf 3162467)) (node (lf 127005338443943) (lf 58829174300683) (lf 1630362445917470794) (lf 138548129792016))) (node (node (node (lf 86321394720907) (lf 131956025983066) (lf 86321394720907) (lf 86321394720907)) (lf 62125695688745) (lf 1522266157712302098) (lf 66528306077785)) (node (lf 30238650343447) (lf 101717107859607) (lf 51133398278171) (lf 3326247)) (node (lf 990895282853224596) (lf 4228341791) (lf 15101272273) (lf 3244397)) (node (lf 7046832169) (lf 1053955576194228362) (lf 68726792478765) (lf 1277980))) (node (node (node (lf 5301854219) (lf 136355146301546) (lf 5301854219) (lf 5301854219)) (lf 63225610018867) (lf 7852433491) (lf 1711436585663037500)) (node (lf 10671546503) (lf 11511308765289616048152) (lf 68725987057755) (lf 3391803)) (node (lf 53328528793629) (lf 127007486189767) (lf 1612345848116068390) (lf 3342709)) (node (lf 58827831877675) (lf 14027432077) (lf 1135039063399170220) (lf 123155906297886)))) (node (node (node (node (lf 2617434119) (lf 1523770) (lf 2617434119) (lf 2617434119)) (lf 3288703019) (lf 62128917192783) (lf 1666395090623021106)) (node (lf 1204243) (lf 837769598330101906) (lf 14161600663) (lf 3187075)) (node (lf 7969714099905612644488) (lf 11584834534455803985946) (lf 123709890863261) (lf 3391835)) (node (lf 1482921) (lf 14564335817) (lf 136905372803303) (lf 86871082516496))) (node (node (node (lf 900812294115631238) (lf 2031736) (lf 900812294115631238) (lf 900812294115631238)) (lf 1433647) (lf 132505178579089) (lf 13724918087124272185396)) (node (lf 99516071190675) (lf 12685058197) (lf 15101272277) (lf 3244315)) (node (lf 33537319477275) (lf 139100906021045) (lf 1843297) (lf 3359079)) (node (lf 100617059360903) (lf 120410416455883) (lf 130307900137643) (lf 102264782405656))) (node (node (node (lf 95118293082253) (lf 128657893703776) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849709) (lf 14295916691) (lf 1693419988130267192)) (node (lf 87421443301523) (lf 101167352135830) (lf 12765570287955624935450) (lf 3457327)) (node (lf 1302559) (lf 630857) (lf 63229100089443) (lf 3375473)) (node (lf 11342766217) (lf 6241755211) (lf 13429788191944845393964) (lf 126454307012636))) (node (node (node (lf 5301985287) (lf 138554572243056) (lf 5301985287) (lf 5301985287)) (lf 63225878470707) (lf 6241820693) (lf 16980549853)) (node (lf 1253401) (lf 136901614297257) (lf 68725987057749) (lf 3547567)) (node (lf 53328528744465) (lf 15503843527) (lf 127008828350631) (lf 3449251)) (node (lf 10994520702001000833034) (lf 8707854109071898132620) (lf 1657386792527921232) (lf 136350046027806)))) (node (node (node (node (lf 13355786375) (lf 126456320278586) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 62128917192777) (lf 133605898215603)) (node (lf 5570224147) (lf 3825639475) (lf 118761350283414) (lf 3293443)) (node (lf 7969822190145161560200) (lf 103366643826858) (lf 9298167940976811344076) (lf 3244381)) (node (lf 30239724216359) (lf 14564270217) (lf 136904835915945) (lf 1179664))) (node (node (node (lf 221195) (lf 126457662455886) (lf 221195) (lf 221195)) (lf 11142112670088899674150) (lf 8855446076609906966728) (lf 139104664576213)) (node (lf 99516339658901) (lf 31339772796967) (lf 15101272217) (lf 3490079)) (node (lf 103914654638229) (lf 139100905971869) (lf 53332287299617) (lf 3539303)) (node (lf 819750800968704134) (lf 120410282221707) (lf 1062978719843958954) (lf 123155503644696))) (node (node (node (lf 918828892453732493) (lf 138553498501216) (lf 918828892453732493) (lf 918828892453732493)) (lf 132503030833297) (lf 16309248211) (lf 16712114361)) (node (lf 100615985504407) (lf 1515577) (lf 120960977617098) (lf 3309875)) (node (lf 86441664369572614550798358) (lf 1745101) (lf 133606435250403) (lf 3482023)) (node (lf 15637815465) (lf 5436448781) (lf 132507057873069) (lf 136349911810076))) (node (node (lf 5436219409) (lf 11289920813158069854226) (lf 16443416787) (lf 139104664395965)) (node (lf 84628054252200188107210760) (lf 833265998702641304) (lf 68725987057693) (lf 3293509)) (node (lf 123705863954585) (lf 1035941177416278150) (lf 127008761233574) (lf 3375485)) (node (lf 96218878664843) (lf 5302214727) (lf 16175177905) (lf 113261375242286))))) (node (node (node (node (node (lf 1204359) (lf 119858981978166) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 13960339654) (lf 1085497268139327664)) (node (lf 114910844690577) (lf 102816485367955) (lf 16443482325) (lf 2072817)) (node (lf 101715094462601) (lf 1531963) (lf 123709890977949) (lf 3342667)) (node (lf 123705863905425) (lf 7047094345) (lf 66527500755017) (lf 3383707))) (node (node (node (lf 84122371432583) (lf 1687630) (lf 84122371432583) (lf 84122371432583)) (lf 15906218155) (lf 123709085573321) (lf 2007157)) (node (lf 12013707411) (lf 12416622771) (lf 53332287332377) (lf 3514795)) (node (lf 50029859659795) (lf 1548349) (lf 9298167940976408625308) (lf 3490145)) (node (lf 10847144907794660253702) (lf 58829979623499) (lf 1925227) (lf 128652524994576))) (node (node (node (lf 13624254603) (lf 123159932829786) (lf 13624254603) (lf 13624254603)) (lf 11745444006) (lf 50033483997203) (lf 1135041812513849524)) (node (lf 1237015) (lf 11437260579116744491030) (lf 123709622395033) (lf 3260709)) (node (lf 121508719730829) (lf 1135011022027194524) (lf 15101305049) (lf 3457387)) (node (lf 3825541159) (lf 129207314768011) (lf 62129722712141) (lf 138548666662936))) (node (node (node (lf 5301854225) (lf 138553901154406) (lf 5301854225) (lf 5301854225)) (lf 1080961228892078224) (lf 1744981) (lf 68727329366109)) (node (lf 10671546515) (lf 66524279119897) (lf 1810525) (lf 3522871)) (node (lf 1318945) (lf 1468216364308684806) (lf 57731273482279) (lf 3473779)) (node (lf 1400875) (lf 13758980237) (lf 1135039063399416012) (lf 1294366)))) (node (node (node (node (lf 188423) (lf 131953610063926) (lf 188423) (lf 188423)) (lf 1053937981860438154) (lf 62127843434573) (lf 1666395641519816786)) (node (lf 936845490254913676) (lf 133603213631667) (lf 14564352199) (lf 1974497)) (node (lf 119309428007061) (lf 32439015923739) (lf 121510733389981) (lf 3342675)) (node (lf 1008894837687255184) (lf 14564270279) (lf 13282160193960348811304) (lf 3506559))) (node (node (node (lf 92919001391241) (lf 1917034) (lf 92919001391241) (lf 92919001391241)) (lf 12684992653) (lf 123709085573265) (lf 68727329415253)) (node (lf 14161436819) (lf 12685090997) (lf 66526963769369) (lf 3244303)) (node (lf 85231410240267290920763402) (lf 68723570810909) (lf 6376087631) (lf 3260771)) (node (lf 100616656707719) (lf 58829979607051) (lf 1630362445917470762) (lf 85772107743256))) (node (node (node (lf 95117487743115) (lf 136354072559706) (lf 95117487743115) (lf 95117487743115)) (lf 62125695688721) (lf 1522279351851835410) (lf 66528305946681)) (node (lf 30238650327059) (lf 100617327796375) (lf 51133398212635) (lf 3162411)) (node (lf 990895282853224588) (lf 4228309039) (lf 15101206689) (lf 3309933)) (node (lf 7046897705) (lf 1053962173263995018) (lf 68727060930637) (lf 113260167282716))) (node (node (node (lf 5301985291) (lf 138554169589866) (lf 5301985291) (lf 5301985291)) (lf 63225878454323) (lf 6241853525) (lf 1711436585662906428)) (node (lf 12282224791) (lf 101717107974297) (lf 53332555816989) (lf 3506491)) (node (lf 18144022437905) (lf 113812943986823) (lf 1612345298024710182) (lf 3252619)) (node (lf 58827831894059) (lf 15906611405) (lf 1974385) (lf 126454441230366)))) (node (node (node (node (lf 4765048839) (lf 113262180548666) (lf 4765048839) (lf 4765048839)) (lf 4094009387) (lf 53331750412305) (lf 134706483716307)) (node (lf 1543675923) (lf 1089971177462849682) (lf 14497235142) (lf 3195139)) (node (lf 7969822190145161576596) (lf 11584834533905444192282) (lf 139103322218653) (lf 3440987)) (node (lf 1482925) (lf 15638077641) (lf 132506789404873) (lf 95667175669776))) (node (node (node (lf 900812294652502150) (lf 2064508) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288719403) (lf 123709085524113) (lf 13724936101522781667380)) (node (lf 117108257235091) (lf 16443220149) (lf 16711885013) (lf 3490077)) (node (lf 51131384602653) (lf 103916399599773) (lf 53332555800657) (lf 3424615)) (node (lf 127005875364007) (lf 129206509478091) (lf 129207851638955) (lf 1245208))) (node (node (node (lf 112710479126669) (lf 131956428636256) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 133605361361107) (lf 1693419988130136120)) (node (lf 100615582834835) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3522863)) (node (lf 2214846491) (lf 178126521466952) (lf 194620672491619) (lf 3408241)) (node (lf 15637749927) (lf 7315497035) (lf 13429788193594314162220) (lf 128653330300956))) (node (node (node (lf 5301985311) (lf 138555109113976) (lf 5301985311) (lf 5301985311)) (lf 63225610002451) (lf 7852433429) (lf 16980549821)) (node (lf 48932092846103) (lf 136901614297241) (lf 53332555767837) (lf 3178821)) (node (lf 88521357631641) (lf 13893165191) (lf 127558852821190) (lf 3539321)) (node (lf 10994736874783114616842) (lf 1695823) (lf 1657386792527921200) (lf 138549069316126)))) (node (node (node (node (lf 11208417415) (lf 128655343566906) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 62128917192721) (lf 134156727894226)) (node (lf 3422773267) (lf 4094074931) (lf 14497136790) (lf 3326211)) (node (lf 32437673631771) (lf 12617998514) (lf 8265136760400524181660) (lf 3318163)) (node (lf 56628540153895) (lf 15638012041) (lf 132506789159081) (lf 113259361976336))) (node (node (node (lf 352267) (lf 128656685744206) (lf 352267) (lf 352267)) (lf 97318524510375) (lf 8855378520966094717072) (lf 139104664576181)) (node (lf 117108525703317) (lf 31339772698647) (lf 16711885001) (lf 3522847)) (node (lf 121506840682637) (lf 139100905906333) (lf 12986944728738600517712) (lf 3178857)) (node (lf 1035923583082487942) (lf 129206375243915) (lf 129758144315562) (lf 126454038577176))) (node (node (node (lf 2080514059) (lf 128658296356966) (lf 2080514059) (lf 2080514059)) (lf 132503030800529) (lf 14698569875) (lf 136905641107641)) (node (lf 10671562903) (lf 31339772813337) (lf 14765744338) (lf 3359031)) (node (lf 10738720918) (lf 14228750536) (lf 15705358563) (lf 3506545)) (node (lf 12416524425) (lf 7315628109) (lf 139104127639757) (lf 138548935098396))) (node (node (lf 97316510998665) (lf 11289920815357093109778) (lf 14295916693) (lf 1139544861982818492)) (node (lf 84122774184073) (lf 1116994424628740264) (lf 105181121517887267174711324) (lf 3342661)) (node (lf 123705863954577) (lf 1646665) (lf 1908841) (lf 3391869)) (node (lf 129204361732267) (lf 12322848423588720623686) (lf 132507057660081) (lf 138550143057966))))) (node (node (node (node (node (lf 1204363) (lf 123157516910646) (lf 1204363) (lf 1204363)) (lf 129204361715851) (lf 13893189830) (lf 1990771)) (node (lf 792721505079361672) (lf 133603213615283) (lf 14832803989) (lf 2072801)) (node (lf 119307280507017) (lf 33539064487979) (lf 139103053766869) (lf 3359055)) (node (lf 1008894837821505688) (lf 5436416009) (lf 66527500754985) (lf 3408255))) (node (node (node (lf 92918464454791) (lf 1785946) (lf 92918464454791) (lf 92918464454791)) (lf 12685025453) (lf 132505178595529) (lf 68727597867123)) (node (lf 14161191059) (lf 12685058227) (lf 66526426865689) (lf 3547567)) (node (lf 32437673615371) (lf 68723570860085) (lf 6510338139) (lf 3514795)) (node (lf 100617059377319) (lf 58829979639883) (lf 59930565173323) (lf 131951059927056))) (node (node (node (lf 13624500363) (lf 126458467762266) (lf 13624500363) (lf 13624500363)) (lf 1450033) (lf 63227623530515) (lf 1135043461982617780)) (node (lf 17044108140563) (lf 101717107957927) (lf 9150593986187708924056) (lf 3309861)) (node (lf 846764701413179532) (lf 4228341815) (lf 15101305041) (lf 3539307)) (node (lf 7046766631) (lf 1053962173398221003) (lf 62129722712109) (lf 86871887822876))) (node (node (node (lf 5301985297) (lf 131957099724906) (lf 5301985297) (lf 5301985297)) (lf 1466419) (lf 5973385299) (lf 68727329366077)) (node (lf 12282159251) (lf 66524279021593) (lf 53332555817045) (lf 3211577)) (node (lf 18144022470681) (lf 1468229558448218118) (lf 1612345848116297798) (lf 3277173)) (node (lf 32438747504683) (lf 14832771277) (lf 1080994218401956012) (lf 113260301500446)))) (node (node (node (node (lf 319495) (lf 136351656640566) (lf 319495) (lf 319495)) (lf 1053944578930204810) (lf 53331750412361) (lf 1666395641519816754)) (node (lf 936845490254913672) (lf 133602945163411) (lf 14564352151) (lf 138555110064352)) (node (lf 119309428072601) (lf 11584834534455804051498) (lf 139103053766813) (lf 3211609)) (node (lf 160532187676712) (lf 15638012103) (lf 13282196222757367775272) (lf 3539327))) (node (node (node (lf 110511187435657) (lf 1966192) (lf 110511187435657) (lf 110511187435657)) (lf 15906349229) (lf 132505178595473) (lf 68727597867093)) (node (lf 945853788350218387) (lf 12416622741) (lf 66526426767385) (lf 3277079)) (node (lf 85232590957988797898440714) (lf 68723570745373) (lf 6376087583) (lf 3309923)) (node (lf 127005875314855) (lf 12175328513094859710474) (lf 1630362445917274154) (lf 86871619387416))) (node (node (node (lf 112709673787531) (lf 138553095848026) (lf 112709673787531) (lf 112709673787531)) (lf 11215841098488869093392) (lf 14698586323) (lf 66527500640313)) (node (lf 30238650327047) (lf 828762948696850582) (lf 12765570287955625001034) (lf 3244331)) (node (lf 990895282651824268) (lf 4228309023) (lf 1013430876934635680) (lf 3342701)) (node (lf 11879653543) (lf 1679437) (lf 68727060930605) (lf 119857237147676))) (node (node (node (lf 3154370567) (lf 133057014022256) (lf 3154370567) (lf 3154370567)) (lf 63225475784723) (lf 7852466261) (lf 1711436585126035516)) (node (lf 12282159239) (lf 136901614297269) (lf 68725718605909) (lf 3522875)) (node (lf 53328528793625) (lf 15503794375) (lf 128108608643271) (lf 3375481)) (node (lf 58827026554891) (lf 14832738445) (lf 62129722695761) (lf 128653464518686)))) (node (node (node (node (lf 10134560903) (lf 119859250413626) (lf 10134560903) (lf 10134560903)) (lf 7315234859) (lf 62127843434513) (lf 134706483716275)) (node (lf 1812111379) (lf 1089973376486105234) (lf 118761350283414) (lf 3227907)) (node (lf 7969822186296669536392) (lf 103916399648939) (lf 139103053717661) (lf 3473755)) (node (lf 12081004712) (lf 14027399305) (lf 132506789404841) (lf 100065222246416))) (node (node (node (lf 1138699) (lf 119860592590926) (lf 1138699) (lf 1138699)) (lf 3288719399) (lf 132505178546321) (lf 136905641320661)) (node (lf 117108525670547) (lf 9002857885867424759956) (lf 14564368537) (lf 3359007)) (node (lf 85837127663781805736280084) (lf 139100906021037) (lf 53332555800609) (lf 3457383)) (node (lf 127005338427527) (lf 113813212455051) (lf 129758144512202) (lf 113259898847256))) (node (node (node (lf 918828891648401546) (lf 133055940280416) (lf 918828891648401546) (lf 918828891648401546)) (lf 132503030849705) (lf 120410819158163) (lf 1693419987324829752)) (node (lf 10268893331) (lf 101167352037526) (lf 121510733439179) (lf 3244337)) (node (lf 2214846487) (lf 1679561) (lf 194621209362531) (lf 3441009)) (node (lf 12416589993) (lf 6241787981) (lf 139104396091627) (lf 131951865233436))) (node (node (lf 9961593105863934033926) (lf 63225878437907) (lf 14564368595) (lf 16980484317)) (node (lf 48932092911641) (lf 136901614280857) (lf 68725987057741) (lf 3195205)) (node (lf 88521357631633) (lf 127007486173319) (lf 127558852821158) (lf 3187075)) (node (lf 10994736881380184383498) (lf 44535523139655) (lf 1657386792527724592) (lf 100067235512366)))) (node (node (node (node (lf 13355901063) (lf 131953878499386) (lf 13355901063) (lf 13355901063)) (lf 11879686315) (lf 123709085573325) (lf 134156727894194)) (node (lf 5570256915) (lf 4094107701) (lf 14094483606) (lf 3350935)) (node (lf 50029859676187) (lf 12617998506) (lf 9298167940976811344028) (lf 3375457)) (node (lf 30239724199943) (lf 8560262142083443769480) (lf 1080992019110232232) (lf 119856431841296))) (node (node (node (lf 614411) (lf 131955220676686) (lf 614411) (lf 614411)) (lf 96768768688294) (lf 8855446076609772716176) (lf 134706483601589)) (node (lf 954862087250813074) (lf 11437260579666835947558) (lf 14564270233) (lf 3178789)) (node (lf 121508719763613) (lf 1135011022429913260) (lf 12986944728738600517664) (lf 3342697)) (node (lf 1035927981128999046) (lf 129207314800843) (lf 129207784521898) (lf 128653061865496))) (node (node (node (lf 2080514055) (lf 131956831289446) (lf 2080514055) (lf 2080514055)) (lf 1080961229026328744) (lf 16309182611) (lf 16712016089)) (node (lf 10268893319) (lf 66524279136309) (lf 14765744330) (lf 3408183)) (node (lf 1310879) (lf 1630279) (lf 16242229475) (lf 3539313)) (node (lf 15637881001) (lf 14027432139) (lf 139104127639725) (lf 95668115193886))) (node (node (lf 114908697043081) (lf 102816619602099) (lf 14832836821) (lf 778303)) (node (lf 119307280507029) (lf 1116994424628740248) (lf 123709890978005) (lf 3162439)) (node (lf 88521223381137) (lf 5973286983) (lf 66528037642343) (lf 3416479)) (node (lf 102815948431499) (lf 114363102478534) (lf 16175145137) (lf 102266795671606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fe243bc45b0929 0x21ee3cd8879849a 0x21f6209852907f9 0xed443fc39306b9) (w 0x100a440c407080a 0xe2c20148838812 0x37c0044885880e 0x125424e845f110f)) (q (w 0xf0c1da835d06d2 0x159c1af84949113 0x22242db85510c2a 0x18ec338882d0f6a) (w 0x223603187a29117 0x1ada447c7850e65 0x12b43de46b78f0a 0x215425687c09123))) (q (q (w 0x108c201489390e2 0x218c4488850912b 0x225e3b987709123 0x17e43b887730ead) (w 0x226e2ad85749133 0x125244ec3950809 0x12fc1ae48819102 0x16dc1da8889113f)) (q (w 0x18ec33888810c2a 0x1dc43b987229103 0x15fc32848898a86 0x1ade35b871e9143) (w 0x228e35487830d01 0x1c7a452c7850edd 0x1e143c148a78f0a 0x22ae34088a98e3e)))) (q (q (q (w 0x223c3b748ad8a86 0x15fc4508567115f 0x1ba63c286e89163 0x63c37d871d0d8d) (w 0x228c3b748b386aa 0x1cda45bc655116b 0x22e62b687378d46 0x194a45ac8b51141)) (q (w 0x1b7245dc6a90ede 0xefc26c48a5914a 0x22fe2498406917b 0x21fa460c1d50b45) (w 0x231620288c387be 0xdd41ae83b70011 0xf7c20248c786d2 0x1e0c3c287529193))) (q (q (w 0x15fc34085f91197 0x233e214835c919b 0x1a9c35e48d18846 0x10141da88ce8d7b) (w 0x1db43a548cf880e 0x174e1aa85d30df2 0x8ea469c2050489 0x226445048d58342)) (q (w 0x235e14682d29133 0xefc26c86150b6d 0x101246cc6730ce2 0xa3418d48db8812) (w 0x1e363c6868091bb 0x238635d88df8d4a 0x238e2b6819905b1 0x239620e81730a85))))) (q (q (q (q (w 0x1c8c47288cf0f35 0x12b445087710d42 0x22042ba87b51056 0xed41ae8369113a) (w 0x18ec33886250b6e 0x1a0c4198685105e 0x20b446c88270a4e 0x1fe2391c6871052)) (q (w 0x23441ff48818692 0x91c1218878913b 0x233c3cd841d0bf2 0x1ccc3ab85690332) (w 0x1dc41af86a90d42 0x189445088b10ede 0x1a02399c57f0aa2 0x20043f28789069e))) (q (q (w 0x1cd407080dd0d42 0x12b444587b50932 0x20ac2bf87330942 0x149c391855b0c2a) (w 0x20bc41988d9104e 0x1a143418829105a 0x1f92391c63b0d0e 0x1272399c801069e)) (q (w 0x2314203475781be 0x21e60db85788ee3 0x211a445c2910011 0x3b40b148b186e6) (w 0xac61588646919f 0x236631883270cd5 0x2396125858b0be9 0x239e1c583930939)))) (q (q (q (w 0x7f4474c2530481 0x23b60c0882891d7 0x209c41485031069 0x230e23b88c291df) (w 0x164c478c1b50aed 0x20bc3fc88011056 0xce440945939066 0x1dfc39048f3906a)) (q (w 0xce418e48f58efa 0x23e6393872491ef 0x1b82384c7270e11 0x1adc2a046a18d42) (w 0x1b863c287108d6f 0x1dfc37548fb8e3e 0x23fe370877a91fb 0xffa480c42506b9))) (q (q (w 0x1404480490386e6 0x1e263c486809203 0x137a482c3c11049 0x227a483c50b0766) (w 0x1a8c369489f896e 0x242616d82c28da7 0x2094485c41f06b9 0x243e3c286dc921b)) (q (w 0x1b52488c34b0fc9 0x7ec12046d58d4e 0x24560da82d89227 0x1df248bc50b06b9) (w 0x1a9435d49198efe 0x1b9c3bc86c08d4b 0x1bd41aa46bb831e 0x63c34f86c89237)))))) (q (q (q (q (q (w 0xc6c16382448d3f 0x24761e084de8d93 0x126248fc2030011 0xd343fc492188ba) (w 0x249610285bc9247 0x16e2493c0ed02c1 0x6d412149298ab6 0x1c1e3c287069257)) (q (w 0x188a496c77f0e25 0xdcc202492f8ab6 0x24ce1b484049263 0x15e249ac60b0ad9) (w 0x30249bc1ab0b2e 0x24e615984870286 0x100a49dc3e10091 0x241ae83b7083e))) (q (q (w 0x24fe1e084d8927b 0x9124a0c1b50af1 0x15fc4174943836a 0x2516345868d1066) (w 0x251e3f283510ff1 0x24f6227845d1279 0x1fba4a4c57f0ad5 0x154c429494b8aa6)) (q (w 0x253e15480c0929b 0x18124a8c2030481 0x12622f1c4210bc6 0x255625b895388a6) (w 0x3544abc28b05a5 0x1a8e351875892b3 0x1f4442d84f11089 0xd641ad843e8eb3)))) (q (q (q (w 0x1d063c2874092b7 0xc4a3c2c3770809 0xbfa4aec32b03da 0x90a17fc3010326) (w 0x1dcc3b14301848e 0x257e02180868ec7 0x5724b0c3750809 0x259606e896382ea)) (q (w 0x1dea4b3c3750045 0x77c1cf49698e82 0x25b63b7865692d7 0x25be07580e50011) (w 0x25c615282ad0639 0x1a424b9c1f90481 0x435f89758eee 0x7a40f78977831e))) (q (q (w 0x25e6256865483d3 0x1d824bdc6270fe5 0x6642b647618efe 0x25ee4bd87f492fb) (w 0x1a4634986910001 0x1012349c9190ea9 0x189c3084755803e 0xb0c452865692ff)) (q (w 0x260e10f820e9303 0xd724c2c3b3080d 0x1a9c3774987884e 0x1bbe17189788d4f) (w 0x58a4bcc0e502c5 0x6842b6498981c6 0x2636374877a9317 0x101a4c7c3c3080d))))) (q (q (q (q (w 0x175c2dc4991877e 0x264e0f282448baf 0x58a4cac2050481 0x141c48b49978156) (w 0x245e22e84e28a0f 0x1d124ccc0630f41 0x89c12047458eb6 0x9024cdc2210eb7)) (q (w 0x267e0df899d839e 0x1d0a4d0c1ed0b5d 0x109c20247438efe 0x269612a82429347) (w 0xc3a4d3c5530b61 0x1ddc38549a98d4e 0x1ddc381470b8dea 0x240627f89008e07))) (q (q (w 0x19ba4d5c1990585 0xb8c41949ad8b86 0x26c600e8162935f 0x12641b484b306b9) (w 0x2422e89b3893e 0x14bc41383c10766 0xf0441349b58fca 0x39c3f280090a5e)) (q (w 0x233c3f249b781da 0x20944ddc5311373 0x1f944db8162937b 0x26fe294852b104a) (w 0x12e44e0c3690939 0x26dc46789b49387 0x26d64df8829137a 0x127424f84771189)))) (q (q (q (w 0x23164da801d0042 0x14c44dbc1630fc9 0x26f44628824937b 0x101c462c9b5003a) (w 0x19c3cd49b58042 0x20a40b0817d137f 0x209429885290fca 0x740d987f9136a)) (q (w 0x271622d84e2936b 0x1cd24e3c5c30bed 0xdcc20347358ee6 0x2094212890c8ee7) (w 0x113c4e4c403121b 0xda41ae49cb904a 0x24fc2808401139b 0x273e280835c927f))) (q (q (w 0x13624e8c4ff09b1 0x39c4d984d98a02 0x24fe4e8893f0012 0x272c49f89d11219) (w 0x14ac2978829104e 0x26ec41288cf0fca 0x1f2a462c8c5136a 0x15340af493f8656)) (q (w 0x26ee29787e5136b 0xfd448689d1104e 0x74010849e9397 0x274e23f835c93a3) (w 0x149c4eac4e3104d 0x272e20189cb1052 0x272c412852d13a9 0x27564e188249397))))))) (q (q (q (q (q (q (w 0x124c4ebc54d02c1 0x20943f28403080e 0x113c413852d0a5e 0x272441249d99396) (w 0x15240af49c993b2 0x14c43f284df13b3 0x27264e4852d104e 0x58a4edc6871069)) (q (w 0x20943f284070926 0x272441485290a56 0x25bc0b149c99396 0x272412080471397) (w 0xd7427f84dc93bb 0x209c49e83b313bf 0x1f94295852f1052 0x7040df81cf13ba))) (q (q (w 0x2724462837306d2 0x267c0e0493d8042 0x267c1b789de933f 0x124c4b780470776) (w 0x1f94414882702c6 0x209429885290a5a 0x844e488c5127a 0x12cc1d9835c927b)) (q (w 0x14ac2988829104a 0x127c24a80e50fca 0x209c49e89c908ba 0x244e587e50a5e) (w 0x2094486840493bb 0x14ac298882913bf 0x239c20249e1927a 0x20a425c849693c7)))) (q (q (q (w 0x20941e4852908ba 0x27843f2896f13c6 0x244ee835706b2 0x22ea24bc93d1392) (w 0xb0c41a86dd0c4e 0x166441982e30d0e 0x19fc4cf85750afa 0x1ed406288010332)) (q (w 0x1584418816301ba 0x27843f2849508b6 0x24f4462804706b2 0xf1429488290972) (w 0x125c4e4852d104e 0x209c29388289177 0x209420283c1084a 0x125c49e89c91176))) (q (q (w 0x14a448288269177 0x65413249058a4e 0x75434585a293bb 0x125422885610aea) (w 0x243421584b3133e 0x23141fa84050786 0x20a445d8047127a 0x23164e48497120a)) (q (w 0xd7422784b30929 0x24f429688270776 0x125c48288291176 0x231441244979392) (w 0x12cc24e4497892e 0x230e461849c9177 0x7449e89c913a2 0x231649e8405092e))))) (q (q (q (q (w 0x14c43f289b1092d 0x209224bc8c5104a 0x9143fc48c580ce 0xd724cfc067127b) (w 0x20024e4c4b30972 0x278616d82e305ae 0x244f1c375093d 0x12741cd896693cb)) (q (w 0x1174463835d0012 0x231e1d983c1089e 0x259e414852b136d 0xecc24b88c71366) (w 0x26da463c9bd104a 0x231e46388270a5e 0xc0a4dec26705b1 0x7b440949e78322))) (q (q (w 0x27ae2de882c93d3 0x27524f6c47906b9 0x273a4eac7e50a62 0x1a2c41949cf89fe) (w 0x5724f8c62713df 0x14041ae89d50a92 0x100c41249d589fe 0x137c4ea882693e7)) (q (w 0x27ca4eac8c7104e 0x231e46389d50a5a 0x17e24eac31d1025 0x64413043018602) (w 0x275c463426184c6 0x107c22789b284c7 0x14c44138825121a 0x231c13187e50a5e)))) (q (q (q (w 0x241445f426392ce 0x209429587e512de 0x138c13188290a52 0x14ac3f2896f120a) (w 0x1002463c2631052 0x10941b4849509ae 0x14044e484ff06ba 0x154c4164905918e)) (q (w 0x2764463490d9056 0x241441285310fca 0x1e6a4b3c4dd120b 0x1f940af817d133e) (w 0xf0402388250a62 0x2414463849709be 0x1f9429889de920b 0x124c227890512de))) (q (q (w 0x14c613188c712ce 0xb0c463c90f0ea5 0x170c4a281a10bea 0x20b441587f910f6) (w 0xf0c1b982e3048a 0x20cc4178835008e 0x1a343438403080a 0x19fc2a7817d0d16)) (q (w 0x20a441280c5092e 0x2004296896f0a4e 0x1f9406e87b501da 0x20a44ec82630a5e) (w 0x209c29787e50a4e 0xedc20044978a62 0x209424b84911392 0x14b44b785271052)))))) (q (q (q (q (q (w 0x14c4413852f0fca 0x149c41489bb04c6 0x912131c531104e 0x1d142d74497840e) (w 0x2416212890a8a63 0xb4c485c1d10379 0x19ba4b3c2d9121f 0x1bd2354c6a90ef6)) (q (w 0x1bd61aa800112ea 0x25d6134827112ed 0x19ec4cfc2b50c8d 0x275e14682d89377) (w 0x57a4ecc28d0645 0xd6c290417d82fa 0x10742a1451f8a3e 0x1d76393875c8a43))) (q (q (w 0x137a4efc45b0931 0x142e28589f38772 0x18723abc89f0ead 0x115426e89f5890a) (w 0x27e61df83fe93ef 0x12624fdc50509b9 0x1e5a4fec49f071a 0x1fde3fb89ff80c6)) (q (w 0x28061f383ef0115 0x39c501c0ef0011 0x138c1f084dc940b 0x28261468622940f) (w 0x1ae2505c28105a5 0x189c45b46b98efe 0x283e455853e941b 0x133c508c92d0f0d)))) (q (q (q (w 0x149c2758a138d02 0xe8c1d486f4942b 0xe541c585788753 0xaac30c8642942f) (w 0x16c418686129433 0x133c35487109437 0x1c462e185aa8d53 0x287600d83910069)) (q (w 0x287e095834b02b5 0x287c35cc6b90e25 0xd72389c12b09a6 0x134a261c4c50986) (w 0x65a262c3a7023e 0x6dc0d5800903f6 0xd2c08e815a9443 0x12b444486569447))) (q (q (w 0x5dc0af48898afe 0xd7422783c8944b 0x28a61b9849e944f 0x912515c4eb09a5) (w 0x1a1c1a2499d933a 0x28be3c38680945b 0x1c62518c3a10805 0x17742db48df91be)) (q (w 0x1d743924a33876a 0x1d76146861e8e4b 0x28d62c0841b0be5 0x12251bc4130be5) (w 0x8244ec4a398096 0x28f620785429477 0x6f251fc4ad0a7d 0x238450f4a41839e))))) (q (q (q (q (w 0x290e2758a0e91c3 0x1a043be877f0f0d 0xd523c3c6690efb 0x1dec33546fd8dfa) (w 0x1b7645386dc948b 0x14f23c5c78b0d01 0x222a3c1c783114e 0x1c10548a78412)) (q (w 0x1a9c3c74a478526 0x22524c681062a 0x5940af4a4b8786 0x1b9637986e4949b) (w 0x293e34082c10f1e 0x294624a801f0931 0x294e1af840907fd 0xb1252ac32b0621))) (q (q (w 0xdec24a4a578dca 0x128424a4a5994a2 0x740de4a5b86be 0x297e16882d314bb) (w 0xb44169819314b9 0xa86150863494bb 0x159a31ac8cb0d01 0x75c16b48cb8afe)) (q (w 0x298e1d085be94c3 0x187a532c1af0aed 0xd52533c6390506 0xddc2bd46f98df2) (w 0x15d4460857a94d3 0x1bac3bf8a2e9183 0xc723bfc3130dd7 0xf0c2014a6b856a)))) (q (q (q (w 0x29be2048a3094db 0xb4a538c3a10b79 0xee426c465d8cba 0x29ce0ea859e89b3) (w 0x131a53ac12b09a5 0x3842634a7781ba 0xd5253cc495093e 0x14bc34046fb8df6)) (q (w 0x29f62a8861c94f7 0x187431182ab0c8d 0x2a0610d85d294ff 0x159c2b681c70b21) (w 0x1e0e3c186808b23 0x1c62385c70b06a9 0x2f424547198e4e 0x2a162598a589507))) (q (q (w 0x16e42db80470791 0x2a2606d8160950f 0x1502375c6eb0621 0x22a62758a7b1152) (w 0x28463408a1109a1 0x2253dc4ff1179 0xdcc24a4a8b8152 0x2a3e5458498951b)) (q (w 0x26ea4a7c0a5129d 0x35c4aa49bb890a 0x287e2978a1e92ab 0x1cca515c5271455) (w 0x149c5214a9182be 0x22a629588a89487 0x234dc69b0001 0x1a54000469d8d3a)))))))) (q (q (q (q (q (q (q (w 0x1a5e34b80008d2b 0x63a000c6990001 0x1b040c746998d7e 0x1b06361818e8d7f) (w 0x63a361c6c5031d 0x1bdc1aa418f8d8e 0x1a063c7868086ab 0x1ac235ac7270d69)) (q (w 0x1ddc39546b18de6 0x1b1e3bb86fe8d8b 0x1b32355c7770d55 0x1de434a46cd8eee) (w 0x1afe3bc86be8d2b 0x1a5a1aac77906a9 0x1db436046978eda 0x1bce3b686f88d83))) (q (q (w 0x237bc7510e59 0x1d4436140018ea2 0x1a6e38e869a8d87 0x1b2a37cc71d0df5) (w 0x1bc434e46cb8de2 0x1bc623d8a188d3b 0x1c4a1a4c34912b9 0xfbc49d46fb8a5e)) (q (w 0x1c4e0908a548dff 0x1f7c3ca80650ff5 0x1c9e1c188b28e3b 0x1cae2c285871165) (w 0xc8c18e82210419 0x18d42fb472d800e 0x1db618585ae8ea3 0x27d23bbc69b0db5)))) (q (q (q (w 0x11ec311477988f2 0x23fc269478f8c3e 0xcac27881210cde 0x1f7e2208a7c8f2b) (w 0x1c323fdc0eb02c1 0x1104310495d8d3a 0x2866123808c93eb 0x13723a8c5c30ea1)) (q (w 0x117c24f4a558882 0x1e34352815a94fb 0x2a5622483a89527 0x1aa62e183a70d51) (w 0x19b4389860909a1 0x1826304866c952f 0x16fc54cc2250bd5 0x1d3254ec5b71537))) (q (q (w 0x174610e85d10df2 0x1d362e785cd1165 0x17ca31ac6350be5 0xefc54e4a9f8b86) (w 0x2a8e22084989543 0x2a5e2788121152d 0x2a9608f84f109a1 0x133a385c70b0899)) (q (w 0xe9c5094aa7874e 0xd9e00883669427 0x16323c1c4130f05 0x37424c458d839a) (w 0x145c28c835c9553 0x2ab622084ce9557 0x2abe31d84511505 0x194a3a7c69f0e9d))))) (q (q (q (q (w 0x162e2c585f90392 0x1252558c5c30cd1 0x21f4267835f0882 0x125405584629567) (w 0x16542ba4ab5893a 0xdbc2ba4ab786de 0x2ade2ad8ab69573 0xff255dc0dd0939)) (q (w 0x156c53f436786ce 0x2afe2ad85b6957b 0x195a560c36f0939 0x114430e42a18542) (w 0xa84328463b8c76 0x2b0e070849c8543 0x187a562c36f0af1 0x1a72563c2830c7a))) (q (q (w 0xf4c1fe4ac980d6 0x3434e4acb87ae 0x2b3e1f183ca959b 0x1952568c3c509bd) (w 0x13f22c6c6510b1a 0x16da27ec6f30e36 0xec238dc5d90772 0x222569c3fd007e)) (q (w 0x117400443e587ca 0x17e41ee8a8095ab 0x127256bc57f0be6 0xf4c2d54ad986be) (w 0x1a7c39f43d387ba 0x2b761b7849495b7 0x23d633688f50a7d 0x45a558c6271561)))) (q (q (q (w 0xe3c2bb4adf929e 0xac452e4ae18af6 0xf845434a5d8c8e 0x1272571c55b157e) (w 0xa9c14a4ae586f2 0x2ba61918ae7863e 0x56a575c3710939 0x99c16046b78d6e)) (q (w 0x18f4143861e95db 0x2bc6104831e95df 0x2bce06f80d70011 0x27ca57ac0b1015d) (w 0x1df433645018a02 0x2ab61d08aac93e7 0x103457bc5cd0be5 0xd641b78ab495f3))) (q (q (w 0x2bf6146831c95f7 0x184257fc0c51545 0x137a580c2670882 0xa341684b038742) (w 0x2c1e19b8196960b 0x2c26286850906b9 0x16dc2df83ed1531 0x1b0436781f49533)) (q (w 0x2c2e0758ae483eb 0x1502586c0eb0939 0x840dd4b0f9156 0xa5a588c5770aea) (w 0x2c4e16c82d7054a 0xd7258ac5d90b6d 0x15d225ec4bd096a 0x166455c4b178b32)))))) (q (q (q (q (q (w 0x2c660778ae49573 0x21fe23f83e710fd 0x2c6e34c86cd03e5 0x2c763c487630c19) (w 0xb6258fc57d0ae9 0x2c8e0738b218516 0x46215ac2b50c89 0x110c54a4b25805a)) (q (w 0x2c9e0b28088952b 0x2ca629f88fb09a5 0x188a32ec65d0c3d 0x1b845594b2b88c2) (w 0x32c0ad4ab38e0e 0x2cbe1f3835c965b 0x188254fc413153d 0x297a598c639050e))) (q (q (w 0x156c55c4a5f851a 0x2a5e1958a969667 0x100a54cca9909bd 0x76c2cf4b35877e) (w 0x2ce61b98574966f 0xd7245ec4771179 0x25540044b3b876a 0x2cfe1d08406967b)) (q (w 0xebe48d8703075d 0x1a72381c56f080d 0xefc54c4b4184ea 0x2d0e58484de9533) (w 0xffa45ec47f1179 0x1bc433e4b4586d6 0x2c561da8b14968f 0x19b205ac0b5015d)))) (q (q (q (w 0x1c041b24b498c4e 0x2d2e2b48355002a 0x1c025a6ca310b55 0xd6428e4b4f86aa) (w 0x161c0ce856896a3 0x2d4e2478660833b 0x2d5637c87690c65 0x287a5abc3e113a5)) (q (w 0x11bc5aa4b598d7a 0x39c24c4b558546 0x18dc30e4b5b88be 0x19a25afc45116bb) (w 0x22525aac66f16aa 0xed41ff4b61876a 0x261e210898696c7 0x18125b2c45f0931))) (q (q (w 0xa441914b678b82 0x2dae217840496d3 0x9e24f6c3e113d9 0x1be43b442798db2) (w 0x1da61c285668db3 0x16c25b6c35f11b5 0x6e45344b6f83e2 0x2dce23084dc96e3)) (q (w 0x263a5bac47708c5 0x2ac5464b7786e6 0x2b5a5bcc373093a 0xe644604b7b8952) (w 0xdac58b4b7d8aea 0x148439285f886d7 0x227c55d4725883a 0x2c5e2bf85f89577))))) (q (q (q (q (w 0x5725bfc88b0639 0x241420240e381c6 0x2e0e1b484949703 0x22625c2c4fb11e9) (w 0x76c2d148998afe 0x18bc3a64b878732 0x4842684b898c62 0x2e362ad88c09717)) (q (w 0x19c432381950bd5 0x2e3e05580088ce3 0x3ac0b14b91803a 0x2e561ba849c9727) (w 0x12725cbc203063d 0x3743d84b998976 0x2e6e10283228f63 0x1ec640784ad0f61))) (q (q (w 0x1dc25cec32b0cdd 0x278c1ba849d08ee 0xc8a5d0c0eb173f 0x1d44014ba38412) (w 0x2e9621784029007 0x2e9e19a8331032d 0x2ea609181270d39 0x1a6a5d5c5b50489)) (q (w 0xd725d6c1250252 0xc8a5d7c5130a22 0x2ece18f8bb1854e 0x18725dac551163d) (w 0x9025dbc48108ee 0x17f41204bb984b2 0x2ef62ad8bb69777 0x58a5dfc6270ca1)))) (q (q (q (w 0x6fc12240d381a6 0x2f0e1038bc1933a 0x9125e2c0210489 0x15da4c1c2431306) (w 0x5e40af4bc78356 0x2f2e1ef83cc9793 0x2f3629f88fb099d 0x16fc2dc83e30791)) (q (w 0x1b6636c82a0979f 0x28725e8c2910639 0x2876044808d03b2 0x22be32b88af0ad5) (w 0x2a6a5e9c1d5037d 0x187a54dcabf0ab6 0x1c4231cc2870c72 0x6ac11f47df8fbe))) (q (q (w 0x52c116805697ab 0x6641224bd78292 0x2f6e1ba840097b3 0xcac1a4898d1359) (w 0x2f7639a85688693 0x19825efc48d0ee1 0xe841ff4be18c4a 0x2f961e0800897c7)) (q (w 0x2f9e24a8b910939 0x15ec2be81991301 0x11fc26e49818aea 0x2fae300824097d3) (w 0xd125f4cbe906b9 0x11e45974bed854e 0x100c1c584e309be 0x2fbe1e08b2f880e))))))) (q (q (q (q (q (q (w 0x188c30e82ab0525 0x101c5e5840497e3 0x230e46184049797 0x5725f9c5cb0cd5) (w 0xe341bd4bf581ca 0x11745fbc49f0932 0x2fee22d862297f3 0x116c30e82ab0c45)) (q (w 0x2ff4149862297fb 0x80c5744bfd88b6 0x1a4e34989ac97ff 0x1264503838d17d1) (w 0x281c5f44c01893e 0x300e0da82d697d3 0x100c1b980471781 0x7540dd4c05880a))) (q (q (w 0x22603c5750af6 0x11dc24e4c098ff6 0x1492605c37513c6 0xfb42f5452587da) (w 0x303e1b9857a981b 0x301a608c36f06b9 0xa5c1694c1386e6 0x2c4c0de819303a2)) (q (w 0xe842e085bc982b 0x2d3e5a78364982f 0x184260cc3e7087d 0x1b5411d46118ec2) (w 0x307613982be9837 0xdcc3b988c31451 0x2f7e23b8bde9187 0x127260fc13d0091)))) (q (q (q (w 0xad2610c399071e 0x167c33042b58cf6 0x89411880488cf7 0x309611785ea9847) (w 0x2fa256cc4a115b1 0x2fa624f849906de 0x271a613c01f0af5 0x3a454546938d26)) (q (w 0x2142074c2d705a2 0xdb44d14c298342 0x36e06d81629347 0xd1c1348327061d) (w 0x26f60cc89bc9857 0x16fa616c42d0805 0x1e4a617c5b907c6 0x1e72618c06700ea))) (q (q (w 0x30c661887e700c6 0x1faa491c9231001 0x30a44034c3380ea 0x1f940b8879a9853) (w 0x13ec29f4c359052 0x176e2ed85b8986f 0x30bc2dc8c25063d 0xe4c1ca8660984b)) (q (w 0x26a64d486809873 0x209461dc0750fc9 0x7cc34d86d0987b 0x31063628558987f) (w 0x1b24621c1f9032d 0x204c4a382ed05e2 0xac2364c7331222 0x1b22158c61f0f1e))))) (q (q (q (q (w 0x204c62181970eb6 0x251c39982ed05e2 0x310c12246c99222 0x36606c81629223) (w 0x1fe2622c68d1051 0x266c18f4c478366 0xa9415689d49893 0x312e05684e293ab)) (q (w 0x1b24548810102c5 0x204a080c6c901b6 0x156c2bd46c99102 0x31362ad85769103) (w 0x8fa627c2ad0635 0xc7a628c1d703a2 0x223c2b44c53866e 0x90c0eb8c42911f))) (q (q (w 0xac0894c55848a 0x9140fe89828057 0x31662ef85b898af 0x313a624c1f91891) (w 0x107441f4c4f854a 0x13b43ee4c5b882a 0x6cc12147dd89d6 0x1f6c25687ac98bb)) (q (w 0x213425687b898bf 0x318e20e888898c3 0x318a632c0671029 0xd1c4004c6382e6) (w 0x1f22633c813068f 0x155a634c81909da 0xff2635c69f0e62 0x117c5fb4c6d874e)))) (q (q (q (w 0x138c50383ca98df 0x31c64bc80088797 0xd72639c1b305b1 0x13ec4274c7588a6) (w 0x20223eec7dd0f9e 0x6a41214c778aa6 0x2f3e1028bce98f3 0x20a263dc6231061)) (q (w 0x744694c7d8d0e 0x27d631289f498ff 0x148a640c6211061 0x1d62641c35706b2) (w 0x170c3f747598fba 0x126452880f0990b 0x32260db8242990f 0x322e218843506b9))) (q (q (w 0x65a646c01d0485 0x94c0cb4c8f844a 0xc6a649c2571923 0x7f42ed475b8eb6) (w 0xa7c1eb8726992b 0x19a42f982190392 0x16da10cc5f50cd6 0x1502393c5b9008e)) (q (w 0x15fc2fa4c978826 0x96c12e81969933 0x327601781129937 0x134a64fc3a70fd1) (w 0x10dc1ae4ca1874e 0x2ad4002837a886f 0x170c31a4ca388c6 0x32960f685ac8c6b)))))) (q (q (q (q (q (w 0x226a653c4eb0fd1 0x15da654c399071a 0x168c5884cab8b36 0x32be0c881fd195b) (w 0x6ac2bb81db0485 0x32ce1e280089963 0xa4a65ac2b105a5 0x16541ae4cb785ae)) (q (w 0x6541a14cb98bb2 0x22e43c543418682 0xe542d143438aa6 0x32ee25687ae9173) (w 0x167e1ca8beb0b3d 0x188a5f5c3a710d9 0x2a414b4cbd8aba 0x26e265fc2d705a2))) (q (q (w 0xca1a3c3470696 0x81c120434b872e 0x76c0ea82429983 0xd5c1e688849987) (w 0x2cb60b38b2c998b 0x2a2a663c1ab032d 0x332618e831f0406 0x332e27284dd0eb1)) (q (w 0x46a666c04500b1 0x1a434e4ccf8176 0x121415a4cd18dfa 0x29d62978a74856b) (w 0x1312639c0ef18e5 0x12dc55744c58a5a 0x2a962978aa4955f 0x2aba602c0031809)))) (q (q (q (w 0x14a464b4aaf8a2e 0x2ffe0038bfe992f 0x284a3c1c5290f05 0x8942f34a138a5a) (w 0x1a5c3568076844b 0x1e3c323861e99a7 0x33560d98b128c8f 0x15a266bc4e509b9)) (q (w 0xefc5974cd98aa6 0x842b88bd299b7 0x210c20a87aa97a7 0x1e561d3879499bb) (w 0x127215bc341056d 0x19fc5c2434186f6 0x20d42e185ac970b 0x15dc57085a299bf))) (q (q (w 0x1afc37382e899c3 0x21942bf887485d3 0x1b9e30d855e8d7f 0x16e42db80470415) (w 0x163e56d858e99c7 0x3a607481b30011 0x2256dc4ed1651 0x105c41c4b299312)) (q (w 0xcac5a44ce58f42 0x16e461785ea99cf 0xe841d389ea99d3 0x33b6341883499d7) (w 0x16c2677c3a709a9 0x19fc56d4cf1874e 0x2b6e34288348cff 0x23a2679c4eb1069))))) (q (q (q (q (w 0xf8c2f448e983f2 0xe761ce803499eb 0x1c72173c2e71165 0x384169471d9862) (w 0xac614682b099ef 0x2c1432381af0ab9 0x144c4e44cf9851a 0x33f613f819699f7)) (q (w 0x203a67fc47b0c89 0x15fc3294d018c4e 0x312e625831c9a07 0x1a72682c45b0c39) (w 0xf142714d078192 0x342e60685bc9a13 0x343667e81a70489 0xc8c18f833519f9))) (q (q (w 0xcc413f83189a1f 0x29c65388a2a9a23 0xa34582801d05a5 0x6b467e82d29a27) (w 0xe344e94d15803a 0x15e24e9c499093e 0x191268bc55d06f2 0x2c1a322c28d04fe)) (q (w 0xcdc6864b078666 0x33a411585b89a1b 0x346e0d382429a33 0xb4268ec0e705a5) (w 0x110466b4d1f836a 0x348e02384029a43 0x19b2692c77d1691 0x1dec4fac4d113ea)))) (q (q (q (w 0x349e3c688a30e32 0x65a694c2730581 0x65a627cc4f18a2 0xc72695c2ef05e6) (w 0x29ac3ae4d2d8666 0x34be02389c494d7 0xb42499c93306b9 0x4743e74d318502)) (q (w 0x319663287989a67 0x34d641c83a71089 0x34ca69bc43306b9 0x6fc1214d338256) (w 0x34ee06284989a73 0x20643d984ad141d 0xd1c60e4d3d84c6 0x48409587c6983b))) (q (q (w 0x350608f87c89a7f 0x1ef60d080cb0f79 0x1e82262c92d0989 0x14f23d0c16d02de) (w 0x18c3f14d43895a 0x18c3f44d458f32 0x306e60d86809a8f 0x30026a3cd470f3d)) (q (w 0xe6443b4c0188b6 0xe4c43b4d49871e 0xd1c3c54d4b8716 0x2cb608e8b2c9a9b) (w 0xc8a375c3470dd5 0x138c10485bf0dce 0x353e102899c8dcf 0x1d7262cc20118b1))))))))) (q (q (q (q (q (q (q (q (w 0x20e232dc2b10cb6 0x17ec68c4d519866 0xfc42f545fb8b72 0xbdc17780f087e3) (w 0x146a17bc0070006 0x354e0a5814700aa 0x97a43dc87b105d 0x170c6524d5583ae)) (q (w 0x2240ec825e9aaf 0xa34310425f811a 0x356e05484989ab3 0x6544f34d5d815a) (w 0x105e20b875093cf 0x1be26afc4e50299 0x106457b46f989e6 0x8461088ce895ef))) (q (q (w 0x358627b84f30df9 0x28f26b1c3c50b7d 0x13dc37c4a3d8952 0x359639785568df3) (w 0x2f1a534c1b714d1 0xa1418e4d678b2e 0x4e00981a49ad3 0x33820d2c19911a5)) (q (w 0x1a7a6b5c5771986 0x1d6a6b6c2e105be 0xe8453a475b8406 0x35c602581469adf) (w 0x234a6b9c6670be9 0x13b45874d75836a 0x35e63a285ac9aef 0x137a6bdc4eb0a81)))) (q (q (q (w 0x12a45a74d7d877e 0xf143734d7f8946 0x36060db89828dcf 0x313a6c1c3c11721) (w 0x1a426c2c9e70406 0x6ac6554d87824e 0x170c6bc8d4c9957 0x17641da85bc9b13)) (q (w 0xc0108bca9b17 0x2c3a6c6c2451782 0x16a42694d8f882a 0x24b44fa45a98cde) (w 0x6ac12149f59232 0x35ee20e8d7a9b23 0x1bd26c9c0cf0d21 0x11d404a800d0706))) (q (q (w 0x150433683db0072 0x4e409b815b0a7e 0x1ad435288f90ef6 0x13ec18886ed0dd2) (w 0x14ac1a3832b023a 0x4ac27586b68073 0x2e2a04ac52b068e 0x3064201413789da)) (q (w 0xd1c6bb4139910a 0xb840cd82be87b7 0x1ad60ac82c488eb 0x1a64374c1231b0d) (w 0x1ad4194819f0336 0x1b94524830f1856 0x67e1a386810d4e 0x15a2376c0cd1b25))))) (q (q (q (q (w 0x12a429e4c198ab2 0xd1c0f689a89aef 0x1a6436285549353 0x1bc034869a9b0f) (w 0x2a226cac18f1b27 0xe9c53a4d9782ca 0xd5438784b09b33 0x87c11585bc86ab)) (q (w 0x10de21984368963 0xff2387c1ed061d 0x1bf41d88361081e 0x139450743b18e0a) (w 0x29960ef8a649b37 0xb423a7c74f0ba9 0x228a6cec2a7055a 0xa3c5954d9f868e))) (q (q (w 0x26861d389a09657 0xcfa6d0c1a7197d 0x290c4134da38176 0x1ddc13e4da5906a) (w 0x21d4275884c84fb 0x369e03288248eef 0x9444b94da98fca 0xc8c110834492e7)) (q (w 0x31240cb4dab863a 0x1a5c359812e9893 0x36b612187f8825f 0x36be1238199046e) (w 0x19b204ec09d04f9 0x17842de427d89d6 0x36c612882408bc3 0x17821a2c27f0689)))) (q (q (q (w 0x30f43fc4db38402 0x36de03187a69b6b 0x1e9a6dcc0630f55 0x1e7662d879d0826) (w 0x191262dc59b0af1 0x75c1214dbb890a 0x27ce27589f29b7b 0x1ed2401c8030fc1)) (q (w 0x23143cd49af935e 0x210c03a87f4918b 0x370612a8d1a9b7f 0x1f946e1c0630f35) (w 0x2cee59d85b69b8b 0x119c1e8806f19a1 0xe0c26884d30892 0x28bc5878a0f125a))) (q (q (w 0x1c7a668c11f09da 0x33443ea488f911e 0x1d43f8486990d2 0x11c2d98ace9b8f) (w 0x37261e285bc959f 0x372e3d584eb0f3d 0x22a2653cca70fe9 0x13d437e4dcd882a)) (q (w 0x18c3cf44f589f2 0x205403a87e289f3 0x374613386ea9b9f 0x1bd265fc1af197d) (w 0xf642e84dd3824a 0x2222e8c6690cda 0xf442694dd580aa 0x13a45178b0f125a)))))) (q (q (q (q (q (w 0x37660ff8d0e9baf 0x5326edc1ff063d 0x33f46964ddd80a6 0xaac0cb4ddf832e) (w 0x378e01780889bc3 0x37726f2c0550291 0x368c0a44ddd867a 0x2f40a44da3829a)) (q (w 0x30626f4c5091bcf 0xbc45924c198d8a 0xbb41418cf6964b 0x37b6145831c9bd7) (w 0x1baa6f7c04b0111 0x1acc0964df184e6 0x293a096c09f0d2e 0x103c6bb46b3818a))) (q (q (w 0x134c54a84d09aef 0x37ce2758864952b 0x37d641e85c3107d 0x21226fbc4e70df9) (w 0x5226fcc86d09d6 0x226fdc33f045a 0x2c7c51b4dfd8096 0x23cc3e54b1f86be)) (q (w 0x37fe3138b1c91e7 0x2cee1ae85dd1675 0x1382175c6bb05d5 0x375c37e44e189ca) (w 0x1bc0ab81590d3a 0x5ac3e5415780d2 0x380627687ca8d77 0xeb609483ad09a9)))) (q (q (q (w 0x65a701c3910231 0x68466c4e05843e 0x382603a87ee9c0f 0x21744338d0310d5) (w 0x207c68188209c17 0x6ec6704e0d9036 0x38456f8cf69c1f 0x38460b58a2295bf)) (q (w 0x1ed26dbcdb70fe1 0xcec0cb4e1382de 0x1edc25688409c2b 0x386625688209c2f) (w 0x21d63e284ad10e9 0x33723d9ce190f65 0x33762a1853f09d6 0x150470b84131125))) (q (q (w 0x1eba70bc5330a7e 0x1e420b9c17102e6 0x5ce0b9879302de 0x19ba3c8cdf51085) (w 0x20926fac8431bea 0x121c05f4e1980ea 0x1b6270dc147029a 0x845fb447188e2)) (q (w 0x29fa36cc2d7093e 0x104c4564e1d976e 0x208c095884e9c3f 0x1ecc7088c5e9c43) (w 0x38465be849c98bf 0x18c3cf812b0f31 0xdcc708479f82b6 0x2bec6c189029c23))))) (q (q (q (q (w 0x2df446088b9151a 0x230667083731672 0x281265fc193197d 0xdcc24e4d8396ee) (w 0x389610485be9c47 0x15fc4b6c8a312d9 0x31a663488169c4f 0x1dbc20c841b08e1)) (q (w 0x228c4568a0f116a 0x35450544718afe 0x45423e894e9417 0x253e0708cf70932) (w 0x15fc20e824d0bf1 0x38ae2e18c989c53 0x38b642080650f51 0x1f3a126c24d0e49))) (q (q (w 0x269a392ca23143e 0x170c3c349a783da 0x6bc0ed85769c5f 0x1024202879c9c63) (w 0x38d669e88209c67 0x21c04683970069 0xe760f0839c872f 0x21ea118c23107e1)) (q (w 0xcc46b443f18466 0x244e128891290f7 0xc4a188c3470621 0xd1c18a4313868e) (w 0xc3e1a3830e862b 0x31b2389c3470e25 0x149c09b4c6d8a5a 0xeb629783ac826f)))) (q (q (q (w 0x29aa297c0a90639 0xd3c5964a6b84fe 0x28f62948a3c869f 0x2922596c5271af5) (w 0x14ac35b4a49868e 0xe60b580388a57 0x2a5a35bc3470efd 0x64c67c477f868e)) (q (w 0x33e60c88d38952f 0x334235ac3510d69 0x156c30e4cd18a4e 0x34a61a38d289a73) (w 0x35da23ac34d08e9 0x14b46504d698a52 0x1c3e1a3870e9943 0x2a52293c52713e5))) (q (q (w 0x14a41d8452d8a5a 0x14a60b58cd08763 0x214a4f9cab10f49 0x1d646924a958b86) (w 0x334642c885710b6 0x355c47288d918d5 0x4841a448e58b86 0x31ae1178ce88693)) (q (w 0x33826bbc28b0011 0x413c4d7b836a 0x13644e48a5884f3 0x64c6d044d988b6) (w 0x38440ea88c09b43 0xd22460cb39181e 0x1fbc3e387e909e2 0xd721a4c7f10fc6))))))) (q (q (q (q (q (q (w 0x12845514add95ba 0x339e2788ce69547 0x38461af81991291 0xd7c30989bd0ad9) (w 0x26f624c849d0882 0x347271bc1991305 0x5c42904e398516 0x38ee1af88ca82e3)) (q (w 0x90271ec5531379 0xa3c68e4e3f808e 0x390607389209a3b 0x61a721ce130fc9) (w 0x61e047808b0096 0x390a0dec1d30379 0x29ac3234e45949a 0xa3451d855d1c8f))) (q (q (w 0xa3448789d69c93 0xa2c0738966921f 0x393631385269c97 0x3544ac890b1641) (w 0x126458089669217 0x20d4418862701c2 0x38471e4b018942 0x393e72480089c7b)) (q (w 0x394616c80ad1625 0x251a729c5330d1d 0x39564a380ed02c6 0x80c6648d0d0645) (w 0x69c6de82d09a1b 0x2a2c69683231886 0xcdc6ef4d0d9a1a 0x80c4ce8dbd863e)))) (q (q (q (w 0x104c20288249caf 0x22bc444835f0812 0x2c84169819905b6 0x343472b80090516) (w 0x222672287b50afe 0x22be1918d2d1885 0x22444c8891055 0x36f2686c0d51cae)) (q (w 0x395e16b8203034e 0xa2c16781a7115d 0x4046868e570012 0x37b66f680089a1b) (w 0x396619c8e57972e 0x65a444cd0d1111 0x240d381891226 0xb5c4ac894f04fe))) (q (q (w 0x36c070810105a6 0x14cc25084ad0f6a 0x9120c4c8891cb2 0x31445824889859a) (w 0xccc19b8197034e 0x395246ec20311ba 0xd1c4098e530312 0x366c26f4189905e)) (q (w 0x10a42004c51808e 0x138c26f84930a0e 0x34366da84018782 0x13a420d806f1ba5) (w 0x283c4568a930c52 0x1e6c6868827116a 0x3143fc857f049a 0x198c23880370fca))))) (q (q (q (q (w 0x39c3da84ad0012 0x61a686c82b01da 0x27842048a41037a 0x1e6c2998e27115a) (w 0x12b4415857f049a 0x240b187f90f6a 0x27867228e4b1a1a 0x5fc0258d9b0299)) (q (w 0x343629487cb0672 0x137c44f8939022d 0xb470c83c1120e 0x314418f8dbd05e2) (w 0x3840048d0d104e 0x20ac2bf824d0f36 0x384487890b1062 0x45e3fc80db0fca))) (q (q (w 0x35c249ccdc30ff1 0x11f43e5833902fe 0x20c441384630a52 0x36f40ff8dde98a3) (w 0x2c940bf8ade9a1b 0x113c68682f1005a 0x24487893918a2 0x128448580e10932)) (q (w 0x1fe406d87e5022e 0x1e0c442882481b7 0x11c0a684e51556 0xc7414580090096) (w 0x5ac3e58339063e 0x14cc54487e5186a 0x2c94686411782ca 0x128448580e10012)))) (q (q (q (w 0x5945448117186a 0x394c29989e101b6 0x14a43e140db8312 0x45e3d787ad0f72) (w 0x1f4c423852910c1 0x241c1ae47c38fda 0x36c417486186d2 0x2094272891c81b7)) (q (w 0x209c2008c3c921f 0x12b4126879b11c2 0x204c3da87e50afe 0x394c07680c51056) (w 0x38406d81890ff2 0x1a7420d8df6849b 0x12b406385430a7e 0x12c6ee825e8803))) (q (q (w 0x139427687cb02fe 0x24762a1853f0812 0x252404c82391491 0x128c2548b4f02ae) (w 0x1bc20087b5123a 0x1c7c39a879b00ea 0x228c3c480631bae 0x1f94413812b11c2)) (q (w 0xdc3fc882b1026 0x24765558ddc82af 0x24e6044825f005e 0x9340c4816302ad) (w 0x243a0abce5301b6 0x30f2487ca0f1c3e 0x126424e844f10c2 0x58c0ab890f0942)))))) (q (q (q (q (q (w 0x6243fc8e53049a 0x2aac6f3835c82af 0x12c49c84290846 0x1f940b587cb187a) (w 0x38a43cd815f1c86 0x1fe441588a30ea6 0x624729815702ca 0x435780d082af)) (q (w 0x1c7c03780690802 0x4ac47088a31bae 0xefc4d3882c8003 0x11c427284df0742) (w 0x1d0c451871f0a7e 0x38449040d1945e 0x93625084ad0f6a 0x209c12680d11879))) (q (q (w 0xae459487e50002 0x24c40987f90cc6 0x38540a540018012 0xb40178aab1bba) (w 0x14c19e81468127 0x44417682f1032e 0x5ac3e580b10126 0x390c61a87e501aa)) (q (w 0x24000816501c6 0x62472985331056 0x442000c15701b6 0x24a068c0b102fe) (w 0x169c56b40938162 0x135426885350be6 0x36e25484a30afe 0x1f920abc4a10931)))) (q (q (q (w 0x6f404542f18d76 0x4417408b9482 0x80c4ce81968003 0x80c18f8333066e) (w 0x139c355891a837b 0x283c29080770836 0x228c38f8e1f115a 0x127406d8e3a8667)) (q (w 0xccc25081570882 0x4ac062800d1bae 0x228c3a9881311c2 0x1e2439a878d0e32) (w 0x12747088b1281b7 0x12b43da80e11802 0x36c413890f0942 0x20ac3f287890e6a))) (q (q (w 0x36e01b80070cc6 0x3140708c5f0f5d 0x1ecc50f8c608667 0x100606280e10f5e) (w 0x36e0de823301b5 0x36a0dec2071ac5 0x40c48e53119e 0x22bc0d38b2281b7)) (q (w 0x65a2d3c0090516 0x25240cc8c571a62 0x1e6c6e0840506be 0x148416d8409104a) (w 0x1c7c71388ad1c3e 0x1aae3c487351146 0x55c24e8e111ca1 0x1aac25080e716b6))))) (q (q (q (q (w 0x1aae3c487350012 0x20aa357c17f028d 0x62472985a70d56 0xc8a06dc0db0002) (w 0x209a2d3c2050516 0x396417846ab9c02 0xbc235dce451b2e 0xaa40b2815f1ae2)) (q (w 0x137214bc297054e 0x2b6471347b38a1e 0xb4c0cc82db0ad6 0x1cd42bf82971626) (w 0x24740cb48618f12 0x15ac1af849d097e 0x30d40b28199034e 0x390c07082f10a66))) (q (q (w 0x389c29d8300915f 0x37ac45782d705b6 0x1d4c39a80e110c2 0x1aec2bf88a30f12) (w 0x5940af8c351c86 0xc06004882b0a66 0xb5a29dc3391bd9 0x390c06a8a0b115e)) (q (w 0x394235dc16501c6 0x22bc250815716b6 0x1aec16d82ed1c4e 0x3542bf87890e6a) (w 0x20ac0b280e31c86 0x1c07182f10a76 0x40c48e530602 0x2092000c0db02ca)))) (q (q (q (w 0x36e416882719de 0x20ba071c03f075d 0x124c26d40018002 0xc0604d870a8313) (w 0x1c645078aa309a1 0x43418146bb8f1a 0xb6405781a7055e 0xa3c22f8d1d16b6)) (q (w 0x1c41d4430381ce 0x2a4c06286ba8753 0x22be2508d3a90c3 0x1f72000c0011065) (w 0x12240a747dd8d0a 0x24760ba8a88921f 0x118c1ac84770681 0xc7c2ed83448683))) (q (q (w 0xd1610485d70646 0x47c08b8e3d0fb1 0x283c43084a1095a 0x21a439a87630fba) (w 0x251c3fc87890f86 0x108402d411782a6 0x100c0248bb904a6 0xe841d3882512a2)) (q (w 0x3843da405b8406 0x12b439b8763137a 0x19fc38b87150942 0x13b408f805b09a6) (w 0x20c43e5882d0aa6 0x16e2af83451056 0x1f4c3ec8e3d0fa9 0x1284256811f0f5a)))))))) (q (q (q (q (q (q (q (w 0x1d8c7008a0f10c2 0xd1402d87890e6a 0x41a281170abe 0x2b6a02dc55f1372) (w 0x45e0a989471486 0x2b6c3da86631601 0x1e243b18117095a 0x26e40a98001128e)) (q (w 0x20b471e87b4822f 0x32421a2c82b1062 0x34440008951133a 0x16e02d81170406) (w 0x45e2568b010f69 0x402d86851c91 0x392c004405b904e 0x2c3a38ac05b0cff))) (q (q (w 0x65a38bc4eb0ba2 0x4044f387ad92e2 0x39c5908e39034e 0x1f0e38a805b0012) (w 0x20d22d3c5a70011 0x20b23ecc831141a 0x1f7641588310686 0x128424e886986be)) (q (w 0x39c59081990fb2 0x243428e3905b6 0x438a85a70f86 0x1a14723471580b6) (w 0xa3419182050aba 0x438a867f0f87 0xd1c409405b80b6 0x1f9c48e87b68e2b)))) (q (q (q (w 0x290c41a47b78f9a 0x204c47087e48fb3 0x100607684009243 0x1fd249cc4ad182a) (w 0x208c06280ed11c2 0x2fda4a8c685182a 0x290c4a843418682 0x1e343528939000e)) (q (w 0x16c38a80070002 0x1fbc48e87be9273 0x24860628920923b 0x2c4c0cc88690809) (w 0x22b420489210682 0xd12434c8cf000e 0x1d8c43484a1095a 0x16c38a87890e6a))) (q (q (w 0x21a64558cdc868b 0xf0c2018bbb0b75 0x12b43da45bb840e 0xd0407087d91157) (w 0xd1410385d70b76 0x42af87151272 0x1f521a2c00700b6 0x4ac3db8a13123a)) (q (w 0x1e3438c81370d76 0x175e34280008b77 0x1ede41a83471485 0x110450a8a310b75) (w 0x1a94204840102ae 0x12b41a3878d161e 0x204c3db883509d6 0x16ee02d80010d0a))))) (q (q (q (q (w 0x100435d812b136d 0x12b4275878d0d4a 0x16c36488131486 0x10060008685106a) (w 0x330420185fd0b79 0x21a22fec2070786 0x95c68d46bb868e 0x81c2fd8cc08f6f)) (q (w 0x4ac27588608bf7 0x233c6f587af10ea 0x204c1a386bb095a 0x65c2fe82071772) (w 0x10043db88eb0d0a 0x16c00083450b76 0x175c38a87d8868b 0xd1c3ee45bb80b6))) (q (q (w 0x228c3bd87168baf 0x128c2b5864b106a 0xd1c3c487350952 0x17b42eb85a51056) (w 0x39c250849d06be 0x66440986850002 0x39c2dd81571ca2 0x41a2805b0012)) (q (w 0x16c181800880b7 0x16e41383450802 0xc0e5078d211639 0xcd419887b7032d) (w 0x395c1928b850f96 0x20b42a983031caa 0xc0e418882b0002 0xc0c37385a70cfd)))) (q (q (q (w 0xc0e418862700b6 0x40439b897d05ad 0x154c3068b1d0eca 0x1b9c1a2c82b105a) (w 0xd7c220845d0012 0x1ed4070849d0932 0x189c18184a1095a 0xc0e02d8831106a)) (q (w 0x1944335857d16cd 0x16ee1af8aba8803 0xc0e00086850605 0x154c41683c515a9) (w 0x137426f8441163a 0x175e3138a0f09ca 0x1d8c4188835022e 0x45e364882b0f12))) (q (q (w 0x12847208cb309c5 0x16c18181168bfb 0xd1c2eb882a822f 0xd122ebc8351026) (w 0x1274220835f0bf6 0x1ed400480e102ae 0x175c25084ad049a 0x157c41888350c4e)) (q (w 0x1a1402d8303022e 0x261c20241178002 0xd1622d84dc8607 0x35622ebc05b022e) (w 0x393c18e84611376 0x142453f464b851a 0x17f407683330aba 0x12b4352845b0932)))))) (q (q (q (q (q (w 0x192c507878d0942 0x175c272805b022e 0x16c32587148667 0x1a1408b85d70666) (w 0x261c1ff405b8002 0x20d427d87ca822f 0x142652689468667 0x175e2998c9b1869)) (q (w 0x3444176829705a9 0x348c046808b0bae 0x241a0804b085e 0xbc42998c3502ca) (w 0x22e5268e4301c2 0x20c44138e4d1069 0x30d40b28d53064a 0x1a1416ac2f10a66))) (q (q (w 0xbc404580b112aa 0x42848a4d1c86 0x23dc727408b80b6 0xbc4721828d1216) (w 0x11045d28bf68683 0x13ac51584d10742 0x17f62178a6c8baf 0x1f9409585d715b5)) (q (w 0x28bc4968813104e 0x30d4721800101c2 0xd0402d8a4d0a66 0x22c02d8509149a) (w 0xd061dd8b428117 0x65a284c4bf113e 0x9fc2848b251bb2 0x30d400480e112ce)))) (q (q (q (w 0xbc40b28e430a66 0x1ecc41a4509949a 0x390c07089668baf 0x30d40048509052e) (w 0x16c299808b149a 0x29344858e42852f 0x1fc03e84008a13 0x2c240a58149064a)) (q (w 0x283416d80d1005e 0x1dec34288350c4e 0x20c41268d9f0ede 0x14cc61a81651026) (w 0x390c05880d5128e 0xa5c2848a4d05e2 0x1f6000805b0116 0x143c1e2855d14fd))) (q (q (w 0x37a422d84dd09c6 0x30d472181650096 0x2bd214bc2f10a66 0x24230828f01aa) (w 0xbc4721807d052e 0x1f602d808b149a 0x2094045c55319e1 0x20c4413882d052f)) (q (w 0x14263bc851a8803 0x1d0c20086851b46 0x1c54219842f145e 0x7ec101808d0aba) (w 0x2ee40258cc103ca 0x20ac1788e4302ca 0x7ee2998c3504b2 0x37fa080c10112b1))))) (q (q (q (q (w 0x20c441688350aa6 0x14ec05784410202 0x35441585a70516 0xbc472180090162) (w 0x55c39586508203 0xc9c194844107aa 0x349451584d10f0e 0x20d423284eb0c4e)) (q (w 0x204c095883105aa 0x228c3b787e5104e 0x1a1438a8a2f125a 0x390c00480b101aa) (w 0x20ac0fd810105e2 0x402d807d149a 0xf9c2d0860485ab 0x8bc0a4851b06ae))) (q (q (w 0xbb46a9833f00a6 0xb641698459034e 0x1a143e1828f015e 0x2406a80b105aa) (w 0x30d4178825903f6 0x5942998a4d1c86 0x7ee000807d00b6 0x14f451583d10e55)) (q (w 0x1c7c49686310c5e 0x228c51788b712da 0xbc69b42d589d6 0x12c4af8de9011a) (w 0x402200c2591772 0x30d417884010f86 0x7ec5268e430a66 0x402d816500fa)))) (q (q (q (w 0xb464a81968203 0xb6c2a980d1105a 0x99c3138a0d0c1e 0x35405782810bae) (w 0x1e243b1845d0162 0x242af824d1062 0xbc441581650802 0x1f47218533186a)) (q (w 0x293408087150002 0x2ba080c05b03f6 0x2c40808461051e 0x4200800901aa) (w 0x30d4721807d02ca 0x7ec52682f10a66 0x1f6419805b80b6 0x344a080c35f16d5))) (q (q (w 0x3bc5cf41fb8562 0x302c23189e2849b 0x80c19142b1800a 0x241422889b28803) (w 0x117c3114459883e 0x31d44d9453b851e 0x11f408945a79386 0x192e0738bf88c63)) (q (w 0x29f233fcb790011 0x1aee2b08009140a 0x2412373c45d09b9 0x2ddc2b04717889e) (w 0x1ede5328cbe8ecb 0x2d923eccb9b0ff1 0x8a402c486181ca 0x21d6608887690d3))))))) (q (q (q (q (q (q (w 0x2f02475c3751619 0xf34203490b8406 0x24861c58494923b 0x16f249cc0a7017d) (w 0xabc06049518462 0x2002060c1130232 0x32844274959935e 0xf1a4bec86d1086)) (q (w 0x237c65049a787c2 0x20d42e187949367 0x1f2c413882d104a 0x1fba3cac263105e) (w 0x26de3f487e71426 0x26e6131812b09a1 0x1ed441484ad12d9 0x25b613189591066))) (q (q (w 0x5cc3dd87a10fd5 0x1ed40b387e482e7 0xc2c4d641678f96 0x1c643bd85af1942) (w 0x35343c688a30e8a 0x1e8613185c3068e 0x26f64258d990fe1 0x1b841d3876d1941)) (q (w 0x3ac545476d8e82 0xd1c6e88d2693c3 0x1de42914a0b84c6 0x28c6571855b07da) (w 0x29063f280650f35 0x29f61ab83590a35 0x1e6a544c4411425 0x3743da4aa3944a)))) (q (q (q (w 0x98c6a18adf82c6 0x2bd420a8aa295eb 0x1a24419878d11f2 0xd1c27288251052) (w 0x2a8e131868d0a3e 0x20944148d8f0f35 0x29044124b0184c6 0x156c1f685089483)) (q (w 0x4ac4d9450995c6 0x139441287e5105a 0x26e24d9c263068e 0x296422087e511be) (w 0xd1c27289b30a12 0x98c3468aa314fa 0x328441649b3904e 0x98c1a38a2f125a))) (q (q (w 0x1e861d387a09547 0x26cc412882f105a 0x98c3544b0d89ca 0x2a8e55188248d53) (w 0x31b2590cb0d104d 0x1dec24a870706be 0x104c35489ad0882 0xcac0908a0a8d53)) (q (w 0x26de4dc89b69647 0x1f2a594c9b3105d 0x6725b2c4e51646 0x2e2448d8b679882) (w 0x20044158baf06fa 0x17042e6862f15c6 0x181c272866f0cda 0x1cd451789190b4a))))) (q (q (q (q (w 0x2dae13183470f12 0x98c55e8aad1535 0x3747018aba955b 0x1a7a55dc2db12b2) (w 0x11bc37e891b16ce 0x2be455d8e270ca6 0xdf4556882b0afe 0xc9c1948801175e)) (q (w 0x169430384e516d6 0x28bc4968b21104a 0x1cd4451876f0ea6 0x2ca41a389b30f12) (w 0x2d940bc85130a22 0x2d940bc892704c6 0x2aee09587e4924f 0x15444654af99416))) (q (q (w 0x110424a8a7f06be 0x1f9455689b91056 0x2d942888513124e 0x24b459084e51652) (w 0x26cc3c48735145e 0x249e4198263068e 0x20a43f2841315e9 0x282c095882f104a)) (q (w 0x98c1a3878d11f2 0x1d34333858a9417 0x1e0c6b48a370946 0x20ac414857f0826) (w 0x282c1938825105e 0x228c47c87530ede 0x20cc13183470f1a 0x26cc27289270a12)))) (q (q (q (w 0x1422333c8271642 0x2c345998a31175e 0x2cb43cd49278cce 0x5dc41788291417) (w 0x1e3447c815f02ca 0x1a2c28f8263068e 0x1f924d9c9b30cce 0x296427284411372)) (q (w 0x24b43458a7d1366 0x199c1a38927145e 0xe242c7466784c6 0x271c29e8a9f0396) (w 0x1db4209871f0ea6 0x20bc41688290b86 0x98c1938329104a 0x2a7c1af8bb48b1f))) (q (q (w 0x1d043518c6d0b56 0x104c3bd87810e0e 0x1c1e1d389ad0b86 0x1db64d688ff1941) (w 0x209a3c0cc850fe1 0x98c55946678cce 0x199e333883491ff 0x199a493c8df1715)) (q (w 0x2aec55149b38a8a 0x147c27289651547 0x29f423f84c70a12 0x2ab641386671366) (w 0x20ba54aca9510a9 0x163c414882d0e0e 0x19243448825104e 0x13942b18509155a)))))) (q (q (q (q (q (w 0x258c551458f9366 0x157453f848f104e 0x25942634707898e 0xaec2b6496388fe) (w 0x14f467b83f71002 0x23e439a826714ea 0x1e2452482db125a 0x4ac16a8a2f0f1a)) (q (w 0xca441487e51056 0x794131834715f2 0x20cc2db85bd0aa2 0x1284272882512c6) (w 0x11fc26383e107da 0x147c2728707104e 0x199c23f851b14fa 0x1fba15dc58f1366))) (q (q (w 0x1e0c41742d5954e 0xd1c272868907ef 0xaec41288290942 0x212a15dc6671366) (w 0x1fc22c7c8370826 0x283c3c187c102de 0x26f4433416f84c6 0x1c1e1d387108ccf)) (q (w 0x21b42ae8a8914fd 0xaee15d88348f83 0xd1c5098b8b0fa9 0x3b45f847d584c6) (w 0x1f524b1c8610932 0x98c1a38a2f125a 0x26ce1b887568fab 0x20024dec6870575)))) (q (q (q (w 0x2a261318959149e 0x214c4358a3f0f7d 0x98c3c68a1311f2 0x28fe509882c8f7f) (w 0xaea551c4e5104e 0x21f43e84aa78d0a 0x1254090835f0fae 0x24b438484411942)) (q (w 0xd1c517878d0faa 0x209c4168263074e 0x4dc3e647d5904a 0x1f5243ec839106e) (w 0x1f5655389bd09ca 0x1c7a556c4e5147d 0x2ab2559cc9711fe 0x146428b8add0882))) (q (q (w 0x1f544138347104a 0x2a8c4124aad8576 0x15744b18441068e 0x20a24b1c305155a) (w 0x29d43f54aa385e2 0x188a556c8531a6a 0x2aee24c8bf10152 0x2bd6220849901c2)) (q (w 0x2aea4dbc347136d 0x126456e80e10aba 0x2ab470b89b70882 0x28bc3c6892d11f2) (w 0x2be61318305068e 0xb5613189b905a9 0x145c28c84e515f1 0x237c16a4af98576))))) (q (q (q (q (w 0xd1c2728add0882 0xb5613185170a32 0x2ab44db8af51c85 0xc141a38a2f125a) (w 0x209416a855d04c6 0x26f415d84e515f2 0x209c55387d512c6 0x2c406b811285ab)) (q (w 0x237e33b8ae28fab 0x14724b1c5151051 0x2b8c2ad83ed0c76 0x26f63438844936f) (w 0x1fc2556c35716a1 0x2baa571c7e70826 0x249c3e84aeb81de 0x11043438263068e))) (q (q (w 0x2ab23e8c4e514b2 0xaec46f87d10d0e 0x26f415d896305aa 0x2a042fc47d18576) (w 0x1e0c2bf84a3146e 0x1f5c3e98d690826 0x1c645c5887d0fb6 0x228c3c6871f0ea6)) (q (w 0x209c1318533068e 0x110423c851d079e 0x1a1446f8aad14b2 0xb542d2866309ca) (w 0x1f4e3e885330576 0x15fc46585bb12d9 0x15444158833105e 0x1e2439a8677150e)))) (q (q (q (w 0x14642998347119e 0x1f443e9868511be 0x16ee13182bb05aa 0x29d410d83a30ba5) (w 0x1c642518a370bf2 0x104c3c1857f0ea6 0x20cc41788a30f1a 0x20ac13183470fca)) (q (w 0x198c27285bb104a 0x2aac46f837d0b4a 0xb543e887d30d0a 0xaec34188270576) (w 0x127400e8c068577 0x156c16ac36f15c2 0x20a41fb88248b77 0x2a9c250834709ca))) (q (q (w 0x284a15dc2bb0a8a 0xa3452e43f78d92 0x131451745d38eba 0x209441687cb0fca) (w 0x31943fc44c584c6 0x1f46346851e8d93 0x1f2c3f2811f0ed9 0x36fc412882f105a)) (q (w 0x139454884c48edb 0x1d6c6ce8a2c8fa7 0x1fe23adc31d036a 0xc74192875b0eda) (w 0x2d6c58c828d0012 0x1f44409815f0fa6 0x15142a484e50576 0x7ec727475b8a3e)))))))))) (q (q (q (q (q (w 0x296422f815f0fa6 0x204c641875b0aba 0x147c2a285490576 0x1db62a4851e8eb7) (w 0x1df6131877d1be9 0x284c3a186250fbd 0x1f461d38a2f1c5e 0x2a123e9c2bb1025)) (q (w 0x82460447d788f2 0xfb41f08bf50b7a 0x97c61847db8a46 0xf9c3468db30fbf) (w 0x24943b687f907de 0x148c1f683e10fa6 0x320c28f8a310fae 0x1f5c3e987db0eb6))) (q (q (w 0x320c28f875b1462 0x1f42291c8270eda 0x2a943f3475b84c6 0x6843cb476d8f9a) (w 0x1a2c29147cd8f46 0x124004451f8a3e 0x20846338d3c8a47 0x148c0048203119e)) (q (w 0x1acc0b145238d12 0x20044918267135e 0x1b244678689063a 0x98c4308b0b0a46) (w 0x11fc34484c68a47 0x5dc29186b394fa 0x269c15d84e502ea 0x1a3409e813f02ca)))) (q (q (q (w 0x373440c413d8a3e 0x148e40a87e30f32 0x321a364c2871885 0x2b9444547999ab6) (w 0x1f465cb831d15e6 0x62c3e887150a45 0x323457247d182ca 0x1f6e5cb8b7e8faf)) (q (w 0x1f5c3ed87151c69 0x13943e8817f04b2 0x1a3409f81650576 0x65a38ac13d0a3e) (w 0x7e41438379126e 0x1f4618f831d0fb6 0x4fc15d8715102e 0x1c7238ac51f0d12))) (q (q (w 0x11043df47d7827a 0xc741468799104a 0x13943eb817f1b9e 0x1a2409f81650576) (w 0x251c3fc851f0d1a 0x1c564138715027a 0x59415d87d10a45 0x300c399817f027e)) (q (w 0x1a343598103021e 0x148e09e87150a3e 0x1ccc2918a0f1089 0x4f40b284e51806) (w 0x1acc08781030942 0x1c7413187150d1a 0x1a3438a86b302fe 0x1ff2081c13d0a3e))))) (q (q (q (q (w 0x208c3fa87d100ea 0x4fc09e81031086 0x4b2081c51f0576 0x133c650803b00c2) (w 0x10542a0871f0dc2 0x1fbc3c98263074e 0x43e3998b0080c3 0x4b618f86c90639)) (q (w 0x40c0af84e5021d 0x3614004410f8d1a 0xb6458280e701c2 0x4f614681b518e6) (w 0x43e34487d3021e 0xcd41988d91032d 0x148e12c8c890fb6 0x43e28f87d3021e))) (q (q (w 0x57c08785231869 0x147c34681030fa6 0x6e407789d6821f 0x30f4081815e8373) (w 0x31e2081c10f0ff2 0x4fc3ed812d04ae 0x1ccc51f410f82be 0x43c3e188250a47)) (q (w 0x147c15d84e51026 0x15743bc8a7f0882 0xfdc40e410f8206 0x28fc41243f7902a) (w 0x43c1fb85d31246 0xaec2728a7f0882 0x40e081855d0ef2 0x40a087c48f0cb9)))) (q (q (w 0x2b72081c8270d12 0xfde288851319f6 0x28fc3be83250639 0x174e22084e50c36) (w 0x2f9c0d58ba7172d 0x15145d7836f15c2 0x15145488add0ba6 0x144c288813d0a92)) (w 0x27b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,74962256289190918019096670),(9,10847144907794660253719),(21,65289410570967669760229511),(28,4612122900030191558685),(45,74961887142613322434355294),(48,318530550611822324992321901941454901854236),(62,9150620989088540139614),(69,109412029908202684592807978),(73,76470461755878146359566473),(74,309514329630138465305336471574),(78,34456525915544701768908806),(90,7859258829188820549779),(96,534854175943384603354314457224),(104,55616380669045303061651592),(105,10671562899),(108,10671562887),(109,104580717454789894455574554),(113,3911088088881178435656),(116,6789226074074862731402),(128,132505043869767),(129,76171292838837628738158798),(135,75264598406563315926360242),(139,1085484072322023622),(150,1094478076094832808),(151,27202970889757340920266758),(155,12765583798204147130397),(156,8855446083207043825808),(158,23021416411160680992659164069806965530365007208539),(171,14094090329),(179,86871888822305),(183,594258977035104407958980255806),(184,106389641527148872540086289),(185,1008893188151312417),(190,15100797073),(195,554660008236435890131394715784),(196,990912328102371479),(199,222104838832168),(206,13208413748962376736809),(207,309513421755069538678564274207),(210,129205167054887),(220,1094501715594895495),(222,1058470171944280203),(244,32340684347767820887670790),(250,32038452888361113923944458),(253,76171477315281164759916679),(264,9298240006267967193133),(268,63145794036037720617211347521329856569),(274,1080994218401956011),(280,138554573168781),(294,13893034119),(303,72543223806133317556904076),(304,131953275027600),(305,95),(316,17531416866987303042629638),(318,14020088509750865256508),(331,109415387251655096578826282),(336,931043344219167655751412547668),(344,1089990970483851399),(346,134706416558269),(347,623995531137845708197954027668),(349,1094496220117319739),(362,8523413694330344751278),(371,299606879753503323454850826265),(372,2103172047373022330904),(373,4427475311459307946008),(376,86871888371745),(379,9187311814154826997899),(383,136351858475160),(384,4206235996809310306327),(385,132505379922118),(391,1414163272303001642),(392,1414163272303001626),(393,1414163272302936090),(394,1414162721943142426),(409,138548934877277),(416,986401031759044747),(417,34760565381074805980643366),(418,16309256411),(419,516155),(420,4868357726708106529163214493966366),(421,941344690761965702),(423,86441664356074460052430873),(426,4427619444241717592088),(435,827042477460491789297842208840),(437,1121523315976560841),(459,53198934889711963091337350),(462,128103306305670),(468,27506161805062804009639954),(470,12765628834200420605963),(471,32039633624114613744893962),(472,67797402372312750923445173886997069834),(485,1053962723422486666),(489,1630361895557636173),(493,29319919523412165397839901),(498,7674768884197953249416),(504,131951059410991),(507,1040455223813488797),(512,102816284008587),(523,309519165923775795572653817873),(539,132505379938449),(556,1094498418536603798),(568,20605488388512722794067303033911885856),(570,11437526291494759424041),(587,129204361674891),(600,129206173704365),(606,16711885004),(609,123709622419609),(610,70729761217668684261843006),(620,73450914547254989904527560),(624,120410617757789),(634,1837521980522823709),(636,981863889644150815),(638,37480131907821365445066780),(640,129207717552333),(643,139103053766856),(644,623995230714383416589069009102),(645,139103993290957),(655,9298253509369731334300),(656,106389641527148872540094481),(657,70728875773917961764094031),(658,9298226489421435928732),(659,4612208489316584243260),(660,34760196392132542531362845),(661,240188175866973202366140203030),(662,856689267197407851383156326406),(663,103366643605651),(664,1914089222441615402),(669,133605830877331),(709,113652604392412726822567977),(710,931039717331005828323848421448),(711,8855419053355559501905),(712,891425031574052344718489616454),(713,8338468814851498491950),(719,8597218681173656813736),(723,1013423729303273619),(724,63145347823023719496319548222385512474),(733,73450914551753640521416878),(744,7707625169460437423097580949741640),(745,343045006025035667420202191530240380723262),(747,120410617389180),(749,1085496717980573866),(752,1058458625931321514),(753,8892375592454766067885),(765,1135036313881665675),(766,1085496716705276043),(772,114852565067372739238002739),(776,1878064824006098994),(792,65289853522512868277403784),(794,37783101309060161110409278),(796,1121529913046163637),(797,139104530219221),(802,9298262511619103187123),(803,9298276039463032750258),(805,8486488675486767669382),(813,9298253512116429856951),(819,7018308004812538888719964559761467),(824,9150688574425945243852),(829,616567892894588971334980010152),(831,1040450275071049862),(832,28991799358),(840,213856219643910),(841,37783101309053563100954672),(842,216055242899462),(843,218254266155014),(844,213308745809960),(845,222652312666118),(846,224851335921670),(847,224853617901608),(848,3449143),(849,3481969),(850,3514655),(851,3547451),(852,4381309993554684600886126585700412),(853,119857237205085),(855,6936682920978861400204),(856,3547417),(858,93693780387187691532574747),(859,423371354281426970),(860,2842911),(861,8634098652475416461446),(862,3547423),(863,9298276032309361516649),(864,218256548134952),(865,220455571390504),(866,3187043),(867,3187015),(869,3350823),(870,3186987),(873,3481903),(874,3547439),(876,8486448143090188738710),(878,2892087),(880,3383643),(882,3547447),(883,14765744275),(884,1751932692720738310),(885,423371354281492506),(886,1751930493697449994),(887,13872496542762679066649),(888,136355885244595),(889,218258695880776),(890,3099395317538511470598),(891,3285347),(892,1824026575072108616),(893,27808651491856696322809878),(894,224306009833544),(895,121509793579147),(897,1049465722005741770),(899,109412398870107956041179215),(900,3514703),(901,4206235996809310306322),(903,11585037196439035723823),(904,13356005721448725102666),(905,11585118278274758623261),(907,1013430326843285711),(908,3514715),(909,1085496717980950733),(910,113261375897744),(913,1139545412208287850),(914,708167594684214036332414230550),(915,129758144512139),(917,36573880323514957748928556),(918,1053945129088696467),(921,12215107647),(922,3449191),(923,3481959),(928,3383659),(929,3416427),(930,3481963),(934,37783101318056363772248104),(935,37480832969660159670714408),(936,37783101309054662612598832),(938,114363102060679),(939,112163474841735),(940,1135030266030686301),(941,601676642194003867164813680702),(942,1099011914909311159),(944,3416435),(945,3449203),(946,1089998118652076171),(948,13208332681419164295238),(950,856716772695067061192363753550),(952,119311240388806),(953,15503843530),(955,9298276025712023183453),(956,133605831188693),(958,623994323983012554901719334972),(959,7708172398800109287982643586490397),(960,8855491084563197567006),(961,4169401060405654708286),(962,127007553347719),(963,4612208495364099768382),(964,28186492990),(965,28454928446),(966,28723363902),(967,133605831123122),(968,9298240005716868702286),(970,76171182126839191989092411),(972,7969939295831846011032),(974,1080977169931051089),(975,47524322875161557932398246693529968662),(976,37783101309053563839307835),(982,102816753746088),(984,74960116147105199498666038),(985,139102919475357),(987,8929264587446643253417),(990,69518842685763405895426071),(992,343045836853380262709939699123293732331582),(998,8486322008206566809616),(1001,1094496220117319866),(1002,7969714102104837218440),(1004,129205167079470),(1005,1094478076094832774),(1006,73148646198791157179727910),(1007,4868293350198843571739859207946287),(1019,819750799357165599),(1021,10738720903),(1025,927841589400092719),(1072,133605159592083),(1076,918831641232777354),(1082,8966158071747785162956),(1083,133605361385670),(1084,1044962120431952007),(1085,102816485187731),(1087,14832836817),(1088,1094503917571063974),(1089,13893189713),(1090,13893189833),(1091,84122774159498),(1092,824257149844930711),(1093,1094477525801844870),(1094,1035907085977903135),(1095,1589827849979445286),(1096,9150621011629736509529),(1097,9150666047626010296409),(1098,113813212446865),(1099,3449209),(1100,36574286196931021798768688),(1101,1094503917638443206),(1102,954876934013632657),(1103,14564294809),(1104,13872496542763753201752),(1105,27716730942),(1106,3088695),(1107,8966176068551625236614),(1108,37782510941179012079419423),(1109,83571004678233),(1110,3579091737048506679328),(1111,14093590551),(1112,981898531575742554),(1113,3099395317540793450536),(1114,36574286196931022201487422),(1115,4464634535077439062072),(1116,1117024664621293736),(1117,123709353934998),(1118,1058466323519676623),(1119,116012369920151),(1120,9150675063626660593871),(1121,15503843478),(1122,13825605679),(1123,3023159),(1124,113813212455110),(1125,13208413754460270772294),(1126,36574175471425634928410672),(1127,1499295),(1128,116562259992721),(1129,129205167055014),(1130,91277699689437103546294314),(1131,1094477526137757846),(1132,14020088512500382261301),(1133,13893156945),(1134,9335146978823103701131),(1136,28413114347620815381717014),(1137,108205613165563492789141574),(1138,4237642543515028428393852329292736487647207468),(1139,14027399318),(1140,132503701938349),(1141,118761148637319),(1142,88521223381088),(1143,121504357154906),(1144,1044962122311065775),(1145,103912170799132),(1146,309520072249205632218914324512),(1147,139100771729565),(1148,3514721),(1149,2892123),(1150,3416379),(1151,1022603758613384357447966777418),(1152,1013431426891784399),(1153,127007553347786),(1154,123709286916303),(1155,139102919450829),(1156,11437814525719537303574),(1157,8486344547104015343750),(1158,128658296430691),(1159,9039895505146307911820),(1160,842272098110210214),(1161,96218878451851),(1162,1040432131183337622),(1163,14698496147),(1164,3416445),(1165,213310893555784),(1166,8634058125027982229642),(1167,842269349062525062),(1168,118761350373577),(1169,12215238719),(1170,1062978718233223343),(1172,1094504467595583658),(1173,127005875372207),(1174,3416411),(1175,1094503917571162290),(1176,15503851727),(1177,116562192883916),(1178,108203104070562660382826534),(1180,954879131560116373),(1181,995408229000380555),(1182,11409866798),(1183,85770296074299),(1184,1044962120432017583),(1185,127005875364010),(1186,15100354663),(1187,11678236735),(1188,13208413754460270542886),(1189,8633787858466026315806),(1190,8634085096041432768608),(1191,7969822202790015107225),(1192,9298240006266356580493),(1193,118761551216787),(1194,14295441555),(1195,842274297670189203),(1196,136351656902713),(1197,1080987070167130256),(1198,186368428949510),(1199,6494024117452704669832),(1200,13960339591),(1202,10671595673),(1203,8486326530506415587462),(1204,3121515),(1205,65289669010057027776749704),(1207,10671546506),(1208,12550873269),(1209,102816082665617),(1210,17833685210871661313736710),(1211,1918659564040838266886),(1212,1302675),(1213,9298275992726473170974),(1214,856730678146176996341057290266),(1215,13651153631026661179442),(1216,4685796227187585439156907138277398),(1217,1053944579131490442),(1218,120410416455878),(1219,132505379938511),(1220,12282224787),(1221,13208332681418425950255),(1222,3121467),(1223,129206509420683),(1224,129207314800838),(1225,11745411115),(1226,129205167063215),(1227,14161272979),(1228,1008885487811026975),(1229,12685009069),(1230,11745444009),(1231,1135043461982617789),(1232,109411771653779054783848495),(1233,132505044328583),(1234,96218610188433),(1235,1053963823470985419),(1236,3948026603128125538351),(1237,11437733460926311882774),(1238,14020088508102268911676),(1239,136349642858551),(1240,11208482951),(1241,112163676168327),(1242,15101206687),(1243,5132051339615880619121600573849756),(1244,12765561280206010277919),(1245,136355885326525),(1247,9664323631),(1248,118761148981398),(1249,123708951306390),(1250,16309248202),(1251,13577366650333239574576),(1252,15101272268),(1253,1302666),(1254,116562125750471),(1255,123709890977992),(1256,14094229639),(1257,121510129402006),(1258,12416622650),(1260,133603213631658),(1261,1843324),(1262,1080963428250878096),(1263,133605361385622),(1264,98416962232458),(1265,115462613680263),(1266,945869731268804746),(1267,136351858401432),(1268,102261762416683),(1269,129755929460842),(1270,121510196502728),(1271,1843320),(1272,123703447691379),(1273,7707895048851962056212470370631696),(1274,8458366497383650343857979038072858),(1275,133605831172309),(1276,1058466322915647686),(1277,123709756686493),(1278,14094508182),(1279,819734300642893855),(1280,995408229403074696),(1281,100615448576138),(1282,12282159242),(1283,14698561741),(1284,1094498968359362743),(1285,106390785351392678063595552),(1286,37783396492988639521259576),(1287,3579091739248066805792),(1288,3468402267056396288026),(1289,3948017612972844769342),(1290,4612122917624525439038),(1291,127007620407462),(1292,936836693155217457),(1293,7505387856700126030729720984199195),(1294,7674741838960152158348),(1295,10551947470165694996502),(1296,8523206506205483950226),(1297,86441664356061815668711446),(1298,10671595665),(1299,7785453852792479875210),(1300,127007687565462),(1301,12765709902292852490266),(1303,27918057534),(1305,1139539913509298381),(1306,13577312604388663763017),(1307,13577312604388730871887),(1308,909820593754480779),(1309,1094503914618151051),(1310,12987052816778052313120),(1311,8633490607695070879806),(1312,13825720464),(1313,4612122917624927993888),(1314,1855551773738893372),(1315,56221766037669437796352171),(1316,423370803921633306),(1317,1058459725509836934),(1318,1302561),(1319,3468267139824309649430),(1320,14497235079),(1321,113813010128967),(1322,14765744211),(1323,15975159621249294188566),(1324,1035946675645563080),(1325,14093590599),(1327,73450729886136926427529384),(1328,824256049930616982),(1329,129207784259659),(1330,1040455771153162409),(1331,1121529913046130869),(1332,1040455772629491847),(1333,1094498966815826101),(1334,129206576603275),(1335,13892198475),(1336,856725842479575808657630912538),(1337,1080992019110232231),(1338,12765561280205473407007),(1339,74961665934849711505924247),(1340,74961665912330613857763511),(1341,8670983144970466771151),(1342,1135030266232520905),(1343,9298276039463033012434),(1345,73752592536779443454320793),(1347,8707921672962785788108),(1348,9150404799259163901974),(1349,98416425255046),(1350,127008090243279),(1351,972892980246560902),(1352,12215124031),(1353,3468267126628559306774),(1354,8855491120847081283680),(1355,623996742166819330510323900585),(1356,9298240006267967594703),(1357,76171292834334579537576138),(1358,9298240006267967471818),(1359,111225787599529900205940815),(1360,76171182131347190535807180),(1361,123155906789409),(1362,12765709898993713274909),(1364,118761349963929),(1365,139103053611165),(1366,1008927827197239452),(1367,1139544310682984601),(1368,114852565094406983399596124),(1369,534824252704771123529059483680),(1370,1089990971088339142),(1371,1094507216374653129),(1372,136904701657289),(1373,8966135552099978002614),(1374,76171477315286115515269330),(1375,1094504467595583690),(1376,127008090169494),(1377,118760544854169),(1378,127558852616358),(1379,1139544311555612853),(1380,1842015680384352262),(1381,12322848430735546228806),(1382,224851671531530),(1383,130305953980587),(1384,129207382007947),(1385,6775141880085588885621298107613254),(1386,120410684342406),(1387,61147003124512628533347499552801423432),(1388,10067058759),(1389,1974396),(1390,1040450275407184076),(1391,1302552),(1392,127008761258150),(1393,8855364983771751915550),(1394,127008089751687),(1395,8929066404873313271954),(1396,1089973926376063122),(1397,118760746180743),(1398,11437787504121840328726),(1399,1139544311555645621),(1400,129205234262155),(1401,10268893322),(1403,13577366650333038387277),(1405,1089998118048170185),(1406,133603280773303),(1407,14496194583),(1409,14765744203),(1410,1094477526137757862),(1411,139100906021032),(1412,121510733349021),(1413,127008089825415),(1415,3579091739247529934880),(1416,8560329705972183711912),(1417,8929061901822569136274),(1418,1085496717980852429),(1419,13577348635934461657136),(1421,17531343052985563827470346),(1422,4280162592940142247998),(1423,911193692718559914615343013959),(1425,8965680620359905665053),(1426,65288746528717261354746001),(1427,936828446482432033),(1429,1094498968963309715),(1430,106390084321065885076029457),(1431,14698537162),(1432,1121529911972421813),(1434,129207314809039),(1435,1080992019110232241),(1436,127558852821199),(1437,9335110971468507898056),(1438,117108257144966),(1439,13893156939),(1440,15089954596491553226758),(1441,120410080870557),(1442,1040445877025063113),(1443,76473708738656327737770163),(1444,14020088512500852293692),(1445,7261360160768925166130698052501575),(1446,13356379571894910541922),(1447,3099404326940413845510),(1449,9187577554573945405591),(1450,7707625170669437038695704552898632),(1451,121510599155912),(1452,15975290227836303171606),(1454,1121529913046376658),(1455,136905506963669),(1456,129206509478033),(1457,1058460275534569670),(1460,133603213525139),(1462,13892198471),(1463,13355924648406880313355),(1464,1040455772629557383),(1465,133605428519059),(1466,1089990971155439762),(1467,129208120107147),(1469,500916249596007452945182734355896176640080),(1470,9150666051479267909830),(1471,1094478076094529670),(1472,123709286899910),(1473,118761350357193),(1475,1117024664621359281),(1476,37783396502006285545832488),(1478,74962367014719950362837190),(1479,116008611299462),(1480,116009685147786),(1481,1302663),(1482,118761148563591),(1483,103366643802251),(1484,123708346933398),(1486,14020088505352482938909),(1487,13892763783),(1488,13892837511),(1489,129205167079563),(1492,1842004685268148230),(1493,1058470720626352294),(1494,1824007878944710662),(1495,123709890822301),(1496,103916399665322),(1497,12550840490),(1499,133605831155925),(1502,1094503917571219669),(1503,13872514559911175979096),(1504,1035927981598785670),(1505,8671005642625087791238),(1506,109413152407687),(1507,1044962122311000233),(1508,15100797085),(1509,1053962173465280650),(1510,240188780772735502628699062304),(1511,71032730812578761746538634),(1512,133603280773267),(1513,128106460790951),(1514,1040428282691272873),(1515,66498447071048940081250442),(1516,11745443879),(1517,114363102478471),(1518,1896072624640639014),(1519,14564352207),(1520,1121523865061097589),(1521,114363102445643),(1522,986402131471908998),(1523,118760544723082),(1524,127008291569814),(1525,9298212923638247186507),(1526,1135011021960085660),(1527,14698537099),(1528,8966135548799832473746),(1529,14020088509751536091181),(1530,10738720915),(1531,1035943376841785478),(1533,133605831172274),(1534,8966135553747634798738),(1535,1089973926376104075),(1536,16309248150),(1537,1040432681274695830),(1538,936862534161784971),(1539,8523413684433464967302),(1542,1135039063399309484),(1543,127008761307302),(1544,127007821758663),(1545,8523413689381267292294),(1547,129204025663563),(1548,117581244339748101895807014),(1549,3468267135425726201894),(1550,11437499272096421175334),(1551,8154370701173644828811),(1552,15638012054),(1553,130305685299339),(1554,9298240006267967332522),(1555,1040455769877831815),(1556,8486511180284925698087),(1557,11585118260682304167978),(1558,123708951314577),(1559,129207784546474),(1560,113260302041135),(1561,1008893184392683567),(1562,123155906691105),(1563,106390084249006641569333277),(1564,1121530461661241528),(1565,10603847727),(1566,13825720367),(1567,17531121683048928624328710),(1569,842272098110234792),(1570,1974368),(1571,100616522227758),(1572,102816418226344),(1573,986399381686542483),(1574,1094503917638443174),(1575,842274846889312426),(1577,139100771688618),(1578,842274847224881318),(1580,1139539913509134509),(1581,1121523314097201318),(1582,100617126535303),(1585,299615645461932319828600889361),(1587,12483739711),(1588,8265123232005697019962),(1589,76171182140359338062487722),(1590,12322906976431257542726),(1591,8966153560996902494342),(1592,10671440006),(1593,100617260753031),(1595,8486321992267675230262),(1596,96768768680071),(1597,124258908258418),(1598,2072672),(1599,1058448728514551943),(1600,134154512908402),(1601,1135028616763613340),(1603,7969939295830436675730),(1604,127005405601927),(1605,123709286916241),(1606,96768768532615),(1607,130304208887976),(1609,132503232192687),(1611,12987016787981905813536),(1612,13577348635934797389872),(1614,65289410570967669760229521),(1615,8043492043707663343646),(1616,12765628834750780792858),(1617,599232500292505204447992463560),(1618,13355929156955920621615),(1619,9298140884736309698590),(1620,1094503917571219657),(1621,1121523315976298665),(1622,614090803558139179633424580776),(1623,5030631863957386563715866889134251),(1624,127008761045161),(1626,76171477315281164491440278),(1627,56221839824645732097507474),(1628,8892398125847945208020),(1629,5829855740962542395422),(1630,1094503367748239538),(1632,129204428857483),(1633,15637799081),(1634,1053962173465305226),(1635,1040430481714544807),(1636,846779546028138630),(1637,1135030265493815389),(1638,918845935957803149),(1639,65288783476248604570755208),(1640,41875712504037242514240564064210632764),(1641,2877899250978227568646),(1642,73146875099735434166681735),(1643,14698561629),(1644,13208386729564038815782),(1645,15772377295),(1647,13356577678601401155626),(1648,9150666051479267508390),(1649,8707921672960638042284),(1650,8265069165717538734161),(1651,114852565094406981922807837),(1652,9298240006267967209642),(1653,1062942976655351883),(1654,2039932),(1656,13355924648408021327914),(1657,138544975421531),(1658,1135037413930393772),(1660,8486322025807343886470),(1661,123709890961565),(1662,842273747646120104),(1663,1135041812513841332),(1664,9150404784419448447030),(1665,13872496542763753201720),(1666,134156727894235),(1667,15089576277628300705802),(1668,129207314825355),(1669,76171182131344440615600298),(1670,1139513522344231051),(1671,842273747042107549),(1672,842273747780321437),(1674,6899911046515666509959),(1675,1053969871388590215),(1676,9298240006267967250602),(1679,1040432681274720431),(1681,114363102224523),(1682,37783396492988639789695036),(1684,11437499272096421175318),(1685,136901614297260),(1686,139100771754162),(1687,133605361016971),(1689,981870484633411611),(1690,8265123242997524987979),(1692,1099011915513651410),(1695,711654509138894875),(1696,6862891406993494630427),(1698,837756401773658159),(1699,981871589849776175),(1700,133606300934345),(1701,133605361328329),(1702,28454928443),(1703,129205167055017),(1704,1008919576832639023),(1706,1080965627274182828),(1707,109412398870107956040917039),(1710,14496981139),(1711,846764701413113949),(1712,1837537373954220104),(1714,222109000056931),(1715,1085494518957334697),(1716,12987052816778924777545),(1717,9150666051479267565734),(1718,1842038771873669164),(1719,12766061180315008196639),(1721,111225787617547597250011184),(1722,1058472918575931567),(1723,842273747645841542),(1724,1914089222441812010),(1725,74962256293718160435437736),(1726,129207382008015),(1727,36573585112556085078188038),(1728,8634116660276319305863),(1729,1058472919918108823),(1731,3911169165217732329512),(1732,37783101309056862575353898),(1733,1085496716705767594),(1734,70730646931628243549544618),(1736,127005405601961),(1737,222654258995218),(1738,1918673077040220200978),(1742,103916131229862),(1743,27716730939),(1744,8929061902373466005673),(1746,9298140851200600817696),(1747,13824679953),(1748,13825720337),(1749,1135009922515615900),(1750,11812519982),(1751,401447),(1752,96218878656657),(1753,1058458625931436205),(1754,13825851550),(1755,1080950781652107311),(1756,1134986279256449055),(1757,9298262516566905512115),(1762,10604380207),(1763,1080950779504353327),(1764,1062978719373934731),(1765,9298140877039728304144),(1767,927843788423381039),(1770,7674768860558251925640),(1771,29319919523410516331724826),(1773,103366643785867),(1774,9335043388333549133969),(1776,134702188298408),(1777,7674750846159474008204),(1778,8117490718327281189009),(1780,8080633258976881090700),(1783,7674566196924947456136),(1784,4243174508307478405146),(1785,9298194897145512566875),(1786,940910601039015841510602686524),(1788,9298212975316300472413),(1789,623988277693617491513454076052),(1790,707145415577936006),(1794,98967926169768),(1795,108203104088588605979025455),(1796,1053929181337477167),(1797,931005871798913197877985361976),(1798,931005871798895159290219675704),(1799,614090803558139169737283010694),(1801,83569393541151),(1802,1139514621117661341),(1803,7140022271288023457882377219178528),(1804,13824811039),(1805,56826155070416368893575308),(1806,9298276039463033053394),(1807,34155733495850322625019936),(1808,9298140900131283918875),(1809,127008090218646),(1810,1058470170803527819),(1811,36574175471425635465281592),(1813,111225787635561995961163824),(1814,1117005966950203423),(1815,37783212016547850399481918),(1816,1040455771018895529),(1817,1080972771884539985),(1819,1053944579131260967),(1820,102816686727315),(1823,111612242813067),(1824,120411020255379),(1825,86871619936289),(1829,8486344547653704114310),(1835,846779546565206150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2566992,get4 s2566992 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2566992 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30c22a2c9230ba5 0x2a5c6aa81dd12be 0x4fc3fc8323032e 0x1aec57e8331066a) (w 0x12742a281b901da 0x2ebc1fb836f0c36 0x1220dcc13d19f6 0xb545d743f7862e)) (q (w 0x4f60dc813d19f6 0x4f43ae89bb15f9 0x1d6c417413d8372 0xb5641a882d0373) (w 0x40c409813d0d1d 0x1f6a09ec2bb0a3e 0x1516585815f027e 0x215438389691359))) (q (q (w 0x1e9a2e9c85b10a6 0x2acc3f88065134a 0x189462a86608cbb 0x325c390891904fa) (w 0x19741d3886d10ce 0xbe4016811a84fb 0x174c13e8c351c86 0x50c19a813f032e)) (q (w 0x1f6c2b9856f064a 0x13945988a51092a 0x9f62a285510d16 0x222a2c61b0639) (w 0x80c510859b1a2e 0xcc419a8323032e 0x197622f861b0a8a 0x204c32e827d1049)))) (q (q (q (w 0x1ace1bc887884fb 0x1acc3ed83f70011 0x197c1f786210522 0x197413e84bd0cb2) (w 0x6ac62d427d9026 0xde40db857a8cbb 0xcd465581968d77 0x9f431c86bb0fb6)) (q (w 0x40c4d382bb1026 0x26fa13ec51f027a 0xbe464386c9944a 0x14bc18e86170cc2) (w 0x1fe424c8b31032e 0x185c0ff8b7e8c2f 0x20945288afd063e 0x9f440984950ade))) (q (q (w 0x15be09e82bb0a3e 0x1c7c3a08cf11059 0x7940b288290a7e 0x12842a8831f1c36) (w 0x13944128bd104c6 0xfbc2608b310d16 0x4f4409856f097a 0x216a2b7c2bb0a3e)) (q (w 0x15142b74617952a 0x1cb22a2c2bb1026 0x1f7a2b7cc870f32 0x15bc23c851b07ce) (w 0x15be3fc82bb1026 0xbe408d802d1861 0xbe63fc815f0ade 0xa3469581af05a1))))) (q (q (q (q (w 0xbe615d881305f2 0x189467888f510d9 0x1d04191862103ca 0x15be131853f0e3e) (w 0xc942b783f71115 0x2f341d3882c87ef 0x57c72183f70882 0x20942e982630aa2)) (q (w 0x269c17c84a10982 0x4fc0a18145064a 0x151419a8331032e 0x147c34585511026) (w 0x4f427282bb0206 0x6c42bc42f984fa 0x65c2cd82f906f2 0x204c2a28331066a))) (q (q (w 0x6c628f813d0576 0x1fe217cc6c90ff1 0x1d403043f79866 0x73c0e98a01186a) (w 0x7fc0cb859b0aee 0x139418e831f1116 0xfdc31c868b0262 0x1a2c409882505f2)) (q (w 0x2f9c2bd40618ff2 0x186030800306f2 0x1e9c3d286a90f55 0x20a4033c06704be) (w 0x4fc19a83250ff2 0xfbc1f3882500c2 0x186272868b1026 0x2094098c16f1865)))) (q (q (q (w 0x2bf425089230ff2 0x139441282f90982 0x26b441641d38d16 0x1c8448c88351b8e) (w 0x57c6198e430a7e 0x209426084a10ff2 0x43c50442f984c6 0x4fc17c410f851a)) (q (w 0x204c03081d3064a 0x9f40d887790a36 0xaec272813d0d16 0x18641381030a3e) (w 0x20945e4873305a9 0x204c27287db03f6 0x147c08180610aba 0x2e24433413d8576))) (q (q (w 0x70c337866d10d6 0x65c48c8a1306fa 0x28bc3be87c1175e 0x4fc4dd875d1522) (w 0x13941928331066a 0x15743bc8a7f0882 0x284c70441b184c6 0x4f44a387f9104a)) (q (w 0x204c0d88bc909ca 0x15743bc8a7f0882 0x147c15d810300c2 0x4f4081868e827b) (w 0x6c6345813d904e 0x220e9c2030091 0x1f6c0e9813f17ea 0x1ccc0dc41d39726)))))) (q (q (q (q (q (w 0x5be0b788528373 0x6e4439878310b5 0x1ccc25084c102de 0x2964220852282df) (w 0x29f44d381d302de 0x1de428d882507de 0xaec40981b10aba 0x147c0818061027a)) (q (w 0x110451f416f89ca 0x18720e9ca590373 0x15740e986590372 0x1394412816f1246) (w 0x1840d88a7d027a 0x31cc48f832282df 0x19c6a841b9851a 0x644192813f104a))) (q (q (w 0x139432d8a5f15fa 0x157429d81b90ff2 0x204c0b788cf021e 0xaec28f8103027a) (w 0x6c428d83ef07ce 0x209c030855d0ef2 0x294430d8bce80c3 0x8143ed8b970636)) (q (w 0x1e64018811a80cf 0x65c62781b90c36 0xcd46128b690646 0x57c03383310286) (w 0x1a344e4835d0a92 0x81428f85110a26 0xf84492403180c2 0x11fc52c410387da)))) (q (q (q (w 0x40c28d810f88f2 0x1840188a7d0a12 0x57c61e40318fa6 0x4f601887f90a92) (w 0x117c0048b931879 0x259461e414394b2 0x8240878143098e 0x146c1f683e10b7a)) (q (w 0x29f43e9851f021e 0x4f428480310ff2 0x1ef43f6403180c2 0x4fc297416f8342) (w 0x2e4c0af81630012 0x217c0d0880c8363 0x6c610481b08373 0x6c418f813f02bd))) (q (q (w 0x128426088250262 0x8240a187f88263 0x248c3fc84e50262 0x1f4c08186890b7a) (w 0xf841f680310a3e 0x184284810f0a36 0x235a098c13d14fa 0x36cc1048d2b140a)) (q (w 0xfb41f085bd0fa6 0x29f4018810f0a36 0x4c4030813d0a12 0x1472030c6870063) (w 0x32a42dd4131821e 0x1b940628aec827b 0x110434089d30c46 0x4fe13184e51426))))) (q (q (q (q (w 0x1ed20a1c6850061 0x128425681b19552 0x20bc50984410f06 0x209c41688331052) (w 0x50c030882509ca 0x50c26288268287 0x11fc53b414389ca 0x325c38f88ff02c6)) (q (w 0x1a14412882f074e 0x594399882909ca 0x50c41688271522 0x50e0188061155a) (w 0x74e0188687136d 0x12741bd801b1401 0x14f412384a112de 0x1b5447c823b187a))) (q (q (w 0x26fc2b4873b0e72 0x20bc0d0857f0826 0x20ac41988011052 0x7941048551104a) (w 0x40c2de85b70ff2 0x19dc087851d07c2 0x1f4c01884e50d0a 0x184556814303a6)) (q (w 0x40c09841fb84c6 0x18455681fb1246 0x1863e9814303a6 0x110450784a115b9) (w 0x98c412882d1426 0x32a4033813c8207 0x36d2033c8270206 0x2594081c9b30fb6)))) (q (q (q (w 0x1574416813f135e 0xf244924131904a 0xce428c8b970cee 0x15fc2a8888e827b) (w 0x19dc4178a87192e 0x4f43fc81a10d0a 0x1394033882b0262 0x1f4c19c85170a32)) (q (w 0x20044198825104e 0x18455585151052 0x40c72140678062 0x2aac033816502be) (w 0x1f4c19c85191052 0x19e01880610a2a 0x248c3998b930fb5 0xc4030833900ce))) (q (q (w 0x98c50840618fa6 0x40e64f87ee80cf 0x186018868300c1 0x1f4c14686790639) (w 0x328a018c0610062 0x1860188a59021e 0x4c6673898d0e25 0x4f65d78cfb15f5)) (q (w 0xb6463980e70011 0x50e131815a827f 0x14fa0adc2630a85 0x98c26941d384c6) (w 0x8ee13184d083f7 0x150213ec263099d 0x98c29e42bb84c6 0xbe613184d485ab))))))) (q (q (q (q (q (q (w 0x283a1f7c26307f9 0x98c29043f784c6 0x11fe1318a0c87fb 0x293a262c2631445) (w 0x98c45144c784c6 0x134613188b6899f 0x1e22269c2630d01 0x98c51744d584c6)) (q (w 0x1456131878c8a13 0x2b4a28bc2630f15 0x98c1b3451984c6 0x14761318a4886cf) (w 0x1dfa28fc2631525 0x98c565452184c6 0x14f61318d9e8a47 0x18d229fc2631159))) (q (q (w 0x98c1a1454184c6 0x150e1318b1c8687 0x2c3a2a2c26318c5 0x98c45a456f84c6) (w 0x174e13187868b77 0x1baa310c2631a49 0x98c1a7463584c6 0x105e1318416869f)) (q (w 0x362233cc2631a99 0x98c2d4468184c6 0x1aa613189a88b53 0x27d2364c2630ea1) (w 0x98c0cf46eb84c6 0xf6e13183da833f 0x375a38ac2631835 0x98c35b472184c6)))) (q (q (q (w 0x1cb61318e168d6f 0x11c239cc2631be1 0x98c713447184c6 0x1d061318e2e8e77) (w 0x1c923a8c26319a1 0x98c3cf472584c6 0x1de61318c368eb7 0x1f7202dc26300b5)) (q (w 0x98c06d477d84c6 0x6131800081b7 0x23323bfc2631c3d 0x98c470478784c6) (w 0x5c613181708f13 0x1f23c5c2631799 0x1c6428a407d84c6 0x1e364e7806084c7))) (q (q (w 0x1e6a3ccc1790f95 0xcac387479f82da 0x20d441687cb1026 0x1eae03a87f88e1f) (w 0x1ef60a18a1f1a81 0x5223dfc3b31205 0x141409e47c18096 0x129425586fc827b)) (q (w 0x254a255cba9094b 0x3bc5ca47c381ce 0x102c27482ba8fa3 0x12641558cfe8fa7) (w 0xaae330868305a6 0x56a3ebc1d71b41 0x27c37a47dd8e3e 0x25c37a47df88d2))))) (q (q (q (q (w 0x1174514447388e6 0x5760bb815c8deb 0x31c07c80970285 0x52443f811a812f) (w 0x44c43f80908ffb 0x2060408150902b 0x16f2410c0590111 0x42c044485b87d2)) (q (w 0x2464284487d82a2 0x8c41178150911f 0x42c04841518bd6 0xf22451c0550292) (w 0x64c2d148ad880a 0x22de0f6851c916b 0x23361c9838d13f1 0x315246bc0650fc9))) (q (q (w 0xd1c409894712e2 0x23861a389d491bf 0xd1c40982031339 0xb5c0778009128e) (w 0xd1c40981a71c72 0xc6a47ac733128e 0x80c444431b960e 0x80c39983231113)) (q (w 0x23fe4a383471026 0x395a116c22d0091 0xb4c67e80031336 0x23d4399894711fe) (w 0x280a47fc3471026 0x24961a388131c72 0x23d4167827f1221 0x1ccc4a383471026)))) (q (q (q (w 0x6cc4ab8008859f 0xd1c40988ff059e 0x23d63448832859f 0x251a47fc9250e65) (w 0xb341a388130802 0x204c47f8203048a 0x23fe3998947068e 0xb3a488c0011051)) (q (w 0xb3e399894711fe 0xd1c4098c4311c2 0xc8c3998947034e 0x1ccc1a3881305b2) (w 0x9fc62a894691c3 0x204c39988e1058e 0x20d2163c2cf068e 0xb2c46f48e18c4e))) (q (q (w 0xb1e1678733058e 0x13ac41484f10f31 0x1e664ce8c48859f 0x1e6246fc259105d) (w 0x6d42bd47998406 0x24960b182c691ff 0x20ba493c085087d 0x233c16349378d1a)) (q (w 0x254e1538798928f 0x2494200896f058d 0xd1c40989471246 0x27844a98cc88803) (w 0xd1c409892501d6 0x10044a38923058e 0x4ac08f88f2858f 0x23ce2a9886a8803)))))) (q (q (q (q (q (w 0xf2235cc6b905f1 0x348c02443c987c2 0x87410b83129247 0x1c943de8816843b) (w 0x16dc1ef8a868e4b 0x183c3b184d48f7b 0x1a8e3518516924b 0x36c24a3c4f11645)) (q (w 0x1844284495383fa 0x14c629885168c23 0x2c9a289c5131bc9 0x13ac0e94957804a) (w 0x154219809092c7 0x25a63a285168867 0x25b62e184cf1489 0xa524c6c22b1329))) (q (q (w 0x107415d4995815a 0x269e209815a934b 0x1452305c60b05f1 0x9401149a98e12) (w 0x14c61d38530936f 0xbe24ddc4eb0add 0x232c41549bd874e 0x104420686fc93ab)) (q (w 0x104627d856e881b 0x2d5a4ebc6270ba5 0xe362018405071a 0x2786196832f0d31) (w 0x2eba4fac2c70a11 0x144c261854f06d2 0x10b420281970176 0xbc1e0882093f3)))) (q (q (q (w 0x2cf2410c3e11906 0xada500c4050036 0xb3460242b78646 0x301215bc115056e) (w 0x11c12282b705da 0x65c66680891402 0x20841ae8485090e 0x30b434383e1071a)) (q (w 0x20c215bc9f9085a 0x12ec2a742898512 0xade21682b7090f 0x153a410c9690b61) (w 0x378c5d749698986 0x95412882b693f3 0xd261a487f4856f 0xdb41148baf00b1))) (q (q (w 0x10b401284050112 0x1f3c53a87c880b3 0x25541ae47c78f8e 0x3552500c54f07c2) (w 0x2c4044811b0452 0xadc5008c83005e 0xf8434680590012 0x1a1c21684bb0a9e)) (q (w 0x1f1c08f81fa80b3 0xd24284892d104e 0xb1c12f8227063e 0x153c5d784e50ff2) (w 0x224261802f0d1a 0x11c02283b70786 0x1a1c216815f00b2 0x378a02cc3a1056e))))) (q (q (q (q (w 0x153c28289cf10d2 0x1641d983c10986 0x207a02ccc2d085a 0x20a208dc84b0256) (w 0x82457342b79c26 0x295c26943499746 0x1f1e139851c8987 0x1e221f2c3df07c9)) (q (w 0x137a434c3470196 0x5fc64e4a018a1e 0x14be2978162941b 0x222040c0850101) (w 0x2f7426a4a0f8052 0x24962a989249423 0x1faa510c4130d91 0x2142511ce43056e))) (q (q (w 0x3bc6bb494d929a 0x216e1ef885a945b 0x243e6dd890f0c89 0x118a517c2c70a29) (w 0xef42de4a3188f6 0x291665387ea947f 0x30d2524c0ed1879 0x293e0b28aa30f82)) (q (w 0x1982444c8891459 0xb2405e80ff0c8a 0x122425a86608c8b 0x9fc1458645017e) (w 0x29243fc44898592 0x76c04346459112 0x30d4687804b03c2 0x21520f0c1651546)))) (q (q (q (w 0x30d23cec79d19ca 0x20a2524c165010e 0x29761638a578ade 0x8dc2a985f910dd) (w 0x22c2437c56b0ace 0x20a46fc886f1be6 0x133c26a87530e6a 0x21be1638a5d06be)) (q (w 0x21ba458ca450add 0x65c20384090b36 0x8240238d23165e 0x28b413f828d03fe) (w 0x1a0c34586450d12 0x166e2be88890ff2 0x61a437c88f1359 0x384607839d166e))) (q (q (w 0x18c3d38405071e 0x20d20c3c0030fe2 0xc940c3882d10de 0xb1c52b8409063e) (w 0x2f9426f41878ac2 0x20a427584e5104e 0x1a2c0018187106a 0x157a0c3c7f90d06)) (q (w 0x61c1e18e250e06 0xb34145828d0b36 0x19140768689145a 0x8c402441879112) (w 0x28b410483c30b7a 0xe7634186450d12 0x124028804b087d 0x12634588850806)))))))) (q (q (q (q (q (q (q (w 0x28b4024822d17d9 0x12634186890c8a 0x1a0c2718cff16a5 0x13ac2e1884a845b) (w 0x19b433586171bf2 0x12f43308625111e 0xc9402483c1076e 0x61c3458a2d0592)) (q (w 0x1a0c163839d106a 0x2972024c6890c8a 0x1244330890f0eb2 0x348c203822d0812) (w 0x9fc18f8043008e 0x1a2c34181870592 0x61e1468a2d0c8a 0x1260c383170091))) (q (q (w 0x293c15a887f0cc1 0xcd40f0825f0912 0x1a24164828d062e 0x12c0b288890d06) (w 0x1a2c0248aa3186a 0x386a0c3ca2d01da 0x30d4025818701c2 0x1a2c02481651546)) (q (w 0x3b4516827f0516 0x61e3b28c0e8093 0x136001804d072d 0x20b20f0c2050b71) (w 0x8b62f988350b86 0x1eb212fc35b1239 0xe84388427f83a2 0xad646484068517)))) (q (q (q (w 0x15c4539439786ba 0x10fe02482d6873b 0xdcc22f80e7093d 0x196c33a8afc8913) (w 0x15722cdc28d0c3e 0x824023859b0ee6 0x166e1468323160a 0x101c2ae84931411)) (q (w 0x15cc53581968c8b 0x11c2038645035e 0x166c4ec8a3b0442 0x88413f457395fa) (w 0x88616c82d313b2 0x9fe1468afd0ae6 0x281457e828d0441 0x20c2110c82504fe))) (q (q (w 0x9fe416882b124a 0x1012169c2571b21 0x314c2f3457391a2 0xdd44c24225844a) (w 0x10fe21f82d08b37 0x1bc433e83e30bcd 0xc7426e84df03f2 0x179e3418685063e)) (q (w 0x6b60d682f3087d 0x1e6a322c7b31545 0x5a63e587e502d2 0x176a15bc0f3056d) (w 0x14725465b8402 0x192e002864a8cdb 0x2352381c1770f81 0x60c2894765869a))))) (q (q (q (q (w 0x1e9e1ab89b28a27 0x78202cc18500b1 0x64402641e1931a 0x1d6e1a8875a809b) (w 0x1e223bec2c70ef9 0xd640874789868e 0x89611285e4821f 0xd222f2c17f1145)) (q (w 0xb1c13f4349800e 0xd461a8852884ff 0x2a2202dc64900b5 0xec0974529858e) (w 0x5ee0bd815e8f5b 0x9f2437c32917e5 0xe3c1ce48859abe 0xe761ef83c6871f))) (q (q (w 0x214442b894d1421 0x5940a58166878f 0x1ee4065880490af 0x1fd4710897c9113) (w 0x228e6fd814a911f 0x2f52464c3390fb5 0x26f246acbc703b6 0x21a440c490f8256)) (q (w 0x1fac42288070f76 0x117c148862290d3 0x24760e78a608c47 0x213a399c7331161) (w 0x185c29848b197d6 0x2496422883910a6 0xb0c04ec29b0139 0x13ac3a0429b858a)))) (q (q (q (w 0x204c50f882692fb 0xb1c28a86a50fca 0x5940a68aa2930b 0x1e4c1718544931b) (w 0x1f843f987af0fe2 0x21c2171c7eb0fda 0x23e428a45458efe 0x1d1e5ac87468f27)) (q (w 0x1f52068c0d701a1 0x1ccc3f547af913e 0x1fc627588428e67 0x20da4d9c0d7015d) (w 0x1b7415d47f18fe2 0x17d420987908dbb 0x323c2df49bd8bf2 0xb941734a098b6e))) (q (q (w 0x16da172c4a7095e 0xb9e2a787270792 0x101a1e4c07d1051 0x25e400483c10312) (w 0x139416788271726 0x58c0b282c70ade 0x36406980088313 0x366204818881a7)) (q (w 0x179a0c4c75502c5 0x21426b818d0672 0x32344c18835080e 0x58c4d880d9003e) (w 0x265c00481891052 0x63406c85d6894f 0x21426e89011052 0x57c0698755191a)))))) (q (q (q (q (q (w 0x129a042cc7102c6 0x34c00f89910a9a 0x265c004818902c6 0x2160af8bef010a) (w 0x34e41784131049 0x358206ccbc10ff1 0x6260e9815b081e 0x129e1288255032d)) (q (w 0x32f2257c0b1028d 0x1226147845f0912 0xdcc54684791701 0x175e5e984048a9b) (w 0x20ca098c2730261 0x179e417882b162e 0x44a131c2631941 0x1f224cbc119055e))) (q (q (w 0x34cc40b811f1a7e 0x26c60f686b68f93 0x159a508c3fb05f1 0x151442c4a2d9696) (w 0x271401845459082 0x297e0028c6e94af 0xf661e883d90b55 0x7360e681c50ad1)) (q (w 0x298622884b70931 0xdbc6548be715c1 0x2edc5474a6b8ab6 0x206a53bc4510f1e) (w 0x202a540c81d0aa6 0x7b43b24a8598ee 0x6960d288129513 0x1af43728a1f0586)))) (q (q (q (w 0x256416384d3058e 0x20040658533056e 0x3c3d64a8f8f6a 0x50c04b82c31a52) (w 0x1dd435e86b10dca 0x20d431387790caa 0xadc25682c70d0a 0x69204bc0cb0a66)) (q (w 0xb1c37282c31a52 0x2cd406941a58196 0x1ca40ad8409012e 0x12b45478827034a) (w 0xadc4ac88011066 0x134a04bc7b50a66 0xe1c23941a5858e 0x3e4161800f00d2))) (q (q (w 0x1ac4372814301f6 0x74c1eb81a50d7a 0xadc25682c702b6 0x1fe43c980cb0a66) (w 0x20cc3da82c7012e 0x133a04bc9591002 0xbb40cb40f9858e 0x10b421583f081f7)) (q (w 0xade2bf8e0682b7 0x209a1c3cb770cfd 0x197c5be447399b6 0x32a41ae46558aea) (w 0x3e43ee467f977a 0x1ca652a88268d63 0x14fa3bac2c71375 0xb1c06e87b5095a))))) (q (q (q (q (w 0xacc0a647799066 0x1c02580bf0f27 0x1f7607c871e8f5b 0x26ee41783f1138d) (w 0x44a351c6a30bf1 0x77c67e447788ee 0x3352547c2d705b2 0xff44174a91800a)) (q (w 0x11da1fec8290f36 0x3bc4f1447788fa 0xf0c69185bc93c7 0x2a56234844c9527) (w 0x8fa485c0031215 0x94e0d981f904a6 0x145438c80750ed9 0x20d40cb89130ff2))) (q (q (w 0x209c00d87e50012 0xd744aa844f08ee 0xb1c21684350862 0x11040b48b251732) (w 0x253c17686870932 0x2a8c25d816501c2 0x1f24033447782ce 0xb1c23180ad1b56)) (q (w 0xbb4220847909ca 0x273c4138499129e 0x11dc343854f01c2 0x2a8c0b281670976) (w 0xbb4201803085db 0x12642a789cf13da 0x59c25d847701c2 0x302176caa302ca)))) (q (q (q (w 0xe44641836f0c96 0x1a1c23c82ed06d2 0x2e6425d854f0932 0x2a8c0b2847701c2) (w 0x13c49142ed82ce 0x64c4ee404f876e 0x90c2ff857688ef 0x19cc53f45ff836e)) (q (w 0x11844fb861d09ba 0x1db670e8a508c97 0x35aa489c01d184d 0x77c6704923836e) (w 0xb1c28b41df8aee 0x36ac4b88114929f 0x2cc6d54971814e 0x16e2059c971015e))) (q (q (w 0x784674497198d6 0x1d946c98d6483c3 0x92c6ca49dd83da 0x27766ab89dd0492) (w 0x27de603849317e1 0x33243cc82031761 0x196632c8d388f33 0xdcc59c86010809)) (q (w 0x304c00e8b9e94ff 0x248452c4a97981e 0x29660658a1e9243 0x9f21cbc373072d) (w 0x11441cb48fb91f6 0xa947024aa7951a 0x8f407482d9123a 0x50c02f86e881d3))))))) (q (q (q (q (q (q (w 0x8140f0405f868e 0x147c04d82f883c3 0xd1e28a8719024a 0x1042374c1e50d6d) (w 0xa9448a44118826 0x101c0238bca854b 0x6cc0da805a9553 0x175e2eb8242955b)) (q (w 0x15e2559c0dd02c5 0x2d8a565c1db039e 0x81c09f4ad3883e 0x24a256ec1b51286) (w 0x76c70281970456 0x6d462682831256 0x280c589422b95ba 0x250c1038e050502))) (q (q (w 0x2b746ba81b50fae 0x8ae3fc892b0456 0x138c2098095104d 0x1a2c41a88291446) (w 0x38424986830fca 0x31447f8825119e 0x1d4c44185f88503 0x19242c98281099e)) (q (w 0x15f42b182c70572 0x91c115856111e2 0xa063fc81b50486 0x100c41288cf11ad) (w 0x164e12c86010f36 0x11c589828119c2 0x1edc1218983000e 0x158447881b51026)))) (q (q (q (w 0x3232140c7f90456 0x33f45478cc91c62 0x6d414081f9062e 0x1fe4115856111e2) (w 0x310c6ce8cc88503 0x2406a89e68c03 0x11c2c940d5841e 0x23c40ef80d50486)) (q (w 0x347c00f8a650c02 0x158447f8281122a 0x3563fc81b50456 0x6d41778e050485) (w 0x15841408d1f14ca 0x250c06a87f90456 0x11c3b940d58ff2 0x3ee0eb80fa8503))) (q (q (w 0x25043f283731b4d 0x90c48e81db01da 0x3b46d441db836a 0xa0c48a813f0502) (w 0x90c10f81db032e 0x1fe40da879b1286 0x1d1c678413f81aa 0x295c413882510ae)) (q (w 0x7940238d2f0ee6 0x2bf43f288131286 0x8ac41680ed140a 0x3ec48a80c51b3a) (w 0x6d40ef8551055e 0x3541418d1f05de 0x9641288255032e 0x1fe4495813f0ff2))))) (q (q (q (q (w 0x4fe0be882881f7 0x286a0edc1210f95 0x111c309421f8742 0x1d2c34886f304de) (w 0x17c42ea874f0e92 0xfc008821b0396 0x1cdc66c87150702 0xf5428487610a2e)) (q (w 0x16ea0e5c5531042 0xd14418426f858e 0xabe19586208503 0x31b21c0c62712d9) (w 0x13fc43a43d59352 0x100a223c54d0062 0x118c64344ff9ade 0x164e2a987068a9b))) (q (q (w 0x188439c84cb0c21 0x20c2265c62704e6 0x13a448d45bb9102 0x5943fd45d589ce) (w 0x1c0c24187ac8c03 0xad402a8a1c8e07 0x234449947478846 0x67e0f6819e8e93)) (q (w 0x9cc134827113b9 0x145c0cf86d50e8a 0x2fec418426989a6 0x1d3e06587b48e97) (w 0x273a3ebc50309b9 0x65a42bc0311a92 0x26745d9831f1336 0x1206240899e90eb)))) (q (q (q (w 0x16ac50986650a85 0xe9c16385170e8a 0x1bcc3b483d49103 0x7cc61f86cf06c6) (w 0x135439a83a71042 0x2ecc6a78c488d9f 0x2da441846f3840a 0x220e52f88308ed3)) (q (w 0x1e3c5e88675133d 0x20ba46bc2910c3e 0x23c641a882d0702 0x137441586ff088d) (w 0x1544579835f1196 0x2fec4ef887708b6 0x1cd413381e5104e 0x135431a86b7128e))) (q (q (w 0x1a2c3468833105e 0x1f9408e82c70976 0x59c34388350656 0x1822223c7cb1546) (w 0x133c31a80670ef6 0x153c204858a8c13 0x1ce417688008b17 0xcac3f2811d1062)) (q (w 0x1f2c5518687106a 0x1a2c5514447888e 0x16246b986508dff 0x278434884450dfa) (w 0x35b4170800f1b5e 0xc7413382c1058a 0x20040628af3006e 0x59c25d82ed0932)))))) (q (q (q (q (q (w 0x1a8444b84471026 0xc94267875309aa 0x24b45528441065e 0x20d43e582c70a12) (w 0x20aa197caa30d0e 0x20b431289451a72 0x17341d285d30be6 0x7ec220832f07a2)) (q (w 0x2a8c3438835154a 0x142449684cf0ea6 0x4ce3e58133058e 0x277c5798d2f063d) (w 0x4cc41384bb065f 0x2a8c37f883302ce 0xc9441784471026 0x204c19781668267))) (q (q (w 0x17e2197c4a1088e 0xb846d7874d0706 0xb14327864d0432 0x31418e82670582) (w 0x119c17684991002 0xcbc4138aa50882 0xc9419681330942 0x1a1c41a86ff1066)) (q (w 0x1a8422388131546 0x133c3bd875309aa 0x1f2c4178509125a 0x34245794133858e) (w 0x16f210cc9df08b6 0x11041d08a51114e 0x47c55281fb0dd6 0x59c25d8219104e)))) (q (q (q (w 0x142449684471026 0x19bc2e089ad105a 0x20bc267877b0266 0x1a1c41a82c70f96) (w 0xd1441341339546 0x20d409984e509e2 0x1f943e58aa30d0e 0x204a099caa30d1a)) (q (w 0x89c0a64219888e 0x275441742298452 0x2af431f8d38865b 0x9cc11c84c2865f) (w 0x20c21a2c34d0f8e 0x32ec3f9434d9252 0xf4622d8830874b 0x20c2141c2831061))) (q (q (w 0x18fc4184287850e 0x111e31e8830888b 0x20c222dc61f1061 0x156c41844678c3a) (w 0x162630386428ab7 0x15822fcc88b1061 0x186c41845618c0e 0x185630a88308c37)) (q (w 0x118a14ac6070529 0x1c8c41844638c0e 0x114622888308c3b 0x20c222ac4551061) (w 0x117c418446188c2 0x186630c883088bf 0x1902146c28d1061 0x18dc418461f8c0e))))) (q (q (q (q (w 0xa4614888308c6f 0x20c2147c28f1061 0x181c2af463d938a 0x18fe45388308abf) (w 0x20c2320ca3b1061 0x181c55a4643957a 0x18ee31d88308c9b 0x20c2327cab71061)) (q (w 0x2abc41846eb9136 0x1c8e3c788308dff 0x20c23a6cb5f1061 0x181c57d478f957e) (w 0x222e5c6883090ef 0x20c244bcb731061 0x181c589489b97fa 0x23fe54d8830914f))) (q (q (w 0x2ffa31cc6391061 0x2f4441849158c0e 0x191e3238830923b 0x20c2494cd051061) (w 0x2fc4418475d8eba 0x24ce69788309257 0x20c24a0c9df1061 0x300441849a99a96)) (q (w 0x27165778830935b 0x20c24eaca671061 0x32d441849dd958e 0x230630388c093bf) (w 0x20c23a8c6070ea1 0x136441849e19a72 0x1df6303877c89b3 0x20c229dc53b1061)))) (q (q (q (w 0x181c15849e79656 0x116622c88308563 0x1eda46ec8dd1061 0xc441847b78c0e) (w 0x1f6e3ed88308063 0x20c2501cabb1061 0x4b44184a1b95fa 0x21864308830825b)) (q (w 0x20c24a3c9471061 0x181c15549d993b2 0x24be49788308557 0xd2251dcc4d1061) (w 0x88441843498c0e 0x9fe303827e8443 0x2dd252fc60715d1 0x181c1e34a658c0e))) (q (q (w 0x61e3038186878f 0x20c2518c6071461 0x23244184a6796ba 0x295e52b88309193) (w 0x20c2244c4891061 0x29ac41846238c46 0x19fe33f883094d7 0x2a424fbc9f71061)) (q (w 0x2a9c4184a8f8c0e 0x29de53b88309523 0x2652530ca611061 0x1db441849958c0e) (w 0x192e32588308edb 0x4f232cc6591061 0x181c06a413d8c0e 0x1536303854c81ab))))))))) (q (q (q (q (q (q (q (q (w 0x20c2303c8571061 0x4cc418485791ae 0xcbe19788308267 0x209a418c65f170d) (w 0x274214bc82b052e 0x13c413148d794ca 0xf441e54263858e 0x4ec15980c293a3)) (q (w 0x126405781090906 0x2fd4148891d08be 0x2e4c3cc40af81ca 0x1e52061c9cb02c6) (w 0x1b2451284091262 0x204c41a882f04ca 0x64c123882d0186 0x16a41894109832a))) (q (q (w 0x48609084f10656 0x102420a8c051049 0x5e416788290576 0x23f409087cb02be) (w 0x142438f877b0e32 0x204c63384cf0a2a 0x9643cd813b8186 0x30c63388270212)) (q (w 0x14a2084c82d106a 0xa4606282730d12 0x1a2412289591355 0x31440982911266) (w 0x319c26a86a101ba 0x288409f42918186 0x2094148882f04ca 0x64c0ca8109010a)))) (q (q (q (w 0x20b4061883518ce 0xa444174109848e 0x319c0428825082e 0x4fe123882d0186) (w 0x1e6c09f813b104d 0x20b441a8109094e 0x20bc2e185308213 0x256431e8689104e)) (q (w 0x1a8416282c304e6 0x6643b9882509aa 0x90412181e5008e 0x319c06280dd0212) (w 0x20b40618813106a 0x3604004410982c6 0x426061810912f2 0x149209dc45d17d1))) (q (q (w 0x138c2de84790a92 0x1c4c41383c509be 0x30c40988350f96 0x307c26f413f840e) (w 0xe1c4124291878a 0x258c15d84a1082a 0x20a41488827059e 0x4fc51281790f36)) (q (w 0x57c1038003106a 0x1b8c36f88f911fa 0x9cc0b180c5058a 0x125c0cc80c31026) (w 0x156c2fd413f9396 0x319c08489cb027e 0xc5e141098186 0x1dcc71f8008827f))))) (q (q (q (q (w 0xb3e34189588523 0x35e2189c273098d 0x20f4195c5170aa6 0x33621c3c2c71076) (w 0x9cc13f44158afe 0x381c40044839002 0x22da28bc82b105a 0x35a4296452584e6)) (q (w 0x14b628a871911f2 0x153a2a4c4fb055d 0x89c19f45a99916 0x15403f89688dc7) (w 0x2c42389c02f175e 0x156c0f0477383c2 0x1996332856e8f2b 0x100c2eb8cf50c09))) (q (q (w 0x76c41345d7885e 0xb0400982be83b7 0x68457087ec8027 0xe6c24a42c18332) (w 0x21121cdc089143a 0x19120b5c7cf02d6 0x2a44d646458fae 0x1f3e44d87998e96)) (q (w 0x12923ebc2c70285 0x29414a44a58d3a 0xaa618e814b0552 0x216244dc2c71249) (w 0x13c431047778eee 0x247641a88270f96 0x65a478c8f11065 0x24fc41a49259962)))) (q (q (q (w 0x24fe2e1832a9267 0x44b1c0ef151d 0xac607782b092d3 0x5a247dc8fb0575) (w 0x1ae24d5c1650292 0x1e7c3da46b98256 0x61c50b8a908f3f 0x1ae635c8a1e830f)) (q (w 0x2412496c92d13e9 0x22140a7818b08fa 0xbe413e87c909ca 0xc64413892d0882) (w 0x1e7c4c24885864a 0x344434687508f3f 0x19840cb826500fa 0xc646868a311336))) (q (q (w 0x114442879f0442 0xb2c202899d0b3e 0x250c1208245059a 0x1f4400483c1008e) (w 0x37143fc80ab091e 0x101c1d080e1058e 0xb2e1fa80c50fca 0xc6624787d1171d)) (q (w 0xc8c40986b9104d 0x10b451182c9018a 0x3843f28441080a 0xc641e082cb0742) (w 0x101c18c8047080e 0x46c2be822c8593 0x402486830cc2 0x1d4c3b18613129a)))))) (q (q (q (q (q (w 0x99c26784d50a3e 0x314163818705a2 0x102424787d10882 0xf1a08dc47b08a2) (w 0x216442a88510afe 0x664539866100fa 0x3884275881885a3 0x209c0a186b904fa)) (q (w 0x1d7c3a986bd0dc2 0x212c35c881e8287 0x1a0c1918143045a 0xb444608b390afa) (w 0x314163811b059a 0x102424787d10882 0x288c228856108f6 0x10b4468842f0852))) (q (q (w 0xe8407087e5080a 0xf0c1e082cb0592 0x1f440048407008e 0x52208dc0ab091e) (w 0x8b62038143808a 0xb2642286b91031 0x1f02165c1810285 0x124c08d42d182fe)) (q (w 0x10240ad85e68237 0xc6626787530856 0x381c3d243c7858e 0x204a23dc7970f46) (w 0xe8447d459f9266 0x7c3aa84070812 0x114424985728cc3 0x187630e845a8dc3)))) (q (q (q (w 0x1d4606f8a4b080d 0x351a3aac4930156 0xb8c0b98d450f12 0x78c62c819685c7) (w 0xb8c4e2826105fe 0x13ac330475f8d06 0x26646a38db90f2f 0x1e7e3fc81730e66)) (q (w 0x98417f81e30635 0x1d7c17185b50c36 0x3143fc879f0d06 0x16ec00b86e10882) (w 0x261c2048407003a 0x124c15a835d072a 0x1d54078896108a2 0x18720f1c0ab0236))) (q (q (w 0x90c2d284770526 0x11444b089871756 0x205c02f891a84c3 0x1a9471084eb09ee) (w 0x147c29f846d1b96 0x984399856f0a2a 0x5cc06282c710d2 0x1024203801d0dc2)) (q (w 0x124c15a835d06fa 0x78c63f896108a2 0x2ac08d875501e2 0xb243e4852a80bf) (w 0x62c5eb87590fca 0x5cc22080c518fe 0x1a141d080f10006 0x329c330418b8156))))) (q (q (q (q (w 0x26620f1c7eb0fd2 0x78c27c8db90f2e 0x256c342818b0ff2 0x5cc4b084070812) (w 0x46c22082c701e2 0x11e423e835b0156 0x123c249805f0c9a 0x62e24980ab0ea2)) (q (w 0x1f22130c0ab110d 0xa5428f8321029e 0x33a44b88231032a 0x205a118c55f0b72) (w 0x1e5c27b87b90956 0x147c2b7853f1c42 0xb2400580c5058e 0x12943e242c9818a))) (q (q (w 0xb8e29f88a909d2 0x92c124826b031d 0x30a43b28bad0d6a 0x9f4171880710aa) (w 0x1b9401d8827068e 0x134c28f87190daa 0xb2463f87f90a2a 0x9f600580c5058e)) (q (w 0x211c432879710a1 0xb1c11881e504fa 0x193423c847d018a 0x25842178409091e) (w 0x124c20383a10316 0x46c13080f103c6 0x8c6220805f0156 0x147c1a3803b05c5)))) (q (q (q (w 0x31400582c70cc2 0x17ca13ec4091052 0x133c2a187530cca 0x9f44258845109e) (w 0x303c2bc85510afa 0x110416381e30462 0x10bc2048b9100be 0x101c1d0818b12c2)) (q (w 0x2ac08d826101e2 0x25c3f2418b8926 0x14fc04b83a483c7 0x62c3418829058e) (w 0x98407889610812 0x17e02f80ab0236 0x2ac02f88871445 0x124c4c88493131e))) (q (q (w 0x150c5f087a880bf 0x11ec2a984150afa 0x135439a80630f4a 0x1b940d089090342) (w 0x36dc44687f709a6 0x123c22080c50ff2 0x62e4c985b0812f 0x4bc34e84f51349)) (q (w 0x62c3d2886710a6 0x1c7c309827504e6 0x1d0c26a8763099e 0x147c01d890d0a12) (w 0x31400580df02e6 0x241638561181e 0x110416380971002 0xdf41d084c90156))))))) (q (q (q (q (q (q (w 0x303c22783b306ba 0x158445f83c11722 0xc0c1e8811b00be 0x124c2b9844f0926) (w 0x297c3f14097889e 0x184c2d8827303ca 0x14244a587630e86 0x1f843f787ed09aa)) (q (w 0xf045c88c0f012e 0xf442b088bf0742 0x46c0558441058e 0x124c5e5409780be) (w 0x5ce5548244825f 0x62e40286b90ffd 0x304c53f8aa90481 0x2aa45e042318ac2))) (q (q (w 0x8c611881c104c3 0x70213ec7c90a3d 0x70600e89151826 0xb440e08aa304f9) (w 0x3c4202823112b6 0x3141638be7003a 0x158405587e50236 0x193423c847d00be)) (q (w 0x70604b848f0926 0x8c60b281431545 0x9f63ad82d10e49 0x5ac11d834518d1) (w 0x594400822d0f92 0x1a9438c82c704fa 0x3c40b987f90a2a 0x110406282c70006)))) (q (q (q (w 0x11e423e80ab0fca 0x25c24784930c9a 0x3c608d805f0382 0x123c249825f0c99) (w 0x25c078805f02d7 0x17c04b816a81e3 0x101c0238a5e82d7 0x46c05580f102d6)) (q (w 0x1f3414d40f18926 0x1fe43fb806300de 0xc1401b82c71216 0xb1c269851f0dca) (w 0x2ce430d832282d7 0x101c5488047072a 0x3142b9816b080a 0x3c422887e5091e))) (q (q (w 0x37ba0b5c11b0926 0x9843fc417381fa 0xb1c28a86a50eb6 0xc3441041c18006) (w 0x1b941628813105a 0x2ce42a8851f09a6 0xe841ca81990316 0xb1c2038397030e)) (q (w 0x114446881c10882 0x123c062816b080a 0x3c43f2805f012e 0x30d20b5c11b0926) (w 0x5ac078845111a2 0x1146f1835c81e3 0x10120b5c89d076e 0x5aa078c49301e2))))) (q (q (q (q (w 0x17c097416b91a2 0x101202fc0f1012e 0x17c2498bcb0e2e 0x15c4d58984812f) (w 0x27b4216824503fa 0x234c482847d084a 0x101415a84071322 0x56c3518db680af)) (q (w 0x10ac2168409058e 0xc62078c5790afa 0x15c3fc80f10d16 0xb1c5c88097080a) (w 0x15e02f8493018a 0x1fe42b08c13078d 0x10144828451131e 0xc02f84930d16))) (q (q (w 0x2f0204bc11b00ae 0x11442b0868b1182 0x101402389050856 0xc04b898f080e) (w 0x46c249805f00ae 0x15a02fc9b500af 0x124c202409782be 0x3b402b405f80be)) (q (w 0x46e02f882881e3 0x101420486890ef1 0x4be02b811b0926 0x56e02b80eb171d) (w 0x209c4ac8a1519d9 0x62e22080c50586 0x20040c581a11055 0xb1c06c84d50d42)))) (q (q (q (w 0x62e02b80eb01e2 0xe54148892702bd 0xb0a0e0cb391826 0x53c4d784e50dba) (w 0xbec49c899b1872 0x11dc132818d1002 0xb1c148899d02be 0x1de20c6c4510812)) (q (w 0x6340dd81d11872 0x18542288a910e92 0x10240cc81c10ac2 0x3140c58931030e) (w 0x3ac078805f0156 0x11c02b815b091e 0xf041e183b7008a 0x4bc08d83a102b6))) (q (q (w 0x21604287f880bf 0x101c02b80dd00bd 0x59404b40578926 0x12dc3b8405780ae) (w 0x15c5c1405f8922 0x3ae02b8494812f 0xc2078c04312a1 0x24ec0a6411b88c6)) (q (w 0x143408d405180a2 0x154422d412f86b6 0x345421f415b8b5a 0x388a0c3c19505de) (w 0x1e120c5ca8d00ae 0x45a0c6cc890c06 0x12141404117917a 0x193c38d892906ba)))))) (q (q (q (q (q (w 0xdcc08b41958ab6 0x15b208bc3bf0316 0xad425e41bb97b2 0x1dc20e0c18b06e6) (w 0x23540cb41d186ea 0x1e5410289c518b2 0x2b4c4e441fd8ab6 0x8ee22a8a66845b)) (q (w 0x97e0c5887f1205 0xdcc0c584b30ee1 0x61c0d6819684c3 0x1a3432a8be6830f) (w 0x6b600185bb0ab6 0x22e41ab88ad11fd 0x1a2c34385fb0b46 0x16ec37581d50d1a))) (q (q (w 0x6b60d6855b180e 0x1a2c44583590c85 0x31ec6f085db0bbe 0x1bac0ea855b08ce) (w 0x996228834d0b76 0x1664166867108b5 0x9941ae8cb9093a 0x156c1a68c2f0cfe)) (q (w 0x9960d686eb0b76 0x32e42d1835711fd 0xa0c4ea89dd0e46 0x994023878f1412) (w 0x16ec37581d50ab6 0x2df45f341ad835a 0x1a340d685bb0ab6 0x30bc60841ad8d16)))) (q (q (q (w 0x11440eac1ad0ab6 0xb343b9892a84cb 0x64424c8ce10b46 0x19fc1a6868d0bd6) (w 0x7543918359185e 0x996132868b0ab6 0x346412081911959 0x994147868d0bd6)) (q (w 0x1c8c1ac8c2f069a 0x1a1c345855b03aa 0x99622f800883ab 0x6b4345864306f2) (w 0x7543c780470d0e 0x32bc4928a4684fb 0x24345828f0512 0x2a1c34683770c7e))) (q (q (w 0x9f41ac835b0e46 0x6b42ad878f008e 0x1a3447f427d83aa 0x16cc343835b0523) (w 0x2c4214dc1d504fa 0xb262ad81930506 0xb2450481af0525 0x32da0d7c55b1476)) (q (w 0xe3c2d181df0326 0x32b20efc55b035e 0x77c32389df0326 0x117c00485fb0412) (w 0x1a2c321849306f2 0x6b42ad835d0bb2 0x75413e85b30d0e 0xd5c14841ad8536))))) (q (q (q (q (w 0x75413e85b30d0e 0x10c35741ad835a 0x77e0a98db483ab 0x208213ec0c71a0d) (w 0xa462d282c7121a 0x126a14dc18b1879 0x159c309835f0882 0x289c2ca85788593)) (q (w 0x29441bc8ae51722 0xb8e26b89d2859b 0x2d217dc3bf0c79 0x11e44e940b588a6) (w 0x5b43f242ff8a36 0x25f20b6c7b50f36 0x209c41a882d0c4e 0xe6459c43039066))) (q (q (w 0x39c37a43198316 0xd7433f8ac08637 0x126457282648643 0x209c679878a84cb) (w 0x58461a43779052 0xe841bb816507ca 0x6b444585d90f1e 0xf4432f888b0d0a)) (q (w 0x16ec24f80190882 0x29ac250867f0dd6 0x660018ae506f2 0x1a146578cc719c5) (w 0x14fc276858e82c3 0x1a14657437787ee 0x165c6b5439986ae 0x28ec1cc8ce3032e)))) (q (q (q (w 0x14ec63d828902c2 0x1a0c004845f0c46 0x30bc2ee878f077a 0x156c31d832106ae) (w 0x29dc32141618032 0xa262ad800708be 0x6be14988b5035d 0x6bc32381931c1d)) (q (w 0xd5c61783e3040e 0x156c49584510642 0x64e00c82890012 0x19fc19084510931) (w 0xf8c7128192835f 0x6bc2ad85d90012 0x30f20c9c0190512 0x29b43fc8193119e))) (q (q (w 0x11c103878f07d2 0x30bc00c82890012 0x30f20c9c55b035e 0x81c46187f902c6) (w 0x6be2ad81af185e 0x24132845f0cb1 0x58400c8193035e 0x195430d849e82c3)) (q (w 0x19420c9cae506f2 0x6be2c2856706fe 0x2782132c35f1291 0x116a144c32f088e) (w 0x1752190c2670c4a 0xfdc207806b0dda 0xf52197c2c70a7e 0xb1c29a85d506fe)))))))) (q (q (q (q (q (q (q (w 0x181434285e88733 0x2b121d2c19104ae 0x234453643b79842 0x741bc85ba8783) (w 0xb1c50a40198032 0xf1e1b98b7c803b 0x6043ea81dd0229 0x30920eec0b10976)) (q (w 0x30921f1c2090ab6 0x8cc4b3440f8412 0x119e06b89d2888f 0xfda23cc55310cd) (w 0x3940b043f7858e 0x23c389808c88f7 0x134202cc42d00b2 0xe445cc4491858e))) (q (q (w 0xce3ea81dd0066 0x35c24c449b81ae 0x12ae22f89b2894b 0xafa161c2c70585) (w 0xb1c16242bf858e 0x11fe163847e858b 0x131a267c2c71485 0xb1c3c144c7858e)) (q (w 0x134e16384d489a3 0x147a26ac2c71425 0xb1c4c044e9858e 0x13d6163854089db) (w 0x150a1a1c2c70685 0xb1c2b744f9858e 0x145616385d28a13 0x105a28dc2c70c41)))) (q (q (q (w 0xb1c3644417858e 0x14ae16387148a3f 0x1c82293c2c70a4d 0xb1c2384535858e) (w 0x14ee163873a88e3 0x1dfa29fc2c70e81 0xb1c3c34541858e 0x159e1638da48a87)) (q (w 0x275a033c2c700cd 0xb1c4b6456d858e 0x15ce16388208adf 0x1842298c2c70a61) (w 0xb1c2a24579858e 0x161616386a28a8b 0x10421a3c2c7068d 0xb1c3044411858e))) (q (q (w 0x9a616382688b2b 0x132a2ccc2c71441 0xb1c0e544cb858e 0x168e16386ce8397) (w 0xe021eac2c707a9 0xb1c48e4381858e 0x152616385488b5b 0xaba2d9c2c7127d)) (q (w 0xb1c18942af858e 0x14b6163852c8627 0x130a195c2c70655 0xb1c47844c3858e) (w 0x4e16380128b6b 0xc0a2ddc2c70cc9 0xb1c1bb4303858e 0x69437282c2858f))))) (q (q (q (q (w 0x6e640687f90372 0x422176c15305d9 0xe4404441098572 0x16862d085e286ef) (w 0x20020dfc191037d 0x25222e9c8130e72 0x30fa2edc53b15b2 0xe9c67885ab042e)) (q (w 0x177e4c187f8842f 0x1a240c884b10b41 0x362c4818a930416 0xed41ab84210bb2) (w 0x1d4c2b285f48323 0x1fe2105c0f90a56 0x1d407d442198ba 0x8fe68c823e8963))) (q (q (w 0x238a2d0c1d7032d 0x15440dd45e38aa2 0x277a0ddc2070bf6 0x6ec004828f0bc6) (w 0xa3e1d58b6e8377 0xeae25380bb0d5d 0x876194821d0cdd 0x24aa2f1c9e91059)) (q (w 0xcec04045e98ab6 0x692040c2f1094e 0x31416242f18dca 0x72e0e5832a8bd7) (w 0x6fe10781bf1305 0x3722107c1990685 0x39409d4603840e 0x308c33b8c0c8277)))) (q (q (q (w 0x180e5688603078a 0x300a304c5650c1d 0x49434e42a5854a 0x1a6a308c12900e2) (w 0x4ac40940c7818e 0x1a442ea412b904e 0xfbc008837f0c37 0x18760358125099a)) (q (w 0x246a310c4eb0ad9 0x1ac376832f0946 0x9461288c348c77 0x18f606f8025132d) (w 0xb0a31fc4eb0a35 0x4c43e546438342 0x191e61482c28263 0x1c02327cc290985))) (q (q (w 0xd146e746558d2a 0x30431884988cb3 0x11fc4578d288183 0x197e06282c28c63) (w 0xb122edc1a10bb6 0x361c30746618332 0x17c0c5466588ea 0x37c015405f9186)) (q (w 0xfac043402b897e 0x1e9c584408f811e 0x19c63008a231546 0x59c1b880df1731) (w 0x18043388505139e 0x5b46ea89c88ce3 0x153c25d81670cff 0x1a5630081650ce2)))))) (q (q (q (q (q (w 0x65c02a87930a25 0x9e013808d0452 0x59c0b680550d2a 0x5942a784bb1392) (w 0x227a114c6710c02 0x9455181651baa 0x18041148a23186a 0x65c1b8896a8a27)) (q (w 0x19c602a805306ba 0x44c08c80bd0112 0x37c01285130c7a 0x8a45118aa3186a) (w 0x2eba114c60102ca 0x255c61a854f0f4e 0x2eba289c60102ca 0x288c0b6854f141e))) (q (q (w 0x144e30081650a26 0xe7c4b0854d0c0d 0x2ebc57583710052 0x288c0b6854f0a22) (w 0x8a4300800502ca 0x2ebc0a0802a8053 0x2f4338402b8a9e 0x9431e81190226)) (q (w 0xa406f802b186a 0xa630081650a26 0x5a406f80250181 0x140b2802902ce) (w 0x946ea40298c02 0x12ec44f8aa3186a 0xae014860102ca 0x594511867f0051)))) (q (q (q (w 0x9c300802b02ce 0x5b44e48cfb00aa 0xa40158a2302ce 0x30d2013c60102ca) (w 0x6c300816d1732 0x22ec6454029802e 0x5c01480251446 0x5e01386010036)) (q (w 0xfbc081815501b5 0x2a1c51787090e32 0x2b9424e855f06be 0x110401384090c02) (w 0x2434440401b94a2 0x15844898827105a 0x13e431388328053 0x6c01487bd0aa2))) (q (q (w 0x113c228847d02a2 0x209441a8a510882 0x10e45d784b30d0e 0x10d46458431085a) (w 0x5940b3816d0d16 0x381200dc0270c02 0xa6121824503ae 0x4645cc80210e3a)) (q (w 0x2f46458905132e 0x59425d80df0226 0x180400d8027002e 0x6c06f84bb0182) (w 0x6e00b800502ca 0x162430c82d905f9 0x371a015c67d0d06 0x20b401588350a3e))))) (q (q (q (q (w 0x355470282270bc2 0xa412381d70ff2 0xf9401083e9011e 0x294424e835d025e) (w 0x10dc46888250f4e 0x18f408c8113017a 0x9c204800502ca 0x37c61a8aa3002e)) (q (w 0xae300801b1446 0x2a8c0b2810d0291 0x9c44f83eb10fe 0x6c3008a230056) (w 0x30d40b2808e8183 0x40c0e780228207 0x10dc347833d032e 0x59408880bb186a))) (q (q (w 0x20ba081ca231546 0x18545be882b04de 0x40c33e86250b12 0x123406081110176) (w 0x37c551801702ca 0xfa4419887f0942 0x12dc21b868f113e 0xac2608027186a)) (q (w 0x30600d86011446 0x19f43128899105d 0xfa441984a10812 0x91c43f84c10d1e) (w 0x59444f8017011e 0x30424f83791056 0xac25b843701be 0x180400d8c351446)))) (q (q (q (w 0x9546da40c1804e 0x59408880bb032e 0x40e61a8aa31446 0xcf408182ad0b41) (w 0x594347808f0182 0x130406f8aa3002e 0x30d425b88d1086e 0x6c511802b113e)) (q (w 0xeaa00bc0270c02 0x7944af830f064a 0x1a9c61e87f91472 0x204c0b28273034a) (w 0x2a8c00b80090096 0x6e61a8a23005e 0x200407088e70111 0xbc02581650036))) (q (q (w 0x295c61a8a231612 0x5c00484df17de 0x227c506401b9546 0x6c06b80b11612) (w 0x2a8c51184df0a1a 0x191441a401b986a 0xb04261402788ba 0x384400807504e6)) (q (w 0x75c3fc8119018a 0x65c0178087094e 0x37742b0889f06ba 0xa0405d80bd104a) (w 0x8c45f783c50776 0x20d4004850f0096 0x288c00b8165004e 0x6c4098c351546))))))) (q (q (q (q (q (w 0x53405d86e2804f 0x1252015c04b05a2 0x21c1c5802b09ae 0x227c1ae802f0112) (w 0x59402583bb1bd2 0x198c61a8aa31446 0x2c2401787ae811f 0xa9c45140c18a1a)) (q (w 0x11744d980c10296 0x59404780090162 0x30d45518a23002e 0x6e00d80270cc6) (w 0x1c72013c0170011 0xcfc2ba80e119f2 0xe541c588e70dc6 0x322c05d843d029a))) (q (q (w 0x113c16583df008a 0x153c34384dd09be 0xa042b080170976 0x141456881650d1a) (w 0x11600d802717de 0x5243d6847d09b9 0x9c022816d0096 0x86400d81650a0a)) (q (w 0x59c25d84a4804f 0x9c22e89fb08ba 0x62a00dca4d0036 0x76401a40278942) (w 0x1fe201ac089011a 0x1b8c02640459876 0x5340a482b3067e 0x29340b3804b02ca)))) (q (q (q (w 0x29340b386870a22 0x2f4168404d9916 0x8640268c8b0a22 0x293410c404d949a) (w 0x27243e18008811f 0x30621880171916 0x320405b84451145 0x114424c8a8b0012)) (q (w 0xc464589c90d0e 0x10c400d801702ca 0x52a06fc04d011e 0x2ebc39c80b7064a) (w 0x204c09580091916 0x10d400d81650fca 0x5c52680c11002 0x136026808f01be))) (q (q (w 0x35c3ea81dd0695 0x23e25d801702ca 0x136526804d1481 0x3852049c0930fa9) (w 0xf5441640b7867a 0x20c17b8cce8183 0x3f40a44083894e 0x288c0b28083010e)) (q (w 0x20e61a8aa30096 0x1fc1ae83e70291 0x35c0b287d5141a 0xfac0a4407f8162) (w 0x2c403f889f10fe 0x30d45518a2302ca 0x162203fca4d009a 0xc940a5867d0176))))) (q (w 0x29e427585d3106a 0x2a8c0b28a6509a2 0x6c0958829104e 0x130425f84a10fca) (w 0x36d206fca4d1446 0x2ec0858a49094e 0x12c51181650296 0x81cc351546))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9150666050926625734753),(9,767611684168065468537604784168),(11,1105953),(12,129208119517298),(13,14698364961),(14,563003285842837578),(19,15503843417),(20,101716906598566),(21,5111711969959087994300275054747787),(24,121510666289266),(25,4564076999281422881024415974424710),(26,62871522038249713900290182),(28,4612122900030191558685),(34,11678236751),(36,1121499123834839191),(38,1013424828949413921),(39,936862535705043083),(40,7564011840420088881291),(43,14161666199),(44,8301967166263631487121),(45,1035928528602734689),(47,15503843481),(48,8486497689285307252936),(51,50583642456090),(62,1117019163707097185),(63,7822360852837151432737),(64,42041298014323205693955144838523133985),(65,41376765173315631509659709483498168353),(66,120410416078894),(69,109412029908202684592807978),(71,68009788799494965672673313),(73,76472527804727400137384081),(74,309514329630138465305336471574),(75,118761148981399),(78,34456525938062699905761286),(87,102815008710770),(89,5111702066741042059649330818760851),(90,959364587433672851),(91,139100905865373),(96,1053892345953116230),(97,12550791327),(99,14942002325038624227334),(104,6789108968389117878408),(105,131955220553809),(106,127005874872366),(108,1035927981262946350),(109,12766200861180406939674),(111,2631792862985546383480082205076001129690161185),(113,3911088088881178435656),(116,453139555803097756709925568650),(117,118761148956823),(120,9298240006266356342923),(124,413),(125,15503646766),(128,132505043869767),(129,554663636526743940637297565729),(132,9298199440881474789408),(135,126458669998286),(139,1085496718316495055),(141,8154442781860782784658),(144,940939013525403961419945697309),(149,119859249930267),(150,846779546028277874),(152,47152719195987748139262007),(153,86871888511009),(155,12765583798204147130397),(156,8855446083207043825808),(157,127008291152019),(158,1040455223813054579),(159,1058472368484507787),(161,8117481711128026448011),(168,623994324093756131316914692244),(171,14094090329),(173,109416789487935323655462954),(174,87421711728785),(176,129208119640178),(179,86871888822305),(180,86871888756769),(181,64080706283422559432220811),(182,86871620321313),(183,69519064483545852848431127),(184,12987016787981636984849),(185,515031419168469552435939123339),(189,15100797081),(190,15100797073),(195,1121499123834781831),(196,123323420671523352985853984),(197,15503917263),(198,1085494517682266247),(199,222104838832168),(200,8892389103253648261294),(201,8855477585310865481842),(202,1085496718316494962),(206,13208413748962376736809),(207,37782879731931553494065183),(210,432),(214,1058472921126355058),(215,113652235457531251960594505),(216,118761349963800),(220,72544035498902454085812246),(221,487326225143270573368440585041513938739270),(222,1058470171944280203),(223,579425458483194356601214550150),(224,16711999695),(229,307043890308155370335036063782),(230,1612345298024603689),(232,119311240388743),(233,1585320401323098144),(234,56825823015510043947835531),(237,119857236893723),(239,13825851423),(240,9298240006267967332527),(241,74962071605563656122556513),(244,32340684347767820887670790),(250,32038452888361113923944458),(253,1558296054712582170),(254,8855495628299160641650),(261,34156139364758386114945066),(263,752164366870962246),(264,9298240006267967193133),(267,60149737269758787654810196241998233606),(268,102265185861665),(270,114859537981668596111482906),(271,7505387883296789250697935456788507),(272,102816619053134),(274,1080994218401956027),(277,129208119910446),(278,1058469622054510790),(280,67707963380129261694312481),(285,1121520566727778418),(287,76171182131347187582714022),(294,13893034119),(296,8264938578374802260001),(297,8892172917275381571719),(303,127008425763018),(304,15503990991),(305,4612167953620597448730),(306,13208765039629923311654),(308,37783101309035419481268255),(311,544999334170386520),(316,17531416866987303042629638),(318,1841989291702673418),(319,1053968764427460658),(320,14765744242),(321,100617462112370),(323,102816485367922),(324,9150643533480057020530),(325,13356357008817132494946),(326,102816619585650),(327,13355924648407215857675),(328,1035891143395065898),(330,819754100241612915),(331,109416273159295822887477290),(333,127008089817135),(336,931043344219167655751412547668),(338,1040432131384664214),(340,66497856896849516015362163),(341,75264192533139554221342835),(343,4612231017210392829981),(344,981898530502271091),(346,13893214406),(347,886401642377635721902182293551),(349,1585320401323032608),(351,1396146674501828646),(353,1396146674501730326),(354,1396146124410372118),(355,72543592885088743304986653),(356,7505377983706775189520537713655858),(358,596756922371557330865792041095),(359,139100435972153),(360,8117274541696272703627),(361,132506654728361),(362,1585320401323098192),(369,995415927863992470),(370,4464512927989814886425),(371,4787230566592869173743951543910560),(372,2103172047373022330904),(373,4427475311459307946008),(374,100615783194655),(376,311),(380,1558295504352788506),(381,129207314800754),(383,9298167940976811278486),(384,4206235996809310306327),(385,76171477274744365234659425),(391,1414163272303001642),(392,1414163272303001626),(393,517946396499173398),(394,1414162721943142426),(396,127008761307337),(397,1040451924338860179),(400,124252666609715),(405,517973337956999210),(406,13208949747138566045766),(407,240187873930742777726315520023),(409,138548934877277),(416,986401031759044747),(417,517972787932479526),(418,4243016879570935824406),(419,409868250168680467),(420,1058448728984215667),(422,1062978720179241074),(423,10551803352778528759833),(424,4243188036147985244189),(426,4427619444241717592088),(435,100957333674368742474727496),(437,1121523315976560841),(443,7674750867600420511884),(448,4612231017211802509372),(451,70730646877534465519370282),(454,121510599196879),(455,131957033328807),(459,127007821783240),(460,117269752542751101043810383),(461,63476280280614191078973580),(462,1053962173599563979),(466,72846414752957380297089193),(468,27506161805062804009639954),(470,12765628834200420605963),(471,32039633624114613744893962),(472,67797402372312750923445173886997069834),(475,127007083249814),(480,1058462474557333643),(483,9150666051479267909839),(484,1117019166458962054),(485,1053962723422486666),(488,14698569842),(489,1630361895557636173),(490,481935193277063238),(492,1630361895557537869),(493,3579078221850168524829),(497,76171182131349937166835826),(504,131951059410991),(507,53332488683552),(510,12987588814957059964960),(512,851248505401106459),(518,1837530776011939919),(519,9298240006267967332491),(520,4612194978516896579613),(522,108203325485551235583762470),(523,4612194984014454849553),(528,100617126207534),(537,72845344589573134576918664),(539,132505379938449),(543,1121499123901980838),(547,8486326530504804843567),(552,14295916658),(554,120410819158130),(556,1013424829016227954),(557,134155586650226),(559,14161174642),(560,120410684416114),(561,981901281160478835),(563,995410980061257875),(568,307045703955184262902547415072),(569,15772278874),(570,11437526291494759424041),(571,131953543487632),(572,8855491060922825105507),(573,1058472916696588402),(575,563016481593032760),(576,1135043461982658749),(577,8634112154473709068347),(579,1013430876397371545),(580,1053956124540297330),(584,66528238829624),(587,129204361674891),(589,557138305576345566531099426950),(594,118761349914771),(595,98967926202513),(597,801724856244789362),(599,6936696433977102327948),(600,127005874577439),(606,16711885004),(610,10551803340134145040406),(611,30790016974870),(613,37783396492986988374745143),(615,563003285842886688),(616,508960090381549647),(617,420),(618,481935743771099215),(620,71032878418063696915398770),(624,120410617757789),(628,17594266632214),(630,571996609764109550677930729494),(634,563012083009781840),(636,63779392733266),(638,37480131907821365445066780),(639,104579758174495793293516831),(640,129207717552333),(643,139103053766856),(644,53332488618016),(645,139103993290957),(650,68727262249052),(651,108207494967663784778072111),(652,827043686533867342118183862342),(653,563016481593065532),(654,32438948806682),(655,563012083009585200),(656,940939013525403965817992208413),(657,1504253408134668358),(658,4243233054552609906714),(659,563013731606028348),(660,1116992773346967574),(661,26391433527334),(662,299616249703458678612812840966),(663,103366643671187),(664,486447589735653418),(666,436899196801646618),(669,544997684231733304),(670,3383355),(671,563013732679901276),(672,508960090113040416),(673,544997684231667760),(674,74962256262181963698995232),(676,4612231017210728374301),(685,129208120270962),(687,15436898419),(688,15705333875),(691,1135026959375073312),(694,563016481593196636),(695,563013732679901244),(697,58830449360938),(700,63779392602162),(706,62129386946608),(709,62481180285764706409408955042008801321),(710,931039717331005828323848421448),(711,8855419053355559501905),(712,891425031574052344718489616454),(713,896306371617738378730550288463),(714,37783175028475312430604314),(716,4612194984015663063088),(717,120410416455815),(719,138550948626493),(721,1193230080741448620356065272052773300587347978),(723,1013423729303273619),(724,8302025743848803926161),(726,9298140883638408863804),(729,4612203994514123972650),(730,9298276037814301646908),(733,4612212999513684181024),(744,7707625169460437423097580949741640),(745,837769593967050778),(746,1747449987975569480),(747,5111763977948954719381432126767249),(749,886458764343973439813024407599),(751,1053944578527281198),(753,128655343083563),(754,544759209186050283942687482001),(755,13577920662914648899632),(756,71032915243979706371031154),(757,1396198901304148006),(764,842271545871089778),(765,1135036313881665675),(766,1085496716705276043),(767,1085494518957334663),(769,1080993117883457675),(772,111829918476949987696984103),(773,104576326593708772664172570),(776,1842022280675450907),(779,9298240005718076661856),(781,29319882629919617180581894),(782,6774564996098162299697608412880923),(783,1135043461982355571),(784,4612231017211466883163),(785,124257364500594),(792,767586297574696555677307306039),(794,32989308665882),(795,136905641074802),(796,1121520564580032626),(797,20106541055307373028807192243696033815),(799,4612231017210728636476),(800,1058448729051324530),(801,11437445227251558113302),(803,6288116497256650051988519800659990),(805,1117016967099867250),(806,981903480251269235),(807,569520124632220564321810636822),(810,179771359182854),(812,510087517065877825004153028630),(813,1085496717980688557),(814,1121523314097250473),(815,1396198901371297830),(816,1396207697397170198),(818,4126059831970073725397927969633190445918314540),(819,7018308004812538888719964559761467),(822,1035930730914758803),(828,3473467),(829,616567892894588971334980010152),(832,4612194984015730008106),(840,213856219643910),(841,37783101309053563100954672),(843,218254266155014),(844,213308745809960),(846,224851335921670),(847,224853617901608),(848,3449143),(850,3514655),(851,3547451),(852,481918149437308975),(853,119857237205085),(856,53332220182560),(857,127558852403335),(859,32989308600346),(861,127008761045127),(862,3547423),(863,9298276032309361516649),(864,218256548134952),(865,220455571390504),(866,3187043),(867,3187015),(869,3350823),(870,3186987),(873,3481903),(874,3547439),(876,8486448143090188738710),(881,1135011022429913265),(882,3547447),(883,14765744275),(884,94012271190042),(885,1058473471284658290),(886,1751930493697449994),(887,13872496542762679066649),(888,136355885244595),(889,15772115119),(890,1040451924338589843),(891,3285347),(892,1824026575072108616),(893,27808651491856696322809878),(894,224306009833544),(895,1139527814250438770),(897,544759207414955676838015410315),(899,109412398870107956041179215),(900,3514703),(901,4206235996809310306322),(903,94909975052706117683920943),(904,13356005721448725102666),(908,3514715),(913,124259109585010),(915,129758144512139),(916,14764687443),(917,36573880323514957748928556),(918,871584749913088801011032358944),(921,623989487689330235919275655198),(922,3449191),(923,3481959),(924,517946946456313882),(929,3416427),(930,3481963),(931,7637875372410832879761),(933,124259512238194),(934,136904366006386),(935,83566574952471),(939,112163474841735),(940,1135030266030686301),(942,1099002566443196530),(944,3416435),(945,3449203),(946,11142297321521979711530),(948,102815746908274),(950,9298276030116109803634),(954,563003285842821152),(955,9298276029017134923869),(958,1053968764359983142),(960,8855491084563197567006),(962,127007553347719),(964,409860003831472150),(966,8486515705333084176584),(967,1062978720179503218),(968,9298240005716868702286),(972,124259511984242),(974,1080987069696835665),(976,37783101309053563839307835),(981,11677589535),(982,544757696257672148603311890571),(983,7526992244335807979656),(984,74960116147105199498666038),(985,139102919475357),(987,8523413677836462268531),(991,1040451924406165709),(995,517946396431958042),(999,1017933924792713330),(1000,118761148833927),(1001,12986944727088460570656),(1003,1288047087694594070),(1004,129205167079470),(1005,846779546027999346),(1006,353),(1007,28110587807869520008265734),(1016,9298140911124588765262),(1021,10738720903),(1022,517514552912656480700996878472),(1025,927841589400092719),(1034,4482848325663525781442146834940040),(1048,131957033476273),(1067,1117016964952383602),(1069,129206643695786),(1072,118757927313522),(1079,14020088509751536082989),(1082,12550791338),(1083,1040451375187173491),(1084,1044962120431952007),(1085,102816485187731),(1086,4462667441651496664702395689869452),(1087,14832836817),(1089,1035941174060408946),(1092,8043600154838469697559),(1093,74962256311735308865028210),(1095,7018337715373481954060030612308060),(1096,9150621011629736509529),(1097,9150666047626010296409),(1098,113813212446865),(1099,120960977100914),(1101,623994323983093688972834766890),(1103,14564294809),(1104,13872496542763753201752),(1106,3088695),(1107,6863013045421294633075),(1109,83571004678233),(1112,9298212975317508284491),(1113,3099395317540793450536),(1115,481917599077490714),(1120,9150666051479267827827),(1121,15503843478),(1122,13825605679),(1123,3023159),(1124,9334894770645156020338),(1125,13208413754460270772294),(1126,1058466323519627465),(1127,1499295),(1128,116562259992721),(1131,8043757789075523821683),(1132,14020088512500382261301),(1133,13893156945),(1134,9334894775044410531954),(1135,97318524297328),(1136,138546586230899),(1138,4237642543515028428393852329292736487647207468),(1139,14027399318),(1140,132503701938349),(1141,118761148637319),(1142,88521223381088),(1143,121504357154906),(1145,9150638968851158327395),(1146,1974392),(1147,139100771729565),(1148,3514721),(1150,3416379),(1152,1013431426891784399),(1154,123709286916303),(1155,139102919450829),(1157,1035930730847658123),(1158,128658296430691),(1159,104576031409769848825667615),(1160,9150666050929377599622),(1162,842273197621600371),(1163,14698496147),(1164,3416445),(1165,213310893555784),(1167,842269349062525062),(1168,1035946675645587662),(1169,9150666051479267565703),(1172,134155586986098),(1174,347),(1175,1058472920119394418),(1178,108203104070562660382826534),(1179,1843312),(1182,11409866798),(1184,120411019985010),(1186,15100354663),(1187,563012631691485213),(1188,13208413754460270542886),(1189,8633787858466026315806),(1190,8634112177563386011744),(1191,424),(1193,129204361732241),(1194,14295441555),(1196,136351656902713),(1197,1080987070167130256),(1198,186368428949510),(1199,6494024117452704669832),(1200,13960339591),(1201,837770147750010995),(1202,10671595673),(1204,614090803521065538154591576161),(1207,10671546506),(1209,102816082665617),(1210,17833685210871661313736710),(1211,1918659564040838266886),(1212,1302675),(1213,9298275992726473170974),(1215,13651153631026661179442),(1220,12282224787),(1221,13208332681418425950255),(1222,8265132240304597991457),(1223,129206509420683),(1226,950359589014364275),(1230,11745444009),(1231,1135043461982617789),(1232,109411771653779054783848495),(1233,132505044328583),(1234,12987016787981905428497),(1235,12987016787981637378080),(1236,120410550640754),(1238,14698070130),(1240,481918149437284378),(1241,945853788551544979),(1243,7305658334849832984711),(1244,12765561280206010277919),(1245,111230030490288337657135151),(1246,7464550728467797728579036809797680),(1247,9664323631),(1248,118761148981398),(1249,123708951306390),(1251,13577366650333239574576),(1252,15101272268),(1253,1302666),(1254,116562125750471),(1255,123709890977992),(1256,1053962723153494130),(1260,102816619511922),(1261,1843324),(1264,1099007517198532722),(1265,115462613950599),(1266,945869731268804746),(1267,1017933924591100018),(1269,129755929460842),(1271,1843320),(1272,123703447691379),(1273,7707895048851962056212470370631696),(1274,416),(1275,4685796223563058870448514441199730),(1276,557139818504521028891992793228),(1277,123709756686493),(1278,14094508182),(1279,819734300642893855),(1280,139102919409821),(1281,8338901214297434013810),(1282,12282159242),(1283,14698561741),(1285,106390785351392678063595552),(1286,65289410557456870878118033),(1288,12765556771658379354138),(1292,936836693155217457),(1293,103366643867762),(1294,7674741838960152158348),(1297,123155906756641),(1298,10671595665),(1300,127007687565462),(1301,12765709902292852490266),(1302,886396504000112935318688727112),(1303,428),(1305,1139539913509298381),(1306,13577312604388663763017),(1307,13577312604388730871887),(1308,909820593754480779),(1309,1058473471284396146),(1310,12987052816778052313120),(1311,1062978718434410635),(1312,13825720464),(1314,9298167939323516395550),(1316,8264934065427111280673),(1318,1302561),(1319,8265132223811252477985),(1320,14497235079),(1321,113813010128967),(1322,14765744211),(1324,86441553675610017862246425),(1325,14093590599),(1326,123151476981792),(1327,842273197286113395),(1328,117108257243250),(1329,129207784259659),(1332,1040455772629491847),(1334,129206576603275),(1335,13892198475),(1336,856725842479575808657630912538),(1338,12765561280205473407007),(1341,8670983144970466771151),(1342,1135030266232520905),(1344,8634112156672665083962),(1345,73752592536779443454320793),(1346,8634112154473641828406),(1347,8707921672962785788108),(1348,91277847448039477437923375),(1354,1522279352455815186),(1355,1040455772629549230),(1356,9298240006267967594703),(1358,9298240006267967471818),(1359,111225787599529900205940815),(1360,76171182131347190535807180),(1361,123155906789409),(1364,1053962173465280683),(1365,139103053611165),(1366,824254950284402785),(1368,114852565094406983399596124),(1369,1302681),(1372,136904701657289),(1377,118760544854169),(1380,1842015680384352262),(1381,127006882013353),(1382,224851671531530),(1383,130305953980587),(1384,129207382007947),(1386,120410684342406),(1387,61147003124512628533347499552801423432),(1389,1974396),(1391,1302552),(1393,8855364983771751915550),(1394,127008089751687),(1400,129205234262155),(1401,10268893322),(1403,13577366650333038387277),(1407,14496194583),(1409,14765744203),(1412,121510733349021),(1413,127008089825415),(1418,1085496717980852429),(1421,17531343052985563827470346),(1423,911193692718559914615343013959),(1426,65288746528717261354746001),(1430,106390084321065885076029457),(1431,14698537162),(1434,129207314809039),(1436,127558852821199),(1437,9335110971468507898056),(1438,117108257144966),(1439,13893156939),(1440,15089954596491553226758),(1441,120410080870557),(1442,1040445877025063113),(1443,76473708738656327737770163),(1444,14020088512500852293692),(1446,13356379571894910541922),(1447,3099404326940413845510),(1450,7707625170669437038695704552898632),(1451,121510599155912),(1456,129206509478033),(1462,13892198471),(1464,1040455772629557383),(1469,500916249596007452945182734355896176640080),(1481,1302663),(1484,123708346933398),(1486,14020088505352482938909),(1487,13892763783),(1488,13892837511),(1489,129205167079563),(1492,1842004685268148230),(1495,123709890822301),(1497,12550840490),(1503,13872514559911175979096),(1504,1035927981598785670),(1506,109413152407687),(1508,15100797085),(1509,1053962173465280650),(1511,71032730812578761746538634),(1517,114363102478471),(1519,14564352207),(1520,1121523865061097589),(1521,114363102445643),(1523,118760544723082),(1527,14698537099),(1531,1035943376841785478),(1537,1040432681274695830),(1538,936862534161784971),(1539,8523413684433464967302),(1542,1135039063399309484),(1543,127008761307302),(1544,127007821758663),(1545,8523413689381267292294),(1547,129204025663563),(1548,117581244339748101895807014),(1550,11437499272096421175334),(1557,11585118260682304167978),(1562,123155906691105),(1566,13825720367),(1567,17531121683048928624328710),(1570,1974368),(1571,100616522227758),(1573,986399381686542483),(1590,12322906976431257542726),(1592,10671440006),(1593,100617260753031),(1596,96768768680071),(1597,124258908258418),(1598,2072672),(1600,134154512908402),(1601,1135028616763613340),(1603,7969939295830436675730),(1605,123709286916241),(1606,96768768532615),(1609,132503232192687),(1611,12987016787981905813536),(1612,13577348635934797389872),(1616,12765628834750780792858),(1618,13355929156955920621615),(1619,9298140884736309698590),(1621,1121523315976298665),(1632,129204428857483),(1633,15637799081),(1634,1053962173465305226),(1637,1135030265493815389),(1641,2877899250978227568646),(1643,14698561629),(1645,15772377295),(1647,13356577678601401155626),(1649,8707921672960638042284),(1653,1062942976655351883),(1654,2039932),(1661,123709890961565),(1662,842273747646120104),(1664,9150404784419448447030),(1665,13872496542763753201720),(1669,76171182131344440615600298),(1684,11437499272096421175318),(1686,139100771754162),(1690,8265123242997524987979),(1703,129205167055017),(1710,14496981139),(1712,1837537373954220104),(1715,1085494518957334697),(1717,9150666051479267565734),(1718,1842038771873669164),(1725,74962256293718160435437736),(1726,129207382008015),(1727,36573585112556085078188038),(1729,1058472919918108823),(1734,70730646931628243549544618),(1737,222654258995218),(1749,1135009922515615900),(1750,11812519982),(1751,401447),(1754,13825851550),(1773,103366643785867),(1778,8117490718327281189009),(1783,7674566196924947456136),(1786,940910601039015841510602686524),(1788,9298212975316300472413),(1790,707145415577936006),(1795,108203104088588605979025455),(1797,931005871798913197877985361976),(1798,931005871798895159290219675704),(1804,13824811039),(1810,1058470170803527819),(1813,111225787635561995961163824),(1814,1117005966950203423),(1817,1080972771884539985),(1819,1053944579131260967),(1824,120411020255379)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2566992 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x436445892d01b5 0x724109807112e9 0x200431a86b70b0a 0x20ac000857f0a76) (w 0x20452441119066 0x26c427587f9106a 0x127c08380ff09a2 0x222c086882d0882)) (q (w 0x37c08183250222 0x20a441388130812 0x20bc3f2801b0256 0x12c01b8825086e) (w 0x2a8c00b807f0012 0x21fc25f84a1186a 0x288c44f83e90982 0x302040ca4d009a))) (q (q (w 0x81c42d40c18f1e 0xf5403a882d0ff2 0x102444f808106be 0x209400d88271446) (w 0x13403f80090fca 0xb12040c017149a 0xa7c37281f5038a 0xc4c10a81a507aa)) (q (w 0x174c13986590f8e 0x126406280e11002 0x1f9400d812b08c6 0xf7c1f480c1149a) (w 0xd7c1c5837b06ba 0x209c4098a230812 0x2401b801b104a 0x5c526804d00fe)))) (q (q (q (w 0x81c53140c18102 0x36c17c87f90ab6 0x209c5178719187a 0x243f2801b0256) (w 0x1104526801700fe 0x37e0608081092a 0x16fc41985510659 0x81c1d083fb0106)) (q (w 0x30f406d82f90ff2 0x28bc26987190e6a 0x127424a844101be 0x6c09588270062) (w 0x209461a84370fca 0x30400b807f0012 0x1934526804d0102 0x1fe00d80810182))) (q (q (w 0x20cc22484a90751 0x1a244dc81fb05aa 0x20647c882709ca 0x110424c80e10ba5) (w 0x1f944098a231372 0xb412e8a488107 0x20c2758835016e 0x288c0b2814b064a)) (q (w 0x6c0958829104e 0x5c004804b0fca 0x20e5268c351546 0x204c0418081145d) (w 0x1f9400d812b1052 0x20944aa892d149a 0x288c05e84b708ca 0x149a040ca4d1546))))) (q (q (q (q (w 0x20d454183250c4a 0xc437f84510296 0x12dc05e843b0102 0x20a403f835906b6) (w 0x1345118aa3104e 0x1024526801b02ca 0x13d457b83ae809b 0xbaa03fc57f0952)) (q (w 0x131c1628299038a 0x18dc64082670526 0xb5410e807f1066 0x24643a986e51456) (w 0x69438c88f911fa 0x200451789f501f2 0x2bcc07084eb006e 0x29844aa8835018a))) (q (q (w 0xfd420486ff08a2 0x3cc41388131546 0x20a441588d108ca 0x20bc3f2801b0256) (w 0x288c211889f0316 0x1345268c35085e 0xd140d18cd280ff 0xd7c2df88010efa)) (q (w 0x126424a80c501c2 0xc94220844903aa 0xdc2ca80670742 0x20d400484eb1456) (w 0x204c00b868312aa 0x2f461a8079104e 0x4ac4148aa31446 0x1c642af87e50036)))) (q (q (q (w 0x206526882b145e 0x209c41a8a710605 0x2aac0a540839052 0xc942e081e50106) (w 0x20042e985f30f8e 0x20441980010afe 0x3e451787530e32 0x20a4095882f00fe)) (q (w 0x6c00b81650fca 0x10bc40983f50812 0x2a8c46880bd0852 0x108c44f818b1056) (w 0x29340268a23186a 0x79427a89ea80ff 0x20ac41a86b7128a 0xc943f288130256))) (q (q (w 0x2f40a581510286 0x244828687175e 0x20bc25d808f0316 0x107c212816d02d2) (w 0x13403f842d0856 0x6c00b81650812 0x25c4e1404d949a 0x2062a78baf00ff)) (q (w 0x5b461a81690976 0x2ebc10c408382ca 0x1340b2854f00fe 0x1c6427f408f949a) (w 0x13943f28097945e 0x6c4138813009a 0x1ce415040c1949a 0x19f434f83250ed6)))))) (q (q (q (q (q (w 0xb7c17085c10436 0x228429d85f30c4a 0x1a1441785e70afe 0x13ac2738537106a) (w 0x25c3a9876f0a72 0x4ac03e880101f2 0x13400b87e51052 0x20cc00d88271026)) (q (w 0x304526808f1056 0x5c02d8828811f 0x25e04784bb1066 0x2d844168a191511) (w 0x69436a80971002 0x20ac40981650ff2 0x12fc25b835d00aa 0x12ec551804d0106))) (q (q (w 0x1a3a04bca4d011e 0x9440a681970676 0x2341c6802d04b2 0x1540b280970112) (w 0x20c25f84b706ba 0x23c25d8aa3009a 0x2724040408f949a 0x23c51181670e8e)) (q (w 0x13452681650106 0x19444a2882a8103 0x1e84333408f8c4e 0x383470584e5104e) (w 0x23c25080f70a9e 0x28bc07c87190ede 0x25e34681650c4e 0x2724060c0550069)))) (q (q (q (w 0xc42a780df8972 0x6c00b809701ef 0x1a1c3da8835104a 0x5b40b38165009a) (w 0x293441980811446 0x3fe3d68148812f 0x20400d801701ed 0x5b40b38165009a)) (q (w 0x15b207bca4d1446 0x153c17384e50b82 0x3e43b7808f0942 0x20cc04b80f70abe) (w 0x5945118687106a 0x2040268a4d0036 0x25e6fe8088811f 0x223c716806513e5))) (q (q (w 0x3dc2fd87aa81ef 0x209441787e50012 0x1c6448c87af012e 0x193451789f50722) (w 0x1e3408783571906 0x153c346868709ca 0x6c00b81650976 0x23c040804d149a)) (q (w 0x188441440978abe 0xd6c1bd864c81ef 0x157c00b8a8706ae 0x20441a80f70b82) (w 0x25c00d88271066 0xc1c29388288207 0x20b42a9808b0c1e 0x189c4fa87610e86))))) (q (q (q (q (w 0x96c67141079066 0x15f4347860504b2 0x13408184a10ca2 0x17043138c350abe) (w 0x20d441980f7020e 0x209441580f90ede 0x204c00d88270102 0x22ca081ca4d012e)) (q (w 0x674307862b0c52 0xd84561880104e6 0x17142e388cb06be 0x41e26987350aa6) (w 0x2a1c1de80930011 0x2a8c00b81650b6e 0x41c2d54093986a 0x20a2083c553074e))) (q (q (w 0x20b404985c1146e 0x209c2af857f020e 0x1d0c07c87531066 0x209441589f50ec2) (w 0x23c04b88130206 0x20bc00d8a4d0102 0xcec253808c8127 0x22c0f687f9029a)) (q (w 0x209c4098165105a 0x2a8c61a8055104a 0x240588148820f 0x15408385dd0e4e) (w 0x24c25f889f1556 0x27d43a181030d0a 0x25c5518c351056 0x6c00b81650abe)))) (q (q (q (w 0x23c040804d149a 0x25e06b88828127 0xfcc2ee85d90d1d 0x243c3f24103877a) (w 0x1c6444f8103105a 0x40e61a804b145e 0x40c24e837706f5 0x1340b28bf70882)) (q (w 0x6c41388130062 0x25c004804b104a 0x4cc00b8081011e 0x40e5268c350126) (w 0x52207ec0fd0111 0x24025810302e6 0x13400b8165186a 0x6c0188a4d0266))) (q (q (w 0x2040478093012e 0x23c0498031090e 0x13400d81650102 0x25546f2835c8103) (w 0x1b8c046408f8162 0x288c015808c8127 0x5c004804b0d06 0x2043458c351546)) (q (w 0x25e5268165009a 0xb424281050cf5 0x13c6f7835d05fe 0x2404b8a7d00c2) (w 0x30d4551801b002e 0x1343458a230982 0x1a0c3448a4d02ca 0xf8444a404f8102))))))) (q (q (q (q (q (q (w 0x28341ae837b011e 0x35c0588955093a 0x2a8c61a84c1009e 0x594040868b1446) (w 0x24a027ca4d002e 0x59408a8147055a 0x18605880d7009a 0x15f432880f90edd)) (q (w 0x1a3c12c84a10c0a 0x20641988350c4e 0xc403084c11b6a 0x1541f683e104be) (w 0x6c5d78aab06ba 0x13c4aa804d149a 0x25e25f8a0c80c3 0x59404b8061011d))) (q (q (w 0xca030c0b101ae 0x5940308c350976 0x86406b8a4d002e 0x4f410c4033949a) (w 0x6c0b2854f0062 0x13c0c5804d149a 0xaac1c788a680c3 0x25e0708ac305ea)) (q (w 0xd542e083890be5 0x110c0fd83a319d6 0x13440f287190ea6 0x1f1c51780f900ce) (w 0x34c32480971002 0x204c079868f105e 0x2aac2728825104e 0x4ac551803110ee)))) (q (q (q (w 0x20a452687e50036 0x13c0c5803300c2 0x20cc038852c812f 0x25a081c8290fca) (w 0x1f9409581030d12 0x6c41384e50062 0x13c0c58061104a 0x9643fc4097949a)) (q (w 0x12c0b281488207 0x2a8c00b80330012 0x25c5268061186a 0x1340b280fc820b) (w 0x5c01980090096 0x1845518105186a 0x75c08c40fd949a 0x24a048c02d0122))) (q (q (w 0x59407e8091016e 0xcc004804b009a 0x41405d8c35002e 0x53452680611546) (w 0x30d4004804b012e 0x5c0b280611546 0x21f2048c033149a 0x24e61a8aa302ca)) (q (w 0xfb461a80810089 0x97c41284b706ba 0x2a8c25f8aab16ae 0x97c01884bb0982) (w 0x13c026809316ae 0x24025801b097e 0x30d455180170066 0x11652680910976))))) (q (q (q (q (w 0x13945558b491069 0x268441640939546 0x179401585c10bba 0x1d0c48c809307e6) (w 0x12c409816513ea 0xb42015cc351546 0x24e61a8aa30062 0xfca04bc5c101ed)) (q (w 0x30d4551804b0462 0x20401587f881ef 0x24c04b80f716ae 0xb408580b7106a) (w 0xc941cb8089104a 0xd74419804b008a 0x2a8c61a88270012 0x12ec25b84bf0982))) (q (q (w 0x5c0b280330122 0x13c0268a4d0036 0x5b406f80608037 0x13400d8a2302ce) (w 0x6e00b8165149a 0x2401789a91bdd 0xa0450384671612 0x288c00b816507a2)) (q (w 0x532015cc351546 0x5941e0804b0062 0x17e405884aa8067 0x288c00d80170012) (w 0x6c5d180459546 0x30d451c8aa2809b 0x193c220801c809f 0xe2c06283e3092a)))) (q (q (q (w 0x2243fc88e7086e 0xef444f835d1a9e 0x134133804f0742 0xcc441a8197005a) (w 0x5940198339066a 0x12c01588271446 0x19044008209186a 0xce00d8aa3008a)) (q (w 0xcd41e185fd1a15 0x1bfc52781470062 0x5941048033017a 0x12c00d802b1446) (w 0xce61a8aa3008a 0x30d45518a390089 0x2ec1988146809b 0x29143498834809f))) (q (q (w 0x263403a83250672 0x2f446888250062 0x75c204882f0ffa 0x257c044824704ba) (w 0x80c3fc8197005a 0xcc416802b03fe 0x11461a804b009e 0x59400d8a231546)) (q (w 0x234405e87fc80c3 0x224043839d03ae 0x27340b54081805a 0x51c0288031017a) (w 0x2040cb8335029a 0xcc0278061009a 0x59401580450096 0x30d45518a230036)))))) (q (q (q (q (q (w 0x12bc6ed80088057 0x5c0b28053066a 0x30d45518a230036 0x11618f801a8067) (w 0x209a026c25d0865 0x20b41a08a3f012e 0x20cc026882f0702 0x59425f84c1113e)) (q (w 0xcc0cb802d0056 0x20d41928c351446 0x136551801b0672 0x6c0038a5f0055) (w 0x14e0708b2480a3 0x30d4019819700a2 0x11402681651446 0x6c5118aa3009e))) (q (q (w 0x280443b404582ca 0x147c0d088351056 0xe4c02988010a56 0x30d45518a2302ca) (w 0x20d2015c4090056 0xf9c4c683390a3e 0x20bc05e802b06ba 0x9740eb84090ffa)) (q (w 0x1fe44168089048e 0x80c104804712be 0x65c016804503ca 0x288c00d8165009e) (w 0xae0198c351546 0xb406881d71029 0x2c40278149032e 0x594015800901ae)))) (q (q (q (w 0x2a8c511801b002e 0x2d2015c033186a 0xb41ae8197050a 0x1ebc06b80b1141a) (w 0x12c02a8009113e 0x2a8c61a80330056 0x6c00b81651446 0x2cc0178bae8057)) (q (w 0x2b4053854f0226 0x35c4aa84991916 0x12ec343801b02ca 0xbe01580170012) (w 0xbc0b4849b0011 0xac00b81650976 0xce272851a805f 0x117c2298c8b0a9e))) (q (q (w 0x51450e40458932 0x11405584950a9e 0x6c6ae831d064a 0x1a2c4198687106a) (w 0x59c0b6802b02ca 0x24bc416404d805e 0x122c312861f0ade 0x10b42a389211916)) (q (w 0x11405180ab009a 0x20bc6ae831d064a 0x20cc346801b10f6 0x1a1c41a81650d16) (w 0xac017816702da 0x27242a580c0808b 0x5b400480450972 0x5c0b2802f02ce))))) (q (q (q (q (w 0x33ec07f40178056 0x322a017c04b0966 0x1162a7814908fa 0x1414288807f0235) (w 0x2872022c045175e 0xbc02284950a8e 0x5b40b280070096 0xac0798167002e)) (q (w 0x13e2588824809b 0x1342a7842d1242 0x12c0178045190e 0x594079816702da) (w 0x1f9400b80070056 0x153c05e8c8a805f 0x151c4fc404585a2 0x5c0b2804b008a))) (q (q (w 0x297a022c02b0976 0x4d429f404d800e 0x134104882d0b6a 0x1a2c41788330c4e) (w 0x4cc17687cb0d1a 0x6c3438835008a 0xbc3da87e5002e 0x116520801b8056)) (q (w 0x52427a80f11059 0x20ac05e89450286 0x62c48284090a8e 0x20bc41a80450106) (w 0x6c0b4868d0d0e 0x59401787b50976 0x5e52680170056 0x1c0a00dc39b0069)))) (q (q (q (w 0x123c00d817710fe 0x374025800302ee 0x2f7c24f401b82ba 0x2bfc033402b893a) (w 0x1f4c31d402f89d2 0xd607c871f0f12 0x1262022c63b09d1 0x2ea2026c45d01ca)) (q (w 0x38dc162405180e2 0x1db2029c1a50dca 0x494274406187a2 0x3c008834280ff) (w 0x2060fc87f8801f 0x1fe2041c2530ff1 0x78c41440878cba 0x24649187f88113))) (q (q (w 0x1fe2049c6f30ff1 0x133c3e2409783fa 0x300c15280288147 0x1edc6bd40a7836a) (w 0x195c4528c1c8157 0x150442f40ad8afa 0x106c35840b39076 0x2de12087f8816b)) (q (w 0x2ee28483f903f5 0x29e27480c5014d 0x1bb2060c6ed0731 0x3140b040d180d6) (w 0x9ec6c986da81af 0x2b206fc29d0132 0x303c59c84a10332 0x29c3fc40ad8316)))))))) (q (q (q (q (q (q (q (w 0x1bb434c40a780ea 0xd4254832e81c3 0x118c23e814a806b 0x5fc24c8877011e) (w 0x3c606288c2811f 0x1e2207bcd831185 0xdcc11640fd81e2 0x2ebc04740ff8316)) (q (w 0x1a1c25d88770b3e 0xd419287b51052 0x31440085d314b2 0x1e240538a410d7a) (w 0x209c0a98825034a 0x209a01ac8130256 0x29e409808f81fa 0xd64198017006a))) (q (q (w 0x2a5207ec3c70315 0x1a7406d8ca10e1a 0x1ac06b80cd105a 0x28bc3c4871900e2) (w 0xd441284b11002 0x29c409812b104e 0x13dc15d4035802e 0x11042bc40a78816)) (q (w 0x2c2425f836f092a 0x20d431380390f96 0x204c40082730d0a 0x224419803509be) (w 0x20a40a98e1901aa 0xb3456a84988073 0x354044889f15e6 0xe41dc83c51c32)))) (q (q (q (w 0xd40ca803502a6 0x12645728ad48073 0x13943da8ad115e6 0x150428484a1095a) (w 0x20a40698833006a 0x336c4128039105e 0x24045a24039806a 0x35e1df8d7d139e)) (q (w 0x140c477859f1691 0x14cc26484e50a0a 0x41e52a897e820b 0x1d8c0828687106a) (w 0xe429e84d30ef6 0x20041398833006a 0x42e70c80d51026 0x42c2ad804f0f9d))) (q (q (w 0xd401c80d7006a 0x54c61e80d48073 0xe600b803881ab 0x35e1ee8b1f0a45) (w 0x28f437e84a30311 0x71c009410b814e 0x1b2c6b68653183a 0x189c437819f0216)) (q (w 0x200456d801384e6 0x1dec26986a101aa 0x209407c871f0ede 0xe44098833105a) (w 0x344262410d8ac6 0x35c068c4fd1236 0x20bc2a08c970946 0x3544008013021a))))) (q (q (q (q (w 0xd42648563147a 0x20b441988130ac2 0x1d4c38f88251052 0x1a9407c877b0ede) (w 0x134c3508a2f0e12 0x22009c0170072 0x3565b88bef0636 0x10243df40d78ac2)) (q (w 0x12844ac86b1113e 0x158401a818b015a 0x20cc40980130072 0x2562086c8011052) (w 0x2fbc05686f515e6 0x432056c8011066 0xe401a801301ae 0x28145144013802e))) (q (q (w 0xa0206bcbef07a2 0x43e1fb810d89ca 0x21bc2e5862502b5 0x35c027411183d6) (w 0x35e01a8013009f 0x1a72028c05109d1 0x44e02880cf019a 0x325c25183d301a1)) (q (w 0x20d4342882f0a82 0x154414781130216 0x20b440984c90f9e 0x1d0c51786a51002) (w 0x1c7c4128a3d13ea 0xd4009801701f2 0x35c41480391066 0x62c250810e81af)))) (q (q (q (w 0x35c41480130237 0x1a34009c017006a 0x4be343801281af 0x7b42e18b030b5d) (w 0x20cc4168835020a 0x27d43bd87431026 0x2ac41787f901f2 0xd4009812f01ae)) (q (w 0xd402780390ac2 0x2ae25d8940809f 0x1e6a099c74f0a51 0xd3c03287b5030a) (w 0x4ce0998800826b 0x4d609a81810f95 0x1b5c2fb8065049d 0xb846b686c1081a))) (q (q (w 0xca423484410c62 0x170c558897f064e 0x1a1c41a85b504d2 0x20cc409801304e6) (w 0x1d4c4008825105a 0x1d8c35080f90ef6 0x20bc027803909a6 0x4345ce413d81ae)) (q (w 0x20d42e188130f96 0x1cc42ab86808283 0x4cc2748051061a 0xa2a099c8010e9e) (w 0x14439884df0aae 0x50c06280aa8287 0x20d40a085050266 0x35c417813d0d0e)))))) (q (q (q (q (q (w 0x3e44fa877b0e86 0x158c409882d104a 0x13c0098039006a 0x29a405680088157) (w 0x4bc41a819f0ff2 0x2ac5f7856104e6 0xe44168813006a 0x29a2056c04f1002)) (q (w 0xe8400487110aa2 0x5045978505112e 0x3e43fc87450ef6 0x1a3441782690cf2) (w 0x20040568687106a 0x2ac5f78813105a 0x13c0098039006a 0xd66b587f88027))) (q (q (w 0x16a009c0170025 0x110410f404f849a 0x2b64b1805a8157 0x35e3a984a316f5) (w 0x325c51e84a315ad 0x334a097c4130a82 0x101c01b83a1068e 0xde1fa82331796)) (q (w 0x133c25184a90ba1 0x3e43bd84eb0eea 0x4f651a8d608267 0x5061ec85c50be5) (w 0x85427480e105d1 0x16ac19580410616 0xa7c2698735039a 0x50e26f812a81c3)))) (q (q (q (w 0x13a40c780c9018d 0x384020830b042a 0x1cd40e685ab0656 0x35fa020c29f09a6) (w 0x142435885f307ba 0xd7c00a84050812 0x20bc2bf832d0ad2 0x3e43a9882b1066)) (q (w 0x209441484d30e6a 0x4ac305851c818f 0xe841df81e5104e 0x1c6440985b70b72) (w 0x36bc4a440c9945e 0x17cc204840506be 0x31c06485c11932 0x157c414812f104a))) (q (q (w 0x20ac419882f0afe 0x1cd407c87530e3e 0x16940098adb09a6 0x2ac0a140e193b6) (w 0x4743e5850f0f66 0x134c3b188130256 0x2002055c9f50e86 0x28f431d87f9015a)) (q (w 0x1c7c0a98825187a 0x12a40b8414381f2 0x7c434885d519a6 0xa441a38a7503da) (w 0x28bc38c80f90e3e 0x204c0a183f5167e 0x27d43a1882d0282 0x541af80f90ea6))))) (q (q (q (q (w 0x20ac2bf890d0ad2 0x200200ac4d30e6a 0x1fe405684a301a2 0x30f42a08c97147a) (w 0x2b64098153104a 0x177a068cb3f0521 0x2b45f780d103da 0x1c7c4098015104e)) (q (w 0x1d4c4fa87430282 0x664196835f01f2 0x20ac417857f0ad2 0x2ac27484d30e6a) (w 0x1a9441a890d105a 0x2b6c0708c7d145e 0x560098833106a 0x1104184803309b9))) (q (q (w 0x1d8c31384f90c1e 0xc24083403389a6 0x189c2b6866b09ca 0x2c03e8800815b) (w 0x2094085869d0226 0xcc05685c10192 0x204c2af81270246 0x1dec38f80151066)) (q (w 0x4c269876301f2 0x209456481888067 0x110404d8cdb02ae 0x3e438f862709f2) (w 0x2b0a068c00d018a 0x714400856b06be 0x35843da818f1ada 0x128425484ad0df2)))) (q (q (q (w 0xca439586530ca2 0x19ac46c84f709e6 0x1dbc31388130ada 0x134c39a80f90ef6) (w 0x1ac13b869c81c3 0x794412851d0216 0x3842e085b90192 0xcc274800d01a2)) (q (w 0x204c2af8133104e 0x20cc00a86271056 0x169400980f90e3e 0x77a019cc450bda) (w 0x200402d89690fa2 0x12a42e786fd1ada 0x1d4c0708af70946 0x3e43b78d030afe))) (q (q (w 0x20ac417826f0942 0x20cc00a86270026 0x23b42c582e88193 0x25fc3da827304da) (w 0x17342e7844105ca 0x4143e580ad09ba 0x189c409812b023a 0x3e43bd876f0ea6)) (q (w 0x20a425084d30ec6 0x2f42318498815b 0x1f2c47681150162 0x1dec40988270a42) (w 0x694353871901f2 0x2c627480c5145e 0x322c0cb80b90011 0x153c4a9802d004a))))))) (q (q (q (q (q (q (w 0x6f40c281150232 0x30f403287f90f36 0x2cd2012c153104a 0x4140128aa1083e) (w 0x31407a87b50162 0x32441480ad09d2 0x9bc68184a105b6 0x20ac2af8033105e)) (q (w 0x20cc00a86270cc6 0x4c07c877b0ede 0xc243ef851a804b 0x13cc395402d824e) (w 0x3140ab81d30ca2 0x1724005802d09d2 0x1c7c41580e100b6 0x1dec313886f0ede))) (q (q (w 0x1104409826d01f2 0x6bc4168483188a 0x20ac26987350ede 0x9413f890d09f2) (w 0x20cc00a80f90c4e 0x102016c0131026 0x20bc2da8d030b86 0x94486882d005a)) (q (w 0x3e44fa876f0e86 0x198c009882b1026 0x5641980150c4e 0x104c012c61d192d) (w 0xce3e8805a805b 0xa2020caad05ad 0x19663982d70506 0x26b2056c0ef00b5)))) (q (q (q (w 0x6cc03240b1818a 0x2ab4014406581de 0xa0c16c40298082 0x2842014caad0052) (w 0x1945fb81bb0882 0x134c39a8a2f0e32 0x1964ae844c8083 0x1b6425082db0a75)) (q (w 0x2205cc3d11282 0x279c5f783d113c6 0x3260868c96817b 0x16c085800b0d39) (w 0x38666087f881a3 0xd1c17c84ef00c9 0x1c6403583a71942 0x3be2748a2f001a))) (q (q (w 0x13ac26784a1005d 0xac53089cc81eb 0x227c4e0835c8057 0x28bc38c80ba820b) (w 0x12a418040bb904a 0x133c29a80670c5e 0x41e27587890266 0x13ac04a8a6f0df5)) (q (w 0x209c0838812812b 0x31142f685a50256 0x41e00a883315b6 0x156401786c50ba9) (w 0x11c406384a10952 0x20ac4198015025e 0x20bc2d2812b104e 0x41c07c87530e3e))))) (q (q (q (q (w 0x38a063c8290026 0x28ac64b84a90946 0x14d406384eb099e 0x169409588331052) (w 0x3e438f8827105e 0x31e0838a2f0e32 0x12ec53080310b51 0x104400874f026a)) (q (w 0x20945208c3d0ff2 0x314095882b02a6 0x1a9440988270f12 0x4c0638687145e) (w 0x169c0044031802a 0x116420183b50786 0x38e0628041973e 0x31406380410061))) (q (q (w 0x209c40980150f12 0x28f404d861a8063 0x209406d80bb00d6 0x1c7c4138789001a) (w 0x106517871901f2 0x12a4251830100cd 0x1e2441a856709d6 0x1bb2033c8270a6a)) (q (w 0x246c4008441075a 0x12a425180331406 0x1a1441784710942 0x14d402080670cc6) (w 0x4ac4158833002a 0x209c3c4882d0aba 0xc451787191026 0x11a403240338026)))) (q (q (q (w 0x36c650806b0136 0x34416812b104a 0x1c6440988270f12 0x2f6c004400d945e) (w 0x12c40083cd0912 0x164046874f00aa 0x91c03d879b0306 0x13d43e58c990812)) (q (w 0x1a1c41a81210b86 0x34346882f0afe 0x1c6435380331052 0x28bc0d287530ef6) (w 0xc4416878901f2 0x20cc4098015104e 0x2002006c0131056 0x20d408580d10226))) (q (q (w 0x49c09186850063 0xce07c871f1026 0x1a14089810b1069 0x1fe403580291002) (w 0xcc2748075018a 0x20cc40980f90e3e 0x209441480150026 0xce3ee80c88053)) (q (w 0x3e42a080d70a11 0xce019882e8083 0x3400a88250052 0xa60068cdb1052) (w 0x4743e585050501 0x27f426c404b9026 0x12c27480c507a2 0xa40068013002a)))))) (q (q (q (q (q (w 0xa02014c00d19b6 0x48c3e580310a1e 0x1c7c409811d024e 0x11c4417403181f2) (w 0x198c4a084a10d0a 0x2004030807c8097 0x12c41a810b0226 0xc427480c500d6)) (q (w 0x3441588331026 0x3e438f855d002a 0x1f3a018c0130052 0xc4412804b817a) (w 0x4c2ae8015001a 0x14143e540318052 0x20ba02ac11d09ba 0x13a4062868d0172))) (q (q (w 0x204c1e887cf00aa 0xc4414804b1056 0x20cc00680290aba 0x19ba006c013002a) (w 0x2b5a00ac1fb182e 0x1f2014c35307ae 0x32018c829049a 0x12e344800d802e)) (q (w 0x208a02ac6830019 0x220a02cc8170eea 0x9f4028406181ce 0x28c3dd405186aa) (w 0x19625084c11112 0x3042033c06b0225 0x1ee24c849d089e 0x1ac203ec4090d61)))) (q (q (q (w 0x12d41cb408d91b6 0x227c03d40a38316 0x2e622084e080f7 0x31e2038bc51781) (w 0x26c151858312ed 0xc44309860f0592 0x1a9c26987630e6a 0x112a068c0c5034a)) (q (w 0x35e309860f08d6 0x219206dc41916a9 0xfda073c84701ea 0x1284032819d0eee) (w 0x1bb415180d10d32 0x154c10a81f10c1e 0x1cd439c82730f8e 0x32c06784d30ec6))) (q (q (w 0x269403b406589d2 0x1a743568d61192e 0x128c51640778d2e 0x68c008894881a3) (w 0x1422083c4d30e6a 0x2d2014c4190052 0x37c27440b58952 0xd9206fc8b71362)) (q (w 0x45606780cd0caa 0x1bc13a826b03d1 0x46626986a1058a 0x1bc162809d0585) (w 0xa201dc03b0342 0x412014c0f90ea6 0xd741b4889f01d6 0x1b9401d87d6813b))))) (q (q (q (q (w 0x29bc3ba403b8d7a 0x41601383f681d7 0x1422091c6270265 0x18c2093cae3148a) (w 0x11042aa87311ada 0x132c4bf860f0652 0x1b9413985630c4e 0x4ce2698763034a)) (q (w 0xd9a09ac45d0949 0x246a0a1c3990d8e 0x2d423884a30052 0x1374272872c8053) (w 0x5161e889ad01ba 0x5262e184fb1739 0x189c60e86090ca5 0x1cd42ed414b84e6))) (q (q (w 0x5360d284d30dca 0x1fe20a8c1a70ff1 0x6dc3fc4153840a 0x55e0d487f882ab) (w 0x1fe20adc8790ff1 0x8cc106416784ae 0x5ae10187f882d3 0x1fe20b6c1ab0ff1)) (q (w 0x8f43fc417184aa 0x5fe24b87f882e7 0x1fe20c0c99d0ff1 0x24543fc4183980a) (w 0x6261198c06830b 0x1fe20cac2331825 0x31cc3fc419f979e 0x6a664687f8834f)))) (q (q (q (w 0x1fe20d5ccc30ff1 0x359c3fc41b398f2 0x6de4b987f8836b 0x1fe20ddc2330cd9) (w 0x17ec3fc41bd837a 0x71e3ed87f8838b 0x1fe2096c12d0ff1 0x1aec3fc41c99956)) (q (w 0x73e35987f8839b 0x1fe20e9c2d30ff1 0x8cc54b41d59926 0x77611989f683af) (w 0x1fe20efcd8d0ff1 0x242c3fc40e981d2 0x7860f087f883c7 0x1fe20f5c5ff0ff1))) (q (q (w 0x23743fc41f190ea 0x7e646487f883eb 0x1fe20fec91f0ff1 0x23a43fc41ff94d2) (w 0x8162eb87f88407 0x1fe2084c1090ff1 0x30c3fc413f827e 0x6360c687f88187)) (q (w 0x6e2103c3a50ff1 0x8cc0c841b98466 0x83630187f88323 0x1fe2029c0530ff1) (w 0x237c3fc41bf837e 0x86e11f87f88433 0x1fe201bc0370ff1 0x258c3fc40c7818e))))))))) (q (q (q (q (q (q (q (q (w 0x79c194830e843b 0x1a9c3b182df0cca 0x694269847f0dca 0x99c354421f84e6) (w 0x2394088c3290222 0x8a600b8040844f 0x35f2116c00d0fc9 0x157c1df85b70cee)) (q (w 0x10140d082648463 0x17d42048247016e 0x15fc2dc85c10be6 0x5d40628528816f) (w 0x1f1c0ed815f02c6 0x1d4c39a80b703ca 0x20bc139853d09a6 0x8b415c88131056))) (q (q (w 0x2de41982310abe 0x20bc06982291049 0x198c2d2882b1052 0x2de3428833016e) (w 0x128443088eb0011 0x4fc0af816508e2 0x1cd460c41759056 0xa62bf84d30052)) (q (w 0x68400b86630b4a 0x20cc414882f02ea 0x2dc33182b91056 0x10441240b7845a) (w 0x20ac414882f01a6 0x293405b86630b4a 0x1063428833045a 0xed401540b78d1e)))) (q (q (q (w 0x10243da840312de 0x159c3ba8123095a 0x169409f8085104e 0xbec2b34175906a) (w 0x31401587b5095a 0x20a40a582c30322 0x69437280f90ede 0x204c41a84d30ec6)) (q (w 0x48c23942298342 0x64401542318b4a 0xae4114895901ba 0x8b415c81750462) (w 0x20a441580b70bda 0x272a05bc041106a 0x5d611682b9027e 0xafc16180991599))) (q (q (w 0x1b40d081a50dca 0x1cc138869c8323 0x35b40f38329061e 0x42c0ba806d0322) (w 0x3e40d2871f0d4e 0x20a441a80b7104a 0x10602088131056 0x104036ca4d0459)) (q (w 0x1ce34380419066 0xafa05bc1991279 0x340c60e81758642 0x69437280f90ede) (w 0x15fc0d085690aa2 0x220c8c4d30e6a 0x12840bc87fb10c2 0x13c4374801482f3))))) (q (q (q (q (w 0x3e43bd882703b6 0x563e58a2f0e32 0x167c00a896f1281 0x14ec0a584a102f2) (w 0x69437280f90ede 0x20d440984d30ec6 0x540bd8958802b 0x8b409f80411056)) (q (w 0x1a34039882f0572 0x3745cc40158082 0x25241af819112b2 0xae4409882b0342) (w 0x134c39a822d0082 0x1a340204015802a 0x564198015105e 0x15f45f040418d06))) (q (q (w 0xd7c220856b0af2 0xb14062849d0932 0x134c39a81a50dca 0x2a6409587c680e7) (w 0x157c020821b03ca 0x6943728c1d0332 0x34c2dd8a368297 0x184c2b2814b104a)) (q (w 0x130424c84410af2 0x34a406280cb0f6a 0x3e43a98273183a 0x134c3b181a50dca) (w 0x20d4417882b002a 0x1e24239414b8082 0x1cc26087b482f3 0x5e415e80cb03b7)))) (q (q (q (w 0x1f94415801504e6 0x44c1d8417985b6 0x325c035877509e6 0x79e41280d3014e) (w 0x20d43f2814b02f2 0x16944158829105e 0x1c2407c871f0082 0x1e6a0a5c813145e)) (q (w 0x2cb410dc7cb02ee 0x20d40af88270a42 0x10454c8829105e 0x1dec38f814b0abe) (w 0x1c640d286a701f2 0x22114c813145e 0x12844138b93009a 0x209406985410eea))) (q (q (w 0x8c6414882f106a 0x52c09f80410452 0x68460e414b8572 0x694372882b02f2) (w 0x5e60a58c3d1026 0x1f2c3cd80c502b9 0x6842908b2d058a 0x20ac4178835104e)) (q (w 0x204c0208cdb04e6 0x1b9407c877b0e3e 0x28bc38c81a50d4e 0x128416d807282bb) (w 0x20940d08541183a 0x1b94139882b105e 0x204c0bc815d034a 0x5c00a814b1052)))))) (q (q (q (q (q (w 0x52e0f280d880e7 0x1ce00a868b00e5 0x576413812b01e9 0x79c3f2882919b6) (w 0x3e4517871f0e12 0x20a441788350fca 0x204c02085a51056 0x8c20bcc0150d16)) (q (w 0x5e409f8041010a 0x251c10d413f8572 0x20d4413815f165a 0x1044098829105e) (w 0x3e438f817900e6 0x324412413f827e 0x1c7c4148073105e 0x15aa0bcccdb01f2))) (q (q (w 0x10145aa835f0bde 0x13ac204841b0832 0x159c41381a10eea 0x1dec415882f106a) (w 0x79e269873501f2 0x20d40698775104d 0x20a40bc81e70437 0x540208649027e)) (q (w 0x5c00a868b00e6 0x1ce1ba87568083 0x4fe0048af3173d 0x5600a86890081) (w 0x4ac41a84eb0175 0x10641487e5104e 0x230a042c0850fc9 0x263c05dc7e512de)))) (q (q (q (w 0x5e600a803906e6 0x8a600a80390fc9 0x5540e788311b59 0x4ec10680091616) (w 0x1f2c4b287b482ab 0x15041ed84ad039f 0x20bc0698825104e 0x554106c8331052)) (q (w 0x540bc88130452 0x8a4343810882ab 0x8a20aac155002a 0x4220aac155149a) (w 0x8a40aa80150d0a 0x9c4624155802e 0x26da0bcca2507fa 0x2b4400488c506f2))) (q (q (w 0xedc09d850719b6 0xf6c08280d28277 0x8a63e588270d56 0x1ed406984ad0d61) (w 0x3140cc813b19b6 0x1b9413984c7183a 0x1f2c2a48835034a 0x14f438f81790452)) (q (w 0x1ea09dc0151052 0x4ec4ac80dd0a16 0x1f2c2a488350452 0x20a429e871f02f2) (w 0x5543f282b91066 0x1ee40980150072 0x25fc413844113f5 0x169434388350266))))) (q (q (q (q (w 0x1d8c419807b04e6 0x4ce00a881309a6 0xabc4bf84e50e51 0x1f2c34388350262) (w 0x20cc26987630266 0x5c03d881304e6 0x110425081b080f7 0x189c4bf821f0dde)) (q (w 0x158c2d28685106a 0x14f43b78273002a 0x55426987631026 0xe43f2883300f6) (w 0x1ea098c829002a 0x17d203dc1310d1a 0x15f444982c3118e 0x13b40cc82470b82))) (q (q (w 0x5fc07087270dd6 0x17a400489590926 0x58423d80c501ba 0x1f942ad80910572) (w 0x20cc00a803900f6 0x772070c6870d0a 0x156c00c816108f6 0xe43f280e10263)) (q (w 0x38603d82b9002a 0x156c0f5847b0011 0x2432581ac8267 0x71409980910d1e) (w 0x1f9407081310ab6 0x1ec15c80150072 0x124437281748073 0x1a0c01c407b834a)))) (q (q (q (w 0x4c610d882881c3 0x4ce414815d1069 0x159a09dc0e10261 0x38400a8829004e) (w 0x14620aaccdb002e 0x5d638286fd06fe 0x1f940268b0b0011 0x13dc568817500ce)) (q (w 0x1284236870909ca 0x34c2a08a2f0a12 0x20a441a882f104a 0x5440984c90b4a) (w 0x55409d815501c2 0x1a2c00b80390d12 0x25441340158072 0x125201cc829106a))) (q (q (w 0xdd42cd8057097a 0x52c2d9404d973e 0x207440f86831046 0x13400a82b91036) (w 0x3862608134812b 0x1ed404280cb00a5 0x254139800901c2 0x2fbc1168015009a)) (q (w 0x14e341822c809b 0x170c033813d192d 0x20bc41287e5105a 0x1c7c4158829106a) (w 0x204c02980f90ea6 0x1c42026c015009a 0x208c02c809594de 0x207440f88190d06))))))) (q (q (q (q (q (q (w 0x544fa87431502 0x20b202cc04d045a 0x20a4417812b00ca 0x13400a82b91056) (w 0x1663f2805300b2 0x13402c80530081 0x3741674041802e 0xae40b180c51a52)) (q (w 0x2172026c1a50dca 0x219c435883d025e 0x3e43a9871f10a6 0x104026881280b3) (w 0x177c0628660809b 0x19600a8bef02c6 0x325c30983a10171 0x2094416890d0e22))) (q (q (w 0x1c7c4148835105e 0x1d0c269876301f2 0x694372806513ea 0x204c1398041002a) (w 0x11dc05f4065809a 0x36b44ad8139029e 0x3940c180470086 0x7c16281bf0332)) (q (w 0x58c4b28a25018a 0x2aa418783250b3e 0x1b9415c81df03ca 0x10400a81a50d4e) (w 0x194026881304e6 0x293402680650262 0x106343801f8082 0x168a021c47910bd)))) (q (q (q (w 0x183c2358449007a 0x22c26987630c26 0xe9c2d585c50b8e 0x120a01ec9f50e86) (w 0xae4020883513e2 0x7e409801f002a 0x145c54485f11949 0x20ac417882d121a)) (q (w 0x69436a88130572 0x27d43a184d30e6a 0x2b7a00fc01f002a 0x230441289a7095a) (w 0x3e438f882f1052 0x4c34387e51066 0x1a0c00a801f0ac2 0x13652687e48083))) (q (q (w 0x7c02086830026 0x44c1c48d608027 0x28dc4d38c9700d6 0x1c7c41480a3104a) (w 0x1a2c41780f90ea6 0x1f942e1800d1572 0x158441a882f105a 0x544098013003e)) (q (w 0x4c084801e80cb 0x32009c01700ca 0x20b43f2826919da 0x540098813105e) (w 0x1e6c20e89ba803f 0x1d4c4148a25105e 0x1a9c387801f01f2 0x10441a8273034a))))) (q (q (q (q (w 0x4c00a8813105a 0x110426d8826803f 0x2ac44bf84e5099a 0x16bc00f89ef0742) (w 0x20d40f685250b86 0x3e43bd882f105a 0x27d43a184d30ec6 0x204c13980150026)) (q (w 0x18ca009c0170082 0x7e29f83f708de 0x11044b281370f95 0x1f3c50187b5104e) (w 0x20cc23884a1095a 0x1f94331882b1052 0x157400988130572 0x540068a2f0e32))) (q (q (w 0xff2020c06d105e 0x2ec0c582290036 0x1c7c4148085004e 0x514106401b81f2) (w 0x4c02088130036 0x3407c871f1052 0x2fbc4b7401b845a 0x5e41148145135a)) (q (w 0x8b402088130026 0x20a400d8a2f11f2 0x6e341800d009a 0x1a3a020c4c10315) (w 0x1f3c0ae404d8036 0x20a441a80130572 0x19600a801b0aba 0x57c41381771415)))) (q (q (q (w 0x4c2042c7e5010a 0x1f2c03280850f9e 0x3e438f877b0292 0x204c00982b90aba) (w 0x20d400a882d105e 0xe2032c8290036 0x19400d881301e2 0x19441480130236)) (q (w 0x13cc1c486fc8073 0x325c54f80a700ce 0x204c01c88250a82 0x20a441a882d105e) (w 0x6c07c87530e3e 0x4243f24039802a 0x19400d803900cf 0x1d9c00f4039802e))) (q (q (w 0x9240c786c30df2 0x82c51a8c2b0496 0x69434087530d4e 0x1924009882b01f2) (w 0x20d42e18829009a 0xe40f6882f0036 0x19600a882d1026 0x1be4413837d1685)) (q (w 0xe843b3801f09d6 0x16bc39786f70f96 0x1d0c2ab81491856 0x27d4340877b0d4e) (w 0x7b42e180f9034a 0x204c00980650ac6 0x20b4417804d0c92 0x20a400d8835002a)))))) (q (q (q (q (q (w 0x1a1c00dc0170072 0x4845e487ca803f 0x4c2ae87cf104e 0x20d4416801b1026) (w 0x3e43bd800d0fca 0x28bc38c81a50d4e 0x1f9408480150572 0x6c345801f001a)) (q (w 0x6c345822c8073 0x25640c88226809b 0x4c419883502f6 0x1dec3a9804d0036) (w 0x20b441789f50e86 0xae400a801f01f2 0x6a009c0391026 0x4e00b80130d16))) (q (q (w 0x1e145f788970011 0x20ac0d0807a8037 0x1a14009401f8aba 0x20cc470827e8073) (w 0xe44098273009b 0x1960098689002a 0x4c025c04b0fc9 0x12b409081ce80f7)) (q (w 0x1f3c41a8567104e 0x1dec032855d0572 0x1c640d286a701f2 0x20b403d8813145e) (w 0x20a447a8039002a 0x1b4009868d0026 0x19c032c0130d12 0x1632033c039001a)))) (q (q (q (w 0x9c3588651070a 0x1a7c39f810b104a 0x9cc313847510de 0x1942b180130bda) (w 0x3e43bd876f0e3e 0x1a9c0f68c2b0dca 0xe441a8813034a 0x1394204801a80f7)) (q (w 0x9c08285670d62 0x197a00dc0650072 0x1a7c6b689ad0336 0x1d0c372877b0222) (w 0x1a9c0f68c2b13ea 0x3e438f810b034a 0x1c2c04f8ca0804f 0x159c27584a309aa))) (q (q (w 0x29c51e8027104e 0x1c7c03d801b104a 0x204c517871901f2 0x20cc6228039106a) (w 0x19c00a8013105a 0x4e009868900da 0x13c3f540159002 0x3400987e10fe6)) (q (w 0x1084074893c8037 0x24440018005188e 0x4c00d880101da 0x6c07d80148037) (w 0x20a2013c6830037 0x12f41d9840300fa 0x2fbc0048e410942 0x4cc00a801b049a))))) (q (q (q (q (w 0x2434388401b804e 0x9e417882d106a 0x54467801b0fc9 0xe651a80da8037) (w 0x6a027c8cf0029 0x233c116868b002e 0x54467804b002a 0x196027822c8037)) (q (w 0x192033c56101f9 0x1a0c099406d8d12 0x1ee66d80650fca 0x1f6409808f0fc9) (w 0x5c032868b00f5 0x99c062844680f7 0x23f4055831509d2 0x24342d989f5106a))) (q (q (w 0x20ac3f2882d0bc6 0x20bc00d807b1026 0x2f2042c015049a 0x4ac06f408f8aba) (w 0x6c0098813105a 0x1ec00a808f013f 0x1f2042c7e5010a 0x21400a856101aa)) (q (w 0x1a0441a407d80f6 0x279c23085510f66 0x4745f787cb0012 0x4c03e80df013e) (w 0x20bc4098015049a 0x6c03d85e3105a 0x233c03680170fca 0x28943e5401b802a)))) (q (q (q (w 0x390410e800880db 0x4cc0de86b10942 0x1f9441480d30abe 0x54029801b0456) (w 0x6c019882480f7 0x20a410d807b1052 0x6c61e80530036 0x28d40288d608067)) (q (w 0x1ac02a88350b86 0x14243a183d308da 0x14f4358875313ea 0x20bc07d882b121a) (w 0x6c069882d104a 0x30f43f2800d0c92 0xcc40980151052 0x23e406440158036))) (q (q (w 0x20944178a2f0266 0x1a0c00a801b1052 0x200446787e5001a 0x1a2c032400d8026) (w 0x13c0258017001a 0x32009c305001b 0x34435840158126 0xd7c0a083ff0812)) (q (w 0xcb405a857f0742 0x20a4415890d0522 0x1d4c4168833105e 0x253c3a2873701f2) (w 0x89433e401b87ea 0x143c3d989070de2 0xce006833911ee 0x12e0f280150035)))))))) (q (q (q (q (q (w 0xa4441283fb0659 0x253c39b8833121a 0x2d1a027c66300b2 0x23dc28787b3159e) (w 0x14600683391402 0x79400a804b009d 0x2a8c0198050809f 0x1052019c015009e)) (q (w 0x20b4417882b016e 0x13e4a787371066 0x1a0c34780150066 0x20ac2d988348067) (w 0x54019882f105a 0xa14006403383ca 0x14e143800c80a3 0x3202ac3310019))) (q (q (w 0x82400640658402 0x1f60a9800c80f7 0x32042c5f90019 0xc74006408f863e) (w 0x27e19c800c8127 0x7da051c3230019 0x4c0f940ab8026 0x2e6146800c816f)) (q (w 0x32040c0810019 0xc5c00640bb82d6 0x2fe19b800c817b 0x32064caf10019) (w 0x18e400640d18ed2 0x36e0c2800c81ab 0x3206fc013187d 0x33f400640e1833e)))) (q (q (q (w 0x3a63ae800c81cb 0x32076c0131635 0x34b400640f19896 0x3f643d800c81f7) (w 0x32082c1b70019 0x71c00641098376 0x44e50d800c8223 0x3208dc12d0019)) (q (w 0x3894006411d9b56 0x4ae4ec800c8243 0x32096cba30019 0xd24006412f8fb2) (w 0x4d6110800c8267 0x3209bc43f0019 0x14bc00640498092 0x4ee52f800c8273))) (q (q (w 0x3209ec65b0019 0x78c00641418c46 0x5260098278828b 0x320a5c1e10019) (w 0x215c00640838106 0x54e0f8800c829f 0x320aacbb30019 0x7e4006415d83ea)) (q (w 0x5d60fe800c82d7 0x320bbc2a90019 0x2bc00641798406 0x30e061800c815f) (w 0x3204bc0970019 0x103c006417f830e 0x60e0098216801b 0xf201dc0130075))))) (q (q (w 0x6040cb40138026 0x84c06985f6807b 0x60607c87530b8e 0x26404d8a850c25) (w 0x60406f4099819a 0xce01981528137 0xa02063c3a1018d 0xcc2ae89290ce6)) (w 0x142206fc68f002a 0x8c719805719ae 0x2cbc1d9835d06da 0x47)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9150666050926625734753),(6,1135039063265132683),(7,63229100089351),(9,2332756911211386740069372254371886),(10,1925166),(11,33),(12,129208119517298),(13,5030631863655118206320706714943520),(14,563003285842837578),(15,579425456084811334407837638703),(17,39881282246199820596070975467225358368),(18,479173070185657849880731579897403242962971),(19,109417084915129658790273098),(20,2515318406800869495211766445293600),(21,932357283320610930),(22,58492806419147686753018991133784793115),(23,7969407821038171185178),(24,1117019166459158711),(25,72544035688078380534489134),(26,9150666051479267491886),(27,38884340954569406796321739558629801990),(28,4237642504136547623886238370229647202535022673),(29,1072090532207275337998464704534),(30,98967590617134),(32,136904701501593),(33,8855491124144945102947),(34,20106541055307373028807192243696033818),(36,136901480046743),(37,5030631862445970949196208151052320),(38,9298276034515498328114),(39,74962256307231157467897902),(40,12148170899),(41,12148170866),(42,12685058205),(43,14161666199),(44,5030631863655118206320157563633696),(45,1035928528602734689),(47,15503843481),(48,1035941176275001458),(50,15772000427),(51,9150666053128870813811),(54,10671497244),(57,113813144936583),(59,58488567395540522852730430733863174150),(61,15771984011),(62,15771983918),(63,409845160357314579),(64,11611234350),(65,1085468127121170478),(66,98415552807026),(67,1121523314097201198),(68,74962071794728035014606963),(69,109412029908202684592807978),(70,932353981027123232),(71,1540266),(72,9150666051479267237934),(73,1540274),(74,109415424190182539075010641),(75,1080993118688264238),(76,916146359717950851494646571027),(77,39881018329732619654267717923020816390),(78,116562125750425),(79,16980091037),(81,1458346),(83,12987070831176561827872),(85,1342130966025822218),(86,1035928529743585377),(87,10671513714),(88,14697775127),(89,72544035606949261717733408),(90,544997683828957216),(91,1342097980676988938),(92,12282388594),(93,11476754478),(94,12685041835),(95,16980091053),(96,17780392067639157665472765989098807306),(97,1302574),(99,8486434619096226684974),(100,15772123275),(104,11409711218),(105,131955220553809),(106,136904365744242),(107,111838108831314865574789138),(108,1035927981262946350),(109,100064887201838),(111,74962256289213463712219182),(112,8670987648019867975726),(113,1058469621382660119),(114,100617327837352),(115,623991301077699336354522193946),(116,134155586691186),(117,7637515049801597149216),(118,1918668573440794230794),(119,309519468155217188429051977754),(120,120410080772243),(122,4612122917621169643546),(123,129208120107191),(124,413),(125,16980025522),(126,12147990675),(127,129208120254671),(128,132505043869767),(129,132503030603822),(130,11611021358),(131,544997684231462919),(132,126456119320623),(133,123323420671536547729367072),(134,14697775197),(135,986350997067202592),(136,103363086532654),(137,12617965682),(138,23576710133417695275835402),(139,1085496718316495055),(140,2332742040212813377453618920415254),(141,103365368234030),(142,138550546153628),(144,129207784521867),(145,309521584070644009649404862496),(147,5111761499046967536030421218492446),(149,12282314866),(150,15772041355),(151,15772041262),(152,9298240000220116664352),(153,129204831215731),(154,12281856078),(155,136901547188390),(156,12617769107),(157,100066967830643),(158,132506923581613),(159,113809722327178),(160,15167807602),(161,454635022699863378487843325290119694991432),(162,126456052146222),(164,1992482575180009390086),(165,1135039063265132590),(166,4464621029224211734575),(167,136354609651826),(168,100616656707630),(169,1392686),(170,1482922),(171,92919940833326),(173,1044962120431624238),(174,1139511320367743022),(176,129208119640178),(179,132503030800430),(180,1053936882281431087),(181,1139497026381037614),(182,127004935774254),(183,69519064483545852848431127),(184,97318121644078),(185,97318256042030),(186,94018043166766),(187,8117414169228445196403),(188,16174653486),(189,15100797081),(190,15100797073),(191,136901479989383),(193,7342497225312352008637223834566662),(196,8523413684433464639535),(197,15503917263),(198,1085494517681938478),(199,222104838832168),(201,8855477585310865481842),(202,8523413689381266964527),(206,13208413748962376736809),(210,432),(211,100617260425262),(212,96767157788718),(213,15637749806),(214,1058472921126355058),(215,113652235457531251960594505),(217,96768365748270),(218,1085494518957285422),(220,72544035498868365467181078),(224,16711999695),(228,1121523315976249390),(229,307043890308155370335036063782),(230,127008760717358),(232,119311240388743),(233,132506654679086),(234,132503232192558),(235,1040455772629549103),(237,616549754395036687796541898776),(243,343044507361673531910620238909192190418976),(244,32340684347767820887670790),(245,1085494518957006894),(253,1558296054712582170),(255,1040455772629164078),(258,5111763977948954719381431925219374),(259,72846414752957380297039918),(263,752164366870962246),(264,9298240006267967193133),(268,97316510761006),(269,9298239996920775581728),(285,1121520566727778418),(294,13893034119),(304,15503990991),(305,4612167953620597448730),(311,544999334170386520),(319,1053968764427460658),(324,9150643533480057020530),(330,819754100241612915),(331,109416273159295822887477290),(333,127008089817135),(344,981898530502271091),(346,13893214406),(347,886401642377635721902182293551),(349,1585320401323032608),(351,1396146674501828646),(353,1396146674501730326),(354,1396146124410372118),(355,72543592885088743304986653),(356,7505377983706775189520537713655858),(369,995415927863992470),(376,311),(396,127008761307337),(405,517973337956999210),(409,138548934877277),(417,517972787932479526),(419,409868250168680467),(422,1062978720179241074),(424,4243188036147985244189),(437,1121523315976560841),(451,70730646877534465519370282),(484,1117019166458962054),(485,1053962723422486666),(488,14698569842),(490,481935193277063238),(504,131951059410991),(507,53332488683552),(512,851248505401106459),(520,4612194978516896579613),(522,108203325485551235583762470),(523,4612194984014454849553),(552,14295916658),(554,120410819158130),(557,134155586650226),(559,14161174642),(568,307045703955184262902547415072),(576,1135043461982658749),(611,30790016974870),(615,563003285842886688),(617,420),(628,17594266632214),(640,129207717552333),(644,53332488618016),(650,68727262249052),(651,108207494967663784778072111),(653,563016481593065532),(661,26391433527334),(664,486447589735653418),(672,508960090113040416),(673,544997684231667760),(674,74962256262181963698995232),(685,129208120270962),(687,15436898419),(688,15705333875),(691,1135026959375073312),(697,58830449360938),(711,8855419053355559501905),(712,891425031574052344718489616454),(713,896306371617738378730550288463),(716,4612194984015663063088),(726,9298140883638408863804),(729,4612203994514123972650),(730,9298276037814301646908),(757,1396198901304148006),(766,1085496716705276043),(776,1842022280675450907),(779,9298240005718076661856),(784,4612231017211466883163),(799,4612231017210728636476),(801,11437445227251558113302),(803,6288116497256650051988519800659990),(840,213856219643910),(846,224851335921670),(848,3449143),(853,119857237205085),(863,9298276032309361516649),(870,3186987),(873,3481903),(882,3547447),(883,14765744275),(886,1751930493697449994),(899,109412398870107956041179215),(900,3514703),(904,13356005721448725102666),(908,3514715),(913,124259109585010),(918,871584749913088801011032358944),(921,623989487689330235919275655198),(922,3449191),(923,3481959),(929,3416427),(930,3481963),(933,124259512238194),(934,136904366006386),(940,1135030266030686301),(944,3416435),(945,3449203),(946,11142297321521979711530),(950,9298276030116109803634),(954,563003285842821152),(958,1053968764359983142),(960,8855491084563197567006),(968,9298240005716868702286),(972,124259511984242),(974,1080987069696835665),(984,74960116147105199498666038),(1000,118761148833927),(1001,12986944727088460570656),(1016,9298140911124588765262),(1025,927841589400092719),(1096,9150621011629736509529),(1101,623994323983093688972834766890),(1103,14564294809),(1109,83571004678233),(1112,9298212975317508284491),(1113,3099395317540793450536),(1122,13825605679),(1125,13208413754460270772294),(1126,1058466323519627465),(1127,1499295),(1131,8043757789075523821683),(1145,9150638968851158327395),(1148,3514721),(1154,123709286916303),(1158,128658296430691),(1163,14698496147),(1164,3416445),(1165,213310893555784),(1178,108203104070562660382826534),(1179,1843312),(1182,11409866798),(1188,13208413754460270542886),(1189,8633787858466026315806),(1190,8634112177563386011744),(1191,424),(1194,14295441555),(1196,136351656902713),(1200,13960339591),(1202,10671595673),(1211,1918659564040838266886),(1212,1302675),(1213,9298275992726473170974),(1220,12282224787),(1221,13208332681418425950255),(1226,950359589014364275),(1231,1135043461982617789),(1233,132505044328583),(1234,12987016787981905428497),(1238,14698070130),(1241,945853788551544979),(1246,7464550728467797728579036809797680),(1247,9664323631),(1251,13577366650333239574576),(1252,15101272268),(1256,1053962723153494130),(1264,1099007517198532722),(1265,115462613950599),(1266,945869731268804746),(1274,416),(1279,819734300642893855),(1283,14698561741),(1285,106390785351392678063595552),(1302,886396504000112935318688727112),(1303,428),(1305,1139539913509298381),(1306,13577312604388663763017),(1309,1058473471284396146),(1312,13825720464),(1318,1302561),(1320,14497235079),(1321,113813010128967),(1325,14093590599),(1326,123151476981792),(1334,129206576603275),(1341,8670983144970466771151),(1346,8634112154473641828406),(1356,9298240006267967594703),(1358,9298240006267967471818),(1361,123155906789409),(1364,1053962173465280683),(1365,139103053611165),(1369,1302681),(1381,127006882013353),(1384,129207382007947),(1401,10268893322),(1412,121510733349021),(1418,1085496717980852429),(1431,14698537162),(1434,129207314809039),(1436,127558852821199),(1437,9335110971468507898056),(1438,117108257144966),(1440,15089954596491553226758),(1446,13356379571894910541922),(1447,3099404326940413845510),(1451,121510599155912),(1456,129206509478033),(1462,13892198471),(1481,1302663),(1484,123708346933398),(1487,13892763783),(1488,13892837511),(1503,13872514559911175979096),(1508,15100797085),(1509,1053962173465280650),(1521,114363102445643),(1523,118760544723082),(1527,14698537099),(1531,1035943376841785478),(1542,1135039063399309484),(1562,123155906691105),(1566,13825720367),(1570,1974368),(1590,12322906976431257542726),(1592,10671440006),(1597,124258908258418),(1598,2072672),(1600,134154512908402),(1611,12987016787981905813536),(1619,9298140884736309698590),(1634,1053962173465305226),(1637,1135030265493815389),(1641,2877899250978227568646),(1645,15772377295),(1647,13356577678601401155626),(1664,9150404784419448447030),(1665,13872496542763753201720),(1690,8265123242997524987979),(1710,14496981139),(1712,1837537373954220104),(1737,222654258995218),(1750,11812519982),(1786,940910601039015841510602686524),(1788,9298212975316300472413),(1795,108203104088588605979025455),(1804,13824811039),(1813,111225787635561995961163824),(1824,120411020255379)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2566992 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xe8442986170b5d 0x253c3a28b2f0046 0x5c4341823b03ca 0x240d9815703b2) (w 0x37c06a81970f32 0x20401980150aba 0x5c40d940238176 0x60605d89d081bf)) (q (w 0x54c01980150046 0x54409b4023802e 0x1674103403385e6 0x1b9c5038b09084e) (w 0x5e402a819708ba 0x20ca0a8c17500fa 0x26cc1fb87b5095a 0x474159845d1996))) (q (q (w 0x24c0ba868502a2 0x1394284411d8046 0x113c20284dd0812 0x59c0d9415186ea) (w 0xecc0a8835c830b 0x8c08e89a3165e 0x1540c28196823b 0x1f41e5845d0012)) (q (w 0x5460bc80930176 0x61641a83330a35 0x2a144088d010c19 0xc940c28832830f) (w 0x20a408e868502a2 0x15743a580230126 0x99c026411d80fa 0x47403e868502a3)))) (q (q (q (w 0x23cc43141858046 0x46c0ea81b28323 0x2f40c2808500a6 0x14e01180bb023a) (w 0x14c0bc81550079 0x1a14102403d8046 0x5c01e40538206 0xf43448022807b)) (q (w 0x27c55581768047 0x331402581651546 0x13c011801501b6 0x235c5f3403d802a) (w 0x860028dad0042 0x794025c2971059 0xf4070894f0e8a 0x54c01180db0abe))) (q (q (w 0x334669403d8d1e 0x26940fd84e9007e 0x20ac35581070802 0x1c7c40088270fca) (w 0x27c517871901f2 0xdd45e5404f8cc6 0x5141fa804f0222 0x13e419807d105e)) (q (w 0x5ac04f80df0235 0x20a2066caa3186a 0xf40668023009e 0x2fc0ab8196809f) (w 0x5540478009127a 0xf40a2804f01a2 0x3363558c96809f 0x11c401687d30089))))) (q (q (q (q (w 0x209441387e51056 0x1c2407c871f1002 0x20bc33180b5145e 0xf6027803d0046) (w 0xb464b80c109d1 0x1514420884d00d6 0xf443887f3101e 0x28bc02c871f0e12)) (q (w 0x13c331802301f2 0x54c414801700fa 0xf60a08174805b 0x226a016c02d0d1d) (w 0x5d2022c1e500fa 0x1502027c141173e 0x3e438f8413004a 0x60a012ca2f0e12))) (q (q (w 0x1a0c01640c180e2 0x1c440f280c681a3 0x212442785530b66 0x253c3a2884b108e) (w 0x2692063c55f0296 0x3c2b98cd3099a 0x3e438f886d0aa6 0x7449a82c481b7)) (q (w 0x100c03b83a10346 0x36c3ba84090836 0xd7c1ba80d903ca 0x5141fa81591796) (w 0x3e438f81a50dca 0x157c0a5894f0e6e 0x760638129024a 0x25840048d5d0125)))) (q (q (q (w 0x19bc20484a1064a 0x170c3ba84cf09d6 0x3e43bd885d10ca 0x2044075871080ef) (w 0x1dc00e880b150a 0x52c4a78745028a 0x164200ec0c70abe 0x2f2c348835f0e7a)) (q (w 0x1dd42678383001e 0x217c021887310ce 0x19240928129003a 0x52c4a78737028a) (w 0x20d200ec0c70abe 0x76063801d01ea 0x1e044a584091699 0x1fb43fa87330fde))) (q (q (w 0x157c0a5894f0e8a 0x3440168023003a 0x15c0e88a50803b 0x1d340a0804f0012) (w 0x540a9855d028a 0x60a00ec02d003a 0x1ac038802d868e 0x246c36680b68087)) (q (w 0x16642798a350426 0x325c03585b30b86 0x212c4238849014e 0x3e43a9871f106e) (w 0x1de3c88386809f 0x18b407685831459 0x14542a982150546 0x20ec3c8883d1bea)))))) (q (q (q (q (q (w 0x157c0a580250832 0x253c39b80f90ef6 0x29e09484eb0eea 0x8c068801d0261) (w 0x1a1400ec829002e 0x172c2e488b2816f 0x67413584a90946 0x13441a85670656)) (q (w 0x1cdc415882d121a 0x172c07640c7929e 0x674135862100ba 0x13441a879b018e) (w 0x1cdc415882d121a 0x5e40298827129e 0x2dc00e87e51066 0x1764008023002a))) (q (q (w 0x12b43da8141027d 0x5142ae88330ace 0x1740118015016e 0x30d4414801d0d12) (w 0x5400e817900a6 0x1c40358b4080a7 0x2004412804d0216 0x3e438f88351066)) (q (w 0x5402980b70fca 0x42c30880ee809b 0x20cc4128827105a 0x17607c871f106a) (w 0x1f92038c1b30235 0x8c05b804d00ba 0x136414801500a6 0x21b445885530059)))) (q (q (q (w 0x1ac4a7874510ca 0x74344804c80a7 0xd7c107401d802e 0xc6018801c809b) (w 0x69c25082670591 0x15042a9857f015a 0x1cdc41b884d108e 0x20bc2698763129e)) (q (w 0xd1c04d405d8002 0x20941d3808b00d6 0x2c417894f0e8a 0x104c0a1409b8002) (w 0x20ec05983a7192e 0x1c2438f80b50136 0x26e07c882f145e 0x6441d3806b0059))) (q (q (w 0x253c3a2809b1082 0x2e02e80010016 0x252c0098267034d 0x17400587ed0fce) (w 0x20bc000866300b2 0x20f46fc8c968003 0x4093800b0027 0x5c41780f90e3e)) (q (w 0x840b380e48003 0x16c0418003034e 0x22c0f281528007 0x218c426884110d6) (w 0x4001894f0e8a 0xc400a801d0046 0x20e400b80428003 0x2114429894d1a6a))))) (q (q (q (q (w 0x253c3a280010fd6 0x601180150062 0x24089815d133d 0xfd439181a700c2) (w 0x409a80b901d2 0x600e80150aba 0xe34186890295 0x794203804d1279)) (q (w 0x154c38885b30742 0x2e4238849109e 0x862af80031059 0xd0c1af800f006d) (w 0x65c17781370332 0xb60198079020a 0x3e438f8a0b1069 0x1d140058683005a))) (q (q (w 0xc341882f129e 0x2e41580210abe 0x329c3fa80950575 0x1c7c3a287ed1296) (w 0x3e44a780210016 0x157c001882f0d06 0x7400080170d12 0x5d2005c8290046)) (q (w 0x213a010c08102fe 0x28d4053402d809e 0x210c3c8807701ea 0x14a018c0f90ea6) (w 0x104c38383d506c6 0x253c3a285530062 0x3e438f8013005a 0x20ec01280e68027)))) (q (q (q (w 0x1a0c093802d0026 0xc0058023105e 0x302009c0010abe 0x1a2400940258aa6) (w 0x1ac01240138002 0x20e41a3894f0e8a 0x214442288531a6a 0x2c00b80130fd6)) (q (w 0x4011855f0006 0x184010812a8007 0x4001813507ea 0xf2a000c0c3003a) (w 0xe03e817508ba 0x2005c99f08b5 0xc942da40138d0e 0x4c0a880150126))) (q (q (w 0x56000868d002a 0x114403880bd0015 0x1574009803d0eda 0x14c2005c01500fa) (w 0x1fd43f387e90f02 0x38ac41a40158fde 0x1d4c41788331056 0x2c123882d01f2)) (q (w 0x4346807d0026 0x6000868b02a6 0x209c3e582631069 0xd2005c82d104a) (w 0x20b2009c19702da 0x253c3a2801d99be 0x404881748043 0x3ec00940238ac2))))))) (q (q (q (q (q (q (w 0x4bc2b080810002 0x24c09783250b6a 0xde40d5815a804b 0x19d4640845f02ea) (w 0x1a3c07d81970126 0xb60008081004a 0x20bc04885510041 0x53c2a8801c8043)) (q (w 0x1d14417802102ea 0x1a1c09781e5129e 0x28c012802d0002 0x8e03e80228043) (w 0x401180510025 0x8403e85610102 0xde456581a88027 0x4c042811b0326))) (q (q (w 0x8400080bb017a 0x8608f88268027 0x1b9a009c01302a5 0x62c18c891716ae) (w 0x1f42b081ff02ea 0xdcc55440238002 0x8e000802300fa 0x1f46d685711551)) (q (w 0x40e68174804b 0xf2c22e807d0ac2 0x8e03e80230176 0x3ec016c1d3032d) (w 0x16b441940318102 0xc9401180550067 0xc40da81970126 0x4009807d0ac2)))) (q (q (q (w 0x18fc41340238102 0x2a018c8351052 0x2e3f287cb0042 0x65c02881eb02e9) (w 0x40098561036a 0x54c03e80230102 0x62c2408c808043 0x444042868508be)) (q (w 0x4010818d02ea 0x604011c0bb0026 0xb201ac02100fa 0x24c01a800b00aa) (w 0x1f400980010d0a 0x46a005c0230102 0x2c00080bd03a6 0x2e0a980130042))) (q (q (w 0xd7422b8ccb14b9 0x9420282b50812 0x3f434580fb0aea 0x2040e4819700a2) (w 0x1584000800b06d6 0x40ba837300fa 0x4c05d80028027 0x128408f802e8043)) (q (w 0x11428482c70b1e 0x1d6403e81e5002a 0x3f43e580130042 0x5d402880fb0d16) (w 0x1f42b081c9032e 0x4e04080010016 0x5600081c10015 0x212c63682190f39))))) (q (q (q (q (w 0x1d4c4de8867107e 0x28bc07c80450e12 0xc345807d048e 0x15ec2be835f002a) (w 0x3ec00981730aee 0x65c05d817500a2 0x2c03e85610392 0x2001c0810002)) (q (w 0x4e03e8561039a 0x65c34580fd1545 0x403e85610392 0x5d4001800b0102) (w 0x36b2001c1530026 0xdcc043401382e2 0x290200ac0010016 0x54000816d0026))) (q (q (w 0x4e0a98081032e 0x253c3a2801d105d 0x1a0c0aa81e5012e 0x4c06a85510002) (w 0x2c34480030016 0x1afc70340018186 0xe408886510da 0x1a8415f816f098d)) (q (w 0x336c61e400b89a6 0xd4463e40138002 0x27c3f288270f96 0x256400540158002) (w 0x2fdc4008a33113e 0x99c2af80011aba 0xa544ca80050152 0x1600980150126)))) (q (q (q (w 0x2fc0b48bef1879 0x137450382e28017 0xa544ca80a901e2 0x12a005c00b0126) (w 0x51c551401b8036 0x5a4111801b02ca 0x24c14a80a5000e 0x1d0c00580150d0e)) (q (w 0x794000800513ea 0x157c54c8c3c800b 0x1fc4bb40078002 0x340c1bf82df022a) (w 0x1a44a4824904de 0x6843b28627020e 0x20cc4008835104e 0x1b4c07c876f1056))) (q (q (w 0xfd4417894f0e6e 0x5c005c7e5187a 0x1940cb81c3000e 0x20aa003c1e50002) (w 0x20b441780030b66 0x4003894f0e6e 0x17ca001c00503ca 0x15fc0d0856b16da)) (q (w 0x1d4c41588331002 0x20bc4a7873701f2 0x157c61e85b90b82 0x1e61e8000800b) (w 0xe00180050001 0x20cc40082b71059 0x253c39b80059056 0xe0008003105e)))))) (q (q (q (q (q (w 0xb740ed40158d06 0x63c13582bf05b6 0x1a84295824b0492 0x2aa00dc1a109a6) (w 0x1b4400d81e50422 0x2a741d083471b26 0x1a454c8b61104e 0x20ac031879b187a)) (q (w 0x200400dc5a50abe 0x1c3406b40218fca 0x7a434e859304d6 0x46404c80cf022a) (w 0xd0c2c0858303de 0x145c48681a10b66 0x1cdc4158835105a 0x1d0c4008023929e))) (q (q (w 0x843f289f50ec2 0xc0008015105e 0x18ac13f4003802e 0x26406781e904d6) (w 0x161c1a181cb0232 0x200441685170342 0x1cdc3f2882b1066 0x562698763129e)) (q (w 0x20a2010c6850005 0x564346882701ea 0x25542fe8008804b 0x25643cd8073013a) (w 0xb401282c2805b 0x6840318b1519b6 0x30f400084d30d42 0x8441a855f0006)))) (q (q (q (w 0x20043f2882b0002 0x9ac16f82be804b 0x1e6c080877c805b 0x20ac0d08063187a) (w 0xfc4bb402f8002 0xcac2b9800f0b96 0x3c00881e8801f 0x262c307802d04ea)) (q (w 0x1fd44a581a1033a 0x1fb44bd87f30fde 0x1a844a78737005e 0x3e00084d30ec6) (w 0x201c14e8d610a35 0x1a434681490d3a 0x183c0d780a100de 0x2044542880f1a02))) (q (q (w 0x3c40487e1030e 0x134c3b787370ec6 0x401280f9129e 0xc34480210006) (w 0x1cc4ac4003802e 0x30f400482bf1466 0x3ec03d826700a2 0x1a84001855f02aa)) (q (w 0x20ac00081a109a6 0x92c41740118d06 0x2a010c19b0a56 0x5540f280010026) (w 0x6c417400b8006 0x5540f280210016 0x1f9400080030022 0x1a0c00a40039002))))) (q (q (q (q (w 0x1d14011400b8cc6 0x20bc2698763129e 0x15ca005c7e50016 0x8e41af840917c6) (w 0x1cdc20a88cb0a86 0x2c4004011929e 0x1a24001c0010006 0x1a3409188288017)) (q (w 0x17b44198013104e 0x1694001800b106a 0x3a005c0030d0a 0x1a1400580030d12) (w 0x8e41a1400f8006 0x10141d0835f0b62 0x200c4ff842f0806 0x1f84404894f0e8a))) (q (q (w 0x2c007880b150a 0xe00b80010006 0x2d840398b3d0139 0xd0a005c79b0f6a) (w 0x1ec2de400f8396 0x17c0444015878a 0x8670c80008037 0x1c07f81c10035)) (q (w 0x15840eb401b8006 0x400180070036 0x6e03a80008007 0x54047822f1819) (w 0x3a00acad100f6 0x22007c235046e 0x157c00680238212 0x1a0c34480010382)))) (q (q (q (w 0x360018007049a 0x8d43be8a53138d 0x20ac1d085b30472 0x441781c1004e) (w 0x27d43a180f90ea6 0x34344882d106a 0xa006c683000e 0x1c033800701ee)) (q (w 0xf0c0904025801a 0x9c0118000804f 0x2cec54c40238abe 0x1f44158844f119a) (w 0x8e2af802313c6 0x20cc331800f0021 0x72007c82f105a 0x243420a800f0472))) (q (q (w 0x20cc416882b105e 0x27d43a184d30e6a 0x3401280230002 0x209a007c003000e) (w 0x20d44148123022e 0x1a142d285ed1066 0x2efc41a40118d1a 0x2ce4250857d1066)) (q (w 0x442b086850316 0x3c00680f90ede 0x9340044011800e 0xf2200ec10917de) (w 0x400e82b10d1a 0x1c0068011001e 0x20a2001c0170006 0xa006c825019a)))))))) (q (q (q (q (q (q (w 0x34417400f919e 0x460998c70801b 0x1044414401d9726 0x20bc0368825106a) (w 0xa011c6830006 0x231400040118022 0x960e080238046 0x1df402b8a5b0acd)) (q (w 0x6840b1813317de 0x20a441588010012 0x9401180030002 0x2e4c00189790d06) (w 0xa011c00f0006 0x8c012c16502be 0x23e439688288047 0x58c51784e501ba))) (q (q (w 0x2409d804709be 0x22aa013c0230006 0x34419854112ca 0xc412882f1052) (w 0x8c0138a2f11f2 0xc5c9800312f2 0x15840ca8004801b 0x134c39a801d000b)) (q (w 0x3401180030002 0x3c0018b93105e 0x76344800d804a 0xfdc3d886431121) (w 0x8e0d286e5018a 0x6240118647100d 0x3740d289590dca 0x158424984e5018a)))) (q (q (q (w 0x4cc27184df02c6 0x409d8009008e 0x4cc00440238006 0xc940188832804b) (w 0x256426382670126 0x20040b180c501ba 0x7401180030d0a 0x360018979001a)) (q (w 0x3400ecb930005 0x360018a4d001e 0x8e3738ad10011 0x390434680150011) (w 0x272401185030022 0x32008c00d0a02 0x1a2c01940158d0e 0x4e41928015001a))) (q (q (w 0x8e0088003004a 0xc940b180490065 0x54004812d0192 0x4401189890006) (w 0x340018bc90006 0x8e345800c8023 0x1e6c4168417105d 0x5f41f88825106a)) (q (w 0x3400880150d1a 0x6e200ac0010006 0x8c4ac868d000a 0x134c39a8163018a) (w 0x442b0800103ae 0x3c001800d002a 0x5ec0064005803a 0x4d2001c0050006))))) (q (q (q (q (w 0x692002c0030036 0x3e065800d8076 0x1422008c0050fc9 0x34c00b821b021a) (w 0x17aa00ac0030d06 0x763a589ad04ce 0x20ba00ac6890029 0x12b400b88250a82)) (q (w 0x8e3da88291066 0x5c001810f0acd 0x20cc25680230d0a 0x5641487b5002a) (w 0x1c000817d137d 0x20a200ac015104a 0x62c2508373011a 0x8e00a8261002a))) (q (q (w 0x1ed4400800f1055 0xfd409a80010fca 0x3d2007c003002a 0x8c007402582b2) (w 0x336c0f3400f802e 0x200400180011052 0x4d434186890d16 0x1924011801507ea)) (q (w 0x7440040278006 0xc00a83f5026a 0x1a2c0f38828803b 0x4d440086490002) (w 0x1dd2016c00307ea 0xc2b384eb0072 0x209c07c877b0ea6 0xbe41a882d0b86)))) (q (q (q (w 0x72016c6830059 0x20ac01681a105e2 0x41fa81351002 0x1a2401180270aba) (w 0x20ba00ec003002a 0x4d44008959029a 0x20cc001801507ea 0x4011882b003a)) (q (w 0x4b40578008804f 0x1b9415f82671742 0x4d440081a1034a 0xb6000800307ea) (w 0x9c00f84ad1889 0x2004419882b005a 0x256400780010f6a 0xfd409a8023003a))) (q (q (w 0x3a00ac003002a 0x3e00a816502be 0x36001800d0001 0x102420e8a6d0015) (w 0x20bc41a88270eea 0x3c07988290436 0x1a005c6830026 0xc2ad800103ae)) (q (w 0x20ac0d08028802b 0xc40088291066 0x2c00a80010b4a 0x94006400b8cc6) (w 0x20a44158827106a 0x2c3f2801d9002 0x440098015105e 0x2a00ac6850017)))))) (q (q (q (q (w 0x1fc4334401f8d12 0x246403a88391086 0x28ec0cc82c50dbe 0x65c13385c10b2e) (w 0xa2463d834d0c4a 0x24249807b13c2 0x640a080c50312 0x156c09e800102c2)) (q (w 0x5400580130006 0x75c0008803003e 0x2600180010ab6 0x2400a80130039) (w 0x263f280050fca 0x2cd4482845514f5 0x2e0048003000e 0x20ac00380e30019))) (q (q (w 0xc00581ad1002 0x5c00887e50012 0x3c0208020800f 0x20ac058800c8013) (w 0x2640080030012 0x400780411879 0x20bc017882a8017 0x2c32486831052)) (q (w 0x1f9434480070012 0x1d402f88248013 0x20a2005c001001e 0x2bcc4f240118ace) (w 0x3c00d882517de 0xc0a0800307a2 0x1e00580070aba 0x2d44a484a3169d)))) (q (q (q (w 0xac41783cf08e2 0x1cd406280cf0d0a 0x30f4269800d07ea 0x20a4419882b0342) (w 0x2c000800f0006 0x4e40086630012 0xf3c09486ed1235 0x12a4062802b01ea)) (q (w 0x4461e800d0946 0x20cc41a882b104e 0x400780031052 0x1c00980090016) (w 0x1f9400287e51002 0x1e3458003802e 0xc00784bb0535 0x252449b40098002))) (q (q (w 0x340628b9906be 0x200441588330342 0x134c39a800f0002 0x1f940018009000e) (w 0x63f28005002e 0x8ab3001d 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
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
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have good : Claims4 f s2566992 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z4035 u32 32) u96 96),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1058,(R (R Z2006 u71 71) u111 111),Z2904⟩,⟨Z395,Z1264,(R u98 Z2157 98),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z597,(R Z1445 u96 96),Z2357,Z3644⟩,⟨Z816,(R u34 Z1802 34),Z2653,Z3877⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4063,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1107 82),Z2040,(R (R Z2961 u123 123) u125 125)⟩,⟨(R u1 Z426 1),(R u18 Z1303 18),Z2223,Z3333⟩,⟨Z628,(R (R Z1498 u77 77) u125 125),Z2379,Z3759⟩,⟨Z935,Z1852,(R Z2697 u114 114),Z3909⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4112,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2064,(R Z3013 u114 114)⟩,⟨(R Z510 u66 66),(R Z1364 u59 59),(R u107 Z2259 107),Z3489⟩,⟨Z715,(R Z1549 u96 96),(R Z2459 u64 64),Z3801⟩,⟨(R Z969 u81 81),Z1893,Z2753,Z3936⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4155,(R u7 Z307 7),(R u7 Z307 7)⟩,(R Z1232 u96 96),Z2109,(R Z3121 u123 123)⟩,⟨(R u107 Z548 107),Z1403,(R (R Z2327 u77 77) u125 125),Z3575⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1752,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3835⟩,⟨(R u82 Z1012 82),(R u98 Z1936 98),Z2789,Z3964⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4044,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1069,Z2011,Z2922⟩,⟨(R Z401 u71 71),Z1271,(R u98 Z2163 98),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z604,Z1453,Z2362,Z3686⟩,⟨(R Z827 u96 96),(R u34 Z1813 34),Z2664,Z3883⟩⟩,⟨⟨⟨Z174,(R (R Z4070 u32 32) u96 96),Z174,Z174⟩,(R u82 Z1114 82),Z2044,Z2968⟩,⟨(R u65 Z446 65),(R u82 Z1322 82),Z2240,Z3341⟩,⟨Z633,Z1509,(R u63 Z2390 63),Z3764⟩,⟨Z949,Z1867,Z2710,Z3916⟩⟩,⟨⟨⟨(R (R Z244 u71 71) u77 77),Z4128,(R (R Z244 u71 71) u77 77),(R (R Z244 u71 71) u77 77)⟩,Z1186,Z2083,Z3071⟩,⟨Z517,Z1370,Z2276,Z3496⟩,⟨(R Z719 u77 77),(R u63 Z1568 63),(R u128 Z2477 128),Z3810⟩,⟨(R u18 Z981 18),(R Z1900 u97 97),Z2761,Z3945⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4159,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1236,(R u34 Z2122 34),(R (R Z3198 u61 61) u64 64)⟩,⟨Z555,(R Z1415 u32 32),Z2331,Z3589⟩,⟨Z779,(R u107 Z1777 107),(R (R Z2616 u55 55) u59 59),Z3848⟩,⟨Z1027,(R u98 Z1943 98),(R Z2804 u114 114),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4049,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1076,Z2017,(R (R Z2935 u59 59) u61 61)⟩,⟨Z405,Z1280,(R u107 Z2205 107),Z3317⟩,⟨Z612,(R Z1470 u61 61),Z2368,Z3733⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),(R Z2673 u50 50),Z3895⟩⟩,⟨⟨⟨Z187,(R (R Z4076 u32 32) u96 96),Z187,Z187⟩,(R u82 Z1121 82),Z2052,Z2978⟩,⟨Z486,(R u82 Z1329 82),(R Z2247 u43 43),Z3439⟩,⟨Z671,Z1532,(R u63 Z2402 63),Z3774⟩,⟨Z953,(R Z1877 u33 33),(R (R Z2726 u55 55) u61 61),Z3923⟩⟩,⟨⟨⟨Z282,Z4135,Z282,Z282⟩,Z1211,(R u107 Z2093 107),(R (R Z3092 u59 59) u64 64)⟩,⟨(R Z536 u43 43),(R (R Z1389 u95 95) u123 123),(R Z2299 u61 61),Z3524⟩,⟨Z723,(R u63 Z1573 63),Z2488,Z3823⟩,⟨(R u82 Z998 82),(R u34 Z1906 34),(R Z2776 u50 50),Z3952⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4163,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1247,(R u34 Z2134 34),(R u128 Z3214 128)⟩,⟨Z559,Z1428,Z2339,Z3613⟩,⟨Z786,(R u107 Z1781 107),Z2630,Z3860⟩,⟨Z1043,(R u98 Z1950 98),Z2872,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4056,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1087 18),Z2025,Z2948⟩,⟨(R u1 Z420 1),Z1288,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3323⟩,⟨Z616,(R (R Z1494 u77 77) u95 95),Z2375,Z3739⟩,⟨Z917,(R u98 Z1839 98),Z2681,Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4105,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u7 Z1141 7),Z2057,Z2995⟩,⟨Z495,Z1341,(R u107 Z2254 107),Z3462⟩,⟨Z695,Z1536,Z2450,Z3791⟩,⟨Z963,Z1886,(R (R Z2748 u119 119) u125 125),Z3930⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4139,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1218,Z2100,(R u128 Z3109 128)⟩,⟨Z543,(R (R Z1393 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3559⟩,⟨(R u7 Z735 7),(R u98 Z1736 98),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3829⟩,⟨(R u82 Z1008 82),(R u34 Z1917 34),Z2782,Z3958⟩⟩,⟨⟨Z353,(R Z1256 u17 17),(R u98 Z2148 98),(R u128 Z3219 128)⟩,⟨Z588,Z1440,Z2344,Z3635⟩,⟨Z807,(R u107 Z1792 107),(R (R Z2645 u119 119) u123 123),Z3868⟩,⟨Z1051,(R u7 Z1962 7),(R (R Z2884 u55 55) u64 64),(R (R Z4019 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4038,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1063,(R (R (R Z2008 u71 71) u111 111) u119 119),(R u128 Z2905 128)⟩,⟨Z398,Z1265,(R u98 Z2158 98),(R u128 (R u127 Z3291 127) 128)⟩,⟨Z598,(R Z1446 u96 96),Z2358,Z3661⟩,⟨Z818,(R u34 Z1810 34),Z2654,Z3880⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4064,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z1108 82),Z2041,(R (R Z2964 u123 123) u125 125)⟩,⟨(R u65 Z434 65),(R u18 Z1306 18),Z2235,Z3335⟩,⟨Z630,(R (R (R Z1499 u77 77) u95 95) u125 125),Z2380,Z3760⟩,⟨Z937,Z1854,(R Z2699 u114 114),Z3912⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4113,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2070,(R Z3015 u114 114)⟩,⟨(R Z511 u66 66),(R Z1366 u59 59),Z2262,Z3491⟩,⟨Z716,(R Z1550 u96 96),(R Z2460 u64 64),Z3803⟩,⟨Z970,Z1894,Z2755,Z3937⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4156,(R u7 Z308 7),(R u7 Z308 7)⟩,(R Z1233 u96 96),(R Z2115 u97 97),Z3177⟩,⟨Z550,Z1404,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3578⟩,⟨(R (R (R (R Z776 u71 71) u77 77) u95 95) u111 111),Z1765,Z2594,Z3837⟩,⟨Z1021,(R u98 Z1937 98),Z2795,Z3965⟩⟩⟩,⟨⟨⟨⟨Z88,Z4045,Z88,Z88⟩,(R Z1070 u81 81),Z2013,Z2932⟩,⟨(R Z402 u71 71),Z1273,Z2166,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z606,Z1455,Z2363,Z3697⟩,⟨(R Z828 u96 96),(R u98 Z1826 98),Z2665,Z3884⟩⟩,⟨⟨⟨Z176,(R (R Z4073 u32 32) u96 96),Z176,Z176⟩,(R u82 Z1115 82),Z2045,Z2969⟩,⟨(R u65 Z447 65),(R u82 Z1323 82),Z2241,Z3382⟩,⟨Z634,Z1510,(R u63 Z2392 63),Z3765⟩,⟨Z950,Z1868,(R (R Z2721 u55 55) u61 61),Z3917⟩⟩,⟨⟨⟨Z275,Z4129,Z275,Z275⟩,Z1189,(R (R Z2086 u33 33) u43 43),Z3085⟩,⟨Z518,Z1375,Z2283,Z3506⟩,⟨(R Z720 u77 77),(R u63 Z1569 63),(R u128 Z2478 128),Z3813⟩,⟨(R u18 Z983 18),(R Z1901 u97 97),Z2762,(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4160,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1239,(R u34 Z2125 34),(R (R Z3199 u61 61) u64 64)⟩,⟨(R u107 Z556 107),(R Z1420 u32 32),Z2332,Z3591⟩,⟨Z781,Z1778,(R (R Z2619 u55 55) u59 59),Z3849⟩,⟨Z1032,(R u98 Z1944 98),(R Z2805 u114 114),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4050 u32 32) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1077 18),Z2019,(R (R Z2938 u59 59) u61 61)⟩,⟨Z406,(R Z1282 u81 81),(R u107 Z2211 107),Z3318⟩,⟨Z613,(R Z1471 u61 61),Z2370,Z3735⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),Z2678,Z3897⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z4077 u32 32) u96 96),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1129,Z2053,(R Z2989 u50 50)⟩,⟨Z488,(R u82 Z1331 82),(R u107 Z2250 107),Z3445⟩,⟨Z674,Z1533,Z2435,Z3784⟩,⟨Z960,Z1880,Z2736,Z3924⟩⟩,⟨⟨⟨Z287,Z4136,Z287,Z287⟩,Z1212,(R u107 Z2094 107),(R (R Z3093 u59 59) u64 64)⟩,⟨Z539,(R (R Z1390 u95 95) u123 123),(R Z2300 u61 61),Z3540⟩,⟨Z724,(R u34 Z1719 34),Z2499,Z3826⟩,⟨(R u82 Z999 82),(R u34 Z1910 34),(R Z2778 u50 50),Z3955⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4164,(R u7 Z319 7),(R u7 Z319 7)⟩,Z1248,(R u34 Z2135 34),(R u128 Z3215 128)⟩,⟨Z565,Z1429,Z2341,Z3620⟩,⟨Z795,(R u107 Z1789 107),Z2636,Z3861⟩,⟨(R Z1044 u17 17),Z1955,(R (R Z2880 u55 55) u64 64),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4059,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1089 18),Z2028,Z2958⟩,⟨(R u1 Z421 1),(R u18 Z1290 18),(R (R u107 Z2220 107) u123 123),Z3325⟩,⟨Z617,(R (R Z1495 u95 95) u125 125),Z2376,Z3745⟩,⟨Z922,(R u98 Z1840 98),Z2682,(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4108,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1151 u55 55),Z2058,Z2997⟩,⟨Z497,Z1343,(R u107 Z2256 107),Z3465⟩,⟨Z709,Z1545,Z2453,Z3792⟩,⟨(R Z964 u81 81),Z1887,(R Z2749 u119 119),Z3931⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4140,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1224,(R u107 Z2102 107),(R u128 Z3110 128)⟩,⟨Z544,Z1394,(R (R Z2324 u77 77) u111 111),Z3560⟩,⟨Z747,(R u98 Z1739 98),Z2525,Z3830⟩,⟨(R u82 Z1009 82),(R u34 Z1918 34),Z2783,Z3959⟩⟩,⟨⟨(R u7 Z363 7),(R Z1259 u17 17),(R u98 Z2151 98),Z3222⟩,⟨Z590,(R Z1441 u96 96),Z2345,Z3639⟩,⟨Z810,(R Z1795 u97 97),(R (R Z2646 u119 119) u123 123),Z3873⟩,⟨Z1052,(R u7 Z1971 7),(R u128 Z2900 128),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4040,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1064,(R (R (R Z2009 u71 71) u111 111) u119 119),(R Z2908 u119 119)⟩,⟨Z399,Z1267,(R u98 Z2160 98),(R u128 (R u127 Z3292 127) 128)⟩,⟨Z599,Z1447,Z2359,Z3670⟩,⟨Z821,(R u34 Z1811 34),Z2655,Z3881⟩⟩,⟨⟨⟨Z172,(R (R Z4067 u32 32) u96 96),Z172,Z172⟩,(R u82 Z1109 82),Z2042,Z2965⟩,⟨(R u65 Z440 65),(R u82 Z1316 82),Z2236,Z3337⟩,⟨Z631,Z1500,Z2381,Z3762⟩,⟨(R Z940 u17 17),Z1860,Z2700,Z3913⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4124,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2071,(R Z3016 u114 114)⟩,⟨Z512,(R Z1367 u59 59),Z2267,Z3493⟩,⟨Z717,(R Z1552 u96 96),(R u128 Z2473 128),Z3806⟩,⟨(R u18 Z972 18),Z1898,Z2756,Z3939⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4157,(R u7 Z309 7),(R u7 Z309 7)⟩,(R Z1234 u96 96),Z2117,Z3194⟩,⟨(R u107 Z551 107),Z1410,Z2329,Z3579⟩,⟨Z777,(R (R Z1768 u33 33) u43 43),Z2598,Z3839⟩,⟨Z1023,(R u98 Z1938 98),(R Z2800 u114 114),(R (R Z3966 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4046,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1072 u81 81),Z2014,(R (R Z2933 u59 59) u61 61)⟩,⟨(R Z403 u71 71),Z1274,(R u107 Z2198 107),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z607,Z1464,Z2364,Z3706⟩,⟨(R Z829 u96 96),(R u98 Z1827 98),(R Z2670 u50 50),Z3885⟩⟩,⟨⟨⟨Z184,(R (R Z4074 u32 32) u96 96),Z184,Z184⟩,(R u82 Z1119 82),Z2046,Z2971⟩,⟨(R u65 Z452 65),(R u82 Z1325 82),Z2242,Z3385⟩,⟨Z639,Z1519,(R u63 Z2396 63),Z3771⟩,⟨Z951,Z1872,(R (R Z2722 u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨Z276,Z4131,Z276,Z276⟩,Z1192,(R (R Z2088 u33 33) u43 43),Z3087⟩,⟨Z524,Z1381,Z2285,Z3517⟩,⟨(R Z721 u77 77),(R u63 Z1571 63),(R u128 Z2481 128),Z3816⟩,⟨(R u18 Z985 18),(R Z1903 u97 97),Z2767,Z3949⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4161,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1242,(R u34 Z2128 34),(R (R Z3200 u61 61) u64 64)⟩,⟨(R u107 Z557 107),Z1423,Z2333,Z3595⟩,⟨Z782,Z1779,(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨Z1038,(R u98 Z1948 98),Z2859,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4053,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1081 18),Z2020,Z2946⟩,⟨(R u1 Z408 1),(R Z1285 u81 81),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3319⟩,⟨Z614,(R Z1473 u61 61),Z2371,Z3737⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),Z2679,Z3900⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4078 u32 32) u96 96),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u7 Z1132 7),Z2055,(R Z2990 u50 50)⟩,⟨Z489,(R u82 Z1332 82),(R u107 Z2252 107),Z3456⟩,⟨Z687,Z1534,Z2446,Z3787⟩,⟨Z961,Z1881,Z2745,(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨⟨Z288,Z4137,Z288,Z288⟩,Z1214,Z2096,(R (R Z3094 u59 59) u64 64)⟩,⟨Z541,(R Z1391 u123 123),(R Z2302 u61 61),Z3543⟩,⟨(R u7 Z726 7),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3827⟩,⟨(R u82 Z1000 82),(R u34 Z1911 34),(R Z2779 u50 50),Z3956⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4167,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1251,(R u34 Z2137 34),(R u128 Z3216 128)⟩,⟨Z575,Z1430,Z2342,Z3632⟩,⟨Z804,(R u107 Z1790 107),(R (R Z2641 u119 119) u123 123),Z3864⟩,⟨(R Z1046 u17 17),Z1958,(R (R Z2881 u55 55) u64 64),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4060,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1094 18),Z2031,(R (R Z2959 u123 123) u125 125)⟩,⟨(R u1 Z423 1),(R u18 Z1293 18),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3327⟩,⟨Z621,(R (R (R Z1496 u77 77) u95 95) u125 125),Z2377,Z3756⟩,⟨Z926,(R u98 Z1841 98),Z2692,Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4109,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1156,Z2060,Z2998⟩,⟨Z498,Z1349,(R u107 Z2257 107),Z3467⟩,⟨Z712,Z1546,(R Z2456 u64 64),Z3793⟩,⟨(R Z966 u81 81),Z1888,(R (R Z2750 u119 119) u125 125),Z3934⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4153,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1227,(R u107 Z2103 107),Z3113⟩,⟨(R u107 Z545 107),Z1397,(R (R (R Z2325 u77 77) u111 111) u125 125),Z3572⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3831⟩,⟨(R u82 Z1010 82),(R u34 Z1922 34),Z2787,Z3960⟩⟩,⟨⟨Z391,(R Z1260 u17 17),(R u98 Z2152 98),(R Z3228 u125 125)⟩,⟨Z593,(R Z1442 u96 96),Z2354,Z3641⟩,⟨Z812,Z1799,Z2647,Z3874⟩,⟨Z1053,(R Z1979 u55 55),Z2901,Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4041,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1065,(R (R (R Z2010 u71 71) u111 111) u119 119),Z2912⟩,⟨(R Z400 u71 71),Z1268,(R u98 Z2161 98),(R u128 (R u127 Z3293 127) 128)⟩,⟨Z600,Z1452,Z2361,Z3680⟩,⟨(R Z826 u96 96),(R u34 Z1812 34),Z2656,Z3882⟩⟩,⟨⟨⟨Z173,(R (R Z4069 u32 32) u96 96),Z173,Z173⟩,(R u82 Z1113 82),Z2043,Z2966⟩,⟨(R u65 Z441 65),(R u82 Z1319 82),Z2239,Z3339⟩,⟨Z632,Z1507,(R u63 Z2385 63),Z3763⟩,⟨Z948,Z1866,Z2706,Z3914⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4127,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1182,Z2074,(R Z3017 u114 114)⟩,⟨Z513,Z1369,Z2275,Z3495⟩,⟨(R Z718 u77 77),(R u63 Z1566 63),(R u128 Z2475 128),Z3809⟩,⟨(R u18 Z974 18),(R Z1899 u97 97),Z2757,Z3940⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4158,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1235,(R u34 Z2119 34),Z3195⟩,⟨(R u107 Z554 107),Z1414,Z2330,Z3582⟩,⟨Z778,(R (R Z1770 u33 33) u43 43),(R (R Z2615 u55 55) u59 59),Z3847⟩,⟨Z1025,(R u98 Z1942 98),(R Z2802 u114 114),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4048,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1074 u81 81),Z2016,(R (R Z2934 u59 59) u61 61)⟩,⟨(R Z404 u71 71),Z1277,(R u107 Z2200 107),(R u128 (R Z3316 u96 96) 128)⟩,⟨Z610,(R Z1469 u61 61),Z2365,Z3726⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1828 98),(R Z2671 u50 50),Z3886⟩⟩,⟨⟨⟨Z185,(R (R Z4075 u32 32) u96 96),Z185,Z185⟩,(R u82 Z1120 82),Z2047,Z2977⟩,⟨(R Z455 u77 77),(R u82 Z1328 82),Z2243,Z3427⟩,⟨Z643,Z1520,(R u63 Z2398 63),Z3773⟩,⟨Z952,(R Z1875 u33 33),(R (R Z2724 u55 55) u61 61),Z3919⟩⟩,⟨⟨⟨Z277,Z4132,Z277,Z277⟩,(R Z1203 u32 32),(R u107 Z2091 107),Z3091⟩,⟨Z529,(R Z1388 u95 95),(R Z2297 u61 61),Z3521⟩,⟨(R Z722 u77 77),(R u63 Z1572 63),(R Z2483 u111 111),Z3817⟩,⟨(R u82 Z997 82),Z1905,Z2768,Z3951⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4162,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1245,(R u34 Z2131 34),(R (R Z3201 u61 61) u64 64)⟩,⟨(R u107 Z558 107),Z1424,Z2335,Z3596⟩,⟨Z784,(R u107 Z1780 107),Z2623,Z3858⟩,⟨Z1039,(R u98 Z1949 98),Z2871,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4055,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1083 18),Z2021,Z2947⟩,⟨(R u1 Z411 1),(R Z1286 u81 81),(R (R u107 Z2218 107) u111 111),Z3321⟩,⟨Z615,Z1478,Z2374,Z3738⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1838 98),Z2680,Z3901⟩⟩,⟨⟨⟨Z194,Z4104,Z194,Z194⟩,(R u7 Z1135 7),Z2056,Z2994⟩,⟨Z492,Z1337,(R u107 Z2253 107),Z3460⟩,⟨Z694,Z1535,Z2448,Z3789⟩,⟨Z962,Z1882,(R (R Z2747 u119 119) u125 125),Z3928⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4138,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1215,Z2097,(R (R Z3096 u59 59) u64 64)⟩,⟨(R u107 Z542 107),(R (R Z1392 u95 95) u123 123),Z2307,Z3547⟩,⟨(R u7 Z729 7),(R u98 Z1735 98),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3828⟩,⟨(R u82 Z1007 82),(R u34 Z1916 34),Z2781,Z3957⟩⟩,⟨⟨(R u7 Z323 7),Z1254,(R u98 Z2145 98),(R u128 Z3217 128)⟩,⟨Z584,Z1436,Z2343,Z3633⟩,⟨Z805,Z1791,(R (R Z2642 u119 119) u123 123),Z3866⟩,⟨(R Z1048 u17 17),Z1959,(R (R Z2883 u55 55) u64 64),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4061,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1103 82),Z2039,(R (R Z2960 u123 123) u125 125)⟩,⟨(R u1 Z424 1),(R u18 Z1299 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3328⟩,⟨Z622,(R (R (R Z1497 u77 77) u95 95) u125 125),Z2378,Z3758⟩,⟨Z934,Z1850,(R Z2696 u114 114),Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4110,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1177 u95 95) u119 119),Z2063,Z3001⟩,⟨(R Z509 u66 66),(R Z1363 u59 59),(R u107 Z2258 107),Z3488⟩,⟨Z713,(R Z1548 u96 96),(R Z2458 u64 64),Z3800⟩,⟨(R Z967 u81 81),Z1892,(R (R Z2752 u119 119) u125 125),Z3935⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4154,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1230 u96 96),(R u107 Z2106 107),(R u128 Z3114 128)⟩,⟨(R u107 Z547 107),Z1398,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3574⟩,⟨(R (R (R (R Z774 u71 71) u77 77) u95 95) u111 111),Z1746,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3832⟩,⟨(R u82 Z1011 82),(R u98 Z1932 98),Z2788,Z3963⟩⟩,⟨⟨Z392,Z1262,(R u98 Z2154 98),(R u63 Z3246 63)⟩,⟨Z595,(R Z1443 u96 96),Z2356,Z3642⟩,⟨Z814,(R u34 Z1801 34),Z2652,Z3875⟩,⟨Z1057,(R (R Z2005 u111 111) u119 119),(R u128 Z2903 128),Z4034⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
