import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 97318524477583) (lf 14832836821) (lf 3490127)) (node (lf 15944596496403) (lf 101167352135846) (lf 14832853149) (lf 3506559)) (node (lf 121506572230797) (lf 1441185969646010400) (lf 1639370194860736556) (lf 119860592590926)) (node (lf 7046766631) (lf 5167996941) (lf 3490065) (lf 7046766631))) (node (node (lf 92919001391241) (lf 97318524526737) (lf 119311441649815) (lf 3342685)) (node (lf 10671562903) (lf 1531963) (lf 1585318752055656480) (lf 86871619387416)) (node (lf 1318945) (lf 1468229559387750471) (lf 134706483585203) (lf 1982578)) (node (lf 8560118009301034123400) (lf 12322848423588720590862) (lf 3309861) (lf 8560118009301034123400))) (node (node (lf 43432789794827) (lf 133602945179827) (lf 119311240331416) (lf 3211625)) (node (lf 119309428072601) (lf 103366643826858) (lf 1612345298024710182) (lf 128653330300956)) (node (lf 88521357631641) (lf 7047094345) (lf 8255135803) (lf 88521357631641)) (node (lf 102266259734699) (lf 663629) (lf 3359031) (lf 102266259734699))) (node (node (lf 82209907429036952849055752) (lf 16443154611) (lf 121510733439131) (lf 3424627)) (node (lf 50031738707987) (lf 12685107357) (lf 13355992207901063921738) (lf 126455514972206)) (node (lf 56628540203047) (lf 58829174300683) (lf 3227907) (lf 56628540203047)) (node (lf 15906218155) (lf 133605361377491) (lf 3547567) (lf 15906218155)))) (node (node (node (lf 1630345) (lf 96768768655502) (lf 16443416725) (lf 3408215)) (node (lf 117108525703317) (lf 100617260679318) (lf 778331) (lf 86871082516496)) (node (lf 17044242358287) (lf 178126521466952) (lf 7315726385) (lf 1687630)) (node (lf 3825541129) (lf 7315628109) (lf 3391773) (lf 3825541129))) (node (node (lf 2885902347) (lf 97318457376912) (lf 118761685827734) (lf 3473761)) (node (lf 14429659287) (lf 67624059232283) (lf 63229100089443) (lf 113259898847256)) (node (lf 2214846489) (lf 127008023060679) (lf 134156727763122) (lf 2214846489)) (node (lf 58827831877675) (lf 114363102478534) (lf 3309863) (lf 58827831877675))) (node (node (lf 9961593105863934074890) (lf 133053122248883) (lf 51133398278171) (lf 3391851)) (node (lf 7969822190145161576584) (lf 102816283967642) (lf 127008761233574) (lf 113260301500446)) (node (lf 88521290514584) (lf 14564270279) (lf 2007229) (lf 88521290514584)) (node (lf 3288703019) (lf 114912858284177) (lf 3211577) (lf 3288703019))) (node (node (lf 6493974569610265067656) (lf 1499191) (lf 120960977617050) (lf 3342709)) (node (lf 120407194837147) (lf 516155) (lf 130307900334283) (lf 117659958689846)) (node (lf 100617059377319) (lf 12175328519691929477130) (lf 3326211) (lf 100617059377319)) (node (lf 12684992653) (lf 133055538446547) (lf 3293509) (lf 12684992653)))) (node (node (node (lf 1368215) (lf 3288719401) (lf 48934106488855) (lf 3539287)) (node (lf 47830433718291) (lf 3825655833) (lf 6376087639) (lf 113259361976336)) (node (lf 86441664369572064459407374) (lf 14228750536) (lf 202317119488048) (lf 133055269191766)) (node (lf 12416524455) (lf 15906480331) (lf 3440927) (lf 12416524455))) (node (node (lf 95118293082253) (lf 63225610018867) (lf 5973401673) (lf 3162467)) (node (lf 118209782210711) (lf 94905178124558541550665770) (lf 133606435250403) (lf 128653061865496)) (node (lf 270367) (lf 14430101703) (lf 16443662549) (lf 270367)) (node (lf 58827831861259) (lf 113813011087502) (lf 3359023) (lf 58827831861259))) (node (node (lf 96217938927759) (lf 7852171315) (lf 67626072694811) (lf 3244397)) (node (lf 32437673631771) (lf 4094124061) (lf 1621353597059530792) (lf 128653464518686)) (node (lf 160532187676712) (lf 14027399305) (lf 1007711) (lf 160532187676712)) (node (lf 3288702989) (lf 63227757764691) (lf 3522875) (lf 3288702989))) (node (node (lf 7674638256168252850312) (lf 11437260579666835947558) (lf 6241869909) (lf 3219847)) (node (lf 119859250954395) (lf 4228341791) (lf 129758144512202) (lf 1490998)) (node (lf 127005875314855) (lf 129207314800843) (lf 3482023) (lf 127005875314855)) (node (lf 26941189316623) (lf 7852433491) (lf 3293511) (lf 26941189316623)))) (node (node (node (lf 1188989886728962057) (lf 401453) (lf 12617996333166656798742) (lf 3440987)) (node (lf 30238650327059) (lf 101717040857256) (lf 6376054815) (lf 128652524994576)) (node (lf 87971601793174) (lf 56630687899719) (lf 13651140117478999998514) (lf 1785946)) (node (lf 15637815465) (lf 1695823) (lf 3178789) (lf 15637815465))) (node (node (lf 25840603766799) (lf 11289668611578937106450) (lf 119311441666201) (lf 3359079)) (node (lf 31337759301641) (lf 103916399648939) (lf 1892455) (lf 113260167282716)) (node (lf 270365) (lf 5436416071) (lf 8255332443) (lf 270365)) (node (lf 102816082665643) (lf 5436465225) (lf 3506479) (lf 102816082665643))) (node (node (lf 13892968591) (lf 4094074901) (lf 104576584825608357357961242) (lf 3482023)) (node (lf 50029859659795) (lf 103916399665309) (lf 1925227) (lf 102266258800686)) (node (lf 12081004712) (lf 8560262142083443769480) (lf 3162371) (lf 12081004712)) (node (lf 7315234829) (lf 12470512453668838203410) (lf 3375425) (lf 7315234829))) (node (node (lf 3422740499) (lf 101717107957927) (lf 6241755165) (lf 3383707)) (node (lf 85837127537679366701088780) (lf 4094107697) (lf 1941613) (lf 126456320278586)) (node (lf 15503581351) (lf 1679437) (lf 3211529) (lf 15503581351)) (node (lf 11142112670088899641358) (lf 14564368595) (lf 3342667) (lf 11142112670088899641358))))) (node (node (node (node (lf 1171593) (lf 792729753094504590) (lf 16443449557) (lf 3539279)) (node (lf 29139004497941) (lf 101167352135830) (lf 14832803997) (lf 3539327)) (node (lf 8117414157133615939732) (lf 1441185969645944864) (lf 15906726093) (lf 126457662455886)) (node (lf 3825606697) (lf 6241787981) (lf 3490073) (lf 3825606697))) (node (node (lf 1812062219) (lf 97318524493969) (lf 118211661586583) (lf 3318163)) (node (lf 100615985504407) (lf 67624059232307) (lf 1585318752055590944) (lf 95667712540696)) (node (lf 18144022470673) (lf 118211393167559) (lf 133605898215603) (lf 18144022470673)) (node (lf 1400875) (lf 12322848423038629232654) (lf 3326245) (lf 1400875))) (node (node (lf 43433863536651) (lf 133603213615283) (lf 1794139) (lf 3309929)) (node (lf 6789122479188201341064) (lf 103366643826842) (lf 127558852821190) (lf 1277980)) (node (lf 88521357631633) (lf 7047159881) (lf 13946292525157864652858) (lf 88521357631633)) (node (lf 128654538801323) (lf 663625) (lf 3424567) (lf 128654538801323))) (node (node (lf 114908697043081) (lf 12685090997) (lf 121510733373595) (lf 3473779)) (node (lf 50031738707979) (lf 12685058205) (lf 13355992207901063921706) (lf 1425454)) (node (lf 1324087980348211239) (lf 58829979607051) (lf 3252619) (lf 1324087980348211239)) (node (lf 12685025453) (lf 119861130461395) (lf 3178821) (lf 12685025453)))) (node (node (node (lf 1237135) (lf 96218677297294) (lf 9003002018649834406036) (lf 3424599)) (node (lf 116560313417877) (lf 1515577) (lf 778327) (lf 95667175669776)) (node (lf 86441664369572614550798358) (lf 1679561) (lf 202317388120144) (lf 119861129461846)) (node (lf 7046897705) (lf 100344827939109294114947084) (lf 3490077) (lf 7046897705))) (node (node (lf 5033385995) (lf 97318323159184) (lf 118211594469526) (lf 3490145)) (node (lf 118209782161559) (lf 67623924949035) (lf 194620672491619) (lf 117657945423896)) (node (lf 2214846489) (lf 14430052551) (lf 133605831098546) (lf 2214846489)) (node (lf 32438747488267) (lf 936862535504150670) (lf 3162411) (lf 32438747488267))) (node (node (lf 10671497359) (lf 133053390684339) (lf 67626206978123) (lf 3457387)) (node (lf 7969822190145161560200) (lf 1548349) (lf 1908841) (lf 117658348077086)) (node (lf 88521290514576) (lf 15638012103) (lf 1941693) (lf 88521290514576)) (node (lf 4094009387) (lf 114912791199944) (lf 3359035) (lf 4094009387))) (node (node (lf 7674566190327676371080) (lf 31339772796967) (lf 120960977551514) (lf 3252619)) (node (lf 120409073885339) (lf 516151) (lf 130307900334251) (lf 119858981978166)) (node (lf 11745435815) (lf 120410416455883) (lf 3350935) (lf 11745435815)) (node (lf 15906349229) (lf 1744981) (lf 3342661) (lf 15906349229)))) (node (node (node (lf 1630359) (lf 3288719377) (lf 47834326425623) (lf 3211609)) (node (lf 30238650343447) (lf 11511025036863824265240) (lf 6376087631) (lf 117657408552976)) (node (lf 88521357615255) (lf 1630279) (lf 1990771) (lf 1753174)) (node (lf 15637749927) (lf 13758980237) (lf 3473695) (lf 15637749927))) (node (node (lf 112161730035853) (lf 32439284424723) (lf 5973401625) (lf 3228003)) (node (lf 14429905047) (lf 94905178124558541550665754) (lf 15705358563) (lf 1245208)) (node (lf 2214830105) (lf 15503843527) (lf 16443662517) (lf 2214830105)) (node (lf 10994520702001000833034) (lf 1712209) (lf 3408175) (lf 10994520702001000833034))) (node (node (lf 113811198713999) (lf 4094107701) (lf 67626072629275) (lf 3285391)) (node (lf 50029859676187) (lf 4094074909) (lf 15638249672) (lf 133051511095326)) (node (lf 1417385) (lf 15638143177) (lf 1007679) (lf 1417385)) (node (lf 7315267629) (lf 47834460741651) (lf 3244349) (lf 7315267629))) (node (node (lf 7674638256168252833928) (lf 11437260579666835947542) (lf 6241869901) (lf 3244411)) (node (lf 119859250970779) (lf 4228309039) (lf 129758144512170) (lf 113262180548666)) (node (lf 15503532199) (lf 119860593524939) (lf 3514795) (lf 15503532199)) (node (lf 25841409253391) (lf 6241853525) (lf 3342663) (lf 25841409253391)))) (node (node (node (lf 10268844169) (lf 3288670225) (lf 12617996332616565440534) (lf 3473755)) (node (lf 47830836371475) (lf 101717040857240) (lf 6375989279) (lf 133050571571216)) (node (lf 87971601793166) (lf 56630687948871) (lf 13651140116928103333938) (lf 128658296356966)) (node (lf 12416524425) (lf 43435743043599) (lf 3195173) (lf 12416524425))) (node (node (lf 43432789811215) (lf 11289920813158069854226) (lf 119311374647496) (lf 3424615)) (node (lf 31337759285257) (lf 103916399648923) (lf 57731273482279) (lf 117658213859356)) (node (lf 2214797329) (lf 5973286983) (lf 8255332411) (lf 2214797329)) (node (lf 129204361732267) (lf 663631) (lf 3522863) (lf 129204361732267))) (node (node (lf 113811198828687) (lf 12416622771) (lf 104576584825608357357895706) (lf 3506545)) (node (lf 32437673615371) (lf 12685107381) (lf 67627280851019) (lf 113261375242286)) (node (lf 1368103) (lf 1663051) (lf 3187075) (lf 1368103)) (node (lf 11879686315) (lf 120410953392339) (lf 3473729) (lf 11879686315))) (node (node (lf 5570224147) (lf 101717107859607) (lf 12839352759550854397980) (lf 3408255)) (node (lf 85837127663781805736280084) (lf 4094107681) (lf 7315742797) (lf 128655343566906)) (node (lf 15503646887) (lf 5436448843) (lf 3162383) (lf 15503646887)) (node (lf 11142112669538808283150) (lf 14832804051) (lf 3440973) (lf 11142112669538808283150))))) (node (node (node (node (lf 1237129) (lf 96768768688294) (lf 14564368533) (lf 3342675)) (node (lf 46731190542357) (lf 828762948696850582) (lf 14832738461) (lf 83572547584016)) (node (lf 8117414157133615890572) (lf 1441185969377509408) (lf 15906726061) (lf 128656685744206)) (node (lf 3288670217) (lf 7315529805) (lf 3522841) (lf 3288670217))) (node (node (lf 2885804043) (lf 97318457409704) (lf 118761685926086) (lf 3375457)) (node (lf 118208171548823) (lf 33539064422427) (lf 1585318751787155488) (lf 100065759117336)) (node (lf 2214846493) (lf 127007486189767) (lf 134156727894226) (lf 2214846493)) (node (lf 32438747504683) (lf 114912858300615) (lf 3162407) (lf 32438747504683))) (node (node (lf 43433863667727) (lf 133603213631667) (lf 51133398278219) (lf 3342697)) (node (lf 7969714099905612644488) (lf 103366643761306) (lf 127558852821158) (lf 100066161770526)) (node (lf 88521357598865) (lf 7047028745) (lf 2007277) (lf 88521357598865)) (node (lf 128655344107691) (lf 663569) (lf 3506487) (lf 128655344107691))) (node (node (lf 114910844559501) (lf 12416622741) (lf 120410684874907) (lf 3277173)) (node (lf 85232590957988797898440714) (lf 12684992669) (lf 13355992207901063725098) (lf 102266795671606)) (node (lf 1324114368627277863) (lf 12175256455500821782538) (lf 3260675) (lf 1324114368627277863)) (node (lf 11879686285) (lf 133055269994707) (lf 3195205) (lf 11879686285)))) (node (node (node (lf 1368207) (lf 1450033) (lf 1761367) (lf 3473751)) (node (lf 1237015) (lf 3825655861) (lf 778319) (lf 100065222246416)) (node (lf 86441664369572614550798350) (lf 1745097) (lf 202317388120112) (lf 126458199326806)) (node (lf 7046766601) (lf 14027432139) (lf 3359007) (lf 7046766601))) (node (node (lf 24740957888523) (lf 1466419) (lf 1777753) (lf 3514795)) (node (lf 12282224791) (lf 67623924883483) (lf 194621209362531) (lf 119856968712216)) (node (lf 2214846481) (lf 15503794375) (lf 2007157) (lf 2214846481)) (node (lf 58827831894059) (lf 114363102478478) (lf 3244331) (lf 58827831894059))) (node (node (lf 11745239183) (lf 1482805) (lf 51133398212635) (lf 3539307)) (node (lf 1269787) (lf 4094124085) (lf 7047274569) (lf 119857371365406)) (node (lf 88521156264080) (lf 14564335817) (lf 1810621) (lf 88521156264080)) (node (lf 7315234859) (lf 114912656949392) (lf 3391803) (lf 7315234859))) (node (node (lf 7674638247921714299016) (lf 31339772796951) (lf 120410617757850) (lf 3449251)) (node (lf 120409073901723) (lf 516143) (lf 130307900137643) (lf 126456051843126)) (node (lf 127005338443943) (lf 129206509478091) (lf 3416479) (lf 127005338443943)) (node (lf 8707709976289488486540) (lf 5973385299) (lf 3162439) (lf 8707709976289488486540)))) (node (node (node (lf 1630375) (lf 401455) (lf 12617996333166656897094) (lf 3359067)) (node (lf 47830836387863) (lf 101717107974297) (lf 6376087583) (lf 119856431841296)) (node (lf 87421577519247) (lf 47834058006599) (lf 13651140117479000129618) (lf 126458467762266)) (node (lf 12416589993) (lf 14832771277) (lf 3490079) (lf 12416589993))) (node (node (lf 1171471) (lf 63225878470707) (lf 12691760790363645214744) (lf 3309923)) (node (lf 963870386419859607) (lf 94905178124558541550600218) (lf 16242229475) (lf 86871887822876)) (node (lf 2214830105) (lf 15503909063) (lf 134706416484532) (lf 2214830105)) (node (lf 10994736874783114616842) (lf 5436465229) (lf 3440943) (lf 10994736874783114616842))) (node (node (lf 11745353871) (lf 3825639445) (lf 104576584825608357357961290) (lf 3375473)) (node (lf 50031738724379) (lf 4094009373) (lf 15638249640) (lf 1294366)) (node (lf 1482921) (lf 14564270217) (lf 778303) (lf 1482921)) (node (lf 4094009357) (lf 63228026216531) (lf 3277117) (lf 4094009357))) (node (node (lf 1812111379) (lf 11437260579666835849238) (lf 6241869853) (lf 3416479)) (node (lf 1286173) (lf 4228309023) (lf 129758144315562) (lf 117660227125306)) (node (lf 12282355879) (lf 128656686547147) (lf 3547567) (lf 12282355879)) (node (lf 11142112670088899674150) (lf 7852466261) (lf 3162443) (lf 11142112670088899674150)))) (node (node (node (lf 11342651529) (lf 401449) (lf 119311441748167) (lf 3490139)) (node (lf 47832446984211) (lf 101717040758936) (lf 6241853521) (lf 1179664)) (node (lf 87971601760398) (lf 1468220762757857351) (lf 134706483716307) (lf 1884262)) (node (lf 15637881001) (lf 12322848423588720623686) (lf 3227941) (lf 15637881001))) (node (node (lf 43433863553039) (lf 11289920815357093109778) (lf 119311374647448) (lf 3457383)) (node (lf 84628054252200188107210772) (lf 103916399583387) (lf 1612345848116297798) (lf 119857237147676)) (node (lf 270361) (lf 7047028807) (lf 8255266907) (lf 270361)) (node (lf 129205167038635) (lf 5436465169) (lf 3277107) (lf 129205167038635))) (node (node (lf 927837191354318991) (lf 12685058227) (lf 104576584825607806998102042) (lf 3539313)) (node (lf 50029859659787) (lf 103916399599773) (lf 67627280850987) (lf 117659421818926)) (node (lf 30239724216359) (lf 50033081294923) (lf 3195139) (lf 30239724216359)) (node (lf 12684992683) (lf 133605092925651) (lf 3506497) (lf 12684992683))) (node (node (lf 3422773267) (lf 100617327796375) (lf 14832853205) (lf 3441023)) (node (lf 85837127663781805736280076) (lf 4094042145) (lf 7315742765) (lf 1523770)) (node (lf 3288670247) (lf 6241755211) (lf 3244303) (lf 3288670247)) (node (lf 97318524510375) (lf 16443416787) (lf 3359055) (lf 97318524510375))))) (node (node (node (node (lf 1368201) (lf 96768768688270) (lf 14832803989) (lf 3359063)) (node (lf 99516339658901) (lf 101167352037526) (lf 6376087631) (lf 85771570872336)) (node (lf 1302559) (lf 696397) (lf 130307833036972) (lf 133054732320846)) (node (lf 7046832169) (lf 5436448781) (lf 3244315) (lf 7046832169))) (node (node (lf 5033287691) (lf 97318457409680) (lf 118761685926038) (lf 3408225)) (node (lf 12282175639) (lf 67624059232299) (lf 1859683) (lf 102264782405656)) (node (lf 2214846493) (lf 13893181639) (lf 134156727894194) (lf 2214846493)) (node (lf 58827026571307) (lf 114912858300559) (lf 3211559) (lf 58827026571307))) (node (node (lf 9961593097067841052682) (lf 102266796671155) (lf 67626206978131) (lf 3359083)) (node (lf 7969822186296669536392) (lf 846779546229620890) (lf 127558852591782) (lf 102265185058846)) (node (lf 88521223381137) (lf 14027399367) (lf 2007261) (lf 88521223381137)) (node (lf 1417261) (lf 114912858316945) (lf 3522871) (lf 1417261))) (node (node (lf 114910844690577) (lf 16443187381) (lf 120960977617098) (lf 3309941)) (node (lf 102815008792731) (lf 851282596235411612) (lf 13355992207350703931434) (lf 113261912113206)) (node (lf 1324114369164148775) (lf 12175328513094859710474) (lf 3293443) (lf 1324114369164148775)) (node (lf 15906250925) (lf 133055538430163) (lf 3227973) (lf 15906250925)))) (node (node (node (lf 1630351) (lf 3288719405) (lf 48934106587159) (lf 3490135)) (node (lf 17044108140563) (lf 3825655849) (lf 778271) (lf 102264245534736)) (node (lf 86441664369572614550765582) (lf 1745101) (lf 202317387923504) (lf 128657222615126)) (node (lf 11879653543) (lf 14832738507) (lf 3408159) (lf 11879653543))) (node (node (lf 42333143965709) (lf 32439284441139) (lf 5973401685) (lf 3539297)) (node (lf 14429708439) (lf 94902964506261946789871642) (lf 194621209395299) (lf 126454038577176)) (node (lf 2214846481) (lf 127008023109831) (lf 204517015191604) (lf 2214846481)) (node (lf 58827026554891) (lf 114363102445710) (lf 3309867) (lf 58827026554891))) (node (node (lf 13892722831) (lf 3825639475) (lf 67626206978075) (lf 3178861)) (node (lf 17044376608787) (lf 4094124077) (lf 7047274537) (lf 126454441230366)) (node (lf 368681) (lf 15638077641) (lf 134156258083004) (lf 368681)) (node (lf 4094042157) (lf 1728595) (lf 3473723) (lf 4094042157))) (node (node (lf 7674638256168252850316) (lf 31339772698647) (lf 1810525) (lf 3187075)) (node (lf 119857371906203) (lf 516127) (lf 129207851638955) (lf 128655075131446)) (node (lf 12282306727) (lf 129207314784459) (lf 3449251) (lf 12282306727)) (node (lf 1433647) (lf 6241820755) (lf 3211591) (lf 1433647)))) (node (node (node (lf 891803995751956616) (lf 3288719377) (lf 12617996333166656897046) (lf 3391835)) (node (lf 47832447000599) (lf 101717107875993) (lf 6376054863) (lf 126453501706256)) (node (lf 720663361889681550) (lf 56630151028807) (lf 13651140117479000129586) (lf 128657491050586)) (node (lf 11879653513) (lf 15906513101) (lf 3522847) (lf 11879653513))) (node (node (lf 25839664226315) (lf 63225610002451) (lf 119311441764505) (lf 3342691)) (node (lf 1253401) (lf 94905178124557991190806554) (lf 16242262243) (lf 95667980976156)) (node (lf 2214830097) (lf 1646665) (lf 8255332459) (lf 2214830097)) (node (lf 10994736881380184383498) (lf 5436465229) (lf 3457327) (lf 10994736881380184383498))) (node (node (lf 13892837519) (lf 7852204085) (lf 104575551798932480008470554) (lf 3457393)) (node (lf 32437673615379) (lf 11658617006051033448476) (lf 15638003880) (lf 100067235512366)) (node (lf 1482925) (lf 15638012041) (lf 210014908956734) (lf 1482925)) (node (lf 7315365933) (lf 63227757748243) (lf 3350935) (lf 7315365933))) (node (node (lf 1812127763) (lf 11437260579116744491030) (lf 6241820701) (lf 3359103)) (node (lf 51131384569883) (lf 4228243487) (lf 129207784521898) (lf 119859250413626)) (node (lf 127005875364007) (lf 128657491853515) (lf 3383707) (lf 127005875364007)) (node (lf 11142112670088899674126) (lf 5973385237) (lf 3244363) (lf 11142112670088899674126)))) (node (node (node (lf 13490266249) (lf 401425) (lf 119311441748119) (lf 3244381)) (node (lf 47832447049751) (lf 101716906541208) (lf 1585318752055656528) (lf 85772107743256)) (node (lf 87421510402190) (lf 1468229558850879559) (lf 134706483716275) (lf 1917034)) (node (lf 15637749897) (lf 12322848423588720623630) (lf 3260709) (lf 15637749897))) (node (node (lf 25840603750411) (lf 102816619602099) (lf 119311374549144) (lf 3539303)) (node (lf 84628054252200188107210760) (lf 102816351084699) (lf 1612345848116297766) (lf 126454307012636)) (node (lf 270353) (lf 5973352521) (lf 8255266875) (lf 270353)) (node (lf 129205167055019) (lf 5436465169) (lf 3309875) (lf 129205167055019))) (node (node (lf 1187857) (lf 12148170901) (lf 121510733439179) (lf 3391859)) (node (lf 50031738740763) (lf 12685107373) (lf 58830516477995) (lf 119858445107246)) (node (lf 56628003282983) (lf 58829979639883) (lf 3219847) (lf 56628003282983)) (node (lf 11611234445) (lf 133605361361107) (lf 3522881) (lf 11611234445))) (node (node (lf 5570256915) (lf 828762948696850582) (lf 14832853197) (lf 3473791)) (node (lf 88521223397525) (lf 1441185969646010416) (lf 59930564993069) (lf 117661569302606)) (node (lf 3825541159) (lf 7315497035) (lf 3457297) (lf 3825541159)) (node (lf 97318524510351) (lf 14295916693) (lf 3457359) (lf 97318524510351))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a2e10f82150d15 0x1c2424383bb0739 0x74c28044878e32 0xe720e9c50b0a22) (w 0x1c961dd8723891a 0xdb4393c34d0621 0xeb2394c3b1075e 0xde41b681d30766)) (q (w 0xec41a383ac83a7 0x1cae10f869c86f3 0x1cb61d983c90a22 0x1cb41d783130979) (w 0x195c31e81d30622 0x1cb6054842883a7 0x1cbe1b683110646 0x18e2398c03903ed))) (q (q (w 0x19e42c646398cf2 0x16d239ac5d90e67 0x13040fa863b0cda 0x1bc437182eb02c2) (w 0x19e42ec47378e3a 0x1cee39a83028e73 0x1cf617780df0215 0x1b5437e84890262)) (q (w 0xf1c1d6473f8e32 0x177e2ba85de8e83 0x19b42c84743860a 0x15cc2ee47458c76) (w 0xb0a3a3c595060a 0x42c39f8749819a 0xc142ec85770b1a 0xbac0988291043e)))) (q (q (q (w 0x1b54359869d0912 0xf243a5c7190de2 0x1d3e10f83048e9b 0x10943a8c34d0881) (w 0x151427883a90a3a 0x12c426147538a62 0x1d5e00584288eab 0xd3c1a98759875e)) (q (w 0x1d76054842a8eb7 0x1cbc3afc4390621 0x1d7428e84f106da 0x16c2397c5310a8a) (w 0xbac36b47618cf2 0x24c3a5476385da 0xa2437886d50d66 0x107c0278057001a))) (q (q (w 0x123c252474b8e52 0x1d341ac47658262 0x23400280b3015e 0x1524290874b0852) (w 0xdb4188875b06e2 0xd6639787530a62 0x1094215800b0e51 0x18921acc53106b2)) (q (w 0x19dc2ab47298e66 0x19e433b472f8aee 0x12943a5c5570c4a 0x122417585410e9b) (w 0x1d4e38c86f10dfa 0x16822e5c6790b95 0x1d6e0a885e90c46 0x15c431e47678612))))) (q (q (q (q (w 0x1cda3b4c4c10c7b 0xd623b5c6e3042a 0x341d743598662 0x1324261834f0edb) (w 0x1ce42d84325864a 0x1dc629883e28edf 0x13bc3b9c00b0761 0x1dde1b884668eeb)) (q (w 0x135a1acc3590e25 0xf8423347798326 0x1df600583ae8ef7 0xebc393c38d0e4d) (w 0xd661ac871e8eff 0xf1c3c0c3c90621 0x1e1619383108f07 0xc14260826f0e7d))) (q (q (w 0x176431d85950282 0x15dc2b785730116 0x19f434080c9018e 0x10cc2ab86b30cee) (w 0x5643a98541032a 0x6ec09f821f0dfa 0x1a7417581bf0412 0x1c7438c86f10ed6)) (q (w 0xf1c3bb82890916 0x129c28e851f0766 0x13d427883ad0346 0x24188843b06da) (w 0xc9c00a8013001e 0x14c42a383130666 0xf1e2a2840d0a66 0xec40d180590e6d)))) (q (q (q (w 0xd4400b473789ea 0x15d42cb4351874e 0x1a0c06f810d074f 0xb0437e85410aae) (w 0x14743bb871909de 0x13ca3a9c5490a8e 0x1b543b587530346 0xebc01a805700b2)) (q (w 0x1cdc1b6831106a2 0x87c09f85310a8a 0xd4614486f105d6 0xec41d7836d0f01) (w 0x19ac3284737809e 0x544280859d0ea7 0xb3c23984cf0ed7 0x128c288850f059a))) (q (q (w 0x176431286550606 0x15042ab86770aee 0x1d4c2f3478185d2 0x75c3a9c3090a02) (w 0x128c287842f08e6 0x189432a8303094a 0x16023c3c48b0bb2 0x18432d85818c5a)) (q (w 0x75c0ea80190a1e 0xc0c12982d7029e 0x1820eac21f060a 0x133c280801903b2) (w 0x15fc32b81d30a1e 0x19440ea85db0ae2 0x157c2b185790ba6 0x11d418485e50bce)))))) (q (q (q (q (q (w 0x128c219842f08e6 0x87c1e28781094a 0x3e20e9c48b027e 0x2e405d841708a2) (w 0xbc03080190866 0x194416b850108ea 0x157c2b185790ba6 0x75c0a8859b0b3a)) (q (w 0xc1418184cf04a6 0x195c2ee85110a1e 0x15c42b985890afe 0x189c314862b0ada) (w 0x181c33b855703a6 0xf143c087870aee 0x66245813f043e 0x5d4017c1bf0415))) (q (q (w 0xbac37186f10173 0x5840fa40bb85da 0x91437186f101f3 0x13cc29581a3037e) (w 0x642bb84a70b62 0x1e0437e80bb0f0e 0x122c09f821f078a 0x3340d182c48033)) (q (w 0x16342d8810d03ee 0x1b8c17787870aee 0xd402b80590daa 0xcdc3c086fd0032) (w 0xdb41f187190622 0x4fc245840d06e2 0x1e1a00cc3c5043e 0x1d8c18c81f70ec2)))) (q (q (q (w 0xa241a886e30e32 0xd402c800d0eee 0x1dd4253851d0a3e 0x13d427883b10346) (w 0x4fc10f83c50032 0x151c38e848b0d3a 0xd641e387370a92 0x66298871f0a8a)) (q (w 0x13c205dc175050d 0x2e20e9c4670a3a 0x1d8432a41d580b2 0xc6612282c083b3) (w 0x13240c9832509ad 0x6425883258986 0x661ac871f078e 0x155a1a8c2150609))) (q (q (w 0x15d434143598d02 0x164a1e3c5970aae 0x1bda2a2c5b70cb2 0x1b922afc53d0a7e) (w 0x1c2a2b1c2e905d6 0x4322b6c4890916 0x1dfc1d8457981be 0x131c0ce82808aff)) (q (w 0x123c366458d82e2 0x6b40fb45978912 0xbb417486d88ba7 0x1b660bc84c68c4f) (w 0x1bde1a3834d0851 0x1d2239bc5450219 0xc0408687498596 0x15dc2b885d90b26))))) (q (q (q (q (w 0x43a2bbc5b10b6e 0x16c617a812b0126 0x1c9a3b1c5cb0bb1 0x5dc262472787f2) (w 0xc0c39a810e8eeb 0xb84161477f85de 0x1e1e02d811a8f03 0xc0a3c4c2970185)) (q (w 0x18b4315478b85d2 0x17fa3c7c5dd0f1b 0x18b430045ff8cb2 0x170a3c8c5b90c03) (w 0x1ca4251456f8ade 0x189433c86148b87 0x1e4e33a85cc8c2b 0x155a3cac32f0751))) (q (q (w 0xdac235467d8cfa 0x10dc3af479788fe 0x1e662b885b68ebf 0x17023cdc5db03f2) (w 0x1e762ec85c18cf2 0x15cc2e2479f84ea 0x182a3d0c59504ea 0x1e8e2c8860b8cda)) (q (w 0x19e430347a58832 0x1e9e2b785908c0f 0x155c2db86590cfd 0x15d42dd45b783f2) (w 0x1ea60bb82888b77 0x18923d5c47f0621 0x15cc2ca47ad8c0e 0x1724338859a8b2b)))) (q (q (q (w 0x18ac25145c982a2 0x16c10345738ae6 0x1ec62f183088f5f 0x15ae0a8856b0b45) (w 0x95618482550eb5 0x168e0fc87610c49 0x47a3adc78f0605 0x122c37a47b381da)) (q (w 0x1ed60df82048deb 0x47a3dbc1bf09e9 0x12c427947b980b6 0x1ef63cd83028f77) (w 0x18942fec6790bf9 0x185e33a86168f7f 0x43a3e0c5ff0b25 0x150438b47c38f4a))) (q (q (w 0x131a2afc55f0df6 0x5dc10547c582ee 0xc0c39c86768f8f 0x1d1c08746778aae) (w 0x1724149473985de 0x172625486d08527 0x43a3e4c25f0115 0x1f2e17b81f90a8a)) (q (w 0x43a340c62d0d01 0xe341e647cd878e 0x1f3e1d783b1069a 0x13d23e8c5710cad) (w 0xf320f5c1dd03d6 0x191a3e9c30d061e 0xccc1d746478cf2 0xa740aa829a8cf3))))))) (q (q (q (q (q (q (w 0xa760ec850c8537 0xeba330c66d0cc1 0xe3c1ba47d58662 0x1c523ebc46908da) (w 0xec23ecc6eb02c2 0xecc1d747db8662 0x96c13182c28fbb 0x1f863b182b28fbf)) (q (w 0x16643f1c66f0ab1 0x6bc3f2c1510002 0x19d432f47e7834e 0x7dc3b783028cbf) (w 0x1fae116827e8fd3 0x15662ad85590001 0x7122adc013075d 0x19d42d947ed83b6))) (q (q (w 0xa4435945b38b9a 0x1d8e3b182b48b9b 0x6b437147ef8602 0x123438347f18dfa) (w 0x1fce24686e68e0f 0x11a23fac48d0e11 0x123438047f781da 0x8d415b47f98912)) (q (w 0x17423fdc5550aa2 0xa4435545758aea 0x1ff60b084c08ba3 0x13ca3ffc0570239) (w 0xdc41d8480189f2 0x201624586fe9007 0x201e246856d06e2 0x20261e282170a21)))) (q (q (q (w 0x82a2b8c5710bb5 0x6fc103480b8346 0x15c62b88656901b 0x123c3624657860a) (w 0x1eae23e87aa901f 0x1234402481188ce 0xa7614e81f6900b 0xc04409c79d04e5)) (q (w 0x192e32c864a902b 0x173e3fd84e70b9e 0x19660ee81e3040d 0xaca40bc18f040d) (w 0x19d43244819846a 0x206e1fe83e48c93 0xac240ec2230411 0x7640fb481f8aea))) (q (q (w 0x208607682c883b3 0x17d23fcc0570ff1 0xdc423645f58cde 0x1d3e2aa874e9047) (w 0x18ea412c3230851 0xcbc1d8463b8cda 0x209e00a842a8cdb 0x16c1d648298022)) (q (w 0x20b60ab822a9057 0x173a393c7270851 0xcc421545cf8952 0x20c60a9829e905f) (w 0x89e1148153044d 0xec20ecc1d90a1d 0x1f8c2f1422980b6 0x1f922f1c3090002))))) (q (q (q (q (w 0xa223f1c22f0466 0x16cc3fd4833848a 0x1fee12282c88b67 0x128241ac48d0e09) (w 0xf14252475b8eb6 0x196e316865a906f 0x11aa41cc3e1084d 0x1cb241dc47f06de)) (q (w 0x1f843c5472d8ebe 0x154c40a47e185a2 0x20f61b883a8902b 0x20fe2158349084d) (w 0x1b5e36b80390d19 0x154408587a3082d 0x126404a810a9083 0x2116122852a9087))) (q (q (w 0x19ea3a5c74b0941 0xd1c26348478c2e 0xdd42334849869e 0x9cc3d3810e9097) (w 0x9842908534909b 0x214607682c2909f 0x214e20c87ad0949 0x14f41af80d308b5)) (q (w 0x1ca639484a490ab 0x215e17880d10215 0x210c04a84330f49 0xc441ed83729087) (w 0x216e197842a90b3 0x82a42ec0190a51 0x18542504817902e 0x175c2fc485f88b2)))) (q (q (q (w 0xd9e00083670ad2 0xdb4430c50309e1 0x21960a2811c90c7 0x149a315c65b0c55) (w 0x3a408d465b848a 0x12943df839c90cf 0x1ca6394810a90d3 0x42a285c3bb0a15)) (q (w 0x1e9617a809f0f4a 0x58c2b386230b51 0x130425e80010302 0x155c340860e8303) (w 0xf1c39e45a98832 0x19ec2ab46818a82 0x5bc14b82868cf7 0x17ae2f583088e7b))) (q (q (w 0x183a435c1210231 0xbd42d4460f8c5a 0x15d434145a9813e 0xade2ab82b710db) (w 0x1a0c2e3c5e10b8d 0x109a437c55704e6 0xea2438c4250026 0x3c1d448738766)) (q (w 0xeec2874875875a 0xa04008828290ef 0x21ee281831090f3 0xa1a43ec09f0215) (w 0x4c144487f832a 0x220e0b884c49103 0x13122f3c5e70611 0x1322442c4c3002a)))))) (q (q (q (q (q (w 0x1de426448878666 0xdbc40847798986 0x17a62f483089113 0x2bc445c04b0239) (w 0x1876316861c911b 0x9ca436c86d0aad 0x224205488f813e 0x21b643682b28817)) (q (w 0x211e2ab884708b1 0x1c92448c31b0739 0xcbc21248938636 0x225e01d810c912b) (w 0x165a44cc2910609 0x123c2d845978ff2 0x1cf6053873c8b63 0x21323fcc2f510f9))) (q (q (w 0x122c429484d85ea 0x21a6246886890a7 0x1ca2421c48f1085 0x122442f4729891e) (w 0x15de177857690bf 0x22b3c5670001 0x157400045698ad2 0x15862b080008abb)) (q (w 0x542000c5650001 0x166c0a845658b32 0x166e2ce81508b33 0x5422cec59f02a1) (w 0x179418441518b42 0xe2e2fd838a8613 0x155a2a1c6730a85 0x19fc2ab459f8d06)))) (q (q (q (w 0x162633a85888aaf 0x162a2c1c62d0b05 0x17842c2458b8c5a 0x168633786308b0b) (w 0x15ea2f0c66f0bd9 0x19bc2d2457b8cde 0x16ae33785aa8b4b 0x16622aec6710ab9)) (q (w 0x19c418445998ce2 0x179633586328613 0x166a2b0c66b0ac1 0x19ac2f3459b8cd6) (w 0x632980008bcf 0x17c22cec6530b39 0x188c2b345ed8c46 0x17a631185e88acf))) (q (q (w 0x213a2b4c5d70ad1 0xe5c28345d787fa 0x17ee24c87f88be3 0x16a2311c12b1085) (w 0xd7c44845a98932 0x18c616883008c5b 0xb0c319c1dd0385 0x1cbc2ec46538592)) (q (w 0x19be2b8850e8cd7 0x14aa338c5670b7d 0x432339c52707fa 0xddc1d446758f82) (w 0x19fe07382c28753 0x143a341c09b0ad1 0x67426b47c18fa2 0x210e2b486368ff3))))) (q (q (q (q (w 0xc12427c66f0605 0x834181487d8cd6 0x226e2b486049123 0xec1df8675073d) (w 0x227619a842a8ceb 0x227e1ac85950215 0x105a335c66b0601 0x17a432148a1812e)) (q (w 0x2296076846a9147 0x472453c46510e9 0x17cc18f48a9815a 0x33423548ab8ad2) (w 0x15c428848ad86b6 0x3c2154571860a 0x120c2428310915f 0x14c41ee840a890b))) (q (q (w 0x22c609e83008817 0x1492190c3210739 0x10a2459c53107ba 0x14cc29340ab8156) (w 0xe0c1be839c916b 0xe740138568916f 0xf6430288b98742 0x22ee20a841900f6)) (q (w 0x8e245ec39106e9 0x187c23d48bf84da 0xcd43ae45e78bce 0xe7401383688c3f) (w 0xe4c035475d8742 0x230e059889c9183 0x1382462c3350851 0x21c2463c38906fa)))) (q (q (q (w 0x15ac322487187c2 0x14d613085348c8b 0x1fe2464c32d0991 0x13242628287065a) (w 0x232e0bd80ad065b 0xb0a466c54d0585 0x23421548cf81d6 0x97412448d18626)) (q (w 0x235616482c511a7 0x149a2e1c5c30215 0xc1246bc5330486 0xdd423548d98bb2) (w 0x236e29d872e86eb 0x32a46ec2450501 0xb7c0ac48df8116 0x166c2d681b491c3))) (q (q (w 0x238e05788c48b5b 0x17d63ae85f50f61 0x13422b9c57306b1 0x96c12548a39146) (w 0x106a472c289050e 0x2312473c3d70136 0xf9423348e98166 0x21861b7886091d7)) (q (w 0x17e2476c2490581 0xe843ae80410ad2 0x1452477c31b11ce 0x322478c67d0cc2) (w 0x185422d40218042 0xa9427348f38942 0xe561ca831091eb 0xb1247bc2450585)))))))) (q (q (q (q (q (q (q (w 0xc403448f981da 0x23f6122887891f7 0x1dda47fc32f0985 0xdac475490187f2) (w 0x24161b683109207 0x1d62483c1e10381 0x10cc45047598662 0x240e18789029143)) (q (w 0x31a484c3330761 0x1052004c0130012 0x1004480490b863e 0x24362eb854e9203) (w 0x1de2487c37110e9 0x8742b5491186a6 0x27c08749138432 0x245e1ad83ac922b))) (q (q (w 0x42a48cc057023d 0xeba228c41708a2 0xdb43a0491b864e 0x1d0e3a1862e8e83) (w 0x2476185830f0875 0x146a11cc5bd0471 0x18ac25245bd845a 0x24860d884e6923f)) (q (w 0x131a491c17b110d 0xf9a492c17b0666 0x13c3ea492787f2 0x130e48884c28fab) (w 0x19e2488c0110851 0xe5c18849298766 0x18ae3158510872f 0x1052495c3d5082d)))) (q (q (q (w 0xc8c212492d87aa 0x15d415a492f87c2 0x24ce051811c9263 0x24d61a9819909ad) (w 0x1b7249bc0d508b1 0x12c43bc49398866 0x8240bc84b28ef3 0x2bc374493b837e)) (q (w 0x203e407848b023e 0x10a249ec3711211 0xfdc12a493f8662 0x3ec0c181d1070e) (w 0x6fc16440fb81fa 0x746008820881fb 0x15fa12ac4b109ed 0x20bc198842907f2))) (q (q (w 0xfde3b781f6870f 0x250606b80db0ad1 0x84610782110ac9 0x159a4a1c4ef0415) (w 0x115a4a2c0d901ba 0xb2222bc4a30c2a 0xb1212ec2c504ba 0x11d442f461581d6)) (q (w 0x100c1fc852490bf 0x25260268208928f 0x251a4a5c1bf0589 0x9c1b3494d8962) (w 0x253e00a820a86cf 0x1fb610487ed0415 0xeba3e1c0950f85 0xe341bb495180b6))))) (q (q (q (q (w 0x13cc1c8837292a7 0xe7a4aac4f70723 0xc3421f49578f7e 0xbbc1ac443d887a) (w 0x25660b68204887f 0x1b524adc15b0415 0x13c1d5495d891e 0x1eac23443ab8662)) (q (w 0x17de2cd85f692bf 0x10ac213834912bd 0xb443b1878a92c3 0x824105820d0346) (w 0x1d8e09085510aaa 0x15442aa820d0fc1 0xf6c4af47e18242 0x2596057895c92c7))) (q (q (w 0x10a23cfc79f0609 0xfec1ca4967924e 0xd1c1cac46d08d6 0x8a440387ec868f) (w 0x257405780130022 0x14941308246900f 0x254c1d749698a56 0xeba4b5c22912a7)) (q (w 0x20bc11487278e4e 0x2bc08e496d8662 0x25c61f0852a92df 0xf8429282610a55) (w 0x25ce0e587e484c3 0xf8413082470a55 0x25d60bb828684c3 0x16c4bbc0ad023d)))) (q (q (q (w 0x14424bcc95d0fea 0x1f4413a84e70976 0x176c38685c10c8e 0x17443a788490bb2) (w 0x68c3878693079a 0xdac1d9820d00ce 0x824105835b06e2 0x2844078229075e)) (q (w 0x25e405780130022 0x46c08f8121011a 0x16c24585510aaa 0x1c4225dc7f512ba) (w 0x55c123852b0b9e 0x1ba42a881a3038a 0x14ac38845cf8e1e 0x81c3f0822d046a))) (q (q (w 0xdc423284b30b9e 0x1ba4114870d06b6 0x1d8c0ba801502f2 0x33424586f50d76) (w 0x3b4403811d01d2 0x25743fa805b0976 0x20bc23282288b9f 0x3b440385cf0662)) (q (w 0x25743fa805b0976 0x16c057896c8977 0x1c46060814c8b9f 0x1c2a3a7c2910f3d) (w 0x12243fa84bb0b9e 0x47225dc95d0916 0x15b44ae80af0b2e 0x165e42184ae8adb)))))) (q (q (q (q (q (w 0x1d8e16881370f15 0xcc441783f90851 0x1f8602b88a88f3f 0x1fca403c0570cf1) (w 0x1fce11682350512 0x16ce2aa85b303ed 0x203e27b890709e1 0x198c26587d11011)) (q (w 0x129c25a851b098e 0x68c0d6883509ee 0x123425d86db0aa2 0x84c2d946638e0e) (w 0x1fcc47286f10cc6 0xf3c23283e10e0e 0x3400786910856 0x3b408a86f30096))) (q (q (w 0xd42b6895d019a 0x12ec36d848b0dfe 0x4644ae4115891a 0x132208ac00b022a) (w 0x15c08a45b3865e 0x4744ae411592ba 0xb443f74663822a 0x33407686f5035a)) (q (w 0x46c4ae85510aaa 0x4d425d86dd12ba 0x15b41d883710e1e 0x12ee08a848b100a) (w 0x1aea2a8c48b0ba1 0x1aac2a884bb10ce 0x15b44ae80a10026 0xeb208ac48b022a)))) (q (q (q (w 0x1ba21a3c3b1068e 0x122c4ae80ad022a 0x257433180af0cc6 0x12ee1b884f6822b) (w 0xe1a0afc15f0fc9 0x44e08a895d0226 0x13d208ac2170d1d 0x16ac2b2455189f2)) (q (w 0x146632f85188adb 0x9c22d5c5bb03e9 0x259408f45d1846a 0x2262089c11312ba) (w 0x1c9c42d4663842a 0x15fa336c32f0cda 0x7d235dc3f9083a 0xd2c21446db8ede))) (q (q (w 0x1704138434b86a6 0x44c3fa46dd8bb2 0x3400784c88227 0x1c1e19484288deb) (w 0x1fd21a5c34b09a5 0x44e4ae811300ae 0x1c9e074848108d5 0x1322089c1130e25)) (q (w 0x122c089476f8026 0x1fbe1d9850e8227 0xf923f9c0ad050d 0x18cc16447f587f6) (w 0xc441ef895e8c67 0xa7610a829c900b 0x1f32404c3bf0a21 0x255c2524835808a))))) (q (q (q (q (w 0x27c20b48438776 0x22a604f884c9133 0x167a483c3bb073d 0x159c2d7481f903e) (w 0x4720d9c1b312af 0x257e050895d80aa 0x2596103800d0409 0x1b524b6c1b902b1)) (q (w 0x29c144497985de 0x15408f497b82ea 0x25fe060811c92fb 0x64412d82790531) (w 0x2606199801684f3 0x13124c1c4b10991 0x98c16049858962 0x6540c8820484c7))) (q (q (w 0x26260a2888a930f 0x23b24c5c0550fd9 0x64414c498d85be 0x26461fd83e2931f) (w 0x264e161825b0491 0x265610581bb0fd9 0x6ec4cbc50509e5 0x6e432c82c49333)) (q (w 0x267617686e29337 0x98a4cfc2eb0de1 0x5d4105426384b6 0x25e402a899f1343) (w 0x6e44ce49a3933a 0xa5414b89a302b2 0x15410449a5933e 0x26943138175134f)))) (q (q (q (w 0xa5414b815903b6 0x268e4d18979133e 0x54006897f1221 0x25fe05182bf0512) (w 0xa2242fc55310bd 0x189c14f817504b6 0x269c31349a59346 0x1102313c1950322)) (q (w 0x2c44d249a78656 0xd7c1ce46278c4e 0x158e3138562873b 0x259a313c05512dd) (w 0xa6a4b7c829002a 0xafc10549a59346 0x26ae0ba89a98512 0x154057811f134a))) (q (q (w 0x2bc4be45638ac6 0x26960ba828892fb 0x128a4d6c0e712f9 0x158c4ce49af8776) (w 0x26c625486ec8ac7 0x25524d9c2db0581 0x4408e4955837e 0x26de0df84f6936b)) (q (w 0x822230c4611321 0x5ac4a449b982f2 0x5ac02682029377 0x2c0e849bd8446) (w 0x26fe28f84b483a3 0x22fa30ac2e10c29 0x24da45fc24f00f2 0xd7c22d49378a82))))))) (q (q (q (q (q (q (w 0x270e07584689383 0x27160ce835309ad 0x1d561a983490ea9 0x135a4e3c79103f1) (w 0xdc41d649c98616 0x4f4148887c9397 0x12a43b4855690fb 0xd3c26b47698a6e)) (q (w 0x273e21986b2939b 0x10cc37f49d18e26 0x10cc35846ff8d52 0x2756125828093a7) (w 0x275e0cc81930411 0x2766185837706f1 0x462451c3151145 0x1a224edc11b0016))) (q (q (w 0x1b9a4eec131027e 0x79c2f849df808a 0x226624c88988be3 0x2622495c4911255) (w 0x2cc4d249898142 0x2156249885493c3 0x18b2205c4370815 0x126c44b462d8926)) (q (w 0x15e624a8578912f 0x2452473c49911cd 0x123c21f49158932 0x21062a98840887f) (w 0xa72331c2eb0cc5 0xc6c451429d85da 0x19d624d86749147 0x1fa222bc48908ad)))) (q (q (q (w 0xbac3a747e985da 0x1f0e24c87c28e9f 0x23ba43ec2eb10f9 0x120c20548ef8936) (w 0x120e24588a08817 0x24b2178c2f10af1 0xbd448a44918922 0x228624689068af3)) (q (w 0x210a483c48d135d 0x16c4b5448d891a 0x245616886769087 0x784283492d8a7e) (w 0x15842be804883c3 0x118e23183768093 0x23922bec00b115d 0xf5442f48af82ea))) (q (q (w 0x2396237846890bf 0xd1a4b5c4a9097d 0x13ec3b3434786e2 0xd40ad82088ecf) (w 0x278e0ba8208935f 0x279626288c909ad 0x1fca322c64509a1 0x11d447949e782ea)) (q (w 0x5d4056827e91e7 0x27ae1af84e693d3 0x15562aa855311e5 0x562479c1bf12c9) (w 0x16742ea49ed847e 0x27be07782c48bab 0x1492484c0591211 0x3ac23549f187c2))))) (q (q (q (q (w 0x27d64f6887893e7 0xa0a4fbc013050d 0x27e6008816f13da 0xa7a489c9130bd5) (w 0xcd426349fb847e 0x34005828693fb 0x280616d88e093ff 0xa02501c35b08d9)) (q (w 0xf3c472428182ee 0xa1c0b889ec91cb 0x2cc1434a058506 0x22ee18d88ba940f) (w 0x562504c23504e5 0xb0a505c263130e 0x5843734a0d85b6 0x44c2504a0f8e06))) (q (q (w 0x14ec29b86fa9423 0x27c04986aa9427 0x174617485d08d57 0x1aac35280950dd1) (w 0x1ba604986ae8d57 0x5843e54a1582c2 0x1be436380930072 0xe7a50bc6a70d1e)) (q (w 0x167a3c8c1f70f22 0x58438e45ab8b56 0x258250dc6f11433 0x27c13a496187c2) (w 0x7d40128972943b 0x269c2154a1f83f2 0x21b6174886c934f 0x2022510c0a7050d)))) (q (q (q (w 0x6f44cb46578cae 0x6f60de8318932f 0xa1a511c2150605 0x8cc13b49f993f2) (w 0x5fc12b81508467 0x289602287ca84af 0x198a513c2f70da9 0xe82331c2911026)) (q (w 0x55c41848138636 0x28a60b582089063 0x1cba515c0390d95 0x28be2ec8a2d8226) (w 0x27d2518c0e713b5 0x940db49f58e7a 0x2882519c1f503f2 0x5e44434a2182f6))) (q (q (w 0x28d60e88974910f 0x28d251bc16703e9 0x5dc4f28199033a 0x275c4f247758eea) (w 0x1dc442249d7898a 0x169451b465b8cb6 0xa2c51047718aca 0x245e01a89169443)) (q (w 0x1d4a51bc0510235 0x11d42b947538712 0x25260bc89489473 0x1fb251dc64b09c5) (w 0x1644f14a3d80b2 0x290602a8976947f 0x167a521c0db0ab1 0x4c433549319262)))))) (q (q (q (q (q (w 0xdb427a466b891e 0x29161b784f486db 0x19ce295867307c5 0x9dc01a815b0405) (w 0x290e06b8a42948f 0x14ba49bc475126d 0x16942b2452f87e2 0x2926089867a8b4b)) (q (w 0x20622cfc1130b3d 0x21b240cc2e90a76 0x28bc1804a4b8226 0xf1e1e38896945f) (w 0x28e617485411471 0x1562526ca430ac9 0x6b440f4a4f8132 0x12bc260481f85d2))) (q (q (w 0x145c297851a94a3 0x168433484ab0a5f 0x159a334c5650ad6 0x6940fa4a53807e) (w 0x14341a084d094ab 0x295e0e781d70a1e 0x7da365c6ab0d95 0x184c21a4a598a8a)) (q (w 0x79c27a44358612 0x6b4158461383b6 0x2976254851a94b7 0xa12441c19d1105) (w 0x19242734a5f82b6 0x236a530c4a90cf6 0x245c27248db85d2 0x8f6338823c922f)))) (q (q (q (w 0x3962b0858701c9 0x1516087854503f5 0x1b8a2b0c0590411 0x56c0f885878412) (w 0x8f2338c20d006a 0x1644dc423d80fa 0xa3c10d83049373 0xb5e2ea82d68437)) (q (w 0x1ff22eac4471081 0xa342b24a638636 0x10c41dc885294cb 0x1641054853862a) (w 0x29462d08a5094cf 0x29a61e283bb0d21 0x1f32535c3c50945 0x8841034a6d8076))) (q (q (w 0x277c3624a6f8372 0x29c62e686f093bf 0x103435580970d41 0x1a8e17686a294e7) (w 0x82253ac045021d 0x19da53bc22302d2 0x140c1b64a79842a 0x1874207845886db)) (q (w 0x21ec48284f094f7 0x16de0b085b690f7 0x1d2c1ac8a7b113d 0x183c2248416920b) (w 0x29ee1ac874b113e 0x22f23e0c7c10b25 0x85443b44ed89da 0x241c3c7835090ef))))) (q (q (q (q (w 0x29f627c87c0917b 0x29fe23c84770bd5 0x241606f85411209 0x271e0b089c71025) (w 0xa1a4eac17113a9 0x7e4182815b0516 0x1c2c04f86ea9503 0x1e763ce8a1c8e17)) (q (w 0xc7a227c44f0ba9 0x1e7418245d58676 0x11423cec13105de 0x18bc31283a70c0e) (w 0x114422784a088a3 0x185c1bd845a889f 0x1146239867b0ae6 0x29c027817b1301))) (q (q (w 0x37c372445b8036 0x21e04380c28943 0x6f233dc7f10e3d 0xa5c01041bd85be) (w 0x260611a886c8043 0x2a0e09c813f0d0d 0x22ea542c17b0965 0x45a45dc5fd0c0e)) (q (w 0x15aa08bc0a10096 0xb8c0ac4a87851a 0xbb43de42e385ca 0x1ef609c891485cb) (w 0x38607080e30acd 0xb04071c22d04ed 0xf461e885e2922b 0x117242ac47510a9)))) (q (q (q (w 0xd8e29e80dd06c6 0x25aa544c1db02b1 0x14fc3824a8b82c2 0x6b438f4a8d8de6) (w 0x14fc38f4a8f8dfa 0x14fc3634a918dfa 0x14f438c4a938da2 0x14ec4c04a958e3e)) (q (w 0x2a5e1ad86749303 0x7660d184f903b1 0x2a66098813d0d41 0x25453d8433089d) (w 0x49c34f444f8866 0x4d435a41278256 0x2702093c1270d42 0xeec38441358a7a))) (q (q (w 0x4bc09d86a09383 0x1a2409586848277 0x10cc357413b8276 0x1f0e18d87c294f7) (w 0x1f0a54dc00b1065 0x209c14347c3808a 0x2a761dd874c904f 0x110254fc4c30851)) (q (w 0x1142464aa1861e 0x2a7e1978a9e891b 0x2792551c9cd075d 0x5544ea4aa58022) (w 0x2a9e197842893ab 0x15fa4d3c9a7084d 0x1cdc0fb4aa9865e 0x1c3e4e9870e8e6f))))))))) (q (q (q (q (q (q (q (q (w 0x1c22445c0ad1115 0x118a4e9c69d007a 0x7bc3454463871e 0x29ce1348a729557) (w 0xad2159c2e90565 0xba415742b585d2 0xac617482b0855f 0x204a2e9c2e90ba5)) (q (w 0x124c1ce4813892e 0x12262448936873b 0x28921b1c49506c5 0xbac10d44958936) (w 0x24de29f8a5a8437 0x207a454c4991151 0x12643d2481f8a7e 0x16de17985b68933))) (q (q (w 0x170a15bc2e9056d 0xbcc331448f891e 0x53e0a78a568b87 0x24c2331c49b1069) (w 0x122c53547a585d2 0x20d6174892c8917 0x22ea1e3c49b078d 0xbd450e4497892e)) (q (w 0x22ee1748a088937 0x223a1a8c2ed06a1 0x124c09a488f85ea 0x124e1748936826b) (w 0x22f2335c2ef0cd5 0xbdc33148bd85da 0x24b617989c68cc7 0xe7a498c53714c1)))) (q (q (q (w 0xc3c1ba4937877a 0xdd63eb83e507f6 0xfee05880ed12dd 0x259e2be800f12cd) (w 0x25be34a84750d0d 0x200a4e3c1db0385 0x14fc3534a098626 0xc6c38a4a1d8d62)) (q (w 0x204a512c4191256 0x5a43da4a57877e 0x296e0bb89e48f6b 0xd92000c0010471) (w 0x64c55242398bf2 0x64e47f85b3153e 0x59a47fc0d10565 0x200a0b3c5990b4e))) (q (q (w 0x14ec37e4a61806a 0x1c6254fc72114d7 0xeec4094aa588ea 0x2abe10a81f4955b) (w 0x2192353c13d0d4d 0x13e42a7486580a2 0x2ace0f0854e9563 0x1e5c1884ab5858a)) (q (w 0xb2c3f44ab78646 0xb241618ab98346 0x1b6e36d83029577 0x203a48fc91f0a21) (w 0xf742944abd86e2 0x4e409886b4957f 0x2b0e09886c89583 0x1b3a562c48108d1))))) (q (q (q (q (w 0x93c4894ac78262 0x114443683c307da 0x28e424483010e96 0xb4423a87bd01aa) (w 0xd6430e872f0bb2 0x133c14940d585d2 0x122624086c28787 0x297211dc2cd0475)) (q (w 0xb4415a472f87aa 0x4fc09e86848f7b 0x21b61458a5e8d0b 0x20f21e8c3d707a1) (w 0xc421cac371072a 0xccc25a49139236 0x203e1b88803101e 0x25b248dc1751479))) (q (q (w 0x2976104820b032a 0x54c1428a050495 0x92e26b89c502aa 0xa163cf83e7105d) (w 0x1e6a4e2c531157d 0x27523cdc351042a 0x29cc36548839106 0x275607689da8d97)) (q (w 0x1ffa502c0a510c9 0x2bc48c4a5f8142 0x324132808a94e7 0x3c3ab4abf818a) (w 0x4b409286868eaf 0x1a4609f86909593 0x1b32565c13f0d31 0x4c43684acd8262)))) (q (q (q (w 0x1ab409986bc959f 0x2b4e09e86b095a3 0x1cb2380c3bb0e01 0x4e435e432b8656) (w 0x44c3d0810a95ab 0x2b66483870895af 0xbfa56dc5410e31 0x4c436a4add842a)) (q (w 0xca448888c895bf 0x29c418243298962 0x288e1768a2295c3 0x23124b6c24312d9) (w 0x25b41614ae38152 0xcd436c496d858a 0xcd40bc84c895cb 0x2ba6106896495cf))) (q (q (w 0x29d2194c7550651 0x1b023d0c1130f42 0x4dc3444aeb8272 0x2ba418241378d6a) (w 0x1ac429e86ac8d6b 0x211e089884695d3 0x4da576c7351445 0x44c08541379592)) (q (w 0x43e089810e8217 0x129220ac1130829 0x44c08644a58226 0x4460898110821b) (w 0x115222cc11308b1 0x44c25144558226 0x127e089849e8947 0x106a20cc1130831)))))) (q (q (q (q (q (w 0x44c20b441b8226 0x1176089845c882f 0xe821cfc113073d 0x44c1d143a18226) (w 0x1dfe089877e8747 0x1f322bbc1130aed 0x44c3e547cd8226 0x1ce608987388f97)) (q (w 0x1d2a426c1131099 0x44c3ad474b8226 0x20de08988368eb7 0x21ba42bc11310ad) (w 0x44c33e486f8226 0xd6608983588cfb 0x1d722abc1130aad 0x44c190475d8226))) (q (q (w 0x22e608988b88643 0x227a15bc113056d 0x44c45b489f8226 0x17d608985f4916f) (w 0x242a46dc11311b5 0x44c3a6490b8226 0x1da608987688e9b 0x21f2478c11311e1)) (q (w 0x44c41a487d8226 0x15ce0898572906b 0x285a3c8c1130f21 0x44c40f4a178226) (w 0x19de0898676903f 0x24c251cc1131471 0x44c2d549318226 0x241608989048b57)))) (q (q (q (w 0x24b22dbc1130b6d 0x44c228492d8226 0x1e9608987a488a3 0x113a536c11314d9) (w 0x44c53c444f8226 0x2606089898094f3 0x151239bc1130e6d 0x44c51245458226)) (q (w 0x24de0898936944b 0x2a7248fc113123d 0x44c3404a9d8226 0x29d60898a748d03) (w 0x82a06ac11301a9 0x1b8a089c27d0016 0x183c20c427d840e 0x1aac36586c49593))) (q (q (w 0x1b2e50b86e48d57 0x106a4fbc01513ed 0xc6c20d47a38f46 0x1b3c45486ec942f) (w 0x28ac349470d8e1a 0x2bbe01d810e9457 0x144428781d70c89 0x2bce01c810e95e3)) (q (w 0x1dfa4b3c00b12cd 0x129257ac03b043e 0x28d4371478f8f1e 0x288c180828b041a) (w 0x1cd40864a358606 0x128c1c4850e95ef 0xf061e086250caa 0x128a49fc0b3127d))))) (q (q (q (q (w 0x28421dac3b508e6 0x3440864af98f1a 0x296652c810e95f7 0x2bf639986250949) (w 0xfbe1f7807f0bc5 0x25ca2f1c17f03e9 0x7dc03b802902fe 0x16ec087810d03f2)) (q (w 0x15a24b9c253074e 0x4340fb80770052 0x114399876114ea 0x1efe3df84a280ef) (w 0x1912280c1ad0a01 0x178c3b846458316 0xc144b983028bc7 0x1d408547718bbe))) (q (q (w 0x2a0203ac08f017a 0xbfa047c5df0b76 0x159c0a8828d059a 0x7dc0ae81a50356) (w 0xbac2ef85bb03f2 0x196032810485ff 0x5624b9c3a70b3d 0x14d42a74a81852a)) (q (w 0x1e3e1dd878e8a6b 0x29e230fc61f0881 0x6b415b4a7985da 0x2c06430831095ff) (w 0xc0c43b82cb1561 0x18bc31485df0fa2 0x2ac61dd8215094a 0x2c0e2c8856f0935)))) (q (q (q (w 0x2c161a683491079 0x41c51382170e61 0x5644f689b28e63 0x1fcc47e83fa9367) (w 0x1fce4a983b087f7 0x13224a9c3bb0949 0xf544234a278626 0xa5414148478a72)) (q (w 0x4463d18110960f 0x1c7a584c3d508b9 0xe3c1b94b0b86be 0x180c1d3810c86e7) (w 0x75c0e682b4871f 0xe3e1c7839e961b 0x106a46cca2d11b1 0x11bc2514b0f87aa))) (q (q (w 0x24c094874e9623 0xfc527810a8253 0x8542b8474f824a 0x2c563e885569627) (w 0x106a58bc21f0a1d 0x14645244b198c1e 0x2c6e18984c68a33 0x1eda091c123078d)) (q (w 0x29c3c447b789f2 0x1cd40854789803a 0x1d1e3a3810c8e6b 0x155a203c4070115) (w 0x13743984b1d8c96 0x1f443cc83590a1e 0x1cc610b85930b2a 0x8541a8804507ed))))))) (q (q (q (q (q (q (w 0x2c7e1e284a287ef 0x299a590c1bf0d69 0x18041ac4b2382f2 0x14a2593c39f164b) (w 0x554121896d08c2 0xf541af845c9653 0x1b2436686d10da6 0x2cae1bd83648d93)) (q (w 0x17ae21784310bd5 0x18b629e8b250c59 0xc6c564cac906b1 0x1d7445c85f8965b) (w 0x125c20a830707a6 0x150429f85fd0c0e 0xc6c252874d0c4a 0x9643f2430785d2))) (q (q (w 0x1d405e8185039e 0x18c203ac0bf060a 0x6160838979024a 0xc0203ac0750601) (w 0x25e452441cf8e6a 0xf4e58e84e684b3 0x124420c870b0d99 0x1c2e4bc88d8892f)) (q (w 0xada092c1250d85 0xfb41ec4735846a 0x3e220cc4190836 0x177c2dd8303054e) (w 0xc4c3d1810a8ebb 0x119c1d880cd079e 0x29340864b1d88d6 0xe9c146828f059e)))) (q (q (q (w 0x29362cf88d90cee 0x293c15982cd0ac9 0x290c5324b2f8212 0x1f8c597889f10de) (w 0x1043f1c59f0aea 0xc1452682cf051e 0x293651685d90606 0x299639b82a90fd1)) (q (w 0xa9c1568af70f15 0x1b5257bc04514ca 0x85457b4b2f85ea 0x4341538aec95ef) (w 0x2cc610a82e914ca 0x230257bc2e915ed 0x24c34048c1871a 0x1eb42524b3385d2))) (q (q (w 0x2cde24089f2966b 0x153a59cc37106f1 0x12044e1853507fa 0x112c1cf43fd85c2) (w 0x18ba59dc4a30897 0x154c10a89070ee2 0xd6c3db4b3d808a 0x81c0c7802e8f6f)) (q (w 0x6c0a44b3f837e 0x14e438c4b4180da 0x170a5a2c7211687 0x68c39b4b47812e) (w 0x154c55d82c1019a 0xda61db83689693 0x3341658aed0219 0x8542a98abb1692))))) (q (q (q (q (w 0x19fe170867e876f 0x2a0255dc0a1023d 0x19c0324a81852e 0x2bb602283a280cb) (w 0x2bca5a4c0390f95 0xd443714af3825a 0xc5618a8af09697 0xa0a5a6c2b90a9d)) (q (w 0x161a5a7c295047e 0x15e25a8c20d042a 0x2bd25a9c09f0f46 0x239420b4af5825a) (w 0x239633e860b0e96 0x2c3a5aac5690bd5 0xe4c0194b0f8636 0x1a8c17689388727))) (q (q (w 0x2d5e17683589273 0x27725acc0450d9d 0x13ca034c12100d2 0x25cc1784b5b837e) (w 0x1a06174868085e3 0x19124b9c3bf0741 0x1f7c0ac43418682 0x15c4bb4b5d8322)) (q (w 0x1b54056899e92ef 0x65412d815896bf 0x5d410489950512 0x27a25b0c05b13ce) (w 0x5d453389a3057e 0x4745b080e7029a 0x16c4cf8b5f0f72 0x3c24f4c99d0daa)))) (q (q (q (w 0x26920e2c1c506e2 0x5d410581c5057e 0x19c415805b0f72 0x16c08e81430442) (w 0x16c4f489e3015a 0x7164cf899d0daa 0x1bca4f1c2bf0511 0x26744cf82e91356)) (q (w 0x15436a811f038a 0x267c056899d0daa 0x41c4bc41c58daa 0xe341d741c5838a) (w 0x182c33e438d8762 0x26ae00a876c933f 0x27a618983cf0829 0x2d7e09087e113b9))) (q (q (w 0x2d8600a80131065 0x1634263884909ad 0x11942a488f68b1b 0xddc25988450a4e) (w 0xb840774845848a 0x19cc27783190592 0xec42c688451006 0x2b400583af071a)) (q (w 0x2d8412280110166 0x98c0de81588b1b 0xa240b788fd09de 0x642934b63848a) (w 0xec442284d916c6 0xa24006817b071a 0x16365b082450b1a 0x1c22422c00d1535)))))) (q (q (q (q (q (w 0x7745ae4a9b8b1a 0xa0c14488f70ff6 0x154c3e141dd848a 0x23de23f89028f87) (w 0x78428381571319 0x26360bc88c89207 0xec25aec9bd02b1 0x2d8e02c833106d6)) (q (w 0xd425b2c045076d 0x2a2236ec5530dba 0x1143b84b678446 0xc344b14b698aa6) (w 0x14de29b871e92c7 0x15455d4b6b8e42 0x2db60768a409577 0x225a037cb4100dd))) (q (q (w 0x1f062a9821f0f82 0x73a5a0c8fd16d5 0xb2c09386d50516 0x2b41708b410aa6) (w 0xc643fd80cd014e 0x141a093c08d16d6 0x2ca43e2854f1392 0x14cc45a81c30966)) (q (w 0x2dac5b0815502ae 0x9ec52e81c282af 0x55c5b588451682 0x20c409380b3057a) (w 0x194a093c0a71682 0x211409387df14ba 0x49e5a0827b16d6 0x7ea0abc8d7053d)))) (q (q (q (w 0x1b542a980450aee 0x68c4e381df00d2 0x56437182df0632 0x2a6c4228175000e) (w 0x56c1458a8511ae 0x2dac09388330322 0x98c47040699682 0x25fc0ab41cf8632)) (q (w 0x3b40e78a850ce6 0x20cc0ee819100d2 0x2a445b58b41024e 0x1a3c29f869880d3) (w 0x4fc5498a1d1312 0x233a093c131027a 0x2754560415785c2 0x646093812102ae))) (q (q (w 0x73e56a853d15d5 0x19fc566853d159d 0x49e0c88127039e 0x3e20c8c2f714e9) (w 0xbbc57940f985e6 0x98e1748afa839f 0xcaa13dc53d13d5 0xba431842f38616)) (q (w 0x141e1768aae8657 0x151229fc2f70e6d 0xbd456b454585ee 0x18c617b8a588aef) (w 0x1e6a089c2bf0225 0x14f4397465385da 0x1a3e17489048cff 0x1b6a227c12b089d))))) (q (q (q (q (w 0xbd43d046db85da 0x1cde1748a648e5f 0x1f0224bc40d092d 0x734280479b877e) (w 0x1d76176875c8a03 0x2ac23a7c2ed0e9d 0x4c459e47a185da 0x1dc617787708f83)) (q (w 0x352047c2ed011d 0xbbc1fb40d58272 0xfde096879a85df 0x1da3cdc2ed1625) (w 0xd4c125407785ee 0xbde39d810c8497 0x43239dc0390426 0x16458e474f8e9e))) (q (q (w 0x22d621689529063 0x233e18d803b16a5 0x682482c0591451 0x177c180497f800a) (w 0x154c4e884170c22 0x29c4165840d024e 0x14a41e782c300d2 0x2341618b6b0a92)) (q (w 0x2a524e3c055023e 0x21424e3c9c701da 0x2a54319c0ed0c66 0x2aec3194851938e) (w 0x18ce54a885101da 0x131a428c81702b1 0x18cc54849c7833a 0xb6e16d81588c67)))) (q (q (q (w 0x2d4c34e80351039 0x19e240ec31b119e 0xe4384869d0f06 0x233e1db8035008a) (w 0x26e40cc80591545 0x17ea36cc3330db2 0x2ca4066854f14fa 0x1034500815912da)) (q (w 0x22c0a580ca9373 0x55400e81950446 0x82c10681db1372 0x10344e8842d0412) (w 0x2afa00ec4b302f2 0x2c001804d0296 0x1b6438483bb003a 0x274425988cf0dc6))) (q (q (w 0x1034093852702ae 0x1bc431986d51522 0x10b454a83df00d2 0x289c38e401d96d6) (w 0x1c24305881d0836 0x17ec418816b0b22 0x6e4066846502b2 0x15242a382c10586)) (q (w 0x1474299809f079e 0x1a7439881ce903b 0x73e2a983b30f06 0x32416380ff0115) (w 0x17340d182df018e 0x1cbc2a281590532 0x56c0b98011000e 0xc6c38e84c9008a)))))))) (q (q (q (q (q (q (q (w 0xf3c0228b530626 0x22e37186f1013e 0x73c2a488a70585 0x2074371808b0e12) (w 0xf7c00e85330a3a 0x1bc454a871f013e 0x2dac2a9842d0daa 0x2a44319812700d2)) (q (w 0x73c3cb8912803b 0x28a2045c1910e12 0xb0c0ac82cb1122 0x22c371899b141a) (w 0xe9c2bc80350aa6 0x210430880cd0bbe 0x1c7c04f889907be 0x2dac36a86f1152a))) (q (q (w 0x2a44319812700d2 0x15fa00ec01d079e 0xd24185884b001a 0x2dac29584b3098e) (w 0x2a542a3834906a6 0x24ea045cb6b0a62 0x1b8c01a869d16ce 0xb0446788a10cea)) (q (w 0x164c2ff85490aa6 0xdac06687090bf6 0x49c233846906b6 0x1bc431986d51522) (w 0x14ac259853300d2 0x1eac29485310622 0x3fe5b5801d152a 0x14a454a85471095)))) (q (q (q (w 0x3fc1858b6b003a 0x233c37140ff8732 0x14ac25981270db2 0x2a4407f870916d6) (w 0x14a429886330daa 0x1ce200ecb6b003a 0x285a07fc045042a 0xc6c5a94127813e)) (q (w 0xb4c011823c839f 0xc042bc85fb111e 0xa662ef83a70b8e 0x2dac00e88710e25) (w 0xd260a580c8858f 0x14fa1a9c3e11139 0x1f5228ec2130072 0x22c30f45318f06))) (q (q (w 0x12cc29482c7138a 0x7438983e112e2 0x2442045ca9516d6 0x16cc37a832f1552) (w 0xde41cb83ac858f 0x1a4122855e872f 0x2b64516862480d3 0x14ce0c7887e875b)) (q (w 0xef609783bd0ae5 0x2c9a11ec24f0479 0x1504178454586be 0x15262ca810c85e3) (w 0x4322afc21f0d11 0x65446e461f95fa 0x10520b4c1690f6a 0x50c44546338636))))) (q (q (q (q (w 0x11ac3fa846c8e5f 0x1ed6562814c8e63 0x105a3eac015005d 0x27c36747f593a2) (w 0x25c357481d8dda 0x1bb631984170dda 0x17d2095c12b0f85 0x143a1bec72306fa)) (q (w 0x1eb431947c39382 0x2b6c37e47ad92a6 0x210602c8b389063 0x19da425c14110cd) (w 0x7242d6487f8d16 0x16b615982b10052 0xa2c14180b10da9 0x3ee19f80fa911f))) (q (q (w 0x1c7a19fc08d10dd 0x143c26784cd0ece 0x99406247678a22 0x8b404542658192) (w 0x1c160d687049123 0x1baa44ec1ad0f49 0x271c46e44a18942 0x27c378417182e2)) (q (w 0x229e1df8b168dd7 0x89a467c2150a1d 0x1c220f2c1e500d6 0x3ec5084913953a) (w 0x18943c583010946 0x163c39985890bb2 0x29fa2c4c2d105d2 0x163e25187650862)))) (q (q (q (w 0x1a724dcc13f0d39 0x15924e0c6c30286 0xa34147821114aa 0x8ce04e82328423) (w 0x271e5b582430115 0xdee1bd838509c1 0xe160c5817f097d 0x109e1ee8437084d)) (q (w 0x22c635985cd1161 0x1be209cc1390d3d 0x1bba34fc6fb0952 0x543f946ef9362) (w 0x272602d820b1363 0x2c024f5c1ad01f1 0x2c141884a17960a 0x144c4b34a1d9202))) (q (q (w 0x15f61f0857c92cf 0x76627881d909ed 0x1d564a687550621 0x2a624a6cb450e99) (w 0x27fa513c1210fc2 0x2c5428847f98ff2 0x3ac09b88d89453 0x8341458a5d0fbe)) (q (w 0x4c13f4a558412 0x2a6c39883b1057e 0x5d453380590732 0x1c7c498871c94b3) (w 0x248c53381a3038a 0xe6454d81d5096e 0x29641ad872102ea 0x5d45b681c514aa)))))) (q (q (q (q (q (w 0x2a6c0ea8b6b00b2 0x17dc1b24a558732 0x1afa1bfc37f03ae 0x138c25485e305aa) (w 0x16ac013817f06fe 0x192c2cf85bb03ee 0x17de12981c50aae 0xd9434b838100c1)) (q (w 0x17e41c281891656 0x146c1eb85690fce 0x137c0d782c1045a 0x155c31e85f70346) (w 0x23641298a490cbe 0x1860e286770596 0x1a6c0c4c0390ee1 0x167c03083658da6))) (q (q (w 0x16f2030c137038a 0x68c3f382c107ae 0x18f42548931070a 0xe06524865f0aae) (w 0x167c1c081890d9d 0x19dc16588d904a6 0x137c1c0869689bf 0x94c389859f06ca)) (q (w 0x18433b82cb11b2 0x3ac0768713026e 0xd92030c1c50886 0x71c51585e30702) (w 0xb140d181c303ee 0x236433b82530596 0x167c2dd86e304d2 0x25dc1ad89dd16d6)))) (q (q (q (w 0x160413480610e62 0x1b8c25b892316ae 0x2a6c5b581c514aa 0xfc34140618732) (w 0x1a242c7889f021a 0x3b41d981370d0e 0x1cc443a80cd01d6 0x71e3498399038a)) (q (w 0x2954371821500c1 0x626109818880c3 0x6221b2c0ed12ed 0x18434c86d1025a) (w 0xd9454d8b6b0b3e 0xe640e28a550dc6 0x43401c81c680c3 0x1b8c5ab85950f1a))) (q (q (w 0x4dc0668399038a 0x6261b8873101d6 0x141c085809b02bd 0xb4c16a85bb074e) (w 0xedc427865d007e 0x1a1c34b868b0a1e 0x147427c86e30d26 0x13c427b81a3057e)) (q (w 0x71e06686e3096a 0x249442487f91005 0xdc443a817b0666 0x7140e381888703) (w 0x4dc43a83b30732 0x4de1b8873101d6 0xd40c4cb390799 0x4dc344821303b2))))) (q (q (q (q (w 0xecc1c084b510c2 0x1b8c030837110ea 0xe6454d81c514aa 0x278c27b406186ca) (w 0x1cc425a80150026 0x2a6c1b883811006 0x2d2a09bc04f0732 0xa1c11f828b14ba)) (q (w 0x540098ac10512 0x177c1b283b113e6 0x71454d8b6b0b3e 0x27ea0e3c7ab0732) (w 0xa24143801b0336 0x273c3a644df802e 0x14761cc81c5144e 0x1b8c2a784f9119d))) (q (q (w 0x137c0ac817505be 0x1474053873d169e 0x19541d9804f0e26 0x137e1cc81c5145a) (w 0x5c14581751695 0x2744053801b018e 0x10244e18ac10e9a 0xd9426f881b0806)) (q (w 0x167c2ef83b3009e 0xe640e28a9b16d6 0xf2409b87ab0f06 0x100c1d281c68807) (w 0x71e1e48137009e 0x71c1d7828b13ed 0x2d2a1d2c061009e 0x1bc01981df14ce)))) (q (q (q (w 0xd9456088d9041a 0x23dc0e383a5009e 0x7145b5859f0bbe 0xd961cc8a9b026e) (w 0x55c30a81e107f9 0x2a6c47b813706ca 0x1840e389ab0732 0x7b4080853480c3)) (q (w 0x280418689ef058a 0xa240ce89ed09ae 0x21d400589ff09de 0x24940bd8679100e) (w 0xe6454d8923096e 0x6744ff838c8203 0x5ec42489cd079a 0x40209bc9250666))) (q (q (w 0x89c09b887509d2 0x2a6c49184b703aa 0x1352080c0610732 0x209bc101033a) (w 0x134a000c25100f2 0x27fc4fb83af069e 0x27b209bc101026e 0x40425a8879132e)) (q (w 0xe341bb83991536 0x27fc4fb83b100c2 0x5bc4bf89f88203 0x4dc113810102a6) (w 0x1841c6837703aa 0x4064ff89f70762 0x29743f9823f1101 0x4de02c817503aa))))))) (q (q (q (q (q (q (w 0x7145558b5f11b1 0xa2c09b86e30732 0xe6454d8b450202 0x1a45a2410180c2) (w 0x1b5439786c280d3 0x1c4c38c844f08ea 0x1845a2874b0202 0x289c3598399038a)) (q (w 0x1e1209bc58d13a2 0x8400b891d080a 0x794112818f0f12 0x13c00d80a700e2) (w 0xc1414589f480e3 0x2d142cf85df041a 0xe640e280610b1a 0x4dc08080710242))) (q (q (w 0x54c0ed89ee82a7 0x2d1410686770596 0xe640e280610b1a 0x1c40a381211312) (w 0x21d20a9c1370202 0x77c16241c78726 0x54c03681c703d2 0x184038814701de)) (q (w 0x404027801b1312 0x94c1e1406d826e 0x85453c83511452 0x167c2ef82690e3a) (w 0x29e40eb88ce80e3 0x1b41d98adf00e2 0x2dc51686551312 0x1842c68b45026e)))) (q (q (q (w 0xe640e286e30202 0x27440b8894c80db 0x1841d989cd144e 0x116c4928399038a) (w 0x19e4080806d0666 0x186080804f00da 0x2a244f6829504fd 0x8245378137014e)) (q (w 0x1840ba8a6714ee 0x156a030c101009e 0x23041d5406d8016 0x13c198872d0f06) (w 0x29c3cf81210036 0x21e14a808680e3 0x224062840100c9 0xc40f1806b0f06))) (q (q (w 0xc9c21d403191f6 0x1e2401080170112 0x21c018815902de 0x6c03887e11582) (w 0x29c0908b5f009e 0xab4153873a8037 0x1bf439b86d48043 0x1bf401086d48063)) (q (w 0xc601880218d3a 0x2a42035c57d070d 0x1c65b5808b048a 0x10ea043c215123d) (w 0x20ba035c90100d6 0x10f41fc80c58166 0x1ac41841018ea2 0x1c41a68101014e))))) (q (q (q (q (w 0x6e00d8a2680d7 0x148c27a897b0381 0xf7c18888610a06 0x8439b41019022) (w 0x15c371868b0daa 0x2ce442083c9006a 0x1bf40808399038a 0x20c41b8801b13a2)) (q (w 0x86038806b127e 0x1b8c0e08551119d 0xec44f488108203 0x1f4408080591082) (w 0x129431286290c0e 0xdc400d87130042 0xecc035893f1062 0x74c2a7402180e2))) (q (q (w 0x15c345803080d7 0x1eac59c83c9006a 0x141451f86e300d6 0xdc4010861303d6) (w 0xe640e2801b1062 0x20c2010ca9f00e2 0x860388021121e 0xf9c1c084b5142d)) (q (w 0x2cc417879f1536 0xe640108061127e 0x262409c402180e2 0xc65418ac1027a) (w 0x1ae106821504f9 0x20b2080c21511b1 0xd45a9413782aa 0x443b741398626)))) (q (q (q (w 0x1bd40bc89d682a7 0x7060bd832c82ab 0x676262819d13c9 0x67e1ab819f09ad) (w 0x1540ba89a9023d 0xd420eac0ad038f 0x441c341db8f1e 0x79602b8aa883bf)) (q (w 0xa24299825b1511 0x128a0f4c1fd13ce 0x14410341eb8c56 0x19da0f6c6d50346) (w 0x83451b82e90242 0x334548869d03da 0x19ec36a86fd054a 0xba409f867683db))) (q (q (w 0xa9454881ed043e 0x208c5a241ed8dfa 0x168c58f420796d6 0x192c48b4225842e) (w 0x156213ec5570f9a 0xa3c2b2874f019e 0x227c03d845c84ff 0xa561ac861d01b2)) (q (w 0xd6c23787bf073d 0x119a153c46d08d2 0x1ccc1ad86251622 0xa9c066810d071e) (w 0x44005802e854f 0xcb62228722855b 0x131a1a6c25b0f51 0x282a0c7c199031e)))))) (q (q (q (q (q (w 0x81414082c103c6 0x16545ab428182ee 0x25ac28485aa86af 0xe721b2c5570c7a) (w 0x15bc0714381964a 0xe3e4c1872081c7 0xe4e23884730f61 0x1c82196c32d093d)) (q (w 0xec384439d92e2 0x180c1d043a58d3a 0xf0e245869c8757 0x28421f3c4330d59) (w 0x1c821fcc83712de 0x12a439043fd8a56 0x100e33086688803 0x295a08ac1150d95))) (q (q (w 0x10041e9403b8076 0x12cc3f9808b12e2 0x68c0df82bf0e3e 0xd6c1cc81c50e3a) (w 0x100619880590762 0x16420081df14cd 0x200c2e780f283bf 0x153a079c33100b2)) (q (w 0x138428b84f90a5a 0x19f42ab86610c96 0x8d425489810596 0x246c13086f10e42) (w 0x12cc3f984631522 0xe640e2871d0e3e 0x1641d8835b019a 0x77c07986fd0662)))) (q (q (q (w 0x1644071808a81e7 0x49404f85fb113e 0x1fcc07680eb0daa 0x38e1cc81c5019a) (w 0x16442b782e31229 0x41c04f85fb01de 0x205c1cc81c5019a 0x18437880e31006)) (q (w 0x164079871302b6 0x3be5918a67002a 0x77e02c865905b5 0xb1216dc0591341) (w 0x101c06342e383be 0x1f3c4df8ae10a9e 0x5644cc850504f2 0x17642cf8b450486))) (q (q (w 0x8b413b85c10b8e 0x39c3ff82c100ce 0x38c1d786d51006 0x77c1cc81c501de) (w 0x56c10682db0de2 0x1c00889650402 0xb8c0798713002a 0x205a071ca671646)) (q (w 0x9e617181df80b2 0x56416c812501dd 0xb664b281df03c6 0x4400380c31531) (w 0x96c12f80ef0242 0x299c08381df02b2 0x1e13c82d90582 0x88434e812d01dd))))) (q (q (q (q (w 0x1e13c8965000e 0xb5410d8a510ac9 0x1d6c2ef863905a6 0x104c207862f0c4a) (w 0x11d422b84a307aa 0x19c090869d01c6 0x1bc426c835b0766 0x56c38e87130ffe)) (q (w 0x1fcc1d883af0e32 0x4400a81750d86 0x3b41058b2301e6 0x1c36a805901ce) (w 0x9e40668965041a 0x1e0ef8399038a 0x1c7c38c8a950a89 0x171c52387cc8187))) (q (q (w 0x13439540e38b3e 0x244a077c20d0406 0x3bc00a8429085a 0x38c046809f0e26) (w 0x2382071c677041a 0xb1412e820502d6 0x2584229871883bf 0xefc0468713073e)) (q (w 0x1a740878579021a 0x26f439985fd074a 0x78c18181590bb2 0x1c2407181df041a) (w 0x2cbc36a82cb000e 0xb14164822d0de2 0x1a72071c7fb04ba 0x49409682dd16ba)))) (q (q (q (w 0x1b54162825d01c6 0x214402a865881c7 0x97416280e300aa 0x213c4008b6a81c7) (w 0x1a7409683bf0cee 0x1b544bc89a1009a 0x234c0ba80ef1482 0x12d400387090596)) (q (w 0x38e16482c501c6 0x3be12e88e10589 0x48c33a84db07ed 0x3be0df80ee8247) (w 0xb24156897511a5 0x6644c28987058a 0x3bc071895902da 0xa2c32b40ef837e))) (q (q (w 0x25d44bc812d0996 0x1b5400387090f8a 0x5b62a48358824b 0x260c476813711e5) (w 0x8340df8125037e 0x49634e82ad11e6 0xf1c33a87b707ed 0x33437882f5025a)) (q (w 0x1a7436a80ef0e12 0x26da0efc1bf000e 0x25e425a812d152e 0x1a7409281df0632) (w 0x154026800f0daa 0x33415d88f30402 0x6fc003870901de 0x83409682f6824b)))))))))) (q (q (q (q (q (q (w 0x33401a86d512ca 0x49416082cb01de 0x154026869d037e 0x25e2077c05512f2) (w 0x22b444b412580aa 0x11bc2ff8595126e 0x2dac2ab8359077a 0x1b5409280350afa)) (q (w 0x277434e80ef0e12 0xdd20efc055009a 0xd642ca8897019a 0x1c2436a812516d6) (w 0x1344ee869d01de 0x1b0a100c1df00aa 0x1c7c06680eb0246 0xc544b941238e12))) (q (q (w 0xefc10f8af50076 0xa3c14687d10bfe 0x27c2bc88a90b26 0x22c11682450de2) (w 0x774378403b8e12 0xec536808d013e 0x77c38982010246 0xd4026869d13ba)) (q (w 0x15436a812501de 0xeec061403b8e12 0xec3848125006a 0x1c2a01dc05901de) (w 0x1d1426040c38abe 0x496022816c8247 0x60c11a828d0b59 0x77e3dd872082db)))) (q (q (q (w 0x1c82100c3e10e41 0x90c39042038482 0x90e29387208483 0x1c8213cc5250e41) (w 0x12c439042d38a52 0xb6e28984b685b3 0x1c8216ec51f0e41 0x144c12442e38a46)) (q (w 0x6600c87208493 0x1c8217ac3dd0e41 0x144c1f242f787be 0xef628983e8862b) (w 0x1c821dfc5210e41 0x144c40d4245848a 0xf7628984b4878f 0x1c821efc8330e41))) (q (q (w 0x22cc39043e190ba 0xfa6205872087cb 0x1c821fbc51311d5 0x251c39044018ef2) (w 0x101e4978720880b 0x1c82130c2610e41 0x144c4c94409900a 0x103e43887208817)) (q (w 0x1c8221dc9f10e41 0xc64390443d91fa 0x111646e87208633 0x1c82227c9690e41) (w 0x235c390445392c2 0x116e339872088af 0x1c8212ac2550e41 0x144c1424463938a))))) (q (q (q (q (w 0x92e289824a850b 0x220a236c513101d 0x1dec390448b8a26 0x12c64b68720893f) (w 0x234a0dec1bd0e41 0x1fec39044b58a26 0xdd62898374896f 0x1c82262c5130a69)) (q (w 0x144c36444d3930a 0x136e289890289ab 0x1c8226fca9b0e41 0x144c46a41dd83ba) (w 0x13d6289892689d3 0x1c821a9c3530e41 0x2d843904509908a 0x147e28987308a3b))) (q (q (w 0x1c820b8c1710e41 0x5a439041d383a6 0xca6194872082d3 0x22ba290c7550e41) (w 0x20e439045238a26 0x109e21387208a4b 0x1c82103c513040d 0x144c4a645278cb6)) (q (w 0x14a62be87208a27 0x233c0eb827f05ad 0x177c1d387d10606 0xa34147862f0c52) (w 0x3e2295c21505d6 0x544268852d839a 0xe241a185e90c86 0x1f443cc88cf0a22)))) (q (q (q (w 0x18c0654535842a 0x18e0a38089020a 0x18c36182d504fd 0x176c2c983030596) (w 0x128c216846f0a6a 0xfac10a852b0eca 0xa2c1d9878315be 0x1734175828d051e)) (q (w 0x72418140638daa 0x9b42b282cf055e 0x15d42ef828f051a 0x10741aa80168113) (w 0x71a065c9a70882 0x115c0ac4105815e 0x20344b284b30372 0x71e50082c0828f))) (q (q (w 0xb0400382e312a9 0x8340df875b0596 0xbac3a58a95101a 0x10b408286f10242) (w 0x13d402a80af023a 0x24444be80ed1052 0x79c2a741c9802a 0xaec12085d702b2)) (q (w 0x11bc0a381fd038e 0x244441484f50392 0x3b40bc801502d6 0x1b0a0a3c05512fa) (w 0x4d438441c9954a 0x187438c80f30e3e 0x3ce54a80cd06b2 0x7f6471893515c9)))))) (q (q (q (q (w 0x7f417581c901e5 0x1bc40a38209005e 0x1544be80ed135a 0x12a413d40f3820a) (w 0x51e10087d6820b 0x28ea0feca7111b1 0x143213fc5570952 0x1f72157c50f0682)) (q (w 0x2a2c37242bb806a 0x1aca1a0c6fb0df2 0x19942974355827a 0x107611a8afe87d7) (w 0x2a82220c5031489 0x11fc1fb45038616 0x24aa1fbc30f06de 0x9c584447f933e))) (q (q (w 0x7b60f682b08a1b 0x14ae37e89eb0e39 0x15ca2a2c0390b6d 0x189425141c98392) (w 0x5960b282708a93 0xe4c2f083d51215 0x14dc50e8b428aa3 0x68c4ad82708ab7)) (q (w 0x15bc40c873505f6 0x8d452487930cfa 0x40c12f82488abf 0xafc3e341038586) (w 0x5e4105457d8f52 0x234047458180aa 0x25d414583048b1b 0x16b60df85808b47)))) (q (q (q (w 0x1b8c2d682db02a9 0x11fe5a1847e8b5b 0x6da2dec21501f1 0x2cc29145e1839a) (w 0xa1605982848bef 0x1512315c3c5162d 0xe43e64545842e 0x196620f893e8caf)) (q (w 0x1c4c33e860b0fe9 0xf3c0468399038a 0x196605386590042 0xb6c42482f70621) (w 0x1324401806d071a 0x2c641ac44c98016 0x19dc07b85e68cb7 0xf0c10f842f0782))) (w 0x1e3444f84170d3a 0xd6451686d50c1e 0x7bc9dd0e26 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4316799351716659257354),(3,113812004266154),(4,972886933268275348),(12,134704066871402),(13,13893034017),(14,128654806835287),(16,13893034107),(23,1058448728514674830),(24,1277985),(29,12550791311),(36,2877899250978227609610),(48,117661637238967),(49,4239536162097382957838130087321610),(50,66498631664601462463430801),(52,128657491681403),(53,11409670193),(54,13960339607),(55,62870636585529175610343564),(56,15704973435),(58,435608955238943129185374137743920800645130),(59,124836680667673518697349151),(67,468422745127247904),(68,8783244018592185925225348939857943),(69,15704932475),(71,130872972157180921396854798),(85,972895730301067417),(92,1058448729051619470),(93,101167352111254),(97,5829819712712527314974),(98,118211594543287),(101,65592158768899718504431758),(106,67076316684317),(112,222657212014619),(113,1035930730377855130),(114,3320675157441081655306),(119,129205167054991),(121,118210050777247),(123,4340826887759702567941266590908438),(124,11142297321521979711530),(125,47189460052425859396275059923991371802),(126,1058448728716075162),(127,2914837791065912893462),(128,549473243158143008),(129,544750443698991235197847158899),(130,109412029908202684592807978),(133,10551816850933027127318),(134,10551816850933027127310),(135,10551816850933027094542),(136,215426352397781678270938529806),(137,6899906540717217112215),(138,4665414777546453007189362027651104),(139,720663361889706129),(145,1292589724481404966),(146,36875152363058853505654810),(147,103366957998188231465033759),(148,247724370334834713),(149,304564382751077437900759228441),(154,12765628834750780792858),(155,12148154512),(156,60149335686491133622616095),(157,86871620321313),(163,8634062633025789968498),(167,1657522581810946093),(168,222104838832168),(169,15503999127),(170,15503999151),(171,120409074057373),(175,31131758528153741401669642),(178,6288274916705013683695291581448232),(179,3763379014006881976359),(180,8670811988390866919538),(182,52174673573287841298998432143522537518),(184,8523287577596651708530),(192,886396201584064473639910785034),(194,1441184320109928477),(196,71032472517629884062892174),(199,127006882013353),(200,10551893420373096783894),(201,127008761372879),(206,127008761127078),(207,1908873),(217,2140029502325308669962),(222,1058448729051603058),(224,127008761110678),(226,639039),(227,102816283967656),(228,8043483044754812813344),(231,255041945254986797511415685134),(232,11812593815),(233,74055414373065701268734066),(234,102816619552927),(236,581900130225781883587889848334),(237,396360201676382240),(238,842273745968218226),(239,1062978720179241074),(240,130307833036971),(242,8523373161384681005215),(244,6752305564330484818070),(245,468424944150511648),(246,6369256027704561958970748039315483),(254,6715299457048007540768),(256,120410953375858),(257,100617462112370),(259,945869731537051763),(264,960732746672498006682182737958),(269,1441182120080048145),(274,27807581459091686357606414),(275,11879694480),(276,932356186829086879),(281,93694961032858202682998803),(284,15052948530999511834634),(285,92487031332919954129707026),(286,4206118888923669422090),(288,102816485367922),(289,134155586650226),(290,102816619585650),(292,100067639189619),(293,70428452365695938834120819),(298,1058472919582457970),(299,1819518574713471015),(300,27918581882),(302,102816485294234),(304,8338914727845095194738),(305,10551803340134145040398),(306,7969808679346279465096),(316,134155586912370),(317,13355924648408021327914),(318,34564126651285783121921600754041479190),(319,36876480735830733566230570),(320,8523238035801391882410),(322,981902930159788147),(329,2103172047373022330904),(330,36875595138968064400547859),(332,71946777681973695237281626077134053405),(333,12416630936),(334,486445937515118606),(339,542281208764361198688587210766),(342,129205167054999),(343,111225160360664306899353644),(344,11585104750433446281258),(345,11585104750433446281242),(346,11585104750433446215706),(347,549471593488007194),(349,113812741693455),(355,1040455773166665935),(361,134154512908402),(363,2250764014361208225820),(364,129208120270962),(365,15705333875),(366,134705409581170),(369,124808731189362),(370,2213825487468333629454),(375,2914837791066583990303),(376,3357586677029776121870),(377,14430052505),(378,118211795902578),(379,120410819158130),(383,130868396936808676827742222),(387,282281462043940593504478519328),(388,216059672625224),(394,117661972979827),(396,846779546565165170),(400,827042477460455760500823244872),(402,127008761307334),(404,1058472920455127154),(405,1441184320109936669),(406,871610736320549318882520326214),(415,5571466183503442796594),(416,7261682063565781206096727329161263),(419,1058466322848104590),(420,534845713388860324655253291144),(421,128108541436054),(422,8523229028602338467990),(424,175925618925600),(425,1040451924875460722),(426,1245217),(427,19261243439),(428,28723593278),(433,12765628834200420605963),(434,2474738730801716080820059944337446),(435,3911061066183835009039),(436,99740291233319035324686346),(438,129206509478058),(441,121510666289355),(442,8634062632476034154611),(444,113813011112078),(445,13355992207350703988813),(446,6774587279018832520536411041497158),(447,269898132273184108093777444874),(448,36876185511349515530584126),(450,1612345298024603689),(451,118211392749710),(453,126941195970631135958482956),(454,113813212414094),(455,1058472919313989746),(456,8670987648019868508330),(457,213311497658440),(458,8670956116774760267930),(459,1067469673812541582),(462,1017933926738837618),(463,1504246261309063182),(464,1504246261309030414),(465,1504245711217672206),(466,113259361591311),(467,3547423),(468,8634058125577939419334),(469,1945599024791339022),(470,927808599622139936),(474,1585317101915709472),(475,56523849661842749355450382),(478,119861130453107),(479,134704335839346),(480,226504563097632),(483,134704537428083),(488,4243142995755611521034),(489,4501487493026295562282),(494,15436898419),(495,842273746773524594),(496,945869733147590762),(498,124259244089458),(499,981868287691006039),(500,968391028410359922),(501,120906233101579845573705778),(503,3431468238265322266634),(507,1058466323318284403),(508,12987489698381862469664),(509,7932942225992777457819),(510,124258908258418),(512,1058472919448469618),(513,8539196535267467364328836025385000),(514,124259378307186),(515,8080646800015688802418),(516,986400482003206258),(517,6936818046562150334579),(519,120411020517490),(522,1540279456911474758),(523,1540279456911474710),(524,846853145309220564801958363154),(525,1540278906820018198),(526,36876480731300742438445082),(531,968391028141899890),(538,3283907800872843280408),(541,1099002568590942322),(542,102816686727282),(543,28723593247),(544,129207314784426),(546,842274297670320242),(549,100949844255748467131539470),(551,1017928976990388338),(552,4501415423886579990554),(553,986406526230118514),(554,12765696388745191374922),(555,124257364779122),(556,12765696388745191374874),(557,1017933376915914866),(558,12765696388194831515674),(560,121510397894811),(561,118211795632242),(566,71032472508611137922777203),(575,65890700330010193659674646),(577,1540278906819895321),(578,14832697501),(579,1504322136134205510),(580,14832853020),(581,8523413677836462268531),(582,3246982782028527960095),(583,27808245609429035710103574),(584,12618090910408166268998),(585,11585037196439035723823),(586,23878056036510077672480790),(587,846816880043695580120248672326),(588,26599578080272879938953242),(589,11437373169657520111647),(591,990912328974811250),(592,8043618185727237677083),(593,193520221159456),(594,193519952724000),(600,6936818041063652671602),(602,103916064104563),(603,842273747041992818),(605,1058470171944542378),(609,127008761389254),(610,8707854111269780349043),(612,69823546707022453740454039),(617,1058473471284396146),(618,57493857441348988631825441946956185626),(621,8744810645413869043827),(623,102816619053134),(628,842273197286178931),(630,130305953980587),(634,119861331779699),(640,13429720619805338624043),(641,14564303000),(643,166029410254886),(644,102816619290738),(645,202317388120143),(646,856691383666142408769810849803),(649,8043298378478392950816),(652,4501528034769327603762),(654,109413957820530),(655,986405979695562867),(656,1058472920589369458),(657,837770147750133875),(658,986407080079573106),(659,8338910223695779127410),(660,120410952818802),(661,91282385720906767338438703),(662,91277921235013572783104045),(663,112443752364277441350762546),(664,118211728760977),(665,100617193595030),(666,8620254365300965910656805624995880),(667,15704481907),(671,14508844018487257410519054),(673,14610375311811408511034),(674,4501469454986473889809),(676,226505569992736),(680,6936868841488946826899891111444552),(682,27506309356490795795062810),(683,28455157822),(684,26105495562),(685,977394932284088435),(686,26373931018),(687,3549773292486679900827599532990490),(688,113811266068646),(689,118209916428351),(690,213308745809960),(691,27179237386),(692,27447672842),(693,224853617901608),(694,164380478373928),(695,3449143),(696,3837283089390395326496),(697,549489737443295264),(698,3547451),(699,16926990787607296603275286),(700,10551929453568162258958),(701,3186959),(702,69822365989283351690920078),(703,977397681265098894),(704,127005338452127),(705,3514649),(706,3547417),(707,96768164479022),(708,10588845461912741453850),(709,3514653),(710,130872971697813208642543630),(711,123323420500377217538449437),(714,3514655),(715,513468638280433674),(716,216057524879400),(717,218256548134952),(718,220455571390504),(719,28992028734),(720,3187043),(721,792351447361022664150297739296),(722,162181455118376),(724,4501401918585793077279),(725,4501284803553461092390),(726,1040434328931033134),(728,1288059732078305294),(729,1040455773166624934),(731,4501469454986541129742),(733,3547439),(734,1360143716006092842),(736,3383607),(737,2029367053930090143766),(739,3547447),(740,8633787858466026315806),(741,3383611),(742,10201014327),(743,118211392954527),(744,11437499272096421175334),(745,11142315338119512449038),(746,1468229559589126215),(747,16443400371),(751,3547457),(752,10994750418568285085706),(753,50180425800181940729301195231133532202),(754,3252579),(755,3431499767861029175324),(756,222656742391880),(757,224306345467980),(758,3318087),(760,130307833077937),(762,6774587278111916776881606179225670),(763,968376186748395635),(765,10551929453568162258970),(766,3383631),(767,3481935),(768,3514703),(771,3383639),(773,3449175),(775,3514711),(777,129206173704365),(778,120409073991837),(779,3416411),(782,3514715),(783,26599319789814406535397390),(785,3210048754886318964761),(787,118209245347999),(789,24696946705),(790,32342566113845914806902846),(792,14508844018487257410486286),(793,12618036865563303231567),(796,3383655),(797,3449191),(798,3481959),(802,3874275662227241861164),(803,3383659),(804,3416427),(805,3481963),(809,252227420206399502),(811,36874525106198106565951505),(812,116012369764503),(813,4501397412237386694678),(815,3416435),(816,3449203),(817,4501361364196363853846),(820,7504793645481232172707526209798184),(821,67074236284959),(822,1040449725315334286),(823,176478864670768),(824,3288653839),(827,549473243426586656),(828,127007553347726),(829,128655344123947),(830,28186722366),(831,111829881547431942942285874),(832,409860003831472150),(833,1842020078430904330),(834,10201727009),(839,3394610784961363705887),(840,113259361976353),(847,8634112156672665083962),(849,95667712679960),(851,102264782405665),(853,963870386419859479),(858,11806704430571552440352),(861,977399330801049742),(875,6715398548333900587023),(876,15503843503),(877,2213825487468602114080),(878,37176535236211573042495520),(884,8486186877128538316823),(885,100061396852759),(886,846820506821127387566534443087),(887,8634112154473641828406),(890,15503999119),(891,118211527385238),(895,963883580156223566),(896,119860592590929),(898,8634004010904221769771),(899,1040450275608436886),(902,4665484102188652763256395961466894),(903,1053959970750283865),(904,977382834770772112),(913,1504246261309063238),(914,183623744045126),(915,120410080534685),(916,26599319789814406535397398),(917,1179697),(918,118211191816345),(921,3383583),(922,4501523500381562552346),(924,2066251526631850164238),(926,12282306713),(927,1288149352678932502),(928,1058459725644046478),(929,1589804757080735776),(931,18740416455553384058142734),(932,102816283074587),(933,549489737980166176),(934,549487538420039712),(936,119311240405144),(937,4021867640762111950892),(939,14497276047),(940,118761685909711),(942,1072093252290387489711737659424),(943,119311441690777),(944,3383599),(945,1441184319573041169),(947,911194594874894963669297659948),(948,4243233078742872473638),(949,4021867631414115401768),(950,114363102445735),(952,15975096566455256473614),(953,113813011087511),(954,127008761110703),(955,1058466873409683663),(958,114363102445719),(959,2213825479221526577166),(960,102816283861146),(961,116562259992721),(963,932341340871843994),(965,1441184870067208224),(966,3514721),(968,198094285300995605387404460046),(970,1040449725382910154),(971,120410416455834),(972,3481903),(973,468418345470124064),(974,3209985700644386029599),(976,9003001948272096305184),(977,1292580927314640918),(978,549472143847800858),(979,2547999),(981,14832853192),(982,3800425643785635618848),(983,932341891634380959),(985,986391133402873998),(986,8080619748727553458320),(988,932341340804694166),(990,11585104749882549444634),(992,553993337003434015),(993,202323964821552),(996,116560246309013),(997,14508844000472858901004302),(998,4501284794756294164494),(999,977394931881607310),(1000,3481969),(1001,14295900304),(1002,1058455326389821582),(1003,1053962723422486682),(1004,8486484158686758821927),(1005,118211393175694),(1007,102816753819802),(1009,20271984591208942454537556053905760266),(1010,234211372563578890),(1011,3947837444795876573202),(1012,2213825487468602064910),(1013,828762947891413043),(1014,1053944579131490446),(1015,202324166148144),(1016,102266259202091),(1017,1053962173465280654),(1019,990912328639144095),(1022,13208332681418425950255),(1025,1058466322848465038),(1028,1657381842778980369),(1029,96218408665131),(1030,1058448728581857422),(1032,120410617757896),(1033,12322888959833724805134),(1034,37176682814670511326625814),(1035,96218677321870),(1038,8486322015906839584791),(1039,481918149437308975),(1040,986391134678106271),(1041,1058466323049865370),(1042,972895730905194646),(1043,968389380955103382),(1044,14430126247),(1045,936862535503962271),(1047,118211594543254),(1048,14631256187),(1050,481917598943150109),(1051,193519952330769),(1053,129207314784410),(1054,1058466322915647686),(1055,118211594494102),(1057,8634058125027579388063),(1059,4243165518152533000218),(1061,986375740105891982),(1062,16926990841650492131688462),(1063,3984857041980340174880),(1065,391856603189739542),(1066,12765628834200219279389),(1067,10551803340134145040406),(1068,7933050324479871901896),(1069,1040449725517127830),(1071,284753715345052500817749450778),(1072,129207784661197),(1073,129207784562893),(1074,788217356233130129),(1075,986376289995956366),(1076,3246987288378746650656),(1077,87421510402081),(1078,824256598410469415),(1079,4501284807952044539926),(1081,113813011087441),(1083,202317387915311),(1085,1058470171474780360),(1086,67073900675097),(1087,6420115523071635849248),(1090,15571149026),(1091,127008761307311),(1092,1058466323049849032),(1093,100616052662417),(1094,118208238706833),(1095,968374537144442910),(1096,15704481843),(1097,1504258906229694538),(1098,1040450275608510671),(1100,12617969311018801094687),(1101,22750052362),(1102,4501487472134567878682),(1103,4501284794756294197270),(1104,183623744045070),(1105,31737512876698645807292456),(1106,990912328102273183),(1107,202317387915281),(1108,26296202859679909463449614),(1109,3763487111394866905098),(1112,1441235447803510839),(1114,193528609759264),(1115,1504253408134668358),(1116,15090940898555722252306),(1117,11437499272096421175318),(1118,414374600185864224),(1119,1378133375638200343),(1121,127008023134391),(1122,127008090284182),(1123,13355992207350704087117),(1124,127008761258150),(1125,127008761110687),(1126,121508585685146),(1128,118211593429015),(1132,549473243158151200),(1133,27716902971),(1135,534854176828936409132123234440),(1138,542264285352453642214298615830),(1139,12618090908207934595091),(1140,127008090284215),(1143,465561775549407417097021457150760446427167),(1144,4501528034770401509438),(1146,896305464628158190440145182747),(1148,986391685037899935),(1151,94905178115550791935975453),(1154,113811266068649),(1155,193520221151264),(1156,127007486197935),(1158,1062970472500002995),(1160,118761685827751),(1161,927808599353704480),(1164,113810125045910),(1165,1053956124741918895),(1166,14564376781),(1168,109412288162616966606446603),(1169,127008761307319),(1170,127558852665527),(1172,127007485706321),(1174,255041945181199821217651351566),(1176,4243233078743140909098),(1177,824246703410585742),(1180,963865987970179135),(1181,8375664079363223412878),(1182,1058472920723611790),(1183,118761685901495),(1184,224854087557147),(1185,8670992143371077992590),(1186,222657211785243),(1188,127005405601937),(1189,1058449279075868826),(1191,109413152407694),(1192,936862535235526815),(1193,193519952715808),(1194,8670987648019868377263),(1195,20065697802),(1196,1040428282691272873),(1198,96218006151318),(1199,96218006151321),(1201,120410953392282),(1202,11812593834),(1203,119861197004915),(1210,1040432681274695830),(1212,1294399),(1213,100617260753049),(1216,517946946456313882),(1220,10671562897),(1221,1053944579131490463),(1222,127008761258159),(1223,101717040857255),(1224,121510666354899),(1226,837765749569536142),(1227,129207784399021),(1229,842269349196808334),(1230,1425471),(1233,12416393279),(1234,100617260753046),(1235,968390482211307670),(1239,96768767614991),(1240,1053962173465026702),(1241,842273747176341672),(1242,91819959640206),(1243,1058470170803527855),(1244,1179681),(1245,96768768680081),(1248,88521356574736),(1249,990912328639144093),(1251,128655411290235),(1252,8634058125026035843231),(1253,1058466322915647630),(1255,10201276503),(1256,14362542169),(1257,113259361722383),(1258,120409073909919),(1260,1053962173465305230),(1261,10738720922),(1262,10604380193),(1263,7600878300365559554063),(1264,118209782366383),(1267,101167352111263),(1269,91277847448039477437923375),(1270,842273747646120104),(1278,127558852731046),(1279,12349530255),(1280,12685107368),(1281,120410617364555),(1282,968370137823649937),(1283,118209849516198),(1284,1058466322848006215),(1285,842274846889312426),(1286,102816485359770),(1287,8486430115490425069607),(1288,193520221224992),(1289,128655343706227),(1290,69518842685763405895426071),(1292,126447528566823),(1293,126456051392551),(1294,1058466323519627468),(1295,6125441223305713281891541409120274),(1296,127005875183673),(1297,175925887361056),(1298,846820508149126327687409426454),(1300,549496334513061936),(1302,27716960318),(1303,549473243426652192),(1304,102815075917981),(1305,6126025544605040431963892701560870),(1306,11806956639297510801440),(1307,788217906391629969),(1308,409871550515511325),(1310,1053956124741853350),(1311,113811735838895),(1312,100617059295386),(1313,213858971279387),(1316,27918286910),(1317,549472143847866394),(1318,302081248158232183759377268767),(1319,1751930493697449994),(1321,1823983689688825871),(1325,1040455771018879144),(1327,113810192195737),(1328,1058466322848464911),(1329,108202661326189092844003375),(1331,113811198918822),(1332,13825605713),(1333,12483256435),(1336,12215058489),(1337,118211392823450),(1340,67074236211232),(1341,1035911484024758359),(1343,224306613780509),(1344,101717107900569),(1345,10470162465),(1346,128658095661223),(1347,1842003587367272488),(1348,98967926169768),(1349,108203104088588605979025455),(1350,1053955574985613390),(1351,128655343083563),(1352,15704998011),(1354,15705260155),(1356,10604445729),(1358,549487538352930848),(1362,14630494237),(1363,1040450275608486038),(1365,9664077871),(1366,1504258906229694478),(1369,9003065071243036688555),(1370,73753109063622956552773786),(1371,8080642294766793973914),(1372,6973639401789924311054),(1373,96217939001497),(1374,8670987648569691291822),(1376,10604478497),(1377,113260301500449),(1378,120410617389210),(1379,126454441230369),(1380,4501401918585793134614),(1381,128652524994593),(1382,119857371365409),(1383,128653464518689),(1384,981870490875019297),(1385,128653061865505),(1388,193527871668256),(1390,1441185969646010415),(1391,1294369),(1392,11806735945873339318304),(1393,127008090284185),(1394,127558852731055),(1395,127008761372847),(1396,1053962169773678616),(1398,12322780866295170981919),(1399,86441110967250403264217105),(1400,911154699474243399875004071976),(1403,4538254858941859364895),(1404,235851418894368),(1407,4501487471584208085018),(1409,10588822942266880737311),(1410,1058466323519627465),(1411,824258249557745814),(1412,104576584920183399508426778),(1413,128648968003659),(1414,11585104777371481120794),(1415,103367400792108542871592982),(1421,127558852329543),(1423,193520220766225),(1424,96722736381154319212675104),(1430,36876037923889975262691350),(1432,37176645880637321602351118),(1433,3357573164031870754841),(1434,188572150399008),(1435,120410080764061),(1436,1058466322848489614),(1437,871610737501154448749478805518),(1439,1058448728514699406),(1441,14630740083),(1443,3209981194295912431641),(1444,14508844000472858901004305),(1446,9003074078441150505131),(1448,11141234737),(1450,400868200692203530),(1452,8486213898727913283599),(1453,1062978719843836079),(1457,986406529787338927),(1458,56523849661860342548135967),(1460,130870758228136502707355679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74453385f11699 0x1dfa1e1c011147a 0xa2c40a86c50dae 0xb2c170814b11be) (w 0x27740468457156a 0x2a44555808b045a 0x22c1df83c30dc6 0xc442bf833701ee)) (q (w 0x2341cc81c505ee 0x110c00280b5079e 0x117c232806d071a 0x4c40184b30762) (w 0xc5207bc6590016 0x3de03680f70fa6 0x146c11a84e90df9 0x1c7449884a90346))) (q (q (w 0x19f433086f10e3e 0x3dc3c182f70a6e 0x200c1e78399038a 0xec4232835b00da) (w 0x132432c800b0026 0x2d2207bc0130022 0xf340364217842e 0x3dc1f1830f061a)) (q (w 0x1e7401f80628787 0x1bc410a81610f96 0x1c742a087130262 0x20c404682ad0dc6) (w 0x4c008838f0786 0x18e07b83bd0cb2 0x11cc06e80d916a9 0x187420b845508ba)))) (q (q (q (w 0x23403183590c1e 0xf8c18783770daa 0x2c00983b106b6 0x7141e7871300da) (w 0x3dc38c80f70732 0x18c17a853080c7 0x1f64097821681ef 0x90a10bc6cd0d2a)) (q (w 0x2a403142438032 0x4543408216861f 0x56208ac6d50276 0x89c14d81a1132e) (w 0x71a10bc11508ae 0xb8c113829b0342 0x1b8c10b811509de 0xe3c00280f7011a))) (q (q (w 0xc441a783b10022 0xbd4211800b071a 0x107c32c830f0eb2 0x13bc533400580c6) (w 0x4dc1238242822b 0x3dc08a856109b2 0x108c00583b10022 0x196400282ad00c6)) (q (w 0x1a0445d86c4800b 0x23415686fd14e2 0x1b8c538810081ef 0x7142cf85c701ee) (w 0xc3c5a187190732 0x2a62002c0050cb2 0x1603180050152 0x108c002800b1005))))) (q (q (q (q (w 0x108c3b9400580c6 0x151434e40f780c6 0x4bc32b41158a6e 0x1b5c3e6412f8d2e) (w 0x4bc05481150276 0x45629b808d0dc6 0x2c7a097c80b09cd 0x1a64072856914fe)) (q (w 0x146c11b8235025e 0x19f43308a2d0c4a 0x39629b8a490c92 0x1c7c097c4a90e39) (w 0x227c01180e5038f 0x234054813b0f9a 0x71429b82db0b66 0x2c08a86f10732))) (q (q (w 0x110c1e78399038a 0xdac188833706b6 0x3dc00885b307b6 0x80432c800505b6) (w 0x1e0c3be40e580c6 0x18c1ed842301ca 0x68c27486c681cb 0x192428d84e7046a)) (q (w 0x19f452485c90cc2 0x39436286d10d9e 0xd6c23280110b66 0x80429b82db01ee) (w 0x19641e78399038a 0x1fca008c00500c6 0x18c00884230016 0xecc59a4005800a)))) (q (q (q (w 0x1c4c4e8806d082e 0x12008c3cf011a 0x140508011015e 0x1600280a106aa) (w 0x4621084370afd 0xfb403f889b07b1 0x8c18d8b2d0cb6 0x2362031c7cd113e)) (q (w 0x14553406d84de 0x232418840e5912a 0x4560b9838e81ef 0x204209dc2d91579) (w 0x101416342179672 0x101a121c2d901ca 0x8041b88811160a 0xb1e02c8386848f))) (q (q (w 0x432187c2d111fd 0x236219bc04101ba 0x168a096c21f025a 0xd404685df16a2) (w 0x254c30f87290c5e 0x21621a7c3bb02ee 0x12c08f436b85e6 0x29aa1c7c0af06ef)) (q (w 0xef601a8b430f66 0x283a1e1c46509d1 0x11436a43cd96b2 0x2d0c1b883d98e12) (w 0x20a21edc3bd0a6e 0x6fc01781750786 0x14dc5a183db0dc6 0xf721e1ca6b006a)))))) (q (q (q (q (q (w 0xf6e01789b702f2 0x1b8c1de87db07b1 0xd453583c307b6 0x11438443bd8a6e) (w 0xab41ec86e28787 0x2bc01a80131006 0xef65a18537077a 0xf6629b84411685)) (q (w 0x5621dec3bd14d5 0x6fc59f899b04ba 0xf8e02b838687b7 0x8f21f7c3ef082d) (w 0x15e413b849b0046 0x10161d385c70bf6 0x101e09f8743163d 0xc4c19785a90e25))) (q (q (w 0xd4e1a98a94883f 0x108618885210e0d 0x108418583350801 0xd4e1a982d907ca) (w 0xca619a83290801 0x1d2c3a684750e01 0x130c171842a8803 0x14d2210c8c5066a)) (q (w 0x244c1dd890707e6 0x40412986f1051e 0x29e41ac878d0aae 0x10c2ac44238e12) (w 0x1106046866c886f 0x167c46c81f10809 0x101604f82ed0f9a 0x10c401180d91155)))) (q (q (q (w 0x11fc3e6889f0cb6 0x11561ea85390886 0x267222fc2e90df9 0x2ee4bc80ad0176) (w 0x2239c0ad12f1 0x19fc1d18515004a 0xba41af84a904f6 0x71418d82eb0aa6)) (q (w 0x158c387400187aa 0xba605d89a312f2 0x17fc32586610001 0xd7c584861b0c32) (w 0x217a000c1c50aa6 0x1b0417483a38266 0x39c06680010d62 0x3b425c83dd12aa))) (q (q (w 0x7141cc845f12f2 0x1b02000c0bb1346 0x117422c835f08ea 0x458786090c2e) (w 0x39c066855307aa 0x3b425c83dd12aa 0x7141cc845f12f2 0xdec27f838a8003)) (q (w 0x16640168361116e 0x58c2d3855d0612 0x20c0428081068a 0x2f426084bd031a) (w 0x17fc31e864b017e 0x1844306860b0b0a 0xbb41758553144a 0x12a40e2831b0972))))) (q (q (q (q (w 0x2ec4d183e6805b 0x20622f897901da 0x18941b086390301 0xbac0e284a510d2) (w 0x20e38b84a905da 0x24404183bb0389 0x2b4438b8081005a 0x255400086bd0d5a)) (q (w 0x268c145839907ba 0x117c07380ed0176 0x71418d84b912f2 0x412289a48003) (w 0x24e2000c45f08e6 0x2ec4d189790ac6 0x6000899c805b 0x1b7c35b802d0745))) (q (q (w 0x2ec4d182ed0d46 0x117c07380ed019a 0x4cc2aa402d92f2 0x1abc38a86bf06be) (w 0x15405c857d0e36 0x2ec4d181c5015a 0x117c07380ed019a 0x15f453d408192f2)) (q (w 0xb405680550102 0x2ec4d1845f12f2 0x5ec370402d8002 0x91405683df134a) (w 0x117c1768001005a 0x25e42b1871312f2 0x29044bc40018176 0xb12000c99d0002)))) (q (q (q (w 0x4378402d85be 0x2061ac800185d6 0xe4a041c0010b3d 0x16541dc8337149e) (w 0x41ac874d0e96 0xe4c19d8380810b 0xf6a048c001093a 0x15e42fd8035019a)) (q (w 0x9cc3d3810a8173 0xecc25140bb8002 0xd1c09c883c817b 0x4ce000874a817f) (w 0x7e209cc001108d 0x40fb41638002 0x63600081f48303 0xc120e2c00103f5))) (q (q (w 0x418141f58002 0x42e000810a83ef 0x432087c001021d 0x4139410d8002) (w 0x7ee000827483f3 0x9c2139c0010601 0x413b42718002 0x9de00087cc84eb)) (q (w 0x21ba174c0010c45 0x439442eb8002 0xc060008a2c85db 0x2922181c0010cf9) (w 0x42ab43058002 0xd66000889e868b 0x1da21bdc0010e99 0x4478438b8002))))))) (q (q (q (q (q (q (w 0xee600085728747 0x28ca1f3c001091d 0x43c844598002 0x117e0008a1e88bb) (w 0x24c2239c0010ced 0x42d5447f8002 0x11460008450891f 0x2a7224dc0010ae1)) (q (w 0x4570449d8002 0x130e00086b4897b 0x2bba264c0010bc5 0x451a44ff8002) (w 0x44600081108a2b 0x1f8a29ac00111b1 0x403a45458002 0x154e0008b2c80eb))) (q (q (w 0xf4a2aac0011499 0x459043d38002 0x158e000862c8aaf 0x2b222b8c00111c9) (w 0x414c45738002 0x146600085188533 0x244a2bec0010c3d 0x41d645858002)) (q (w 0x167e000887e875b 0x213a2d1c001145d 0x411945a78002 0xbc600082f08467) (w 0x892108c0010421 0x408042258002 0x16a600088b08203 0x7622d5c0011451)))) (q (q (q (w 0x428941d98002 0x9f6000827c8a27 0xa52153c001054d 0x41b242958002) (w 0x496000812486cb 0xcfa044c0010111 0x41c0433f8002 0x16ce0008adc8703)) (q (w 0x7f20e4c0010391 0x432d41fd8002 0x157e000855e8b93 0x59213fc00104fd) (w 0x403141658002 0x1b6000806c80c7 0x4b219bc001066d 0x43a3412d8002))) (q (q (w 0xd3e000834e8bc7 0x1002203c001080d 0x421144018002 0x600084548847) (w 0x1156371820d0411 0x4aa2f8c7490b45 0xa940c0412b8866 0x3443d242a583ee)) (q (w 0x185e39584728c13 0x186604f87a30bf5 0x152230dcb1f0d19 0x2fc2bc83b30e66) (w 0x152611b8274817f 0x187e30c83cf1021 0x6ca311c20108d1 0x14f413d84e1039a))))) (q (q (q (q (w 0xf40c041b386be 0xb2c2d142138426 0x14f645b85ea89c3 0x18b604e84111172) (w 0x9cc159828b0fd5 0x196605983868caf 0xaca1b0c3611241 0xd62159c2b10052)) (q (w 0x1c4a32dca4b04da 0xb6422746658cda 0x19ce09886c6889f 0x15d445d82fb0561) (w 0x8d418180830ade 0xa9e1dd82a68ceb 0x9fa33bc08d04e9 0x140c50e427f86ca))) (q (q (w 0xa2c29a436581ca 0x94c1a186448cfb 0x18940fb81f512a6 0xd344ba46458bb2) (w 0x11cc2c580fa869b 0x10fc09983b90cd6 0x17c408640d381a6 0x1654036867104de)) (q (w 0x1d4c28540fb8102 0x10fe10e821909a2 0xcec268c5590725 0xcdc06c844d0e46) (w 0x49609286e281b3 0xb4a226c7710105 0x1b8a12dc26704b6 0x15742f742d38db2)))) (q (q (q (w 0x19b400880e48abb 0x12e02589b88023 0x4722c5c13f0d2d 0x12e05781210096) (w 0x2b7a2f8c7ed0dc5 0x654544404b8096 0xc42104c2090416 0xbd4212466b907e)) (q (w 0x19fe00284248ce3 0x2232029c0530dc5 0xa440fd41438286 0xa94011815e8d0f) (w 0x16ec18085d9091e 0x85422642a58106 0x10a435d842a889b 0x2b4c4c48aca8d13))) (q (q (w 0x1408e468b959e 0x2a4417468d80b6 0x1a5604683528d27 0xf4a34bc5c703f1) (w 0x63234cc0290056 0x22e20bfc18302fe 0x1b8a0c1c09b0822 0x266c371418d8372)) (q (w 0x1a6e59f86e28373 0x1e2a351c2cf0991 0x55437146ad859e 0x1a5e34b861082ab) (w 0x1b8a05cc0b90dc5 0xf6c37144c38986 0x8c1c183ee87b7 0x9dc099860f0672)))))) (q (q (q (q (q (w 0x144c040857306b2 0x155c37143839686 0x16542ec807487df 0xce42a840758b06) (w 0x4cc1bd860f0922 0xd8c2ac45138102 0x2c241b3810c86c7 0x20430e859508a2)) (q (w 0x5b617c816c86cf 0x23ba245c48b14b5 0x241c1dd831b116e 0x114434185ea8aa3) (w 0xf42289c5130002 0x241c18d85c9116e 0x180418086250e12 0xd6401184310102))) (q (q (w 0x14f448343d184ee 0x1c241dd84110306 0x1804180862507a2 0x17a412b41838102) (w 0x1c7c1af889284af 0xd8a1e8c7190e12 0xf5434783930136 0x1c6439f86d50e3e)) (q (w 0xd8e38984310dfa 0x1284289850d05e1 0x2d0c040861d0dca 0xe4c04f80008727) (w 0x8244ba40018e26 0xf562ef81f48727 0x1c7c250c3bb0ac5 0x143638487190e3a)))) (q (q (q (w 0xeec319831b0659 0xcb638487190e3a 0xd6229ec3d30e3d 0x13fc34e4557813e) (w 0x2042ca86d50e12 0x1c241d283a089ff 0xdec30084110daa 0x1c22208c08109fe)) (q (w 0x592031c71d00c6 0x2c0c2bc41658b4a 0x5dc1a6839289ff 0x4340468035069b) (w 0xe4e040859506b2 0x214048ca4f0121 0x165419b86f10e3e 0xca438940858102))) (q (q (w 0xd42204337813e 0xe4a220c68105e2 0x49606f812501be 0x2d0c37e87190e12) (w 0x15ce52785648ac7 0xb3c1668025043a 0xadc2aa82f10d02 0x37c37882351496)) (q (w 0x1bf43848b430b07 0x8742a245638ac6 0x158c38c45a58082 0x19b428987128ac7) (w 0x1b8c0468035007e 0x18ce01a857c8a27 0x10b434e87cf078a 0x1a041c985128cdb))))) (q (q (q (q (w 0x37c1cc84b905e2 0x1c6437e85631686 0x422086fc8a27 0x144c2b183990972) (w 0x18ca000c1310e32 0x11060728011085a 0x144e1dd86450a21 0x4922b1c2d90ee9)) (q (w 0x1c6438486fd1062 0x1bc419b8084824b 0xc043128681120e 0x409286fd0a82) (w 0x19ea042c7190e12 0x49601a808d069a 0x1564228864f0a01 0x94c10a82af0992))) (q (q (w 0x16ec53c82cf0202 0x26c18086550106 0x1a0401f83290e26 0x37c2b186e305e2) (w 0x8413484b90dfa 0xb3c1668166866f 0xd4410a848f02fe 0x16ec371867b0a2a)) (q (w 0x12e404183930bbe 0xcdc37e80df04d2 0x1c6404280210002 0x23404f86648003) (w 0x1bc41788681006a 0x1c6437e8001010a 0x2161c882548003 0x144a000c1310001)))) (q (q (q (w 0xb3c46d81678caa 0x344586417f8972 0xfcc1c487530bce 0x144448389530686) (w 0x17742e587d10f1a 0x14542d385d90bb6 0x14ec26c844302fe 0x252434e417f8776)) (q (w 0x83410a821f0dc6 0x5fe37e800102fe 0x5b433482cd0b45 0x86410e85750cbe) (w 0x15540418259042a 0x14ec08386f1046a 0x1bf426c84b902fe 0x180c450417f8e12))) (q (q (w 0x8540ec877106b6 0x1b8c12ac0450776 0xcde0bf82d90ac6 0x9dc1a6c2190b49) (w 0x263420443918aaa 0x1ab40b34393819a 0xa3440a44518bb2 0x19042cc82cd045e)) (q (w 0x114421f8219043a 0x164c399842f0fa2 0xe4c2fd82ed07ce 0x218412a86e30722) (w 0x136425c86f10776 0x984389885305b2 0x1c4c375800105b2 0xb64000833704c2)))))))) (q (q (q (q (q (q (q (w 0x5fe38486fd02fe 0x1b8c226803508d9 0x5fc1b88a6b1212 0x221c55e422f8002) (w 0x40bf822f05b2 0xecc066844082ff 0xcbc3ca8439072a 0x113a117c37101ca)) (q (w 0x4c40bf425585ee 0x1b0c11a830e82ff 0xad2187c6fd0de2 0x172c1318857024a) (w 0xb4428a85d90e66 0x602092c6fd01a2 0x11410a84510ec2 0x1b8c38486fd0cf6))) (q (q (w 0xb6c25c848b04c7 0x2b9c38942b582fe 0x1bc41318391013e 0xb6c25c87090dfa) (w 0x2b9c37143378a6e 0x5fc15a83368727 0xb6c49182b58262 0xc7c20d433782fe)) (q (w 0x15c42f983cf0862 0x17ec0668941158a 0x1654378830f013e 0x20c2ba80810c1e) (w 0x1c4c19b86fd0a6e 0xb6c00084b90326 0x4c415a839902fe 0xcde10088c2856b)))) (q (q (q (w 0x11ac28a835b11e9 0x189406685df0c8e 0xd3e4a9834f0c5e 0xee432488c70bcd) (w 0xd3c218842f04b2 0x120425383370e26 0x4941dd86c30eea 0x110c25c870904c6)) (q (w 0x41c56f82b50002 0x5fc38f8a910dfa 0x804059885a824b 0x250411c84e684c7) (w 0x1dc429f864d01b6 0x29c4e880868473 0xccc33c80170766 0x8e2043c9250996))) (q (q (w 0x21c01a829d09f6 0x2a1449284cb033e 0x246c371867b042a 0xe641318923094e) (w 0xad40008443024a 0x2a4437e810715be 0x612043c17f0e3e 0x176406882d10cb6)) (q (w 0x149438941258602 0xe44216808d013e 0xad400087090b0a 0x2a4437e810715be) (w 0x61604386f102fe 0xd6423780cd0c45 0x49437842398266 0xbb4294892884c7))))) (q (q (q (q (w 0x3942168ac5019a 0xa76100885b011a 0x1814218831f0831 0x35c4a085710be6) (w 0x1c4c04f85fb019a 0x20414e85950c1e 0x6141cc82630d86 0x1bf454880870de2)) (q (w 0x110c25c810715be 0x600082b502fe 0x21e1ac80cd0ae1 0x15a20c2c94106b1) (w 0x8e20c2c1850132 0x804216842b011a 0x113211cc0e5065e 0x1342131c709008a))) (q (q (w 0xbc4248803f0672 0xdec09980810c1e 0xad61688608853b 0x334068848908d5) (w 0x1b8c0468522863f 0x41c131873f0de2 0xcde5a180810b2a 0x2d0c38c85830e11)) (q (w 0xd3e19b82690673 0x6d21b3c09b06cd 0x15642d7808906a2 0x26401282cf0ace) (w 0x196437887351302 0xbc401a83670e26 0x41c38c873f01be 0x165418085d90106)))) (q (q (q (w 0xd3c1cc8b430102 0x432044c6fd09b2 0x15945278a430082 0x86410e85a3059a) (w 0x1bc42aa839102da 0x154437187130bee 0x1bf438e870904c6 0x18042ca83010c4a)) (q (w 0x20c2ba80810c1e 0x19451f41b594d6 0xe5c240881107fe 0x1bc41658b391396) (w 0x1e9401a869d0d86 0x43431582b50e6a 0x13dc18f84f90346 0x6d455e837109e2))) (q (q (w 0xc0404086550b2a 0x13641ee8a6b0dfa 0x87c20340658886 0x40328088836b) (w 0x226134833680cb 0x22604483390df9 0x26c37e829d0e31 0x1b8c38983630706)) (q (w 0x18742ca891b050a 0x19408385370102 0x86c2a2429d8112 0x1cd40d481b10092) (w 0x37c1788099083a 0x1c6438f873f0de2 0x165418085d9020e 0xa7437e85370102)))))) (q (q (q (q (q (w 0x22603280890732 0x1c4a0d4c5f70dc5 0x98c37185f70306 0x19429b871d0b0a) (w 0x61431041838002 0x4941b088c708f6 0x1bc4254890707e6 0x1c7438f87090b0a)) (q (w 0x1bf429b83010c4a 0x14dc12c86490306 0x110c0008065020e 0xe141bf41838112) (w 0xf4c271803f059a 0x11342548a790202 0x18ec38e871f0cf6 0x1bf437185370606))) (q (q (w 0x14dc12c86491236 0xe642218001020e 0xd41c38712830b 0xd6408685fb011a) (w 0x146c1e78469019a 0xc3c25482350902 0x165438e871f0de2 0x15d418186610102)) (q (w 0x61437e85370106 0x22400080650306 0x22648d86e280cb 0x3661dd80d9120d) (w 0x37e37e80df0e31 0x85416682cf0549 0x60e371867b14f2 0x17ac024821f0781)))) (q (q (q (w 0x246c37888990af2 0xdc44a0818303de 0x35c06d88930e12 0x18042ca830106b6) (w 0xf3c38980810c1e 0x1b0c2408ac50c46 0x344066871d063e 0x403280df0dfa)) (q (w 0x9ca06bc8310093 0x29c2ef82870516 0x1eb444989cf0c06 0xf3c371871302ea) (w 0x12045628af70c46 0xc7c361870906b6 0xaa406880cd0e3a 0x12403280010042))) (q (q (w 0x224a053c6fd01ae 0xc6c20d860d0bfe 0x1bc41b8809f0e12 0x1c4c1ad871d1522) (w 0x2b142358623079e 0x34405386c30902 0x33402480d70dfa 0x15f2024c0650002)) (q (w 0x29e01a8757085a 0x278414382030411 0x1b8c068c0b302ea 0x1c241dd80a704c6) (w 0xcc4298866c814f 0x29c062893f05ea 0x16141ae85ea81af 0xc6c02084870ad2))))) (q (q (q (q (w 0x56206dc7190e12 0x25ec39e89950406 0x12bc1c240df82ea 0xb3c31a815f08be) (w 0x40401f8a53059a 0x37c371821514f2 0x16ec181863b09b2 0xada0afc0350106)) (q (w 0x246c22d87f1045a 0x1c740af84b30e3e 0x1acc04d871905e2 0x36c3898359012a) (w 0xd6417886010136 0x1c7406b87130102 0xd342aa40d78e32 0xadc136812c81b7))) (q (q (w 0xdb43a081a30d3a 0x23434483230622 0x60e1638708825b 0x60c371867b0b79) (w 0xfa406d8709025a 0xd436186b30e26 0x2ccc2dd808d013e 0x20c1ac82f1024a)) (q (w 0x1c7438c80d70de2 0x1bf402480650002 0x36e1018b0681af 0x35a096c2c70dc5) (w 0x16fc11d40d79062 0x1c7c5298aff113a 0x80406280a68307 0x1acc06f86e2814f)))) (q (q (q (w 0x1654086803504c6 0x1c4c1ac80950102 0x57c4e74095814e 0xc4c1e784150e3a) (w 0xdc459c88031022 0x1c4c01a80810c1e 0x9a40c18088818b 0x1c4c04d8095018a)) (q (w 0xd642ca810d014e 0x19400086fd0102 0x12ca044c0d70092 0x98424f866b06de) (w 0x1acc24083e90402 0x27c04986c30e26 0x1bf404686f1024a 0x2241ac806501ae))) (q (q (w 0x342044c0490002 0x2bdc38440958a52 0x25601080950dc6 0x164c2ff8aad0e39) (w 0x1c2404a8713021a 0xba4359409b8042 0x1b8c38e80df0636 0x26c3848035008a)) (q (w 0x1bf401080950e26 0x19404480490002 0x1624361409581ae 0x29e10082a68137) (w 0x3164a9842d081d 0x20fc35988890ebd 0x42c04680930a4a 0x804062862f074e))))))) (q (q (q (q (q (q (w 0x37e31280c481a3 0x10ac40880151285 0x1ccc085808d107e 0xd402286e301be) (w 0x29e1008261014e 0x2b6442983bb06f9 0xc6c30c849907da 0x110c000871d0de2)) (q (w 0x17fc1cc809501ae 0x42c39986250b26 0x29c38986eb0092 0x19406b80950092) (w 0x120404d40a789b2 0x2824088409b88de 0xf3c59886e300b2 0xd450440df8eee))) (q (q (w 0x1ddc1e780df0836 0x17ec2c8860b0136 0x1c241238713013e 0x12405386fd0de2) (w 0x19406b80950112 0x1b8a024c0891522 0x28fc371404d809a 0x22602c865880cb)) (q (w 0x2563af88250621 0x26e38e8b0f0e31 0x7d2024c1310091 0x27f2053c28f043a) (w 0xaec1bd40d782f6 0x148206fc41f04ee 0x174c3454111923a 0x57e4a783b0824b)))) (q (q (q (w 0x9d20c1c46f15f1 0xc0c2b78277135e 0xf3c23780be830b 0x2642ae831c817f) (w 0x8c43f341b1813e 0xc0c2b78275046e 0x8c43f3827e8437 0xd0413a84cf046e)) (q (w 0x1bec37286f902c2 0x876181863b0ade 0x58413a823d03f5 0xac450423b8046) (w 0x252015c041021a 0xc44191875f0cfe 0x25643183e50083 0x171c085823b021d))) (q (q (w 0x16c10b410b874e 0x1fb2087c3710d1a 0xdf210bc05b136a 0x10bc1dd89070636) (w 0x8f606287130862 0x180426c8a39154a 0x1e3448383bb0dfa 0x62441542598102)) (q (w 0x1b8a0c4c37100b6 0xc1c38e426d9056 0x9ce38989d10e12 0x146c1e78a0307a5) (w 0x1aa213fc3030cc2 0x46a14ec4830dda 0x6ec37142a5806a 0x6fe0df86e28377))))) (q (q (q (q (w 0x1b8a0bac1750dc5 0x5e4371405980b2 0x5ae0b586e282f3 0x1b8a02ac0550dc5) (w 0x7bc0e14205840a 0x82e10586e28387 0x1b8a0bbc1770dc5 0x16c371405180a2)) (q (w 0x7fe0ff86e280b7 0x1b8a111c2230dc5 0x7bc11342218442 0x8a611486e2844f) (w 0x1b8a154c8170dc5 0x173c37142b59276 0xaee42186e2856f 0x1b8a163c9590dc5))) (q (q (w 0x259437142e992be 0xbd64aa86e285e3 0x1b8a187c97b0dc5 0x2784371402f805e) (w 0xc7e3dc86e2863b 0x17219bc9e70dc5 0x744371405d83de 0xce64a886e283a3)) (q (w 0x1b8a1a6ca0b0dc5 0x299c371434f8eea 0xd9e0f78abc86c7 0x1b8a1b7c4b10dc5) (w 0x2b94371437d9292 0xe1651b86e28707 0x1b8a1c8c94b0dc5 0x1ebc37140fd81fa)))) (q (q (q (w 0xec63c386e2872b 0x1b8a1f3cb5b0dc5 0x44c37143e9940a 0xfb640686e28227) (w 0x1b8a1ffcb630dc5 0x2aec371440790ca 0x106648286e2882b 0x1b8a20fc1ef0b3d)) (q (w 0x1f54371442b9376 0x5a60b486e2887f 0x1b8a220c9c90dc5 0x262c37141e983d2) (w 0x7560ea86e2889f 0x1b8a236c5610dc5 0xa0437142ad855a 0x38e07186e28503))) (q (q (w 0x1b8a01dc03b0dc5 0x1c37140ef81de 0x11ee2af86e2800f 0x1b8a241c8870dc5) (w 0x3cc37144878b02 0x82610486e281e7 0x1b8a244c95d0dc5 0x43c371448b8c4e)) (q (w 0x4ee0f7813a821f 0x1b8a0c2c1850dc5 0x57c37141ef842e 0x22604486e282bf) (w 0x1c4a0c4c1890dc5 0x2844e742178096 0xd408e808d0aa6 0x124610b81211026)))))) (q (q (q (q (q (w 0x1b5224cc12113b5 0x54236449f8092 0x9b4114810f00ce 0x218c1b883670312) (w 0x56c22a418987ba 0x20c2e385d10a6a 0x9b60a08a5e8453 0x115602d82290b9a)) (q (w 0x13cc02384f90c55 0x84401281a30af6 0xd440b085b701f2 0x17641cc8455042a) (w 0x20c2dd88db0caa 0x1154136835488ab 0x1c6438e80d50d86 0x1240c48b430dfa))) (q (q (w 0x1a720c4c3dd093e 0x14d4114821f00a2 0xb3c26687528453 0x5b423985ab0a1e) (w 0x16141dc83f30452 0x1c7426c82690846 0x236c32a87090776 0x22e222ac0830aea)) (q (w 0x26c1ae85eb013a 0xd6c3938719065a 0x85c01888930636 0x1894300860f08aa) (w 0x29ac46d83bb0102 0x62437e87090e3a 0xba4353409b893e 0x74408e41898242)))) (q (q (q (w 0xcac106821f1382 0xc042ec805b0a6a 0x1c640a2810e865b 0x1b0c16880d50c2e) (w 0x43e19685cd04da 0x4dc0e982e70a9d 0xbdc2c38783072e 0x1eac40881bb002a)) (q (w 0x272c401872702be 0x16c41883711672 0x4f44c486b28377 0x6ec08789b903a7) (w 0x43e37e849f0136 0x1944280862b008d 0x6ac108859b0af6 0x19541e085bb059e))) (q (q (w 0x16dc247828f051a 0x404180808314f2 0x298417241ab842a 0x1b0c26082d10626) (w 0xd9c31f8727094e 0x6ac418875d06e2 0x6ae10a83990092 0x48409e8a5f0d65)) (q (w 0x1c740878a1b0356 0x43e24f82690dfa 0xf520d5c2d10d85 0x314414862f16a2) (w 0x180424840c58402 0x2841aa41bb8102 0x2844e842e5823a 0x27040288143023a))))) (q (q (q (q (w 0x1d4a173c6c30d3a 0x185c26681d783ae 0x17c10f8809114e 0x195412c83f305ce) (w 0x136418085850772 0x17d202fc7090776 0x6d42ec84790bfa 0x2624361869d0656)) (q (w 0xc1c21784311096 0x31438982730636 0x1c241dd84d900aa 0x1c7402f85411062) (w 0x1bf424f809b021e 0x1e3411e84a4818b 0x1d8c2ec85dd0bfa 0x212c34e86c3043e))) (q (q (w 0x3142e680551312 0x136402f88310a82 0x1c7437e849f0136 0x17e08787090776) (w 0x144359884b1061 0x26e4018813d0376 0x1c2438e83bb00be 0x45a02fc10f093e)) (q (w 0x8f44a940c581d2 0x15043ae86030c5e 0x136413484231062 0x85438e87090dfa) (w 0x8cc2cb8a62822f 0x20c18185c70c76 0x6ec06288308377 0x4f449686b30086)))) (q (q (q (w 0x48410b89b90062 0x286c1dd8215022e 0x17c37e87090e3a 0x127c26c8269021e) (w 0x109c02040438136 0x7ec46887fc80bf 0x26e0b085c10c72 0x255a062c16d08a1)) (q (w 0x940e581b700f2 0x3e42e8827103f6 0x19a2012c1610b6e 0xb3c2e882cd02ba) (w 0x16cc01286f9046a 0x8cc2ac4025842a 0x694334856502c2 0xa3c14682b30562))) (q (q (w 0x8d410b802505f6 0x43e1e78466804b 0x21aa08bc0cd08f5 0xd405f416d811a) (w 0xdc41a3882308d6 0x6de2fd80cd017f 0x10a0ddc3310e59 0x5fc36a425985a6)) (q (w 0x50417442738086 0xba60a0848a85cf 0x136438480c50451 0x15d446d86d50972) (w 0x96437e853b0106 0x592062c04302fe 0x174416782cd02fa 0x20c2e385a30a6a))))))))) (q (q (q (q (q (q (q (q (w 0xe120b2c53b046a 0x4844dc8051022e 0x9cc0c4853b00a3 0xb3c20140c5818a) (w 0x29e4181828f051a 0x10c25c84d90202 0x1bf429d8235018a 0xbf40f982fe822f)) (q (w 0x21ac0668a4b0e6a 0x171c046809d0ba2 0x8d410b808305d6 0xf5c28d417d8a76) (w 0x15942d084ab0ace 0xac415981a502a2 0xa3c14685750cc2 0x5f4041830305f6))) (q (q (w 0x85c37e8a6b046a 0x12e426c86d5022e 0x316062804302fe 0x10c08bc2d902a9) (w 0xaac36d417d818a 0x69610a86dd0546 0x954430815b01ed 0x9a429a8831034a)) (q (w 0x31416c82150dfa 0xaba07bc17d0086 0x19541e082cf0ed6 0x69610a830114f2) (w 0x844119843702c5 0x23243b085c102b6 0x2184384831108a2 0x694418813b04aa)))) (q (q (q (w 0x85407b828f051a 0x1c4c25c84d90dfa 0x3140be82d90652 0x221207bc2690086) (w 0x32209dc2d9033e 0x9944c7417d8142 0x69613480a10192 0x1acc0d2819d02f9)) (q (w 0x4ec09082d9027a 0x12c088817f0daa 0x10e062804301ee 0xaba062c1890ce5) (w 0x56c58d40f789f2 0x3a40d58980827b 0x23418f80e9819a 0x171c2f8815b04ea))) (q (q (w 0x8d40218a130106 0x4c18f417d80b6 0x68c3f98735019a 0x284c02d817d0882) (w 0x3a4234417d8086 0xc0c330851b079e 0x11bc56c40e9846a 0x1c7c38e84a901d2)) (q (w 0x1bf40be83010c4a 0x3a60218a13093e 0x1ec10c82cd0fc9 0x171c45d85350b46) (w 0xc042ec80a70106 0x10d418b838082ff 0xd840bf82910e32 0x189438489530776))))) (q (q (q (q (w 0x145c28d83f10602 0x231c11a83030cc2 0x1c7425483050c92 0xc043128ad90a1a) (w 0x284c0be80e90e3e 0x3a637e849f0086 0x5f6090805505c9 0x2602074c49f01d2)) (q (w 0x284c041857503da 0xfaa0bfc2350086 0x72c3f3859d046e 0x133c511828d0a0e) (w 0xd0437d810102c2 0x176413486f90d3e 0x18ec04185bb0602 0x10c50983030cc2))) (q (q (w 0x10c38f418981d2 0x27ac17c85d0834b 0x6ae11a881f02c2 0x16ec0c481a50e3a) (w 0x10c50980830b8e 0x9441d1418981d2 0x141c20987e70a36 0x5843fe84cf013a)) (q (w 0x1a7c1a086fb043a 0x20c2dd82690df2 0x284c18186610c76 0x920d2c0e90086) (w 0x171c2dd83010bb2 0xc0c33080830aea 0x69407480431426 0x2072012c189042e)))) (q (q (q (w 0x6ac33a80cd02da 0x69401281ad083a 0x16ec1348189042e 0x10c50980830b8e) (w 0xb9c361402581d2 0x5fc2e686d505a2 0x1bf425c81650002 0x14456f80e9804a)) (q (w 0x3a40218a13018a 0x9400086d480a3 0xd40a0811a8003 0x8542e984bd0d86) (w 0x20c2dd83010bb2 0x3341348a7905a2 0x284c028871f083a 0x637e80010086))) (q (q (w 0xb3c04e815d0fc9 0x8c33a8507059a 0x4940d6841d103e 0x20c11a85bb0d16) (w 0x85410b80431426 0x600080510dfa 0x392011c0af06a5 0x87c43e402583ca)) (q (w 0x50c18b869d086a 0xed423886c30702 0x1c241d680d50776 0xadc38e85850e32) (w 0xc04312871304c2 0x9a425986d50e3e 0x10c00086fd0092 0x270410f84bc80a3)))))) (q (q (q (q (q (w 0x16a204ec0f504da 0x1b0c1688617028a 0x176413481ef013a 0x12402186d50602) (w 0x43c2e4409d8dfa 0x224c237862d06b6 0xf4456c83bb0636 0x27438e85850e12)) (q (w 0x1804180862500a2 0x14aa028c0430102 0x16ec38f809d842a 0x14602880430106) (w 0x7bc01888670a19 0x4840218adf00aa 0x272062c051042e 0x1a2c06280830b76))) (q (q (w 0x10c548804300a2 0x50c39584bc80a3 0xfa42d4409d85d2 0x27436182d10c2e) (w 0x27618085d904d2 0xb4c2c282e713a1 0x8341be8616818b 0x314361883505a2)) (q (w 0x1bf4021871f013a 0xdfa04ec49f00a2 0x2bfc29e869901c2 0x54431b826b095a) (w 0x15ac2288507055e 0x29c547828d059e 0x8540808a790e3e 0x20c2ec86550b76)))) (q (q (q (w 0x4021809d0602 0x27602884b90dfa 0x2b7c02a81790be1 0x316021809d00a2) (w 0x1c9c023827b0e31 0x12b4273835b004e 0x15ac2b286370af6 0x124a013c2cd059e)) (q (w 0x57401385b304d6 0x854283813f0ba6 0x3140d68adf0062 0x17642dd85750c92) (w 0x1bf41808083060a 0x402884b90092 0x2a44021809d0d16 0x83c07c40018086))) (q (q (w 0x43784027834e 0x1940f483628063 0x127c37880ad02ea 0xb6c24140438002) (w 0x541688656808f 0x1c9c40186c30dfa 0x176448c80cd06e2 0x2b404185750602)) (q (w 0x1260188021093e 0x27441bd83c51381 0x12407880f50282 0x2b41f18919023a) (w 0x15c0188021093e 0x126018801b093e 0x8b4080886d0a0d 0x16ec37e81ad15fe))))) (q (q (q (q (w 0x334056871f0106 0x10c24f80ad1232 0x6c01880210092 0xb34351401b8062) (w 0x20c53c81010b76 0x2bc1c34043842a 0x4f41d0404980ae 0x6c384405182c6)) (q (w 0x18ac0eb847280cb 0x28c203869d043e 0x12744e8842f0862 0x189432a8ad900ca) (w 0x6a4389801b0602 0x29ac26c849f0062 0x2740ba844e813b 0x161204ec49f0062))) (q (q (w 0xa1c00a8429085a 0x6c05881010516 0x27424f8031018b 0x1c1437940d594d6) (w 0x23c1d540e18036 0x10cc167829281d3 0x16ac0c582530dfa 0x29ac0808a79093a)) (q (w 0x1c4c00080650776 0x19604e821501aa 0xcdc14482030411 0x127c0ba80ad00aa) (w 0x1c2204ec0650062 0x10b414580d583b6 0x2c41008525104e 0x274062849e81e3)))) (q (q (q (w 0x19401880f11062 0x31600d809d093e 0xc1c4e8898913a5 0x854056831b01d2) (w 0x1c2437e871d0776 0x1c4c00d809d00ca 0x3a624f8031018a 0x10a078c2d91195)) (q (w 0x1bcc0008a8d01c2 0x12e403280f10036 0xb640e0401b893e 0x270406687bc8087) (w 0x84c01a811d023e 0x11443b085cb0ba6 0x2a4410a8a8f0e3e 0x127c03284b90086))) (q (q (w 0x27407480310036 0x77c38f40438dfa 0x13e426481a3035a 0x288c43b8253059e) (w 0x18a42ef85bb0fa2 0x76c4a986fd0c5e 0x6c02180a3139e 0x19424f80010062)) (q (w 0x31438980e90972 0x222a00dc09d042a 0x6c378849f0242 0x26e400d40018002) (w 0x222c34240018002 0xa84000401b8242 0x61c45184348063 0x11e423b850f067a))))))) (q (q (q (q (q (q (w 0x1c9424e8907016e 0x29c436183bb0a16 0x19542ff83ef0e12 0xc041a285d90c4a) (w 0xe9c05c40438002 0x143c1de865d0e26 0x11941dd820d054e 0x1bc407186d505e2)) (q (w 0xd6c1b880430e12 0x2b041f384f909ee 0x40df83dd0c2a 0x40df80068087) (w 0x1c2411e849c80cb 0x110c30a8ac100ca 0xc0431281bf09b2 0x1c7400083450bfe))) (q (q (w 0x1640af409d8086 0x1c2400081bf06e2 0xc6c09180b8818b 0x82c068815b0e26) (w 0x38c36a80ef019a 0x1c7400081bf0de2 0x2b042f284af018a 0x136422186150a86)) (q (w 0x404e8043037e 0xec01740438062 0x10e000804302ea 0x1e5c2eb84db0a9d) (w 0xb840ab8481158a 0x10a204ec00101d6 0x4cc2168425000a 0xb2c16184c508de)))) (q (q (q (w 0x2adc0208a710b46 0x316000879712c6 0x147c1ad847f0e3d 0x1e5c26d80c50e3a) (w 0x31600081a30a6e 0x6ec0e8820d03f9 0x34602c838707fe 0x1b54070c5fb0de1)) (q (w 0x31406680d10e26 0x10c29b8083074e 0x2b14276890c81a3 0xb8459b81570902) (w 0x11aa074c00101d6 0x9fc1ad822d119a 0x14dc097800107a6 0xe6c07d838a81df))) (q (q (w 0x1b54378810d06b2 0x404183a70e12 0xafc38e84a907a6 0x68c29b80ef019a) (w 0x10c068871f0002 0x2b0404e80e881a3 0x204ec04301a2 0x1d9c38e4007800e)) (q (w 0x1ac146847305aa 0xeec1f9803b0de2 0x130c384849d120e 0x185456080070d86) (w 0x195431285d9013a 0x402185370602 0x14c2bc861a80d7 0x11ac1bc846f006a))))) (q (q (q (q (w 0x27611f800080a7 0x2068c2410001 0x3ac00040ef837e 0x3b6076800081d7) (w 0x2078c2bf0001 0xb0400040e781ce 0x3ee162800081eb 0x2091c2c30001)) (q (w 0xb24000412585c2 0x4f612280008267 0x209fc18d0001 0xb7c00041438572) (w 0x59615e800082bf 0x20b6c3df0001 0x23e4000417f856a 0x6262058000830f))) (q (q (w 0x22fa0c6c2f50001 0xbc00041a58062 0x69e0dc8000805f 0x20d4c9c30001) (w 0x1f7c00041ab8c2a 0x6e64f68000835b 0x20dfc3190001 0xc422c41c1888a)) (q (w 0x796506800083af 0x20f4c4570001 0xc416b41ed869a 0x80e1b7800083df) (w 0x2107c4b70001 0x3f400042118722 0x84e3fb800081fb 0x210cc8a50001)))) (q (q (q (w 0x2754000421d87f6 0x8a61f38000843f 0x2119c69b0001 0x137c00041138226) (w 0x55e0ab8000846b 0x211bca010001 0xfb4000423d932e 0x9060188298847f)) (q (w 0x20eec1dd0001 0xedc000424589d2 0x9565b2800084a3 0x212cc5090001) (w 0x5c400042618a3a 0x9964e3800082e3 0x2134c43d0001 0x5a4000426b887e))) (q (q (w 0x7560ea800082d3 0x2136c5270001 0xab4000406180c2 0x9fe140800084e7) (w 0x2071c0e30001 0xec000425d84ba 0x6f60de80008077 0x2140ca310001)) (q (w 0x40c00042939042 0xa6601885e08207 0x2079c0f30001 0x1ecc00042a18b5a) (w 0xaae59b80008547 0x1012156c3db0001 0xb400042b18062 0x2e605c8000805b)))))) (q (q (q (q (q (w 0x6ca159c9b30001 0x1e0400041b38062 0x8ee018823a8003 0x562018c0310215) (w 0x1bbc28d410b8552 0x14dc04c807900f6 0x9740d3810a80f3 0x7841df854e80f7)) (q (w 0x55c2408797158a 0x188a085c0eb024a 0x9020abc43b0a8e 0x1b0c2f580a7150e) (w 0x1764041809f010e 0x13ec27e86f10602 0x1c4c029835b09ca 0x18943cb840902ae))) (q (q (w 0x192c04183a70602 0x3843894053868a 0x14c06680f1073a 0x42c0d184b30e3e) (w 0x1ac36a8083074e 0x237c05a40538086 0xc3419380170afe 0x6540cb84090296)) (q (w 0x5ac3cb81570446 0x56407880590832 0x42c02982650116 0x4fc03580430966) (w 0xe74078814680a7 0x1b5404f8062810f 0x18e38984430de2 0x1c741d281cf0e11)))) (q (q (q (w 0x386111842a816b 0x38437880b50da9 0x56407887d7079e 0x4fc03182650116) (w 0x1ac02980870e26 0x1c029c0430966 0x14a4414820a80c7 0x2d6029806b0402)) (q (w 0x224c30c835b021d 0x2b64237871d0636 0x1ccc38485ff0c4a 0x38a087c5fb0b26) (w 0x1bc436a810f019a 0x18c02980b50e26 0x2b0408581aa80a7 0x18e029806b0086))) (q (q (w 0x18c02980e91581 0x18c0d58ac080c7 0x224030405380a6 0x8b4097851a80c7) (w 0xdd43eb831d079e 0x1b52035c3030cc2 0x3c4144808d06b2 0x5d438f806b019a)) (q (w 0xc3c4e8837a80d7 0x4f404380898776 0x18c259806b046a 0x168a035c0530086) (w 0xb2c05982870516 0x21e03880fb06ea 0xd4026810d0185 0x2d61058083074e))))) (q (q (q (q (w 0x2d414589ff0415 0x1c40ba8087019a 0x4f41ce8088810f 0x1ac0318087046a) (w 0x10c02980710966 0x49c384404395be 0x1c4c37886d50e3a 0x1ae04f818480a7)) (q (w 0x21e108854b0451 0x26c4236408987ba 0x166021808900b2 0x97c24b842d0011) (w 0x48c19882490e26 0x7d4239828b0596 0x20430785df03fa 0xc4c1068b430106))) (q (q (w 0x22402c81ff0fe6 0x121408140098086 0x240908ac1024a 0x22402c81ff13b2) (w 0x1c62004c0070086 0x1b54361870910aa 0x1c7c040861d024a 0x1ac36a40599686)) (q (w 0x20a2035c7130de2 0x161c00a891109ea 0x48c116806b12ce 0xf740c68b4300b2) (w 0x10d200ac0430012 0x16ac1f983430a1a 0xf041dd849d120e 0x8340fe80b70e12)))) (q (q (q (w 0x2d0c1808625002a 0x10c1ee8009031a 0x2b1c0828acc802b 0x68c00a868b1586) (w 0x6345a183450c96 0x91402183dd0012 0x1b0c23a80d28013 0x106a00ac2cb024a)) (q (w 0x2c7c04f85fb0892 0x384198869d0e26 0x183c18980150406 0x2043f983a70c4a) (w 0x1bc438c80830602 0x3bc54a86d50076 0x4940708202802b 0x5202ccac113ba))) (q (q (w 0x2600480590086 0xd8c0af816b02b1 0x26004825d01f6 0x364483809106b1) (w 0x161438487190056 0x189430086d50de2 0xc04040871f074e 0x3bc00480430106)) (q (w 0x560778043152a 0x2b0c56384a11599 0x10c00a82170d16 0x2607180ef0012) (w 0x23409686eb0e25 0x22c06686d506b2 0x2b7c077800901e2 0x1e40d94007800e)))))))) (q (q (q (q (q (q (w 0x71c38c83590056 0x33438f86d50e12 0x2043008083074e 0xc0c33083450c96) (w 0x1c1ee818d1686 0x3d200ac0430012 0x8cc414823705c6 0x2e401a8713005e)) (q (w 0x10d202cc0ef021a 0x129404f834308e2 0x8b413a84bf0946 0xf042b7863b0c4a) (w 0x1644399812901ea 0xeec0ad8237041a 0xbc119823f00b2 0x1c7437887090e32))) (q (q (w 0x3bc06686d50076 0x24021818d094e 0x24200ac015000e 0x1c641ac89070056) (w 0x1b5437885850e12 0x1c7c1d386250c02 0x1c04183010102 0x240668015152a)) (q (w 0x1ae2003cadf0086 0x6ca004c401093a 0xf740c64015852a 0x18e031800680b3) (w 0x1ae02183dd031a 0x1ac0b48237037d 0x52035c00701de 0x1c240e3835f0056)))) (q (q (q (w 0x2043008083074e 0x1c6403483450c96 0x10c56f871f0daa 0x56031806b000e) (w 0x5409e831d04d9 0x1c021806b0966 0x560768086800f 0x5407680c501c5)) (q (w 0x3b41ba800707ba 0x1c1ee80f3002a 0x4841d883748057 0xf7407680150056) (w 0x47200ac00701e6 0xce4139822b00ce 0x16c0f3826b0466 0x3bc1148059072a))) (q (q (w 0x11d409c402b87ba 0x1b0c06687130e32 0xaec009831f01ce 0x1c07980150056) (w 0xac28687128087 0x1c00a804301e6 0xae02a82ac802b 0x74420a82230f69)) (q (w 0x141fe80d102b2 0x16c1d8831f034e 0x54076802b0966 0x10544e84043800e) (w 0x161402cc0ed01e6 0x1a5a02dc0070086 0xa8c538829d011a 0x1f5c1e78055082a))))) (q (q (q (q (w 0x3b401580f30e26 0x22c02186f1045a 0x3b4015805b00b2 0x15408d402b800e) (w 0x1c076802b0242 0x184c1b9854e8057 0x34416e81590a0a 0x154119823701ea)) (q (w 0x3bc1788065031a 0x10e0158015000e 0xc7c25980f108b5 0x110415d80f30026) (w 0x1c00a802b0086 0x8b42708122802b 0x105408f8a71067e 0x16600386f100aa))) (q (q (w 0x1c2436184750269 0x33407387190e3e 0xac040861d00b2 0x2a540038043002a) (w 0x1c0be80430056 0x540ea8006802b 0x5606881e4800f 0xae09f80e102b1)) (q (w 0x6e2021c1a301f5 0x1a02cc2230442 0xb4c0034047808e 0x60008ac080b7) (w 0x3f4045802b0c2d 0x40f281230596 0x3bc02340018266 0xb6c0aa8006808f)))) (q (q (q (w 0x63c0e8406381de 0x1c4a032c421066a 0x277454a8a690822 0xac17187d700ca) (w 0x34410182d302aa 0x1c077814300c6 0x19612280638002 0x63a016c0630059)) (q (w 0x56403d82c7001e 0x19400080d1005a 0x1bc2000c063000e 0xb638986d50aae) (w 0xb6c06680070726 0x3bc00080f10116 0x1960758ac080c7 0x334032813109a9))) (q (q (w 0x11c040861d042e 0x4078808b00c6 0xd400b404781de 0xd642ca808d021a) (w 0xcd40cf86d50102 0x22c06681790706 0x1c077800101e2 0x3c404580cd005a)) (q (w 0x116a00bc0ef0002 0x2b34561827b094e 0xd14325804b0d16 0x3c404581a300b6) (w 0x11c00b800100ca 0xec105400181de 0x6003800102f2 0x3ec0f181ed13fd)))))) (q (q (q (q (q (w 0xb6c01780ef040a 0x1c0008177069e 0x131c265849a802f 0x3c14589dd14d2) (w 0xd8c00b8113050e 0x81413f820d00b2 0x5dc16d80ef005e 0x3e0038001069e)) (q (w 0x7040d682590411 0xc2c559401782ee 0x96c13384d708c2 0x9841048171098e) (w 0xc7400b816504b2 0xb6409e81c104fe 0x40bb834f001e 0xac1054001800e))) (q (q (w 0x3e0038179009a 0x47c0bf8013031d 0x4fc0ac805502aa 0x1c2438001000e) (w 0xa8400a40178002 0x560008007002e 0x4003813f090d 0xae53481c8802f)) (q (w 0x63c00984890242 0x39c0768159001e 0xb4c0aa805502fe 0x45c24380f10116) (w 0x1c00a80170542 0x5f425e400f8002 0x262418085d9041a 0x45c078808b026e)))) (q (q (q (w 0x121c0aa805502fe 0x5400382a1001e 0x600081d50002 0x8543f4400794f2) (w 0x4e179851e801f 0x14c30885df1445 0x541de800e802b 0x13c42348371079e)) (q (w 0xb2c1ee854b0a9a 0x49456080070346 0x48a003c0010596 0x1e003800f8492) (w 0xb2c0928ac114f1 0x1c00780011686 0x3c0af81c2800f 0xf32003c001000e))) (q (q (w 0x854283818101f2 0x1c1248132801f 0x72c2b681d6800f 0xe841b48aec802b) (w 0x1dc21485f90626 0x178c2ec808d0052 0x5e10a83510e72 0xa60e6856d0531)) (q (w 0xb6118828d04e1 0x9c443181bb14e1 0xf740f2822d0846 0x584181856f000e) (w 0x85422f402f8002 0x29c13a807d14f2 0xbc389809f0bf6 0x1654003824d02c2))))) (q (q (w 0x1e6418085d90102 0x4181856f068a 0x54283402f8e3a 0x85453c8351051e) (w 0x93401786cf02c2 0x1e6418085d9000e 0x1bc426c8001068a 0x6bc19e81b0800f)) (q (w 0xe6410d8a8b0716 0xd44147871f0a0e 0x1e6418085d90846 0x1c740b083450c7a) (w 0x1c378802f8daa 0x78002 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,46),(2,14161666199),(3,69519949954337419530493984),(4,8043708243430697795616),(7,747785304563875827582243299370),(8,1040449725315358862),(9,8080583741920767058035),(10,6125550162029170395355732733394982),(11,3724518487844786300459583891100718060550742030),(12,134704066871402),(13,100615985496097),(14,128654806835287),(16,13893034107),(17,1040449722093887602),(18,1040449725651345567),(19,11142315362309238022189),(20,4021867618219371855882),(21,8043708243432174469152),(22,1396179110094872614),(23,4746653354684516667225410214682656),(24,1072090532207275337998464704534),(32,968390482010407065),(33,12617728043),(36,14430101663),(37,1761313),(40,6775072593529606585026371066912782),(46,927828394321764399),(47,7933032308978427805810),(48,14362992823),(54,4501253278355532546071),(55,62870636585529175610343564),(56,15704973435),(58,8702173809157371976210217177366538),(60,916146359717950851494646571027),(64,3506298),(65,3539066),(66,71032915316054894205812850),(69,15704932475),(71,130872972157180921396854798),(74,8670987646370667765874),(77,1022603459960624828984276213807),(78,12282405043),(83,175925551767584),(85,972895730301067417),(93,16926990841650492131721238),(94,193528072994848),(95,581898014790398278840720031775),(101,65592158768899718504431758),(104,12148170866),(106,927789905508425760),(107,127558852731063),(109,824258247879999602),(111,571990864562412645054243135510),(114,127008090284239),(115,10671595675),(116,120410349068445),(117,14698127515),(118,14698143899),(120,12013887643),(122,12617924778),(123,111229919620635323963670572),(124,11142297321521979711530),(127,2914837791065912893462),(128,67073967775776),(134,1288047087694594062),(136,1058472920589451378),(138,1058472919314014322),(145,12617924762),(146,1548445),(149,37178269374285632734748697),(157,129208119533682),(158,12282388594),(163,8634062633025789968498),(167,1657522581810946093),(168,222104838832168),(169,15503999127),(177,1360113478899384334),(179,15200576527332593205280),(182,100616455241842),(192,1360113478899417102),(193,235860075937824),(195,120409141100703),(196,846778446986297459),(200,10551893420373096783894),(201,127008761372879),(206,127008761127078),(210,168229104672791),(212,120960977617053),(213,14698234013),(216,23576710133417695275835402),(218,6174474257),(219,708172734943746073946409402399),(220,100617327837352),(222,129204898603122),(226,1360112928808026126),(228,981870488861671456),(233,10671497249),(236,71032730740451889146880014),(237,396360201676382240),(238,100615649935474),(239,1062978720179241074),(244,15168086130),(245,468424944150511648),(247,274748167525040156),(251,175925887369248),(252,1396146674501828630),(253,1396146674501730326),(254,819738703252815904),(256,120410953375858),(259,945869731537051763),(263,100616723710066),(265,120960977617055),(267,704545),(268,120960977551519),(270,968375087236636827),(271,14698152095),(274,3394412599637912461326),(275,11879448623),(279,581901642010853766051817324575),(282,12281856078),(283,1548456),(284,571994494771501851846543409183),(285,767557282543071790372944527375),(286,15772434605),(289,1058472920455176306),(290,100066967896179),(291,1058466323385409650),(293,70428452365695938834120819),(296,6567594858835437936654),(298,6567594876428630622239),(299,35364179619045444489150503),(300,12282093682),(301,115461137539186),(304,13356163186),(305,927808596601995295),(308,12349530226),(310,1017933376915955826),(314,1396146124410372118),(315,549456748805799950),(316,134155586912370),(318,4219253741612034072489199617171478),(320,10738720925),(322,981902930159788147),(329,120408470012063),(333,12416630936),(337,120407194779790),(338,87971601793039),(339,8080619703639388446734),(341,14698496157),(343,111225160360664306899353644),(344,302091827181477504651184308255),(345,100616858058920),(364,129208120270962),(365,15705333875),(369,124808731189362),(373,549469944556175382),(374,3246987262537337356310),(375,2914837791066583990303),(379,120410819158130),(384,3383418),(385,3440762),(388,216059672625224),(394,117661972979827),(400,827042477460455760500823244872),(402,127008761307334),(404,129208120172658),(418,3473530),(419,1058466322848104590),(420,534845713388860324655253291144),(421,128108541436054),(424,175925618925600),(425,1040449721489907826),(426,1245217),(427,19261243439),(428,549456748805832726),(434,8671010166568365187224),(437,7933050324479871901849),(438,129206509478058),(443,87421510402193),(454,113813212414094),(455,118208171557009),(462,1017933926738837618),(463,1504246261309063182),(467,3547423),(468,8634058125577939419334),(478,118205755318287),(480,226504563097632),(481,113252852031503),(483,134704537428083),(492,112711351361651),(494,15436898419),(496,945869733147590762),(498,124259244089458),(507,1058466323318284403),(508,12987489698381862469664),(510,124258908258418),(516,986400482003206258),(519,120411020517490),(523,1540279456911474710),(527,648585420577562656),(529,927841586984116256),(531,968391028141899890),(549,100949844255748467131539470),(550,549464995210190862),(553,986406526230118514),(557,1017933376915914866),(558,24181431311148993462222862),(559,747734221765796391423100370962),(561,118211795632242),(582,3246982782028527960095),(586,23878056036510077672480790),(588,10671570977),(589,468418345470132256),(593,193520221159456),(594,193519952724000),(602,103916064104563),(605,1058470171944542378),(606,1441251946517626912),(617,1058473471284396146),(639,26296202859673312393682958),(641,14564303000),(643,166029410254886),(652,549502933931802674),(655,986405979695562867),(660,120410952818802),(662,91277921235013572783104045),(663,112443752364277441350762546),(664,118211728760977),(665,100617193595030),(667,15704481907),(676,11437499269896189689875),(685,977394932284088435),(693,224853617901608),(695,3449143),(697,16624648679265192862998538),(699,16926990787607296603275286),(700,10551929453568162258958),(702,3246987262537337356302),(709,126453501706273),(710,130872971697813208642543630),(711,123323420500377217538449437),(714,3514655),(723,486432744248049696),(728,1288059732078305294),(733,3547439),(736,3383607),(737,2029367053930090143766),(739,3547447),(742,10201014327),(746,1468229559589126215),(751,3547457),(753,2066251526631850197006),(756,222656742391880),(758,3318087),(765,10551929453568162258970),(766,3383631),(771,3383639),(775,3514711),(783,4442347891425088145958004108550170),(792,14508844018487257410486286),(797,3449191),(809,252227420206399502),(812,118211393020046),(816,3449203),(817,4501361364196363853846),(823,176478864670768),(824,972895731307823218),(827,1396198901304148006),(828,127007553347726),(830,101713013243936),(835,1396146123604959254),(836,968387732626915470),(840,113259361976353),(841,118211594543257),(842,1040449719677894679),(853,963870386419859479),(878,37176535236211573042495520),(884,8486186877128538316823),(887,8634112154473641828406),(890,15503999119),(891,118211527385238),(895,963883580156223566),(902,4665484102188652763256395961466894),(904,977382834770772112),(921,3383583),(924,2066251526631850164238),(926,12282306713),(928,1058459725644046478),(936,119311240405144),(937,4021867640762111950892),(939,14497276047),(943,119311441690777),(944,3383599),(950,114363102445735),(952,15975096566455256473614),(955,1058466873409683663),(959,2213825479221526577166),(961,116562259992721),(966,3514721),(972,3481903),(973,468418345470124064),(974,3209985700644386029599),(976,9003001948272096305184),(992,553993337003434015),(993,202323964821552),(996,116560246309013),(997,14508844000472858901004302),(1000,3481969),(1005,118211393175694),(1010,234211372563578890),(1011,3947837444795876573202),(1015,202324166148144),(1025,1058466322848465038),(1034,37176682814670511326625814),(1051,193519952330769),(1053,129207314784410),(1062,16926990841650492131688462),(1072,129207784661197),(1081,113813011087441),(1083,202317387915311),(1085,1058470171474780360),(1092,1058466323049849032),(1095,968374537144442910),(1096,15704481843),(1100,12617969311018801094687),(1104,183623744045070),(1108,26296202859679909463449614),(1114,193528609759264),(1118,414374600185864224),(1124,127008761258150),(1139,12618090908207934595091),(1140,127008090284215),(1164,113810125045910),(1174,255041945181199821217651351566),(1177,824246703410585742),(1182,1058472920723611790),(1186,222657211785243),(1193,193519952715808),(1201,120410953392282),(1220,10671562897),(1224,121510666354899),(1235,968390482211307670),(1255,10201276503),(1256,14362542169),(1263,7600878300365559554063),(1283,118209849516198),(1287,8486430115490425069607),(1288,193520221224992),(1290,69518842685763405895426071),(1292,126447528566823),(1293,126456051392551),(1296,127005875183673),(1297,175925887361056),(1321,1823983689688825871),(1327,113810192195737),(1332,13825605713),(1336,12215058489),(1337,118211392823450),(1340,67074236211232),(1344,101717107900569),(1345,10470162465),(1354,15705260155),(1356,10604445729),(1362,14630494237),(1365,9664077871),(1372,6973639401789924311054),(1388,193527871668256),(1391,1294369),(1393,127008090284185),(1396,1053962169773678616),(1400,911154699474243399875004071976),(1413,128648968003659),(1436,1058466322848489614),(1437,871610737501154448749478805518),(1441,14630740083),(1443,3209981194295912431641),(1444,14508844000472858901004305),(1460,130870758228136502707355679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xee1a287990301 0x762023c0990a91 0x1361b8832310e6 0x1c24153836b0025) (w 0x258c18886b3009a 0x1f2c049809f0e26 0x2d0c00081611076 0xd1c38440138a6e)) (q (w 0xf740098035008a 0x1b5400085371686 0x2003c0070e3a 0x2b7c3788007042a) (w 0xa34137845e800f 0xd445118215014e 0x854053845e8027 0xc042ec8012809b))) (q (q (w 0xd6404c83450f32 0x1c06680010027 0x1e6450c81c480a7 0x68c066810d0b26) (w 0x187a02ac0010976 0x200c59c87130626 0xdc402a8035077a 0x1565a180cd07ba)) (q (w 0xa3416a80f709e5 0xd4451182150346 0x1f4400086bf001e 0x1ccc2ec85930f32) (w 0x58410a8162801f 0x3ac000800f801e 0xf740298b4300aa 0x1c4c2fd85930f32)))) (q (q (q (w 0x117a02cc007019a 0x854053802d008e 0x1640228a0f1446 0x1ccc2b787990bb2) (w 0x1c4c2fd85910b26 0x14c02a80cd0002 0x1e64007402d800e 0xb41de810d0b26)) (q (w 0x15407580cd0002 0xf7400380531686 0x141c00a8a22801f 0x19ba00ac215014e) (w 0x85428380150052 0x1bc400786d48053 0x14dc0178000801f 0x94c297402d801e))) (q (q (w 0x17641a88a79034a 0x1bbc18186610602 0x1e452986670b7e 0x434181866106b2) (w 0x20c1d38007019a 0x1b1400785370002 0x13453c4007805a 0x20c2dd83010bb2)) (q (w 0x11c13a81fb049e 0x9f2007c0830b8e 0xb618086550fde 0x1f94118828d05d5) (w 0x40ae8109007e 0xfd419d8256805f 0x239c17584170a32 0x13ec017807d00fe))))) (q (q (q (q (w 0x7c40f9802d09fa 0x4040860f001e 0xb6c0c987130212 0x400385370026) (w 0x190c0a78150801f 0x1c7a017c945005b 0x3e00083c3001e 0x11e29b844d0001)) (q (w 0x11a026c06d02c5 0x3e37886d5001e 0x132c3b085fd00a1 0x8541a8879b0bb2) (w 0x16ec10a804c808f 0x4026c08304ee 0x41dd804680a3 0xf64078825480a7))) (q (q (w 0x2b8a02acb431076 0x14c2e680550ebe 0x1b5438480510002 0xd42028c007001e) (w 0x14e2bc87330bb2 0x288c31881cb02cd 0x1ccc2ec8709042a 0x144389809f0af2)) (q (w 0x436a80070972 0x14600086d50786 0xf5c47385d51131 0x195401685ed14a6) (w 0xc04147828d0c1e 0x1560808a790102 0x13202cc22f06c9 0x402026c0591686)))) (q (q (q (w 0xd41de80110b9a 0x1c0078001009a 0xd22008c0510daa 0x2c02780030ab6) (w 0xfdc14585cd0556 0x2d0c0298371127a 0x4438986d500a2 0x9dc0008007001e)) (q (w 0x1b540088713013e 0x24f45a180548017 0x12e4000800b006a 0xe6436a8007001e) (w 0x1bc4008871300a2 0x23a412580d6800f 0x2e389817b0166 0x15f41ad80cd0a3d))) (q (q (w 0x3e1dd8045091a 0x3c4e88a21008d 0x103400080450776 0x4607481aa801f) (w 0x1c005800f0e11 0x2c5a182628017 0x1634331400b8002 0x1b52007c0450106)) (q (w 0x1cc02e400b8016 0x5c4b187510196 0x66c2f182ef019a 0x281c0a486030516) (w 0x5bc39e808f0a66 0x85400880330166 0x9440dc87090002 0x2d0c1de8861047a)))))) (q (q (q (q (q (w 0x2c1ee84d90a72 0x1c2200bc0070002 0x400b8215001e 0x11f43d0400f800e) (w 0x274415383c7062a 0x2740ac873d008a 0x2d0c1ee823d04aa 0x2c00387090002)) (q (w 0x1b540008263001e 0x14dc13180008017 0x281a005c6d50016 0xa2c0308659001a) (w 0x2c01080010202 0x48a003cadf000e 0x1a005c2931572 0x74c541400f8932))) (q (q (w 0x29c406a401781ce 0x31a023c9cf0043 0x1d7c25a87c90312 0x258c0058003029a) (w 0x47c08c80111076 0x4057838f077a 0x1c22001c537000e 0x29a408f803508ba)) (q (w 0x85402389890142 0xc389851f06b6 0x68c0008423042a 0x108a001c007048a) (w 0xe00080031686 0x2841038a710201 0x40018919000a 0xf1434e4003800e)))) (q (q (q (w 0x8540fe89890017 0x3b40738b430392 0xe00380010006 0x1d5c50380110e21) (w 0x1c22006cb43001a 0x61a023c603073e 0x288c0c082cb0346 0x11c026c5df0b76)) (q (w 0x2d0c006851f06b6 0xd41bb81191232 0x10a006c0ad023e 0x3420f803b0596) (w 0xddc5348aab006a 0x4056811f1232 0x872006c003000e 0xee0768b430cfa))) (q (q (w 0x244e889890055 0x2d0c00082150076 0x3407680e70006 0xa140304009800e) (w 0xc00680ed0012 0x5c0074003800e 0x1aa2001c0070006 0x1a92003ca0f0d0e)) (q (w 0x26426870d0256 0x1b5438c80451675 0x1a006c7090776 0x1bc4207808d116a) (w 0x1704000800308a6 0x17742fe878d001a 0xca421183510bb2 0xc54c8a710002))))) (q (q (q (q (w 0x1b5402285e2801b 0x3406682150e12 0x360008a9914e2 0x344e88a990041) (w 0x114003400d8002 0x176439c85c113be 0x9a2007c351042a 0x33410740178516)) (q (w 0x11417785e30346 0x85400182350daa 0x8600180170002 0x3340ee402b9532) (w 0x40c8810d011a 0x40228003046a 0x3201dc003046a 0x3dc0ef400d8056))) (q (q (w 0x68c0e582530fa2 0x644318877f0b26 0x85425c8003008a 0xa44373402b8002) (w 0x3fc00040438d52 0x13e36a8709008f 0x402386950845 0x170a028ca710006)) (q (w 0x24c029c1011122 0x14435486e70086 0x29c402340518002 0x1b9c0218052808f) (w 0x14435580470d52 0x11e54c8001001a 0x11c0078a150ca5 0x2a645388001008a)))) (q (q (q (w 0x51c54a400f8de2 0x15dc01880cd0106 0x283c38180430126 0xc00786a90dce) (w 0x11c54c8001001a 0x741168008801f 0x4022866314e2 0x1d2004c6ab0e26)) (q (w 0x13fc2e285c1007e 0x283c02186ff000e 0x1aac00486a90dce 0x4023800f0e26) (w 0x1e36a8a99001a 0x2042ca803b0da9 0x1c54c800d00e2 0x114c1168676800f))) (q (q (w 0x772004c0ed073a 0x3600180ed015a 0xca2007c46f0431 0x14b437840438006) (w 0x1c741f983430ea6 0xeec0ed87c30936 0x17643b0821515b2 0x17743c685db0fa2)) (q (w 0x10c023c70906a2 0x29c4000804b09b2 0x116c078808480a3 0x1bd40a982a3023e) (w 0x202ac00305b2 0x1c02a8355008e 0x11e0288a7109b2 0x1c62028c09700a5))))))) (q (q (q (q (q (q (w 0xc841ad82191616 0xfcc1a183090bde 0x254c24d846f0712 0x10341dd88bd10ee) (w 0x1e342ec85fd042a 0xd442ed87d10bba 0x12e438480598096 0x29c40238001000e)) (q (w 0x240b0805880b7 0x108c54a87090de2 0x17642e0805b0966 0x1c001804b06a2) (w 0x2653880470002 0x76c35480510dcd 0x24389835513a2 0x26000804714e2))) (q (q (w 0x2d1a011c0030045 0x11e00e8ae9045a 0x36004800d000d 0xacc3b081a30a0d) (w 0xd440ad816f0bb2 0x4058888f02da 0xc0de813d020e 0x13ac4c8854e8097)) (q (w 0xacc11b826704b6 0x5b4141816f053e 0x6f4025826d015a 0xc004813d000e) (w 0x5c080400d801a 0x24000800d00e2 0x24003801b0006 0x10a421683f8800f)))) (q (q (q (w 0x1bc2004c3310a62 0x1b5401a86b30b62 0xff419180050d12 0x118c1cc823510f6) (w 0xd43ed400d8006 0x3d40d184ef0302 0x49400440178002 0x341f08005002e)) (q (w 0xc26c824708c6 0x7e437486ce8013 0x129c17186f10136 0xc11685c10002) (w 0x1db411381a0801b 0x1bdc00f85310696 0x21ec0ac80050646 0x341f2823d04f2))) (q (q (w 0x1e3400c800901a2 0x17642ee87330ec2 0x90c26c8215097a 0x8d414d8a710002) (w 0x2600180070732 0x111c0b087770e29 0x28441e781fb08de 0x181c3c684170de2)) (q (w 0x1c4c2ec85dd0b82 0x1aac080800d86a2 0xccc08a401793a2 0xb640f4823d02b2) (w 0x29c400b40198006 0xc1cc82350002 0x2600480070032 0x17043788a1b03f5))))) (q (q (q (q (w 0x29c435583510bb2 0xea429483ae802f 0x17743c684a50766 0xcbc000850306a2) (w 0x8d453880e5085a 0x2400180070732 0x7e01880828037 0x17044d3808d03f1)) (q (w 0x176411686f10402 0x4041a8808b152a 0xe6411a8a710002 0x12cc1f28003000e) (w 0x6e00180090036 0x1e341d7846f0179 0x3342e2803508d2 0x2ec0fc884d0666))) (q (q (w 0xac400e822d05c6 0x1a8200ec0010006 0xccc192404b80a6 0xac4023801d803a) (w 0x1aac38986f10096 0x6c53880090002 0xc0038399046a 0x8d400d8001002e)) (q (w 0x2a6400180070732 0x5e00380490013 0x6e00080230201 0x6c38980510001) (w 0x243788a710032 0xc0038399046a 0x3b448c401b8d66 0x1260768a728047)))) (q (q (q (w 0x12e0768057068d 0x274453880970019 0x5c38980010036 0xc0038399046a) (w 0x29c400081010d66 0xc0038399046a 0x1c1cc82350de2 0x12454a400d8006)) (q (w 0x60a00bc0010202 0x7e410985c513a2 0x8b4011808d000a 0x1c4c080808b008e) (w 0x29c40048001002e 0xc0038399046a 0xe6411a86f1001a 0x161aa8003000e))) (q (q (w 0x2003c045054d 0x892004c003003e 0xc207400d807a 0x1d7c21c8888802f) (w 0x140018201002e 0x1c2450d8494802f 0x404f801b842a 0xc123401f8e26)) (q (w 0x17641468014808f 0x1ccc2bb8799002b 0x2fc0db80cd0b26 0x286c04f84d90002) (w 0x11e02387130002 0x1704024c23b0bf5 0x27c00180010e66 0x324037814a80a3)))))) (q (q (q (q (q (w 0x23240ce81990796 0x54c37a817309a6 0x21840f4803302b2 0x10c09d8111047a) (w 0x44002800305b2 0x1bc400f86d48023 0x1bc2008c011002e 0x4400c86d5008e)) (q (w 0x6f454082688023 0x4600880050006 0x10c421785e90059 0xa3c14686550782) (w 0x40453c830101be 0x5e04f84b9042a 0x16e42b785950091 0x27c00180010b6a))) (q (q (w 0x13c0158708803f 0x1c4c00c86d5013e 0x102015c6f10086 0x1d04189875f0ce2) (w 0x18fc34e80350982 0x286c0188b490f96 0xc00280010e3a 0x1400d8095094e)) (q (w 0x6e0018001042a 0x2da43e086030895 0x1c6438480450776 0xb60008423042a) (w 0x6c401a80dd0219 0x12fc18984cd071a 0x16e431d85950982 0x286c38c80f90b6a)))) (q (q (q (w 0xdb40d183990e3a 0xb404a805f094e 0x14001801b011a 0x410a802b0022) (w 0x14400f80148023 0x1c7450d87cb0f3a 0x1c4c04f8001042a 0x1bc401584d90022)) (q (w 0x1f2a008c0210daa 0x2b7c00840159436 0x1e00380008023 0x72c26e865d055d) (w 0x1dfc3188771051a 0x6e10a809f1152 0x13f43c6856b0b1d 0x169c2ee828f051a))) (q (q (w 0x8604f81f7102a 0x1400180a906a5 0x1c24022801a8057 0x12e4045822d0e3e) (w 0x1f44578402d8002 0xbb401085930862 0x6a406686c30bf6 0xf2417b847d0812)) (q (w 0xe3434e83b30f06 0x85401a80390cf2 0xa3c14683330036 0x27c016801d0e3e) (w 0xc25c802b0e26 0x6e045822d0002 0xc00082390845 0x198c00b8708803b))))) (q (q (q (q (w 0x400e8713013e 0xbc00940178036 0x4040538719051a 0x19542ec8a790972) (w 0x5c54a80010602 0x1c22009c6f10022 0x1a4c0018201000e 0x1e00280030402)) (q (w 0x288c0f780cf0fcd 0x176401385070bf6 0x17142e0801f0b2a 0x9d400a828f051a) (w 0x1c7c50d82150dba 0x8b404f80010e3a 0x2438e40158116 0x1c389809f002a))) (q (q (w 0x1e37880130022 0xfc00480270ae5 0x1134053871d051a 0xc042ec871f0202) (w 0x454a83450f32 0x1bc400380130022 0xd5c01d40078daa 0x4400380710002)) (q (w 0x3a003cadf0daa 0x18bc45084a306b6 0x2610a804d0c06 0x1c00c804300a9) (w 0x2401e869c801f 0x87c0a28a690e12 0x4600380050002 0x44009c0a10045)))) (q (q (q (w 0x3c54a8007000a 0x109c0128422801f 0x140018001014a 0x12008c00f000e) (w 0x2bc200ac0071312 0x1a741e288370862 0x85408080a7051a 0xc0432a86250bb2)) (q (w 0x1c4c53c86f1002a 0x400784b90022 0x460098004801f 0x2a0a009c12114bd) (w 0x3c09082811312 0x32007c007000a 0x1b0c38c869d08ea 0x1c22006ca1b0e12))) (q (q (w 0x28415180350012 0x1c00680050002 0x3c00a800114d2 0x140a082808013) (w 0x260038009001b 0x62c14685bb0051 0x6d40f580370c5e 0x1a7455282250946)) (q (w 0x2c3788a1b0d86 0x3402584d91556 0x240078001002a 0x2c0e44017800e) (w 0x540048011152a 0x26003800d002e 0x29a449680e70549 0x162c5558a830d22)))))))) (q (q (w 0x85c3788013002a 0x1400080090242 0x12ca000c00f000e 0x304055826d037a) (w 0x964130817b1266 0x36c076829702b2 0x28c0b681dd0506 0xc0038001027a)) (w 0xa 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h48 h55 h56 h59 h60 h67 h95 h97 h112 h125 h126 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u32 := (R (R (R Z4077 u60 60) u96 96) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),Z1161,(R u98 Z2154 98),Z3686⟩,⟨Z460,(R (R Z1389 u95 95) u123 123),(R u126 Z2365 126),Z3885⟩,⟨Z706,(R (R u32 Z1629 32) u64 64),(R (R Z2778 u50 50) u62 62),Z4104⟩,⟨(R u18 Z974 18),(R u34 Z1912 34),Z3397,(R u18 Z974 18)⟩⟩,⟨⟨Z184,Z1211,Z2205,Z3749⟩,⟨(R u67 Z543 67),Z1447,(R (R u48 Z2458 48) u64 64),Z3919⟩,⟨Z777,(R (R Z1770 u3 3) u33 33),Z2948,(R (R Z4165 u60 60) u124 124)⟩,⟨Z1021,(R Z1983 u55 55),Z3495,Z1021⟩⟩,⟨⟨Z315,Z1265,(R (R Z2275 u112 112) u124 124),Z3794⟩,⟨Z610,(R (R Z1495 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3956⟩,⟨Z804,(R u34 Z1811 34),(R u63 Z3140 63),Z804⟩,⟨(R (R Z1070 u69 69) u81 81),(R u56 (R u48 Z2025 48) 56),Z3572,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z379,(R u82 Z1323 82),Z2309,Z3837⟩,⟨Z637,(R u126 Z1536 126),(R Z2721 u55 55),Z4028⟩,⟨Z935,Z1868,Z3321,Z935⟩,⟨(R u82 Z1109 82),Z2102,Z3620,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R (R Z1180 u95 95) u119 119),(R u98 Z2163 98),Z3718⟩,⟨Z498,(R (R Z1393 u95 95) u123 123),(R u63 (R u48 Z2385 48) 63),Z3897⟩,⟨Z735,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u56 Z2872 56),(R (R Z4112 u60 60) u124 124)⟩,⟨(R u18 Z984 18),(R u34 Z1922 34),Z3452,(R u18 Z984 18)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1233 u96 96) u120 120),(R (R Z2221 u111 111) u123 123),Z3761⟩,⟨(R u67 Z547 67),Z1457,Z2499,Z3928⟩,⟨(R u32 Z783 32),Z1780,(R (R Z2961 u123 123) u125 125),(R u32 Z783 32)⟩,⟨Z1032,(R (R Z2005 u111 111) u119 119),Z3505,Z1032⟩⟩,⟨⟨(R Z323 u3 3),(R (R Z1285 u73 73) u81 81),Z2283,Z3803⟩,⟨Z616,(R (R Z1499 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z3969⟩,⟨(R (R Z826 u96 96) u112 112),(R u98 Z1827 98),(R u128 (R u126 Z3216 126) 128),(R (R Z826 u96 96) u112 112)⟩,⟨(R u18 Z1077 18),Z2044,Z3582,(R u18 Z1077 18)⟩⟩,⟨⟨Z400,Z1341,(R (R Z2325 u111 111) u125 125),Z3849⟩,⟨Z648,(R u63 (R u32 Z1557 32) 63),Z2732,Z4039⟩,⟨Z948,(R Z1877 u33 33),Z3327,Z948⟩,⟨(R u82 Z1119 82),(R (R Z2116 u73 73) u97 97),Z3639,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u32 Z1187 32),Z2179,Z3724⟩,⟨Z516,(R u32 Z1400 32),(R u63 Z2394 63),Z3906⟩,⟨Z750,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4121⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),Z3463,(R u82 Z998 82)⟩⟩,⟨⟨Z287,Z1239,(R u48 Z2228 48),Z3765⟩,⟨Z557,Z1469,Z2525,Z3935⟩,⟨(R u48 (R u32 Z787 32) 48),(R u67 Z1790 67),(R u126 Z2997 126),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1043,(R (R Z2010 u111 111) u119 119),Z3536,Z1043⟩⟩,⟨⟨Z334,(R u18 Z1297 18),Z2295,Z3813⟩,⟨Z621,(R u32 Z1503 32),(R (R Z2671 u50 50) u60 60),Z3976⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1838 98),(R u63 Z3239 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1088 18),Z2067,Z3596,(R u18 Z1088 18)⟩⟩,⟨⟨Z404,(R Z1363 u59 59),(R u48 Z2330 48),Z3868⟩,⟨(R (R Z669 u69 69) u73 73),(R u63 Z1569 63),(R (R Z2747 u119 119) u125 125),(R (R Z4048 u60 60) u124 124)⟩,⟨Z952,Z1892,Z3335,Z952⟩,⟨Z1135,(R u34 Z2125 34),Z3649,Z1135⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R u56 (R u32 Z1197 32) 56),(R Z2195 u59 59),Z3737⟩,⟨Z524,(R (R Z1442 u96 96) u124 124),(R u63 Z2401 63),Z3913⟩,⟨(R (R Z773 u95 95) u111 111),Z1754,(R Z2935 u59 59),(R (R Z4131 u60 60) u124 124)⟩,⟨(R u82 Z1009 82),Z1958,Z3488,(R u82 Z1009 82)⟩⟩,⟨⟨Z308,(R Z1256 u17 17),Z2258,Z3784⟩,⟨Z573,Z1478,Z2594,Z3949⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 Z1800 34),(R u63 Z3136 63),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1051,(R u48 Z2016 48),Z3542,Z1051⟩⟩,⟨⟨(R u67 Z345 67),(R u18 Z1305 18),Z2299,Z3830⟩,⟨Z631,Z1532,Z2700,Z4018⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1850,Z3317,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u18 Z1095 18),(R Z2089 u33 33),Z3614,(R u18 Z1095 18)⟩⟩,⟨⟨(R u1 Z420 1),Z1369,(R u48 Z2344 48),Z3881⟩,⟨Z693,(R u32 Z1617 32),Z2753,Z4059⟩,⟨(R u67 Z962 67),Z1905,Z3352,(R u67 Z962 67)⟩,⟨(R Z1154 u55 55),(R u98 Z2145 98),Z3670,(R Z1154 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R Z1176 u95 95),(R u98 Z2157 98),Z3688⟩,⟨Z471,(R (R Z1390 u95 95) u123 123),(R u126 Z2374 126),Z3886⟩,⟨Z720,(R (R u32 Z1630 32) u64 64),(R u126 Z2787 126),Z4108⟩,⟨(R u18 Z981 18),(R u34 Z1916 34),Z3437,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1214,Z2211,Z3756⟩,⟨Z544,Z1454,(R (R u48 Z2459 48) u64 64),Z3922⟩,⟨Z779,Z1777,Z2958,Z779⟩,⟨Z1023,(R Z1984 u55 55),Z3496,Z1023⟩⟩,⟨⟨Z316,Z1268,Z2276,Z3799⟩,⟨Z612,(R (R Z1496 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),(R (R Z3959 u60 60) u124 124)⟩,⟨Z805,(R u34 Z1813 34),(R Z3149 u62 62),Z805⟩,⟨(R (R Z1072 u69 69) u81 81),(R u56 (R u48 Z2028 48) 56),Z3575,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z392,(R u82 Z1325 82),Z2311,Z3839⟩,⟨Z638,(R u126 Z1545 126),(R Z2722 u55 55),(R (R Z4032 u60 60) u124 124)⟩,⟨(R (R Z938 u3 3) u17 17),Z1872,Z3322,(R (R Z938 u3 3) u17 17)⟩,⟨(R u82 Z1113 82),(R (R Z2112 u73 73) u97 97),Z3632,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R (R Z1181 u95 95) u119 119),Z2166,Z3719⟩,⟨(R (R Z510 u66 66) u73 73),Z1394,(R u63 (R u48 Z2388 48) 63),Z3900⟩,⟨Z747,(R u98 Z1735 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4114⟩,⟨(R u18 Z985 18),Z1929,Z3456,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1234 u96 96) u120 120),(R (R Z2222 u111 111) u123 123),Z3762⟩,⟨Z548,Z1465,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3929⟩,⟨(R u48 Z784 48),(R u67 Z1781 67),(R (R Z2964 u123 123) u125 125),(R u48 Z784 48)⟩,⟨Z1037,(R Z2006 u111 111),Z3517,Z1037⟩⟩,⟨⟨(R u67 Z331 67),(R (R Z1286 u73 73) u81 81),Z2284,Z3806⟩,⟨Z617,Z1500,Z2647,Z3970⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 Z1828 98),(R u128 (R u126 Z3218 126) 128),(R (R Z827 u96 96) u112 112)⟩,⟨(R u18 Z1081 18),(R (R Z2058 u112 112) u120 120),Z3589,(R u18 Z1081 18)⟩⟩,⟨⟨Z401,Z1343,(R (R Z2326 u111 111) u125 125),Z3854⟩,⟨Z654,(R u63 (R u32 Z1560 32) 63),Z2733,Z4040⟩,⟨(R u67 Z949 67),Z1880,Z3328,(R u67 Z949 67)⟩,⟨(R u82 Z1120 82),Z2117,Z3641,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u32 Z1190 32),Z2185,Z3726⟩,⟨Z518,(R Z1418 u60 60),(R u63 Z2396 63),Z3907⟩,⟨Z751,Z1746,Z2912,(R (R Z4122 u60 60) u124 124)⟩,⟨(R u82 Z1000 82),(R u98 Z1938 98),Z3464,(R u82 Z1000 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1247,(R u48 Z2230 48),Z3769⟩,⟨(R u67 Z558 67),Z1470,(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3938 u60 60) u124 124)⟩,⟨(R u32 Z789 32),(R u67 Z1791 67),(R u126 Z2998 126),(R u32 Z789 32)⟩,⟨(R Z1044 u17 17),Z2011,Z3538,(R Z1044 u17 17)⟩⟩,⟨⟨Z336,(R u18 Z1299 18),Z2296,Z3823⟩,⟨Z622,(R u32 Z1512 32),(R (R (R Z2694 u114 114) u120 120) u124 124),Z3978⟩,⟨(R u82 Z906 82),(R u98 Z1839 98),(R u63 Z3240 63),(R u82 Z906 82)⟩,⟨(R u18 Z1089 18),Z2068,Z3601,(R u18 Z1089 18)⟩⟩,⟨⟨Z405,(R Z1364 u59 59),(R u48 Z2331 48),Z3869⟩,⟨(R (R Z670 u69 69) u73 73),(R u63 Z1571 63),(R (R Z2748 u119 119) u125 125),Z4053⟩,⟨(R u67 Z953 67),(R (R Z1900 u69 69) u97 97),Z3337,(R u67 Z953 67)⟩,⟨Z1141,(R u34 Z2128 34),Z3651,Z1141⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u32 Z1199 32),(R Z2196 u59 59),Z3738⟩,⟨Z525,(R (R Z1443 u96 96) u124 124),(R u63 Z2402 63),Z3915⟩,⟨(R (R Z774 u95 95) u111 111),Z1763,(R Z2938 u59 59),Z4153⟩,⟨(R u82 Z1010 82),Z1971,Z3489,(R u82 Z1010 82)⟩⟩,⟨⟨Z309,(R Z1259 u17 17),(R (R Z2270 u112 112) u124 124),Z3787⟩,⟨Z579,Z1479,Z2598,Z3950⟩,⟨(R u48 Z795 48),(R u34 Z1801 34),(R u63 Z3137 63),(R u48 Z795 48)⟩,⟨Z1053,(R u56 (R u48 Z2019 48) 56),Z3543,Z1053⟩⟩,⟨⟨Z346,(R u82 Z1316 82),Z2300,Z3831⟩,⟨Z632,(R u126 Z1533 126),Z2708,Z4022⟩,⟨Z917,Z1852,Z3318,Z917⟩,⟨(R u82 Z1103 82),Z2091,Z3617,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1375,(R Z2354 u62 62),Z3882⟩,⟨Z694,(R u32 Z1618 32),(R u56 Z2756 56),Z4060⟩,⟨(R u67 Z963 67),(R u34 Z1906 34),Z3382,(R u67 Z963 67)⟩,⟨(R Z1155 u55 55),(R u98 Z2148 98),Z3674,(R Z1155 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R Z1177 u95 95) u119 119),(R u98 Z2158 98),Z3706⟩,⟨Z472,(R Z1391 u123 123),(R u126 Z2375 126),Z3895⟩,⟨Z723,(R (R u32 Z1631 32) u64 64),(R u126 Z2788 126),Z4109⟩,⟨(R u18 Z982 18),(R u34 Z1917 34),Z3439,(R u18 Z982 18)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1230 u96 96) u120 120),(R (R Z2217 u111 111) u123 123),Z3758⟩,⟨Z545,Z1455,(R (R u48 Z2460 48) u64 64),Z3923⟩,⟨(R u32 Z780 32),Z1778,(R (R Z2959 u123 123) u125 125),(R u32 Z780 32)⟩,⟨Z1025,Z1985,Z3498,Z1025⟩⟩,⟨⟨Z320,Z1274,Z2281,Z3800⟩,⟨Z613,(R (R Z1497 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z3964⟩,⟨Z808,(R u34 Z1815 34),(R u128 (R u126 Z3214 126) 128),Z808⟩,⟨(R (R Z1074 u69 69) u81 81),(R u56 (R u48 Z2031 48) 56),Z3578,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z395,(R u82 Z1328 82),Z2320,Z3847⟩,⟨Z643,(R u126 Z1546 126),(R Z2724 u55 55),Z4034⟩,⟨(R (R Z940 u3 3) u17 17),(R Z1874 u33 33),Z3323,(R (R Z940 u3 3) u17 17)⟩,⟨(R u82 Z1114 82),(R (R Z2114 u73 73) u97 97),Z3633,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1182,Z2170,Z3721⟩,⟨Z512,(R u32 Z1395 32),(R u63 (R u48 Z2390 48) 63),Z3901⟩,⟨Z748,(R u98 Z1736 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4118⟩,⟨(R u18 Z986 18),(R u98 Z1932 98),Z3460,(R u18 Z986 18)⟩⟩,⟨⟨Z255,Z1235,Z2223,Z3763⟩,⟨(R u67 Z555 67),Z1467,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3930⟩,⟨(R u32 Z785 32),(R u67 Z1782 67),Z2965,(R u32 Z785 32)⟩,⟨Z1038,(R (R Z2008 u111 111) u119 119),Z3521,Z1038⟩⟩,⟨⟨(R u67 Z332 67),Z1288,Z2285,Z3809⟩,⟨Z618,(R u32 Z1501 32),(R u56 Z2653 56),Z3971⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1836 98),(R u128 (R u126 Z3219 126) 128),(R (R Z829 u96 96) u112 112)⟩,⟨(R u18 Z1083 18),(R (R Z2063 u112 112) u120 120),Z3591,(R u18 Z1083 18)⟩⟩,⟨⟨Z402,Z1344,(R (R Z2328 u111 111) u125 125),Z3861⟩,⟨Z660,(R u63 (R u32 Z1562 32) 63),Z2736,Z4044⟩,⟨Z950,Z1881,Z3331,Z950⟩,⟨Z1126,(R u34 Z2119 34),Z3642,Z1126⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u56 (R u32 Z1191 32) 56),(R Z2191 u59 59),Z3733⟩,⟨Z519,Z1423,(R u63 Z2398 63),Z3908⟩,⟨Z761,Z1751,(R Z2933 u59 59),Z4127⟩,⟨(R u82 Z1007 82),(R u98 Z1942 98),Z3465,(R u82 Z1007 82)⟩⟩,⟨⟨Z300,Z1248,(R Z2247 u60 60),Z3773⟩,⟨(R Z561 u73 73),Z1471,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3940⟩,⟨(R u48 Z790 48),(R u67 Z1792 67),(R (R Z3015 u114 114) u124 124),(R u48 Z790 48)⟩,⟨(R Z1046 u17 17),(R u48 Z2013 48),Z3539,(R Z1046 u17 17)⟩⟩,⟨⟨(R u67 Z343 67),(R u18 Z1302 18),Z2297,Z3826⟩,⟨Z628,(R u32 Z1514 32),(R (R (R Z2695 u114 114) u120 120) u124 124),(R (R Z3979 u60 60) u124 124)⟩,⟨(R u82 Z907 82),(R u98 Z1840 98),(R u63 Z3246 63),(R u82 Z907 82)⟩,⟨(R u18 Z1093 18),Z2076,Z3602,(R u18 Z1093 18)⟩⟩,⟨⟨(R u1 Z411 1),(R Z1366 u59 59),(R u48 Z2333 48),Z3875⟩,⟨Z671,(R u63 Z1572 63),(R (R Z2750 u119 119) u125 125),Z4054⟩,⟨(R u67 Z960 67),(R (R Z1901 u69 69) u97 97),Z3339,(R u67 Z960 67)⟩,⟨(R Z1151 u55 55),(R u34 Z2131 34),Z3661,(R Z1151 u55 55)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R u56 (R u32 Z1200 32) 56),Z2198,Z3739⟩,⟨Z528,(R (R Z1445 u96 96) u124 124),(R u48 Z2446 48),(R (R Z3916 u60 60) u124 124)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1768 u3 3) u33 33),Z2946,(R (R Z4156 u60 60) u124 124)⟩,⟨(R u82 Z1011 82),(R Z1979 u55 55),Z3491,(R u82 Z1011 82)⟩⟩,⟨⟨Z310,(R Z1260 u17 17),(R (R Z2272 u112 112) u124 124),Z3789⟩,⟨Z588,Z1481,(R (R Z2615 u55 55) u59 59),Z3951⟩,⟨(R u48 (R u32 Z796 32) 48),(R u34 Z1802 34),(R u63 Z3138 63),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1058,(R u48 Z2020 48),Z3559,Z1058⟩⟩,⟨⟨(R Z350 u69 69),(R u82 Z1319 82),Z2302,Z3832⟩,⟨Z633,Z1534,Z2709,Z4023⟩,⟨Z922,Z1854,Z3319,Z922⟩,⟨(R u82 Z1107 82),Z2093,Z3618,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z423 1),Z1381,(R u126 Z2361 126),Z3883⟩,⟨Z695,(R u32 Z1620 32),(R u56 Z2757 56),(R (R Z4063 u60 60) u124 124)⟩,⟨(R u18 Z971 18),(R u34 Z1910 34),Z3385,(R u18 Z971 18)⟩,⟨Z1156,(R u98 Z2151 98),Z3680,Z1156⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R Z1179 u95 95) u119 119),(R u98 Z2161 98),Z3716⟩,⟨Z497,(R (R Z1392 u95 95) u123 123),(R u48 Z2384 48),Z3896⟩,⟨Z724,(R u34 Z1723 34),(R (R Z2802 u114 114) u120 120),Z4111⟩,⟨(R u18 Z983 18),(R u34 Z1918 34),Z3445,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1232 u96 96) u120 120),(R (R Z2219 u111 111) u123 123),Z3759⟩,⟨(R u67 Z546 67),Z1456,Z2488,Z3924⟩,⟨(R u48 Z781 48),(R u67 Z1779 67),(R (R Z2960 u123 123) u125 125),(R u48 Z781 48)⟩,⟨Z1027,Z1988,Z3500,Z1027⟩⟩,⟨⟨(R Z322 u3 3),(R (R Z1282 u73 73) u81 81),Z2282,Z3801⟩,⟨Z615,(R Z1498 u125 125),(R (R Z2645 u119 119) u123 123),Z3965⟩,⟨Z814,(R u98 Z1826 98),(R u128 (R u126 Z3215 126) 128),Z814⟩,⟨Z1076,Z2041,Z3579,Z1076⟩⟩,⟨⟨Z399,(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3848⟩,⟨Z647,(R Z1547 u96 96),(R Z2726 u55 55),Z4038⟩,⟨(R (R Z941 u3 3) u17 17),(R Z1875 u33 33),Z3325,(R (R Z941 u3 3) u17 17)⟩,⟨(R u82 Z1115 82),(R (R Z2115 u73 73) u97 97),Z3635,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u32 Z1184 32),Z2174,Z3722⟩,⟨Z513,(R u32 Z1399 32),(R u63 (R u48 Z2392 48) 63),Z3902⟩,⟨Z749,(R u98 Z1739 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4119⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),Z3462,(R u82 Z997 82)⟩⟩,⟨⟨Z262,Z1236,(R u48 Z2224 48),Z3764⟩,⟨(R u67 Z556 67),Z1468,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3934⟩,⟨(R u48 Z786 48),Z1789,(R (R (R Z2991 u50 50) u60 60) u62 62),(R u48 Z786 48)⟩,⟨Z1039,(R (R Z2009 u111 111) u119 119),Z3524,Z1039⟩⟩,⟨⟨(R u67 Z333 67),(R u18 Z1290 18),Z2286,Z3810⟩,⟨Z619,(R u32 Z1502 32),(R u56 Z2654 56),Z3975⟩,⟨(R u18 Z890 18),(R u98 Z1837 98),(R u126 (R Z3228 u125 125) 126),(R u18 Z890 18)⟩,⟨(R u18 Z1087 18),Z2064,Z3594,(R u18 Z1087 18)⟩⟩,⟨⟨Z403,Z1349,Z2329,Z3866⟩,⟨(R (R Z666 u69 69) u73 73),(R u63 (R u32 Z1563 32) 63),Z2745,Z4045⟩,⟨(R u67 Z951 67),Z1886,Z3333,(R u67 Z951 67)⟩,⟨Z1129,(R u34 Z2122 34),Z3644,Z1129⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u56 Z1192 56),(R Z2193 u59 59),Z3735⟩,⟨Z522,Z1428,(R u63 Z2399 63),Z3912⟩,⟨(R Z771 u95 95),Z1752,(R Z2934 u59 59),Z4128⟩,⟨(R u82 Z1008 82),(R u98 Z1943 98),Z3467,(R u82 Z1008 82)⟩⟩,⟨⟨Z303,Z1251,Z2253,Z3774⟩,⟨Z565,Z1473,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3943⟩,⟨(R u32 Z791 32),Z1799,(R u63 Z3135 63),(R u32 Z791 32)⟩,⟨(R Z1048 u17 17),(R u56 Z2014 56),Z3540,(R Z1048 u17 17)⟩⟩,⟨⟨(R u67 Z344 67),(R u18 Z1303 18),Z2298,Z3829⟩,⟨Z630,(R Z1525 u62 62),(R (R (R Z2699 u114 114) u120 120) u124 124),Z4017⟩,⟨(R u82 Z910 82),(R u98 Z1841 98),(R (R u63 (R (R Z3247 u55 55) u59 59) 63) u64 64),(R u82 Z910 82)⟩,⟨(R u18 Z1094 18),Z2080,Z3613,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1367 u59 59),(R u48 Z2342 48),Z3880⟩,⟨Z681,(R u63 Z1573 63),(R (R Z2752 u119 119) u125 125),Z4055⟩,⟨Z961,(R (R Z1903 u69 69) u97 97),Z3341,Z961⟩,⟨(R Z1153 u55 55),(R u34 Z2132 34),Z3665,(R Z1153 u55 55)⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),(R u56 (R u32 Z1202 32) 56),Z2200,Z3745⟩,⟨Z531,(R (R Z1446 u96 96) u124 124),(R (R u48 Z2456 48) u64 64),Z3918⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1769 u3 3) u33 33),Z2947,(R (R Z4160 u60 60) u124 124)⟩,⟨(R u82 Z1012 82),(R Z1982 u55 55),Z3493,(R u82 Z1012 82)⟩⟩,⟨⟨Z314,Z1262,(R (R Z2274 u112 112) u124 124),Z3792⟩,⟨Z590,Z1490,(R (R Z2616 u55 55) u59 59),Z3955⟩,⟨(R u48 (R u32 Z797 32) 48),(R u34 Z1810 34),(R u63 Z3139 63),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1064,(R u56 Z2021 56),Z3560,Z1064⟩⟩,⟨⟨Z353,(R u82 Z1322 82),Z2307,Z3835⟩,⟨Z634,(R u126 Z1535 126),Z2719,Z4024⟩,⟨Z924,Z1866,Z3320,Z924⟩,⟨(R u82 Z1108 82),Z2096,Z3619,(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z424 1),(R Z1388 u95 95),(R u126 Z2363 126),Z3884⟩,⟨Z698,(R (R u32 Z1628 32) u64 64),Z2763,Z4103⟩,⟨(R u18 Z972 18),(R u34 Z1911 34),Z3395,(R u18 Z972 18)⟩,⟨Z1158,(R u98 Z2152 98),Z3684,Z1158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
