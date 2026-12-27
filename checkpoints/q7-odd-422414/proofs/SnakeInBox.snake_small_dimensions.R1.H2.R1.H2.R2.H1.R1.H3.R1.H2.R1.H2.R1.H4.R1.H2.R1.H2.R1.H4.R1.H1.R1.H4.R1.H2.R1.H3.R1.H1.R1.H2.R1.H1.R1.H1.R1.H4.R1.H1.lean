import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3457393) (lf 155655) (lf 155655)) (lf 123705863905425) (lf 864793395251757214) (lf 108807751488355205487820872)) (node (node (lf 17043571204103) (lf 102265050841116) (lf 17043571204103) (lf 17043571204103)) (lf 129205167022219) (lf 6241755211) (lf 132506990739632)) (node (node (lf 30238650343447) (lf 15436464230) (lf 30238650343447) (lf 30238650343447)) (lf 63225878470707) (lf 16443416725) (lf 139104127525053)) (node (node (lf 6862900449933387776138) (lf 131956025983066) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 136901614297269) (lf 123709890977949) (lf 3522875))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (lf 10773348927599370633250) (lf 680003) (lf 7315742795)) (node (node (lf 26939175854093) (lf 102265185058846) (lf 26939175854093) (lf 26939175854093)) (lf 11611234445) (lf 1622158) (lf 134156727894194)) (node (node (lf 118209782145171) (lf 133053121708086) (lf 118209782145171) (lf 118209782145171)) (lf 4094074931) (lf 66526426882133) (lf 3482023)) (node (node (lf 8117288054694580748428) (lf 16912449637) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1414163272303001626) (lf 9298167940976811278492) (lf 3293511))) (node (node (node (lf 110512261243017) (lf 105562780467216) (lf 110512261243017) (lf 110512261243017)) (lf 127005338427527) (lf 15503909063) (lf 68726792478765)) (node (node (lf 1543675923) (lf 12215148598) (lf 1543675923) (lf 1543675923)) (lf 11745452175) (lf 102157552558725185994768402) (lf 136905641320629)) (node (node (lf 828750302635278484) (lf 117660629778496) (lf 828750302635278484) (lf 828750302635278484)) (lf 9002857885867424759956) (lf 51133398278171) (lf 3408159)) (node (lf 1318945) (lf 68723839311931) (lf 106993846205060452603936802) (lf 3539287))) (node (node (node (lf 10403045515) (lf 102264782405656) (lf 10403045515) (lf 10403045515)) (lf 15637749927) (lf 15638012041) (lf 1135039063399170220)) (node (node (lf 14161240211) (lf 16107044899) (lf 14161240211) (lf 14161240211)) (lf 132504104607919) (lf 1089990970819895442) (lf 1693419988130136120)) (node (node (lf 50031738707987) (lf 16241279043) (lf 50031738707987) (lf 50031738707987)) (lf 12282290327) (lf 68725987057755) (lf 3326251)) (node (lf 53330676293661) (lf 139101174472877) (lf 6913024039) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (lf 8265006124671624773776) (lf 11806208974138999439392) (lf 132506789404841)) (node (node (lf 96216999387271) (lf 119857237147676) (lf 96216999387271) (lf 96216999387271)) (lf 1417261) (lf 5436448781) (lf 1990771)) (node (node (lf 47830836371475) (lf 16644423800) (lf 47830836371475) (lf 47830836371475)) (lf 133602945179827) (lf 47834326425623) (lf 139104060407996)) (node (node (lf 33537319477261) (lf 15033213024) (lf 33537319477261) (lf 33537319477261)) (lf 106115288703129) (lf 121510733389981) (lf 3440961))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (lf 1417385) (lf 11953940565911115726914) (lf 7181262891)) (node (node (lf 44533509398537) (lf 119857371365406) (lf 44533509398537) (lf 44533509398537)) (lf 15906250925) (lf 62128917192777) (lf 68727597867123)) (node (node (lf 6715326495144419672198) (lf 12482797626) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094074901) (lf 66526426882121) (lf 3211535)) (node (node (lf 8117414157133615890572) (lf 136354877866086) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12685107371) (lf 53332555800657) (lf 3244363))) (node (node (node (lf 1138699) (lf 123154966773776) (lf 1138699) (lf 1138699)) (lf 1384489) (lf 1035945575462789254) (lf 110016382146554406048989228)) (node (node (lf 5570224147) (lf 12886237248) (lf 5570224147) (lf 5570224147)) (lf 35737416605713) (lf 133605092925651) (lf 139104933028053)) (node (node (lf 1269787) (lf 126456722931776) (lf 1269787) (lf 1269787)) (lf 30239992635415) (lf 1558295504352788506) (lf 3178789)) (node (lf 53328528793629) (lf 68723570860061) (lf 133056612294818) (lf 3440987))) (node (node (node (lf 13624369291) (lf 119856968712216) (lf 13624369291) (lf 13624369291)) (lf 15637881001) (lf 12175328511995280900106) (lf 201218144944230)) (node (node (lf 46731190542357) (lf 16643981347) (lf 46731190542357) (lf 46731190542357)) (lf 132503030833297) (lf 7852433491) (lf 136905574121656)) (node (node (lf 120407194837147) (lf 123159664394326) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136309) (lf 51133398229021) (lf 3277107)) (node (lf 53330676293649) (lf 7084401006900703232156) (lf 128108608413863) (lf 3309923)))) (node (node (node (node (lf 89070240874630) (lf 3342709) (lf 89070240874630) (lf 89070240874630)) (lf 417827) (lf 1441187618644951072) (lf 136905372803241)) (node (node (lf 10671480971) (lf 131951865233436) (lf 10671480971) (lf 10671480971)) (lf 7315234859) (lf 14832738507) (lf 1666395641519816754)) (node (node (lf 47832446984199) (lf 12214362166) (lf 47832446984199) (lf 47832446984199)) (lf 133602945163411) (lf 1540278906820018198) (lf 3195139)) (node (node (lf 121506840682651) (lf 133055940280416) (lf 121506840682651) (lf 121506840682651)) (lf 136902151184553) (lf 139103322218701) (lf 3178821))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (lf 1368103) (lf 14228750536) (lf 129207851638955)) (node (node (lf 97317584773263) (lf 128653464518686) (lf 97317584773263) (lf 97317584773263)) (lf 8707709976289488486540) (lf 1728595) (lf 68727329415221)) (node (node (lf 48932092846103) (lf 12483076154) (lf 48932092846103) (lf 48932092846103)) (lf 12148170901) (lf 53332287332377) (lf 3375385)) (node (node (lf 1288047087694594062) (lf 136355146301546) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 12550824091) (lf 1585320401323098144) (lf 3162451))) (node (node (node (lf 2885804043) (lf 133050571571216) (lf 2885804043) (lf 2885804043)) (lf 3825606697) (lf 7047028807) (lf 139104127639757)) (node (node (lf 10134659219) (lf 14630469667) (lf 10134659219) (lf 10134659219)) (lf 62126769446929) (lf 133604958691475) (lf 1135043461982863540)) (node (node (lf 50029725442067) (lf 136352327729216) (lf 50029725442067) (lf 50029725442067)) (lf 1396146674501730326) (lf 120960977617098) (lf 3309861)) (node (lf 35736342749201) (lf 68723839311901) (lf 958565) (lf 3244381))) (node (node (node (lf 42333143965709) (lf 131951596797976) (lf 42333143965709) (lf 42333143965709)) (lf 58827831877675) (lf 129207314784459) (lf 7584194609)) (node (node (lf 99516071190675) (lf 12215238710) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607889) (lf 7852499029) (lf 68727329235005)) (node (node (lf 120407060603019) (lf 131955757547606) (lf 120407060603019) (lf 120407060603019)) (lf 66524279136297) (lf 68725987057741) (lf 3424567)) (node (lf 123708011454623) (lf 1581231) (lf 1044962122311188646) (lf 3178861)))) (node (node (node (node (lf 1543626759) (lf 3424633) (lf 1543626759) (lf 1543626759)) (lf 1466531) (lf 12953460897) (lf 1117020816129196200)) (node (node (lf 11745353871) (lf 10603487262) (lf 11745353871) (lf 11745353871)) (lf 7315365933) (lf 15906480269) (lf 134706483716275)) (node (node (lf 118208171548823) (lf 12214640694) (lf 118208171548823) (lf 118208171548823)) (lf 8929061900174174208146) (lf 14430126230) (lf 3293443)) (node (node (lf 103914386137229) (lf 15704342629) (lf 103914386137229) (lf 103914386137229)) (lf 1531963) (lf 139103053652125) (lf 3293509))) (node (node (node (lf 7305658333200028598407) (lf 10939924496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005338443943) (lf 14430052551) (lf 129758144315562)) (node (node (lf 792721505079378060) (lf 138549069316126) (lf 792721505079378060) (lf 792721505079378060)) (lf 11879702695) (lf 63228026216531) (lf 112434676543674628493180980)) (node (node (lf 101715094446217) (lf 133053390143546) (lf 101715094446217) (lf 101715094446217)) (lf 16443187381) (lf 66526963769369) (lf 3391773)) (node (node (lf 10805829775) (lf 138554572243056) (lf 10805829775) (lf 10805829775)) (lf 1548349) (lf 15101296800) (lf 3408215))) (node (node (node (lf 5033517067) (lf 86871619387416) (lf 5033517067) (lf 5033517067)) (lf 89464347826477860678582280) (lf 7047159881) (lf 139104396091565)) (node (node (lf 10403111059) (lf 15435874339) (lf 10403111059) (lf 10403111059)) (lf 132503030849709) (lf 133605361344659) (lf 2039929)) (node (node (lf 50029859659795) (lf 15033172035) (lf 50029859659795) (lf 50029859659795)) (lf 12416639143) (lf 120410617757850) (lf 3309863)) (node (lf 35736342732825) (lf 139100906021021) (lf 7047274567) (lf 3440993))) (node (node (node (lf 918828891648401546) (lf 86871887822876) (lf 918828891648401546) (lf 918828891648401546)) (lf 129205167038635) (lf 129207314768011) (lf 13577312604388730732592)) (node (node (lf 117110136348821) (lf 14362722390) (lf 117110136348821) (lf 117110136348821)) (lf 32439284441139) (lf 16443416787) (lf 1711436585126035516)) (node (node (lf 102815008776331) (lf 123159932829786) (lf 102815008776331) (lf 102815008776331)) (lf 66524816023593) (lf 105181121517887267174711324) (lf 3359035)) (node (lf 106113677893777) (lf 1532063) (lf 66528037642343) (lf 3162479))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3359091) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123708011454617) (lf 1581121) (lf 108807456308923179341512744)) (node (node (lf 1215980696489771014) (lf 105563585773596) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 6862972516324592599178) (lf 7315497035) (lf 16175169712)) (node (node (lf 47830836387863) (lf 15704899690) (lf 47830836387863) (lf 47830836387863)) (lf 63225610002451) (lf 1098999269653364884) (lf 139104597410012)) (node (node (lf 8043492070650799079562) (lf 133055537627226) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 136902151184567) (lf 139103053766869) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (lf 1384611) (lf 811075) (lf 7315742763)) (node (node (lf 44531361898505) (lf 105563719991326) (lf 44531361898505) (lf 44531361898505)) (lf 15906218155) (lf 13557612686) (lf 134156727763122)) (node (node (lf 118208171532423) (lf 136351656640566) (lf 118208171532423) (lf 118208171532423)) (lf 7852171315) (lf 53332287348809) (lf 3514795)) (node (node (lf 8117414157133615939732) (lf 128658296356966) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1414163272302936090) (lf 9298154428528259072156) (lf 3342663))) (node (node (node (lf 756688309946753158) (lf 9664225296) (lf 756688309946753158) (lf 756688309946753158)) (lf 127005875298439) (lf 14430036103) (lf 68727060930637)) (node (node (lf 1812111379) (lf 12482723875) (lf 1812111379) (lf 1812111379)) (lf 11745419407) (lf 102158438002440724053245970) (lf 139104664576213)) (node (node (lf 828746454143238280) (lf 119859653066816) (lf 828746454143238280) (lf 828746454143238280)) (lf 1499191) (lf 1558296054712647754) (lf 3440927)) (node (lf 18144022470681) (lf 68723570860085) (lf 133606435250403) (lf 3293529))) (node (node (node (lf 11476787339) (lf 105563317338136) (lf 11476787339) (lf 11476787339)) (lf 12416589993) (lf 127556839325832) (lf 925803)) (node (node (lf 14161436819) (lf 16107462768) (lf 14161436819) (lf 14161436819)) (lf 132503030849681) (lf 1744981) (lf 1693419987324829752)) (node (node (lf 50031738707979) (lf 16643981379) (lf 50031738707979) (lf 50031738707979)) (lf 828762948696850582) (lf 53332555816989) (lf 3211569)) (node (lf 35736342700049) (lf 139101174472861) (lf 6912794663) (lf 3162467)))) (node (node (node (node (lf 1204363) (lf 3539315) (lf 1204363) (lf 1204363)) (lf 8265006124671624741008) (lf 1441187618913452080) (lf 136904835915977)) (node (node (lf 9731956871) (lf 123155772080156) (lf 9731956871) (lf 9731956871)) (lf 3288703019) (lf 7315628109) (lf 64329148555315)) (node (node (lf 30238650327047) (lf 16912859260) (lf 30238650327047) (lf 30238650327047)) (lf 133603213615283) (lf 1540279456911474758) (lf 1139544861982818492)) (node (node (lf 85837127537679366701088780) (lf 126458870415456) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 136902151184565) (lf 139103053766813) (lf 3506497))) (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (lf 1482921) (lf 1679561) (lf 130307900334283)) (node (node (lf 79724190736521) (lf 123155906297886) (lf 79724190736521) (lf 79724190736521)) (lf 12684992653) (lf 53331750363153) (lf 66528306159701)) (node (node (lf 7896026205551422750854) (lf 117660227125306) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 7852236853) (lf 48934106505241) (lf 3244303)) (node (node (lf 1302559) (lf 138553901154406) (lf 1302559) (lf 1302559)) (lf 12685107355) (lf 53332555800609) (lf 3342667))) (node (node (node (lf 1006739467) (lf 126453501706256) (lf 1006739467) (lf 1006739467)) (lf 3288670247) (lf 1646665) (lf 139104396091627)) (node (node (lf 3422773267) (lf 1335363) (lf 3422773267) (lf 3422773267)) (lf 62126769446957) (lf 118211795902611) (lf 139104933028021)) (node (node (lf 32437673631771) (lf 128655746220096) (lf 32437673631771) (lf 32437673631771)) (lf 11437233557518980268054) (lf 121510733439179) (lf 3195173)) (node (lf 18144022437905) (lf 68723839311925) (lf 827491) (lf 3473755))) (node (node (node (lf 13624500363) (lf 123155503644696) (lf 13624500363) (lf 13624500363)) (lf 15637749897) (lf 14698520779) (lf 1974385)) (node (node (lf 10182981059645284720658) (lf 16644333688) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 106114751733905) (lf 6241853525) (lf 16712106168)) (node (node (lf 102814874558611) (lf 14362124374) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558569) (lf 68725718605853) (lf 3309875)) (node (lf 123705863954589) (lf 9298023808194401697964) (lf 127008828350631) (lf 3342691)))) (node (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (lf 811043) (lf 12953559217) (lf 132506789159081)) (node (node (lf 11745222795) (lf 133051376877596) (lf 11745222795) (lf 11745222795)) (lf 4094042157) (lf 15906480331) (lf 1666395641519685682)) (node (node (lf 87421443301523) (lf 117659958689846) (lf 87421443301523) (lf 87421443301523)) (lf 133603213598867) (lf 118211661586583) (lf 3227907)) (node (node (lf 86322065875085) (lf 136354475212896) (lf 86322065875085) (lf 86322065875085)) (lf 136902151184537) (lf 123709890863261) (lf 3195205))) (node (node (node (lf 11208417415) (lf 83572547584016) (lf 11208417415) (lf 11208417415)) (lf 56628540153895) (lf 1630279) (lf 129758144512202)) (node (node (lf 97317584773261) (lf 131951999451166) (lf 97317584773261) (lf 97317584773261)) (lf 97318524510375) (lf 50033618231379) (lf 68727597867093)) (node (node (lf 84628054144109948558278664) (lf 126456320278586) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 16443154611) (lf 66526426865689) (lf 3424537)) (node (node (lf 1288047087694561294) (lf 138554169589866) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 12550758555) (lf 1585320401323032608) (lf 3293523))) (node (node (node (lf 5033287691) (lf 136349106503696) (lf 5033287691) (lf 5033287691)) (lf 3288670217) (lf 5973352521) (lf 139104127639725)) (node (node (lf 10403094675) (lf 14631067738) (lf 10403094675) (lf 10403094675)) (lf 11216124826914660876304) (lf 133605361377491) (lf 1117027414004367540)) (node (node (lf 32437539397643) (lf 138551351017536) (lf 32437539397643) (lf 32437539397643)) (lf 1396146124410372118) (lf 990912328639266970) (lf 3326245)) (node (lf 53328528793617) (lf 139101174472891) (lf 1892455) (lf 3318163))) (node (node (node (lf 86321394720907) (lf 133051108442136) (lf 86321394720907) (lf 86321394720907)) (lf 58827831861259) (lf 15772377291) (lf 7584161873)) (node (node (lf 117108257235091) (lf 12483674170) (lf 117108257235091) (lf 117108257235091)) (lf 7084346957107568115856) (lf 6241820693) (lf 1711436585663037532)) (node (node (lf 120409073885339) (lf 133055269191766) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136281) (lf 53332555702301) (lf 3506487)) (node (lf 88521223381137) (lf 1581215) (lf 127558852591782) (lf 3244397)))) (node (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (lf 1859747) (lf 869298094524989600) (lf 1117024664621220008)) (node (node (lf 6420178585566483398790) (lf 10940039198) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 7315234829) (lf 13624729743) (lf 134706483585203)) (node (node (lf 118207768879239) (lf 126456051843126) (lf 118207768879239) (lf 118207768879239)) (lf 8929061901273685835922) (lf 14430027926) (lf 3326211)) (node (node (lf 121506572181645) (lf 16107044965) (lf 121506572181645) (lf 121506572181645)) (lf 33539064487979) (lf 9298167940976811344076) (lf 3342661))) (node (node (node (lf 84122371432583) (lf 11678122000) (lf 84122371432583) (lf 84122371432583)) (lf 127005875314855) (lf 15503794375) (lf 129207784521898)) (node (node (lf 792721505079378056) (lf 1425443) (lf 792721505079378056) (lf 792721505079378056)) (lf 97318524477583) (lf 50033618214931) (lf 112434676557187076642734132)) (node (node (lf 101715631349897) (lf 136351925076026) (lf 101715631349897) (lf 101715631349897)) (lf 12685058197) (lf 66526426767385) (lf 3490077)) (node (node (lf 10671579279) (lf 136355683172466) (lf 10671579279) (lf 10671579279)) (lf 35738222026805) (lf 15101296800) (lf 3424599))) (node (node (node (lf 9597722763) (lf 10939990040) (lf 9597722763) (lf 9597722763)) (lf 11879653543) (lf 7047028745) (lf 132507057627309)) (node (node (lf 12013723795) (lf 15436374118) (lf 12013723795) (lf 12013723795)) (lf 97318524493969) (lf 1089990970954121427) (lf 66528305946681)) (node (node (lf 32437673615371) (lf 15435874371) (lf 32437673615371) (lf 32437673615371)) (lf 12282388647) (lf 1810525) (lf 3424553)) (node (lf 53328528777241) (lf 106115557138589) (lf 7047274535) (lf 3473761))) (node (node (node (lf 918828892453707914) (lf 10940022812) (lf 918828892453707914) (lf 918828892453707914)) (lf 129204227498123) (lf 1053962173263995018) (lf 132507057856689)) (node (node (lf 954862087519248530) (lf 14631157850) (lf 954862087519248530) (lf 954862087519248530)) (lf 63225610018867) (lf 14295916693) (lf 139104664527069)) (node (node (lf 120407194820747) (lf 14630559834) (lf 120407194820747) (lf 120407194820747)) (lf 66524816023577) (lf 123709890978005) (lf 3391803)) (node (lf 123705863938193) (lf 1499311) (lf 66527500755017) (lf 3211631))))) (node (node (node (node (node (lf 1138823) (lf 3391859) (lf 1138823) (lf 1138823)) (lf 123708011454609) (lf 35738222010417) (lf 136905372803303)) (node (node (lf 87420906365067) (lf 10469531676) (lf 87420906365067) (lf 87420906365067)) (lf 8633859947400709554314) (lf 6241787981) (lf 16175136944)) (node (node (lf 47832447000599) (lf 16107552880) (lf 47832447000599) (lf 47832447000599)) (lf 92487031301390908245950482) (lf 1761367) (lf 139104597409980)) (node (node (lf 8043618172539877081226) (lf 136354072559706) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 136901614297257) (lf 121510733455517) (lf 3375425))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9597689991) (lf 9597689991)) (lf 1417379) (lf 630857) (lf 59930564976683)) (node (node (lf 44533509398543) (lf 10603749406) (lf 44533509398543) (lf 44533509398543)) (lf 12685025453) (lf 62128917192781) (lf 133605831098546)) (node (node (lf 118209782210711) (lf 138550679928886) (lf 118209782210711) (lf 118209782210711)) (lf 3825639445) (lf 66526963769431) (lf 3547567)) (node (node (lf 8117414157133615939724) (lf 131956831289446) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1414162721943142426) (lf 9298167940976408625308) (lf 3162443))) (node (node (node (lf 900812294115631238) (lf 117657408552976) (lf 900812294115631238) (lf 900812294115631238)) (lf 6715398561535624495238) (lf 15503777927) (lf 68727060930605)) (node (node (lf 3422724115) (lf 12483584058) (lf 3422724115) (lf 3422724115)) (lf 792729753094504590) (lf 102158438020455122562727954) (lf 139104664576181)) (node (node (lf 828750302635278472) (lf 123158187999296) (lf 828750302635278472) (lf 828750302635278472)) (lf 31339772796951) (lf 1558296054712647706) (lf 3490079)) (node (lf 18144022470673) (lf 33539064438813) (lf 128658297348258) (lf 3359067))) (node (node (node (lf 13624270987) (lf 10201096216) (lf 13624270987) (lf 13624270987)) (lf 11879653513) (lf 1663051) (lf 925799)) (node (node (lf 7748434236364146507923) (lf 16241279011) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766673) (lf 5973385299) (lf 136905641238713)) (node (node (lf 87421711769747) (lf 16912449603) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 68725718605909) (lf 3244337)) (node (lf 53328528744465) (lf 139100905971869) (lf 128108608643271) (lf 3195235)))) (node (node (node (node (lf 1335435) (lf 3277173) (lf 1335435) (lf 1335435)) (lf 319523) (lf 1441187618913452064) (lf 136904835915945)) (node (node (lf 10671497359) (lf 126454307012636) (lf 10671497359) (lf 10671497359)) (lf 4094009387) (lf 7315496973) (lf 64329148424243)) (node (node (lf 47830836371463) (lf 102266795671606) (lf 47830836371463) (lf 47830836371463)) (lf 133602810945683) (lf 1540279456911474710) (lf 3162371)) (node (node (lf 85837127663781805736280084) (lf 128657893703776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614280857) (lf 139103322218709) (lf 3522881))) (node (node (node (lf 10134610055) (lf 3506557) (lf 10134610055) (lf 10134610055)) (lf 1482925) (lf 1745097) (lf 130307900334251)) (node (node (lf 97316511015053) (lf 10604027934) (lf 97316511015053) (lf 97316511015053)) (lf 15906349229) (lf 62128917192721) (lf 66528306159669)) (node (node (lf 1253401) (lf 119859250413626) (lf 1253401) (lf 1253401)) (lf 12416622771) (lf 66526426882073) (lf 3178773)) (node (node (lf 18144022454295) (lf 131957099724906) (lf 18144022454295) (lf 18144022454295)) (lf 103916399648939) (lf 53332287299617) (lf 3375437))) (node (node (node (lf 2885787659) (lf 128652524994576) (lf 2885787659) (lf 2885787659)) (lf 3825541159) (lf 5436416071) (lf 132507057873101)) (node (node (lf 5570256915) (lf 14362001443) (lf 5570256915) (lf 5570256915)) (lf 35737416572945) (lf 133605361361107) (lf 136905641074869)) (node (node (lf 50029859676187) (lf 131954281152576) (lf 50029859676187) (lf 50029859676187)) (lf 1396146674501828646) (lf 121510733439131) (lf 3227941)) (node (lf 35736342749209) (lf 35738221912093) (lf 860261) (lf 3490139))) (node (node (node (lf 7453250302387237781643) (lf 126454038577176) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8560118009301034123400) (lf 15772262603) (lf 7584194665)) (node (node (lf 10182981059645553156114) (lf 16912449571) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132504104607913) (lf 7852466261) (lf 16712007864)) (node (node (lf 120407060603027) (lf 126458199326806) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558553) (lf 68725987057749) (lf 3359031)) (node (lf 123705863954585) (lf 1581243) (lf 127558852821190) (lf 3178857)))) (node (node (node (node (lf 1006706695) (lf 3375481) (lf 1006706695) (lf 1006706695)) (lf 1368227) (lf 12953526449) (lf 136904835670185)) (node (node (lf 10671480967) (lf 136349911810076) (lf 10671480967) (lf 10671480967)) (lf 3288702989) (lf 13758980237) (lf 1666395090623021106)) (node (node (lf 118207768879251) (lf 119858981978166) (lf 118207768879251) (lf 118207768879251)) (lf 6863008549520194945170) (lf 14430126278) (lf 3260675)) (node (node (lf 103914386186389) (lf 138553498501216) (lf 103914386186389) (lf 103914386186389)) (lf 136901614182553) (lf 139103322218653) (lf 3227973))) (node (node (node (lf 13355901063) (lf 85771570872336) (lf 13355901063) (lf 13355901063)) (lf 56628540137479) (lf 56630687883271) (lf 129758144512170)) (node (node (lf 6493974569610265067656) (lf 133051511095326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702699) (lf 63227757764691) (lf 68727597867061)) (node (node (lf 84628054252200188107210772) (lf 128655343566906) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12685090997) (lf 66526963769417) (lf 3490073)) (node (node (lf 1288046537603203086) (lf 133057014022256) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 102816351084699) (lf 1585320401054597152) (lf 3342675))) (node (node (node (lf 2885902347) (lf 138548129792016) (lf 2885902347) (lf 2885902347)) (lf 7046832169) (lf 7047094345) (lf 130307900154029)) (node (node (lf 12013707411) (lf 15033172003) (lf 12013707411) (lf 12013707411)) (lf 106114751783085) (lf 120410953375891) (lf 1135041812513849524)) (node (node (lf 50031738724379) (lf 14362001475) (lf 50031738724379) (lf 50031738724379)) (lf 12416639155) (lf 120960977617050) (lf 3162407)) (node (lf 53330676293663) (lf 139100906021045) (lf 7047274595) (lf 3375457))) (node (node (node (lf 95118293082253) (lf 136349643374616) (lf 95118293082253) (lf 95118293082253)) (lf 10994736873683535806474) (lf 14698504331) (lf 7584161841)) (node (node (lf 99516339658901) (lf 12886327360) (lf 99516339658901) (lf 99516339658901)) (lf 8855301943827363070096) (lf 7852433429) (lf 1711436585663037500)) (node (node (lf 102815008776339) (lf 136353804124246) (lf 102815008776339) (lf 102815008776339)) (lf 35737953542169) (lf 68725987057693) (lf 3522871)) (node (lf 106113677893785) (lf 1532087) (lf 127008761233574) (lf 3309933)))) (node (node (node (node (lf 4764852231) (lf 3506553) (lf 4764852231) (lf 4764852231)) (lf 368681) (lf 581699) (lf 1925227)) (node (node (lf 1187857) (lf 11678236702) (lf 1187857) (lf 1187857)) (lf 11879686315) (lf 1654982) (lf 133605898215603)) (node (node (lf 118209782161559) (lf 128655075131446) (lf 118209782161559) (lf 118209782161559)) (lf 1482805) (lf 118211594469526) (lf 3350935)) (node (node (lf 121508719730837) (lf 16241279077) (lf 121508719730837) (lf 121508719730837)) (lf 33539064487963) (lf 8265136760400524181660) (lf 3162439))) (node (node (node (lf 92919001391241) (lf 100065222246416) (lf 92919001391241) (lf 92919001391241)) (lf 127004935774343) (lf 13490512007) (lf 1941613)) (node (node (lf 792721505079361672) (lf 1425571) (lf 792721505079361672) (lf 792721505079361672)) (lf 11879702671) (lf 63227757748243) (lf 139104933028083)) (node (node (lf 6789122479188201341064) (lf 138550948364346) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16443220149) (lf 103972048106303450790821912) (lf 3522845)) (node (node (lf 10671546511) (lf 138554706460786) (lf 10671546511) (lf 10671546511)) (lf 35738222026797) (lf 1843360) (lf 3473751))) (node (node (node (lf 10403029131) (lf 11678187544) (lf 10403029131) (lf 10403029131)) (lf 12416524455) (lf 15638012103) (lf 1080994218401956012)) (node (node (lf 14161207443) (lf 15704342563) (lf 14161207443) (lf 14161207443)) (lf 132503030849705) (lf 981902380739747986) (lf 1693419988130267224)) (node (node (lf 50029859659787) (lf 15704342595) (lf 50029859659787) (lf 50029859659787)) (lf 12282388631) (lf 53332555817045) (lf 3244331)) (node (lf 35736342732817) (lf 139101174472885) (lf 57731273252903) (lf 3490145))) (node (node (node (lf 1171471) (lf 11678220316) (lf 1171471) (lf 1171471)) (lf 129205167055019) (lf 1679437) (lf 16175169768)) (node (node (lf 1237015) (lf 15033811040) (lf 1237015) (lf 1237015)) (lf 63225878454323) (lf 16443482325) (lf 139104664527037)) (node (node (lf 120409073868947) (lf 126458467762266) (lf 120409073868947) (lf 120409073868947)) (lf 94300641436780481642561560) (lf 123709890977997) (lf 3440955)) (node (lf 123708011454621) (lf 1499295) (lf 66527500754985) (lf 3244399))))) (node (node (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (lf 7084274890716363292816) (lf 35738221944865) (lf 132506789404873)) (node (node (lf 9731956875) (lf 117658213859356) (lf 9731956875) (lf 9731956875)) (lf 8633913990596238000266) (lf 7315529805) (lf 132506990739632)) (node (node (lf 30238650327059) (lf 16241770610) (lf 30238650327059) (lf 30238650327059)) (lf 92487031319405306755432466) (lf 48934106587159) (lf 139104597278908)) (node (node (lf 1286173) (lf 138553095848026) (lf 1286173) (lf 1286173)) (lf 136901614297241) (lf 139103053766861) (lf 3408193))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (lf 1482915) (lf 696393) (lf 7181459499)) (node (node (lf 44531361882121) (lf 117658348077086) (lf 44531361882121) (lf 44531361882121)) (lf 11879686285) (lf 53331750395921) (lf 2007157)) (node (node (lf 118209782145159) (lf 105565599039546) (lf 118209782145159) (lf 118209782145159)) (lf 7852204085) (lf 53332287348761) (lf 3383707)) (node (node (lf 8117414155484147122316) (lf 133056342933606) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12685107379) (lf 1843297) (lf 3195211))) (node (node (node (lf 900812294652502150) (lf 119856431841296) (lf 900812294652502150) (lf 900812294652502150)) (lf 8486322021408760414342) (lf 127008023044231) (lf 68726792233005)) (node (node (lf 1812127763) (lf 12885426211) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 120410953392339) (lf 134706483601589)) (node (node (lf 828750302635262088) (lf 12885729344) (lf 828750302635262088) (lf 828750302635262088)) (lf 31339772698647) (lf 1558296054712582170) (lf 3522847)) (node (lf 35736342749213) (lf 68723570860077) (lf 133056343859362) (lf 3391835))) (node (node (node (lf 11476885643) (lf 117657945423896) (lf 11476885643) (lf 11476885643)) (lf 15637815465) (lf 12175328519691929477186) (lf 876647)) (node (node (lf 15944596496403) (lf 16241680498) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607917) (lf 6241820755) (lf 16712106216)) (node (node (lf 87421711769739) (lf 119861129461846) (lf 87421711769739) (lf 87421711769739)) (lf 35737953558581) (lf 68725718605901) (lf 3162419)) (node (lf 53330676293657) (lf 139100905906333) (lf 128108608643239) (lf 3228003)))) (node (node (node (node (lf 1335443) (lf 3309941) (lf 1335443) (lf 1335443)) (lf 352291) (lf 1441187618913386528) (lf 136905372803273)) (node (node (lf 11745239183) (lf 128653330300956) (lf 11745239183) (lf 11745239183)) (lf 3020251149) (lf 100344827939109294114947084) (lf 1666395641519816786)) (node (node (lf 47832447049751) (lf 105565330604086) (lf 47832447049751) (lf 47832447049751)) (lf 133603213631667) (lf 1540279456911376406) (lf 3187075)) (node (node (lf 85837127663781805736280076) (lf 131956428636256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115288604825) (lf 123709890928797) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (lf 98967590600866) (lf 1745101) (lf 130307900137643)) (node (node (lf 88520417992841) (lf 126454441230366) (lf 88520417992841) (lf 88520417992841)) (lf 15906218125) (lf 12396716465226405969936) (lf 68727329415253)) (node (node (lf 31338296188951) (lf 123157785346106) (lf 31338296188951) (lf 31338296188951)) (lf 12685058227) (lf 66526963769429) (lf 3277077)) (node (node (lf 1288047087694594070) (lf 133056611369066) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 12550824107) (lf 1585320401323098192) (lf 3211601))) (node (node (node (lf 1812062219) (lf 131951059927056) (lf 1812062219) (lf 1812062219)) (lf 7046766631) (lf 5973286983) (lf 132507057873069)) (node (node (lf 5570453523) (lf 14362632278) (lf 5570453523) (lf 5570453523)) (lf 62126769446953) (lf 120410819158163) (lf 139104664330421)) (node (node (lf 32437539397651) (lf 133053792796736) (lf 32437539397651) (lf 32437539397651)) (lf 1396146674501828630) (lf 120410684874907) (lf 3260709)) (node (lf 53328528793625) (lf 68723839311917) (lf 893029) (lf 3539291))) (node (node (node (lf 1155085) (lf 128653061865496) (lf 1155085) (lf 1155085)) (lf 1400875) (lf 13758980235) (lf 7584194641)) (node (node (lf 86321931657363) (lf 16912769148) (lf 86321931657363) (lf 86321931657363)) (lf 132503030800529) (lf 5973385237) (lf 2072701)) (node (node (lf 102814874558603) (lf 128657222615126) (lf 102814874558603) (lf 102814874558603)) (lf 66524816023607) (lf 53332555767837) (lf 3408183)) (node (lf 123705863954577) (lf 1581239) (lf 127558852821158) (lf 3211625)))) (node (node (node (node (lf 2617319431) (lf 3408249) (lf 2617319431) (lf 2617319431)) (lf 1400995) (lf 12953526433) (lf 1080992019110232232)) (node (node (lf 11745222791) (lf 138548935098396) (lf 11745222791) (lf 11745222791)) (lf 7315267629) (lf 15906611405) (lf 134706483716307)) (node (node (lf 87421443301511) (lf 123157516910646) (lf 87421443301511) (lf 87421443301511)) (lf 8929061901273753084066) (lf 118211594469526) (lf 3285391)) (node (node (lf 121508719763613) (lf 15435874405) (lf 121508719763613) (lf 121508719763613)) (lf 7084382990303170461848) (lf 139103053717661) (lf 3260741))) (node (node (node (lf 13356032135) (lf 86871082516496) (lf 13356032135) (lf 13356032135)) (lf 10847144904496058220550) (lf 12027736542807803314182) (lf 1062978719843958954)) (node (node (lf 720655664502898824) (lf 136350046027806) (lf 720655664502898824) (lf 720655664502898824)) (lf 97318524510351) (lf 63228026200147) (lf 112434528969722038816768052)) (node (node (lf 84628054252200188107210760) (lf 131953878499386) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416622741) (lf 53332287234073) (lf 3522841)) (node (node (lf 10805829783) (lf 136355548954736) (lf 10805829783) (lf 10805829783)) (lf 846779546229620890) (lf 1843420) (lf 3359063))) (node (node (node (lf 5033385995) (lf 85772107743256) (lf 5033385995) (lf 5033385995)) (lf 7046897705) (lf 5436416009) (lf 139104396091597)) (node (node (lf 14161191059) (lf 15033720928) (lf 14161191059) (lf 14161191059)) (lf 97318524526737) (lf 133605092909203) (lf 1135043461982617780)) (node (node (lf 32437673615379) (lf 14630469699) (lf 32437673615379) (lf 32437673615379)) (lf 101717107957911) (lf 120960977551514) (lf 3211559)) (node (lf 18143888220177) (lf 139100906021037) (lf 57731273482279) (lf 3408225))) (node (node (node (lf 112710479126669) (lf 138548666662936) (lf 112710479126669) (lf 112710479126669)) (lf 129204361732267) (lf 15772246155) (lf 7583965233)) (node (node (lf 117108525703317) (lf 1425475) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 14832804051) (lf 1711436585662906428)) (node (node (lf 120407194820755) (lf 138552827412566) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023605) (lf 105180088500219139439820828) (lf 3211577)) (node (lf 123705863938201) (lf 1532079) (lf 1908841) (lf 3342701)))) (node (node (node (node (lf 2617434119) (lf 3539321) (lf 2617434119) (lf 2617434119)) (lf 434221) (lf 614467) (lf 7315742819)) (node (node (lf 9346855575561) (lf 100066161770526) (lf 9346855575561) (lf 9346855575561)) (lf 12684992683) (lf 1654926) (lf 134156727894226)) (node (node (lf 118208171532435) (lf 131953610063926) (lf 118208171532435) (lf 118208171532435)) (lf 3825639475) (lf 53332287348821) (lf 3449251)) (node (node (lf 6936696433977169445004) (lf 16643981413) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1414163272303001642) (lf 9298167940976811344028) (lf 3211591))) (node (node (node (lf 110511187435657) (lf 102264245534736) (lf 110511187435657) (lf 110511187435657)) (lf 127005875364007) (lf 127008023060679) (lf 68727060930667)) (node (node (lf 1204243) (lf 12214255651) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 63228026183699) (lf 136905641320661)) (node (node (lf 720660063086346376) (lf 12885450816) (lf 720660063086346376) (lf 720660063086346376)) (lf 16443154581) (lf 1794139) (lf 3359007)) (node (node (lf 720663361889681550) (lf 138555109113976) (lf 720663361889681550) (lf 720663361889681550)) (lf 35738222026781) (lf 1859683) (lf 3490135))) (node (node (node (lf 13624254603) (lf 100065759117336) (lf 13624254603) (lf 13624254603)) (lf 11342766217) (lf 13490512009) (lf 1135037413930401964)) (node (node (lf 12013756563) (lf 15704809578) (lf 12013756563) (lf 12013756563)) (lf 106114751783057) (lf 1089988771796639890) (lf 1693419988130267192)) (node (node (lf 50031738740763) (lf 16107044931) (lf 50031738740763) (lf 50031738740763)) (lf 100617327796375) (lf 53332555817037) (lf 3309867)) (node (lf 53328528777233) (lf 106115557073053) (lf 6913024071) (lf 3514795))) (node (node (node (lf 17043571204107) (lf 100066027552796) (lf 17043571204107) (lf 17043571204107)) (lf 129204361715851) (lf 5436448843) (lf 132506990739632)) (node (node (lf 17044108140563) (lf 1425509) (lf 17044108140563) (lf 17044108140563)) (lf 32439284424723) (lf 14832803989) (lf 139104664395965)) (node (node (lf 120409073868939) (lf 128657491050586) (lf 120409073868939) (lf 120409073868939)) (lf 101717107974297) (lf 139103322218715) (lf 3506491)) (node (lf 106113677861009) (lf 1433759) (lf 66528037642313) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23d24e0c4d30a29 0x212a4e1c83b05a2 0x27163328901011e 0x271e48086651209) (w 0x1e144e4c8310e7d 0x21b24e6c1af1397 0x20c43c249cf8a72 0x263c29c887093a3)) (q (w 0x57c0d749d3936e 0x275e031809a93ab 0x1e324ecc08f093d 0x273c4c5478d8e4a) (w 0x1c8c3c549cf9352 0x20624edc7450822 0x277e3c489dd9036 0x24ba4f0c4110dbe))) (q (q (w 0x170c2f649e382be 0x279e40d87d893cb 0x1b842da89e99032 0x25f40af893293d7) (w 0x27be4e487d493db 0x1f524f8c8311029 0x20c43bc49f39062 0x20da4fbc7d513eb)) (q (w 0x1d424fcc8b3095a 0x27ee11087990fa6 0xc4400849fd8852 0x27c64f8876c93ff) (w 0x186a500c4730aa1 0xb42504a0384c2 0x11be2378430940b 0x128a3a3c7250e8d)))) (q (q (q (w 0x43c4ea4a078866 0x2242505c1d51413 0x10cc2504a0d877e 0x2846219850a941f) (w 0x9f644e827d1141 0x2692509c11b0a35 0x6c250ac6630cce 0x28660ea8a1782be)) (q (w 0x286e0ea81d11091 0x287610c83130021 0x1d243b3c8210ecd 0xd32182c221060a) (w 0x17a430c4a1f86de 0xf042054a2188ba 0x289619c86d69447 0x289e0e781010365))) (q (q (w 0x1e12514c32d0629 0x28b61cf8a2b93ea 0x28be0ea83c1081a 0x250c4a2857f12a5) (w 0x28ce325867c9463 0x18ca51ac6bd0d45 0x272c0d94a378c96 0xe241174a39881e)) (q (w 0x209c41487d69477 0xfcc1f8889c947b 0x29060fb88aa947f 0x2092521c8cf0021) (w 0x1f7c3ee4a458e4e 0x16cc524c78b148f 0x1dc638f87709497 0x16ca526ca450e7d))))) (q (q (q (q (w 0x20a43c34a4f93de 0x294e2078a51904e 0x29560b681710021 0x1f5452bc8310f89) (w 0x296e391877e94b3 0x1d043bdc8290ef5 0x296e52d87cc94bb 0x297e4628a551259)) (q (w 0x5bc469c8d30021 0x297e52f817302d6 0x42530ca571049 0x232400848ef91de) (w 0x235e46b80109193 0x1272462c8c50021 0x16342184a638882 0xe3c51d4a658b22))) (q (q (w 0x161c23585569477 0x29a6418876c94cf 0x1e12535c9df0dc1 0x29be1a88a6d94d2) (w 0x1dca538c2f70741 0x1d141a88a738e46 0x29de40d87ba94eb 0x29ee2878a798e86)) (q (w 0x205453ec8310f6d 0x2a063b8874294ff 0x25d2460c8c10021 0x2a0e4a0891306de) (w 0x248a542c5870861 0x2a1e48b89130a4a 0x209a544ca7d0fa9 0xe4c0a34a8b9052)))) (q (q (q (w 0x1c8e3918744951b 0x245c4a2836f1325 0x1ddc411874a8e8b 0x1c5c3b447778442) (w 0x8ba38bc74f060e 0x1e4421448cf919e 0x88438e8752951f 0x10a419289fa8e3b)) (q (w 0x1d4e3db850e864b 0x1baa3dbc0dd0aa9 0x292420749fb8d7a 0x2a4e06f80109523) (w 0xd4c1d0877b0edd 0x2a5e35e86a0952b 0x18d254cc0670021 0x20a43e34a9b8b86))) (q (q (w 0x128254fc7b9153b 0x1af43734aa18872 0x25c4302896c9547 0x2a9e32b8682954b) (w 0x8e4554c6090be5 0x2ab61b286ea9557 0xcec27f819d01f5 0x1274032809a81f7)) (q (w 0x29ec0d9419d8942 0x1542557c89d11f2 0x198c4584ab188ea 0x12e44be4ab39166) (w 0x225a55bc9a7156b 0x223255cc3c1077e 0x24e255dc933077e 0x242a55ec893077e)))))) (q (q (q (q (q (w 0x6ca55fc87d07a2 0x22f40084ac193b6 0x9dc32a86369587 0x132c28c463788da) (w 0x96c1308684958b 0x199c33289ac958f 0x22bc0a5888c9593 0x1c844004acb9266)) (q (w 0x241433189028e43 0x23e429289089003 0x2b3e3038462959b 0x2b4614f82ad0c71) (w 0x201a569c4450941 0x2b563be88079036 0x1e1456bc8311005 0x2b6e528840c95b3))) (q (q (w 0x1dba56ec4c70861 0x2b864028adf9052 0x2052522ca451005 0x1c7c4154ae393ea) (w 0x4238fc8190dee 0x205a40cc123023e 0x1e142064ae59516 0x2ba651583a095cf)) (q (w 0x1d24575c8210e19 0x1b7a576c2210006 0x1aac3704aef8bee 0x2bce29c86e095e3) (w 0x201257ac6a9116d 0xb1c34148059052 0x1c9c401869095ef 0x26c41b7894a9007)))) (q (q (q (w 0x2bd657a88b895f3 0x1c36387870d0005 0x1a4a387c0350941 0x27c43714afb8d52) (w 0x13dc2d24afd86a2 0xdb41b7887495ff 0x2c0e51583a29603 0x2c16478836f11e9)) (q (w 0x1e02583c36d1219 0x18f437c47258e4a 0x2bce1b98af28f03 0x20922e3c21b0b8d) (w 0x1a431d4b0993ea 0x11cc2514b0b80ce 0x18c032863a961b 0x2c461b78410961f))) (q (q (w 0x1a42589c64b0c69 0x1a9c3814b158d4e 0x1a9c1dc8706962f 0x2c6e32587029633) (w 0x1a5258ec36f1145 0x160c5424b1f8602 0xd3a590c551150b 0x45428b4b2394da)) (q (w 0x156c3538706964b 0x1c2419e8702964f 0x2cae18083a09653 0x42596c4f909bd) (w 0x19f208bc1170226 0x18f433e4b2f8c0e 0x2cce16386849663 0x1ec259ac4fd0e11))))) (q (q (q (q (w 0x2cde3c887b19042 0x2b0a3d2c8210f49 0x156259cc0950132 0x1b243834b3b88e6) (w 0x117c22e826c967b 0x2cfe4e1890484db 0x23d25a0c37312a1 0x10ec2504b4387fe)) (q (w 0x2d1e21c851a968b 0x10c45a4c4f70b6d 0x2d365a385191697 0x128a5a7c4d30ab1) (w 0x18424f4b518882 0x2d5621c843096a7 0x220a5abc57d0861 0x26424f4b598792))) (q (q (w 0x2d7621c849c96b7 0x14625afcb431145 0x12442aa4b6181b2 0x2d96235843096c7) (w 0x19f434182670c31 0x2b7e56f87c696cf 0x10c257bc63d15ed 0xce436a4b6989ee)) (q (w 0x2d5a5b5c6e70dda 0x2db62db8b578af6 0x185a5b7c6a70dcd 0x2dc637386eb04d2) (w 0x425b9c1771585 0x209437c485b90b6 0x2bac3c847278e4e 0x2bb23c8c4290006)))) (q (q (q (w 0x1b5a575c2f905fe 0x4237fc6ff067a 0xdb442e42238446 0x2a442d84b7591e2) (w 0x167c21785a09523 0x168625685b48b3f 0x1a7a5bbc4d30a31 0x13342aa8b7989fa)) (q (w 0x2df6239849c96f7 0x2dfe37382690dd5 0x8825c0c7071215 0xea438247178e2e) (w 0x2e0e4f785b08753 0x2d8c2ac4b85835e 0x2e1e08181ae96c7 0x6c25c4c8290e81))) (q (q (w 0x7441d08b8b94ba 0x2b7c1a74b8d8782 0x2b7e25c83010a8a 0xe8a5c7c5c30d3d) (w 0xab43814b9194ba 0xd3c54081b29727 0xcd4156822e972b 0x2e5e3758b7f0e06)) (q (w 0x10325ccc3d10819 0x125c32f4a6b94d6 0x150c39387c49737 0x17dc35386dc8e4f) (w 0xac22f8046973b 0x2e863028684973f 0x27545c4cb890f8d 0x1a125d1c15f0a8e))))))) (q (q (q (q (q (q (w 0x2e9e1638ba58bee 0xdec2088ba98dc6 0x19f41548b9a9757 0x27bc2da4bad8d0a) (w 0x6ba5d8c1b1175f 0x71442b4bb38296 0x110428e4bb59066 0x2ee62b08546976f)) (q (w 0x16c25a9c06916a5 0x2ef62a28bbb94b2 0x1f3434787df1011 0x1c6c3c187aa977f) (w 0x18ca5e0c00308d2 0x2f162368bc38ca2 0x101e2d984070df1 0x1afc117864f0c35))) (q (q (w 0x7042064bc78d8e 0xd3c53987be9793 0x51c07b887c94e7 0xd3a5e5c1c10392) (w 0x2f3e0d78bcd9502 0x8ba5e8c64b1215 0x2dc41968bd38c9e 0x16c25eac6eb16fe)) (q (w 0xd4a3ddc7bb13ce 0x1f743ef87730bc6 0x29e40d949e7821e 0x2ebc0d74bd78a1a) (w 0x29ee53d81ae975f 0x18242f74bd9821e 0x21f25eec23b17b7 0x73c42e4bdf8392)))) (q (q (q (w 0xee40d3887c97c3 0x2f8e37986f50ad6 0x16c42b08bd1138d 0x275439f88310faa) (w 0x21f25e8c89d11e6 0x158c48583d987b2 0x20c43a94be58ac2 0x2e023a9c7d513ce)) (q (w 0x279e2ad856117ca 0x1d4e08787530b61 0x21723cdc79b0851 0xd9409781c10282) (w 0x1ee437085b10a1e 0x209c41488170fae 0x140448585610de6 0x2f6a097c6a70d86))) (q (q (w 0x2e061178661047a 0x2f1c2f680370bdd 0x1b1c3618b810452 0x2e0621785c30d3e) (w 0x2f6e351835d0a31 0x73c5e84be78d7e 0x16dc47e4be9913a 0x2fa61fa8be917d7)) (q (w 0x21745f4853917d5 0x146407e811d024a 0x2172092c90909fa 0x4945ed411d823a) (w 0x2f4c5b8412597ce 0x1baa5e9c30b16fe 0x36c5e98bdb9452 0x2f4e35f86a30a32))))) (q (q (q (q (w 0x2f9e36f85db06a1 0x74c5e5803d1075 0x2c141f688f313aa 0x193c1178be706ca) (w 0x217408c889d138e 0x205c3a0876f15e6 0x158437988271052 0x2404478863d117a)) (q (w 0x242c07e86c70d4e 0x13f428c8beb0d86 0x16c44f9876c9797 0x4040e789f3869e) (w 0x2fa652886f897cf 0x2fb61e081e7081a 0x27ca5f7ca3f11e9 0x23c447a8b0503aa))) (q (q (w 0x192c485856107da 0x21c24f49f3938e 0x27cc5e881d31076 0x23ca4f9c2f7113a) (w 0xfcc1fc88f517da 0x271c325890b0ac2 0x27cc08c885d06e6 0x146407e88f10c7a)) (q (w 0x2f4603e849e93e7 0x23d458281d5172a 0xbc40224bf191e2 0x167c0fa81470836) (w 0x8ac198832f0a06 0x2fc451d83ed062a 0x22744e3864b0c9e 0x27cc29c885d0232)))) (q (q (q (w 0x146407e80db0022 0x2f2c35182f70b4e 0x49445e8bd31212 0x80c2de411991f6) (w 0x1f45828b948b3f 0x16f424f81c10406 0x3f4478889d0252 0x27cc048849e93e7)) (q (w 0x23f428c80db0022 0x2f2c35182f70232 0x22f40928bd31212 0x112424e411991f6) (w 0x23d41e088f2824b 0x227451f83f913e7 0x46608c81249477 0x143a092c7df0f7d))) (q (q (w 0xa0450e47bf81fa 0x2f4e10085bc9797 0x2fc618a800b0505 0xf241d08b090df1) (w 0x37c008817f11e6 0x295443e814905ee 0x13f448586a3117a 0x15642a8855b0b06)) (q (w 0x4208cc63d0232 0x146406d8a5588ee 0x1774284835297e7 0x1b742a188f1025e) (w 0x1dbc3e2831101b6 0x20a44188011102e 0x1bcc413882508ee 0x119431e88bd0ac2)))))) (q (q (q (q (q (w 0x242435282f70d4e 0x1a7c361890b0d7e 0xfe444e45098c56 0x13f42848bea97eb) (w 0x18ac34f88fb1202 0x2fde5668bea8a13 0x1a7c35f84fd0a12 0x1552284c8f90c56)) (q (w 0x2fcc28484791526 0x22f434f86a509fa 0x2e6208cc1190c56 0x1dd2284c7e10f1a) (w 0xd428c47758f1e 0x10cc24e4bf98a2a 0x127c018849c97f7 0x2ffe1c386ea97fb))) (q (q (w 0x27ce1fa83ef13e5 0x4ba600cbfd0231 0x1ee436e85d90f7e 0x1bcc4138829102e) (w 0x1afc48486a70ac2 0x24045f586c31216 0x2fe447c8bf709fa 0x18ac34f86bf09fa)) (q (w 0x46431e88fb1802 0x1efe1e483a08233 0x46608c84731801 0xc521dac3b50505) (w 0x2f2c330822f17ba 0x23c25eec5c30546 0xd7c1224beb86a6 0xd7e2e18bc70bde)))) (q (q (q (w 0x17bc1ae823117d5 0xd7c11486610c12 0x2f8c41388290ede 0x2f7431d805f00d2) (w 0x146407e80db0022 0x22f45c0842f0c7a 0x13f428086c70d4e 0x1b0c48586a505ee)) (q (w 0xd7e08c85c30d3e 0x17bc122847713fd 0x8a41518bc70c76 0x1dd41a949ff8b86) (w 0x4bc37980fd105e 0x23c447e8acd0ac2 0x10cc118823b0b6e 0x8bc30485ed0bde))) (q (q (w 0xd7c47c89ff0cc2 0x2e04217863d11f6 0x13f436386a7117a 0x1afc48486a505ee) (w 0x170c34f86c31216 0x1a4549412f8232 0x13f40978b7b0aa2 0x170c5c0869f0d4a)) (q (w 0x227208cc8bd0232 0xd7e41d812f811a 0x27fe24e8bfd0891 0x1bb2549c3ef11e9) (w 0x19344e34385870a 0x2e0608c8b7b8862 0x2f1e0318bcb0505 0x10c45eec4970b6d))))) (q (q (q (q (w 0xed603383b497c7 0xdc11d8bcb17e1 0x1b5c30685ed0bde 0x1a9431d8333045e) (w 0x19545c085c30d3e 0x46421884930ca2 0x29642d94119917a 0x2e060ea889c94b3)) (q (w 0x193421884c913fd 0x22725f5c119138e 0x2545f8c83b03a6 0x11dc25080110116) (w 0x2b342d8850b0866 0x20a43ea87b917aa 0x150c3e287c71062 0x271c325890b0ac2))) (q (q (w 0x132427c88f90d42 0x18ac249843109a2 0x12c445e8beb08ca 0x6ba04ac8fd0232) (w 0x13345bd4bd5821e 0x25608c809511f6 0x1c9a5bdc4c917c5 0x2afc31d856b08ca)) (q (w 0x19345a54beb90fa 0x25608c8095138e 0x7040e481a110f9 0x30063e9880e97ef) (w 0x300e21486b90f32 0x1f64602ca770a19 0x30261aa86ea980f 0x18342f7825d0dd9)))) (q (q (q (w 0x30362498a629817 0x1b042188655045d 0x302c3758c0f89f2 0xa0c31d4c118b86) (w 0x137424986550016 0x8ec2f74c138862 0x2e5c3834c158c1a 0x194435e843109ee)) (q (w 0x70405e883a972f 0x1f5c2d785b1095a 0x158437988271052 0x136454c8556982f) (w 0x97c12d8c1711f6 0x12642f7863b047a 0x242c3068493092e 0x13e435e8c0f0862))) (q (q (w 0x46431e88bd0d4e 0x137254cc0950b86 0x38c606c431181a 0x2542e18a990d42) (w 0x30043d04c178232 0xcac01084370d6e 0x1bcc285850d0952 0x1f5441287b90b5e)) (q (w 0x1f143e388311052 0x18ec23285430e4e 0x132433088f90546 0x158460b842f09c6) (w 0x1a2447f88f70a7e 0x174c08c84b10c7a 0x1b6448280950b86 0xed42ab47c78dde)))))))) (q (q (q (q (q (q (q (w 0x124c24b86550c76 0xed62e184cd0862 0x2a643e386a111f6 0x242c48280950b86) (w 0x1f1e45e8119172e 0x127c087807d155d 0x16ec44e84330382 0x125c1fc85ed11e2)) (q (w 0x304c3068c150926 0x22f427c8c0f0862 0x23e429f80950b86 0x1c9a2ddc11916f6) (w 0x119443e8abf0ad6 0xe5c31d88f503ee 0x8b4151841706aa 0x19842dc8c0b1822))) (q (q (w 0x38c26e842f09ee 0x18f429f85bb0d42 0x2e5c48585c30962 0x23f45bd8095117a) (w 0xa0a2ddc1190f8e 0x18ec2ab80670766 0x10c424984970caa 0x22f42dd88fb099a)) (q (w 0x16ee04a85c30232 0x303a3cac7950851 0x46404a85c31816 0x303404a47c7917a) (w 0x2a6608c80e30a7e 0x6240e081a910f9 0x10a4252848f0b66 0x1adc40687ff0f2e)))) (q (q (q (w 0x1f5441286f30656 0x1c9c3e288310f5a 0x148c31d84650a86 0x23e415182ad055e) (w 0x132427d84f70cc2 0x1a8454c842f09c6 0x23fc47b85610f8e 0x170c258863d0d12)) (q (w 0x16ec36c8905012a 0x22f408c8b971216 0x23d40d38bea8313 0xec41d783a7055e) (w 0x8bc27d84f707da 0xd5419684dd062a 0x304460786a101c6 0x62447e8b7b1816))) (q (q (w 0x170c258863d0a7e 0x4645cb890b012a 0x8f40084189917a 0x155c30680670bde) (w 0x124c24b8c0f0c76 0x13641da84310d42 0x22f40c488fb099a 0x62604a85c30232)) (q (w 0x20ec5fb812f093d 0x16c42a284ad0292 0x20c43eb87c50b5e 0x1bcc41388251052) (w 0x158435386d7067e 0x298c26e412f9216 0x12c409786a101c6 0xc52097c5c30a7e))))) (q (q (q (q (w 0x2b321dac23b1796 0x125c24c812f14c6 0x18f421884930ca2 0x62448280950232) (w 0x17bc01b8a54825f 0xa8c30d863b0bda 0x1114122448f8452 0x8bc2f685ef0612)) (q (w 0x11141da45bb8c36 0x8ac2e185ed0bde 0x1eb622285f4876b 0x1f1e23b8011047a) (w 0x1114413cbc7093d 0x18ec1da82610bea 0x170c2dd87c70b86 0x134427c86a1091e))) (q (q (w 0x170c08c88bd025e 0x17d2097c189012a 0x420c4c5ed1406 0x13642ab806717fa) (w 0x10c4249863b092e 0x4bc47d85c3099a 0x4be04a8119117a 0x2d240978be311f9)) (q (w 0x4be09788fd0232 0x18ea1dac6050dcd 0x170c0088477104e 0x16ee01784a0891f) (w 0x123c3e3c4450bea 0x1a8432788bd0b86 0x193421884d109f2 0x2542e18119025e)))) (q (q (q (w 0x46623289fe812b 0xe94097c15f1475 0x1af4381448f873e 0x280e5b786f2904f) (w 0x45452acbe11139 0x2a6645e80111032 0x2d260e981e917dd 0x119431c4b6f9076)) (q (w 0x2e5e23689fe96f7 0x1a9c37b4be18862 0x300635386f297d7 0x10a2606c15f0a8d) (w 0x206428c47998f32 0x1b5a40cc8bd113a 0x303e34f86a50666 0x1032608c9e90db9))) (q (q (w 0x1b043514c13960a 0x184414e822f178e 0x127c5fe867d0d06 0x2fba5e3c46d0c72) (w 0x2f1a60ac1cf03ce 0x271c2188095117a 0x7540f4835e978f 0x146408a885c86bf)) (q (w 0x2545b34c178a72 0x2f1e5e38c19938e 0x57c0a683d911e5 0x2cde59b842887b3) (w 0x18e4140835d17b5 0x2fe406d8bf30022 0x2dc25f9c8bd0a32 0xfd44784c1b8d7e)))))) (q (q (q (q (q (w 0x57c3a98c1d91e6 0x307e20788f48ea7 0x2ee43a98a3f1476 0x1f7c418878b0f8a) (w 0x15842d887dd0faa 0x23d4178883a8ea7 0x4fa3eec1d503a6 0x45c07b84490056)) (q (w 0xd7c42e887d0942 0x28fc47a81e703c2 0x22f40e087dd113a 0xd3c2838542822f) (w 0x1e14418876d0f8a 0x105447888f50822 0x1d4c375836506aa 0xb1c2328477022e))) (q (q (w 0xbdc35f868313fe 0x25448088f91836 0x123c47941178ac2 0x123e17b826f075e) (w 0x1f323a9caad0819 0x296c2a3476d8fbe 0x2b440aa84650742 0x2dfc43e822f11e6)) (q (w 0x165c1dc832f074e 0x22f441387050ab6 0x242a1d3c2f70d7e 0x23f404a83a7022e) (w 0x53439f81ae822f 0x1e1444e8831021e 0x23d41cb841103da 0x21f416384150382)))) (q (q (q (w 0x16dc2c786830b7a 0xcb41aa88f106ca 0x45c5b88b7f0dd6 0x1a8c04a8bf311f2) (w 0x156208bcbc70d7e 0x30245ed435582fe 0x18e42ac83af01be 0x10565fa88f2874f)) (q (w 0x23ec45e8473074d 0x1afc3518095022e 0x27443e24117978e 0x1cfe087834e874f) (w 0x23d208bc1171831 0x55420a47c59826 0x3dc28149d1829a 0x2f6e031849e978f))) (q (q (w 0x27dc1d04bf38c72 0x7540af85b113ef 0x142628485b09813 0x23d4582837b0239) (w 0x1b0c2c68702823b 0x306e381890a9833 0x23c2610c55b0ac2 0x17dc33f4c23821e)) (q (w 0xeb414f8282984b 0x309e27e85b6875b 0x12442db4c298d3e 0x18cc61484311857) (w 0x30a604a81170b86 0x2ee2616c5f70db9 0x20943e686f7025e 0x1de43bf88310fbe))))) (q (q (q (q (w 0x15841d7848f11e6 0xebe2208514825f 0x242c239812f11f5 0x1a943538a9b0d86) (w 0x170c31984650d3e 0x30a447e8117012a 0x4be097890a891f 0x4ba3bccb090ded)) (q (w 0x11c424888fb0e12 0x30a447e848f0862 0xeb4232869f0d4e 0x170c352863300d6) (w 0x22f404a81171536 0x4be302867c822f 0x1712247cb4b022d 0x86418c45c58436))) (q (q (w 0x91610a82448633 0xa0a2e4c21b0b91 0x85c1434283842e 0xa1610b8284850f) (w 0xc6a123c215048d 0x86418b431b8432 0xc5610c8314862f 0x2cfa3e6c2191451)) (q (w 0x24459c48318806 0x1bfe27e86fe8123 0x9d21d6c2190759 0x17343004275841e) (w 0x180e2e686028c03 0x119a35cc5d10d71 0x107c2344467883e 0x1aee2e886ba88d3)))) (q (q (q (w 0xc1a35bc5d10d6d 0x173c32443078422 0x131621084c48c93 0x130a260c4210981) (w 0x83411b44c38842 0x10de20e8436846f 0x2b122e0c2130b81 0x10ec56748bd822a)) (q (w 0xc1610883049453 0xa567c41f1781 0x1c6c00147198e32 0x1c4638880028e37) (w 0xa389c7130005 0x1d2411040038e2a 0x1d263a582208e2b 0x8823a5c74d0441))) (q (q (w 0x1d44110474d8e9e 0x9663ad82588443 0x10a23a7c7930851 0x1ff433444298f2e) (w 0x1d6e3fd86688ea3 0x1ce2334c7f90cd1 0x206c39947399052 0x96640d82588e67)) (q (w 0x1cea39ac7df0e69 0x1e3c39b473b8fbe 0x1cf63c7873c8e6f 0x1e723c7c8210fc5) (w 0x20843aa47939042 0x19a641086688eab 0x1e9a3cbc8230fc9 0x208c388479d9046))))))) (q (q (q (q (q (q (w 0x1d2641187488e23 0x1f9a3a7c8230e9d 0x204c38947a79026 0x1d2e409874a8e27) (w 0xa3cac8130f29 0x1ffc3a640038ffe 0x10a63ff84288e9b 0x1eca3d0c7d30f41)) (q (w 0x1f4c3e147b38fa6 0x1c663e987188f87 0x1d823ccc7d30f31 0x1e0c38d47618f06) (w 0x85610a80108e37 0x42113c2270021 0x85c008421b8436 0x86610c8010842f))) (q (q (w 0x42112c2250021 0x226c00847839196 0x1f7e46d80108fa7 0x423f1c8e70021) (w 0x21ec00847e591c6 0x1fe647580108fcf 0x423fdc8df0021 0x2411740119072)) (q (w 0x36006822e8013 0x1702007c00f045d 0x2882117c5cb0846 0x2e5c24745c184c2) (w 0x127c0318ac28ffb 0x11b431c8bfd0fff 0x254247811709ae 0x30ac5a5448f8ffa)))) (q (q (q (w 0x170c31981170ffb 0xe82247c48f012a 0x186434248138ef6 0x206e32f82a90452) (w 0x1f323dfc1550f7d 0x199c480435786ae 0x123c411c9031043 0x20e633389029053)) (q (w 0x21ee00680090431 0x2e6244dc3bf0819 0x38c35048cb86f6 0x125c34148db89ba) (w 0x238e32b8b6691bf 0x17ee2fd85fd13f9 0x6c2473c3fd1139 0x1c643b548eb9712))) (q (q (w 0x28861e083a08ed7 0x2ce63708a7f0a19 0xefc59fc14b0741 0x2f0623589fe9697) (w 0x2f52409c8130e81 0x13dc5bc4c29829a 0x1a8427c86a496f3 0x30c60d8889c985f)) (q (w 0x128424e806508f5 0x20045d685e51867 0x30d62bd858d16f2 0x19f434282a90cbd) (w 0x10c461a85b6986f 0x197261ac829091e 0x1c6a61cc707055a 0x30ee0d9810d0212))))) (q (q (q (q (w 0x151a61ec3cf0e39 0x15ac0aa86f914c2 0x10cc0c44c3f8792 0x310e35f83b49883) (w 0x2eaa622c4451585 0x311e47a885d0a5a 0x19f430285e5181d 0x2a742a284b11002)) (q (w 0x274444e81b10e82 0x127443e807d0372 0x125c2488593093e 0x16f42db81c10ab6) (w 0x103a624c6ef085e 0x31244144c4b97d2 0x2842247c48f186a 0x277c37148298962))) (q (q (w 0x17dc624c4111423 0x3136341867d058e 0x3400780091585 0x314625886a2989f) (w 0x8c42f94c5385ee 0x16442db4c558bee 0x123e61a848f1216 0x21f462bc14d170d)) (q (w 0x70410181fd10ba 0x2e765ce867c98b3 0x312a62dcb090745 0x19f4342863d058e) (w 0x14b46024c5d8c0a 0xfbc6114c058e86 0x49c5614c23947e 0x15f42db4c5f8242)))) (q (q (q (w 0x123e61a848f11f6 0x30d63478a450de5 0x1432630ca610a89 0x14b40818545153e) (w 0x29343794c638972 0x3f45b3863d035e 0x53463188f90a32 0x7c4101889d10ba)) (q (w 0x123c48386a909ee 0x163c43e85bd0382 0x15ec47d858d1216 0x10c448489c70ab6) (w 0x31964e8854498c7 0x23e428c811d0819 0x1e3452b8c650972 0x2afc37b882f104a))) (q (q (w 0x1aa427b8c6311ea 0x16f40e0848f120e 0x1634485858f10fa 0x24242ad857b11f6) (w 0x209437b411d8862 0x15144798a570792 0x23e2631c9d107da 0x318c633c4b9075e)) (q (w 0x295c6338c6498c7 0x23d455f86f7104a 0x21f4485855b18c6 0x15ec47d84f70b1e) (w 0x123c48389090d52 0x474218858d1216 0x2ce60828b38823b 0x27445cc83a70a89)))))) (q (q (q (q (q (w 0x16f40e0841711ea 0x2e62631c4b906ca 0x6dc47a889d139a 0x3f40e089d1082e) (w 0x318c47c85190b7a 0x123c48386eb06ca 0x15ec47d84f70ab6 0x163c43e858d1216)) (q (w 0x47608e843109fa 0x15ee1c58391189d 0x2e1c2c6cb890a89 0x80c44e885d029a) (w 0x1bda631c1c103e2 0x31861e4815518c2 0x19400284490941 0x319e4ff847b18cb))) (q (q (w 0x1bdc3df868d0a89 0x31ae4e5840c98d3 0x16da636c64f0d05 0x14040d1411d823a) (w 0xf640a6870710fa 0x10cc2884c6f8292 0xc045e74c718946 0xf4452986f698e7)) (q (w 0x31d6354856b14a7 0x18ec63bc2a30cc1 0x217263dc63318f3 0x20bc100878d1196) (w 0xf4463a86f71386 0x70435488f50ad6 0x31640818c049197 0x21740f8889d0972)))) (q (q (q (w 0x41428649c38406 0x29ce1808a72980b 0x1a3a59cc3731671 0x2c643704c598d4e) (w 0x29f43c68815081a 0x1e643fa4c7d8f82 0x320614c8c7f8c92 0x320e3a487ef0c05)) (q (w 0x142c642c5df0d1d 0x32260328ac2990f 0x322e287807d141d 0x14645fc80d91585) (w 0x15442aa8069191b 0x32462398800991f 0x153c5a98bfd1585 0x30760878c1c8a9f))) (q (q (w 0x3182649c483159d 0xf8c0d14c618ad6 0x191432189fc992b 0x5ee0bd8b728c8b) (w 0x313a5b9c4b911f1 0x1c0c3838653066a 0x325e3648b7f0dd6 0x1c0a64cc7a3086d)) (q (w 0x326e3648c399872 0x155a64ec1490aa9 0x1b243814c9f8292 0x31ee2398c7a9943) (w 0x1462651c14917a9 0x1a9c3754ca58962 0x15ac0aa8c68994f 0x5342b5854498d3))))) (q (q (q (q (w 0x1a9c3548c1a9953 0x32ae19e87089837 0x1f22656c33d0da5 0x2efc2a14caf900e) (w 0x1c0c65687089963 0x313c304867c995b 0x308438486c507ce 0x158c43e855b0cae)) (q (w 0x32ce0f08a909843 0xa9462783dd11ea 0x1a0c43e8609058e 0x1c142cc83b90cfa) (w 0x130a65ac6570e06 0x2f9438444c3966e 0x95c3014b378ab6 0x23cc18088f084af))) (q (q (w 0x1664218460387fa 0x32de3848be58b2e 0x75443e88f507c6 0x32dc43e4cb98392) (w 0x1a521ecc14d07b2 0x12c42a14cbb8b7e 0x32fe2328542997b 0x45c2e184b10c66)) (q (w 0x330e60a85b09983 0x2172662c2e9189d 0x79c2064cc783ce 0x332e61188f49993) (w 0x146c28a80dd09c1 0x1922667c43f199b 0x334637986f70532 0x17b23f9c7f30c91)))) (q (q (q (w 0x2cc2669c43f0c0e 0x335636e86f30bee 0x151a667c42d199d 0x151266bc14d11d6) (w 0x3f428c4cd98962 0x337621f85ec99b7 0x19f266fc43f0a35 0xf3c1104ce188ba)) (q (w 0x339620888f499c7 0x1a12673c4471425 0x170c6074ce985e2 0x33b62e1863299d7) (w 0x33be37183270d71 0x33c636184c90d3d 0x17ca677ccef0db9 0x1b143504cf3887e))) (q (q (w 0x33ac41489e499eb 0x10ac2168607186e 0x143c06484c49053 0x7845f74cf78a16) (w 0x1f7451d4cf98392 0x10c4266811699f7 0x1b7412b86e099fb 0x313a12bc74f0fde)) (q (w 0x1f442bc47ef87ca 0x11c431945798f2a 0x134c6474cff8c9a 0x46c52a4c8f8ab6) (w 0x3312091ca990246 0x192c6704a558c12 0x239e4738b049533 0x17dc3428ce90fba))))))))) (q (q (q (q (q (q (q (q (w 0x1a0a662c6dd0dc2 0x28ec31e8d018fba 0x16c2681c6f70de6 0x341e37b8d05947a) (w 0x34262068a490b61 0x342e675842d022d 0x34363cc87f519a1 0x1982687c759046d)) (q (w 0x18ec04a82a30856 0x17ba688c5c319da 0x16c2689c5f508ba 0xefc6594c07980e) (w 0x3456223851a9967 0xd3a68bca4f035d 0xfb447a4d1985ee 0x46c08a8ac29a37))) (q (q (w 0x347e07780e49a3b 0x34862ab80e109bd 0x23d444e81c7081d 0x29c2691c3ef07fa) (w 0x34962aa86a30292 0x349e16783791445 0x344468584651979 0x342e2ad85b8997b)) (q (w 0x34a62158607186d 0x3352695c0fd1949 0x1a3a66aca8b13ba 0x195c6564d2d845e) (w 0x34c669585449a5f 0x2daa699c64b1899 0x10c269ac60f085a 0x31da69bc5890b0a)))) (q (q (q (w 0x31de319863b092e 0x1d763a5875d04e9 0x313c69cc2630dd9 0x1c2433f86cb054a) (w 0x34ee3258b1b0c0a 0x23c418083bf0741 0xfe41fe88f511e6 0x2b1c1224d3d87e6)) (q (w 0x17b42f783fd006e 0x28f437c4d3f8c0a 0x9126a0c5b3147b 0x195c3814d43806e) (w 0x180e1fc86029a8b 0x350e2f78d430bd9 0x1a9c3a94d479816 0xed427c8b6a8ea7))) (q (q (w 0xd646a14d498c0a 0x352e2f78c0b0dda 0x18ca6a6c39311e9 0x183c2184d4f8c9a) (w 0x354e30585ec9aa3 0x345266ec60b19b9 0x147c2d74127824e 0x13f45b54d558ada)) (q (w 0x356630283b51aaf 0x1bda6adc64d0cf9 0xe8a3a9c3c10ea6 0x98c6274d5d8296) (w 0x348669085509abf 0x2b463298ad10e11 0x358638486510861 0x10326b1c3930dd9))))) (q (q (q (q (w 0x359e47a8d658782 0x103a6b4c16d0aa9 0x18146a54d6b8782 0x1b2c1c086e89adb) (w 0x2f0e2388bc29adf 0x35c636583d50e0d 0x6ba3abc757046d 0xa745bd4d319a62)) (q (w 0x98c2df8c4f1962 0x1bb46a586a70d96 0x18141da867f0ab6 0x2dee25c864b1a76) (w 0x194c69dc3e70e11 0x31661178c589ae7 0x1fbe3838b7f0fdd 0x192c3088d390cfd))) (q (q (w 0x35d63658c4e9a73 0xbca663ccc711e9 0x10bc08e4d77853a 0x171c3194d79885a) (w 0x35f62f286329af7 0x2dc430b822b0da9 0xf941f38c4e8457 0xf661ec889c8c2f)) (q (w 0x227236ac3c11521 0x185c3834d7f82be 0x36062ad856310fa 0x156c2b18d7310f9) (w 0x36161de87149b07 0x1bda680cd010b61 0x13643524adb95b6 0x36262e18d4a9b0f)))) (q (q (q (w 0x362e04a8a85104d 0x313a6c6c3c118b9 0x78447a4d8f8cb6 0x185c627887d07c2) (w 0x4040d74d91866a 0x36560f385b49b27 0x36526cbc55b0df1 0xe0c42e88f50a4e)) (q (w 0x156c64f4d95870e 0x209459886f29b33 0xe346634b318ac2 0x2fd2663cc4f0af6) (w 0x193c6af4bf583aa 0x1bb26afc67d0d0a 0x19643824d9b86ca 0x10c432b88269b3b))) (q (q (w 0x1a7a6cfc4cd150a 0x170c66e48db91b6 0x368e6af8c369b43 0x271a6d2c46517f5) (w 0x11b453185c71a9e 0x31a61e48c689b4f 0x1bcc3cf86af0e9d 0x199433784a5086e)) (q (w 0x36942a14da9889a 0x36ae53e8a570a16 0x31ec63b842f1a41 0x127430285e518f7) (w 0x24026d6c47313fe 0x240c33388010c0a 0x5240dd8c309b5f 0x29f428584b10ab2)))))) (q (q (q (q (q (w 0x16c43f087d50e8e 0x11042f64db180fa 0x1f40488c309b67 0x36de2358d209b6b) (w 0x10da6dcc46d0861 0x1c6c56787a3084a 0x15140108057018e 0x1096286850b0a86)) (q (w 0x15640a4817b1861 0x10cc03e850b0962 0x30c624e849f17fa 0x2274048811f1589) (w 0x10e403e8431142e 0x2062562c49d093e 0x2ee42a1815f0962 0x295c562846508ee))) (q (q (w 0x16c43f087d50e8e 0x36ee15182829033 0x18ec31983ed00c6 0x298c1af85c711ea) (w 0x22f45614dbd893e 0x18ec42e82811b7f 0x1f42e38431144e 0x127c5fe8a630872)) (q (w 0xf3c5764281893a 0x103417d8233046a 0x21745ba8be706a2 0x146448080fd1a3a) (w 0x11dc2a184b1075e 0x5740ac828108ca 0x23c444e88f51a62 0x295c1fa83f907da)))) (q (q (q (w 0x23cc3c687470eea 0x16c440c87e10faa 0x241c45d88f711fe 0x110c6df84309033) (w 0x11dc68e851b0872 0x206460a8dbd10ba 0x27f25f3cdaf1b4e 0x1641d249fd8496)) (q (w 0x34343d2868d08d2 0x2e8c2a2847f151e 0x47c0484dbf82be 0x23fc07e8dbf113a) (w 0x2446bf4dbf91ee 0x146425884cb0a8a 0x1f542d984531b7e 0x27243bd8a9d1516))) (q (q (w 0x138c24f8ac50e82 0x2b1624e84390862 0x313c6bfc6cd0dd5 0x1d8a2bdc2e70af6) (w 0x8cc3b1c2d30e92 0x1dc437c8351079e 0x2b043a087431516 0xdb40808281013a)) (q (w 0x227404d88f510ba 0xfb445e831d11e2 0x2b0c62783f507f2 0x18c31e82a311e6) (w 0x18ec3198611158a 0x171c4e384310cca 0x36f421c807d1202 0x127424f8bfd14c6))))) (q (q (q (q (w 0x2f9c48388bb11fe 0xa066d78da70c3a 0x6f468e8c5f0251 0x146c25084cb005a) (w 0xebc66784410862 0x1c646718ada958b 0x6c11982fb0d1a 0xd441a7854302ba)) (q (w 0x29a452b8d31144e 0x18bc34142fb9392 0x10441dc82c7076e 0x36c17d8785081a) (w 0x4a442e8b75017e 0x2fe464680fd1a3a 0x22ec47b88ff0a32 0xfd4478847708ca))) (q (q (w 0xfb447a83f9113a 0x110c502851a85f7 0x2e8c17d88f297cf 0x3f408f889d0246) (w 0x2f9c56184cb0a32 0x24044e38d350862 0xa042328477158a 0x14fc4838daf1b4e)) (q (w 0x368c4e342819216 0x1b3427c842f075e 0xa0437386ed16d6 0xbee3648b708503) (w 0x18cc328864b0862 0x127453184390b8e 0x32362cb8c9698bf 0x10b417d4ce38862)))) (q (q (q (w 0x1b241d4828285f7 0x183c31a8431053a 0x271c519864b0d06 0x317c23b8ac50b8e) (w 0x36cc4804ac59b4e 0x240c2e48daf0cce 0x14fc1408ac518bf 0x2b1604384a28503)) (q (w 0x34c604580871585 0x11a2140c28111f9 0x2fba3d2ca8f0f4a 0x10cc28881ad06be) (w 0x1aea0d6c49d093e 0x2fbe34786950646 0x2bb26d1c6c90861 0x19e414482cf0222))) (q (q (w 0x241462788f511e2 0x17dc1c68393070e 0x1b9c3758b7f076a 0x1bcc06386a70d62) (w 0x10cc241847f0a22 0x15c42e849d0f4a 0x148c28f852708ca 0x1c8454585430a8a)) (q (w 0x1f5c53e8a571b56 0x23dc47f87d50fb6 0x1442063c4b91176 0x127c219835f1996) (w 0x75420a47db893a 0xe4c47888f50602 0x1a5435386eb1b2a 0x353437544158d1e))))))) (q (q (q (q (q (q (w 0x1bcc33c86a7080e 0x17dc30289050c86 0x1d6c3218a02880f 0x1fa43cb8799080e) (w 0x201c4128415045e 0x1f2c3e48a570e42 0x35542e988f711fe 0x149c42e85230b66)) (q (w 0x101c6b146438b5e 0x1ee447a87211516 0x6b43d2835f0f7a 0x15142328057093e) (w 0x149c42e86430a86 0x35542d985af0a46 0x31c25c88f711fe 0x101e2938cc2835b))) (q (q (w 0x12a43ca86af1869 0x1e9c3ad822f0cde 0x15c23487a90f3a 0x23fc2a1854508fe) (w 0xe4c672464391ee 0x1bcc35386eb06ca 0x316233cc66f0cee 0x24143ad83b50f2e)) (q (w 0x846d447218ba6 0x19e42d6850b0a1a 0x29dc40388250e42 0x1f3c3e48a570f1a) (w 0x6b4203885d0c86 0x12e447b88ff018e 0x338a063c5d30c3a 0x1e9443e843b08fa)))) (q (q (q (w 0x119402b89d1093a 0x1514291851f035b 0x23fc52b8dab0a86 0x1512203c61d11ee) (w 0x23dc47f8543035a 0x194c38241ad8c3a 0x1bac321ccc71b22 0x182c23684310d92)) (q (w 0x16fc6058d4b0fb6 0x1f2453b8807082a 0x148c28f885d035a 0x1f542d985af182a) (w 0x32e233cc4b9080e 0x234218889d0ca2 0x127424f85b10876 0x6b423284e30a3e))) (q (q (w 0x8bc5f741ad8a86 0x10a43cc880d0fd2 0x12841af88f48e43 0x142c28684331846) (w 0x201c390851f0b62 0x20ec0d687c914ee 0x19e425284a9095a 0x2dec48284070faa)) (q (w 0x23dc47f80c71216 0x174c30e84b90db2 0x23f414088f9120e 0x15ec6368cc6818f) (w 0x1a9c47a86eb16fe 0x177c2508cb106be 0x29dc2d8850b0866 0x150c54e87d70f92))))) (q (q (q (q (w 0xb3438e41ad8972 0x23d42068411079e 0x1bac25783650726 0x1d3c35386b10f5e) (w 0x23dc47f8d0d0f36 0xba434144079176 0xe34627864f0cf3 0x1bcc35386eb16fe)) (q (w 0x101c25384871076 0x23c2203c61d0b66 0x1bac1b28d95069a 0x178468186a70d16) (w 0x217420385ad082a 0x20940d685230a4e 0x1e343ba88070fae 0x1f2454e8a5709c6))) (q (q (w 0x11b42a184310f9e 0x242c69a89ff08ca 0x19944e389070972 0xea20d6c8f91202) (w 0x11dc62782830d96 0x18d43198683053a 0x171c0d6864b1a72 0x23f414080c7138e)) (q (w 0x79c3dd850a818f 0xe0c42e88f50a4e 0x17b46a38433070e 0x36bc33386ed1202) (w 0x12e406389030b92 0x241c47e828111f2 0x11045be8c5e818f 0x325c69041ad91f2)))) (q (q (q (w 0x13e45004281950a 0x36b43738b6b09fa 0x11cc24e843b0502 0xe0e2938c048503) (w 0xea6288807d140d 0xa021acc3590489 0x31c47d81ad0a0a 0x1bb41c38d46835b)) (q (w 0x15442678d308503 0x10c21c3c49f1a42 0x10bc6db44079936 0x18145428407082b) (w 0x16b62e48d4b0c16 0x6b42e48daf1a95 0x13541d98558835b 0x127c0318ac30506))) (q (q (w 0x18ec151806397ce 0x23e462f84730c66 0x1bec5b543b391f6 0x10b422e8d210dce) (w 0x11cc31989ff093a 0x3284218468b8b8e 0x1a2c41c46b1950a 0x24042e383b30a0a)) (q (w 0x31e06388fb035a 0x298c5f38c890941 0x15c3d241ad8882 0xece0d9889c80af) (w 0x312a345c47318f5 0xac0a1479d957e 0x155a015c449006a 0x20345f747a99a6e)))))) (q (q (q (q (q (w 0x142c01084368f7b 0x1f2453b87cb8a1a 0x146a3edc4650a86 0xebc22081ad01ba) (w 0x23cc0af81b4835b 0x1f0461183ed0e8e 0x23428588f5113a 0x127c219807d06be)) (q (w 0x1e7c3ed8a03893a 0x20ec36e86ab0e9e 0x12b425484a50ce6 0x1f5440a85b10b5e) (w 0x23e456684b91b56 0x23f447b88ff035a 0x174c48380c71212 0x3f40de83b28fb7))) (q (q (w 0x194465641bd80fa 0x12e421243b38862 0x24143ed88fa884b 0x281e091851a8fb7) (w 0x33423edc7db138d 0x201c41586f30906 0x1e5c117868f1962 0x1aa4334875b0fe2)) (q (w 0x13dc27c8b1b1216 0x11041d78ccd0962 0x241c47d861d0ba6 0x30b459846698cd6) (w 0x1f5c66a87d88fe3 0x10b421c8ccc957f 0x2dee5ed863a9663 0x48c40c4bef88ee)))) (q (q (q (w 0x2b0c2658519182e 0x192c218890b17de 0x24245f38b670c9a 0x24243348b310b8e) (w 0x20543f8412391f6 0x29f456b8c868cd3 0x1fc625c86a90cd2 0x1d6c56b87971a59)) (q (w 0x19ac35487f10cd2 0xff458246698972 0x3404371889d147e 0x28cc3ea88150bee) (w 0x19a4485864b1b56 0x48c47c8acd0972 0x242447e88fb0fb6 0x48e30e8907018e))) (q (q (w 0x271c334c44116f9 0x1fc621d849c8fb7 0xe1c51f8d3717bd 0x2d241af883b11ea) (w 0x127c219843b1b62 0x2b3440cc8f9093a 0x271c47e80c708e6 0x18a3edc1230fb6)) (q (w 0x18cc31d864f08e6 0x48c23986690b8e 0x11cc40c40638fb6 0x2d24662883a8cd3) (w 0x20ac52389dd0b62 0x242c35486f3105a 0x171c319863d0c96 0x1f6c0318acd0cd2))))) (q (q (q (q (w 0x242447e812308e6 0x2172031c907018e 0x48e29c851b1a3a 0x19a637186750821) (w 0x153a3edc46d1a9d 0x28042ab854f81c2 0x11f43a74bdf88e6 0x1e7c36e847b0d56)) (q (w 0x128421b85f700ca 0x10cc22680210bda 0x1f2453b850b0a1a 0x20542e984650a86) (w 0x2dba602c4b91b56 0x16c42d78c051406 0x23dc47f8dab0faa 0x2064501c8fb0972))) (q (q (w 0x206648385c911f2 0xbc1af8a930489 0x17d42f684a104c2 0x52407980e49527) (w 0x22745d581b110ba 0x1e343a389dd11ea 0xd841ad83ef07fa 0x9143f087d9099e)) (q (w 0xbc2d884311586 0x2a4c130860700fa 0xd6e2fa85ed0942 0x1bdc31e8d011475) (w 0x1b7440b8a8b0de6 0x30dc35485f7157e 0x12c57643619216 0x103412882fd052a)))) (q (q (q (w 0xefc65983a1031e 0x6c4611810d11ea 0x1d1c39e8725035e 0x7242d887e10f1a) (w 0x5dc43e88f3113a 0x15540a4816d02fa 0x2fc2678361150a 0x111421d8ac30862)) (q (w 0x11ac23a880106b6 0x22ec47b88ff1032 0x241c2e488f91406 0xd6e35486f685fb) (w 0x23f40d68acd05f9 0x31e03180c71212 0x281a17ec9e90b61 0x208a1b0c49d08ea))) (q (q (w 0x313a031c063018e 0x1c72063c3e107ba 0x6ca40cc2cb059e 0xf8c38349e9821e) (w 0x281e31386949407 0x2546604c058962 0x30b618f8304982f 0x45c305843b13c9)) (q (w 0x11cc47d85430962 0x18c4e38d1108ca 0x346a61ac7d514ae 0x119424f4bf597ea) (w 0x316621c81169897 0x45c62fc4d10861 0x111421d8ac318db 0x182c6368d3098f7)))))))) (q (q (q (q (q (q (q (w 0x11b463d89e50942 0x31b62e18d1117de 0xfbc1fe8b8111e9 0x20ec63689c69703) (w 0x30d42d78905095a 0x1ada61ac06311fa 0x2002636c799101e 0x33b261ac909186a)) (q (w 0x33c404a843108da 0x209a643c5c31b42 0x362c04a88db16f2 0x142c21989e50c16) (w 0x2e3c2588c8711f2 0x29f44e386bd0b86 0x2dfc3214c978faa 0x1af464b85b10dd6))) (q (q (w 0x325e2f286e68c87 0x242461a86431001 0x236a321c06311fa 0x19bc21686f30d4e) (w 0x209463d85af0312 0x295c23684770fae 0x32f42e18d11153a 0x2004485853f120a)) (q (w 0x19be2398d108b5f 0x16bc47d8c359002 0x18c32186d9035a 0x136469845af91fa) (w 0x16be2d789c69937 0x12c42168c410a15 0x305a620c69f11b6 0x1b742fb89e50876)))) (q (q (q (w 0x295c4ee8c410d4e 0x23e43ea87d914fa 0x305e2e1853f0db2 0x31ec04a846d0c65) (w 0x16c45f78a930876 0x305e40085c3182e 0x11cc5e187f119f9 0x31543714c418b86)) (q (w 0xc3c4788b05143e 0x35a262ac8f505ee 0x22740e4887d0b16 0x3286698808d09b2) (w 0x23ec658cc411001 0x190c47e81ad182e 0x16be4e380630b5e 0x23c40a183650699))) (q (q (w 0x1dd412180330052 0x30bc3e78ac305ee 0x10c466084fb09a2 0x182c1188117012a) (w 0x23ec63d89e50bea 0x3444337846d08ee 0x149c42e88010b86 0x190e48481ad11f2)) (q (w 0xcae19584ed18d9 0x34c45618477093d 0x32f635f869e982f 0xcae37c832b0de5) (w 0x305a62ccc590a29 0x330669884a1087a 0x127a661c113027d 0x271a663c4731a62))))) (q (q (q (q (w 0x16bc03188fd0c86 0x236c27b88268c87 0x321c6208b8f012a 0x271c35e860b0b86) (w 0x18c32186bd0dce 0x2b32321c8011212 0x271c36c8c41835a 0x16be32188fd0b5e)) (q (w 0x190e218846d093d 0x2172643c4930cf9 0x11b424e4ccb8226 0xebc34b8db299a3) (w 0x30da66ac605076a 0x1ffa671c4310c1e 0x135c04a863917ce 0x135c28c47ff98b2))) (q (q (w 0x340e3028d8899cb 0x357a5cbc42b172d 0x343637386ed0d82 0x30dc36082631b1d) (w 0xed4376867d0d0a 0x240c4108d118c0a 0x183c23b87fe9a37 0x135c5f38d0d1586)) (q (w 0x33544104d1d98b2 0x33564848d1d1206 0x1e342088cfb0815 0x1bac47a87cf06ca) (w 0x1194163857b0a86 0x12c434188fb0d7e 0x25467e843113fe 0x34343078611022e)))) (q (q (q (w 0x242c68d8d03172e 0x18c47e890919aa 0x171446d457b8b5e 0x10bc65a8b971782) (w 0x98c3424cb58856 0x1b9c68e8dae99ab 0x13dc08b4cfb8d7a 0x367c34f4cfd9636)) (q (w 0x319467e85c508f6 0x1af465a89ff0862 0x1b9c30783b519f6 0xa943824cfd8d7a) (w 0xe3462786590d06 0x33ec47c852710ba 0x1af43758b7f19fa 0x18c47e89090af6))) (q (q (w 0xbc2fa457b8b5e 0x132408b4cfb9586 0x92c3ab4cfd8862 0x44450f84110e22) (w 0x28744788b050092 0xbdc45d88f707ea 0xfb462a475791ea 0x28fc61189d498ab)) (q (w 0xff4604889c9a37 0x346c47a8b050782 0x28ec5ea88f09813 0x1554692814913e6) (w 0x346c6048d669a3b 0x1a8c17b8d1d11f6 0x2c1439f889c9813 0xc3c1f683f911e2)))))) (q (q (q (q (q (w 0x1a8c17b8c0911e6 0x1be4311839e861f 0x10e46194c098782 0x11b467e4d1b8856) (w 0x322424e47ff8ffe 0x1ffc21c8be70942 0x240441c8c5909ae 0x124c40d47ff835a)) (q (w 0x134467d84a09037 0x1f6c5f7843118f6 0x31665b381170b86 0x6ca644c6d9012a) (w 0x302447a8a3f1846 0x1a8c17b8c5511e6 0x1dd43a38abf0d4e 0x1f5c54587e10e4a))) (q (q (w 0x128403e87d913ba 0x33ee1e086f698ab 0x16c44858c551205 0xc3c2f28bac98ab) (w 0x242c55f86a70d3e 0x1c943ba87470f1a 0xc3e62a85b10fc2 0x23ec2668b651861)) (q (w 0x29f418784b11b56 0x16c43f087d50e8e 0x5b41578bf6861f 0x3bc619865f1a6e) (w 0x724341887d0926 0x23447a889d05e2 0x128424e835f1a62 0x28ec3c0867c8cbf)))) (q (q (q (w 0x143c34f810f0bca 0x2afc53e8a8b0d4e 0x1e0621987d50fae 0x1ee434f8a8b1801) (w 0x340428785e50c7a 0x10cc51f8c2319d2 0x20ec38f8cc4957f 0x321c61b471f9692)) (q (w 0x1a9c34f85e517ef 0x75424f8a3b0e3e 0x1e0455f88f506be 0x23c45a4883b1216) (w 0xee420d471f9702 0x18f437186f906ca 0x33a41788d010bee 0x2ccc2054781947e))) (q (q (w 0x7543718a3b0bee 0x20543c088f5160a 0x29f43c68a8b0fb2 0x142c3e087b914ee) (w 0x197c219871f0962 0x2e0460a883b10ba 0x23e418781c11692 0x242c64486d9159a)) (q (w 0x102e40d8b66861f 0x322436c830f13fe 0x28ec1fe8c12861f 0x6ca32fc8f5113a) (w 0x28fc611871f9916 0x23ec0af8c1c8f03 0x1f423981b10366 0x103a40dc4a1093a))))) (q (q (q (q (w 0x43c16388f113e6 0x10cc22e850f0d0a 0x27cc40d883893e7 0x24043c088f50cbe) (w 0x1d1c3c6890b1052 0x16c43ea8a7d0fc2 0x1b6456688f90db2 0x6d232fc7ff061e)) (q (w 0x20a60af85471712 0x23ec1f68c2311e6 0x119423988f5113a 0x127403e835f011a) (w 0x27ce5a4883b0942 0x313c44e80f11985 0x1a1432787dd05de 0x33044f9845d19c2))) (q (q (w 0x305442e803f0382 0x30ca078cb491076 0x117460784a11936 0x28a40788c370b8a) (w 0x305441d885d007e 0x197c216842b1692 0x23f43ff88f9061e 0x15ec36c85af00c6)) (q (w 0x36d432b83d881e3 0x135c21888fb0122 0x6f428e84c909a6 0x48c2d887e10e8e) (w 0xc3e250849d00ca 0x195c2e28cf10861 0x11045b3809507b3 0x3162187c6d9061e)))) (q (q (q (w 0x2e7465a451d8c96 0x197e36c8acd0cae 0x1a8c0a480df1b69 0x30cc2668a850aaa) (w 0x1f7621886c30942 0x21f43ffc5970e0d 0x23cc2078cb30772 0x11143428757058e)) (q (w 0x1a8c2e285e50ba6 0x143c25880c90d3e 0x1b0c3ee84330a16 0x23d428e865f0862) (w 0x1d1c3c688f90f02 0x1f5453e87e10eea 0x2b342d887d913ba 0x2c92187c6d9061e))) (q (q (w 0x197e2508d3109ae 0x197c22083d916cd 0x195c65c43d98a3a 0x32840468c33113a) (w 0x1b1452a465f8942 0x32d433e868316ce 0x1ffa3abcacd0cae 0x33e4627887d065e)) (q (w 0x19f4342865905de 0x1b0c351869f0bca 0x127c54e8cbe8fbb 0x142c69888fb0f72) (w 0x1ffe25884d1099a 0x1ffc34f87dd0b89 0x10cc3ab84310d86 0xf6447c8acd0cbe))))))) (q (q (q (q (q (w 0x2d2442e883b0a3a 0xc3e36c830f182a 0x1f843a381bd0a35 0x127403281230b62) (w 0x48e18784390942 0x23d4699881b11cd 0x1b1418686a2837b 0x2b1c0178c4f1586)) (q (w 0x181c33e85f30cb2 0x1274032882107b3 0x326228ec9030942 0x23cc0ad8c3b0cce) (w 0x227408788f107ea 0x14340488db50042 0x147425884d90a16 0x1f40de89031866))) (q (q (w 0x10ac45d88f70942 0x1f5453e87810896 0xc3c2d887e10e8e 0x48c47c86d9159a) (w 0x48e51988388043 0x8421d845d1202 0x192c3414021861e 0x23d461982f1037b)) (q (w 0x10ac250835f1942 0x147422e81228a3b 0x20ec01f8a291202 0x8460a8b4910ba) (w 0x16bc2bd80f1061e 0x2da2010c06311fa 0xf4c3e240638922 0x295c21240f18772)))) (q (q (q (w 0x48e2d887d514fa 0x2002187c4450945 0x158447d855b17be 0x242c1e9c8fd0042) (w 0x14762ad8bde884b 0x147447d457b8042 0x147647e80210ac2 0x23e448181ad1041)) (q (w 0x197e2e48d6c8b5f 0x95e36e845504ad 0x1d5e3ea88150b6a 0x2b0c0a484cf0aa9) (w 0x1f401784310362 0x17b425085f50c0e 0x2b0c2588d688f8b 0x1f1421984450a16))) (q (q (w 0x156c618847508d6 0x158447d857510fa 0x1aa43ab8a7d1392 0x15b42b8866b0ba6) (w 0x23fc47b88fd0042 0x17242d7865f1212 0x241c212890b0a3a 0x242c28e89031042)) (q (w 0x2b346b688208cbf 0x17242d785050cbe 0x23f4212851d1206 0x24455044259216) (w 0x155426384d50862 0x22740b4855708d6 0x156c2ba887d084a 0x84485856111f6))))) (q (q (q (q (w 0x180c349451d91fa 0x2424354875715ae 0x23dc47f85d31a7e 0x12c4400866b0b92) (w 0x5a42ab84730aaa 0x109444e88fb0ab6 0x15c42ba887d120e 0x242c01085610ada)) (q (w 0x11cc41c45af91fa 0x15d443e81690aae 0x842b088fb0ab6 0x34fc400460391fa) (w 0x180c48085af159a 0x155c23985c90a3a 0x156c212889d02d2 0x158447d857510fa))) (q (q (w 0x5a647e80211216 0x242c2b088fb191e 0x35a2212c8fd0042 0x16ec2f9451d89b2) (w 0x2b0c21884450c0e 0x155423a846b099a 0x1bc469245af8aae 0x181448487570d4e)) (q (w 0x1d044e485f30ef6 0x12842a78db5005e 0x19ac2e988f711fe 0x11140b988f30292) (w 0x20042d781711586 0x14742b685710af6 0x23ec2ba887d02d2 0x156c47e890b0ac2)))) (w 0x15ec41c45bb8042 0x23ec2dd89010c07 0x8447e890b0ac2 0xb77))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(16,15033811036),(21,69521130735134064464044180),(43,262473514573386303199385239579),(49,121510196502728),(72,10671505551),(74,1094505017351143598),(99,1139516821281816744),(120,792358096674445534290504523808),(125,121508719665298),(139,1094503916161794222),(140,126458200129611),(142,123708749971630),(145,156547503123621811077211596800598703620128),(146,3514711),(147,127008022913159),(151,136905372827879),(180,1135040162038136864),(189,986383986577334406),(196,9150666051479267770566),(206,891808394335355014),(214,15503909038),(222,139104396075184),(266,91819019944070),(267,94018043199622),(268,98416089710726),(269,124804368777350),(272,14905419600110310195234),(273,92918531571846),(274,95117554827398),(275,99515601338502),(277,623997044361407792909817381064),(279,194620672491619),(283,1324114368224616454),(290,819750800968704134),(291,1035927981128999046),(299,511804786775564539325184919369362681987138),(300,127243279689435022388150280),(310,7416487435123968778406),(314,1342130966025822218),(318,1058439931279917086),(320,9187523510829667696793),(321,837765199746654346),(322,1053937981860438154),(323,1053944578930204810),(381,1139547611030405333),(382,1697910392007360544),(386,282280554095039643588122443794),(387,11289920815357093109778),(391,127007150162055),(394,837769598330101906),(395,1089973376620331187),(396,1089973376486105234),(397,1089973376620322962),(402,16617053857906804222971012032785301525),(405,517249969341432039186687935647780430217282),(426,986403780672577675),(427,837771247530205330),(428,833261599850815622),(429,14020088512500852293692),(431,783704956753944609),(432,8080642287067997151265),(449,12618009843415447429145),(450,136904768413865),(451,73148129640483476968161425),(467,2842945),(468,12618482721376321060879),(470,851278747542053002),(471,15503909074),(473,76473708765686172443377864),(474,136905574195431),(489,131956429144189),(492,42041764588988573986669798146087968906),(515,76473745650166570851860680),(517,76171477306278366437531848),(522,1089992070801309901),(530,1135030265829507104),(532,14794739153262386675778),(539,1468229558448218118),(563,1486246157188956235),(564,1486246156249423882),(567,116561857282187),(583,133605763907758),(608,12470404365078758055954),(609,2312442308819152052944432278290450),(610,12470512453668838203410),(644,309514329667067985549920043037),(654,1094495670428213395),(679,120410684637339),(700,2515266406971510306941989988876316),(701,129207650443438),(710,1292583676697788442),(719,15101075609),(720,12987016787981636993041),(726,626472924439951530761601597614),(727,601711705396713269388786221202),(733,1135030263077339168),(736,136355079839911),(738,15705358563),(739,16242229475),(740,16242262243),(765,20106703344301110340738612848971055138),(768,13282196226605860044872),(769,123160000577639),(779,1139514621251879069),(795,1058470171004756141),(801,129206844981390),(802,20771479616325677961960456857401491490),(804,13429734148749316948012),(820,931027628072796158036596424736),(823,76171292834334579537698990),(828,132506990256273),(837,76171255940846431783051478),(856,9335174027361318961352),(859,13724918087124272185396),(860,13724936101522781667380),(861,13724936103172250435636),(874,309514329667067985550121500704),(895,136355885326525),(902,14351864145614343323654),(903,10134601863),(904,14499438098204019736582),(905,14647012050793696149510),(906,14315123789751604543522),(907,2312442300355490579888528234397714),(908,14942159955973048975366),(909,15089733908562725388294),(910,15089887040847405711394),(911,103373709511025554413051926),(912,4125806661722910743014263376529046391998709826),(913,3514655),(914,3547451),(915,37782916774058281973399612),(921,3449113),(922,3514649),(923,3547417),(924,3416349),(925,3514653),(926,3547421),(927,11437373169657520209951),(930,9150593972441799458873),(931,3547423),(932,14499591230488700059682),(933,14647165183078376472610),(934,14794739135668052885538),(935,14499591248083033849922),(936,217710819360870),(937,940931153109499728499986358304),(938,3186983),(939,4594118226838975922699558120440898972495134752),(941,215511796105318),(942,262473513392650549699564290058),(944,3350827),(945,277328793864097631546246447120),(947,3186995),(949,11326598117525976858630),(950,3514715),(952,3449143),(954,3547447),(955,11548112178695171801122),(956,1418702609883824188),(957,3416379),(960,103373709983951347801317408),(961,80273610948675),(966,3547457),(967,3187043),(968,2028448957264014187361744988487686),(969,3187015),(970,14647165200672710262850),(971,3219811),(972,14942313105852063088706),(973,15052993570294320398402),(974,5111598070406611396598679074111520),(976,3318087),(978,262473514573386303199385239562),(979,3252579),(980,986399382491603098),(982,127008760971399),(984,3187027),(985,3318099),(987,990912324880752787),(989,1544788004676763680),(990,990463861641951598581708914770),(991,11585118278274758623261),(993,3318105),(994,3189334633977633641538071015078133233715773471),(995,15503999111),(997,103375185313602399407587400),(998,837771247731761298),(1001,711649014735487006),(1005,132506923581645),(1007,1035908187906162790),(1009,1089951383434608754),(1010,1080944184179867760),(1011,702641815480746012),(1015,76473745668173269692678301),(1016,15503802569),(1017,14610325769466728251436),(1020,1116972981198831736),(1021,1053922586415644778),(1022,123709219758280),(1024,16108044462),(1025,1860050425496748082),(1026,3416435),(1027,3449203),(1033,1292566082363998234),(1036,123616834470152191827386402),(1037,86446866963969019050459167),(1040,15436464235),(1041,15705358510),(1043,1139547611231781084),(1044,27808651491856696255627278),(1048,1080959577744744497),(1052,15704899687),(1069,684627416971264024),(1085,810746350761476242),(1101,11806208973589243494429),(1118,118211795427475),(1120,819735405792378934),(1122,837749804301860922),(1124,864771402066083904),(1125,37388432034946457593923813143611138077),(1127,963869287847886934),(1129,981864992377716826),(1131,1008886590141939808),(1133,9003105606939157643476),(1135,132505983885488),(1137,9335169526511208865992),(1141,1562766664964194318),(1143,1134987379708313724),(1248,133605361377478),(1249,557131354769409613281387831383),(1250,126453434687504),(1251,16108011694),(1252,3383583),(1253,2629919),(1254,1445673074652561430),(1255,9150621011629736509529),(1256,95663618760731),(1257,9150666047626010296409),(1258,10551947470165694996502),(1259,6420237140058287759494),(1260,13557424273),(1261,1292568830941724704),(1262,3449209),(1263,3088705),(1264,36574286156377732283760672),(1265,8264979067335235330075),(1266,1094503917638443206),(1267,9002853376764601409627),(1268,10551929453568162258958),(1269,36574286124865180886564896),(1270,8486484160886587252763),(1271,2892063),(1272,3088695),(1274,3383611),(1275,1589803657770450970),(1276,8855148803293056737310),(1277,139104933011640),(1278,16617053857906804222948496783695994914),(1279,126458200146120),(1280,129207382008018),(1281,1139544860908855453),(1282,13288792199),(1283,13651108587331591225387),(1284,86441553801713007995387935),(1285,708131022280062442320593084447),(1286,8855139778499468304443),(1287,1163335),(1288,1445722007819452472),(1289,118210788794503),(1290,16108011627),(1291,10551947470165694996494),(1292,86441775180659589822799886),(1293,1008885485730537503),(1294,1094477525801844870),(1295,11437526296992653131814),(1296,11585118263981107462170),(1297,11806479192865622130736),(1298,1135043461982617785),(1299,10551974489564368805902),(1300,132506654941320),(1301,2629947),(1302,1445688469694595114),(1303,309514328670813196232205615135),(1304,8154325639884241059904),(1305,139104396075240),(1306,1139547611231568050),(1307,1139543212648317130),(1308,19647258394216945615552526),(1310,1589839395187032124),(1311,1581086),(1312,5940563246797531381790),(1313,963850593868234838),(1314,3121523),(1315,3514721),(1316,2892097),(1317,1445708812874547232),(1318,3121439),(1319,1292586425543950368),(1320,3121473),(1321,37783211921949165393018909),(1323,3383643),(1324,1562802403186180128),(1325,2842939),(1326,2580767),(1327,707150362641645626),(1328,3121499),(1329,15503909066),(1330,139103322218696),(1331,139102919434394),(1332,3383607),(1333,36574286084320138514333728),(1334,2629943),(1335,1445686270402805782),(1336,1414228693312036890),(1337,12654984380961251581974),(1338,1292563883072208918),(1339,3449175),(1340,2810143),(1341,26599578080260235488083990),(1342,3383639),(1343,3088727),(1344,2547999),(1345,9150548936445525671993),(1346,139103053766856),(1347,9150593984536427307062),(1348,2892119),(1349,3416445),(1350,9187347831406638301320),(1351,14315123807345938333762),(1352,29319845722916825407553568),(1353,8523413684432927465505),(1354,18136064257745605194104854),(1355,1139547611231699122),(1356,1139543212648112327),(1357,1094504467595583658),(1358,3416411),(1359,2842967),(1361,139104933011688),(1362,9187528005075795230806),(1363,139104395829424),(1364,1085494517078237350),(1365,1085494517078286505),(1366,16712106041),(1367,529890930916863476570406436878),(1368,120960977617035),(1369,131957100101662),(1370,8486484121853924925523),(1371,8929260079443331440723),(1372,1134992872366907451),(1373,8486340029205837258813),(1374,8929061886975671803965),(1376,19647110820264355939139598),(1377,95667310641286),(1378,111063963148427),(1379,16174620839),(1380,16108044391),(1381,8486340030308973068315),(1382,1117010367009792089),(1383,32039338462675541940060166),(1384,1139539913106604205),(1385,15503310983),(1386,3039547),(1387,3383667),(1388,3039553),(1389,37783211921949166198521888),(1390,986406530055766216),(1391,2332704912893443004169322554933270),(1392,3039543),(1393,3088699),(1394,3121529),(1395,1855518784631537696),(1396,1445688469694595098),(1397,16616688732438838669006218255830958086),(1398,2028404384168011861222355525255174),(1399,1693481561117065272),(1400,13872496542212319518776),(1401,13872496542762679066649),(1402,9298275992726473170974),(1403,16174129201),(1404,9150639008432972570679),(1405,13651153631026661179442),(1406,36573843362457421347078166),(1407,9298167940976341516444),(1408,1116976274834137143),(1409,1445688469694529562),(1411,6863008486290155315225),(1412,3121467),(1413,129207784136843),(1414,129207314727054),(1415,129207784038539),(1416,11806461178466844147744),(1417,1139543212648317098),(1418,1666466560019808306),(1419,139104060407925),(1420,139102985822269),(1421,1139544862318485724),(1422,7084261359569871495198),(1423,13651108582383788974135),(1424,1139531116342493384),(1425,1445686270402904086),(1426,968389381894381715),(1427,139100838338653),(1428,139104060407989),(1429,11585073225236054728730),(1430,1103514963975757970),(1431,132506990731465),(1432,133055538454729),(1433,16175136817),(1434,1139545411738575036),(1435,76473265796096880548749403),(1436,36574286084332234618626073),(1437,129207314825370),(1438,1139547609688088764),(1439,11584825526706189361181),(1440,9150449786876590481433),(1441,12886204480),(1442,15503794318),(1443,14430052502),(1444,95664021446673),(1445,11584848044704326213661),(1446,123709488201878),(1447,1094495120404332698),(1448,127008023068814),(1449,1269899),(1450,118211728736455),(1451,123709890977992),(1452,7084252354570109820987),(1453,13557424287),(1454,14430060745),(1455,12885426206),(1456,118211594117267),(1457,120410617782426),(1458,120410751983816),(1459,1117025214578606280),(1460,121510196510920),(1461,1135044011537268948),(1462,15101288648),(1463,95667176087585),(1464,1121530463741853896),(1465,963865985487167571),(1466,819750799894126649),(1467,133605361377430),(1468,133605831188693),(1469,129207784521867),(1470,15772377286),(1471,16712106153),(1473,1292586425544015904),(1474,29319845722898681519357974),(1475,10551929440923711389721),(1476,2842911),(1477,1418651476888338446),(1478,309504657042854804172140847118),(1479,1099011915513651410),(1480,1292566082363932698),(1481,1139544860908822701),(1482,16926990841650492131688462),(1483,129208053055693),(1484,11806479192865420607517),(1485,1135037413930541228),(1487,109412682498185),(1488,136905372786864),(1489,27808651491856696322809878),(1490,16174678121),(1491,16174096433),(1492,13873036977466138624049),(1493,931027632500050764523907579929),(1494,1135039612953886941),(1495,29319698112917294823981078),(1496,29319698112917294823981070),(1497,10551803340134145040406),(1498,5756068777307792465944),(1499,127008023134358),(1500,12765709902292852490266),(1501,1562802403186245664),(1502,29319845736440270149648410),(1503,1562812850090295378),(1504,1035948325181432008),(1505,1139539913509396685),(1506,139103993348301),(1507,9003002017000365203609),(1508,1441240395807162424),(1509,8966176068551625236614),(1510,1292563883072307222),(1511,16926990841650492131721238),(1512,1654799),(1513,15100747921),(1514,10551929453568162258970),(1515,26599578134303431016497166),(1516,26599578080272879938953242),(1517,13557391499),(1518,15906644173),(1519,129207382007982),(1520,1058472370632294600),(1521,130307229122760),(1522,139103053611165),(1523,1761415),(1524,1445724207111176252),(1525,1711502556964552764),(1526,309517654397557380915957006361),(1527,15772434571),(1528,783713206245531681),(1529,129758144315531),(1530,102816014934049),(1531,1135039612953886923),(1532,14430126215),(1533,1654855),(1534,1654919),(1535,136905573720217),(1537,2515308503280075497729613917339700),(1538,13651540937295543025707),(1539,29319845722928921511723030),(1540,940929335145896711482962829362),(1541,136904701657257),(1542,12765561280205473407007),(1543,9298276039463033012434),(1544,1589837196700745816),(1546,95664021446681),(1547,1058441579742765190),(1548,1139544312227045589),(1549,8707854090374562619507),(1551,11806780993964106711072),(1552,5132051341429269262949304771518555),(1554,132506990280809),(1555,16443515093),(1556,86441553801710807428620317),(1557,15101173963),(1558,282280554205729115229634494482),(1559,133605831123122),(1561,128657491853510),(1562,9298253519815964319918),(1563,1135039612953886924),(1564,9335151511563212128460),(1566,1012672734756945604285477224482),(1567,4612172457219889520669),(1568,1117019712858628185),(1569,1121529914053157077),(1570,1040440927007686794),(1571,7626978365443035687995720333975584),(1572,36573843362462369216593952),(1573,1163339),(1574,72846488039968136470396960),(1575,98967724851368),(1576,134156727500883),(1577,134156726722611),(1579,86441553801698162977775641),(1581,1715904447336759322),(1582,616566985867709920896671514656),(1583,1094490721619607699),(1584,4612208486017445355549),(1585,4564020058271003421383545512935453),(1586,1035945575664124043),(1587,8634112174271495766216),(1588,940939013525403965817992208413),(1589,1292568831210225696),(1590,2434178864865468816033824912195636),(1591,626464158657577913406034534427),(1592,12618482751613226860566),(1593,284744042757759830836367278102),(1594,309521584070549411513952895005),(1595,9298240006267967611082),(1596,76171182140359338062610634),(1597,73450914551747043317366922),(1598,849303339624973870246088081440),(1599,2271899778577775247328590166507564),(1600,2271899778577775247328590166507581),(1601,2271889873848535090615370251567138),(1602,13651113095330674655303),(1606,9335174026811160248477),(1608,131956093837486),(1609,32947139632030936394186758),(1610,76472675527300427052957844),(1611,1121530463137849543),(1612,1837524727892598790),(1614,120960977616923),(1615,120960977551387),(1617,10552235715936553009183),(1618,14429634643),(1619,16711614581),(1620,12765709898993713274909),(1621,1139545411738632373),(1622,9335169527061367455956),(1623,3039579),(1624,9335147007963383423150),(1625,29319845722916825340444701),(1627,1139540461520126109),(1629,1666456664415027250),(1630,1121529913046376658),(1631,1558357077675171922),(1635,1058466320633446545),(1636,11806353092076122865689),(1637,783713756471517208),(1638,1089990971021230278),(1639,1089998118048161993),(1640,15772262598),(1641,1085494518957662409),(1642,132506721919145),(1643,27808651491841852848709646),(1644,1558361475721682970),(1645,14430126103),(1646,1121523315976626377),(1647,127008023060630),(1648,132506990485703),(1649,9298280541963685626060),(1650,133605092409491),(1651,127008022667399),(1652,132506721984657),(1653,76171477315286115515269330),(1654,1094504467595583690),(1655,931043344219167655751412547668),(1656,1139544311555875029),(1657,1044962121573015718),(1658,1139544311555596466),(1659,846853145309220565352855535686),(1660,95664021446685),(1661,14020088509750529499195),(1663,1085496717980950733),(1665,9187573055923731357870),(1666,1715924790516842528),(1667,37783211944482009621430304),(1668,29319845722916825407619104),(1669,15100805213),(1670,9187573055923731366062),(1671,1819510327235371014),(1672,76171514208777561670738094),(1673,127008761258150),(1674,127008022642823),(1675,29319845686869884500394006),(1676,1396214294534086678),(1677,128657491943625),(1679,63475173277808086433841299),(1680,8929215044004330766538),(1681,11806740461567460376605),(1682,777500098112323837167787278395),(1683,96718677800186443045756969),(1684,1135039612953878729),(1685,14429085719),(1687,76473708765689470978261197),(1688,95667310698639),(1690,1135044011537342665),(1691,121510733349021),(1692,1139547611097555113),(1693,1139540462862180509),(1694,11585338992043653046298),(1696,37782916796576829731733536),(1697,8560329705972183711912),(1698,1139544862318362829),(1700,9298280542513911357651),(1704,1121528814004502732),(1705,1121523315976511686),(1707,9298280544163245916381),(1708,9298280542513911357661),(1709,132506923630797),(1710,11584825526705652490269),(1712,9335110968169972957372),(1713,136904768495769),(1714,11806479192865622130720),(1716,990912328638898323),(1717,11806479192865622065184),(1719,1139547610493149365),(1720,1139547609687875765),(1721,1139539913106366621),(1722,9335174032306101125288),(1723,7084346957107501006992),(1724,15101239470),(1725,1090000867968205002),(1726,8707921676811948867783),(1727,136903493353653),(1728,76473560885451966210875483),(1729,76473228844061388218015835),(1730,960671696029296940649682370594),(1731,1094498968963268755),(1734,616566985867709920896671506464),(1737,10551785325735635533849),(1739,1711489362825150524),(1740,120410079993883),(1741,16712007737),(1742,1139544862318100653),(1745,1139547611365736648),(1746,614471),(1751,136904903041198),(1753,127558852821207),(1756,129206845006024),(1757,1067455377946534026)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ec61a8d031a21 0x8447e890b0ac2 0x199c5ef89028cbf 0x16ec566865f1202) (w 0x158447d8169084a 0x842ad88fd1216 0x146c06e83ae82d3 0x6b447c44258882)) (q (w 0x38406c8bb68b77 0x18d423b82828cbf 0x360c59b87dd8c66 0x239e41c87ff8c96) (w 0x16ec48085c7138e 0x840b488fd11f6 0x27ce3ff89c68b77 0x97c2f94a3b8b8e))) (q (q (w 0x1b2c3058463189e 0x360c64687ef0862 0x97e2b1887d0ab6 0x29f435388150db9) (w 0x17dc13087cb1b02 0x2a3c2fa85ed0f26 0xecc656844b0c56 0x157c2ad88f711fe)) (q (w 0x174c48384b90aba 0x19d436e43b39212 0x20143c68817081e 0xf8c34788f51016) (w 0x18ac3848c1b0772 0xecc21681890b7e 0x842b1887d0ab6 0x241c2dd84b911fa)))) (q (q (q (w 0x2424482816911f6 0x23ec24e846d04be 0x97e47e802102d2 0x12a42ff8c110b69) (w 0x2a3c3c987ca8767 0xee41f18c1e8bff 0x1b7435387070f27 0x12a433986770e42)) (q (w 0x20143ec88150b6a 0x1ee453b8a7d0f1a 0x97c219850b0f82 0x1bbc2ad88f711fe) (w 0x158c43e855d0abe 0x16ec25c88fd0042 0x5a430e88fb120e 0x202212fc9050ba6))) (q (q (w 0xb1c3c944a9824a 0x1824405867f0f1a 0x1c2435386170d1e 0x1ffc3258b1b0b7e) (w 0x158c43e855b04be 0x16ec25c88fd0042 0x28ec0b488fb120e 0x23ec47e802102d2)) (q (w 0x313c6b7824484bf 0x1a1433e825b0552 0x18142f685ef088a 0x1fbe2178d2e8e43) (w 0x36043c986091665 0x1e343ab86a70e0e 0x10cc28587c114fa 0x23dc47f87ef1866))))) (q (q (q (q (w 0x19ac2b1887d0ab6 0x174c40087211212 0x1724010855f0aba 0x241c47d84b904be) (w 0x28ee47e81690b76 0x1c243678659189d 0x181c30b8d810862 0x158c43e855b0c12)) (q (w 0x240c51d882094ab 0xe54376425f84be 0x3602550c60d1477 0x200255fcd831aea) (w 0x2afc2e482810c0a 0xa0647e80211542 0x8447e89f302d1 0xa0448085c71072))) (q (q (w 0x97c566852710ba 0x23f447d85bb0a0a 0xa062bd825f82d2 0xd622bdc43b1aa5) (w 0x17bc3748445158e 0x10c430286c90bda 0x20021acc57b080e 0x1a341d045bb8502)) (q (w 0xefc2b9877b0eae 0x23cc43e87411392 0xfd40b681b111ea 0x914561889d07de) (w 0x23fc03e802f0376 0x12d42e988fd11ee 0x2ac448381ad11f2 0xd6448485550292)))) (q (q (q (w 0x156c258855108d6 0x5a42dd866b0042 0x17b42fa826104be 0x6ee25082810b92) (w 0xc7c145827315d9 0x10341d083a304a2 0x23d408683bf081e 0x1c9453e8781035e)) (q (w 0x1f843ea878d0e8e 0x27ce45d88f711fe 0xe841b2868d14d5 0x23d420083bf06c6) (w 0x27244fa8a7d0f02 0x31c200478191e6 0x1a9c1b2870706c6 0x1e0440a87570dc6))) (q (q (w 0x23dc47f85f70b82 0x6b447c84b50ba6 0xd644848149120e 0x19ac14085c908d6) (w 0x5f40bd85510b76 0x21f42b980df01b2 0x6ec2228ac302da 0x156c25885551562)) (q (w 0x8447e825f02d2 0xe843468256818f 0x1e143c489f513ba 0xfbc47a83bf1a46) (w 0x31c3428d43058e 0x12d42e988f711fe 0x172423583591212 0x16d42b985bb0cd6)))))) (q (q (q (q (q (w 0x21f40be88f313e6 0x22745588ac302da 0x15440dd844502f6 0x156c25885550292) (w 0x240c25e81690042 0x6b447c89070502 0x17ba063c8fd04be 0x31c0bdc609158e)) (q (w 0x31e14085c90b76 0x16d422684850bfd 0x29dc3ea84e30a16 0x181c3a189c90862) (w 0xff444e88010f8a 0x17b4130802f048a 0x23f447b88ff0bea 0x23e42e980210ab6))) (q (q (w 0x31c14085c9035a 0x127423584750942 0x96c12241bb84be 0xc04503839e84af) (w 0x23c41dc80f111e6 0x2ecc07e836281e3 0x185c627887d065e 0xd9434285c10c12)) (q (w 0x23d4207840d058e 0xfd41f7889d11e6 0x19641dc80f107fa 0x1d5c3538c1b0e0e) (w 0x24243f7843109c6 0x200433184850e42 0x1c9440287d90b6a 0x29dc53e878d0e8e)))) (q (q (q (w 0x10ec28587c10f72 0x23dc47f81bb0866 0x5a4010855b11fa 0x17240d688f90ba6) (w 0x31c48382811206 0x31c2d68acc818f 0x5a447e81ad0502 0xa0441c40c784be)) (q (w 0x313a063c0c71202 0x344c19985ed04c2 0x45c352869f0876 0x15ec04a40f18b86) (w 0x16d20ddc5c3104e 0x1f6440a8cef0ce6 0x1e6453b8a7d101e 0x25458b425f8bfe))) (q (q (w 0x242412f844b0766 0x23e407884b10376 0x170c3ff8905035a 0x156c47b88ff0ba6) (w 0x15742af86890dde 0x23f447d80211b06 0x28ca04ac169018e 0x1a5c30b81170c26)) (q (w 0x1ffc3258b1b0e12 0x45e2b1887d0ab6 0x23ec08b8095138d 0x23f40108169018e) (w 0x150453886a2812b 0x27d453e850b0962 0xee43c988f30f0a 0x10c4361870713ce))))) (q (q (q (q (w 0x1a14219843b058e 0x158c43e855b1866 0x2544008c2114aa 0x840b488fb018e) (w 0x6ee0d688f911fa 0x10c432b882716cd 0x17146788d1b04bf 0x3194217847a8503)) (q (w 0x97e14089ff04be 0x25448181bb1041 0x1af45bf8d80812b 0x31c47d8c410377) (w 0x23f404a802102d2 0x271c08b828086b3 0x156c0dd8acd06b2 0x8447d80c702d2))) (q (q (w 0x154204ac09511fa 0x6ee2358a670a9e 0x2540638cb102d1 0x11141218aa88503) (w 0xcbc5618315189e 0x155435183ab01be 0x153c2d742439562 0x1c1c32c824309b2)) (q (w 0x1a5c1ec42438e06 0x127425085ed08ea 0x6ec218843b0c0e 0x156c14082430d86) (w 0x31c04a81690042 0x24043018094818f 0x10f42504095818e 0x5a62208360818f)))) (q (q (q (w 0x90e21884cf1ad1 0xe1c23a846b1586 0x2a4c5a484451076 0x34a45ef85c902d2) (w 0x21f42ad8bdf07a6 0x158447d80950aea 0x208c47e80211216 0x158447d855b17be)) (q (w 0x5a647e80211216 0x127c25084751889 0x34c40488bf08503 0x5a428e82810123) (w 0x158447d857510fa 0x254010855b1216 0x331c41c435991fa 0x147404a8b491076))) (q (q (w 0x5a42ad857510fa 0x84485856111f6 0x5a61ac890111fa 0x15221acc4b90a19) (w 0x1284232844116e6 0x305c4004361893e 0x25404884a1088a 0x3054665409191fa)) (q (w 0x524637889d037e 0x142c3dc8a9d06c2 0x10ec47c84310972 0x128423684330882) (w 0x4fa1b1c1c1093e 0x68c0d480d90156 0x73c42e80ef0157 0x23447a889d07c6))))))) (q (q (q (q (q (q (w 0x244400836306be 0x2542d581c10ab6 0x23ec2b1887d02d2 0x2dbc48388fd0042) (w 0x185a048c8fd012a 0xd8e05c80b704ca 0xe1e5a98073034a 0x1c221d5c4b90a15)) (q (w 0x10c4249849506c6 0x10e42218ac3117a 0x10cc1c383ab11f2 0x271a1b1c49f0942) (w 0x11b463d40918122 0x127c25083871002 0x156c0b480950382 0x3c432e43b38042))) (q (q (w 0x6a40708499055e 0x3bc1f187090346 0xecc1af8d3111ea 0x2540e08c1510ba) (w 0x5a447e856310fa 0x2dbc4e380210ab6 0x23f447d80950122 0x227408981be8123)) (q (w 0xd84561814902be 0x239a078c4a1088a 0x2a7407889010b8e 0x7041b183870f72) (w 0x241c60a885d0b56 0x21f40488bf511e6 0x156c0b488fb0ac6 0x3c647e80950042)))) (q (q (q (w 0x23d407783e30155 0x156c078835f1a62 0x23ec2b1887d0382 0x5a460a885d0042) (w 0x97a055c8fd012a 0x45c2ad842b1842 0xe1c23d40f191f6 0x295412f4113893e)) (q (w 0xd7c47a8ce908ba 0x45c0788c330226 0x2445a4883b0156 0x156c47d856310fa) (w 0x23f401080950382 0x90c140409182d2 0x3252055c4a10876 0x34c447a816d01de))) (q (q (w 0x2ac41040f186be 0x3c2055cbdf1206 0x21f460a885d0382 0x21f40dd80ab19f2) (w 0x2540b4809119f2 0x2dbc47e80210ab6 0x16f2010c09511fa 0x256010809183f6)) (q (w 0x1452055c6a914d5 0x2f5a078c43909ae 0x82089c1030972 0x16f401041178b6e) (w 0x150c54f851082d3 0x18bc50e83b68377 0x271c61b867d08ee 0x23cc0dd84b9120e))))) (q (q (q (q (w 0x10f447c81031746 0x10cc21d843908ba 0x47424f84a108ca 0x145a0dfc85d0042) (w 0x674003802d09c2 0x369428842438872 0x1d0c54e8a770a86 0x40c25c81b30e82)) (q (w 0x35e4344824311f2 0x1f444e88fb0042 0x10e45f3819c84bf 0x10341e583068503) (w 0x23c45ba8769172a 0x12ec0ae83f50006 0x2e8c2a1854711e6 0x12740ce84650026))) (q (q (w 0x1d0454e88bb11ee 0x40c0d989c90f0a 0x2422001c89d10ba 0x271c61b852d1a1a) (w 0x10cc21d845d155e 0xa0447c81030006 0x6fc03e825f120e 0x7dc47a889d10ba)) (q (w 0x7f40c8819703d6 0x47447d81690382 0x45c2ad85930b02 0xe04a890b0042) (w 0x168c2488a63138d 0x846bc85b70006 0x298c3448d7a8027 0x4c33e8b671b5e)))) (q (q (q (w 0x12445ee842b14c6 0x35e42db80030b46 0x296c1d140138042 0x24246be8b6a812b) (w 0x1a2448288011196 0x10ac4ff849d17ba 0x35e42db85a30922 0x15ac0b484b918c6)) (q (w 0x23e443e890b11f6 0x45e00180210026 0x1a0c48482c718e9 0x318c47a81171ab2) (w 0x4c47c89ff0972 0x168c2158bdd0922 0x15ac0b481c10b6e 0x21f40108d7911f6))) (q (q (w 0x4e48586890006 0x145208bcc910939 0x47421c849d0a96 0x20020b4c0210afa) (w 0x5a434485c70d16 0x65e00980210b6e 0x4740cb843b022d 0x8400985b70afa)) (q (w 0x240c6948820822f 0x10e424e8473032f 0x676010857d023a 0x34d20dfc79d11e9) (w 0x2774623425f8d12 0x20ac0f881ed0f1a 0x2c437989d7105e 0x171c342863d0c76)))))) (q (q (q (q (q (w 0x127c21d845d19c2 0x1a242398bfd093a 0x24240cb86a90382 0x45c0ce88f904be) (w 0x16dc2ad857d023a 0x242c01080130b7a 0x35e42d185b68027 0x241c247842b0006)) (q (w 0x5a408bc0210026 0x271a08ec0210b6e 0x4c48381170cde 0x343467141699002) (w 0x2aba0cbc42b0c1e 0x217444e852d0206 0x23e40e0820303e2 0x1a1431e82c7037e))) (q (q (w 0x10cc22e8ce100fa 0x704485849d093e 0x34a42e28c0e833b 0x24240ce84730a96) (w 0xc08e8169032e 0x4c4838117091e 0x35e42db855b0b7a 0x10e428a40038042)) (q (w 0x206c44e401389a6 0x1c944e3843b1a7a 0x27442a287cf0e8e 0x23e440084b90382) (w 0x156c2de88fb1662 0x165443e890714ca 0x45e00180210b6e 0x183c33e86fb0dcd)))) (q (q (q (w 0x842db8a65023b 0x23e20b4c1170006 0xbcc4e181f10486 0x128431a80b1053a) (w 0x184c22e86830b8e 0x23ec519864b0c0e 0x16dc53285bd120e 0x45c01080031af2)) (q (w 0x208208bc1691212 0x45c4818c330876 0xc2db8a650b22 0x2e2440d41178042) (w 0x6e4232889d0a8e 0x23e4250849d13a2 0x123c47d81ad0876 0x156c2de81c1022e))) (q (q (w 0x842db859510fa 0x5a640089c70006 0x6e42a388eb1139 0x119403e81c113a2) (w 0x28cc22e849d0942 0x21f42ad85bd11f6 0x123c0b485b70b2a 0x65e0018021022e)) (q (w 0x33842e286fb11b5 0x65c61984390876 0x123c21581690b6e 0x840018d79022e) (w 0x5a62bf85b6822f 0xe0108003022e 0x10c2010c6cb0dd5 0x4045ca411789fa))))) (q (q (q (q (w 0x6763628706832f 0x15120d6c49500f1 0x170c0c441b982aa 0xcc06e8214837f) (w 0x90e2b086d483e3 0xc92140c27f0c71 0x94414a848909de 0x1422179c18f031a)) (q (w 0xdec49143258aea 0x15845258d6a86bf 0xd8e2e1863a86c3 0x146a1c3c3c90df1) (w 0x2fa46b543b38886 0xf66239891487a7 0xff629c837b1a11 0x10f60ab815b0e35))) (q (q (w 0x123e1bb83cb0819 0xf2c20683270ded 0xf045818d6a864f 0x5640ae8718892b) (w 0x164c2c784308a13 0x32ca2a0c5b70a2f 0xdd4206454f8ac6 0x165c59e43758776)) (q (w 0x163e23689d88afb 0x164e007800d1181 0xbe01782bb04ad 0x2ef212bc2bd0d05) (w 0x242c942bb8ac6 0x16b61ff88f08b27 0x128a09ec2090279 0x16b444f42098126)))) (q (q (q (w 0x1be457b840e8b5f 0x170631186f48b77 0x17fe2ab80e10aa1 0x227a301c3e50e0d) (w 0x17ba30bc90f07e6 0xf04055466f8472 0x1b5604c84a08d17 0x1c862a48a9f0a15)) (q (w 0x2dc05c8265173d 0x69406981a88eaf 0xa9415487088ed3 0x91e13082468f03) (w 0x1e4e67685c318f1 0x1e764608a1d1b0d 0x1f1618586c10d41 0x2302152c2a50d05))) (q (q (w 0x6c23ffc0d916a6 0x10ec218481b829a 0x21e2411ca671043 0x22c250483983be) (w 0x2a142aa483b8886 0x22ee6ab86e690fb 0x2daa465c3010d21 0x2b841a8422b8456)) (q (w 0x1bb435383650d1e 0x7c428d48e78dce 0x8c457e48f38a2a 0x23ee2f685f50bee) (w 0x103a47fc2d90d05 0x29bc20849019606 0x242606d82189207 0x1a7c485c3330629)))))))) (q (q (q (q (q (q (q (w 0x134c35249c38d4a 0x1a7c19986a493a3 0xc5435249d789a6 0x240a4ebc4d313ae) (w 0x984122490386da 0x103a2f6c5ed0bea 0x5024f3c3bf03ba 0x36ec31949f381de)) (q (w 0x11042fa4a078c76 0x29be22f813e94ab 0x18ea549c43f0861 0x12c434a4aa988e6) (w 0x1c1424b859c955f 0x2b54349459d8e0e 0x2b0e1808692957f 0x1194566c63d0c71))) (q (q (w 0x2bde180834c95ab 0x2bb257ec4410a35 0x146a581c4230b96 0x9bc5664b0588ba) (w 0x137c27b8556959b 0x2b9437a44df86aa 0x30dc22e84a095cb 0x2cde30285ee962f)) (q (w 0x2cf617c83c3073d 0x11225a4c43b14c9 0x39c0c64b6b88ba 0x183c33e40e782a2) (w 0x194c1eb870482a3 0x2dfc3e6832d10f6 0x1a8434f80e30dd6 0x124c31d43d78d7a)))) (q (q (q (w 0x43c28647cd8c6a 0x228c0e9884096df 0x52c4484b73928a 0x18d25bac9371166) (w 0x286c5b94b818c9e 0x2e525cec1c1017a 0xfdc0014b95821e 0x3400487e2973f)) (q (w 0x3400488c497bb 0x343e94bdf801e 0x1b7a5f4c00f0012 0x3c4644ae595ca) (w 0x1b825f8c009001a 0x5e446442fd85fa 0x170c2fa417582ea 0x2fd62e185ee82f3))) (q (q (w 0x23fa369cb350da5 0x194c31a4b358cb2 0x1b4c3684c0184ee 0x24bc2b188808da3) (w 0x3046325867e8da7 0xd62609c4cb0861 0x125c32e47bb8f76 0x305e3538c50982b)) (q (w 0x306e215842d0b45 0x30563828c150e0d 0x307628c8bf90251 0x307e16e82d917d1) (w 0x1f4a610c2771701 0x16da043c0870116 0xbbc5f44c2396f2 0xfc09f4c3185d2))))) (q (q (q (q (w 0x192c6558b1a986b 0x30ee302867e986f 0x1c12152c6590549 0x22c21eac6cb07aa) (w 0xed4620c8af0cce 0x31161ea864b0d96 0x3352623c6cb0dcd 0x307c44e4c518c22)) (q (w 0x31661f688a298ab 0x318e3088cd50dd9 0x1c1a622cc4517d2 0x149c2614c6594ca) (w 0xc0424480e908a6 0x63c0c685b30b62 0x291c1d081b901ce 0x1e2c4fa8a570e72))) (q (q (w 0x55420687850f0e 0x2f944548879077e 0x79c383855b150a 0x216444f8c651156) (w 0xe2c1c683811146 0x22b44528365066a 0x1c12073c60f0d96 0x39c3754c658c96)) (q (w 0x318c5f486cb188e 0x1552073cc451142 0x9dc44e417382e6 0x31be2b088a8988b) (w 0x21e452381730b62 0xf041e8881d1142 0x79c1bd8a6b0dc2 0xc540058a0682e7)))) (q (q (q (w 0x2fa411dc23b0472 0x1a7c35286c11796 0x8e444e4c758b86 0x1b045f4860d0bde) (w 0x170c5f74c798b86 0x31e435080e30fa6 0x317a63cc4450b86 0x9ec67687d308da)) (q (w 0x10ec2228c790546 0x10c426887d298bf 0x317c31d87cd08ee 0x317e21d84450b86) (w 0x2fa463cc60d0bdd 0x11b4676865518ea 0x1afc36084310f9a 0x11142e18c5f0d3e))) (q (q (w 0x14a402b46558876 0x142c2a185450a42 0x1bcc4128a7d14ae 0x22a40d388790ad6) (w 0x22b445284d901c2 0x1f4a02bc4b1114e 0xcf402b450b97de 0x35c46d86a70dae)) (q (w 0x22e4607850b09b2 0x18f424b84990ca2 0x10bc23e846d19da 0x15e45b85c30c3a) (w 0x142e2e184d10a15 0x2fa4304823b0bdd 0x18ec3c982a31796 0x1b7211dc5c319da)))))) (q (q (q (q (q (w 0x21e42fb87bf15c6 0x8a415081a71a86 0x228417b8283075a 0x2fa430486808543) (w 0x18bc1508c21183e 0x2e040bd8be88543 0x16dc45585250542 0x69c43c417b88ee)) (q (w 0x198461f82af055a 0x350a150c8b90c7a 0xeb611482770c36 0x22ac451853902e5) (w 0x50c61183f110b2 0x8e42f7826904d6 0x2a6c1d68be90506 0x37c450817b0542))) (q (q (w 0x1f4c50e89090622 0x22e411d846508ee 0x1b1c28086c31152 0x142c34f8a010d4e) (w 0x15c2188b79185e 0x10ec4538655116e 0x10cc2e18441088a 0x5ce6228be880af)) (q (w 0x5ee26c84790fa5 0x10c211dc52d1671 0x1e4a150c64d0c0e 0x1b14150861b0856) (w 0x1a8461786c1075b 0x33b42f68be90612 0x14035827f04f6 0x27942e185f504c2)))) (q (q (q (w 0x9043e9427b80ae 0x1a7c350828301c6 0xa0a184c6c10f8a 0x38c18587d30482) (w 0xeb2185c69f0d42 0x2fa4184830b0d8e 0x17d413082a30c5e 0x9ec02b89e50b86)) (q (w 0x8fc1fa8282875b 0x21e452081a2847f 0x150c0aa855b0ac2 0x80c45145018a92) (w 0x14941b781411156 0x1f244ee86dd0dbe 0x229c11d88590a02 0x5ec26b80e11152))) (q (q (w 0x2274120827d0fa6 0x12c40f8823f113e 0xcfc3628c0f1172 0x1a9c363833d0672) (w 0x8b4184830b116e 0x27942fb85c30bea 0x33b4232827b00ae 0x17d41308173075a)) (q (w 0x5ce02b89e50b86 0x227412084770fa5 0x5cc31d80570bea 0xc34617417b8b86) (w 0x9845c082a117d2 0x18d402b89e50bea 0x8fe0bd85c302e6 0x6fe21686bf037d))))) (q (q (q (q (w 0x6fc607860b0861 0xc3434f8be90ca6 0x27942fa826101c6 0x5cc3e6863500ae) (w 0x5ee11f817b0b86 0x6fe5f486530dad 0x6fc11686c50cc1 0x1a8461784310c16)) (q (w 0x18d43e6823f02f6 0x27942fa826102e6 0x127a02bc5c300ae 0x12e40dd417388e6) (w 0x24ec296886082f7 0x248c296885e837f 0x1494296886a847f 0x21d4293899284f7))) (q (q (w 0x14e4433427b84f6 0x14e442c427d92d2 0x1a6c07183188613 0x9f44ba430b8666) (w 0x291437a427b84f6 0x2634293886e84fb 0x21cc29389908633 0x140624c8078875b)) (q (w 0x68c0d4870900ba 0x36c1ae890a80bb 0x30bc26485190d3e 0x142e02b88b486bb) (w 0x12e41ac84a90d29 0x19562158b168a43 0x1a06215847b093d 0x1eaa3e2c1c31b25)))) (q (q (q (w 0x7a4455489d8ec2 0x1c22485ca1b106e 0x3d40a349e58ca2 0x1b3e36784309437) (w 0x286a50ec3f111e1 0x11840a34a41871a 0x17c0d64ae38c32 0x2c5e1f78a1c835b)) (q (w 0x2dca59cc08f1a61 0x234043490b9216 0x236007887a810f 0x2c0a43dc1c318ad) (w 0x108426142138426 0x2c0e2e88c6c8987 0x2e723d2c41f0f49 0x10ac5e04b738356))) (q (q (w 0x19162e78644973b 0xff22fdc5cd0bf5 0x1cac04143fd83ce 0x1b5c3504bc18e26) (w 0xb8c3424bcb985e 0x315e23989d8988b 0x155262fc3d115b5 0x17a41234c6d8ab6)) (q (w 0x11943904037806e 0x220a2f4c49f0866 0x344c30d472183b6 0x24c3e94c758bde) (w 0x25c3874c7b812e 0x32261e4835a990f 0x322e31a87cd0cc1 0x24006800f0ff1))))))) (q (q (q (q (q (q (w 0x25cc3548976991b 0x60e06c8182991f 0x1bda648c0d90251 0x19fa64acca914c2) (w 0x12e4347462d8c5a 0x19643688d9c9937 0x34007821a8da3 0x3c10a4ca18012)) (q (w 0x22542b589849957 0x32ce35489229963 0x1a7a187c097061d 0x134c5fc4cb589a6) (w 0xd5623c83549973 0xd6a660c4b118d9 0x305c37b4a45948a 0x19944574c178a8a))) (q (q (w 0x331623989fe9987 0x331e45a80571161 0x1a42665c301069d 0xffc42e427d84fa) (w 0x2e4e5c9870699ab 0x5242588abf0749 0x1fea55fc5570aa2 0x33be007800d0012)) (q (w 0x33e60078009042d 0x33f637486fd0cfd 0x10c2680c6110dd9 0x183c37586c9154e) (w 0x19ec3744d038dda 0x52c4444d098e0a 0x35d46848d029a1b 0x340c1738d0107e2)))) (q (q (q (w 0x313e1f88c4e9a07 0x342668183dd07c2 0x3432688c8070e85 0x184467e4d0d82be) (w 0xbb66818d0905da 0xe441c58659189d 0xe2c6274cfd85da 0x2fe21c5c2ed0722)) (q (w 0x1b946ce439196d2 0xf8417382ed0cfe 0x219a176ccfd0716 0x235a1c5c10f0202) (w 0xf86006800f0012 0x313e0aa815f10f1 0x244a67ec14d1101 0x340e1c5885f0206))) (q (q (w 0x34260e581cf1091 0x3400780090fbd 0x2f760078bdc9a37 0x1f1268ec10f06a1) (w 0x272c5ea4d238296 0xdb40e6840c9a5b 0xe8402a82749a5f 0x12643304d31873e)) (q (w 0x45408d82168933 0xe341c081289a67 0x263a002c00b000a 0x34fe4c68d3d8cc6) (w 0x68c0cf80770b35 0x2b0e25c8ac28b37 0x32526a3c00b0629 0x16f264ac3d10ad6))))) (q (q (q (q (w 0x2542a34d4b83da 0x353639987d8812b 0x353e4898d0318e5 0x25bc6a9c66312e1) (w 0x355e6b986591aab 0x7040fe8d6b1281 0x117434285bd058e 0x272450b4d5f893a)) (q (w 0x7ac4b38785114e 0x127c03e85811abe 0x25026afc5bd0382 0x20bc3c68d6b0832) (w 0x357c44383c90df2 0x156c1638ce10c7a 0x1a142de81c10b6e 0x106624e843108ba))) (q (q (w 0x30f26afc7f50c91 0x15b43cd4c3d8796 0x9043d64d678ae2 0x34c410e82368f5b) (w 0x332c1808af7003e 0x8da6b4c9f514d2 0xda438e4d6d803e 0x11946064d6f86e2)) (q (w 0x25cc64788ca9aeb 0x35ee2e1896c9197 0x8da045c08b15a5 0x7c6bec7150eaa) (w 0x360e13b8a9a9b03 0x15d44b3851d110d 0x16ca6c4c55b0ac2 0x11cc2ff4d8b8ac2)))) (q (q (q (w 0x364638d8d669b1f 0x2f2a6c9cbfd1485 0x11d40f84d95845a 0x367e2398bfc9b3b) (w 0x11fc229829718fd 0x16cc2d886f909ca 0x1db452388250a8a 0xe8c04a877f13ea)) (q (w 0xf042b0815f092a 0x56c386409583aa 0x170c332896c892b 0x36960e085bc9b43) (w 0xf044fa8785081a 0x52423985569b4f 0xe8c0af89670b02 0x36a613783c11b4e))) (q (q (w 0x25c26d5c6050dd1 0x1bac5414dad8cca 0x36c64a08a2f1b5f 0x25cc4ba8d0b06b5) (w 0x25a40fb86eb1a17 0x34bc43388251b62 0xc041cf89f50f0a 0x244c4a083c112e6)) (q (w 0x199c55286e89b6b 0x25045178a830cc6 0x36ee160849e9b6f 0x36ea6d7c3651b5d) (w 0x18c64b786a10c62 0x42c1a8801b0365 0x29a44fa83a3087a 0x14d43c28d671392)))))) (q (q (q (q (q (w 0x2a0c535840d15b6 0x23344b5895512ea 0x25040ea83c11226 0x170c11c8c789b77) (w 0x256332809498f3 0x259c6dec2c102e5 0x9bc4b58955012a 0x233c63c896d12de)) (q (w 0x18c43538dbb0d82 0x25bc13b826f1282 0x1fce3a587f2812b 0x1bdc14b86710ae2) (w 0x36c420786a70dea 0xdac1b38785104a 0xe7c51789f506ca 0x75404a89730602))) (q (q (w 0xf0448988cd12d6 0x221a04ac26f1282 0xf046d48da71aba 0x1b04541896f04de) (w 0x2f2a6aec8a71282 0x1b5a6d3c5c318f2 0x36b2613c6ef184e 0x2f826d4c2690d0a)) (q (w 0x1afc6d484a104da 0xafc15a82c1184e 0x25b44b78277119e 0x1bbc6ae88cf1b4e) (w 0x2544b4863104ee 0x127a136c96f114e 0xb044b886830c5e 0x18c64b68665056a)))) (q (q (q (w 0x25045418bc91a15 0x2f861c686ea9793 0x2dfc5e44c279792 0xe7c4fa8785104a) (w 0x25041e089730602 0x309c4674d0b9226 0x34bc43388251a16 0xc041cf89f50f0a)) (q (w 0x244c4a083c112e6 0x19c40e0840e984f 0x17bc5528d0b8b72 0x16fc2ad82bf1792) (w 0x1a9c34886f50dee 0x209431885d3184e 0x1df44fa88070f0a 0x9b44b98301073e))) (q (q (w 0xf04489809512d2 0x9dc13788a71282 0x7042dd409592de 0x25c42db85bd0ab6) (w 0x9b64b683c10cca 0x174c4b88aa50d09 0x18c62f284a08b77 0x171415a82c10d0a)) (q (w 0x2f2633189710c3a 0x1a82613c2b50b75 0x357649580951792 0x233a6d3c66712d9) (w 0x25c42dd82dd05b2 0x36ec3608da70cc6 0x221a6d4c6a704de 0x156c2c08adb038e))))) (q (q (q (q (w 0x1ac03384dd0aae 0x2f2c11682870016 0xf043778c2f0d4a 0x25045418bc91256) (w 0x36a44b486a70c3a 0x24ac45380951aba 0x2e765ce8ce280cf 0x19c6d38663184d)) (q (w 0x1bd2033c92b012a 0x25d44658c8f0c3e 0x244c4a083c10dde 0x16ec15985ee9793) (w 0x198c333896d154a 0x27d440388251792 0x1724180839f0efa 0x25430e806712e6))) (q (q (w 0x25041e0891304de 0x57c5dc40679256 0x256232847312ce 0x36242ab81711b25) (w 0x16ee2b089670ab6 0x95c5b38ce10941 0x15d42dd88869793 0x25431c863d0df2)) (q (w 0x1e143c38a571516 0x309e1e081d5081a 0x10664ff842d0831 0x57c2a48a610de9) (w 0x1a944b386a70962 0x119431584730d42 0x2e5c5e4863d0832 0x29861e08c2712d2)))) (q (q (q (w 0x1e3434282c71445 0xa8437a882f1793 0x18f43508c2f0d4e 0x29841e08a9b0b86) (w 0x365464542a1914e 0x2a0c15089711b42 0x3032150c9410dde 0x7044b3840d074e)) (q (w 0x16f423284730ab6 0x25a45cb84190b6e 0x19944b883c1184e 0x11b431c43a792da) (w 0x3542530c64d0833 0x298437586ed0d7e 0x19944b883a706ca 0xe9e4b788a712da))) (q (q (w 0x30bc613c57b0861 0xa841d385c30f9a 0x9b2150c96f1282 0x2544b48785104a) (w 0xe843bf89f50eda 0x18ec239896702be 0x25cc18083c10b8e 0x8bc21e87ea874f)) (q (w 0x332c1d088cb003e 0x29a44fa8ad7143e 0xf0437788cd12aa 0x31fa465c9730602) (w 0x13ac22c848b0ce2 0x1b7c1ad86f5052e 0x20544128a230dc2 0x2a0c64788cb0f0a))))))))) (q (q (q (q (q (q (q (q (w 0x1bbc4b5895512ea 0x244c4b989410782 0x1ed426086949197 0x41c2f7843d0b7e) (w 0x332c1d08231003e 0x29a44fa8ad7069a 0x10342b685610f0a 0xc041e081d518ba)) (q (w 0x35642db4c5d8c0a 0x23344aa8c5d12d2 0x35a262ec9730dde 0x15438c87590ebe) (w 0x323e1d0801f020e 0x29a44fa834d1996 0x754517840d0f0a 0xe7a6aec3010782))) (q (q (w 0x27d41a68ccb191e 0x16e2647c30114d2 0x288c0e086711b2e 0x323c3c28825081a) (w 0x31744b88d5d12d2 0x25cc1e088cd12aa 0x31764b783a70ba6 0x323e32684710c71)) (q (w 0x15626aec6050dd9 0x18ec4b385bf155e 0xe8404a814902be 0x2564fa8a5715ae) (w 0x19c4557cca70de9 0x2543c28825081e 0xf040ea8d5d12e2 0x12c459d8966812b)))) (q (q (q (w 0xe84349814902be 0x342a6b4c9f515ae 0x209437b86f50ab6 0x2a943538d690f0a) (w 0x2544b486ed0dd6 0x174c4658c5d06ca 0x25bc4a083c1074e 0x25648989730602)) (q (w 0x18c2150c2a1114e 0x18f41d3c67d04ae 0x199c4b6866312e2 0x34a45b285ba8c63) (w 0x15d44b38887099a 0x1a8c31886f90ac2 0x18741e086ef0d4e 0x199c4b6866312e2))) (q (q (w 0x1bd43118dba8b77 0x1a82318c9410782 0x2a2c31886a70b76 0xf040ea840d0f0e) (w 0x125c5b445bb9282 0x17dc5e446318b6e 0x1a9c37a8ae5105e 0xf0431e86310d46)) (q (w 0x1ff435248cb92ea 0x232c12b83a7093e 0x1bbc2dd89691a52 0x198c4b8861d1282) (w 0x25a21d3c66712da 0x7040ea85bb8b7a 0x232e15e849e8ffb 0x338c342812f0926))))) (q (q (q (q (w 0x25b41d38aa51886 0x187433189710cce 0xb7446743a78dde 0x338c09786850cb6) (w 0x36ac55286c10d7e 0x25b41d383651506 0x1bbc331866712e2 0xe9e15088a70c3a)) (q (w 0x1a543da86af0981 0x189c0af843d0d22 0xe7c1d081070216 0x29a44fa8ad71996) (w 0xc041e0840d0f0a 0x2a0c55286ec8d5f 0x198c3fe86af06ca 0x25cc4a088cd12aa))) (q (q (w 0x1abe6d385d31226 0x24ac03382a1074e 0x30bc26e4067914e 0x18942a342a18d4a) (w 0xffc03343a78df2 0x2a2c54e8c1680cf 0x114c27a8b028c4b 0x16cc0c686f7090e)) (q (w 0x2b962ba85b10df2 0x14c23f8621159d 0x16cc37c81070216 0x20944ea8a171772) (w 0x27d4391876d148e 0x15840af83a10efe 0x2d962568d8a9607 0x18e2033c3f100cd)))) (q (q (q (w 0x18f44b78bc988e6 0x305e1e086f91812 0x68c0d380b30359 0xc54116832f0662) (w 0x305c2ad851d0aae 0x5243c38a8b056a 0x52c443815f12ce 0x103c3c289f50742)) (q (w 0x25041e082c70ffa 0x2ce495806705ee 0x2540d6c6af114d 0x27d41cf80b304de) (w 0xb1c3fe840f0f0a 0x25041e0806705ee 0x2802059c8a71256 0x18ec34e8b3b0322))) (q (q (w 0x14d46c8419188e6 0x302437181070216 0x27d454589dd069e 0x1e143c3878914d2) (w 0x2a944ba8a83081a 0x255433586850bee 0xf0448988cd12d6 0x1abe4b786671282)) (q (w 0x6444b782731aa6 0xccc1968db104de 0x25041e08b0312ce 0x646466891305ee) (w 0x199c4b88d2912d9 0x2cec69b896f0cc6 0xc54071816d0a3a 0x2c0c4b386ef0322)))))) (q (q (q (q (q (w 0x244c17b89410782 0x7dc4b488cd1256 0xb442e98aa48323 0x804422826d0dda) (w 0xdbc1b38ae512d2 0x103420783651506 0x1cec5238785104a 0x52c1d0877f13ea)) (q (w 0x244c4aa8191110e 0x24ac4a083c105ee 0x2c8c69741918d12 0x244c4338d0306da) (w 0x30263fe894084db 0x5c45218c870281 0x9bc31d869d1676 0xcc4199832d1b62))) (q (q (w 0x25041e0826d061a 0x2cea0b8c47305ee 0xc54071833182da 0x5c6033892b02e2) (w 0xcb435782731b6d 0x1a764b782f70666 0xc5428e8d291a6d 0x25bc333896d0d3a)) (q (w 0x9b40c886ef02e2 0x25041e08b0312ce 0x244c03382f71812 0x18ea0b8c8cd1256) (w 0x11cc2e1869d9b7a 0x198c332896f12da 0x2c0c4b3817112e2 0xbdc60489410782)))) (q (q (q (w 0x2334495891300ce 0x2b920b8c8a70166 0x2094206832706de 0x27d439d8a470f0a) (w 0x52c2ba83a10efe 0x244c4aa8171110e 0x302434489410782 0x24ac03382f7114e)) (q (w 0xd9c1648aec82e3 0x1034207810706d6 0x1fc3918785035e 0x2e343bf89f50102) (w 0x16ea357c3c10742 0x2cc604819102e2 0x25041e088a704da 0x2ce495806705ee))) (q (q (w 0x36c44b482010281 0x52c0e386af108a 0x2541378db5110e 0x36c06a8333065a) (w 0x2cc18d8317035a 0x23344b5895504da 0xf0403382f71226 0x19e453892b1282)) (q (w 0xb1204ac10b0e19 0x1f411880b384de 0x27d40d9834b073e 0x5c63c289c914d2) (w 0x19a0c8c2c7081d 0x114c3c8406787fe 0x12c27a80c10032 0x16c42d986f70912))))) (q (q (q (q (w 0x63c0c681b1035e 0x1cec3918a47104a 0x15d41d0877f13ea 0x19a060c3c90296) (w 0x2fd44b6406787e2 0x25c4331866512de 0x6b616e826704b6 0x9b61f283e7119d)) (q (w 0x3042244c61112e1 0x196434145bb8c12 0x25b43298d828d5f 0x25c4331866512de) (w 0x27ec5414ae58d5e 0x1a9c5774b0386ca 0x19fc4ba8a831813 0x1a8a60bc8270e06))) (q (q (w 0x57c3c28a5719b2 0x162c1b289670822 0x3d438383410ab6 0xb1c16c88cf0d8a) (w 0x67a621c1ad04da 0x11fc26142a7854e 0x170c6894c5d89ca 0x20a643c96d0472)) (q (w 0x6b41364cd9813a 0x2bcc4ba4ce392ee 0x338c38386a70d7a 0x27744ea89670b16) (w 0x10443c287891392 0xb1c1b6897712d2 0x170c54b8c7499c7 0x198c332896f12da)))) (q (q (q (w 0xae40d68c4312e2 0x250403389771256 0x1045144c43914e 0x18ac218865d0b8a) (w 0x10638186a10926 0x17dc2fc866f12d9 0x25d460b86df12e2 0x1a9c35e86fd0d2e)) (q (w 0x155c2aa84cd0082 0x1060a4815f12ce 0x25c4608866712dd 0x8e4130896d0cca) (w 0xe8c03e80b28cbb 0x2ce4fa89c90362 0x57c020858b12cd 0x1e143c489dd0166))) (q (q (w 0x19741f38941081a 0x25ba020cb0304da 0x17bc4b6866708e6 0x259c2ab85550d2e) (w 0x17dc059814902be 0x25d446786df0cba 0x1c1c35386bd0d8a 0x30340838c5c8cdf)) (q (w 0x112c0af89d50a8a 0x2f942d885b312ce 0x291c337855b0b16 0x1e2c4e48a5713ba) (w 0x25ac20687850f12 0x1045818ae50d12 0x1a12020c9411226 0x195c21886138c26))))))) (q (q (q (q (q (q (w 0x25bc6438d608cdf 0x19bc4b886630cca 0x1c2436186c5119e 0xfc05d4c118e0e) (w 0x1f460bc84503e6 0x10440d885b3014a 0x295c3c687470faa 0x321c4b74c5d8f9e)) (q (w 0x1a0c4b886630cca 0x321e36286fb119e 0x12c42a28daf18b9 0x259c0af8c870d46) (w 0x30442ad858b17ca 0x250402083b915ca 0x16540fb85b88083 0x106020896918bb))) (q (q (w 0x5240af855712cd 0x24ac6218040990f 0x1060338977114e 0x676136819d119d) (w 0x133421880c71485 0x155c2aa8a6708ea 0x1e040d6819c818f 0x25dc6718595033b)) (q (w 0x3042521c913114e 0x14740634ae595ca 0x6cc0a4896700fa 0x1e144e480b313aa) (w 0xee41368d2f0cba 0x25dc489892b15ca 0x31e681886700ce 0x31a608c6bd16fd)))) (q (q (q (w 0x219c4538d031486 0x9ea063c92b00ce 0x15142d884b1146a 0x1d044e48a9d0faa) (w 0x259c4b4815f13aa 0x31c2ad858b0b2a 0x250449580411a06 0x1060338977114e)) (q (w 0x10ec02286310279 0x2c6c2e284a115a6 0x1c443948cd905ea 0x3f4083810b00a2) (w 0x6c41d183350676 0x27d438386a31766 0x1b1467a8b291392 0x6b420788cf0f0a))) (q (q (w 0x25041df88cd12aa 0xb1c45388870296 0x25dc4898781057a 0x31e495804100ce) (w 0x1a1209ec5630371 0x171421881ad8c0e 0x25ba13dcb1b0cae 0xbd633186651af6)) (q (w 0x1e144b38a570279 0x2c0c13d840d099a 0x1c0c25882f512e2 0x25041df86a30d42) (w 0x3ac2b9818c84f7 0x144386872d151e 0xe8c083810b05f2 0x1ce45d981b10742))))) (q (q (q (q (w 0x1e143c389c913ea 0x29ac20685350a5e 0x1a9c35e89751506 0x23344b5895504f6) (w 0x52c4a083bf1226 0x16dc4b4427b825a 0x19c4bb888704f6 0x229c02080c71256)) (q (w 0x27c3008258818f 0x198c333884514d6 0x336421384ef09ea 0x1d7c39480eb04ea) (w 0x1c4439687ed0e2a 0xd14147870d0e32 0x42c1a4805105f2 0xe8c0c7818d020e))) (q (q (w 0x1ce45d981b10742 0x1e1c3c489c913ea 0x25ac4aa840f0f0a 0xb1c0a583bf119a) (w 0x156c45389411226 0x3ac27785b0813f 0x1c342bf872d12d2 0x42c02582f912ce)) (q (w 0x6e40c7818d020e 0x291c5d981b10742 0x27244fa8a570e72 0x10343c287870f16) (w 0x255435184b11606 0x25041df8913119a 0x3ae2ad812d0296 0x63c467806f0561)))) (q (q (q (w 0x2cc39c82bf0cba 0x2a0c20687850f0e 0x1af436286ff0df6 0x52c4a083bf01d6) (w 0x4b4063809f0ab6 0x221c453806712ee 0x1f12037c92b0082 0x34ba04fc14b1392)) (q (w 0x219c1df809f0f0a 0x1bc4a088a7110e 0x106489892b0082 0x1aea037c6270d21) (w 0x1c1c4bb409f89d2 0x93c6c040c78772 0x1b7c50f8ccb0bb6 0x23344b589751506))) (q (q (w 0xef448989730602 0x25ba075c9410776 0x2a9446786631ae6 0x17844b685ef04ce) (w 0x6c20c6c5bf0462 0x84c0ad83a500a2 0xd4c1b581070216 0x3ac365818d15ee)) (q (w 0x277406386a70d22 0x272453489f515ae 0xc044bb87850f12 0xeec1de891312e6) (w 0x99c37640c79282 0xb646b98d54831b 0x9640c688ce84b3 0xd9454187070d96)))))) (q (q (q (q (q (w 0xb1c4bb80c70822 0x229c063c9410772 0x1554602896e831b 0x57c643896708e6) (w 0xe8412cc39f0292 0x103c3c289f515ae 0x229c4a0818d058e 0x63648989730602)) (q (w 0x9b437e86110cfd 0x35cc55088ce84f7 0x198c332896f12da 0x2b5c12c80b28693) (w 0x2ce4b9830113ea 0x2a0c37483490911 0x2cc3c2840d06ca 0x180c383826d0cba))) (q (q (w 0x259a059c9411226 0x5240af84b10aaa 0x27d456b83a10d26 0x1abc33788ce84b3) (w 0xd244b8827b0e12 0x103454186cb0d92 0x2cc35382590f0a 0xc044a0806712ee)) (q (w 0x2ce495891312e6 0x1fac40a822f1005 0x104433a88190dbe 0x23344b589751506) (w 0x96633286631282 0x25c43318665045d 0x92438a866f0f1e 0x3ac36586c9119e)))) (q (q (q (w 0x29a456b89dd0d22 0x23344b587850f12 0xef448989730602 0x3ae35389410776) (w 0x332c00f824b1af9 0xeec1de8301143e 0x20545d286de84db 0x25bc333826d14d2)) (q (w 0x96420889710c96 0x23344b589751506 0xeec48989730602 0x1c1c35387091282) (w 0x2a844b642598772 0x233c33789710cca 0x3ac12c86cb0d92 0xee438387091aae))) (q (q (w 0x19c4bb892b0166 0x9661ca8d0081d7 0x19c495818d01d5 0xb4a075c041114e) (w 0x1d9403f896f0cc6 0xa7c3a582130c6a 0x25ac38483e90512 0x233a109c5bf119a)) (q (w 0x8ba12cc2590cb2 0x199440c826d8fd6 0x84c12c89710cc6 0x1bac35386cb0d22) (w 0xdac1b381070216 0x2ecc0d883651506 0x23344b5840d081e 0x1df4403806712ee))))) (q (q (q (q (w 0x1dfc39189f50f0a 0x244c4b983010742 0x250444383bf0296 0x229c07582139256) (w 0x6740c640eb8082 0x27d41d0814b110e 0x25dc163840f0f0a 0xc520c6c8a71282)) (q (w 0x259c572851d07ca 0x1e144fa83a102be 0x25dc4958a83081a 0x67617b894100ce) (w 0x38c4b882f50d3d 0x1c1c1f2831504b2 0x2cc0ce86bd104e 0x1032059c06712ee))) (q (q (w 0xe844fa87851606 0x2cc44382130296 0x19c4bb892b031a 0x3ac17b88a71282) (w 0xcbc19987068167 0x1c2c0f98500831b 0x8b419981a3034e 0xc5c00580df01aa)) (q (w 0xabc280419d8636 0x3540d181a703e6 0xc2c4e1800b01be 0x67438387090d32) (w 0x2cc1dc83bf110e 0x19c4bb892b01d6 0x1044b940b39282 0x244c49582f70602)))) (q (q (q (w 0xb1c59184088083 0x219c1b688a71a06 0x5c469740eb9226 0x219c4898d0306da) (w 0x348a075c8a701d6 0x31a0b8c14b1026 0x219c4538d031486 0x250407583bf110e)) (q (w 0xee45728976818f 0x2cc063894101d6 0x31e49580670082 0x1a4c2588c9d1a9d) (w 0x27544b387070d4e 0x1dcc3b78723100a 0xee406389731996 0x219c681836d01d6))) (q (q (w 0x25dc489892b0166 0x104453894100ce 0x139423f87908167 0x41c0858053018f) (w 0x30342a285b10b66 0x1db452389d5142e 0x57c1d0877f0e46 0x16544b3844b12d2)) (q (w 0x25ac4aa858b17ca 0x3ae2ad88a7119a 0x1c320cec14b15d1 0x6c4083810b0096) (w 0xa5438a814b1766 0x1dfc39d8723031e 0x10341b583670742 0x23344b58955081e)))))))) (q (q (q (q (q (q (w 0x52c2ad89411226 0x84e30786848097 0x3ac443819d0095 0x31a025c8a71226) (w 0x16cc083810b00a2 0xe9460685450b62 0x295c52381af0362 0x1e143c589c913ea)) (q (w 0x296c60640c782be 0x1c340288053074a 0x6bc0d881070216 0x12dc29e40eb82be) (w 0x2a743ea85450b62 0x25cc07587411392 0x1c5411087c313f6 0xd94541836f06d6))) (q (q (w 0x244c466896b12aa 0x25040af844b025a 0x1c541668c16833b 0x25540d880eb00fa) (w 0xb1c0af88cd12d6 0x1ebc16684ae81d7 0x1e6c3a782211032 0x16cc272847f0f32)) (q (w 0x1f5460685450b62 0x3ac3a089c9153a 0x57c063819d0822 0x16544b3844b12d2) (w 0xeec443858b17ca 0x255402583bd077e 0x250448988cd12d6 0x27f2025c55b114e)))) (q (q (q (w 0xd2c2d883bd09ca 0xdd4208847f0a8a 0x2a743b887d51a5e 0x1d0c4e480c71a2e) (w 0x57c4ea8ba30e82 0x16544b3844b12d2 0x25ac4aa858b17ca 0x31e1b6855b119a)) (q (w 0x31c44383bf02e1 0x2cc02588671a06 0x25dc489892b0082 0x1ff4453894100ce) (w 0x1c1a020c941114e 0xffc020404b8d7a 0x1e144fa8b2a8083 0x1061f8804080cf))) (q (q (w 0x252059c1570929 0x1e3c1174095820e 0x10602088f8818f 0x8bc348809f0d29) (w 0x1c5438e878f1022 0x3ae2e183d6813f 0x1c1a0b8c0e30629 0x340c453419d8d86)) (q (w 0x15840af862484b3 0x23e41fd804084f7 0x57c538827a852b 0xa74154863884f7) (w 0x1a1432d8d50853b 0x32c61642d38d06 0x1c1217ac3a3073e 0x1ae2185c339066a))))) (q (q (q (q (w 0xc6e36f86e309da 0x361a1a4cb2f196d 0xdfc50d434b8622 0x229c1ff88f886ff) (w 0x285456489a287af 0x109e1b7887e8813 0x2612244c76b060d 0x1b8224ac9bf0ac2)) (q (w 0x12be40a840d0de2 0x144225bc9cb0361 0x1222276c41d0842 0x1042065c2110196) (w 0x330a244c36b059a 0x13be55988b300ae 0x2f52280c26b0285 0x1bda29ec10f179a))) (q (q (w 0x29f45b746018ac2 0x196e33189808c63 0x32a2022c4610089 0x5345c2465d8972) (w 0x12b429289b68cdf 0x17ca349c5b30b62 0xd7c42f46998c1a 0x2d04431435f9602)) (q (w 0x41442c46af9602 0x33e235dc5051a06 0x1b2c5f046f1801a 0x106632884188df7) (w 0x1bf661485631705 0x10da37fc481159d 0x10cc1d5470b8f3e 0x19be2b1866e8e53)))) (q (q (q (w 0x1cee429836f1079 0x22e23a5c4790c71 0xf444dc476598de 0x5344c0476b9122) (w 0x15bc3cd47819122 0x173436e47af8ae6 0x43c48a47c38ba2 0x121c64047c592ce)) (q (w 0x6923f5c6f30dee 0xccc04641a580ea 0x200e0af890c8fdb 0x68a0d2c3e70349) (w 0x1a12409c0f507ca 0xbbc30948458c12 0x5bc0b588d68c27 0x7840f4883490cf))) (q (q (w 0xe3436086ea919b 0xdbc29286e2919f 0x244e27f813e91f3 0x3232213c4271129) (w 0x1ba24b3c59306de 0x1f92374c3950c1a 0x25a60068009001e 0x25d618084b90d29)) (q (w 0x22ca158c0750561 0x59c3fd49fd8c96 0x26cc2b0897e82cf 0xfac15581a09487) (w 0x5840b187188557 0x58e1ca8ca082c3 0x1e421bec77706f9 0x72444143eb896a)))))) (q (q (q (w 0x1dde0b788c8896b 0x29c6046800f0541 0x293e2b18a4f1035 0x2a0e0e481d31069) (w 0x2a9611683dd1829 0x20da572c08d0541 0x2eca41cca831072 0x7144454a838392)) (q (w 0x1bf60e486fc95d3 0x2c060ea81cf10c5 0x2c0e0ea81e710b1 0x2b960078ca115c9) (w 0x3c006800911a5 0x73c0e488569647 0x21640ed88789683 0x149c4bb41db9682))) (q (q (w 0x79442c4b4190ee 0x73c41941e583a6 0x106a0f2c1e5106e 0x281a5c1c1f905ca) (w 0x23454b4b8588e6 0x1f7632587dc979b 0x30161ac8a7913a9 0x261a5c1c3df1705)) (q (w 0x2b1260bc93d02be 0x36745314ac588ee 0x11040c483af199e 0x24655418998ea) (w 0x1b4c4964c29801a 0x310e0a6892c985b 0x31be5d989d51111 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,174),(2,9187311814154826997899),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,133605361377481),(16,139104932528309),(21,69521130735134064464044180),(23,100067437764751),(27,128106460790951),(32,117660227911766),(34,1049431081818857606),(37,1139547611231649980),(43,1094503917570736158),(46,626464157735231702525732356240),(49,121510196502728),(51,11843327642267988451354),(55,13651113095330942828587),(67,80274080784414),(69,15503335559),(70,98968060395688),(72,15100780689),(74,117570471175457090184601610),(79,4125806661722910743014263376384913609589063714),(85,309521584070535900715876286496),(89,117570471193471488694116358),(96,20771215915279992755492794126762762269),(99,213862125977699),(101,282270278373146871828672757766),(115,9335174030106943537182),(117,9335174031210683621558),(120,133605092827283),(125,121508719665298),(137,284753715345052483775252078606),(139,134705007132872),(140,126458200129611),(142,1139547611097440457),(145,156547503123621811077211596800598703620128),(146,3514711),(147,127008022913159),(151,136905372827879),(158,12765583798204147130397),(168,136905372827849),(176,122407096840672632358789126),(177,9187500967539676381337),(179,70728027219221609805037674),(180,16980386011),(184,950361788171845811),(185,15772377230),(186,7084391984856363483200),(188,1094503917571063974),(189,34760011924705551143452694),(193,8043492070650799120522),(196,614091408353112912568786419863),(198,139102986346675),(200,1441249191900184608),(203,16926990841650492131713038),(206,1139544311153205436),(210,76472675437228434505547921),(214,132506654941360),(220,12765561280206010277917),(221,27808651550416138681237526),(222,139104396075184),(223,9150422813659485626426),(237,711654513232846881),(242,711652313672720417),(248,116009685147786),(260,111063963394187),(265,136905372541104),(266,91819019944070),(267,94018043199622),(268,98416089710726),(269,124804368777350),(272,14905419600110310195234),(273,92918531571846),(274,95117554827398),(275,99515601338502),(277,76171514204273412018962632),(279,194620672491619),(283,1324114368224616454),(285,4464634531228745654297),(287,9150404799260976144438),(289,309514329630174497402702397472),(290,819750800968704134),(291,1049465169229701254),(299,132506990272655),(300,7896026205551489368087),(303,1135044011469906035),(310,224307486441571),(314,1342130966025822218),(317,8458542304514273450104985848602655),(318,37783212025555599678210098),(320,1062978718233125003),(321,837765199746654346),(322,1053937981860438154),(323,1053944578930204810),(330,14362820694),(334,129206173704365),(336,8966135553199758000274),(338,139104395698349),(339,56826044448500371395133588),(341,41875144472763757057525538908229812372),(344,71333560125763489681875089),(349,29319808829438021958082586),(361,1121528812594921645),(374,139104932995265),(377,212523165492200682788326650029407069528578917757329434),(378,52174511276858908223245567086349860904),(381,1139547611030405333),(382,36574286124867380446691360),(386,282280554095039643588122443794),(387,11289920815357093109778),(388,5829855740962542395422),(389,139104060121269),(391,127007150432391),(394,837769598330101906),(395,1089973376620331187),(396,8634085116382599127127),(397,931043344219167655751412285492),(402,37782510927659966457446429),(403,114859759342597481028821024),(405,517249969341432039186687935647780430217282),(408,1058466323049455763),(420,9335137998565105172637),(421,1094498968963309715),(426,1058466323049701515),(427,837771247530205330),(428,12618090910408166268950),(429,14020088512500852293692),(430,1094498968695120058),(431,1116992773347090489),(432,309514329630138468605683433504),(433,1094503917571096746),(442,11806208973589042167833),(446,2434136759790973803798492227059736),(447,6752323570481717518472),(449,12618009843415447429145),(450,136904768413865),(451,14020088505352482938909),(453,963853886832238615),(456,995413728840712327),(467,7708172341677700124820318760296474),(468,12618482721376321060879),(469,12618090910408166268998),(470,8929233021562488823895),(471,15503909074),(473,14429634695),(474,136905574195431),(489,309517654212968340240143351840),(490,1139547610761617589),(491,14362001438),(492,1058457525076836406),(496,1008905284121591904),(501,156546505898354161178027518096747805097990),(510,4464548965583463874585),(515,76473745650166570851860680),(516,16108044518),(517,76171477306278366437531848),(522,1089992070801309901),(524,139103993176234),(530,15503909011),(531,9150404801458388541468),(532,14794739153262386675778),(539,1468229558448218118),(542,123615100291544634567647238),(563,1486246157188956235),(564,1486246156249423882),(567,116561857282187),(580,11806208971389213605905),(583,11806479223652350337056),(586,9298276025712023183453),(588,1135039063398908045),(596,3039575),(599,8357145076113027251948350610014240),(602,7084252339176946802719),(603,1445673074652561422),(608,12470404365078758055954),(609,282280555275775397087943393298),(610,12470512453668838203410),(623,599229175598864247485581377675),(630,188022327369750),(631,133606770196510),(640,8597011493599088656532),(644,122407096840658888262115334),(645,1058472916629209118),(651,123709890822301),(654,1094495670428213395),(656,34760233285634986286137366),(670,26296202859679909463449626),(672,15101132957),(679,29319808829428677921341469),(700,2515266406971510306941989988876316),(701,136904701657289),(702,1139547609218121885),(710,1292583676697788442),(711,129206375014545),(713,819754099772031030),(717,41875225666782005104206695762565955729),(718,76473561110659443088392348),(719,15101075609),(720,12987016787981636993041),(726,12215115830),(727,12214255646),(733,9335137998015349260457),(736,14020088509751536091179),(738,15705358563),(739,16242229475),(740,16242262243),(756,60149298811020685395771418),(758,8523413684433464967302),(765,2454431560583041301546289728946210),(767,120960977551507),(768,14020088509750865256508),(769,1139544860908757149),(777,132504641413265),(779,100059853537310),(786,1032515441575152628765896966170),(790,8892389116999019921579),(792,15237406969485557424159),(795,1058470171004756141),(801,129206844981390),(802,2535581007851665260734022372622370),(804,13429734148749316948012),(810,1135039612953632910),(813,131956025942106),(814,104576695600647841765384221),(815,127008022683795),(820,931027628072796158036596424736),(823,29319808829410534100279318),(828,132506990256273),(832,1053962173062168714),(837,309521584070535900715809177632),(841,871584749912597875665628561425),(844,1121523314097201318),(846,1058470171944501423),(855,1116998270905163831),(856,9335174027361318961352),(859,13724918087124272185396),(860,13724936101522781667380),(861,6715326495140123959319),(871,1139545409590984885),(872,76473708765689468830515373),(873,8264979100320718872634),(874,13288988831),(884,1121530463137374361),(888,98967590625448),(893,139104932503705),(894,29319808829440772280672285),(895,32039965651974048064815110),(901,1765467133854670854),(902,14351864145614343323654),(903,10134601863),(904,14499438098204019736582),(905,14647012050793696149510),(906,14315123789751604543522),(907,2312442300355490579888528234397714),(908,14942159955973048975366),(909,15089733908562725388294),(910,15089887040847405711394),(911,103373709511025554413051926),(912,7084252339176946802713),(913,3514655),(914,3547451),(915,37782916774058281973399612),(916,12618469225971206258775),(921,3449113),(922,3514649),(923,3547417),(924,3416349),(925,9150404794861318774800),(926,3547421),(927,11437373169657520209951),(930,9150593972441799458873),(931,3547423),(932,14499591230488700059682),(933,1062978719373934731),(934,14794739135668052885538),(935,14499591248083033849922),(936,217710819360870),(937,940931153109499728499986358304),(938,3186983),(939,7342524800849396482188),(941,215511796105318),(942,262473513392650549699564290058),(944,3350827),(945,277328793864097631546246447120),(946,9298140884736309698590),(947,3186995),(948,8117414157133615882380),(949,9298239962829606625341),(950,3514715),(952,3449143),(954,3547447),(955,58035339130936131205513280),(956,1418702609883824188),(957,3416379),(960,8855419025868774957083),(961,80273610948675),(966,3547457),(967,3187043),(968,2028448957264014187361744988487686),(969,76171292834334579537576138),(970,14647165200672710262850),(971,3219811),(972,14942313105852063088706),(973,15052993570294320398402),(974,601707171482019217629267410998),(976,3318087),(978,32040223946946570214768650),(979,3252579),(980,986399382491603098),(982,127008761045127),(983,123314123386407213708361757),(984,3187027),(985,3318099),(987,990912324880752787),(989,284755528881373903497283764246),(990,990463861641951598581708914770),(991,11585118278274758623261),(993,206716307021912),(994,8043744286519219970071),(995,15503999111),(997,103375185313602399407587400),(998,129207784546474),(1001,711649014735487006),(1005,132506923581645),(1006,76473450479738993033724076),(1007,1035908187906162790),(1009,1089951383434608754),(1010,1080944184179867760),(1011,702641815480746012),(1013,517249969260297448407461202620828797698114),(1014,134702188298408),(1015,9335169527061703000269),(1016,15503802569),(1017,2271899778577775211286597128749090),(1020,1116972981198831736),(1021,1053922586415644778),(1022,963817603619627039),(1023,819740354467119158),(1024,16108044462),(1025,6863008500583537827867),(1026,3416435),(1027,3449203),(1033,76472675473257231524511897),(1036,123616834470152191827386402),(1037,10551947455322220896270),(1040,127007821758663),(1041,9335092953221707653274),(1043,1139547611231781084),(1044,27808651491856696255627278),(1048,1080959577744744497),(1052,711654512695975969),(1053,14429593735),(1058,132506654736553),(1069,684627416971264024),(1075,8264983604474263158880),(1085,10551947485558790660121),(1086,1139531116342476954),(1101,11806208973589243494429),(1102,2711851),(1117,1135044011537268957),(1118,118211795427475),(1120,819735405792378934),(1122,837749804301860922),(1124,864771402066083904),(1125,13557440687),(1126,702640713217089569),(1127,136905506594969),(1129,981864992377716826),(1131,1008886590141939808),(1133,9003105606939157643476),(1135,132505983885488),(1137,9335169526511208865992),(1139,616564261504849560192244039702),(1141,1562766664964194318),(1143,1134987379708313724),(1145,118210788909194),(1148,113643491624268673533354039),(1149,571996609764109550677930729494),(1151,132506990272685),(1152,19647258443765338347929626),(1153,19647073926779507122053142),(1156,98416425255046),(1157,1008911880251637793),(1161,8154420235271450837128),(1203,74960116241692341310070841),(1204,1080962878159519856),(1210,111829881506892948957519927),(1248,133605361377478),(1249,8966135548799832473746),(1250,126453434687504),(1251,16108011694),(1252,3383583),(1253,2629919),(1254,1445673074652561430),(1255,9150621011629736509529),(1256,1094498968963571890),(1257,9150666047626010296409),(1258,10551947470165694996502),(1259,73450582456316567458594962),(1260,13557424273),(1261,1292568830941724704),(1262,3449209),(1263,3088705),(1264,36574286156377732283760672),(1265,8264979067335235330075),(1266,1139539913106628796),(1267,11806208973588706598929),(1268,10551929453568162258958),(1269,36574286124865180886564896),(1270,8486484160886587252763),(1271,2892063),(1272,3088695),(1273,6789122481387425939603),(1274,3383611),(1275,1589803657770450970),(1276,8855148803293056737310),(1277,139104933011640),(1278,9335119983611940306974),(1279,126458200146120),(1280,129207382008018),(1281,1139544860908855453),(1282,13288792199),(1283,8670987639222433071242),(1284,86441553801713007995387935),(1285,708131022280062442320593084447),(1286,8855139778499468304443),(1287,1163335),(1288,1445722007819452472),(1289,118210788794503),(1290,16108011627),(1291,10551947470165694996494),(1292,86441775180659589822799886),(1293,6789217058629136621704),(1294,12953501750),(1295,11437526296992653131814),(1296,11585118263981107462170),(1297,11806479192865622130736),(1298,1135043461982617785),(1299,10551974489564368805902),(1300,132506654941320),(1301,2629947),(1302,1445688469694595114),(1303,309514328670813196232205615135),(1304,8154325639884241059904),(1305,139104396075240),(1306,1139547611231568050),(1307,1139543212648317130),(1308,19647258394216945615552526),(1309,136904768299161),(1310,1589839395187032124),(1311,1581086),(1312,9187293788211378331784),(1313,9298212975316300472413),(1314,13688047119174080364604),(1315,3514721),(1316,2892097),(1317,1445708812874547232),(1318,3121439),(1319,29319808793381737081315342),(1320,3121473),(1321,37783211921949165393018909),(1322,127008761372838),(1323,3383643),(1324,1562802403186180128),(1325,2842939),(1326,2580767),(1327,707150362641645626),(1328,132506923409578),(1329,15503909066),(1330,139103322218696),(1331,139102919434394),(1332,3383607),(1333,36574286084320138514333728),(1334,2629943),(1335,7416487421928285585556),(1336,73450582451812417672675496),(1337,12654984380961251581974),(1338,1292563883072208918),(1339,3449175),(1340,2810143),(1341,26599578080260235488083990),(1342,3383639),(1343,3088727),(1344,2547999),(1345,10551974491763392094230),(1346,139103053766856),(1347,9150593984536427307062),(1348,2892119),(1349,3416445),(1350,9187347831406638301320),(1351,14315123807345938333762),(1352,29319845722916825407553568),(1353,1040449725651321031),(1354,18136064257745605194104854),(1355,1139547611231699122),(1356,1139543212648112327),(1357,1094504467595583658),(1358,3416411),(1359,2842967),(1360,136904701190297),(1361,139104933011688),(1362,9335151511563211907253),(1363,139104395829424),(1364,129207784661162),(1365,1085494517078286505),(1366,16712106041),(1367,14020646993489933729852),(1368,120960977617035),(1369,131957100101662),(1370,8486484121853924925523),(1371,8929260079443331440723),(1372,1134992872366907451),(1373,8486340029205837258813),(1374,8929061886975671803965),(1375,544759813427198308464242081834),(1376,19647110820264355939139598),(1377,111829918476942290041921591),(1378,129205905006731),(1379,16174620839),(1380,16108044391),(1381,8486340030308973068315),(1382,129206173147179),(1383,32039338462675541940060166),(1384,1139539913106604205),(1385,15503310983),(1386,129204025663563),(1387,3383667),(1388,3039553),(1389,37783211921949166198521888),(1390,986406530055766216),(1391,2332704912893443004169322554933270),(1392,3039543),(1393,614088687900872197106937569428),(1394,8966099522201434030248),(1395,1855518784631537696),(1396,8264843959342521901073),(1397,16616688732438838669006218255830958086),(1398,2028404384168011861222355525255174),(1399,1693481561117065272),(1400,13872496542212319518776),(1401,13872496542762679066649),(1402,9298275992726473170974),(1403,11437499272096421175334),(1404,9150639008432972570679),(1405,13651153631026661179442),(1406,15503909014),(1407,9298167940976341516444),(1408,864774697848676383),(1409,711652310518341665),(1410,128107534688406),(1411,6863008486290155315225),(1412,3121467),(1413,129207784136843),(1414,129207314727054),(1415,129207784038539),(1416,11806461178466844147744),(1417,1139543212648317098),(1418,1666466560019808306),(1419,1581110),(1420,139102985822269),(1421,1139544862318485724),(1422,7084261359569871495198),(1423,13651108582383788974135),(1424,1139531116342493384),(1425,981883686357368922),(1426,968389381894381715),(1427,139100838338653),(1428,139104060407989),(1429,11585073225236054728730),(1430,1103514963975757970),(1431,132506990731465),(1432,133055538454729),(1433,16175136817),(1434,139104395583661),(1435,1121528813870399654),(1436,9799082127),(1437,129207314825370),(1438,11585118260682304167978),(1439,11584825526706189361181),(1440,9298122867041077305433),(1441,12886204480),(1442,15503794318),(1443,14430052502),(1444,1139537714419048647),(1445,11584848044704326213661),(1446,123709488201878),(1447,1094495120404332698),(1448,127008023068814),(1449,1269899),(1450,118211728736455),(1451,123709890977992),(1452,7084252354570109820987),(1453,13557424287),(1454,14430060745),(1455,12885426206),(1456,118211594117267),(1457,120410617782426),(1458,106390084321065885076029457),(1459,1117025214578606280),(1460,121510196510920),(1461,1049465171377447046),(1462,15101288648),(1463,12617969311018801094687),(1464,1121530463741853896),(1465,67706930240854047609593887),(1466,8855274911783164182555),(1467,133605361377430),(1468,133605831188693),(1469,129207784521867),(1470,15772377286),(1471,16712106153),(1472,1085496717980573866),(1473,869295894763380881),(1474,8670987648568281907338),(1475,10551929440923711389721),(1476,2842911),(1477,1418651476888338446),(1478,309504657042854804172140847118),(1479,1099011915513651410),(1480,1292566082363932698),(1481,139104597278893),(1482,26296202859679909463449614),(1483,129208053055693),(1484,11806479192865420607517),(1485,1135037413930541228),(1486,623997044324487281514628432084),(1487,187),(1488,136905372786864),(1489,27808651491856696322809878),(1490,16174678121),(1491,16174096433),(1492,13873036977466138624049),(1493,931027632500050764523907579929),(1494,1135039612953886941),(1495,29319698112917294823981078),(1496,29319698112917294823981070),(1497,10551803340134145040406),(1498,5756068777307792465944),(1499,127008023134358),(1500,12765709902292852490266),(1501,1562802403186245664),(1502,29319845736440270149648410),(1503,1562812850090295378),(1504,19948530483311984024567814),(1505,1139539913509396685),(1506,139103993348301),(1507,9003002017000365203609),(1508,129758144454826),(1509,9298276039463032750258),(1510,76473745663672969002844328),(1511,16926990841650492131721238),(1512,1654799),(1513,15100747921),(1514,10551929453568162258970),(1515,26599578134303431016497166),(1516,26599578080272879938953242),(1517,13557391499),(1518,1089970077414260850),(1519,837768498281513018),(1520,136905573703833),(1521,130307229122760),(1522,139103053611165),(1523,1761415),(1524,810742502202261534),(1525,1711502556964552764),(1526,309517654397557380915957006361),(1527,15772434571),(1528,864790096045736000),(1529,129758144315531),(1530,1094503917638443174),(1531,1135039612953886923),(1532,14430126215),(1533,1654855),(1534,1654919),(1535,136905573720217),(1536,1139539913509036205),(1537,2515308503280075497729613917339700),(1538,284753715345052498618726211606),(1539,29319845722928921511723030),(1540,1693488165703065656),(1541,136904701657257),(1542,12765561280205473407007),(1543,9298276039463033012434),(1544,139104933011625),(1545,968389932053233811),(1546,9335151511563211866284),(1547,9298140900131283918875),(1548,1139544312227045589),(1549,1135028616763613340),(1550,7933045807683017572498),(1551,8892141388779454971934),(1552,1085496717980590253),(1553,133605831221461),(1554,132506990280809),(1555,1121523315976601804),(1556,98967590600871),(1557,15101173963),(1558,8265123232005697019962),(1559,133605831123122),(1560,8892141388778314014750),(1561,128657491853510),(1562,7416311777694326096017),(1563,1139543212648267957),(1564,9335151511563212128460),(1565,1121528814205984944),(1566,123617277192009961460531234),(1567,4612172457219889520669),(1568,128658296782878),(1569,8043618117555973234715),(1570,132506721837201),(1571,139104932921525),(1572,36573843362462369216593952),(1573,1163339),(1574,72846488039968136470396960),(1575,711654509138894875),(1576,136905372410025),(1577,134156726722611),(1578,1085466478122352670),(1579,129207314538641),(1580,102814940921886),(1581,1715904447336759322),(1582,139103321694361),(1583,37783211921949165929889821),(1584,4612208486017445355549),(1585,16712081577),(1586,1139544862318485692),(1587,8634112174271495766216),(1588,940939013525403965817992208413),(1589,1292568831210225696),(1590,120410617364573),(1591,86446239585456102966550550),(1592,12618482751613226860566),(1593,284744042757759830836367278102),(1595,9298240006267967611082),(1596,9187573052624927580329),(1597,788216806007496734),(1598,849303339624973870246088081440),(1599,2271899778577775247328590166507564),(1601,2271889873848535090615370251567138),(1602,13651113095330674655303),(1604,114852565094406981989916701),(1605,9298240006267967209642),(1606,1116991675178483832),(1607,1085496717511073962),(1608,6715326496793754263686),(1609,32947139632030936394186758),(1610,37783211917454912755327005),(1611,1121530463137849543),(1612,1837524727892598790),(1613,13651113095330339184727),(1615,120960977551387),(1616,124806650757288),(1617,10552235715936553009183),(1618,14429634643),(1619,16711614581),(1620,12765709898993713274909),(1622,9335169527061367455956),(1623,3039579),(1624,9150566931049000927325),(1625,9150404784419448447030),(1626,1099011914909573335),(1628,133605361377415),(1629,1666456664415027250),(1630,1121529913046376658),(1631,1558357077675171922),(1632,120406858768467),(1634,1058472370967855304),(1635,1040418382992457758),(1636,11806353092076122865689),(1637,11437499272096421175318),(1638,1089990971021230278),(1639,1089998118048161993),(1640,15772262598),(1641,1085494518957662409),(1642,10671554584),(1643,27808651491841852848709646),(1645,14430126103),(1646,1121523315976626377),(1647,127008023060630),(1648,132506990485703),(1650,133605092409491),(1651,127008022667399),(1652,132506721984657),(1653,76171477315286115515269330),(1654,1094504467595583690),(1655,1053941280395296874),(1656,1139544311555875029),(1657,1044962121573015718),(1658,1139544311555596466),(1659,846853145309220565352855535686),(1661,14020088509750529499195),(1662,6862891406993494630427),(1663,1085496717980950733),(1665,963870386016215063),(1666,1715924790516842528),(1667,37783211944482009621430304),(1668,1008885483583037465),(1670,981870484633411611),(1671,1819510327235371014),(1672,3039519),(1673,127008761258150),(1674,127008022642823),(1675,29319845686869884500394006),(1676,1396214294534086678),(1677,1035926881885814886),(1678,11437373169657520111647),(1679,63475173277808086433841299),(1680,8929215044004330766538),(1682,777500098112323837167787278395),(1683,96718677800186443045756969),(1684,1135039612953878729),(1685,14429085719),(1686,11843201538727830872090),(1687,11806208974138932191257),(1688,94911671576630870917136428),(1689,968367938397724810),(1690,1135044011537342665),(1691,121510733349021),(1692,1139547611097555113),(1693,1139540462862180509),(1694,131956428595296),(1695,131957100642400),(1696,37782916796576829731733536),(1697,8560329705972183711912),(1698,1139544862318362829),(1699,837769598330101899),(1700,9298280542513911357651),(1701,15100797081),(1702,2892057),(1704,1121528814004502732),(1708,9298280542513911357661),(1709,132506923630797),(1710,136905372786872),(1711,14905473674646081077292),(1713,136904768495769),(1714,11806479192865622130720),(1715,123315045737123898500644930),(1717,11806479192865622065184),(1718,1324114368224616471),(1719,123617129618052973334986786),(1720,1139547609687875765),(1721,1139539913106366621),(1722,12766061180315008196639),(1723,7084346957107501006992),(1724,15101239470),(1727,136903493353653),(1730,960671696029296940649682370594),(1734,616566985867709920896671506464),(1735,129207382007955),(1740,120410079993883),(1741,16712007737),(1743,15772377223),(1745,1139547611365736648),(1746,1843233),(1747,126458199367766),(1753,127558852821207),(1756,129206845006024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c263ac2170c75 0x25ba640c8710a4e 0x149c49543198632 0xabc24c4c8790c2) (w 0x31ee04c8c7a8933 0x1b4235dc3430d75 0x173c63f46d1845a 0x1fce2e787f298ff)) (q (w 0x30264ec1f30b79 0x84457540c18392 0x19be0e4866e95d7 0x293a192c1e10649) (w 0xa8c3784a4f8392 0xaee0aa82ba9957 0x24aa65bc291073d 0x72c41a4cc3837e))) (q (q (w 0x2ed65da885899b3 0x338e45981c31121 0x33665da81c319b1 0x24ba67cc4ed12a9) (w 0x21b2495c92b0a4a 0x269a680c96d0a5a 0x26aa685c9af0cce 0x25ba691c9b30cce)) (q (w 0x2ba4455496f9b4e 0x25da41cc8391092 0x24ca4bbc9950a4a 0x223a574c9350cce) (w 0x25fa6a7c88d0cce 0x21c26a9c97d0cce 0x70c4454ce399c6 0x18e415b849e9aab)))) (q (q (q (w 0xe8462981b89aaf 0x285a629c9f514ae 0x9840c44d6180fa 0x6266d98a5515fa) (w 0x2cfa130c4d30aa1 0x337c2184b3f8792 0x32262b58c889ad3 0x2ed443c81d7106d)) (q (w 0x19944994bb599b2 0x19944c54cd9926e 0x156c5004d7b931e 0x14944c74d7d8962) (w 0x24ea6c0c9b712e2 0x158c4c24d839256 0x313c68688a89b0f 0x362e0e985a09b13))) (q (q (w 0x26dc6c8c6651351 0x365659c84a09b27 0x228a6cbc2171915 0x1f7a6cecb011606) (w 0x19126d0c7e50cca 0x1802322c8dd12ba 0x17fa682c5611a0a 0x1dda6d3c47318ee)) (q (w 0x228c0e4888302d6 0x299c218417582ea 0x156c60347778872 0x299e2ac85570962) (w 0x6940d183e5001d 0x3bc01e803f17ca 0x12d625a88a2834b 0x1e92603c5190529))))) (q (q (q (q (w 0x36a62a3854509d2 0x1a8a6d5c03d0019 0x7cc0cf4dad8992 0x1e344ee86689b5f) (w 0x3122334c7e10fb2 0x19a42da86770ce6 0x19ce1fd80028cd3 0x7860f081d510f1)) (q (w 0x162c2aa44b5896a 0x25240ea88ae9893 0x36ce0ea87d29b63 0x5d625a817502d6) (w 0x2da6d9cdb31191 0x199c4a54db5807e 0x1ac5ed4db79292 0x1f7c33387fa80d7))) (q (q (w 0x2f6e47184308fbf 0x1f74589829f0da1 0x8645898bca853f 0x1b4610d8217044e) (w 0x1274215849316cd 0x119424e47dd9866 0x23fe32788fe9797 0x3382683c6a91a0d)) (q (w 0x117c0a14dbb8c7a 0x254c2ba888288bf 0x36fe03e881a9b7b 0xa6e0c28b0609) (w 0xcd41f44dc387fe 0x37c07086a49b8b 0x37260ea8bf09b8f 0x5be25a816f02e9)))) (q (q (q (w 0x21020bac16d1b65 0x77e466888303be 0xfaa466c03f0891 0xfa438343eb897a) (w 0x1b0c6d643e99726 0x372e03284a09b5b 0x14626e6ca650b6d 0x135c3524dcf8992)) (q (w 0x5fc26f43118622 0x13ec09f44df8016 0x10bc2498d209ba3 0x23cc10d8a549ba7) (w 0x194212c441084a 0xfc400140658942 0x111c01985f49bab 0x11d426f40339a2a))) (q (q (w 0x11dc5f3842489bf 0xb0431d4d1594c6 0x96635d82589baf 0x2b1c15c80290489) (w 0x181c34285f308c6 0x303c0318c768053 0x355c34142b996f2 0x18fe31f86448d77)) (q (w 0x2b6a322c2251b2d 0x1912563c3d10d52 0x2a4c4e046458436 0x1abe357890e9383) (w 0xc6018802d0a35 0x20d60e881c71069 0x2e24549c15f0a89 0x34244554c0f93aa)))))) (q (q (q (q (q (w 0x252a0f2c1e510d6 0x250a684c98d03aa 0x22c26cbc8a903aa 0x70c4514d099a12) (w 0x215a6ecc88310c6 0x4044e64ddb839a 0x1b041da4ddd9a5e 0x37866cb89789bbf)) (q (w 0x1a0c308864f17d1 0x125c5b34de38d0a 0x379e3088b229bcb 0xd421c2c6110709) (w 0x1fea6f4c3710466 0x36c1ab4085810a 0x37ae168884a86af 0x1d0413dc77b04f5))) (q (q (w 0x37be2f2869e9bdb 0x30326f8c1fd0b79 0x376a52cc1d514b2 0x2eec6064ddb838e) (w 0xefc5734bbb83aa 0x222c0e388aa95cf 0x1a926f9c4b5128a 0x37d628c89c301b6)) (q (w 0xc6a53aca75035d 0xddc38a4df79022 0xefc6358bb29bf3 0x81610285bc9bf7) (w 0x25326fecc4f0741 0x5546294a0d941a 0x24d4331893698a7 0x21640ec88789bff)))) (q (q (q (w 0x1a626eccdd91bb6 0x9042fa46998472 0xa141db4ddb888e 0x7be0f785bc850b) (w 0x380643c81dd106d 0x380e4c981d5116d 0x381648b81d5113d 0x2f32703c64b16cd)) (q (w 0x20d47004bcd9942 0x322458487be906b 0xe84584835a9913 0x1f411882c486b7) (w 0x10440d98351058e 0x38063c687470eea 0x241a704cb890a8d 0x38364a78e0b87e2))) (q (q (w 0x9666818259113d 0x29c2681c2e705a5 0xa538c8db0d82 0xa743414e0f85b2) (w 0x29e4288429d8c9e 0x98c5cd868694f3 0xb1400142638452 0x30760058c1c9737)) (q (w 0x11ea708ca5b0371 0x128424f8449183a 0x6bc4ea8cfc8893 0x33f61f78040983b) (w 0x384e2db88df0b45 0x295270ac46b14c5 0x110423985c911e6 0x385e1ff88b491e7))))) (q (q (q (q (w 0x1092479c47511e5 0x34ac2a440318062 0x22d41ff89069a57 0x386e19c83969c33) (w 0x387650b89cb1ac9 0x279a70fc7851ad5 0x27ca25bc14b096e 0x1b345ee49f383e6)) (q (w 0x52c0d84e218862 0x139c06687909c47 0x13cc0618790819b 0x1e4626a8bb689e7) (w 0x2e82712c6c90769 0x6ba154c12f0552 0x6ba713c0b30e46 0x30e07f81350186))) (q (q (w 0x2f9207fc1d51c31 0x3fc7064db59b6a 0x38a6219850e81ff 0x3862715c5950b71) (w 0x264464e8893038e 0x3fe705894f01fe 0x198424c82ad0351 0x21440e88e188933)) (q (w 0x3fe705894f01fe 0x3fc43981cd1c2d 0x3fe4838e0b129e 0x25ca35cc80f0d71) (w 0x347268ac5251a2a 0x1f8a705c7430ee2 0x92c61e4e17812e 0x38b60e588629c33)))) (q (q (q (w 0x143a717ca9d0a85 0x52c29e4a899512 0xc0429e4e318602 0x38d625c85489c67) (w 0x1b2c37583350e0d 0x12a625485109c6f 0x152271cc0e7116d 0xffc1034e3b9712)) (q (w 0x2c415b8d769c7b 0xade23981730c76 0x30ca6bbc0990005 0x4bc5cb4b499692) (w 0x319a5cbc1510862 0x2e8434286570c1e 0x1c12633c1bd0d06 0x38fe633867b0dca))) (q (q (w 0x3906180815f0a79 0xa08ec11d1509 0x24c0014e43857a 0x391e17180029c8b) (w 0xa6614c82910745 0x150a357c35f0d5d 0x7ec2dc4e498ab6 0x243a725c59503f7)) (q (w 0x383c3414e4d8ce6 0x34ee32c8d3a9c9f 0x2a8c6058d390b91 0x38ec50b4d398c22) (w 0x195c6134e5182be 0x1b2c154812f1942 0x4be1da8e251a72 0x3c00680090fbd))))))) (q (q (q (q (q (q (w 0x196462886cb184f 0x28cc33e86ed0dce 0x19643258c2698a3 0x1f7a613cc510c22) (w 0x3400486f11626 0x31443088ca1001e 0x309e61386831c1e 0xa1269cc4b90a89)) (q (w 0x14641fc80050306 0x167427b83f718ce 0x2f94532864b0cf6 0x183c6b883d5023a) (w 0xcd4196822d18a2 0x1661386cb0dd6 0x2ba46a78ae71b6d 0x112403e81b31392))) (q (q (w 0x3f46e180e71bb2 0x2f9427b8c670a32 0xd941168707023a 0x1b2c3758381066a) (w 0x183c32b84310cf6 0x309c37d80050c96 0x2a14383400598a2 0x2f9c002830a81cf)) (q (w 0x1bac19a80e71c7e 0x31443078c270d96 0x89c2678502800b 0x4bc002411d8676) (w 0x24bc44d888a800b 0x3074496412f928a 0x199c4c6418398de 0x4040e68902850b)))) (q (q (q (w 0xf560e68ddc8677 0xfe6234889d04e9 0x152414680590902 0x1db41d283a11526) (w 0x1a5440588090e4a 0x7345c3428d82be 0x22401d80ba8893 0xf5e3fe83d68113)) (q (w 0xf5c4a083ed19f9 0x11a62b085b087af 0x2ec0c9802d027d 0x118a0c9c03b017a) (w 0x2e7c0204035806a 0x1b9c70d86ec8083 0x128423588208b3b 0x16ca44ec49f0ffb))) (q (q (w 0xc8438b4903895a 0x8b43658c1495cf 0x305612a8c82845b 0x2782613c1f70b79) (w 0x1a0c33e82c70bee 0x17c401784a093c3 0x1a6c1d8855498a3 0x153407084dc8763)) (q (w 0x18842a344dd89ee 0x1b6c561454d8df2 0x1dd40878b6f1996 0x1f244038a770f9e) (w 0x124424e469b8972 0xe1c56683a298cf 0x148c3cd4acd8792 0x20545d54c6f8a3e))))) (q (q (q (q (w 0x30dc4924bab8f0a 0x31863548c609907 0x54149832915d9 0x1044061813504a6) (w 0x37e2061c1b3026e 0x103c20682c9059a 0x129c2558a8e84a7 0x26043c085468527)) (q (w 0x2a74194c55b0afe 0x139c0c54aed8e82 0x29c099418b81d2 0x29e074818b09ca) (w 0x2bc012813b0085 0x118c2f984a104ba 0x182c21d85bd0dda 0x10e061840c804b))) (q (q (w 0xeac28787c51151 0x24ec1b78926815f 0x22d407f89e88187 0x57c49b40e99242) (w 0x2c044a241339302 0x2a2c2e0839e8277 0x297459f418b8ef6 0x118e539850e84bb)) (q (w 0x17066658a6d1ac9 0xebc54e84b10a91 0x260c4ea815f0e82 0x2bf423288f301fa) (w 0x24e404780ff16a2 0x23ce1ff88b507ee 0x2c064ea815f1a55 0x23cc59fc665134d)))) (q (q (q (w 0xa8c317828691e7 0x91c035c2c500d6 0x128434286830882 0x26d4171883b093e) (w 0x23c1fd83f711e6 0x144427284c4848f 0x1b2428144e58a1e 0x158407989bb137a)) (q (w 0x16dc4c883ad1a2a 0x10c43f18c0d0ab6 0x5cc23684771306 0x2b4c21d8663135e) (w 0x12843a08a9d167e 0x2af21d6c49f08ca 0x10344398991184e 0xe641b7852d0a4a))) (q (q (w 0xb12479c94f01fe 0xdc308833f1956 0x1a0c5d0802b0dd6 0xb1c1b288730d0a) (w 0xf046b58d651a5e 0x26ec00289bd1a6a 0xe644a7840111e6 0x3fc0d583430a0a)) (q (w 0x19345cb433f8942 0x253e5e58ba291e7 0x3f4087851b12e5 0x10ec1fd8921129e) (w 0x260c3328907134e 0xf044de8be50b16 0x370c45a80ff157a 0x25ca4c8c55b1272)))))) (q (q (q (q (q (w 0x282407e8b3f95fa 0x370c45a80ff13aa 0x2d441048030972f 0x2f440744bcb8882) (w 0x260c2398bcb12e6 0x27241fd8921172e 0x1e1448389af134e 0x264420786630cca)) (q (w 0x3a649c8dc301fe 0x12c42198a79035d 0x155c2a884a30292 0x11cc33189ae9323) (w 0x248408789911797 0x370c45a80ff07f6 0x17fa4c8c0e90006 0x24c04b87e31796))) (q (q (w 0x26460748991120e 0x17fc5a882091c2d 0x26bc4d384730882 0x25cc3318665120e) (w 0x2f724c8c0e91322 0x26ec6b986fb1542 0xdb41b78abd10e6 0x35ac208840f137a)) (q (w 0x24845cb89c90f0a 0x241c4d789a707f6 0x24e407f86630cca 0x3a607489911306) (w 0x22d40af81731305 0xeb471449919b86 0x11942a484b10942 0x29dc62b898313b2)))) (q (q (q (w 0x2f543a08743153a 0x23c4b9810f1322 0x248433189af048e 0xb44483885107f6) (w 0x370c45a80ff01d2 0xdc03540e99272 0x1a14341849f0942 0xde1fd82e3011e)) (q (w 0x1ae07489b50006 0xd941b78d5d1375 0x3f40878b3e848f 0xeb41238ac0875b) (w 0x370c45a80ff1a16 0x181418d89ba934f 0x1d342f7880d0bee 0x10341a883bb0462))) (q (q (w 0x1dc43c282471aca 0x6cc3a189c913ba 0x3fc472899d075a 0xb246858dc3116a) (w 0x17244da89a7059a 0x3fc12384108e9b 0x10cc2728972901b 0xd4411885f514aa)) (q (w 0x55c21e87b5048e 0x29a453e8b97035e 0x3fc47289611392 0x269e6e188b5075a) (w 0xeec3b98e270e29 0x91c575840d069e 0x1e14244880d0592 0x1fc68583ad134e))))) (q (q (q (q (w 0x26744b0874d0102 0x370c45a80ff11ca 0xfec49085c9136a 0x214407489390006) (w 0xf0437c474d80d6 0x127467089bd0c7a 0x155c3d4855b0b16 0x5240a584731126)) (q (w 0x3fc50b81b11306 0x1e144e48dc3116a 0x2a4a449c7871516 0x131c4c18b010dfe) (w 0x146421c84b10862 0x25cc2e387db0a36 0x24840878107075a 0x241c0d783fb01fa))) (q (q (w 0x1f4040807f1322 0x1e144e48a571126 0x370c45a80ff11ca 0x9fc31d46ff8c3a) (w 0x22f43f1889388ee 0x1f6c28d84390862 0x25cc43985c70766 0x2f5407e8101075a)) (q (w 0x370c45a80ff035e 0x36121d6c3fb1242 0x1c3443983d506ea 0x110c3f180bf117a) (w 0x3fc472899d12c2 0x143a1bacdc3116a 0x25cc19fc10f067e 0x10c4449837511cb)))) (q (q (q (w 0x100c6e188b50fb6 0x1d0c53b83fb1242 0xdd62198991075a 0x2034163862d0589) (w 0x24842e385eb0bca 0x10e447242c587f6 0x22d421982c506ea 0xfec49084031b86)) (q (w 0x26441d6874314ee 0xfec49084890942 0x3fc040807f120e 0xdd637f8dc3116a) (w 0x1d0c53b8403067d 0x128421983fb1242 0x370c45a89910362 0x15f4703433f81fe))) (q (q (w 0x35941dc8abd137a 0x22f4439836d07aa 0x110c21c87e30862 0x224c19f89730882) (w 0x248425082c50fb6 0x21441ba86ff07f6 0x264407489b500d6 0x370c45a89390e9a)) (q (w 0x3882162c00301fe 0x1bac6108d350c22 0x91c4dd85c70dda 0x26f46b2836506de) (w 0xb044908a61037a 0xb1400183fb057a 0x1ac428874d0dfe 0x3a44da893901fe)))))))) (q (q (q (q (q (q (q (w 0x14646478adc80d7 0xd341cd840c81d3 0x383207fc24b04a2 0x16c03d406b80d6) (w 0xb162398b7a848f 0x30d219fc0d90f6d 0x99c519437583e6 0x1f40b94267837a)) (q (w 0xdb40808ac08737 0x5ae0b5819e875b 0x27a22bec1ff0179 0x15622f5c10f14f2) (w 0x2322acc55715fe 0x73409d462d85b2 0x4ee6ce886b1156 0x1bfe2078a510c01))) (q (q (w 0x24123a6c51703f5 0x32044c747b787f6 0x138627c84e08fc7 0x20364a6876b081d) (w 0xa428c7651155 0x414287487384ee 0x169627e85a491cb 0xa12ec25d1765)) (q (w 0x1a3430042df85be 0x2a2c1d089059526 0x57c3a0877b153a 0x1282490c561142e) (w 0x161c20a4939811e 0x185630a8a3a882b 0x39e21686c901cd 0x16d24b0c5250b61)))) (q (q (q (w 0x131c43e49738a4a 0x25c0014983885a 0x1b0c26686a29323 0x26be6248df2934f) (w 0x106a318c4b10c61 0x21024ddc2eb071e 0x20d444188a3038a 0x1a7e35e869e906b)) (q (w 0x2e02002c2ed0009 0x7fc4dd427984f2 0x26ee2c387ee83ff 0xeb251dc4971ba5) (w 0x9a413143ad839a 0x1d76107875c84c7 0x12da528c0e30a31 0x173460a44b7838e))) (q (q (w 0x64e0f981928b9b 0x33208ec33d0239 0x141405740cd8842 0xcf621083ea815f) (w 0x29a1f5c1f31b69 0x17446d440a783ae 0x294606d8a5083af 0x261c783890011)) (q (w 0xbf255ecc7d0a19 0x2c7444f4aff8a4a 0x2c7652489609603 0x2cfe45188ab081a) (w 0x14422eec5dd086d 0xc1c00085dd019e 0x1e8440887670636 0xf34110871d0e2a))))) (q (q (q (q (w 0x1034208824b0642 0x1dc43c28d1d0e7e 0xdbc08787431392 0x177625c8c0e879b) (w 0x22023d0cd0d1885 0x156c2ba855714be 0xd5c3514a5f8a7e 0x76c6aa886a86af)) (q (w 0x2360c6808c96f7 0x28620c6c8eb0a89 0x68a475c3c11bda 0xdec49d42ab8556) (w 0xd844514b8190c2 0xd8645488a11172 0x2e5e26b8a510d49 0x6125e5cd470505))) (q (q (w 0xc4c3524bdd9616 0x1840c24c1589ae 0x30d67018950830b 0x2432621cb01116d) (w 0xdbc4db40c38186 0x209a647c91f129a 0x3592156c04b055a 0xb4441b4cfd86de)) (q (w 0xd861b088a31166 0x2ae444083d11279 0x342e36286029573 0xf4a316c2dd0c59) (w 0x32ac31d43d38782 0x296c1d24cab8c66 0x345625c83010a92 0xed401281170b6d)))) (q (q (q (w 0x252208bc6051ab6 0x26aa695c94d0cca 0x35564dc8d478cca 0xe941e083011379) (w 0x43c45749bd8746 0x30040014d5b9236 0x36a66e1813a9ae3 0x222c4a281dd1091)) (q (w 0x86c35241dd83be 0x14642aa890901b2 0x9842698bf908f2 0x38406f8a3483bf) (w 0xc9c14b87149b6b 0x103c20682510df2 0x154145875c9ba7 0x37f202ac3a1073e))) (q (q (w 0xbca6eec879077e 0x372c5ae42f388a6 0x195c3844dcb8872 0x2fa26f6cbe50862) (w 0x4ea6fcc2d705b6 0x3bc0b54dfd87e2 0x316e62d86f882d7 0xa60fcc1f1bc5)) (q (w 0x12445aa4de398f6 0x31ea701c49f0942 0x2e5e2e28003172e 0xc24888cb11bd) (w 0x13f46f748cb89de 0x232c2188c3309ee 0x13bc5328057175a 0x298c26d405796ae)))))) (q (q (q (q (q (w 0x18e5ab84f700c6 0x313c0dc8a5b1655 0x2e7c25c88a10792 0x136e43c83af114e) (w 0x136a465c3011911 0x2d5c454855b00c6 0x15c45a889f0a2e 0x15e53288b90ce6)) (q (w 0x18e45083d118b1 0x8ea26dc3ed1885 0x369462f423b8972 0x228426d83ed1146) (w 0x22a42ad889f1196 0x145c43c88b916ae 0x22d45328af5116e 0x18cc62044db8ce6))) (q (q (w 0x13f421884970922 0x2282465c0570b8e 0x2a2c6348c4104f2 0x1e143c389f514ae) (w 0xd941c0840d17d2 0x2ffc6ec83850dd6 0x22d45ab88a91196 0xf4426d80570b8e)) (q (w 0x145c43c83ef1146 0x22ca13cca651172 0x22bc13c83818cca 0xe04457427980ae) (w 0x1e14556889a8703 0x22846278b2b13ea 0xf442de81c1173e 0x227c51f88a31196)))) (q (q (q (w 0x22a445a84db04f2 0x21e453288b916ae 0x2f8410342798a2e 0xfdc60f80370d82) (w 0x9e428b8003147e 0xb1c52988a2870b 0x2fa42ad88df1a06 0x1bb435386c10c22)) (q (w 0x145c43c88b90dd6 0x2de421881c114ca 0xe1413c80570b8a 0x2fa417388a287a3) (w 0x1b943608c5f0d0e 0x380a26dc3650d4e 0x98c26d88db172e 0x2de4218849707a2))) (q (q (w 0x156c0e083850b8a 0x21e453288b916ae 0x16f413c80570a2e 0x1be41e4806284c7) (w 0x145c43c88b90ab6 0x15c1318b670c7a 0xf24629406394ca 0x18c4128b9f1142)) (q (w 0x22e45ab88a90ab6 0x9e4532851710f2 0x13f46f2843080c7 0x15e02b826300c6) (w 0x27f2031c27909de 0x98e4578c410cca 0x224213cc6651bd5 0x33641df8abb0cca))))) (q (q (q (q (w 0x21ec0a68e08870b 0x25f4446896d10da 0x2e2443d43d1915e 0x25c44c088710652) (w 0xf4433288b31122 0x1284232843903de 0x156c04789d917a6 0x29944e3857f0b2a)) (q (w 0x136e1fd891e892f 0xca43e7874717aa 0x271c2bf85950f02 0x10e44b885bd0382) (w 0x2a64437432994ca 0x21b4438866714ca 0x1b961fb8ae88d0f 0xc62282e11c79))) (q (q (w 0x16f4532845d0d0a 0x22ca43dc12d0b2a 0x21ec4e3832907fe 0x352c459487b88ca) (w 0xefc37243298652 0x151c3e7878d081e 0x353c6db814d0006 0x28cc13182c71aa6)) (q (w 0x299422e8ce10d0a 0x16f40e0820303da 0x156c43d86870652 0x98e232857f0b2a) (w 0x10e422e8a3312dd 0x19ac13146e594ca 0x1194194868690f7 0xfd448d432990f6)))) (q (q (q (w 0x1d1c2078bd5070a 0x9e42a387cf0f1a 0x167c4578d2b029a 0x22344b6886d1a96) (w 0x156c194866512fa 0x125c232857f0b2a 0x29942de81c10872 0xffc1e8432990f6)) (q (w 0x98c09689c70cca 0x21ec53284390652 0x15fc2ca855b08ca 0x323c44d83cc84c7) (w 0x14b4343859f1a56 0xfec4db891f17b2 0x29dc3c289b51546 0x1d0c4e484b913ba))) (q (q (w 0x22cc3c0881b031a 0x266c470898112e2 0x16542ad86ef1122 0x10e422584330afe) (w 0x127c04c807d08ba 0x16f40e089c704c6 0xdbc560432994ca 0x34042cf8d2b04f2)) (q (w 0x26a448d8d5b17b2 0x63455b8aa307f6 0x22344b688af029a 0x704194866512fa) (w 0x117403e80990b7a 0x299424b849f0872 0x15fc2ca855b138e 0x1a1204cc2630866))))))) (q (q (q (q (q (q (w 0x127c2828b6b1c86 0x2641318bfd0dca 0x223466b88ae8133 0x390c0de426392fa) (w 0x15fc2c88c330942 0x2bb440d43298132 0x199444889811166 0x15fc2ca855b04c6)) (q (w 0x127423289c70daa 0xca404c84a100fa 0x2f4c6ec40999b4a 0x20d2131c59507e2) (w 0xc2ca826307e2 0x247458889b084c7 0xcdc09f43299296 0x71c2084337828a))) (q (q (w 0x5346278880870b 0x2ea1e6cd0d125a 0x16340d74247848e 0x125e3058a6487a3) (w 0x2b0a2c6c52d1755 0x20143bd8b2b1632 0x21a41b689428b3f 0x243c0e8883c8d0f)) (q (w 0x1b9640189148dab 0x22422ddc2dd0b75 0x2162401c8b3038e 0x298a43dc8b70a5a) (w 0x16c2032cbe700ca 0x103c20685b305e6 0x272439c87850faa 0x6e2179c3bf0e82)))) (q (q (q (w 0x6e625c8359153e 0x10c245ac42f11e5 0xcd45e648cb8426 0x23ce02589fb1822) (w 0x6724b6c5c31b8d 0x764445419d8b2e 0x245c29e88aa92df 0x27f622b84f2936b)) (q (w 0x28ce08a811b1191 0xe8a160c2c10005 0x5b446447798ef2 0x294e4c88b3b00c2) (w 0x294c26c8e451191 0x136459d4a539322 0x298e4c88e451192 0x37645be8a6f16ad))) (q (q (w 0x29be50081c11be6 0x25440028acd12a5 0x36ec1c34a9992c2 0x25145188b7d16ae) (w 0x2a2c3ea8d2b1532 0x388c3a089c90ef6 0x11cc500855b14de 0x5f406980d9124e)) (q (w 0x52403088c909b2 0x1f4529888314c6 0x2d0c451853f1322 0x25b459d40d38ba6) (w 0x170c58788c909b2 0x34e4c880d31292 0x18446480d916ed 0x34c4a0899114c6))))) (q (q (q (q (w 0x2506078854081a7 0xaf446588df0555 0x254435e86bf0d82 0x25044a2820b15e6) (w 0xaae04786a710c6 0x129c25580a70985 0x2a7439c8a4f027a 0x6d43a187330e82)) (q (w 0x16f44a240a782be 0xaac4418207014e 0x251c344808f1082 0x277443180bf0a0a) (w 0x249c0af81b50e86 0x228c03e80d31286 0x243c5cf8d2b0006 0x242406881210d46))) (q (q (w 0x135c07e811f1466 0xa053c9911192 0x29c28c40d1811e 0x29e4c888c909ae) (w 0x232405380d919c9 0x29e00189910126 0x11208fc2ad11e5 0x744459404584d6)) (q (w 0x227a090c94d109e 0x309c716413d8daa 0x309c41942ab9082 0xaae15581cd03a2) (w 0x2a4a15ec8351216 0x822360c4b90d36 0x1094220820988ee 0x1f40b989428dab)))) (q (q (q (w 0x237e08789e913aa 0x249a479c6a91585 0x57c2a448df91be 0x267464d896a9283) (w 0x172e2e885cb12f6 0x25ae6b289cb13a9 0xa02387c02d0e1d 0x11dc5f9428188ee)) (q (w 0x37406c8b3a9323 0x28c6331888e933b 0x17aa527cda51be5 0x186a529c43300fa) (w 0x12ba230c46104d6 0x12be3e08a7d0f1a 0x298e33886771a81 0x22da537ca491ac9))) (q (q (w 0xb444a54a999b86 0x328459b4ab7909a 0x11040324ac19852 0x14641ab86ea959b) (w 0xa0a1abc4c90d7e 0x193414e86831aae 0x36c2576ca6108da 0x325c28a4b0f9b86)) (q (w 0xf6c1ef800e9623 0x14542f28df49633 0x2d0c2f28c149687 0x1db42a14b438a2a) (w 0x2e5e33189b09713 0x6cc0d780810165 0x1ae1fb806a9757 0x11ea162c2c51709)))))) (q (q (q (q (q (w 0x1ac4834b8580e6 0x241e2198a8880d7 0x1fda544c37306a1 0x9d613a86490ec2) (w 0xa3c02680710c46 0xfe23b0c18f0df2 0x151c147804d00e2 0x1dec54e818f0746)) (q (w 0x14b4472404d8e72 0x80e10185b880e3 0xa3e22180970945 0x283c28743f988e6) (w 0x16d2296c74314ee 0x2a44523856d0526 0x15b66b583c10f16 0xa4402c848304e9))) (q (q (w 0x1e1452b83d30a8e 0x12e414642759ad6 0xfbc1fd88f48523 0x239633986ae8fef) (w 0x64247ac3f710b9 0x18f43e786830f1a 0x15ac61f81550a8e 0xaf46b241918782)) (q (w 0xdc43186af10b2 0x1e3400183f107fe 0x156c67d4a0f90c2 0xc1f885b710c6) (w 0x218443b8a0f105e 0x6dc0944a0f91ea 0x32e42de86a301b6 0x20925f0c4d316ee)))) (q (q (q (w 0x215c1e4838718a6 0x21845b385170c7a 0x2f84434855b11ea 0x1aa403585b70d4e) (w 0xe1e43a8877141e 0x216e0788dcb10b5 0x1aa40358be7070e 0x19cc43a8877141e)) (q (w 0x216e42d8d34870f 0x23d627e84f70d45 0x21645cc814d1399 0x70420b81b710c6) (w 0x1464375836501fa 0x16f42db84f709fa 0xb845ad8206829b 0x30ac24f80b110ba))) (q (q (w 0x215c0a684311c26 0x216c5b6851710d2 0xe1c2db85bd17ce 0x16da058cacd10ee) (w 0x2b34058814d8132 0x47c24b8aa28163 0x21b436a8002836f 0xb86331866510de)) (q (w 0x16fc43483010519 0x376c1fc84b110be 0x21b40018bf9024e 0x198c33282e110de) (w 0x335442c80b110e2 0x376a093c86100d6 0x21bc43680030b86 0x21c4331866505c2))))) (q (q (q (q (w 0x2c65cf81270162 0x1512093c17900d5 0x2a3a0bcc5ab0a0e 0x2c0a170c55d0abe) (w 0xe1e42e886b07fe 0x1de25080770ead 0x1aa20bc9d100d5 0x1a4c4c9427b84f6)) (q (w 0x41448f449790a6 0x15fc5a4450790e2 0x2c608080b08eaf 0x1aa42bc57f0aa9) (w 0x11743ee46a58d4a 0x1d0242ec61910b7 0x156c60749cd8b3e 0x28d4035459f8b3e))) (q (q (w 0x2c6058838a93a3 0xe2e119823515d5 0x2532507cce500d5 0x2c0e4a58a358cc6) (w 0x20d25a4c5910ead 0x2b0241acdd917a6 0x51a5adc2a91bbe 0x9a6230861b04d2)) (q (w 0x118654e8a8b0a99 0x37e21c3c38710c5 0xb6e16b82db1b92 0x22822a6c38d1afd) (w 0x186e45188b91446 0x20ca5f0c2970fe5 0x2162419c837039a 0x78e41981e303a2)))) (q (q (q (w 0x2e3a419c15f1441 0x152510cceb0d8e 0x156128830106ce 0x22da54dca9b00d5) (w 0x134c03543098612 0xc36186806a89a7 0x1aa363c6c700d5 0x1a8403546c58d8a)) (q (w 0x1a8e351806a8d43 0x17222e1c5c300d5 0x1a5c03545c98d12 0x1af635e806a8d2f) (w 0x1aa361c6c300d5 0x133403544c98992 0x1346268806a899b 0x1aa26cc4d900d5))) (q (q (w 0x1a2418b44d789ae 0x1afe35f806a862f 0x1aa189c31300d5 0x1a245964b4f969e) (w 0x171e34485c6965b 0x1aa413c82700d5 0x1a246564bf39832 0x30663448ccc97f3)) (q (w 0x1aa60fccf100d5 0x30bc0354b7996f2 0x30ae3448d589853 0x333a617cced00d5) (w 0x34940354c3f8d12 0x31663448d20989f 0x2cc246dc8db00d5 0x1a243f74b318d12))))))))) (q (q (q (q (q (q (q (q (w 0x3c6078806a8fdf 0x1aa009c01300d5 0x275c035451d8a3a 0x1e4e3c9806a93af) (w 0x1aa115c6890455 0x1a2445d479d8f3a 0x308e611806a9177 0x1aa54bca9700d5)) (q (w 0x32d40354c5f9972 0xd761ae806a9913 0x1aa64bccf500d5 0x2ddc03549c39386) (w 0x12e025806a96ef 0x1aa4fdc9fb00d5 0x189403542a18542 0x3ae075806a8c4b))) (q (q (w 0x1aa1b1c36300d5 0x13bc0354c7998f2 0x626344818889df 0x1aa5c7cb8f00d5) (w 0xd2c03543118622 0xae615c806a8697 0xa7a64dcdad00d5 0x1a2451d429f8d12)) (q (w 0x26ee34489ba9477 0x137a368c6d100d5 0x37d403544df8d12 0x986130806a995b) (w 0x1aa629cc5300d5 0x1a246a449c19382 0x2b96572806a996b 0x1aa538ca7100d5)))) (q (q (q (w 0x2a8c035469f8d3e 0x2fd65fa806a9547 0x10521d8c3b100d5 0x269c03544158d12) (w 0x138634484e0934f 0x1aa65cccbd00d5 0x36d403542ad855a 0x2f365e6806a997b)) (q (w 0x1aa0efc1df00d5 0x1a244de4ccd9a16 0x3046608806a937b 0x1aa60acc1500d5) (w 0x67403548eb91d6 0x25b64b6806a833b 0x172a069c0d300d5 0x47c03545cb8d12))) (q (q (w 0xd5e1ab806a823f 0x1aa344cdcf00d5 0x29c0354b439686 0x23d647a806a814f) (w 0x1aa0dbc1b700d5 0x233c0354b5b96b6 0x1ae510806a919f 0x24da39dc73b1081)) (q (w 0x361c4c94a21941a 0x2b1e1b78ac6999f 0x15ac1e483a70745 0x38443df415582aa) (w 0x1e145348cca874f 0x1c1c32b86ce8f7f 0x14944c246cf8e12 0x2c2437a4cd592f2))))) (q (q (q (q (w 0x196c4bf4b09873e 0x2474331891e8cb7 0x223c0e488b099af 0x111c11e85f2911f) (w 0x339650e890e847b 0x33ae217847118b1 0x10bc238858718b1 0x33c67028ce499db)) (q (w 0x185a672c1e719c9 0x70e43f81d90386 0x7662d68bd319e1 0x70e0ec81c310bd) (w 0x243c0f38e4b122d 0x70c0ec885f07e6 0x73c71589168c2f 0x217c0e18617113e))) (q (q (w 0x4f20e1c1c103b2 0x70e2d681c3162e 0x4f230bc0df0d45 0x4f650e81d90b5a) (w 0x217c6d28ce5122d 0x1abc6b2413d827a 0x127a0ecc13d121e 0x1e1403e8a571aea)) (q (w 0x2e7c48681d91c3a 0x24542de81eb113e 0x156c2ca8581124a 0x766357890f027a) (w 0x7ae07e8afd04b1 0x7662db8df103b1 0x16b648d8665123d 0xf4a42fc5950b6d)))) (q (q (q (w 0x243450ec2c70c7a 0x7641fb821302a2 0x16dc2ad851711e2 0x7dc487885f124a) (w 0x16f42d6813d03fa 0x7dc01281d891e3 0x76647885bd0a82 0x35ac338c6710de9)) (q (w 0x2a2c37a48f18782 0x30c57f4b178f0e 0x393a672c93b125e 0x179c5cd4cf18cb2) (w 0x1964173868299eb 0x33ee6e1890a85cf 0x16f432c867905ce 0x1bf445042e78382))) (q (q (w 0x2204496892f1256 0x4ba33cc3430082 0x277c206412f8e8a 0x27ea495c36f0dbe) (w 0x191c37c4d0186ca 0x1e7c3a78749078e 0x93c2288023086e 0xd3c6b6834c88a3)) (q (w 0x191e333891a869b 0x127c42e80ad0d09 0xcdc51480d9033e 0x1c0423d800f1482) (w 0x162c005864b0cb2 0x184c2cc803f01de 0xc2c00740ad97ca 0x19f40a882e915c6)))))) (q (q (q (q (q (w 0x184c0568b2f0d06 0x3bc4858be50382 0x1d405e40ad8276 0x216c674415185d2) (w 0xbc40de8ded035a 0x3a174c3e305da 0x3e0a08389071e 0x1e4077819f01b2)) (q (w 0xf8c17382e903ca 0x165c2c58599015a 0x15f2056c00b0382 0x7961788431007e) (w 0x2204174c6c10d45 0x45406e888707da 0x225400580071212 0x3cc007457d85da))) (q (q (w 0x13f42c188890afa 0x2c2ad807b03ca 0x184e1788aa68afb 0xf5c1f682e90cf1) (w 0x264c0078909022a 0x13dc27e858312f2 0x15f40f281c901e6 0x1ec003855b16f6)) (q (w 0x2c0e088390c26 0xfbc0e182ed05ce 0x1a8a174c0ad1be6 0xfb433c85250372) (w 0x3f4484811507ae 0x13f42c1800f1152 0x76c0f280f309ee 0xba471c88ab10f2)))) (q (q (q (w 0x70c173861300f6 0x2b46f9883907de 0x156c0e080070016 0x2401d8146801f) (w 0xe241c7800c8013 0x51c1ee8daa815b 0x243e980ad0836 0xfc12340f389fe)) (q (w 0x76c079843103ca 0x184c178800f1156 0x37cc17381c11072 0x34135814681e7) (w 0x1c0407d83dd0cfe 0x1f9a006c0ad0836 0x2ea056c8d70392 0xec0f28913005a))) (q (q (w 0x2dec006807b015a 0xbc430982e701e6 0x3c0e08df31072 0x235c0e98010801b) (w 0x36cc016837480f7 0x2dcc05d819b00e6 0xfc006800f0382 0x242c723890b0276)) (q (w 0x4fc08d88d681e7 0x61207dc19b00e6 0xcdc0cf811b10ce 0xbbc1f083e501ea) (w 0x162c07d8b7307d6 0x70409d803f02a2 0x3c218890b01e6 0x375400685970b32))))) (q (q (q (q (w 0x4ac33d803481f7 0xdfc19b8a1b0616 0x54400782ef07c2 0xd60e0800d007e) (w 0x1cc09f802d11ad 0xd45b980bb0336 0x4ec01f81c101f6 0x3c218890b01e6)) (q (w 0x375400685970b32 0x391c04380ba806b 0x704485813b007e 0x166401a8431001e) (w 0x366ea800d0b2e 0x37645bd82051769 0x375409d400f8356 0x28fc0d5800f0b2a))) (q (q (w 0xd62ca8da9001f 0x2512079c1e712dd 0x3ce1c380f30e42 0x3c01a8dc31bb1) (w 0x7741f98838801f 0xd46e18262806b 0xd45e9800e806b 0xd46ea8df2806b)) (q (w 0x3ee42b89ae806b 0x275c20b80db16ed 0x616323891c82a3 0x54420b83b11911) (w 0x23041aa81848337 0x134c5b18c5f1382 0x6e60a884170626 0x5440bf8c5f0f39)))) (q (q (q (w 0x5fc5bc81b882ff 0x3645bb417f8336 0x17143ff8b3a8337 0x317c0bf84d3075e) (w 0xcbc18b417f96ee 0x70e1c68bde8373 0x76e57b8ae112e9 0x2b020eeca4511e5)) (q (w 0xb646ae83b50672 0x12544c941e585ba 0x8161b7840c83cf 0xdb4438866310dd) (w 0x26cc531898c848f 0x1aa457742638cc6 0x2ae45ac895284d7 0xba6412875285cf))) (q (q (w 0x2c7410242ed8f1a 0xbc65348af685df 0x19a2189ca490821 0x235a19bc36f0a4a) (w 0x29fc37143399b66 0x12721bfc50d06ab 0x38ea1d7cdcb08de 0x262a1d8c9d502be)) (q (w 0x7544a64285850a 0xfae23283b087bb 0x26fa237c831081d 0x2ae4493457d92ee) (w 0x1c3c09542e785ce 0x25f22c1c67301ba 0x34aa2cbc9810cca 0x36522ccc9c707e2))))))) (q (q (q (q (q (q (w 0x184e2c1851301ba 0x191e36a85c30bd9 0x37404986d11b41 0x144c08d86470006) (w 0x38ba323c6730b06 0x23bc23287410ac2 0x1ec5e6863b0366 0x86c11288d711a6)) (q (w 0x31ec04982170446 0x12c407e86470006 0x160c08d861301ba 0x3914113422380fa) (w 0x160c08d80dd0446 0x88e2c185130942 0x88c113cbe70251 0x88e2c1867301ba))) (q (q (w 0x160c06e8673044d 0x6860fa81a0844f 0x23bc4628561129d 0x2e7c001820911ae) (w 0x191e10480028c27 0x1f4a309c61311a6 0x682309c6130c8e 0x11dc251806100b6)) (q (w 0x16c03d87d280b7 0x368202dc90b1072 0x2c6c566849d08ee 0x89c08d805b0c26) (w 0x13ec06e84e101fa 0x144c1118c1909ee 0x2c6c6d0405b8b06 0x11941dc872680f7)))) (q (q (q (w 0x18d431d83b70c7a 0xf446078149118a 0x234c03d88ef0ac2 0x86c484842511ae) (w 0x3f408d8d330fa6 0x13dc06e84e10962 0x160c28982231832 0x68641d812880f7)) (q (w 0x160c06e867300f6 0x104c05d407b80b6 0x4ec013802d0e0e 0x36ca013c1c10252) (w 0x1f4c46b80ad1406 0x20a2013c0270236 0x119425088c500fa 0x158410d863b07da))) (q (q (w 0x235c4698db311de 0x3f408d8d330fa6 0x13dc02d807b004e 0x88c27085131832) (w 0x68406e86730b06 0x160c33980dd00b6 0x160c289805b158a 0x85c10d863a804f)) (q (w 0x2c34239802d0c8e 0x160c28980dd004e 0x160c289849c804f 0x1ee1fb892880b7) (w 0x295406e870f0fbd 0x172402d847503e2 0x16e2c184d3004e 0x192056c4650945))))) (q (q (q (q (w 0xec449e40658a26 0xec448641a1930e 0x9c61941f1922a 0x160c2898c19085e) (w 0x13241d7405b80b6 0x16e2c1851300b6 0x144c06e8a050fbd 0x160c02d8065004e)) (q (w 0xb401887de804f 0x144c250858301ba 0xfdc46240318b06 0x7041008e510136) (w 0x127446984650b7a 0x160c28984b116fa 0x1f4c339812900fa 0x3740138031005a))) (q (q (w 0x9e2c185130942 0x9c00180930941 0x9e6e185830a26 0x1a8a018c1051511) (w 0x272c5d9405b8d4e 0x71c0878dfa80cb 0x4d44fe81368137 0xf043384129890a)) (q (w 0x1e2437788a30c36 0xfdc0e3c8a11056 0x15ac42888791be2 0xc35486ef0a7e) (w 0xfc40e342019166 0x2d4422287d309be 0x11cc2ff8c7b0946 0x156c35482011152)))) (q (q (q (w 0xc33288af1566 0x156c08f41c79166 0x36241e4804c8403 0x33e2111c56b02aa) (w 0x2292113c955021e 0xe7439f43af87fe 0xdb46978449076f 0x2f541ce840c87db)) (q (w 0x2214613895903aa 0xfb4432809b0e7e 0x35744b1439d927e 0x1dd41ce836506de) (w 0x13b43e0878d0e8e 0x3594494439d821e 0xfc449f441387ee 0x104416381bc885f))) (q (q (w 0x2c7a264c36f0893 0x255226fc4210846 0x1ec49f8acd073a 0x107c4a0439d87e2) (w 0xe7447b441f8842 0x22941ff88f6873b 0x2d7469b439d873a 0x138626984731402)) (q (w 0x5cc4948a0912ad 0x10742f5807d07ee 0x5cc4ab441d8842 0x22941fb8929083e) (w 0x74c2de89588843 0x704210808f1086 0x1ee43a38a9d083a 0x22940878cf90f82)))))) (q (q (q (q (q (w 0x259220ec95507fe 0x104420982c7037a 0x1e3401b884303a2 0x24fc452841f0f9e) (w 0x2d840c041d19252 0x134c2708b3b16a6 0xfdc0e889570827 0x74620e83ff07e2)) (q (w 0xeba20ec4730d39 0x10744ab841f883e 0x171c26f88090eda 0x23dc03d839d03a2) (w 0x107635f86ea83a3 0x9f2210c3f711ed 0x171c18086350c7a 0x9f637586a70d7e))) (q (q (w 0x9f413b8d7f0de1 0xf04376860f0862 0x7441b2839d0846 0x10ba13bc4211252) (w 0x9f60e8896306de 0x24fc376861104ed 0x9f4002896507e2 0x1aea0e8c1d106ca)) (q (w 0x23dc0e8864d08da 0x744333895c83a3 0x2c820e8c39d12b6 0x4e26984730026) (w 0x9de47b8227075d 0x7444af866512b5 0x25b426c8b3a84fb 0x107c54f8226873b)))) (q (q (q (w 0x2cec06d8957176e 0x1ee454e841e875f 0x135c26c822712ae 0xebc352422791ee) (w 0x25b41ff88a5044e 0x170c44987ad0f06 0x202413e88f709be 0x7444af866312ba)) (q (w 0x9da03dc8f700f6 0x9f4566807b024a 0x1ec1fd891080f7 0x133465c407b91ee) (w 0x89e5a485b683a3 0xa13bc5c31845 0x32e213ec1270482 0xb0c25043af89a2))) (q (q (w 0x170c2f6841f824e 0x208213ec67304fa 0x308c13e85c30f9a 0x9fc6bc44218b86) (w 0x1b0c5c784d1042e 0x1084222843b0862 0x36e2211c27d0ca2 0x2fcc617842f8876)) (q (w 0x9f2211c27d0846 0x170c6118c2f085e 0x137e13b8be3085f 0xa841fa800b0505) (w 0x96c15987ed1a86 0x10fc3c9868511b6 0x170c2158d1308ba 0xa8c317842304fa))))) (q (q (q (q (w 0x137c13b8421085e 0x9de63581ae84b7 0x173213ec9db0361 0xa0e37186e10d5a) (w 0xa862ab85ff0301 0x1462151c473169d 0x2e440d742b395ba 0x21040e588a287eb)) (q (w 0xd820f1c1e310c6 0x57c1fa436193f2 0x104458388608843 0x11a43f0878d0486) (w 0x7a418989028847 0x157c2ae8c0283d3 0x3024350431380f6 0xce2e180328857))) (q (q (w 0x247c4db8cfd126d 0x35a2217c9b9129a 0x9fc001445d8d12 0x137e2e1845d0f9a) (w 0xafc12282291795 0x2d0c3528bf5061a 0x85c26b8c150622 0x11743e6803309be)) (q (w 0x1adc3f540338b86 0x16cc23484530a3e 0x1d044e48a8b0faa 0x2e3a114c07b0ac2) (w 0xac2035c06b0d8a 0x304446424587ce 0x26ac4cb88d9115e 0x16d2158c07b1316)))) (q (q (q (w 0x1f8c53343118a4e 0x11764c785050a0e 0x33ca237c46f1299 0x183411e44df960a) (w 0x6c452686f8847b 0x26e445988030ed6 0xc9c24687f289db 0x1dac47084ed031e)) (q (w 0x9443a08a8b0e72 0x203444889b91732 0x22cc0d889c90f0a 0x203427682970806) (w 0x100c0d889c90f0a 0x1c646af448d9166 0x6424180530536 0x151c0c786f90192))) (q (q (w 0x1ce454581af1952 0x1e143c389c914ae 0x213a064c07b0ad6 0x7240e2898f17a6) (w 0x71644888b319c6 0x10220e4c673123d 0x28841ea429b8f22 0x14644b844ed929a)) (q (w 0x2d2c3bf872317aa 0x5241f8894d1006 0x5dc45980e101b2 0x24dc180816d1122) (w 0x25c227dc91f02fa 0x1f45c5450797aa 0x18ec137849f074a 0x5242048473038a)))))))) (q (q (q (q (q (q (q (w 0xc040bb88b302da 0x19cc48f817d126e 0x2a2c3b045838b8e 0x2f541fa87410e72) (w 0x283c1e48971021e 0x15fc62b89b9109e 0x24dc45980d90292 0x19cc48f889102fa)) (q (w 0x384500855b138e 0x5b42c181c50812 0xfc44a6457f82ee 0x263c4cd88e105e6) (w 0x66c4b845ed80f6 0x156c2bf85ed17aa 0x71420489c71402 0x524339891f0b06))) (q (q (w 0x24dc0bb88b301c2 0x15fe0b6889102fa 0x26dc4a68a210409 0x5b40be8cbd07e2) (w 0xe8a2c1c3fb123e 0x26e41e486f50c46 0x1dec54587850b06 0x247c5ea87411392)) (q (w 0x1a8c1fd89710d4e 0x25b44d688010536 0x38406f80d90292 0x5f449b81771166) (w 0x5f62bf816d1122 0x5f400183fb09f5 0x5de0bb816d038a 0x103c206825105e9)))) (q (q (q (w 0x22ca0bec78d0e4a 0x16044c742519b86 0xa6e45981c5039e 0x1a8c27e80f10861) (w 0x15545b18b7701b6 0x2002078c4d902ee 0xfb44a68b3b07e2 0x1f843ba87470f1a)) (q (w 0x21c464085b104a2 0x13640bb85550ab6 0x247c0788971126e 0x1ec5d5829285eb) (w 0x128421d840887db 0x2dd403e8d371676 0x13ee4598bd513d2 0xe4c4fd85a50dd5))) (q (q (w 0x22445ba82f3129a 0x24dc2ad899b11c2 0x25322bfc07b131e 0x51c1b283931aca) (w 0x3bc0f989b9007e 0x1e142bf8c491a6e 0x2d8c49b85551392 0x25c427d84d902ee)) (q (w 0x13640bb855501e2 0x25341e08dd28b07 0x2eac4dc860b1ac6 0x1d1c5458c491a6e) (w 0x1f843eb8b750f1a 0x266c47085b31a2e 0x1ec45989370ab6 0x2cf424482208b4b))))) (q (q (q (q (w 0x1e643118641129a 0x182c28f832b1ac6 0x312469b85b11372 0x1dec54587850faa) (w 0x129c3a089c90afe 0x10242d284ab09f6 0x160c4278b3b135a 0xbd46e188b3021e)) (q (w 0x2d8c4cd88e1131e 0x13640bb85550ab6 0x247c0788971126e 0x1a8a17ac07b0db2) (w 0x1d0417b8a8b17d6 0xf240878bb304ba 0xfcc6a5839689f7 0x1a8c3758b7f061a))) (q (q (w 0xfcc1ff846e872f 0x1a9c37b882f0f1a 0x13ec45981ef072e 0x215c44889b90792) (w 0x15542ad82f50b02 0x25c449b84d902ee 0x2a320f7c91f01e2 0x754427894d007e)) (q (w 0x21c44c780ef03a6 0x71414d8d370b02 0x7bc0e08dc31166 0x7be26c81770aaa) (w 0x51c06d8a250d45 0xfc07781f906ea 0xb7e16f841a83f3 0x143c37185e308a1)))) (q (q (q (w 0x29f454589dd0062 0x1f6435986b50eea 0x2bfc3f087d50fae 0x238414d837312c2) (w 0x22cc087855b1336 0x10f464c429b80f6 0x2f544f4850f0102 0x2cec3a38a7d1592)) (q (w 0x74c34987e10faa 0xa6c43881f9109e 0x161469b89b90896 0x15542ad88e11892) (w 0x26dc49b84d902ee 0x263c4b888b3021e 0x7e603d80f11b02 0x2ecc17ac9ef12c1))) (q (q (w 0x263c0fc8891038a 0x13640bb85550ab6 0x22cc08789b7126e 0x26e20fcc0f112e2) (w 0x215c44881c509f6 0x22cc49b855b0b02 0xf0462489b8872f 0x25340ea82ef1442)) (q (w 0x22cc1cb898f03f2 0x13640bb85550ab6 0x26dc0788971126e 0xbbc6248a2081e3) (w 0x1e3448f894d085e 0x7e64db89610fc2 0x247c0f78dc301e1 0x1b82078cb9f0ce6)))))) (q (q (q (q (q (w 0x9720f7c73f13e2 0x10221cbc891038a 0xf260bb80e31676 0x11466248aa51441) (w 0xa6c43881f50281 0x15ec4c78d81136e 0xa6e4b88d370b02 0x7e21cbc3971165)) (q (w 0x15ec4c7894d03aa 0xe5c69b85810536 0x43c2aa855b126e 0x25c4339891f1166) (w 0x2534647827683f3 0x2a9422880fb16ea 0x7e44dc8c49045a 0xc1ff88b3021e))) (q (q (w 0x247c0dc8317065a 0x35417b83c90ce6 0x1724003800b1212 0x3c407181771676) (w 0x2c9206aca5112e2 0x117c24e40e38872 0x74c5ca845d06ca 0x127c4c7808f109e)) (q (w 0x22cc2a58d370b02 0x269207dc34307fe 0x16fc2ef82310be2 0x50c34a8353008a) (w 0x1d0c21988050ee2 0x43c4f485eb0e82 0x74c101898e808b 0x1c02281438242)))) (q (q (q (w 0x25c406b84b101e2 0x3741ff88b309aa 0x16dc3f14045909e 0x25c443881cb17ae) (w 0xd940a18b948373 0x12c442781b9008a 0x25c41ff88b3021e 0x2274204404589aa)) (q (w 0x17aa0a1c08f02e6 0x152c07d81c517f6 0x25c406b84b1008a 0x3741ff88b309aa) (w 0x1160bb84cf0286 0x155a06bc54b093d 0x5cc20480d70ffa 0x5dc267804500fa))) (q (q (w 0xfdc49b404589b6 0xfec48f830101af 0x11600180f1008a 0x3ee0b98a5316f9) (w 0x323c2bd8d37067d 0x1dc40a1cccb0812 0x11459d85c90efa 0x3c449b834302ee)) (q (w 0x1dbc0a141b981fa 0x5dc0228b3b0b92 0x3f407889370686 0x188c63686f88287) (w 0x31244dc894d0782 0x2a2c49b8b3b135a 0xc040dc839f0286 0x26e44a683c101e2))))) (q (q (q (q (w 0x24dc0bb80451892 0x4040e685c08287 0x35419983168373 0xdb40dc40d581e2) (w 0x39407788710373 0x24dc078894d0286 0xd0c06a8dc31166 0x5dc0228c491372)) (q (w 0x141a06ac00307e2 0x10243bf8acd0e46 0x2dd41f8894d1696 0x22cc06a8891038a) (w 0x11459d83011b86 0xc49b80f102ee 0x45428c40458392 0xc1fb804481ab))) (q (q (w 0x7546ea894c808b 0x33ac267843081cb 0x2d2a078cd370aaa 0x25a20a1ca8314ba) (w 0x226a0bbc38f0712 0x96c4e341f98f7e 0x11b420442039002 0x359214dc49f15fa)) (q (w 0x283a18bc5611496 0xcce4b8832d822a 0xcfe10289cb13d1 0xf521cbc3f10405) (w 0xf2649b81330782 0x2e7c1e4885f1371 0x21c44a68673123e 0x1142de81f703fa)))) (q (q (q (w 0x2b0a0fbcdc31166 0x4cc63941fd900a 0x1cdc02143c9926e 0x1f0403f878d0e8e) (w 0x44e03d83590226 0x24dc1f88a0d1655 0x22cc0fb878107ee 0x1d043bd80451b86)) (q (w 0x1140fb8781035e 0x7140018dc31166 0x5320e2cdc303ee 0x43c4b8800b084a) (w 0x370c4598007038a 0xc0465283a6800f 0x26044dc80d70ad6 0x1c087897101fa))) (q (q (w 0x1140fb88910006 0x7246e188b3038a 0x2e050818e800f 0x323a050c4610e81) (w 0x11843c38b9907f6 0x1dac4dc8891135a 0x32421740d7929a 0x18741fd8b9f091a)) (q (w 0x23844dc876b01ae 0x22cc3c088911302 0x1d5a06bca4f129a 0x35c2c8809904b6) (w 0x16dc022855b0406 0x35e0fb8dc3000e 0xd940c7c10f04ed 0x7165ff86eb123e))))))) (q (q (q (q (q (w 0x12443a38dbf093d 0x1afc37b85a3105e 0x26e43b581c50d4e 0x156c3c088911302) (w 0xc1fb8a208393 0x35c0e486bd038a 0xccc4a68a4f0f02 0x22cc0fb80070b6e)) (q (w 0x35e6ea80451b86 0xfec48f83f709d9 0xe5c43887810406 0x1c02288b301ae) (w 0x63a003cdc303ee 0x35e4a6891f191e 0x156c2b0811f1371 0x303c38b418f9302))) (q (q (w 0x2744190824b0962 0xa2417b840d0822 0x25a468e853d129a 0x27ec37d83650726) (w 0x43c4cd88e11822 0x27243c287430ee2 0x87c11441c597aa 0x18843fa880f0c92)) (q (w 0x2ee423f832b0f32 0x148c28f81c51372 0x63c2d88d170fc6 0x272454e8a8b0faa) (w 0x26044cd8bd50e82 0x1b644b8810f131e 0x2fc072818f80f6 0x247c003898f008a)))) (q (q (q (w 0x3966e188b30f6e 0x7d4077803d028d 0x26e41f1805c838b 0x1f542d884690ab6) (w 0x213c0e98bd51392 0x50202ec6fd1122 0x1b14363859b01b2 0x2c644b4830d0682)) (q (w 0x7d4077805d038a 0x3946c086fd1122 0x1144c08007131e 0x22cc4b887b7123e) (w 0x364153405d9b86 0x1741ef81410836 0x1bf444881f501de 0x1c4c780e51b02))) (q (q (w 0x1edc48f80451302 0x1766e188b312e2 0x16c423483230625 0x11344ee87d50dc2) (w 0x2ebc29e87431392 0x7160878bd517b2 0x72627e8be50dad 0x38409f86a3007e)) (q (w 0x6a40cf80d901be 0x7140e9884f00ea 0xe3c1c481771632 0x266c0fa805d06ca) (w 0x1bf444880ef136e 0x1c4c780e51b02 0x1edc48f80451302 0xfe6e188b312e2))))) (q (q (w 0x253464781d50389 0x1764db891f1336 0x21c40e783730389 0x26dc6c0805d007e) (w 0x26044cd897101ca 0x263c6e188b3008a 0xfe3db891f000e 0x11a419184550625)) (w 0x1f5437086e30b62 0x2f3c3a189c913ba 0x70c1af175e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,174),(2,16980582641),(3,131956496031856),(4,58337017197027276717432967),(5,5760432126539998129641394700165135),(6,9335137991967364071457),(7,139103053217825),(8,657604719695413264),(9,1139539913039601778),(16,139104932528309),(18,136904701649097),(19,1728663),(20,1085494517279801526),(21,69521130735134064464044180),(23,100067437764751),(24,11437526309087280939033),(25,1058472920454709362),(26,1139532212364083233),(27,132503634829457),(31,8855401006522598031386),(32,14362787926),(33,239478555724302879372056982676053456799775627191435274),(34,131956093378672),(37,1139547609687883890),(38,69288159443515199456957103638206169105),(42,52174531574135881825911143057186021425),(43,8892344074953620176926),(45,115460667252850),(46,2765619107595204950145381918234197714673066010),(49,1013431425616298014),(50,11843075425293813653526),(51,11843327642267988451354),(53,9150643533480057020530),(55,13651113095330942828587),(56,12618117929805699014681),(59,7563885732483159957646),(61,67),(66,70728027169676516144496746),(67,80274080784414),(68,6494042131851751071879),(69,15503335559),(70,1139531664017686696),(72,15100780689),(74,117570471175457090184601610),(76,139103657795805),(77,26296534919090934823247901),(79,4125806661722910743014263376384913609589063714),(80,86745039725303814443991066),(83,71032878373012853006155840),(85,309521584070535900715876286496),(86,13288718411),(87,846816880043695580120248672326),(88,1013393482733314071),(89,117570471193471488694116358),(96,2535548817783202240660741470543901),(97,9150449853955188408377),(99,213862125977699),(100,3579439764158967585178246059538173872339894287),(101,282270278373146871828672757766),(102,2028471242300489109506482273075206),(104,1187983),(105,8670956108524597166144),(106,118211594100883),(107,41210936123061253803760776063729524762),(112,1349350269887736214376938461898709597021224982),(113,968389382095708307),(115,1139547609620979900),(116,72846451587902580582596758),(117,9335174026812368273522),(120,581898015048859899945064489075),(121,1008911880117485601),(125,71032471968122000046817311),(127,6491138615640113003696900110884896),(137,10505658179453196087651880945350639257879654350865),(139,1121528814138876129),(140,126458200129611),(142,66499000712079526019022982),(143,139104932823154),(144,8855301933380123099169),(145,156547503123621811077211596800598703620128),(146,3514711),(147,1058472919313989746),(148,209530010150096005081521412084636491548285924710367238),(151,6490985159134950370192605347315744),(153,8855419042361449373723),(157,1008911880251703329),(158,12214255649),(161,29318849468124207614500886),(166,16980426977),(168,8338914727845095194738),(170,940939013525403961419945697309),(176,122407096840672632358789126),(177,9187500967539676381337),(179,70728027219221609805037674),(180,16980386011),(181,56826413324833400894414988),(183,58035339135439730027274273),(184,950361788171845811),(185,15772377230),(186,4442323119933164259420824033566753),(188,856683826994317094600625569815),(189,34760011924705551143452694),(190,71946777714161043026866710741162213408),(191,986406528108871734),(193,86446239720617418101612566),(194,128658296979510),(196,9150666051479267893363),(197,126035128903319903525101618),(198,27808651527870649867649038),(199,2776769485512112659190157602347036366623424530),(200,596724881225056973188738842653),(201,6493961064309679333511),(203,16926990841650492131713038),(205,986406526297202802),(206,1139527816330846322),(208,5111707018196975146580953457221654),(210,626446022704158281875865084041),(214,132506654941360),(219,1139547610426384498),(220,37783174906860529969782809),(221,27808651550416138681237526),(222,139104396075184),(223,9150422813659485626426),(225,75262495293066586417733690),(226,1349350269887736214376939605601358411091664922),(227,8519206292509740666384859980562462),(228,9150688563978101489821),(232,1121520566727778418),(235,7018003432872599576236663391862794),(236,123707273224246),(237,284755831075917288663650066470),(238,2535600816705977789725482202652727),(239,1058466873409724530),(240,711654509541597217),(241,864778000075456545),(242,1121528813869998255),(243,9298276029017134923869),(244,34155733486830477442940945),(245,1040431580085157911),(247,299616551602849651702133833759),(248,4422025862299828705672540457263126),(252,284745856257174233466464870422),(253,123709823361169),(254,126034796857414182844719159),(255,869298093518168209),(256,139104931954781),(258,11806461178467179749408),(260,129205905252491),(265,136905372541104),(266,91819019944070),(267,94018043199622),(268,98416089710726),(269,124804368777350),(272,14905419600110310195234),(273,38094624035527350563450348921659253937490022866961),(274,95117554827398),(275,139103926280417),(277,76171514195260713998024819),(278,9335174029561348718773),(279,194620672491619),(283,1324114368224616454),(285,36574286205931623916429337),(286,1121523315238051975),(287,9150404799260976144438),(289,309514329630174497402702397472),(290,76473265746556739791331473),(291,8855491081260635725879),(296,16107044894),(297,7870367244415686452791706793541649),(299,132506990272655),(300,963870386419859479),(301,1058472921126355058),(302,37781108803955435071840278),(303,1135044011469906035),(304,990912328974811250),(305,623992510224929416717212721184),(307,139104396075177),(308,74962256302711064495333524),(309,13873000950870357991480),(310,224307486441571),(314,170159794802573447013674270624883251871770),(315,19647258430245742634549270),(316,1035907086716248113),(317,1032479775902164654429017956383),(318,19647110820264355939172366),(320,129758144094347),(321,511804786755282129721090455014657052999714),(322,128658297323616),(323,1053944578930204810),(326,284758249185828961997027688479),(327,118211057410183),(328,284758249185828964745806757919),(329,117269494288329120636485649),(330,14362820694),(332,1414190210337841178),(333,1080982121827451022),(334,132506923385005),(335,626472622171607639805522198643),(336,66499000662538279307149450),(337,1058466323384975474),(338,139104395698349),(340,136905372786861),(341,8301899610619080089631),(342,1139547609687761010),(344,623991301299312499258460430386),(345,986406529585971350),(347,71032730817074664121368737),(348,623996742056143391110653870194),(349,29319808829438023770046493),(350,864777999537676319),(352,1400975),(354,1058470171944370350),(361,1121528812594921645),(365,475423383278404302773246763041),(367,869298094524858513),(368,117269494288334069109948482),(371,1135012671697158205),(372,1020159315623764066093530308640),(374,1072180602567601174110311768096),(375,299610809352780439751368302624),(376,15237528551280588808230),(377,390660774542806199975480254115423709274138),(378,10588976087196683132960),(381,1139547611030405333),(382,36574286124867380446691360),(386,282280554095039643588122443794),(387,11289920815357093109778),(388,9150296712870456139806),(389,139104060121269),(390,99517816004722),(391,127007150432391),(392,12986944724889504055321),(393,2515308503280075556285756197109812),(394,837769598330101906),(395,309514329630138468605683499040),(396,8634085150470546735193),(397,931043344219167655751412285492),(402,4612122915974116999197),(403,114859759342597481028821024),(404,792356587177400500631468638240),(405,517249969341432039186687935647780430217282),(406,118207768846450),(408,1058466323049455763),(411,36574175444400187866800160),(412,67706930159792552986853409),(413,2398324453952576544793),(414,2332724718724998253256490438705158),(415,299607786041985620508739362830),(420,9335137998565105172637),(421,1017933924591100018),(422,93702598165047054264844328),(426,1544801199621603384),(427,1121514519010951282),(428,12618090910408166268950),(429,309521584070553912365539541018),(430,1017931727581429874),(431,1116992773347090489),(432,41875550185329618828039415127968317470),(433,1058472919582457970),(442,7416298266895443984529),(446,2434136759790973803798492227059736),(447,36573843362474465589395478),(448,131956831666206),(449,12618009843415447429145),(450,11806208971939439173661),(451,1008911879848075288),(453,2089335797133432116889645822042122),(456,995413728840712327),(461,15772377103),(462,1058472920723120242),(467,37782326473739374294351901),(468,12618482721376321060879),(469,12618090910408166268998),(470,2398324453952106733582),(471,1121520566324584562),(472,27506087995559712257204246),(473,14429634695),(474,136905574195431),(475,767549120744280908782603853851),(484,39881261899389527615064919489227513878),(486,8043618172539943247899),(488,27808651527870649867649046),(489,37782916774043986778521632),(490,2398346975798534291481),(491,14362001441),(492,1058457525076836406),(494,8855301908088200896543),(496,1008905284121591904),(500,76473561092630749182853276),(501,61356343022191452939870230),(502,389299645075102643614248539636182877913105),(506,18136064199188913963876374),(508,1058466323385147527),(510,4464548965583463874585),(515,76473745650166570851860680),(516,16108044518),(517,76171477306278366437531848),(521,8670956121171866927218),(522,1139531116610953331),(523,1017933926738837618),(524,139103993176234),(526,136903493353586),(527,1058472919314063474),(528,27505276271257128777539606),(529,30908242676918713102727459530913218592),(531,9150404801458388541468),(532,14794739153262386675778),(533,113647624244424871515144248),(539,1468229558448218118),(542,123615100291544634567647238),(548,96723400707168338184699936),(560,126035128862779262621941786),(561,284752808613717738307371589654),(563,1486246157188956235),(564,12987070831177367224352),(580,11806208971389213605905),(583,11806479223652350337056),(586,9298276025712023183453),(587,7140022271288687504652877993533472),(588,623994324093756131316914692244),(596,1670883296013762582),(599,849264650346164774728439889952),(602,864778000343506977),(603,19647221500728248306376718),(608,12470404365078758055954),(609,282280555275775397087943393298),(610,12470512453668838203410),(612,792358098593123057195991621664),(614,120410819158130),(616,117112149532786),(617,120410953375858),(619,118211661160562),(620,120410684416114),(622,121510397894811),(623,1040449724912812182),(624,1058466323385000050),(626,846853145309220564801958363154),(631,131951999467550),(633,16617236399593237087901235419493253126),(640,8597011493599088656532),(644,122407096840658888262115334),(645,1058472916629209118),(651,123709890822301),(654,990912325082046578),(656,34760233285634986286137366),(662,1292611164287197206),(670,26296202859679909463449626),(672,15101132957),(678,136903493329049),(679,29319808829428677921341469),(684,76170591763467142023053466),(694,528139004677211781937263213393462801203217),(700,2515266406971510306941989988876316),(701,136904701657289),(702,9298276029016866521177),(710,124528251295933721028591641),(711,129206375014545),(713,819754099772031030),(715,131956832157786),(716,16108011584),(718,9187523489386238115992),(719,4650049758758457268843672161872494016852082710),(720,12987016787981636993041),(726,131956831862838),(727,12214255646),(733,9335137998015349252265),(736,309519768837001462063827255318),(737,129208120270962),(738,15705358563),(739,15436898419),(740,15705333875),(741,1666451723256750181),(742,277330306866150144393750085666),(750,284754017687187866718277197846),(756,60149298811020685395771418),(757,26297162157928485549760526),(765,2454431560583041301546289728946210),(767,120960977551507),(768,14020088509750865256508),(769,1139544860908757149),(778,136902687924377),(779,1098993768202395762),(786,1032495794575179479632694444058),(790,1085466478256726191),(792,15237960912789815353375),(795,1058470171004756141),(799,579393721486876025016562384936),(801,129206844981390),(802,9298240006262598221958),(810,1135039612953632910),(813,131957100593242),(814,104576695600647841765384221),(815,127008022683795),(820,36574175444400737622622240),(823,3579078226246335963158),(825,183),(828,4543799557759496850596632258363447),(832,1053962173062168714),(835,8043645190834743615543),(836,118211795402866),(837,309521584070535900715809177632),(843,134705409843314),(844,1121523314097250473),(845,859166961513258265664530341919),(847,1139547610090717298),(849,134154512908402),(850,124258908258418),(855,1116998272919207993),(856,9335174027361318961352),(859,13724918087124272185396),(860,14905527722240192970804),(862,139104933027954),(863,136905641074802),(865,139104664330354),(866,139104664068210),(871,9335137989766931775669),(872,74962293205176722878677106),(873,8264979100320718872634),(882,8043618185727237677083),(884,1121530463137374361),(888,98967590625448),(893,139104932503705),(895,309520072249192106574746091552),(901,1765467133854670854),(902,14351864145614343323654),(904,14499438098204019736582),(905,14647012050793696149510),(906,14315123789751604543522),(907,2312442300355490579888528234397714),(908,14942159955973048975366),(909,15089733908562725388294),(910,15089887040847405711394),(911,103373709511025554413051926),(913,3514655),(914,3547451),(915,37782916774058281973399612),(916,12618469225971206258775),(921,3449113),(922,3514649),(923,3547417),(925,9150449851753615007760),(926,3547421),(927,11437373169657520209951),(930,9150593972441799458873),(931,3547423),(933,1062978719373934731),(934,123708481183889),(935,14499591248083033849922),(936,217710819360870),(937,940931153109499728499986358304),(938,3186983),(941,215511796105318),(942,32040223802813787805122570),(945,277328793864097631546246447120),(946,9298140884736309698590),(947,3186995),(948,8117414157133615882380),(950,3514715),(952,3449143),(954,3547447),(955,9335038907827155951770),(956,37783211921946417352228890),(957,3416379),(966,3547457),(967,3187043),(968,1040451924875460755),(970,14647165200672710262850),(971,3219811),(972,14942313105852063088706),(973,15052993570294320398402),(976,8043618171432042995739),(978,32040223946946570214768650),(979,3252579),(980,986399382491603098),(982,127008761045127),(983,123314123386407213708361757),(984,3187027),(985,3318099),(987,16107626608),(989,284755528881373903497283764246),(990,990463861641951598581708914770),(993,206716307021912),(994,8043744286519219970071),(995,15503999111),(997,103375185313602399407587400),(998,129207784546474),(1001,711649014735487006),(1005,132506923581645),(1006,9150670556728431165638),(1007,1053968766440915078),(1010,1080944184179867760),(1013,517249969260297448407461202620828797698114),(1015,9335169526510537777267),(1016,15503802569),(1017,277331515939561726010775109666),(1019,1499200),(1020,1116972981198831736),(1021,1053922586415644778),(1024,16108044462),(1025,8855148809891133005857),(1026,3416435),(1027,3449203),(1033,76472675473257231524511897),(1036,123616834470152191827386402),(1037,10551947455322220896270),(1040,127007821758663),(1041,9335092953221707653274),(1043,1139547610761887858),(1049,94905288935630121780789279),(1050,1013415479879106593),(1058,132506654736553),(1064,9298167939323516395550),(1081,15772000427),(1085,9150296712869919252510),(1086,1139531116342476954),(1095,8633787881006215995425),(1097,129207784300683),(1101,11806208973589243494429),(1102,127008291586190),(1114,1121528814138736845),(1117,1135044010866090099),(1118,118211795427475),(1120,819735405792378934),(1122,837749804301860922),(1124,864771402066083904),(1125,1121528812595151024),(1126,69521130730605173451858054),(1127,136901345615986),(1129,981864992377716826),(1131,1008886590141939808),(1135,5801351036498143792124092439855135),(1137,9335169526511208865992),(1138,136352327991353),(1139,616564261504849560192244039702),(1141,309519467786282299260091490318),(1143,1134987379708313724),(1144,940931148534666677368243314720),(1145,916113412467674390415538610231),(1146,121510330515570),(1148,113643491624268673533354039),(1149,571996609764109550677930729494),(1151,132506923163821),(1152,19647258443765338347929626),(1153,12987016787981905428497),(1154,517286689366230118061172669833153459150879),(1155,1589880075775041558),(1156,98416425255046),(1157,1008911880251637793),(1168,2535585955985303143781221217329166),(1173,36574286156377732552253472),(1180,13288988817),(1200,12987052816778924843040),(1203,74960116241692341310070841),(1204,1080962878159519856),(1205,309512515282083774287235506198),(1206,1058472916428152946),(1209,12987052816778589241376),(1210,111829881506892948957519927),(1211,9298167937122211668057),(1217,1139531116678127770),(1224,15839617163),(1230,129207314342035),(1235,1139531116543623282),(1242,4543710409148386094868209466605594),(1245,9335169526510470668403),(1246,777502511240898437642916806682),(1249,8338874179505261527154),(1250,126453434687504),(1251,16108011694),(1252,3383583),(1254,5821678020403071053908916688052250),(1255,9150621011629736509529),(1256,1139547609016713330),(1257,9150666047626010296409),(1258,10551947470165694996502),(1260,13557424273),(1262,3449209),(1263,3088705),(1264,72846488039983529633185824),(1265,8264979067335235330075),(1266,1139539913106628796),(1267,11806208973588706598929),(1268,10551929453568162258958),(1269,36574286124865180886564896),(1270,8486484160886587252763),(1271,2892063),(1273,6789108968389319221393),(1274,3383611),(1275,1589803657770450970),(1277,139104932528242),(1279,126458200146120),(1280,129207382008018),(1283,8670987639222433071242),(1284,86441553801713007995387935),(1285,708131022280062442320593084447),(1286,8855301932278463569979),(1288,1445722007819452472),(1289,118210788794503),(1290,16108011627),(1291,10551947470165694996494),(1292,86441775180659589822799886),(1294,71635385522569407101362208),(1295,11437526296992653131814),(1296,8855301948774091194429),(1297,11806479192865622130736),(1299,10551974489564368805902),(1301,2629947),(1302,1445688469694595114),(1303,309514328670813196232205615135),(1304,128653330358300),(1305,7932964726946336424000),(1306,131954281111616),(1307,1139543212648317130),(1308,19647258394216945615552526),(1309,1067473522573025395),(1310,1589839395187032124),(1313,9298212975316300472413),(1315,3514721),(1319,105563720744993),(1320,14429872275),(1322,127008761372838),(1323,3383643),(1324,240188176272882659873069162527),(1325,2842939),(1326,2580767),(1327,542278794823679445675146977338),(1328,132506923409578),(1329,37783101264017565484982304),(1330,139103322218696),(1331,542278793642921171429886263318),(1332,3383607),(1333,36574286084320138514333728),(1334,2629943),(1335,13023964301730452537376),(1336,616562451916671906465533198450),(1337,12654984380961251581974),(1338,16926990787607296603275286),(1339,3449175),(1340,1292580927314640918),(1341,26599578080260235488083990),(1342,3383639),(1344,2547999),(1345,10551974491763392094230),(1346,139103053766856),(1347,9150593984536427307062),(1349,3416445),(1351,14315123807345938333762),(1352,29319845722916825407553568),(1353,12765561280206010277919),(1354,18136064257745605194104854),(1355,1139547610090455154),(1356,16643981342),(1357,1062978720179241074),(1358,3416411),(1360,136904701190297),(1361,139104932921458),(1364,129207784661162),(1365,1085494517078286505),(1366,16712106041),(1367,14020646993489933729852),(1368,120960977617035),(1369,131957100101662),(1370,8486484121853924925523),(1371,8633940996796946661425),(1373,8486340029205837258813),(1374,42041297796418856933272514776873041942),(1375,544759813427198308464242081834),(1376,9187564043223227007144),(1377,111829918476942290041921591),(1379,309521584070553915114050027549),(1380,16108044391),(1381,8486340030308973068315),(1382,1892567),(1383,32039338462675541940060166),(1384,1139539913106604205),(1385,15503310983),(1386,129204025663563),(1387,3383667),(1388,3039553),(1389,37783211921949166198521888),(1391,2332704912893443004169322554933270),(1394,8043744285425212391538),(1395,2312442301262406305528384630046738),(1396,128658297012282),(1397,2028404386284037923462673126735878),(1398,1085496716571394186),(1400,13872496542212319518776),(1401,13872496542762679066649),(1402,9298275992726473170974),(1403,11437499272096421175334),(1404,9150639008432972570679),(1405,13651153631026661179442),(1406,15503909014),(1407,36574286124867380379582496),(1408,7084369466306188484638),(1409,131957100380224),(1412,37783211994004011390222378),(1413,129207784136843),(1414,129207314727054),(1415,1035933474257379361),(1416,9187577554025263587538),(1417,1139543212648317098),(1418,1666466560019808306),(1419,1445724207648178236),(1425,981883686357368922),(1427,139100838338653),(1428,139104060407989),(1429,11585073225236054728730),(1430,1103499570611110003),(1431,132506990731465),(1432,119861197480051),(1433,16175136817),(1434,139104395583661),(1435,1121528813870399654),(1436,9799082127),(1437,129207314825370),(1439,37222278495847171376844260680000602142),(1440,9298122867041077305433),(1442,15503794318),(1443,14430052502),(1444,1139539364089176285),(1445,11584848044704326213661),(1446,123709488201878),(1450,118211728736455),(1451,123709890977992),(1453,1121528813869924466),(1454,14430060745),(1455,12885426206),(1458,106390084321065885076029457),(1459,1117025214578606280),(1460,121510196510920),(1461,1049465171377447046),(1462,15101288648),(1463,12617969311018801094687),(1464,1121530463741853896),(1467,120410952876146),(1470,15772377286),(1471,16712106153),(1472,9150422813657874776121),(1473,869295894763380881),(1474,70730204146717879035895949),(1475,10551929440923711389721),(1476,1932094823784398922),(1478,309504657042854804172140847118),(1481,139104597278893),(1482,26296202859679909463449614),(1483,136355146301553),(1485,96768433111182),(1486,623997044324487281514628432084),(1487,187),(1488,136905372786864),(1489,27808651491856696322809878),(1490,16174678121),(1491,16174096433),(1492,13873036977466138624049),(1493,7890565457472423925014783756255249),(1494,1135039612953886941),(1495,29319698112917294823981078),(1496,29319698112917294823981070),(1497,10551803340134145040406),(1499,127008023134358),(1500,12765709902292852490266),(1501,240188176272918688670088126495),(1502,29319845736440270149648410),(1503,1562812850090295378),(1504,19948530483311984024567814),(1505,1139539913509396685),(1506,139103993348301),(1507,9003002017000365203609),(1508,129758144454826),(1510,9335173996571838972018),(1511,16926990841650492131721238),(1512,1654799),(1513,15100747921),(1514,10551929453568162258970),(1515,26599578134303431016497166),(1516,26599578080272879938953242),(1517,9335169526511208923336),(1518,71032730812567764683939986),(1519,837768498281513018),(1520,277331515939561726011110653986),(1522,139103053611165),(1523,1761415),(1524,810742502202261534),(1526,309517654397557380915957006361),(1527,15772434571),(1528,864790096045736000),(1530,1058473471284396146),(1531,1135039612953886923),(1532,9335169523761758765171),(1533,1654855),(1534,1654919),(1536,1139539913509036205),(1538,284753715345052498618726211606),(1539,115461204394070),(1541,136904701657257),(1542,12765561280205473407007),(1543,27808651527885493341773846),(1545,968389932053233811),(1546,1017931725836279922),(1547,9298140900131283918875),(1549,1135028616763613340),(1550,86445058993852977741291542),(1551,1139534964968824946),(1552,1085496717980590253),(1554,132506990280809),(1555,15100780697),(1556,124259109585010),(1557,9298280541963484373107),(1558,8265123232005697019962),(1560,8892141388778314014750),(1561,128657491853510),(1562,9150593972440189042721),(1563,1139543212648267957),(1564,9335151511563212128460),(1565,1121528814205984944),(1566,123617277192009961460531234),(1567,1040451375120064627),(1568,128658296782878),(1569,9150449851754554531870),(1570,132506721837201),(1571,139104932921525),(1572,1139531116342124698),(1573,1163339),(1574,72846488039968136470396960),(1575,777500097263769101223275757627),(1576,8560329705973257519281),(1577,1022612221130992629449635618845),(1578,1085466478122352670),(1579,129207314538641),(1580,8117553798412569755763),(1581,37782916774041237999403034),(1582,139103321694361),(1584,37783396492986989851140125),(1585,16712081577),(1586,1139544862318485692),(1587,14832738502),(1588,940939013525403965817992208413),(1591,123314123386405015691821122),(1592,12618482751613226860566),(1594,8670987639219748421766),(1595,9298240006267967611082),(1596,9187537021625127215218),(1598,849303339624973870246088081440),(1599,277331515939597768003812868140),(1601,72846451592388036992663606),(1602,13651113095330674655303),(1603,7896044216647773003834),(1605,9298240006267967209642),(1606,1116991675178483832),(1607,9150666030035837517881),(1608,6715326496793754263686),(1609,32947139632030936394186758),(1610,37783211917454912755327005),(1611,1139534962686836850),(1613,1139528917520367730),(1614,123705595469969),(1615,120960977551387),(1616,124806650757288),(1617,10552235715936553009183),(1618,14429634643),(1619,16711614581),(1621,1058470170803470504),(1622,8338896710697806643314),(1623,3039579),(1624,9150566931049000927325),(1625,9150404784419448447030),(1626,9298280541963484291187),(1627,11585046203638290464813),(1629,1666456664415027250),(1631,1558357077675171922),(1632,120406858768467),(1633,9150548933144977547322),(1634,1058472370967855304),(1635,1040418382992457758),(1636,11806353092076122865689),(1637,11437499272096421175318),(1638,1139531664151781490),(1639,9150593986731289845789),(1640,15772262598),(1641,1085494518957662409),(1642,9150593986729276547159),(1643,131957100298294),(1644,131956831895610),(1645,14430126103),(1646,1121523315976626377),(1647,127008023060630),(1648,132506990485703),(1650,41210611604508806885528399841291878432),(1651,127008022667399),(1654,9335110967620351402099),(1655,1053941280395296874),(1656,16980517037),(1658,8597223194668955943054),(1659,846853145309220565352855535686),(1661,123158188392481),(1662,96718677800160054364004384),(1663,1085496717980950733),(1664,139104931954745),(1666,37783211944481459865616416),(1667,309521584070576447957808676896),(1668,8634085138376321482785),(1671,1819510327235371014),(1672,3039519),(1673,127008761258150),(1674,284753715308100463677694885914),(1675,29319845686869884500394006),(1676,1396214294534086678),(1677,1035926881885814886),(1678,11437373169657520111647),(1679,63475173277808086433841299),(1681,138554170458236),(1683,96718677800186443045756969),(1684,1135039612953878729),(1685,131956831944768),(1686,11843201538727830872090),(1687,11806208974138932191257),(1688,94911671576630870917136428),(1691,121510733349021),(1692,12765664863547799822362),(1693,1139543211641249949),(1694,131956428595296),(1695,131957100642400),(1698,1139544862318362829),(1699,138553901154417),(1702,2892057),(1703,128658296766492),(1704,1121528814004502732),(1705,128658297274458),(1706,138554573111420),(1707,1062978718233141423),(1709,8486322015906839584791),(1710,136905372786872),(1712,10552181674940316254239),(1714,11806479192865622130720),(1715,123315045737123898500644930),(1717,11806479192865622065184),(1719,123617129618052973334986786),(1720,139103993348269),(1721,1139539913106366621),(1723,1302671),(1725,131956832206944),(1726,129207313866835),(1728,9150666047630171045977),(1729,9150593984536695742522),(1730,960671696029296940649682370594),(1732,981871590654828571),(1733,12987016787981636984849),(1734,616566985867709920896671506464),(1735,129207382007955),(1736,136354877866097),(1737,136355549855864),(1739,8043645194133748531233),(1740,120410079993883),(1741,16712007737),(1742,864778000075071521),(1743,15772377223),(1744,1080990364205138054),(1745,1139547611365736648),(1746,1843233),(1747,9298240006267967594643),(1751,56825306493165181198278796),(1752,8486367051903113371681),(1753,58034269170230913495998497),(1755,128658297061440),(1756,129206845006024),(1758,9298023790046486437952),(1760,2312442299146564760276648040136722),(1761,159),(1762,7084401006901038776476),(1765,14430052491),(1766,16980385992),(1768,7859263322892843270280),(1770,193),(1771,1058470170803429519),(1772,864778000343957537),(1773,1040455773166362759),(1774,777474102996887604790609461278),(1776,8265123235304366096417),(1777,9799065630),(1779,75264524651112766155096154),(1780,11437526317883373985814),(1782,9335137985368885264541),(1785,1008911880251736097),(1787,1010272715659251607974130942004),(1790,1008902534402867233),(1791,131957100331066),(1792,8782716688776668839248514517295126),(1797,10588822942266880737311),(1799,16174686381),(1802,127008291610829),(1804,1012672734756945604285275889698),(1806,309512515282083774287235506190),(1807,15200680102428179562528),(1809,10551803340134145040398),(1813,139103321718941),(1816,284752505349182113926925770781),(1817,284752505349182113926925770778),(1818,12765664862997775466522),(1819,139104932823221),(1824,284753715308032908034016804895),(1825,1450127),(1827,16174686353),(1828,1558366973212639306),(1829,139103321694353),(1830,12885426230),(1831,16175169709),(1832,27506087995559712257204238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26dc07084d719b5 0x1144c08007131e 0x247c6e188b31336 0x6ba072c03f0f6e) (w 0x354438413f99b6 0x247c072837302ef 0x1edc4db803f09ae 0x6a64ec800281cb)) (q (w 0x73c438832d007d 0x1c4c78dc31166 0x3544e940e581ca 0xfc26b800701ca) (w 0x2a7423f854681cb 0xf4468b87410986 0x14c429b8561035e 0x274443889b9039e))) (q (q (w 0x146407e80db022a 0x22cc4c0899b017e 0x1414003898f1b86 0x394022803f09ae) (w 0xf8c1ea894c81b7 0x156c4dc804b0772 0x22443ea85b108d2 0x4040d7866f1392)) (q (w 0x39406d8177039e 0x1edc48f803f09ae 0x370c45980451302 0x1c4a01fc007131e) (w 0x1ec38c40db80f6 0x5de03d871a81cb 0x1e520fac07b0af1 0x1ec21441f780f6)))) (q (q (q (w 0x87e03d87988407 0x1e6a114c07b151d 0x1ec3a742a780f6 0xcb603d870c8643) (w 0xcaa199c07b0e21 0x1ec284432b80f6 0x48e03d81228683 0x17ea1cbc07b0879)) (q (w 0x1ec63f43e380f6 0x106e03d8d6687e3 0x252060c07b0181 0x1ec575409580f6) (w 0x2ce03d80b2884b 0x1faa214c07b0f5d 0x1ec065442f80f6 0x58603d81608197))) (q (q (w 0x10a21ec07b09e5 0x1ec637404380f6 0xa4e03d829288a3 0xbca22ec07b1781) (w 0x1ec5d542f380f6 0x11be03d856c88bf 0xe2a170c07b05c1 0x1ec094438b80f6)) (q (w 0x4a64e481b080f7 0xa52246c0930fc9 0xfdc01b43998732 0x61e0c387a0806f) (w 0x44a1e6c1ab0799 0x11d424f41138396 0x29e45ea41cb8126 0x2cfc45b4475821e))))) (q (q (q (q (w 0x24c24f44919886 0x2acc0878cd68987 0x245c481883c89b7 0x12c42f544ed923e) (w 0x72e0e5800289e7 0x86c0e58d8f18e9 0x8a227dc5ff0396 0xd3c5788303065a)) (q (w 0x141660a81508607 0x141e326899115d9 0xdbc370868d069d 0x21dc41988688a13) (w 0x14de5168d6a8a63 0x7344c78c9d10e1 0x22cc401812103aa 0x18542184121929a))) (q (q (w 0x73637d86c912d2 0x514077803b0fc9 0x103a2a5c1f30282 0x4041e4406780ce) (w 0x18a41d2456d86da 0x15e63a083b10ef6 0x1040878bd50972 0xc041a189ad159a)) (q (w 0x3f457e82948aff 0xc041e4853d0b07 0x1d722c8c133126e 0x734375459b80a2) (w 0x171c600826f0832 0x6bc07e854a839b 0x7341d2877f0e46 0xf0451089b91126)))) (q (q (q (w 0x171c09989370602 0x323c1b2856d10e2 0x1f922d2c4030686 0x146421880490996) (w 0x2cc41d9845d0b1e 0x6414a80fd020e 0x1c8c0d88bd5035e 0x23842d28b2b0efe)) (q (w 0x2b2404e8133126e 0xb244278afd134a 0x6bc07e8bd5052a 0xc4fa8785081a) (w 0x19c595877f0e46 0x25204ec133126e 0x1c543b185a580fe 0x10341b58367013a))) (q (q (w 0x1c8c3c281b1035e 0x2cac033877f13ea 0x4cc49b88e11336 0x1fc2a5884e813b) (w 0x6bc07e80950092 0x271a024c8e10362 0x27c2e98871039a 0x1d043bd8805074a)) (q (w 0x323c1b787150092 0x23844cd836506d6 0x21c409983010686 0x28841de83bb0ada) (w 0x2741e089b90806 0x1be2024c9370c3a 0x16c20e6c3c70532 0x29f4523850d1982)))))) (q (q (q (q (q (w 0x10f2201c7850f16 0x16d422b80150abe 0x291c09b81350b62 0x2f3c02787730e6a) (w 0x4040e78197069e 0x540ae807a809f 0x6bc51385b10b6a 0x1cd43918a47026e)) (q (w 0x2ef200ac101039e 0xc1c0ae855f0d1a 0x1cbc3b3832d0406 0x31427a80ed0e5a) (w 0x4dc09a845b002e 0x32a00bc323039e 0x6c2af84550606 0x289c2d885b502ba))) (q (q (w 0x1cdc4e487e1035e 0xd4419180170e62 0x20743b98af30dc6 0x73c080804f002a) (w 0xfec4e340158a72 0x13e1968714802f 0x367c03dc47309f5 0x169c1ff8dfc818b)) (q (w 0x33ea076c003025a 0xa2096c5a71baa 0x12e425440298876 0x4d62df85c312ea) (w 0x2e220cbc3dd1165 0x25d429088090b56 0xf5c25c85f50b7e 0x365c23280fd0236)))) (q (q (q (w 0x2c3425180390602 0x111401d8241027a 0x169c07683870ce6 0xc1fb88a10a16) (w 0xeaa181cdc3025a 0x2024092876d02f2 0x2f742df813512ea 0x1b41eb813d0292)) (q (w 0x10cc22083fb1b2e 0x9fc03981cb08ee 0x228418187d30412 0xc25a850b07ee) (w 0x18ea0bcc12d1b86 0x1b40b78927026a 0x72c23b810f1b2e 0x36cc1eb827f00e6))) (q (q (w 0x4b421984450882 0x1b60ea8dc3096a 0x16fc180829107ad 0xe42fa89270236) (w 0xec12083f7024e 0x8245868db31b2e 0x7543fb813d00da 0x169c076838702f2)) (q (w 0x370c09680030c3a 0x228201cc12d1672 0x254a036c92703aa 0x4f2039c8b903aa) (w 0x328465540ed8ce6 0x242c01e80ba8237 0xb740e08d9d0b4e 0x169c047890a82df))))) (q (q (q (q (w 0x15843dd416f82de 0xe8c52d8d3882f3 0x90614b817c8413 0x214213fc27f0e95) (w 0x1a4214bc55b0e12 0x4045e743038bae 0xc8e1808373060f 0xe1e5958a2b0409)) (q (w 0xf761f28be50d9d 0xfde4a1815f124d 0xb5616b82d51215 0xcc21ffc0f70861) (w 0x144c093433189aa 0xb5616a8002824f 0x2bea21ec4d70c2d 0x242a22bc545195e))) (q (q (w 0x36c44c5445b8b7a 0x1b6036892e8947 0x78e6ec809103c5 0x12a626a816d0aa5) (w 0x16e2039c0731329 0x13d62c084b58382 0x2dc05c8265008d 0x2de232863a808f)) (q (w 0x1452126c24d06f9 0x2d1c21c8265804e 0x37540e0845a86fb 0x144e01b800288b7) (w 0x128c22d86650242 0x2b346ea8dc31b4a 0xb6e16d800288b7 0x14862d38dc31a11)))) (q (q (q (w 0x4aa2a5c0ef028d 0x152c0a2802d010a 0xf422d83ef016a 0xf6c677838f05d6) (w 0xb60e0852107be 0xf40168199028d 0xf6c1ef8cef071e 0xb7a016c5210382)) (q (w 0x70403a8cef0712 0xf6290802d03fe 0x240a081670255 0x3d46d78b8307de) (w 0x116c0e08b8319de 0xf4290802d03fe 0x64c03087fa8013 0xf40e08daf0172))) (q (q (w 0x241c48cef05ca 0x186290802d03fe 0xb9403081390179 0x704004838919de) (w 0xf4290802d03fe 0x1a8c1ba81c88013 0xd941c9838915be 0x13742ad83ef123a)) (q (w 0x43c0a08daf0292 0x37c06c88b112fe 0x36bc49a816502da 0x24077816b0ed2) (w 0xf5c0e0802d007a 0x14841f7891d08b6 0xb61f988b08013 0x1484004886f039e))))))) (q (q (q (q (q (q (w 0x21340e9802c8013 0x1482004c5210012 0x26004888f07e6 0xd4c4b083c30499) (w 0x1dc43ea8b2b039a 0x1d0c4e4877b1516 0x43c5ea853d0e82 0x10cc231402d8602)) (q (w 0x14b201ec5a90942 0x11342da406180fa 0x15c420d84510a1e 0x27a400d835280eb) (w 0x21608789c914d2 0x1a9c3ba8d190d45 0x2d62d88aff0fc2 0x146c26a84430ff5))) (q (q (w 0x4da05cc1cb0a32 0x10cc03840bd9a9a 0x1c1c1dc820481bf 0x1f84353878d01eb) (w 0xca209cc5b513d6 0x29a43c288151752 0x26b436c83431996 0x37544a580090cd2)) (q (w 0x5962538762828b 0x7aa0b3c30106a5 0x182c542416b87f6 0x282468888f28327) (w 0x72634c80028333 0x73e23a85df0519 0x7d20e9c21f0fd1 0xd644c241ff890a)))) (q (q (q (w 0x1d1c39b8042849b 0x2ebc3f0815b0f1a 0x29cc1ac42df8622 0xbae537846885cb) (w 0x1d0c07089dd0f85 0x13ba188c9d502be 0x32141d5432980ba 0x158425c86a90246)) (q (w 0x11a43ea8ad714fa 0x29dc284850c86eb 0x24f21c4c9dd0ee2 0x303a0bcc92d02f2) (w 0x10a1c7c4b90ac2 0x1cdc1b68b8702ba 0x230c498878d0e8e 0x30143e0890d124e))) (q (q (w 0x10a1acc10306b2 0x56c39a87230f0a 0x332c5e7877314d2 0x2454496836d0602) (w 0xd64468897b1286 0x1ec411440438206 0x5e4497410399ee 0xd664f1897882f3)) (q (w 0x332c02ac40500a9 0x1e1404283968727 0xc0440c8d6b00ce 0x360c0bc43ab8782) (w 0xdd42ad8c8287b7 0x187448a88bf0246 0xe2412643df8a4a 0xb841e8424d94ee))))) (q (q (q (q (w 0x43c25c815f133e 0x2a1c66a85250a46 0xf7c49143998732 0xfbe2ad83d087bf) (w 0x1dd439283931ad5 0x30dc5f443938f1a 0x10163028c4487e7 0x231a0b3c10f02cd)) (q (w 0x1aa41ba8d050782 0x36446c043758a4a 0x19a445944638a4a 0x137645188b71886) (w 0x3012284c59f0e81 0x199c4d84521821e 0x199c48e454b9352 0x167e6208d5b021e))) (q (q (w 0x24744a58a0b1269 0x282449e45a992fe 0x1c2a2d5c987124a 0x197443f43338666) (w 0x21fa2ebc1d9122a 0xf04630838703b2 0xf3436983d08bbf 0x225429283108bdb)) (q (w 0x26a2f8c10f084e 0x2454444898506de 0x17ee4cf87a48beb 0x17ea2ffca311121) (w 0x11fc259852500b2 0x19bc5d183f508a6 0x17ee2b18d1707a2 0x2d605a86310fa9)))) (q (q (q (w 0x158417ac2f51411 0x184e1b781c48c23 0x16d422680230199 0x291c2878b6f06a2) (w 0x12bc2b8815b14d2 0xbbc13b87850f16 0x3361b783c119fa 0x7fe22684e703fd)) (q (w 0x139e4dc86631365 0x124230ac6631319 0x22ac45183bf0ac6 0x1b141f28c648c2f) (w 0x18be51e89608c37 0x103c20682d10e75 0x33629280cc8c63 0x94a323ce0b13d1))) (q (q (w 0x156c3124253865a 0x145e30785168c4b 0xe1a324c7c3133d 0x192c1a4465d877e) (w 0x26fc1e08b2a8693 0xe1a337c9511246 0x49c65646718782 0x29d44bb82310066)) (q (w 0x26844ca85c301c2 0x43c0198294824f 0x25ac093467b81fa 0x49e1b7815f0cf6) (w 0x50401d80dd0255 0x2cbc6e640dd828e 0x50656682948257 0x19fe405878d081d)))))) (q (q (q (q (q (w 0x119453b87290939 0x12e450b8e510e86 0x9cc07f804e8d27 0x1dec3b88785074a) (w 0x9f43a087431392 0x2f3c0858107142e 0x6fc6138c1c81ff 0x1e2412689c91b06)) (q (w 0x2434264810f0f0a 0x41e14a89271276 0x164c2ad8d7310fd 0x2a1c1ef81230576) (w 0xa341088301122e 0x16ec3a887a7045e 0x12e430e866b0ba6 0x41c0958acd0006))) (q (q (w 0x19cc3258acd052a 0x17dc5998410820f 0x360c1c4837f0f12 0x89c14a810f1276) (w 0x30c56682950972 0x41c3398927121a 0xc0408785788257 0x254449189b11416)) (q (w 0x6fe25c815f1326 0x1494180836f1369 0x17a42504211950e 0x844349807d049b) (w 0xaee25c815f0356 0x25141bfc5250a41 0x89c0df82bb121e 0x41c0958acd052a)))) (q (q (q (w 0x309c1ed41078ce6 0x43c64a88611102 0x2b3414a84b90476 0x24ec486893d0d52) (w 0x4ae3398107124e 0x1c8c4ea8a090b05 0x57c491866f0efe 0xc041b7853c837f)) (q (w 0x57c15d85df124a 0x6644a9423b8972 0x66614a823b121e 0x19cc09581bf159a) (w 0x33346504107820e 0x33345ef412b9a76 0xa45f2423b9a76 0x182416e86848577))) (q (q (w 0x8ee15d823b07b7 0x8ec33c825b044d 0x2b343398401121a 0x8ee08381ab1276) (w 0x325a1efcc671865 0x2b94368830d861a 0x16ec61088930f5a 0x2f622bccacd0b86)) (q (w 0x26c448e898d0a4a 0xe8c1df85f08bbf 0x1dec3c28629025e 0x43c3a089c91746) (w 0x5f22f4c15f1412 0x5f631487e10592 0x2eec2d883bf0a9e 0x2464543883d10fe))))) (q (q (q (q (w 0x10cc2ef85e9122e 0x156c15d8b4907be 0xa5401b823b02be 0x6ac2008579159a) (w 0x95a304c1070ce6 0x95e61984a10cae 0x1e1409785630be1 0x17a650485e91392)) (q (w 0x153c4b0817d1775 0x20f443f8563077e 0x245c48c8923150e 0x57c2ef82950bd2) (w 0xdc11d8227052a 0x15e412b8433159a 0x41c0d586730802 0xf7469d8ae482fb))) (q (q (w 0x95c21d83db02fa 0x10042bc8acd0c12 0x5f608386730356 0x2f6429282271289) (w 0x243c4a882570866 0x2b3414a857902fa 0x8ec0af86730802 0x11a20bec1070356)) (q (w 0x218211dc92f1b06 0x241c47d42578b1a 0x96c2e18d830476 0x1c5a1eec93b052a) (w 0x104439f88f904aa 0x1e343ba89dd079e 0x1f6417781590d6a 0x15840e28aff0fc2)))) (q (q (q (w 0xa544978d830476 0x71649d88c31262 0x9da12ac3df0b6d 0x1c21efc3cd05ce) (w 0x309c430858d14fa 0x71412a843307be 0x2434061810f07ba 0x41c493893b127a)) (q (w 0xf76339829502fa 0x49e4df81271249 0x1ac572862d1089 0x10ec21884d11852) (w 0x1b443ed8c21083e 0x1ae2e187ad1126 0x15f44ca86131249 0x2ee43a2441f9342))) (q (q (w 0x30340f3841f1c3a 0x119450b8741153a 0x57c250849d00fa 0x107e20f89be89a3) (w 0x248c0f380a11411 0x11843eb457982be 0x2a1c48b856108d2 0x43c4b5457d82be)) (q (w 0x15e42be836f0bd3 0x10cc2ef841f0782 0x2512268c15f09a2 0x243c4a989510c22) (w 0x309c43b44d189a2 0xdbc087858d07be 0x26fc2d589251392 0x18843148c5a8af3)))))))) (q (q (q (q (q (q (q (w 0x76443f856b0322 0x32c22bec3c1123a 0xdbc1af8461184e 0x43c3a0896b15f2) (w 0x15e41e0857d1412 0x10cc619457d82be 0x5542a088828bbf 0x1d043bd8a9d1516)) (q (w 0x243c4a9894b1412 0x5f42688d290afa 0x1ac1ee8673052a 0x1ae0018107159a) (w 0x17dc6b589df0db9 0x1aa4341867d058e 0x35ac5d386dc820f 0x20bc415878d13ba))) (q (q (w 0xf04083863d0dea 0x115414141078d52 0x25e466a88f912e6 0x5f64c2836f11a2) (w 0x5f4613858d10d1 0x20541028411077a 0x1dcc5348a470f0a 0x2b3414a85f50e7e)) (q (w 0x26141b7866b0ba6 0x19cc48a83011286 0x2c8a0bec06b125a 0x17d415d8ccd07b6) (w 0x33c42008acd052a 0x19cc4a1892d0356 0x1392141c17d00d6 0x96c12a87b50866)))) (q (q (q (w 0x55c00d8979072e 0xcfc5ea8d1d019a 0x29f456682950f8a 0x33f43c289c914d2) (w 0x5f414189870782 0x2614339891506de 0x23444bd892d1286 0x144c15e406b80d6)) (q (w 0x1ae03581ab02fb 0x502141cacd1b05 0x134633483dd8a4a 0x1ac48f8c8f0b21) (w 0x19a4497457d8ce6 0x1646141893b0186 0x1d1c50b85a513a9 0xc0438a809f1016))) (q (q (w 0x14f42c18bce8b4b 0xef41dd85a506d6 0x57c2e982d100ce 0x31c1cc45838602) (w 0xa5425c8521051a 0x2b3449183011326 0x15f42c886630ba6 0x2b3c71a40c78ce6)) (q (w 0x1fc084855f14ae 0x301409187d50102 0xa5454389730d26 0x1cec45f84ad159a) (w 0x57c2e9836f0e8a 0xcdc0a043998b22 0x17c641e88490b4b 0x8440878d8b122d))))) (q (q (q (q (w 0x275407e8afd052a 0x1e143c589c9148e 0xe642f882d10822 0xe662c8815f0356) (w 0xa5454384b90499 0x17c60af836f159a 0x8442908669122d 0x23c2f88acd052a)) (q (w 0x16440af80c70732 0x6ac2be86630006 0x169448a40c78ce6 0x31c4c2898112f2) (w 0x160a063c67300d6 0x24ec474899f0cc6 0x2c45e742119246 0x8444298bd30d5e))) (q (q (w 0x6fc0af83010dde 0xcca0dfc93b1246 0x56428880230a52 0x43c68e8b6f02ba) (w 0x2b3414a84b917aa 0x1e144e48a6914fa 0x230c2e982d10822 0xf342ad81fa8423)) (q (w 0x12e408784750376 0x2b342328433052a 0x20fc04789d90942 0x243406180030422) (w 0x19cc063857d037e 0x15a40848ace8377 0x295c02689d51c6a 0x1fc3c287871392)))) (q (q (q (w 0xefc25b89e70102 0xb44566887f052a 0xdbc39d88bf03b2 0x6fe331815f037e) (w 0x13471a8569159d 0x1e143c3810914ae 0xe1413b808100fe 0x21fc16883bf096e)) (q (w 0x57c45f81d9107a 0x6fc56682951c66 0x8fa084c15f0cc6 0x12e4126847517a6) (w 0x2b3425082950866 0x57c0848003011e 0x31c339857d0376 0x29a43e28cca8213))) (q (q (w 0xb442088785159a 0x17d20ddc9151302 0x211c56682950122 0x261448a836f0376) (w 0x19cc0638109125a 0x23c638409180d6 0x1dcc0018465024a 0x43c34d8ccb0a92)) (q (w 0x12e4339813d0e8a 0x30d46f0890b06b2 0x7541eb81ab00da 0x242063c09108b6) (w 0x502048c0c71b4a 0x1b6c0fe40c7821e 0x1484504853d0e82 0x243c1808acd052a)))))) (q (q (q (q (q (w 0x249c1fb89430fee 0x50604887f68213 0x11942de89d91215 0x4f434d8e350006) (w 0x70422d83d70282 0xfdc49389510212 0x2460d580911286 0x19cc0358591126d)) (q (w 0x3602084c09104b6 0x19ec01383110066 0x263c48f8c8f1386 0x19cc03589b7007e) (w 0x57c04885c304b6 0x45401941418212 0x6fe38e84508377 0x18c42af85a1077a))) (q (q (w 0x23a44cf849710a6 0x6940a341fb9326 0x49c21380ef03e6 0xd944b683c1077e) (w 0x374352412786be 0x109c17b80ef03e6 0x7ec09385fb0742 0xd9c1af81bb052a)) (q (w 0x1ac0d5836506d6 0x96c4c9815f0c3a 0x1f543c287410ef6 0x224c3fc89d51392) (w 0x248c33d80030f5a 0x170c0a081090ce6 0x163c21840dd8122 0xb446898c2910a6)))) (q (q (q (w 0x2f3c208823105ee 0x1e1400180dd14ea 0x248c33d89d51392 0x57c04886730b86) (w 0x1cea06ec1410212 0x2ebc29684ad011e 0x18c20a3c15f13aa 0x1fc3c6832d1b0a)) (q (w 0x12b42d08bb10fc2 0x7ee45f8919107a 0xb2c4b9830513ed 0x27cc43f41fd8cee) (w 0x7ec09381fd0a9e 0x2a1c0a380fd021a 0x23040dd80bf052a 0x1d141bb83791232))) (q (q (w 0x96c1b2836f06be 0x504084815f0ce6 0x170c44987ad01ba 0x2a1c33441278122) (w 0x277421541bb922e 0x8c43a182f717ea 0x19ec53a8a090a7a 0xa540af85c30376)) (q (w 0x7ec093800283f7 0x4240a080dd159a 0x376339809104b6 0x42606e806b1bfd) (w 0x2b3414a8d8100b9 0x19cc048806b131e 0x335a02ec10902be 0xcdc30a412786de))))) (q (q (q (q (w 0x2b3414a81270376 0x19cc035805d172e 0x25c246405d81ba 0xf0411389b88283) (w 0x1ac566829501ae 0x4240af80dd0ce6 0x2adc20840d780ba 0x17fc4d987851c96)) (q (w 0x26c331896b1392 0x49c66b810f1412 0x35c5cb8acd052a 0x1ac06e810900ba) (w 0x16944bc405d8ce6 0x196c4c2898104b6 0x1ac339805d122a 0x35e3fb805d8122))) (q (q (w 0x149400181470621 0x19ec4a28acd052a 0x249c4a1809104b6 0x243c035894d12a2) (w 0x252a06bc05d01ae 0x253406b80dd8cc6 0x9a202ec06b00ba 0x170c5fa8d1307fe)) (q (w 0x30041868ae481af 0xbe42cd41098b86 0x288c41983a30596 0x42403983c11a4e) (w 0x1c8c3bd8785036a 0x34743b9876f14d2 0x35c19c82310472 0xc2c787ad1126)))) (q (q (q (w 0x263c1ac89890e8a 0x1b461a8de11216 0x187412d85c30276 0x6ac52781c100d6) (w 0x4f408781d50122 0x17422d83d70ce6 0x263c3318d08824f 0x11a09ec1d50356)) (q (w 0x2f4c03b843b170a 0x2764047808b0942 0x6ac52781c10556 0x1ac02e8127027a) (w 0xae424c40478006 0x42415f8b451536 0x163c04780d70472 0x251401c800301de))) (q (q (w 0x96c2e1813b1216 0x2440d58a4f0382 0x17422d804700d6 0x1ac023894d01ba) (w 0x1c8c04a845e808f 0x1541b3877f0e2a 0x106a02ec2cd0592 0x34dc062406b82ee)) (q (w 0xa540878143112a 0x248c4c98acd0602 0x11cc3f886731276 0x1d0c6514077808e) (w 0xa54087838914ce 0x11cc141890d159a 0x24654280c48117 0xc041b781490a79))))))) (q (q (q (q (q (q (w 0xf0417389250f52 0x341c177892481af 0x31206bc0d70a4a 0xa5406b80dd8ab6) (w 0x19cc0458acd0122 0x1dc02384730fe2 0x265408785c080ef 0x2b3404882950117)) (q (w 0x1dc49789170e8a 0x19cc02384730fe2 0x35e25880fa80ef 0xa07dc10f0711) (w 0x49e27d8109861e 0xb143d6839d042d 0x72c03b85c306c6 0x2fe203bc04708e6))) (q (q (w 0x2fec5ec413d8c96 0x14940878a670292 0x19cc4878acd052a 0x11cc03b894512a2) (w 0x1fc45ab4077808e 0x6d62398127028f 0x374203bc04700ee 0x13ec62c80270076)) (q (w 0x11cc3f88d371402 0x4ec22d81c1008e 0x6ac03b890b1be6 0xc3c69b84fa8077) (w 0x170c23982c50fe2 0x11c0d58df30076 0x11cc093403b80ee 0x6ac41a81278b02)))) (q (q (q (w 0xee02380770076 0x24ba03bc4f5149d 0x1aa0ddc93b12c2 0x26fa035c99911ba) (w 0x45443e86af0b82 0x1e4426a865f01fa 0x334c52a8ddb042a 0x1a120fdc9230396)) (q (w 0x10c4411860718a2 0x7f60b68c49099e 0x26ec0fe87ad0ff1 0x59a108c1cb0b92) (w 0x29a404280e51a1e 0x103c033878502b6 0x19040df42158602 0x1f842d986f9090e))) (q (q (w 0xdc42941bf905e 0x6fc2d842398592 0x1d1c53b87d500ea 0x1d8c22f87431392) (w 0x19ac11c871d0e2a 0x43c4d888e9133e 0xd9c1b589bf0782 0x55c10a42399246)) (q (w 0x23a41b5823900ce 0x17044df83c11246 0x50c44a8211137e 0xc040fd8295021e) (w 0x24ec4c989230006 0xec33985c90ba6 0xee459341fb808e 0x207c10281bb0dc2))))) (q (q (q (q (w 0x3ec70087890fb2 0xa1c5668295021e 0x6ee14181cb19e2 0x43c68e8e1900e9) (w 0x291c2088acd052a 0x2074257878d0eea 0x2ac37082fd103e 0xc0dd893d0d52)) (q (w 0x24bc141890d0186 0xec33989311186 0x2302055c1fb008e 0xefc43f81fd0f5a) (w 0x6ee4dd81cb0b92 0x39454180191c45 0x9c413989c90442 0x52c20789010f0a))) (q (q (w 0x10c408e86ce8033 0x1a1432c860712ce 0x25842ad83db0d06 0x94c22e411d8396) (w 0x388c1d1810d00a2 0x1e343a387251506 0x64163811d0fc2 0x2fc0fe887f0296)) (q (w 0xddc1bc81cb1182 0x1eb41b788bf1232 0xdbc48e80030376 0x2ac56682950e8a) (w 0xec2e481fb0ce6 0x512086c0471376 0x263448e8525021e 0x1e7c34687ca823b)))) (q (q (q (w 0x12140fa83211696 0x1b8c4b0897308aa 0x27d453e89dd148e 0x1e143c4878b0d56) (w 0x24640dd840d14d6 0x1494377853f0ba6 0x25ca0a2cacd052a 0x1f6403e8961007a)) (q (w 0xc0408780fb172a 0xa542928145007b 0x2cb407a40fb959a 0x162c0fe8c490f0a) (w 0x1cfc445814914d2 0x245c1808e31136a 0xa07acacd0356 0x26ec08680f501f6))) (q (q (w 0x19cc0558acd052a 0xec2e481fb008e 0x2494292810681eb 0x2b3414a874506de) (w 0x3d40fd86730156 0x1a2c01e892481f7 0x22c48b403d8a4a 0xa5407a80fb007a)) (q (w 0x19cc0fd80ab159a 0x26c433189b68117 0x198c02287e48157 0x1eb4055836f023a) (w 0x6246ff8801052a 0x1724339808b19ae 0x22e02381cb0076 0x6ac07ac5131215)))))) (q (q (q (q (q (w 0x34240ea8d3d0116 0x22e01d81ab0116 0x25841e28d6f0851 0x11343bd87d51656) (w 0x2f645d787411392 0x14940a58e311506 0x26ec0fe40fb821e 0x1f5404280b2820f)) (q (w 0xb618085b1005a 0x1e416c82af0d05 0x156c0d381a303e6 0xee41e38715005a) (w 0xdc40b685250396 0x220c077837306d2 0xb6463894701f6 0x56c00e84550679))) (q (q (w 0x27a44b98b6f0a1e 0x1ee42b886dd17aa 0x341c40b87410fae 0x43c29283010316) (w 0x1f4279401d8d52 0x127424f85530866 0x1aba042c46b0b12 0x220c0b68085005a)) (q (w 0x231c4a3895101f6 0x1aa400e81ef121e 0x3ec441810712a6 0x232456682950a4a) (w 0x243c18080030f5a 0x11c0e585c90fee 0x25444938947118e 0x22c4a2803b1296)))) (q (q (q (w 0x252c51a81ab01ea 0x4aa00ec03b0116 0xb62c584011556 0x1ecc22884c517ad) (w 0x1094110871d0102 0x642b9856f0ec6 0xbcc1b5827104e6 0x26c1fa82ff05f2)) (q (w 0x52c1df81431506 0x11145554019821e 0x147464687f9010b 0x33c42c58ccd0802) (w 0x8e451c408b8396 0x1284118807d0c8e 0x43c21d86070be6 0x3be4df83c11246))) (q (q (w 0x1fe407dc09715a5 0xc0778d370a3a 0xa5400c88950116 0x14fc0d5866b159a) (w 0x26c449d88e9133e 0x11c0e589230076 0x30d44c986730156 0x22e00e803b0356)) (q (w 0x2ac410c821b082d 0x3be269858b0a3a 0x54407784470059 0x19643628966805b) (w 0x1a8a077c7090e0e 0x156c3538aab011a 0x16c437084330962 0x1f8440f850f0a1a))))) (q (q (q (q (w 0x43c1438e010f82 0xec48680c319e2 0x43629281ab0802 0x1c1c43f86c31bd9) (w 0x10c2095c3b9077e 0x259c4d386c51a8a 0xf6c07782a5011a 0x133462740ef950a)) (q (w 0x1a9c32b89f50862 0x10345358c4d0f0a 0xa4542812b01de 0x16c432481fe81df) (w 0x207c5b7850f0b6a 0xa1c70087c10fc2 0xdbc678810f0136 0xa54292810d01de))) (q (q (w 0x14fc3778401159a 0x11c0e581ab0076 0x1f84311824081df 0xf044b0862f1522) (w 0x147407d88c0821b 0x4342ad857510fe 0x2a1c49282950006 0x5fc4868919123a)) (q (w 0x2d44b0410d8396 0x2f5205ac10f0a4a 0x155404b81490a5a 0x2dbc28e84b1118a) (w 0x24f419284af1102 0x43c292836f0396 0x1474477412b8ab6 0x14b417383c1012e)))) (q (q (q (w 0x43c0e58bd504ee 0x136407d88ee828b 0x52420185551aca 0xdbc0e5812b028a) (w 0xc2ad810f0a4a 0xdbc5668295016a 0x19cc01d80ef021a 0x3be023801d0116)) (q (w 0x4bc44580fd00c9 0x6ac269802d176e 0x24bc339801d008e 0x2141f0402d81de) (w 0x162c28e8ccd11ae 0xb414a809b1116 0x740d58cf10802 0x245c49780470396))) (q (q (w 0xb633980ef0e8a 0x10dc12785290dc5 0x1ed43ac84e5046e 0x55c1cb80e50f46) (w 0x2f5468e801b02b6 0x2b3414a810f067e 0x27245348a7d13ba 0xf0467e87850f12)) (q (w 0x245c3a2802d132a 0x174c077892f11aa 0x7404586730a7e 0xec66b402d808e) (w 0x216339802d00cb 0x1143f2814115a5 0xa540428801066e 0x22c0e5803b159a))))))))) (q (q (q (q (q (q (q (q (w 0xb469f802d008e 0xdc47e402d8076 0x34f40ea81ab1216 0xec0168d0903aa) (w 0x2163fb802d8356 0x1a8a014c0291509 0x2aac0468bf10d8a 0x15540a48bd90866)) (q (w 0x1f4569408b99e2 0x12c426c8bd71192 0xa4045408d8396 0x29f438f4029921e) (w 0x25843f087d50e8e 0x36f2045c5250ab6 0x25c2d888c90a3a 0x2f544e4852d0faa))) (q (q (w 0xa404585550292 0xa54292810f011a 0xc331894d159a 0xec4a58951003a) (w 0xb4042890f128a 0x65a00ec0470396 0x242c0018663006e 0xb44a58945003a)) (q (w 0x11a00ec03b0356 0x2272014c01d02d2 0x34a45b6402d811e 0x7401d8047010b) (w 0x19cc032408b8052 0xdbc5cb40658116 0x52c2ff408b991e 0x23617382771bfe)))) (q (q (q (w 0x14443d18529086d 0x6c258839716de 0x52468e8555041a 0x9dc19f8a6914fa) (w 0x139c67e83c10f0a 0x2342c08dff0156 0x2b3414a810f0116 0x174c014808500ca)) (q (w 0x19cc00e803b008e 0x5a40428a348053 0xec02380291296 0x11c00e8077003a) (w 0x30b42a3401d8356 0x6f2014c92d079a 0x171c14f8b13056a 0x10b45b34047803a))) (q (q (w 0x1db4606855b027a 0x9bc0af83a50efe 0x28dc32584651626 0x2ba2032c3010b8e) (w 0x152a03bc047003a 0x19cc0c240ab803a 0x1fea077c047003a 0x127c0498097117a)) (q (w 0x21bc5ae88e30862 0x1f7207dc15f0646 0x8cc2cd410d8936 0x29a44fa8a1f074a) (w 0x1a407b81a68257 0x2f9423d843100be 0x372c340405f91c6 0x3ec086805f80be))))) (q (q (q (q (w 0xe1c1dc832310de 0x17c5e8406982be 0x265c46c80ff00fa 0xc034866710da) (w 0xee4180836f0646 0xefc6a783bd0776 0xa546a9815f070e 0x740558d5306fe)) (q (w 0xa1403b80ef008e 0x1f7a02fc047003a 0x312425084d5012e 0x52c4c18d4f0eee) (w 0x1a600181cb0292 0x2f3c05cc0fd0171 0xc0408e829500d2 0xe92077c18506de))) (q (q (w 0x1be3bd880500de 0x1b8436f85350b99 0x1bc3c388170822 0x2aec2c587070d4e) (w 0xe1c1dc83bb077a 0x199c46c836f0602 0x43c2928abc80df 0x312414a858b0962)) (q (w 0x1bc0a480691596 0x6141b780ef0cce 0x19ac00e81ab0ce6 0x11c03b805f0156) (w 0x11e00e8047050a 0x17e023801d19b1 0x2cc428c8c131b41 0x2f144e388930766)))) (q (q (q (w 0xdbc5e780fd0b8e 0xa54180859702be 0x165c33985ad06fe 0x7402f8d931af6) (w 0xb440f4405f808e 0x1140a0817280d3 0x13540718a8480df 0xa541fc8da109f6)) (q (w 0x19943348337139e 0x19cc2d6836f00de 0x11cc0e58d93138e 0x11c00e805f1af6) (w 0x1de49c800280bf 0x1022071cbd50529 0x11e00e804700be 0x1c5202fc3fb1245))) (q (q (w 0x241441940ef8166 0x1e1c4fa8a571516 0x75a07dc3c10f0a 0x1804029845308fe) (w 0x209460684690b66 0x1dfc4fa876d148e 0x57c49083fb0cde 0x26fc1e08985092a)) (q (w 0x366437c40539276 0x1e1c4fa8a8b0746 0x52407140ff8f0a 0x156c27d855707f2) (w 0x27d439188250df2 0xfec49180550efe 0x9bc07f8d651ad6 0x11cc319863b0c7a)))))) (q (q (q (q (q (w 0x26fc1e0800300a6 0x742e3899f1276 0x309436f40538c3a 0x18f42d987d913ba) (w 0x14bc33586f3085e 0x38e2b082fd0a6a 0x1b7c2fe816507c5 0x20ac52389dd0b66)) (q (w 0x19ac16380e3105a 0x38e2b082fd0a5e 0x2a2c523842f0b65 0x38c20887870f16) (w 0xf2c1e7852f0a6a 0x19cc0618adb05fa 0x230c498866b0ac2 0x2312071c9330d52))) (q (q (w 0x4360e5833107f2 0x33942578d7d0a19 0x243414a8d83021e 0x2b1c440411d8186) (w 0x4741fc810d14be 0x24b42398673121a 0x24f4354800301c6 0x11c029861d003a)) (q (w 0x2d7445e843081c7 0xa3c10b411d8fb6 0x476449863b023a 0x287c4de824b0b35) (w 0x1d1c3ba8725142e 0xe1c1de83bb0602 0x3034232811c825f 0xc30e812f0f9e)))) (q (q (q (w 0x10440958784823b 0x2152095c36f04fa 0x87c11082cd006e 0x15741f186e30a6a) (w 0x4bc08e881f0abe 0xeec1de88770256 0xc041b783870646 0xc3398199124a)) (q (w 0x26ac60b89a111da 0x187400e85c7130e 0x476071804700a6 0xa2c24783790eb9) (w 0x3ec56d891900a2 0x248437f86710ef2 0xf04354815f0ac2 0x1e142ed82f08257))) (q (q (w 0x24541b78cfd1256 0x4ac1e086a912fa 0x187400e811d0ce6 0x476071804700a6) (w 0x2cec1738149070d 0xfe410b84d50662 0x72c1b7803d052a 0x18bc5ae8294807b)) (q (w 0x155c2ac855b0f52 0x20bc39283a30292 0x249465983c10dea 0x18f4339826f007a) (w 0xc23986330c76 0x14c071811d19fe 0xf6023801d0b8e 0x19c4029c3fb122d))))) (q (q (q (q (w 0x11c4ca899306b2 0x38e01e8003125e 0x3fc6b283fb0e89 0x18cc31d863d04de) (w 0xf0400180e308e6 0x171c01e892f132a 0x165a01ec047003a 0x746c986730256)) (q (w 0x367c0e58da081c7 0x33646aa80e31b4e 0x1874023801d0b8e 0x24ac02940e3807a) (w 0x1aa42fc83c10006 0x264c4c5898f132a 0x7401e80e3125e 0x11c691803d808e))) (q (q (w 0xf42a54047803a 0x62c0354053803a 0x56c0ab84590216 0x1a2c2e08adb0f0e) (w 0xdbc67e86711256 0x1aa433981850602 0x2ba402383c100a6 0xf4142801d007a)) (q (w 0x740a6803d803a 0x332a029c9bf008f 0x11b45a6406b8162 0x38e1fd89248163) (w 0x309c49e8a6900d6 0x3fe1be854080d7 0x1ac2c6811d852a 0x1ae613887706f6)))) (q (q (q (w 0x225c0a5838701c5 0x24f4001806b05ce 0x11e01e8053008e 0x247a035cc5d1119) (w 0x309c1fd88710ada 0x5a44e38cd9141a 0x5e00b85ac81c7 0x4ae66c815f0646)) (q (w 0x38c332806b10d9 0x5a035ccd9077e 0x57c095806b070e 0x355466c81690b2e) (w 0x14c01e801d008e 0x11e2c0807a802f 0xc43a81b900bd 0x1f40b9898480a7))) (q (q (w 0x27d44e48e2318d2 0x1e1c545878514ae 0x24ec029801680bf 0x1cf40058e2280a7) (w 0x156c37c882f0e8e 0xb1c341863d0b6e 0x214c0a5805f13ce 0x14c6138bd3112a)) (q (w 0xf400b893b0782 0x14e58b840c8017 0x1bcc02fc55b0b6d 0x1ee3c3806b9516) (w 0x17dc36f806b102d 0x1ec20882c70d0a 0x1aa45c089e10c7a 0x1ee1fd80c280d7))))))) (q (q (q (q (q (q (w 0x2784071c63d00a5 0x1ac61382e700f6 0x1aa401e86ef0006 0x2b6a035c0170016) (w 0x1aa4472807b80be 0x17c37b412b8782 0x1aa46b587871516 0x140430c412f8782)) (q (w 0x168c60d80fd09fe 0x11cc6eb413d8306 0x4f40a2c1730006 0x193437a882f0e8e) (w 0x1a0c2db86850c7a 0xf0435486ef0b8e 0x4ac09782c706ca 0x7401e801700d6))) (q (q (w 0x4ac613807b0016 0x2c354806b0782 0x2ac005c017007a 0xdbc1fd818480d7) (w 0xc2db855b15b6 0x1ac3548ae90782 0x5c01e801d0016 0x1ae47087f28017)) (q (w 0xdbc03dc3fb0b59 0x15da055c9c71b26 0xa643e8815f0296 0x19b422c83f103ee) (w 0x122c4fa89dd0dbe 0x13ac3c287890b9e 0x1a2c6b28adb00a6 0x33641e08a150156)))) (q (q (q (w 0x5c0058d930d52 0x2e00e803d0b4e 0x11cc4a180651c99 0x742e38db7146e) (w 0x34ac0058953124e 0xa5200bc01d0016 0x2d7448784330bd6 0x1f43d48673093a)) (q (w 0x5cc23988830962 0x5241fb814b1676 0x2c00e8db7124e 0x42c0288c92807b) (w 0x6c41d28bb90de6 0x1c943b68825035e 0x202c4048ad70e8e 0xdc43ae40518ac2))) (q (q (w 0xe945dc86df00b2 0x1d0c3bd8a9d13ba 0x1a442ea813f0e82 0xf1c25884bf00a2) (w 0xc041ad84570786 0xdd414a8673121e 0x249c4a388c70ac2 0x1464a486670d52)) (q (w 0x156c4fa88250de5 0x243c1808abf074a 0x18cc137863d0ce6 0x1444a184730c76) (w 0x1aa449385c7007a 0x2c6db8951002e 0x11c441403d803a 0x249c1fb814b1b3e))))) (q (q (q (q (w 0x220c25c811c80a3 0x20145458c690d1e 0x1aa4493877b153a 0x12e4603405992a2) (w 0x2efc2a440658962 0x1f424f846500ca 0x1d040d781b101fa 0x254400b86a900b2)) (q (w 0x36dc01e894500a2 0xfc202cc00b003a 0x1bcc60681cd0906 0x218c2ad844b0a66) (w 0x220c61385b70a82 0x2a2c4ee8c690dba 0x1d043a1877b153a 0x4c436e40ab8d52))) (q (q (w 0x309c4ee88630dbe 0x31842a488830f92 0x1f424f846500ca 0x2ac0d781b101fa) (w 0x1aa449380590baa 0x19943338951002e 0xf44a280511292 0x166005801d1b6e)) (q (w 0x156c173826f0ef1 0x11cc06280470c76 0x14402c89431b3e 0x1aa46db803d128a) (w 0x249c4a880170dde 0x2e00e85c70016 0x103200bc233143d 0x2d5428d403d9422)))) (q (q (q (w 0x166344850700a3 0x6bc5ea80fd052a 0x243426487851392 0x1f7421c8bda80cb) (w 0x10c2055c5c5183e 0x2aa08ec4390d12 0x3744b0405980b2 0xbdc31285b681bb)) (q (w 0x1dec13d88331326 0x57c1e089d50e82 0x2c6058849e8257 0x347a097c7230361) (w 0x45626b811514a2 0x127a098cc2704ad 0x11944ec413d8816 0x4f632a813c827f))) (q (q (w 0x5966f48ae7069d 0x25406580170e29 0x5740ac81650216 0x17442e786f4802f) (w 0x77c2ad86f68197 0x105c35185c50d4e 0x1dec54583a105ee 0xb745ef418989a6)) (q (w 0x6f20c5c61b037a 0x62c1e684731aae 0x192c59a83fb00ca 0x2ba466c893b0016) (w 0x2312032c01d0006 0x127c5f38477022a 0x62e39181b300fa 0x103424783cf002d)))))) (q (q (q (q (q (w 0x218200bc78b0ee6 0x230c49880150316 0x2ba400183fb121a 0x12c423f8542802b) (w 0x3f404a85190452 0x542d985350a5e 0x3fc497856108d2 0xfec48688c31262)) (q (w 0x291c3b6893b0006 0x37e06f84a0802b 0x27a4613807d10c2 0x291c00a82950476) (w 0x57400b8723024a 0x24c449683cd030e 0xc1fd890d1186 0x560a4893b1266))) (q (q (w 0x5cc26c80971189 0x52400a81cb1676 0x59200ac00315d2 0x1d0c1e780cf0ee2) (w 0x6bc13b8bcf07a2 0x1e140648128802f 0x230c1738881081a 0x32942a240c9927a)) (q (w 0x33e2b08741153a 0x127c094c4391b71 0x33c0d8807d0a36 0x158400b80fd0d12) (w 0x5e49d88c31262 0x5e00b80ff125d 0x7145ea89c90261 0x199c0648017052a)))) (q (q (q (w 0x30c00a890d0cca 0x2ba4499800307f6 0x19449e893b19b2 0x10f200bc01d0016) (w 0x297c067cadb0d4e 0xa8c1fc82e70302 0x11cc0e5893d09c2 0x2f544f780dc8263)) (q (w 0x4c60d58131052a 0xb9c0b2c33f0529 0x127c023841300fa 0x11cc098892f1b3e) (w 0x30c00a8017125a 0x19449e83fb121a 0x6ac49d8ae90006 0x16200ac00b003a))) (q (q (w 0xbcc5d9801781fa 0x57c474899f199e 0x3232032c993130a 0x109c061c61b04ce) (w 0xbcc505413180ca 0x264c0988ccf052a 0x57c49188e9133e 0x26c14a4131930a)) (q (w 0x19649180650262 0x2460488ce10939 0x22540a6806508e6 0xc1fd88ff0186) (w 0x26fc6c9854b0c96 0x279c05285b280cb 0xbcc3c387d71036 0x30e1df8563009a))))) (q (q (q (q (w 0x4c630d826712cd 0x246445f80c3084e 0x1d1439d86e5122a 0x187401b8b3506de) (w 0x2c00a86730156 0xb745914187803a 0x57c1e6861b037a 0x20f4061887e8317)) (q (w 0x6ba061c919117e 0x1e142244017802e 0x61c0c580171392 0x2cd400580150156) (w 0xb8c3414017803a 0x245409880c28157 0x2ac30e836f0e8a 0x149462641318c96))) (q (q (w 0x245c69684c8830f 0x192c0c58131030e 0x2cd400580150ce6 0xc42098c017052a) (w 0x6142cf852506de 0xa5409882851aa6 0x5433981ab002e 0x534001801d0016)) (q (w 0x199455d4017803a 0x10645aa4131941a 0xbdc137851b1936 0x3f44fa83a10746) (w 0x62e20682770f0a 0x269440c86751bed 0x12820ccc99711b2 0x504094c49f0252)))) (q (q (q (w 0x10440cc8665007e 0x1d0c4e489dd0f0a 0x6661b78409138e 0x10e42188be513c9) (w 0x6640d780fd0a36 0xeec0988409033a 0x57c204818b0772 0xca2098c5ad06de)) (q (w 0x4c414a8463066e 0x2c03281ab1af6 0x540af801d0b5a 0x19cc00b8597029a) (w 0x74005801500ca 0x20445d2831a802f 0x104424482c70e3a 0x1d0c4e489dd0f0a))) (q (q (w 0x47428d413186de 0x6bc0c5c0fd023b 0xef40984199982e 0x27243c2840d0776) (w 0x141c01b88550332 0x24941b788ed1342 0x19944dc800307f6 0xa52098cd231356)) (q (w 0x261c60b8131083e 0x666032800307f6 0x6642bc81310529 0x19944dc800307f6) (w 0x5403280171356 0x100a00bc01d0016 0x192c04841318292 0x12c402d409188e6)))))))) (q (q (q (q (q (w 0x333455e86e1062a 0x156c6a7881f0a3a 0x149405a809b1c02 0x5441b782950b3e) (w 0x17140d58673030a 0x16c0b4828480b7 0x2440018b35050e 0x7400a80650396)) (q (w 0x1ea02dc00b002e 0x5a46bd806f066e 0x271c2048013052a 0x7400a806500b6) (w 0x60202dc00b002e 0x6ac27082a30336 0xedc5ea406f8396 0x19cc492836f040a))) (q (q (w 0x1f843c687470eea 0xcfc492407b81ba 0x11c1fd807d05ce 0x1ec4ca8d9f093e) (w 0x11cc001806f052a 0x19400b805b1a46 0x5e00a800b003a 0x146c21c86890c85)) (q (w 0x16e07e807d008f 0x5400b812b11d6 0x1be2032c9850016 0x9d4145847f0fe6) (w 0x2e8c545836b06ce 0x1d044b584211a2e 0xfec4918a09021e 0x57c0018065052a)))) (q (q (q (w 0x23a44c2899303ce 0x5400b83c10dde 0x1d8a032c61d0cd6 0x1b6c05287790516) (w 0x1f5c6b584690b66 0x1584475827b0f0e 0x1b9448a8919117e 0xf041bc836f06ee)) (q (w 0x106c1f685b280df 0xe5c01e85350a5e 0x6cc1a880810bb6 0x291c3c28a691392) (w 0x1e1c54580cb0f16 0x211c0c583c11aca 0x25f40018507006e 0x1e1c13d891511a2))) (q (q (w 0xf04335806f1aca 0x146c5308b5480f7 0xe8c07e826f0d12 0x1e144fa807b04ee) (w 0x19ac1e0806f1aca 0x11e07e804680df 0x1d1470e805b12d5 0x1941fd806f12f2)) (q (w 0x7400a80170006 0x9ec3c3405b8016 0xa14339818519fa 0x7402d854b1aa6) (w 0x5400b83c10016 0x2eec2418be080b7 0x22fc2b082430c5e 0xde41b78377122a))))) (q (w 0x332037c5250782 0x23444bd89150f8a 0x1be292806f05d6 0x25e448b87450bd1) (w 0x187403283fb00de 0x19ac00a80170006 0x32c05b052a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,174),(2,16980582641),(3,131956496031856),(4,128649974784033),(5,9150449853950691901471),(6,9335137991967364071457),(7,139103053217825),(8,657604719695413264),(9,1139539913039601778),(10,74960485203536582010994719),(11,74960485203569018073776159),(12,85315159272417455037011896745006965187313896180146205),(14,1117019714067316767),(16,139104932528309),(18,136904701649097),(19,1728663),(20,856722215074999740898906423327),(21,69521130735134064464044180),(22,1040451924674338961),(23,100067437764751),(24,11437526309087280939033),(25,1058472920454709362),(26,1139532212364083233),(27,16174669969),(28,8671010151720326799393),(29,9150643533478849101855),(30,36573843362462369485094944),(31,1080944732324888602),(32,14362787926),(33,36225357568351563639451569706118668313),(34,131956093378672),(35,1058464119462445079),(36,326710122738502948880034163708071736770591),(37,1139547609687883890),(38,69288159443515199456957103638206169105),(39,247603725516224686323537100806),(40,118211728736406),(41,37783211994006760236449824),(42,6368961373795884011951493940174897),(43,8892344074953620176926),(44,5132063720829625281833247460999282),(45,41210956484709904102574295683585802271),(46,10505725093935134790259932359498963096591505956874),(47,1843293),(48,1292581477405605903),(49,1013431425616298014),(50,41210956511946398466262548117385904159),(51,284745856294081232413839851546),(52,4169401060404111015953),(53,594245072801799372982586802216),(54,8265006138415519318049),(56,12618117929805699014681),(57,9298167925029865488417),(58,67797768039999964398932169738355474454),(59,1622161),(66,9298244509318174744795),(67,80274080784414),(68,6494042131851751071879),(69,614090803668666511784893947959),(70,343044507442738791097651472728267088453654),(72,139104396075227),(74,14351814606019314769930),(76,139103657795805),(77,26296534919090934823247901),(78,39881261899389527615105454636196429855),(79,4125806661722910743014263376384913609589063714),(80,86745039725303814443991066),(83,71032878373012853006155840),(85,132506990272657),(86,13288718411),(87,846816880043695580120248672326),(88,1058469621919826062),(89,14351832620417824284678),(91,129207784259659),(92,1053962723757211671),(94,106690950460167170545598472),(96,309515236545769524621889232925),(97,2029580173191499471215297380001981607463608346),(98,15772385499),(99,1040433772195209239),(100,23020791912696783108517992623284286271530113163290),(101,208915598712892),(103,35726146524200334781242300260686430240),(104,1187983),(105,8670956108524597166144),(106,118211594100883),(107,71032472526571102619828255),(109,1787947744971800582),(110,106394143082156856221294624),(111,12618212524090712317977),(112,1349350269887736214376938461898709597021224982),(113,71633467020638500919115808),(114,1823976541990764550),(115,1139547609620979900),(116,72846451587902580582596758),(117,9335174026812368273522),(118,442401),(119,2028387053007461865898507810070534),(120,581898015048859899945064489075),(121,1008911880117485601),(122,1085490668384796705),(125,6510963002542203947807878729392159),(127,15101255837),(129,56826809262115181792102282274938617926),(131,42041866001036592835398784237108879475),(132,15503802503),(134,71032472544639935008972858),(137,1282428976984032725543442498211747406125645841),(138,7932807101509268562034),(139,1121528814138876129),(140,126458200129611),(141,1058456975187476648),(142,118211191423090),(143,139104932823154),(144,1080969474289303585),(145,19109802627395240610011181250072821792),(146,3514711),(147,1058472921126363293),(148,129207046406286),(150,9664471073),(151,1932061834408574990),(152,794823697488902752330318045206),(153,8855419042361449373723),(154,4766938253766190357717882698653718),(156,42041297796421577053251128640680681504),(157,1008911880251703329),(158,9298276038364058402958),(159,11745239115),(160,1080960127635415152),(161,29318849468124207614500886),(162,15772434651),(163,1040455223813562570),(166,16980426977),(168,8338914727845095194738),(170,940939013525403961419945697309),(176,14942272559708702466054),(177,9187500967539676381337),(178,4340896205448476022505305385721870),(179,93695994163116321102151711),(180,16980386011),(181,1040427731794460695),(183,72844864969728566370246689),(184,950361788171845811),(185,15772377230),(186,4442323119933164259420824033566753),(187,1841990940500246534),(188,41875225666774144392830268248814780438),(189,34760011924705551143452694),(190,1085473073916026911),(191,986406528108871734),(193,86446239720617418101612566),(194,128658296979510),(195,596758430023459518457370312736),(196,8458334323337439128577729416880154),(198,27808651527870649867649038),(199,2776769485512112659190157602347036366623424530),(200,596724881225056973188738842653),(201,9335174025712856965339),(203,8855301933377975492641),(208,5111707018196975146580953457221654),(210,626446022704158281875865084041),(212,1654929),(214,132506654941360),(218,129208120254683),(219,1139547610426384498),(220,37783174906860529969782809),(222,139104396075184),(223,39461938150166757315176349699717342854711643226144),(225,75262495293066586417733690),(227,8519206292509740666384859980562462),(228,136904701427881),(229,1794187),(230,114859537981668596111482906),(231,1282437145754741668977888429077720854991986714),(232,1121520566727778418),(233,1598832848935682120),(236,123707273224246),(237,284755831075917288663650066470),(238,2535600816705977789725482202652727),(240,711654509541597217),(241,1013415479879073825),(242,1121528813869998255),(245,1040431580085157911),(248,4422025862299828705672540457263126),(252,284745856257174233466464870422),(256,139104931954781),(257,1805998431794724936),(258,11806461178467179749408),(260,284754017687187867269845041178),(265,136905372541104),(266,10505680474750054669412210551738883693013318754322),(267,94018043199622),(269,124804368777350),(271,1824012830304206920),(272,14905419600110310195234),(273,38094624035527350563450348921659253937490022866961),(274,95117554827398),(275,139103926280417),(276,1747451636638908488),(277,76171514195260713998024819),(278,9335174029561348718773),(279,194620672491619),(283,1324114368224616454),(286,1121523315238051975),(290,76473265746556739791331473),(291,8855491081260635725879),(294,5239285192883954139162),(296,16107044894),(298,128657961730246),(300,963870386419859479),(301,1058472921126355058),(302,37781108803955435071840278),(303,1135044011469906035),(304,990912328974811250),(305,623992510224929416717212721184),(306,14430027927),(309,13873000950870357991480),(310,224307486441571),(314,170159794802573447013674270624883251871770),(315,19647258430245742634549270),(316,1035907086716248113),(317,1032479775902164654429017956383),(319,1062978719373975691),(320,129758144094347),(322,128658297323616),(326,284758249185828961997027688479),(328,284758249185828964745806757919),(329,14315123814493300858897),(330,14362820694),(331,71334888480496226650529822),(332,1414190210337841178),(333,1080982121827451022),(334,132506923385005),(336,66499000662538279307149450),(337,1058466323384975474),(339,1837523629186318408),(340,136905372786861),(342,1139547609687761010),(344,623991301299312499258460430386),(345,986406529585971350),(347,71032730817074664121368737),(349,9335137995815654965405),(350,864777999537676319),(352,1400975),(361,1121528812594921645),(362,1008903634921177121),(365,58035080966592741019230241),(367,9135466939254122107373613117001444179679960571926),(368,14315123814493904920648),(370,284753715345052498620337020950),(371,1135012671697158205),(372,1020159315623764066093530308640),(373,309514329630174497402702463008),(374,1072180602567601174110311768096),(375,299610809352780439751368302624),(377,47688082829932397421023843468236267546),(378,2454411750218125035474440857845791),(381,1139547611030405333),(385,111829918476949987696984103),(387,16926990841650492131721241),(388,9150296712870456139806),(389,139104060121269),(392,164715609056293214607369159134857245483030),(393,2515308503280075556285756197109812),(395,309514329630138468605683499040),(396,8634085150470546735193),(402,4612122915974116999197),(403,114859759342597481028821024),(405,63140865398124028221031242144504447048),(406,1751918947952836614),(408,1058466323385000083),(409,30830265051093924579459078),(413,2398324453952576544793),(415,299607786041985620508739362830),(416,14942272545964605792262),(420,9335137998015349358749),(421,1017933924591100018),(422,93702598165047054264844328),(426,1544801199621603384),(427,1121514519010951282),(428,8265123232001669980187),(430,1017931727581429874),(432,41875550185329618828039415127968317470),(446,1761481),(448,131956831666206),(449,12618009843415447429145),(451,299616248522722925113529073690),(453,255045873415242229076319330314),(455,2535585955985303265378411156332566),(456,995413728840712327),(457,71947000857817277339220382600986361878),(459,15089702383366206349318),(461,15772377103),(467,37782326473739374294351901),(468,12618482721376321060879),(469,37361029557394780168056576227783341733437218488351),(470,2398324453952106733582),(471,1121520566324584562),(472,27506087995559712257204246),(473,14429634695),(474,136905574195431),(484,39881261899389527615064919489227513878),(486,981886983817388059),(488,27808651527870649867649046),(489,37782916774043986778521632),(490,2398346975798534291481),(491,14362001441),(492,1058457525076836406),(493,132506654728361),(494,1040433776624935001),(495,41875103907943641952497364479131246614),(496,1008905284121591904),(500,76473561092630749182853276),(501,61356343022191452939870230),(503,66796509210442440751923222),(504,33853944816845430664527916),(505,626470506329994801637519245342),(507,8043645209524696244251),(508,1058466323385147527),(510,4464548965583463874585),(514,1121528813869981841),(515,76473745650166570851860680),(516,16108044518),(521,8670956121171866927218),(522,1139531116610953331),(524,139103993176234),(525,15053106169082507141192),(526,136903493353586),(528,27505276271257128777539606),(529,30908242676918713102727459530913218592),(552,15052993577442018517068),(557,1761313),(559,963203790936997240536834424849),(560,126035128862779262621941786),(563,1486246157188956235),(564,12987070831177367224352),(567,64470093344386203849759068954793607185),(570,26297162157928485549760538),(580,11806208971389213605905),(584,41210611604507597074156980532410581022),(593,8486511185786645037089),(596,8117553798961654112403),(602,15101296673),(603,19647221500728248306376718),(608,12470404365078758055954),(609,13557424267),(612,792358098593123057195991621664),(614,120410819158130),(616,571984517665078793186300067872),(620,120410684416114),(621,8855491097759551512599),(622,5030631850959625915637973905571870),(623,1040449724912812182),(627,138554573144188),(630,871582331471045670604538036256),(631,131951999467550),(637,1058466873409618054),(642,8338914727844826472562),(643,132506923409594),(644,3200501320853966764643850474150350518963355670),(645,1058472916629209118),(649,1974417),(651,9187564044325758935197),(654,990912325082046578),(656,284753715345052498620269723679),(664,6369300603218489616740098515394584),(667,309504657079788835163043348512),(670,26296202859679909463449626),(672,15101132957),(677,136355147202680),(678,136903493329049),(684,76170591763467142023053466),(701,136904701657289),(703,326709956848499012219974087259701291245594),(705,11601224276475768768470177866736542921750614166983051638464529),(711,129206375014545),(713,819754099772031030),(715,131956832157786),(716,16108011584),(718,9187523489386238115992),(719,8634112154476527411223),(724,47524647472957889377966116950988480543),(725,5801393134317497750423480742182943),(726,131956831862838),(727,12214255646),(733,9335137998015349252265),(736,309519768837001462063827255318),(737,129208120270962),(738,15705358563),(739,15436898419),(740,15705333875),(741,1666451723256750181),(747,7018270861774328734662755027959839),(750,284754017687187866718277197846),(751,128657491853383),(757,26297162157928485549760526),(758,37222805907832086584262199461485469718),(762,5030577378574623272927198748041247),(767,131957100085276),(769,1139544860908757149),(778,128657893761120),(779,337597330264126235231457091032810304815133),(781,9335137998011993661554),(795,1058470171004756141),(799,579393721486876025016562384936),(802,9298240006262598221958),(813,131957100593242),(814,299616248522718419313334919194),(825,183),(831,1670871199909281824),(835,8043645190834743615543),(836,118211795402866),(837,309521584070535900715809177632),(841,284753715345052498618726211598),(843,134705409843314),(847,1139547610090717298),(850,124258908258418),(855,1116998272919207993),(856,9335174027361318961352),(859,13724918087124272185396),(860,14905527722240192970804),(862,139104933027954),(863,136905641074802),(872,74962293205176722878677106),(882,8043618185727237677083),(884,1121530463137374361),(888,98967590625448),(893,139104932503705),(906,14315123789751604543522),(910,15089887040847405711394),(913,3514655),(914,3547451),(915,37782916774058281973399612),(921,3449113),(927,11437373169657520209951),(931,3547423),(934,123708481183889),(937,940931153109499728499986358304),(938,3186983),(941,215511796105318),(942,32040223802813787805122570),(946,9298140884736309698590),(950,3514715),(952,3449143),(954,3547447),(957,3416379),(966,3547457),(967,3187043),(971,3219811),(978,32040223946946570214768650),(980,986399382491603098),(982,127008761045127),(984,3187027),(990,990463861641951598581708914770),(994,8043744286519219970071),(995,15503999111),(998,129207784546474),(1001,711649014735487006),(1005,132506923581645),(1007,1053968766440915078),(1010,1080944184179867760),(1015,9335169526510537777267),(1021,1053922586415644778),(1026,3416435),(1027,3449203),(1033,76472675473257231524511897),(1036,123616834470152191827386402),(1040,127007821758663),(1043,1139547610761887858),(1049,94905288935630121780789279),(1064,9298167939323516395550),(1081,15772000427),(1085,9150296712869919252510),(1101,11806208973589243494429),(1114,1121528814138736845),(1117,1135044010866090099),(1118,118211795427475),(1120,819735405792378934),(1122,837749804301860922),(1124,864771402066083904),(1125,1121528812595151024),(1126,69521130730605173451858054),(1127,136901345615986),(1129,981864992377716826),(1131,1008886590141939808),(1135,5801351036498143792124092439855135),(1139,616564261504849560192244039702),(1141,309519467786282299260091490318),(1143,1134987379708313724),(1144,940931148534666677368243314720),(1146,121510330515570),(1153,12987016787981905428497),(1156,98416425255046),(1157,1008911880251637793),(1168,2535585955985303143781221217329166),(1180,13288988817),(1200,12987052816778924843040),(1205,309512515282083774287235506198),(1210,111829881506892948957519927),(1217,1139531116678127770),(1224,15839617163),(1230,129207314342035),(1250,126453434687504),(1251,16108011694),(1252,3383583),(1254,5821678020403071053908916688052250),(1256,1139547609016713330),(1258,10551947470165694996502),(1262,3449209),(1268,10551929453568162258958),(1270,8486484160886587252763),(1274,3383611),(1277,139104932528242),(1279,126458200146120),(1280,129207382008018),(1283,8670987639222433071242),(1284,86441553801713007995387935),(1289,118210788794503),(1291,10551947470165694996494),(1292,86441775180659589822799886),(1294,71635385522569407101362208),(1295,11437526296992653131814),(1299,10551974489564368805902),(1303,309514328670813196232205615135),(1305,7932964726946336424000),(1308,19647258394216945615552526),(1309,1067473522573025395),(1313,9298212975316300472413),(1315,3514721),(1319,105563720744993),(1323,3383643),(1324,240188176272882659873069162527),(1325,2842939),(1326,2580767),(1329,37783101264017565484982304),(1330,139103322218696),(1332,3383607),(1333,36574286084320138514333728),(1334,2629943),(1336,616562451916671906465533198450),(1338,16926990787607296603275286),(1339,3449175),(1341,26599578080260235488083990),(1342,3383639),(1344,2547999),(1346,139103053766856),(1349,3416445),(1353,12765561280206010277919),(1354,18136064257745605194104854),(1355,1139547610090455154),(1356,16643981342),(1358,3416411),(1360,136904701190297),(1361,139104932921458),(1364,129207784661162),(1366,16712106041),(1367,14020646993489933729852),(1369,131957100101662),(1370,8486484121853924925523),(1371,8633940996796946661425),(1374,42041297796418856933272514776873041942),(1376,9187564043223227007144),(1377,111829918476942290041921591),(1382,1892567),(1384,1139539913106604205),(1385,15503310983),(1386,129204025663563),(1387,3383667),(1388,3039553),(1389,37783211921949166198521888),(1394,8043744285425212391538),(1396,128658297012282),(1402,9298275992726473170974),(1403,11437499272096421175334),(1408,7084369466306188484638),(1409,131957100380224),(1412,37783211994004011390222378),(1413,129207784136843),(1414,129207314727054),(1415,1035933474257379361),(1416,9187577554025263587538),(1418,1666466560019808306),(1425,981883686357368922),(1428,139104060407989),(1429,11585073225236054728730),(1432,119861197480051),(1435,1121528813870399654),(1437,129207314825370),(1440,9298122867041077305433),(1442,15503794318),(1453,1121528813869924466),(1455,12885426206),(1458,106390084321065885076029457),(1459,1117025214578606280),(1460,121510196510920),(1461,1049465171377447046),(1462,15101288648),(1464,1121530463741853896),(1467,120410952876146),(1470,15772377286),(1471,16712106153),(1476,1932094823784398922),(1478,309504657042854804172140847118),(1481,139104597278893),(1482,26296202859679909463449614),(1483,136355146301553),(1485,96768433111182),(1486,623997044324487281514628432084),(1487,187),(1488,136905372786864),(1489,27808651491856696322809878),(1494,1135039612953886941),(1495,29319698112917294823981078),(1497,10551803340134145040406),(1505,1139539913509396685),(1506,139103993348301),(1507,9003002017000365203609),(1508,129758144454826),(1510,9335173996571838972018),(1511,16926990841650492131721238),(1513,15100747921),(1514,10551929453568162258970),(1516,26599578080272879938953242),(1519,837768498281513018),(1522,139103053611165),(1523,1761415),(1524,810742502202261534),(1526,309517654397557380915957006361),(1527,15772434571),(1528,864790096045736000),(1531,1135039612953886923),(1534,1654919),(1541,136904701657257),(1542,12765561280205473407007),(1543,27808651527885493341773846),(1547,9298140900131283918875),(1549,1135028616763613340),(1552,1085496717980590253),(1555,15100780697),(1557,9298280541963484373107),(1560,8892141388778314014750),(1564,9335151511563212128460),(1565,1121528814205984944),(1566,123617277192009961460531234),(1567,1040451375120064627),(1568,128658296782878),(1569,9150449851754554531870),(1571,139104932921525),(1572,1139531116342124698),(1573,1163339),(1577,1022612221130992629449635618845),(1578,1085466478122352670),(1579,129207314538641),(1585,16712081577),(1595,9298240006267967611082),(1596,9187537021625127215218),(1598,849303339624973870246088081440),(1603,7896044216647773003834),(1605,9298240006267967209642),(1608,6715326496793754263686),(1610,37783211917454912755327005),(1615,120960977551387),(1616,124806650757288),(1619,16711614581),(1621,1058470170803470504),(1624,9150566931049000927325),(1626,9298280541963484291187),(1627,11585046203638290464813),(1629,1666456664415027250),(1631,1558357077675171922),(1633,9150548933144977547322),(1634,1058472370967855304),(1635,1040418382992457758),(1636,11806353092076122865689),(1637,11437499272096421175318),(1638,1139531664151781490),(1640,15772262598),(1643,131957100298294),(1644,131956831895610),(1645,14430126103),(1646,1121523315976626377),(1647,127008023060630),(1648,132506990485703),(1651,127008022667399),(1654,9335110967620351402099),(1655,1053941280395296874),(1656,16980517037),(1658,8597223194668955943054),(1661,123158188392481),(1662,96718677800160054364004384),(1663,1085496717980950733),(1664,139104931954745),(1674,284753715308100463677694885914),(1675,29319845686869884500394006),(1677,1035926881885814886),(1678,11437373169657520111647),(1681,138554170458236),(1685,131956831944768),(1687,11806208974138932191257),(1688,94911671576630870917136428),(1691,121510733349021),(1695,131957100642400),(1699,138553901154417),(1704,1121528814004502732),(1705,128658297274458),(1706,138554573111420),(1707,1062978718233141423),(1710,136905372786872),(1712,10552181674940316254239),(1714,11806479192865622130720),(1717,11806479192865622065184),(1720,139103993348269),(1721,1139539913106366621),(1723,1302671),(1725,131956832206944),(1732,981871590654828571),(1734,616566985867709920896671506464),(1735,129207382007955),(1737,136355549855864),(1741,16712007737),(1743,15772377223),(1745,1139547611365736648),(1746,1843233),(1755,128658297061440),(1760,2312442299146564760276648040136722),(1761,159),(1762,7084401006901038776476),(1766,16980385992),(1770,193),(1774,777474102996887604790609461278),(1776,8265123235304366096417),(1777,9799065630),(1779,75264524651112766155096154),(1785,1008911880251736097),(1791,131957100331066),(1792,8782716688776668839248514517295126),(1799,16174686381),(1802,127008291610829),(1806,309512515282083774287235506190),(1807,15200680102428179562528),(1813,139103321718941),(1816,284752505349182113926925770781),(1819,139104932823221),(1824,284753715308032908034016804895),(1825,1450127),(1827,16174686353),(1828,1558366973212639306),(1831,16175169709),(1832,27506087995559712257204238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158433982ef0309 0x1942a58d53050a 0xf0400e805b052a 0x127a02dc015002e) (w 0x13423287411ac2 0x225465888530322 0xf5443a8c2717a6 0xf044c2892302be)) (q (w 0x18ac26186d080cb 0xd741038b67117a 0xdf41c885a3006e 0x141c07f85b70b7a) (w 0x306c08c8190806f 0xdbc61385b710fe 0x20f2037c6ef0d5e 0x309c5e9887f0446))) (q (q (w 0x43c4fa8a571516 0x25ac3c2878704b2 0x1be0d5806f1aca 0x1f44348a7d01bd) (w 0x33f419f8c270f0a 0xa5403789150bea 0x18741fd8065006e 0xc1e086ef0016)) (q (w 0x6ac00e8015002e 0x37046b5405b80b6 0x1e1441983a30196 0xddc05f877b1516) (w 0x1d044e4837906de 0x25c50b8e1d0fbe 0x4f40af807d0126 0x2c02d854b1aa6)))) (q (q (q (w 0x5c00183c10dde 0x10c202dc01d002a 0x1961be86890536 0x1f407e810f052a) (w 0x16b41b78e1d12d6 0x16c2cb8d9307f6 0x54005801d0006 0x4c413b405b802e)) (q (w 0xdbc2ad80ce80df 0xfe40bf82610da2 0x1ee23981cb0546 0x19f2049c39b13d1) (w 0x2dac2ad8685143a 0x367c24e80c50826 0x5c00a801d08e6 0x2d60d5800b00b6))) (q (q (w 0xd2c28281650309 0x72c03e80970fbe 0x17142a5813d0006 0x1bbc005801d016a) (w 0x16c00a80170782 0xa8c0a48188812f 0xa541cd833e816b 0x16b467e8787016a)) (q (w 0x271c2048d9307f6 0x5c1e0805b012e 0x56005801d002a 0x218c357853901c1) (w 0x251c02c80fd1466 0x25444a183f70502 0xc1fd890f0c96 0x5e00a800b003a))))) (q (q (q (q (w 0x17644b083130db9 0x27743ea8369089a 0x27241888bd9175e 0x2824292810f0e86) (w 0xfec4878017052a 0x249c4a3800b0006 0x250c00e894912a2 0x5e00a895307ee)) (q (w 0x254c00b814d1289 0x2e8a00bc015003a 0x11c02cc5611896 0xbd414a4047814e) (w 0xc1fd890f008e 0x11e4a189270ac2 0x16e232805f0a8d 0x1c42d18c2710c5))) (q (q (w 0x27fc219842d0b6e 0x2a7453b805b093a 0x243c50487410e86 0xc01b83fb052a) (w 0x1bbc02389450a0e 0x254449381ab002e 0x541fb8943003a 0x5400e8d2b0016)) (q (w 0x5e00e80151b6e 0x5400580d302e5 0x7400a8db7002e 0x22446689388017) (w 0xc171808f0176 0x6ac09d890b1af6 0x75422d81c1003a 0x2f4c15e40158016)))) (q (q (q (w 0x6ac00a81e30356 0x2b5437c40158016 0x5f469540178a8e 0x6ac00e800b002a) (w 0x566318b5a8017 0x11e1b582cf0821 0xe8202dc25f0861 0x1d0440c877b063e)) (q (w 0x2ebc0d7827708a2 0x1a9c0718c3a80bf 0xed40f283c106ca 0x239a044c9251aba) (w 0x145407e82310962 0x182c21f8cdf0be6 0x1bac0ca8dc4812f 0x260c26385030ca6))) (q (q (w 0x10c435886c901ce 0x2f0c66e80a7950a 0x86c11e8ca0816b 0x1a9c2588b10818b) (w 0x3362df86910d2a 0x1a92067c66311b9 0x2132013c0271212 0x15ac0aa8ba3027e)) (q (w 0x196c0d585ff0446 0x34e5458a9d0ef6 0x37e22781d3045d 0x3866158cb51401) (w 0x38e0c784bb181d 0xe9a073c77502cd 0x162c01a40ff8ad6 0x34dc21d8b7c8233)))))) (q (q (q (q (q (w 0x4c661388888257 0x1cfa004c0091319 0x13a4260413d86ca 0x20a09fc6950d22) (w 0x5dc395841b1206 0xe6c0d8408381b6 0x9bc1d2877f0e46 0x11cc2e383010c76)) (q (w 0x10e4132805081b7 0xd5403840518862 0x24ec4308cc306e6 0x171c5034165852a) (w 0x5cc043808f09b2 0x21e0e584731676 0x20fc49e8b65126d 0x33845be408f925a))) (q (q (w 0x35626a80d482ef 0x155c2588cbb1615 0x3543e984790aa2 0x5f63d687e481ab) (w 0x1a7a06acce701a9 0x1b7a0b8ca9702e2 0xc043548af70606 0x11cc0e582a082ff)) (q (w 0x16dc3078bac8303 0x51c0c0418996da 0xb0c001414788e6 0x62e16b80028303) (w 0xa0c8c6370005 0x308400141958b1e 0x66e62b80028333 0xa0cecc790005)))) (q (q (q (w 0x380400141a39aae 0x6ae1fc8002834f 0xa0d8c4050005 0x5bc00141bb84fe) (w 0x5ae0b5800282df 0xa0e2c5bb0005 0xf6c00141418282 0x5f60be800283a7)) (q (w 0xa01bc0370005 0xb400140898112 0x2ae0558002805b 0xa086c10d0005) (w 0x34c001407b80f6 0x34e22d83d68007 0x1baa0ebcaf51585 0x170a0efc60b1b46))) (q (q (w 0x1020f1c5bf12ea 0x8c454a41e5959a 0x3754005838083cf 0xef40b0822083d3) (w 0xe9418e82350466 0x27d462a8af7073e 0x13243c281bd14d2 0x24405588a91216)) (q (w 0x192c45188ad1132 0x171c31a826f0602 0x310c45788b71142 0x192c1a18dd50016) (w 0x30c4341416183d2 0x22ac0f0890b0c36 0x6f20f7c64b1146 0x1320dec61b18aa))))) (q (q (q (q (w 0x21e46c48563077e 0x1e1c0558837037a 0x24445481ef0992 0x228c45588a10c3a) (w 0x7a40b0864b1baa 0x1366ea800b116e 0x18cc137863d1611 0x34a048c4730c76)) (q (w 0x22a44288adb03ba 0x244055c8b90782 0xf0418085c715ea 0x13445188a11172) (w 0x2c45b83431886 0x37402040919baa 0x35943c58a4700f6 0x22841e08c43116e))) (q (q (w 0x1ee6ea800b1146 0x242c0438d9f02e9 0x22ac0e5807b03c2 0x1ee6ea800b1146) (w 0xa6436881490229 0x121c1f888791322 0x1be46298be70c7a 0x1a9c45389f51516)) (q (w 0x1e143c3852f0a6a 0xc5c1758adb0922 0x22cc621861d1aca 0x22dc1fe88591152) (w 0x3d445188ab0782 0x228445c807b10a2 0x2446ea800b1166 0xd0c457804d0cca)))) (q (q (q (w 0x1366e18dd50016 0x1e142788a7d0205 0xdbc10282ef14d6 0xc42ed803c80f7) (w 0x375420980368063 0x306c31e8176806f 0x16dc2ad80630df2 0xc201ec8b9184e)) (q (w 0x10401e885910f6 0x2a2c4ee817f006e 0x1e244598a6915ae 0x33f433287850f0e) (w 0x1340a688b90782 0x310c45188af1142 0xc61a18dd50016 0x70471580350b71))) (q (q (w 0x1346d28030806b 0x2c54c40319b86 0x237a018c0311baa 0x51459840379baa) (w 0x171c5e282fb0862 0x2e541cd89ec807b 0x162c64f404d8a7a 0x6ba031c47301b6)) (q (w 0x27b44be8ab50a12 0x104087888d00c6 0x21e1a18031007a 0x224403180490791) (w 0x43c0a180870cca 0xf40208cd90602 0x4a2031c3430062 0x2ab40344087938a))))))) (q (q (q (q (q (q (w 0x5040944087810e 0x156c0af8087007e 0x4c08f83570b2e 0x35ec03186bd19b2) (w 0x2ff427d40138062 0x12a01fc4730b16 0x303c13b855b0772 0x12c401f859713da)) (q (w 0x13444682f713a2 0x43c66c80310136 0x38a01fc0311a02 0x156c2c585970266) (w 0x336404d8891023e 0xc41a18041021e 0x10401f86651a02 0x35ec1c080630026))) (q (q (w 0x4e2cc80310686 0xfe25186650241 0x4e6e18dd50026 0xde6ea80371145) (w 0x370c450404b9b86 0x6c10680ee80c7 0x21e4f4816717aa 0x165c504815f1399)) (q (w 0x4c04c81690702 0x370c1a1804119b2 0x4c6d28031007a 0xf404c811e807b) (w 0x1ea2009c0130062 0x10e42cb814908e6 0x27d428d88331656 0x1704020878501fa)))) (q (q (q (w 0x26ac02683c11aca 0xc0400983430562 0xf61c08dd51a56 0x28bc04e826f1551) (w 0xf433289b90782 0x336418085c70026 0xe046ea8d2b1af6 0x15845318066807b)) (q (w 0xf04332859713da 0x13ea026cdd51a56 0x2462398d9f18ee 0x244024804d1a8d) (w 0x35ec6958381007a 0x33642e380131baa 0x375401f403d9b86 0x26aa01ecdc3007a))) (q (q (w 0x1243bd86651066 0x4c0d78bcf0e82 0xfe2cb815f0602 0x14645b884f90455) (w 0x3f408780411662 0xd0c0488381007e 0x166401885c70026 0xf201fcdc319b2)) (q (w 0xf601f81c10b7a 0x3f40878b770081 0xbcc446403f8686 0x86c2ad81af0662) (w 0xa8c0d582610292 0x265c46c81cb08e6 0x13606b8b3a8093 0x35ac531881900e9))))) (q (q (q (q (w 0x29dc3c287d506ce 0x6bc3a189c904ee 0x124020804d0292 0x199446c8997007e) (w 0x5ca024c3c10686 0x12402280998282 0x355401e84ef0122 0x19402040498026)) (q (w 0x1d0402c8bd501fa 0x57c475827b00fa 0x35541e080490b2e 0x33642cc8d7b09de) (w 0x12601e83430026 0x1961e0839b1471 0x19413c80070131 0x3364024819b007e))) (q (q (w 0xf42778dd51a56 0x1f32003c0131aaa 0x4745b882c10d2e 0x1041be80b10a32) (w 0xf41a180fd021e 0x23c4035403f8062 0x1c7440886b70dea 0x35ac2b385650516)) (q (w 0x2a2c3c280170196 0xd9c107826f153a 0x10843a089c906d6 0x57c01f89d512d6) (w 0x35541e080070b2e 0x375466c8d2b09de 0x4c01886d90c3a 0x1e6e18049007a)))) (q (q (q (w 0x34ac0ea8dc30701 0x36940038dd51af6 0xcd40cf4007800e 0x22f410580790dd6) (w 0x231428986cd01f2 0x6645f7843117be 0x1d4a009cdd50fb6 0x5e41287850ac2)) (q (w 0xaca01ec35700a1 0x6ac2ac88c501b2 0x33fc0e58473021a 0x1262218a12807f) (w 0x13a028c8bd118a 0x289c19383cf0102 0x1d1c5458d2f0912 0x1f5c0ae81590f1a))) (q (q (w 0x15842d98d170fc2 0x3244009404f8202 0x132c28c836d07be 0x4046318be7118a) (w 0x2fbc218805110c2 0x375449383430fb6 0xc4002803f1142 0x68c3414013800e)) (q (w 0x4a01fc64d08da 0x1c2e3800504be 0x10cc05640138062 0x6cc288854300fa) (w 0x1f543a38a7d14ae 0xa4c41f40518fc2 0xac21a8077065a 0x3dc4ff846502f6)))))) (q (q (q (q (q (w 0x24cc49888c30862 0x1412f8cc48057 0x1ae3278e4e80cb 0x318c1c6807797be) (w 0x5740ac85b30056 0x17b41e8805104be 0x158425c8c870a3e 0x43c032892d02f2)) (q (w 0x228401f80130082 0x141a1892f127a 0x1462009c031000e 0x131c31d8217133a) (w 0xae0e584730356 0x14645e804911dd 0x21dc03cc36d060d 0x254c45c8051182e))) (q (q (w 0x28cc1d940519baa 0x29452c40999192 0xf040af892100ce 0x18ec23287d30ac2) (w 0x85c00888d311ae 0x4645e80990092 0x1645d182c1016d 0x250c43185610202)) (q (w 0x1e141744049928a 0x21a44fa80168133 0x1240dc886b0a62 0x27d465b40178602) (w 0x12ac253804987e2 0x332418b8bed0f0a 0x20dc42c83c106da 0x228c45587651152)))) (q (q (q (w 0x18742898011002e 0xac27183010cd6 0x144002825f0862 0x375412f84310056) (w 0xfc0098301000a 0x171c5f78031000e 0x305c25c81ce8023 0xc0445c89ab130e)) (q (w 0x25141c78942802f 0x282452e883280a3 0x119431e87268137 0x14204ec63b0c6a) (w 0x379a028c8a3021e 0x16c37586ed0d9a 0x43c2e083650136 0x27d404c405b8602))) (q (q (w 0x296137809c8133 0x22a425c8099073e 0xf040cc805b10a2 0x104032801700a2) (w 0xd0c6ea803f0022 0x1c2e380050c3a 0x4600983010062 0x2184643810502f1)) (q (w 0x4e49783430082 0x232a008cdc30021 0x5cc6628e43085a 0x233c57240178a0e) (w 0x11945a0829d18c6 0x2b64c38c0d0b62 0x2c620e8d510dd9 0x178c38e845114f5))))) (q (q (q (q (w 0x9dc53a82f9077a 0x2c205bc10f0a7a 0x157c05b80cb86ca 0x1e143ea8489015a) (w 0x305c3a089c9153a 0x26ac4c385ab10aa 0x268445c88ed132a 0x1c6ea893d12a6)) (q (w 0x2b61a180410062 0x233c058839500ed 0x2f203bc031000e 0x13c23484230152) (w 0x1dc4308c8706da 0x2284496883f021e 0x230c498892f124e 0x13e1a180411baa))) (q (q (w 0x29a439f838b1a39 0x2c8c3c2815b0512 0xd941ca8d6504ee 0xf044bd88cf0162) (w 0x28c09b4077821e 0x1e244e4873313d2 0x149c69782df0f0a 0x43c03b88690d0e)) (q (w 0x25e44be88470782 0x250c45488d112f6 0x11a41f8832a80ef 0x12cc25584a7039a) (w 0x345c3bd8a8b0faa 0x1d044e4810f181e 0xdc45183f71082 0x1b6430e8dd5128e)))) (q (q (q (w 0x141c01e80410cd6 0x15841a18031000e 0x28e0358ae4806f 0x2a646780b1072a) (w 0x2c6475807d00b1 0x21641b6852705d5 0xdc05482590162 0x5c2898dc30082)) (q (w 0x1c1a18507007a 0x32c4b540378062 0xdc4a288ab021e 0x5c056804f00ee) (w 0x146ea8dc30a26 0x44283803d0082 0x461a18031000e 0x4401bc51319f5))) (q (q (w 0x84a008c0071baa 0x16f46318b6d056e 0x250c08785dc809f 0x1c8c0c140779146) (w 0x2cac02b877f021e 0x24b2056cd891836 0xf346ea89270192 0x2f3c66d8040816f)) (q (w 0xd9405b8301015a 0xf3427e84f70dd6 0x15c2a0843105ce 0x19ac30e834304be) (w 0x16f40e085b7000a 0x442e3804f007e 0x370c6ea8031000e 0x81c28b859c80af)))))))) (q (q (q (q (q (q (q (w 0x2b446780a2815b 0x370c01e8513002e 0x318c2de85b700ae 0xc41a18dd5007e) (w 0x1702003c0070022 0x1cfa008c36d020a 0x972018c40d14da 0x309c42c4057821e)) (q (w 0x2b3402580408147 0x1372025c343000e 0x370c45b88ab0a4a 0xd0c003803b0082) (w 0x2b60038acd1baa 0x2af205bcacd000d 0x1654613887b04b2 0x33f205ec8b70082))) (q (q (w 0x2f445c81d715b2 0x10409388a90972 0x21e205ec8b70686 0x2f40a38d890cba) (w 0x22dc58088a11146 0x2b46ea80070076 0x2b66e18343016e 0x2aa05ec12b1b1d)) (q (w 0x2ea055c8b715ea 0x52440981a505b6 0x2ac5a28be5049a 0x34405e88a90972) (w 0x37cc45585250072 0x34c0e0890b0276 0xd0c45b8b01015a 0x1c01d88a31142)))) (q (q (q (w 0x201c0e340bb9baa 0x22e40eb83c103ba 0x165425a40c9916e 0x34c09388a90192) (w 0x228c1a188b71602 0xec45080bb149e 0x370c0568dd5000e 0xd241f28be8815b)) (q (w 0x35205dccf1038a 0x2b6c1848ad70ab6 0x33f41e0868b0f0a 0x2ec45c8af50156) (w 0x228c1a188b71602 0x61a05dc8ab0602 0x149434588b90c96 0x9bc26f80e88193))) (q (q (w 0x27d450f839f0462 0x1e1407e8d8914d2 0xefc44d81f9070e 0x32402080bb10f2) (w 0x228c1a188b71602 0xfca05dc8ab0602 0x3c2006ccf1001a 0x34055816d035a)) (q (w 0x37cc0b78e470072 0x22ac05d845b1216 0x228c1a188b71602 0x16540e283f2801b) (w 0x122c024403999e2 0x2b6c3c284eb0a76 0x33f41e0868b00a6 0x216401c88b915ea))))) (q (q (q (q (w 0x22dc335861d184e 0x87469840398602 0x3943ac875f069a 0x29a44fa8a1f003e) (w 0xe1c3c28153029e 0x21e41df889b03f2 0x22dc2e9861d0072 0x346d283011132)) (q (w 0x22dc58088a11146 0x3754003803b0686 0x142a006cdc3015a 0x1c6ea803b1b86) (w 0x162c301400d801a 0x2d40208e311106 0x375449380070686 0x218a00fc00d0d96))) (q (q (w 0xfdc5e781010df6 0x249c180800d003e 0xd94010401f9baa 0x35c45f8801f0073) (w 0x1c0068dd51816 0x202c3a3804a803f 0x220c0a48c488077 0x12c40208e310a7a)) (q (w 0xd0c01d8695019a 0x249c1808007001a 0x792024c5bf1baa 0xd0c02483f70a7a) (w 0x37544938301000e 0x12e65386908093 0x249c180800d0076 0x1241b285bf1baa)))) (q (q (q (w 0x7e6ea88a3003e 0x167201dc4730235 0x1bec024ce370326 0x1c6b88c0b0076) (w 0x14e1a18dd5001a 0x2ae5ef8e411645 0x2182056c6fb0019 0x1046ea8c870086)) (q (w 0x2d6023809e8087 0x20143c2897b11a2 0x1dbc53483bd02be 0xc0466580310a7a) (w 0x2ac18e80ad0086 0x2dc020810f0792 0x1b642e9861d0686 0x1c0068c0b0dde))) (q (q (w 0x149c17240ab9ae2 0x1bec020885904b2 0x22845f488a9159a 0x302c00f80530156) (w 0xd0c00680071ae2 0x34010803a80a7 0x340038d711816 0x46c25c83ea8157)) (q (w 0x43c0108bdf1646 0x302c1a180b70082 0xd946b88007001a 0x2ec0108be88177) (w 0x35c402983650156 0x14e00680071816 0x346ea8097014d 0x2b440624097800e)))))) (q (q (q (q (q (w 0x6ec59482a10952 0x25c328858708e2 0x25e2df800d000e 0xec32988731791) (w 0x1ac2053c00d0df6 0x167401d860b0ca6 0x25c67680a70092 0x3754006800700a6)) (q (w 0x1b24410403b8686 0x33b401d81c916fe 0x340038053012e 0x38dc5b48b108077) (w 0x82024c6cb187e 0x3402486510616 0x13dc5884049800e 0x30fc21886c91726))) (q (q (w 0x1c00688730832 0x1c22081c8812f 0x25c65040a7801a 0x127a024c049014e) (w 0xee403e87050c56 0x10a04bc031172a 0xe404b40a78df6 0x10436580a70602)) (q (w 0x7c029803b0092 0x35ca01cc343001a 0x24b401484b91c92 0xc0458a80968053) (w 0x69c3e7880b0052 0x1194020810f0b7e 0x12443986530c72 0xd0c00f803b00a6)))) (q (q (q (w 0x25e0ef86ec8053 0x21cc01483650832 0x10a014c00d000e 0xd0c003800d1542) (w 0xeec402809e8087 0x1dbc4bd88d1077a 0xc0466581350062 0x1b642e9861d0086)) (q (w 0x124020810f0dde 0x72421982490686 0x18346cd8007001a 0x1c01c80291942) (w 0xec029801f001a 0xa5c65f86388053 0x3284329887307ce 0xe0c42c86fb1542))) (q (q (w 0x1c94092876d1bba 0x78c25c880b1012 0x22a41808acd0082 0x14c01d80291142) (w 0xd0c0068007003e 0x5cc0c085f2803f 0x13ec542860b0876 0x3400384730212)) (q (w 0x35c405683e08053 0x21ac003800d1816 0x37544a2835900f2 0x10201cc92f0602) (w 0xe42df80b70522 0x22ac180802912f2 0xd0c30e801f125e 0x7146238ac0803f))))) (q (q (q (q (w 0x3400f860519e2 0x2fa200fcdc3000e 0x4ec37d8bf103aa 0x37546e18c0b1ae2) (w 0xa600f8007001a 0x46404b8d7302c5 0xe637d845b19da 0x328432988730489)) (q (w 0x37cc37d82db1542 0x37546e1890b0276 0xee00f8007001a 0x1bec079800f0c05) (w 0xec014400f8d96 0x3c6b883e08053 0x7c003800d1816 0x37ca007c0291baa))) (q (q (w 0x346e1813b0072 0x3c6ea801f000e 0x370c14688aa8073 0x16fc01c89790972) (w 0xa44978301001e 0x3e00f80d30c3a 0x7e2db802514c9 0x3e003800d001e)) (q (w 0x242014c3c1073d 0x3c00680e1001e 0x1b40494039800e 0x103a01dcdd51142) (w 0x5b42d982e70cee 0x272402687850faa 0x249c01d88a100da 0x37ca01dc92f1baa)))) (q (q (q (w 0x179445d4043817a 0x42416084fb161a 0xe433084730c72 0x384003800d001e) (w 0xe6003800f001a 0x11c431c82c1093d 0x385451d40498072 0xe601c80070092)) (q (w 0x19dc1538c3d081d 0x16cc291851f094a 0x11e2b080470246 0x11c024cdc300d9) (w 0x1f3c52b878d0faa 0x24b42b084b90a86 0x249c49b892f127a 0x18746ea88c31262))) (q (q (w 0x14e00780070ba6 0x3452028c05112a5 0x1b645c8987182e 0x22cc4548899008d) (w 0x4cc1658086808f 0x11c455407997aa 0x35946b5836b00f2 0x1dc440387850b96)) (q (w 0x1df44fa8723148e 0x1b41e0839f0efe 0x174c30e8dd500a2 0x14c180800f000e) (w 0xc746e183430082 0x322c605826f0de2 0xe4003800f001a 0x22e41488986808f))))))) (q (q (q (q (q (q (w 0x12f4531821480db 0x202c1d5869500ea 0xd9c1b587c10fc2 0x23443e280310726) (w 0x1044c0897b1152 0x1e61e083010686 0x78c4598a630cfd 0x187403c809b0ac2)) (q (w 0xc041a180410ba6 0x25e2043c3c10b7e 0x1b404388ab0136 0xd0c020861d00a2) (w 0x370c043c5bf0602 0x1c0078dd5008e 0xd0c020846500a6 0x296c1cf40938072))) (q (q (w 0x228c42883c10a86 0x12e41808d1502be 0x20244288b88813f 0x18d42df81e3051a) (w 0x1cc25c809f04de 0x370c180861d1bc2 0x375423280530126 0x1040038039001e)) (q (w 0xea44f440938686 0x1f843ea874714fa 0x5743d284a50b66 0x18c04fc10f07a2) (w 0x187409185230a3e 0x24dc49888c30ba6 0x3c49e892f0ac2 0x2b34020892d0972)))) (q (q (q (w 0x14c0248343000e 0x1c56680411baa 0x1c9401440a78686 0x78c146880b1146) (w 0x1b40438de10972 0x9bc05383011b86 0x24c31986390b7e 0xd0c6ea8acd0082)) (q (w 0x198401c80070c3a 0x12e40d04029801e 0x24e45c8987021e 0x345c0d980810681) (w 0x370c11088a1018e 0x1e343a3840f079e 0xb443f0836706d6 0x158404784ad00d2))) (q (q (w 0x24bc49e892d107e 0x230c4988927126e 0x1eaa047c0071baa 0x22a446884670756) (w 0x29e4c0897b130e 0x2ae6ea83611155 0x29c21984b90bd5 0x127c18e8cd100fa)) (q (w 0x14460580471956 0x37545668041010e 0x34003861d0686 0x2ac047846d08fa) (w 0x3c01c8029032a 0x1e41d5826c808f 0x25ec4c3897911a2 0x1e61a180411302))))) (q (q (q (q (w 0x65467d8dc3008d 0x70a014c0291baa 0x3c0098d5d1542 0x340148acd0072) (w 0x21446c64013800e 0x1e5c117806d00b6 0x18746ea80510eb6 0x19ac01c800f0ba6)) (q (w 0x345668041116a 0xc041a180070052 0x6c467d8dc30026 0x3401480071baa) (w 0x3040b688828027 0x254c5af8301009a 0x249c4638947128a 0x424112800f1baa))) (q (q (w 0x72c003801308e6 0xe6007803a8053 0x43c0b68143112d 0x298a01dc8b9009a) (w 0xee01d83d30782 0x43c37c8393105d 0x26244ca88ab0782 0xa401c83010076)) (q (w 0x13ec02080450ab6 0x18f45668dc3044a 0x72c23986390212 0x3c003861d0686) (w 0x142014c01310e6 0x249c05b80411b86 0xa400783431baa 0x147c232809e8073)))) (q (q (q (w 0x12e409180530a46 0x370c56688a10082 0x24bc49e892d0ac2 0xd0c4618931126e) (w 0x3c00385d30c3a 0x148c170403b8052 0x1484087878f07a2 0x22e425c822f02be)) (q (w 0xc044d0898700da 0xc41b38078808f 0xd0c02083010136 0x12e404e404d8782) (w 0xf0402688a910a2 0x4c43985d3008e 0xe404383430082 0xa405b803b0c3a))) (q (q (w 0x11e6ea8007001e 0x11c4ca804d1155 0x3c00385d30c3a 0x2dc01d80390052) (w 0x1c00682a91b86 0x10c11240298026 0x11cc0e581091b86 0xa400980071baa)) (q (w 0x1f3c11880e68073 0x228c0688a931736 0x158425c890b05aa 0x25144a989431b86) (w 0x34c0078dd5124e 0x4c43980390052 0x10e6ea80488077 0x16fc2f38d9b03b5)))))) (q (q (q (q (q (w 0xf045cd8231013a 0xb5442884b901a2 0x34c6f0890b00e6 0x11e6e181d510e6) (w 0x43c1ac81e71735 0x242c16a88ab01a2 0x10c43980d31baa 0x11c4ca83c11b86)) (q (w 0x375401d80430602 0x4c007800d000e 0x2202009c0390052 0x1bac61386a7192a) (w 0x341b2836d10c2 0xcca014cdd5124e 0x29f40d7851102b2 0x6c03f87851392))) (q (q (w 0xcec29583ad0822 0x20fc43082d10226 0xa41ef874d184e 0x230c01285d3021e) (w 0x24f46ea89271262 0x6d449684b9001e 0x340098acd0082 0x24dc0318343000e)) (q (w 0x159c06f84748053 0x14841fb828d0aca 0x250c45180770972 0x18746ea894712a6) (w 0x2b34020800f0ba6 0xd0c0038013036a 0x6a442a40398602 0x22e4049858308ca)))) (q (q (q (w 0x23b44d089b9130e 0x10400786d90c3a 0x3400981b5159a 0xa401c8343000e) (w 0x15c0988868801f 0x3fc43c403b8136 0x22a442c84b9184e 0xe400780110076)) (q (w 0x4c0da8acd0082 0xa41808343000e 0x45c0098da51b86 0x3e009800d000e) (w 0xebc53881910861 0x2fbc32280270066 0x15ec048819d0f8e 0x34008c0eb0b86))) (q (q (w 0x54003800f0686 0x1e003800d001e 0x3600384d50fbd 0x2c0a007c0070811) (w 0x6a2009c0071baa 0x1054203402788ca 0xce6e18c428053 0x7401ccdc31565)) (q (w 0x76003800f1baa 0xef440287850169 0xc43b78a690776 0x213201dc3010e7e) (w 0x12e42c183b1004e 0x1b6437784150cb6 0x2b3402084db1566 0x3c0098dff003a))))) (q (q (q (q (w 0x198c46e89990686 0xec1b28097000e 0x174c331899911ba 0x2b3402086d90dde) (w 0x3c0098dff003a 0x9e0038ab30686 0xa432d81330afd 0x263c0a185ff17ca)) (q (w 0x15ec55984db004e 0x7456680410b92 0x3c0098dff0602 0x9e6e18343000e) (w 0x742e4857b1b99 0x9e0138007001e 0x2acc0ea80351a7d 0x1c00980271b86))) (q (q (w 0x85403a8262804f 0xeac05f87c10fc2 0x26644c687fb0726 0xdac1b380cf0cc6) (w 0xa618083c10062 0xc60e5804502f9 0x198c0148c2710dd 0x17fc32d81cb0062)) (q (w 0x10426d80570136 0x2acc3e38acd0372 0x3c2e985c90686 0x37fc180802709ce) (w 0x370c6ea80071606 0x263c6e18196804f 0x3694014c0090cc6 0x1c01380319baa)))) (q (q (q (w 0x37540058062804f 0x5c4197822c806b 0x9c0038343152e 0x27ec09e80408077) (w 0x37fa021c343159a 0x6dc2e24047800e 0x182c55140498076 0x2c128404d97ca)) (q (w 0x37540058b5e80a3 0x1466ea805080a7 0x30e438184930351 0x15e0688b4517ca) (w 0x1a202dc493093d 0x198c4268d010402 0xec2e286bd00ae 0x17a02bc027000e))) (q (q (w 0x1e142b9840f0cee 0x43c5ea89c905e6 0x52c1df8acd0082 0x198c2ff899911ba) (w 0x1714023834300ae 0x4c00e80070076 0xb202bc0070c2a 0x15c01c405f883a)) (q (w 0x16c61c4039800e 0x1142c58141104e 0x1dc402140578d7a 0x28240c7874305fe) (w 0x104023865b0266 0xe46e188b3159a 0x74003803b0b8a 0x2242021c343004e))))))))) (q (q (q (q (q (q (q (w 0x10c29f80570032 0x26b44cd88e1008e 0x25344c78acd0082 0xe46e188b31baa) (w 0x74003803b0b8a 0xab200cc343004e 0x27ec1c68bcd009a 0x646f9813b0dd2)) (q (w 0x9c35e8dd51b86 0x1c00e803b0b8a 0x2e5c26886148033 0x14c0458051000e) (w 0x3c6ea80070686 0xee6e188b88073 0x1c6ea80290071 0x16142668bc68073))) (q (q (w 0x139a016c02d0d7e 0x20a021c019000e 0x291c42689e90102 0x55c0ad802d1392) (w 0x9dc04687850f16 0x33c1e08dd51aca 0x10408789990032 0x3c0218663159a)) (q (w 0x9c02380390026 0x2f52016c343000e 0x20420d89c9072e 0x35ac51c83d30f0a) (w 0x18fc02f8ab7109a 0x147c016836506d6 0x33c1e08dd50a46 0x2b34020810f1332)))) (q (q (q (w 0x4c00780430cc6 0x1c01380470072 0x1bc6b2404d8686 0x18422f40518782) (w 0x2adc4268a3908de 0xf04028836500be 0xd9c01640579332 0x375402b8523009a)) (q (w 0x2b34020810f019e 0x4c00780430cc6 0x1c01380470072 0x298c70f402d8686) (w 0x37542d48a431392 0x198c1e080070686 0x21bc1b680508073 0x43c01c802d0632))) (q (q (w 0x198c56680410032 0x11c009800f0086 0x331a00cc343000e 0x9c33180191b86) (w 0x2b4c3f24019801e 0xb602281cb0282 0x4cc50485610141 0x2b34020802d0cb6)) (q (w 0x10c1e0800f0686 0x644d68013008e 0x34fc00c8251000e 0x1c6ea8029000e) (w 0x1c024801c801f 0xa00cc00f004e 0x17fc5d9874116da 0x102401284e7184e))))) (q (q (q (q (w 0x102401285408007 0x96003800f003a 0xc01282470119 0x1024566804109b6) (w 0x11c1a18dd51566 0x1c00c8013001e 0x1c0188dc3003a 0x1b8c22a82288007)) (q (w 0x54c4ee8139065a 0x4442ad857309e2 0xbbc1c38a6b0f12 0x21e41df889b03f2) (w 0x1f1c3e980bf020e 0x226462180030396 0x2b3402083dd115a 0x22dc02980070b92))) (q (q (w 0xd0c01a8dd50016 0x1fbc2ef80ae801f 0x310c00182bb18fa 0x1c566804107ba) (w 0x375400588b700a6 0x1c620800f0686 0x185c43c8dd50016 0x144c485800f1152)) (q (w 0x22ac6208acd0082 0xc6ea800b0686 0x3e6e18035000e 0x1c009c2271881) (w 0x370c6ea800b001e 0x33340e98be8801f 0x661a182bb19e2 0xfa410f831d0d71)))) (q (q (q (w 0x156c27885730956 0x1a9c52385b10b6a 0xefc44d8a6b0f16 0xf7441b801910f2) (w 0x22dc4568c410a26 0xd0c45088ab1886 0x375400586ef000e 0x370c007800300a6)) (q (w 0x3e0018dd5006e 0x3c6ea800b0025 0xa007cdc3000e 0x3102007c00f000a) (w 0x375400580139b86 0x3428c4019800e 0x1046a983b30396 0x31042cf89f51066))) (q (q (w 0x17046e1878501fa 0x3c69183431aca 0x2ba41808dd51b6e 0x2e4020400d800e) (w 0x29a46a9816706a6 0x35ac033878502be 0x7618083c10686 0x1dfc0ad807f025d)) (q (w 0x12a012c05500ba 0x743c285e115ae 0x268c42680251ad6 0xd94180899911ba) (w 0x27d44128aae803b 0xc0430f8627073e 0x1d40df850e804b 0x29dc3ea8921027e)))))) (q (q (q (q (q (w 0x400d8023100a 0x1d043a189c90e8e 0x1d543d8845f046e 0x14da000c7150e3a) (w 0x6e1e082710592 0x618083470001 0x254059807f1719 0x2a0422f40238216)) (q (w 0x1c54000802306a6 0x265c42580250036 0xf0400e866711b2 0xdac1b383650602) (w 0xc289800d0026 0x37546db8ae90032 0xa14003800f1a46 0x199c5874001800e))) (q (q (w 0x37540008009050a 0x156c3a94001800e 0x27d43c288250b6e 0x354c00980099066) (w 0x3c69180190312 0x2ba41808dd51b6e 0x36940018001000e 0x7445ce40018002)) (q (w 0x3c001834302a2 0x6400380010b8a 0x1d7403f88ea801b 0xe8c13a828b059a) (w 0x264419815f05f2 0x21340068d531486 0x348c1e0866b1332 0x37546db8ae9001e)))) (q (q (q (w 0x1c00c85130002 0xd144ea401b8006 0x1e1c3a088331aca 0x27b42b084610132) (w 0x6c333800d1aa6 0x2ba40078d230782 0x646ea80071b6e 0x383c47a82d2801b)) (q (w 0x233c677801b8b6e 0x346a00ecc6310de 0x199c43688cf0036 0x241ea82f7003a) (w 0x6246318d5302be 0x348c1e0800d050a 0x1c6db8ae9001e 0x400c80031baa))) (q (q (w 0xa12000c0070026 0x40e0812d0b7a 0x600180070a26 0x8c454c826b0bdd) (w 0x1e2453489dd15ee 0x2c0008d650f0a 0xcc00385c91baa 0xec6ea800b0686)) (q (w 0x14c6ea800b001e 0x37540018037006a 0x2c007803a8013 0x378c250400d9baa) (w 0x156c03d851d0866 0x16c4020848508aa 0x21e43718acd0b6a 0xc944ee8a471152))))) (q (q (q (q (w 0xf743c4878b05d6 0x22dc45688ab1aca 0x2c00083431886 0x341e080091baa) (w 0xdc6e18053006a 0x592004cdd50006 0x10cc0f68bf70bee 0x12842de8acd093e)) (q (w 0x3c00388a11aee 0x246ea800b0002 0x1c4051400d8006 0x11040aa804110f2) (w 0x29f452b8a8b0866 0x1e1c454825513ea 0x22e46b280850f0a 0x310c45b88a31162))) (q (q (w 0xc000800f0686 0x1c0048dd50016 0x22006cdc3001a 0x127a004c00d1b4a) (w 0x18145d08bf7005e 0x400485c9166e 0xd0c0038003001e 0x40018009002a)) (q (w 0x4339889e8003 0xe6e18dd50016 0x1e33980010b59 0x1e342c58d6b1249) (w 0xb4425b87e110fe 0x1f4068883d09da 0x42427d855b02e6 0x2666b891f08e6)))) (q (q (q (w 0xe3471b816b07dd 0x35c40c58cf4801b 0x2dfc006859310e6 0x10c436486eb0dce) (w 0x3e44f8195168a 0x35c45f28e370b25 0x164a009cc0b0af6 0x156c0f58d731542)) (q (w 0x37544878a5903e2 0x245425c889f121a 0x312c0008acd0082 0x3c061883d095a) (w 0x245c37280410972 0x245466b891f0cc6 0x243444f8009159a 0xc0038dd5121e))) (q (q (w 0x34010400f8002 0x80c2df87bc801b 0x147c2408013100a 0x394406187410a46) (w 0x34450c8693031a 0x1bbc006800f00fa 0x1b9448b89190db2 0x198c66b80410972)) (q (w 0x227c0048acd122a 0xc6ea890f121a 0x36000891f000e 0x158453180fb1ad5) (w 0x245400689250782 0x247c48b889f0012 0x46ea890f121a 0x266e18673000e))))))) (q (q (q (q (w 0x24008800119ad 0x3b43398003000e 0x7c00540038002 0xc0038dd5113e) (w 0x295c17640098002 0x24942eb856b0f9e 0x2c12d89150012 0x3754487889f028e)) (q (w 0xa540ec887f121a 0x40018007159a 0x19cc0008cd71b86 0x2302001c00101da) (w 0x3f41d985190996 0x1e015891500b2 0x12e42b080a50411 0xa5403289150dca))) (q (q (w 0x243449283c1000e 0x10c42e38bef121e 0xfc000800504be 0x1e0018dd50016) (w 0xb0449083d90c75 0xf042e3800700fa 0x227c0058005124a 0x3754487890d0006)) (q (w 0x2c2003c001122e 0x5c48a80a904b2 0x243c48b8007007a 0xfc0028925121a) (w 0xc6ea889f0016 0x15342d140078002 0x140cc804f0b26 0x16f410385b718c6)))) (q (q (q (w 0x227c0058513007e 0x1c0ec80031baa 0x1ac2c940098002 0x81c00485c7119e) (w 0x1c0ec8c630b7a 0x375444f800b0a26 0x1e6e180010006 0xc002c0050111)) (q (w 0x44868dd5121e 0x2c2d74007800e 0x46ea80070013 0x1c0008184800f) (w 0xc0028008800f 0x44868dd5121e 0x40768673000e 0x173e))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1873 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h59 h61 h95 h97 h103 h104 h108 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3829,(R u1 Z9 1),(R u1 Z9 1)⟩,Z821,(R u95 Z1600 95),Z2668⟩,⟨⟨Z305,Z3945,Z305,Z305⟩,Z1069,(R u34 Z1910 34),(R (R Z2908 u104 104) u119 119)⟩,⟨⟨Z518,(R Z4028 u23 23),Z518,Z518⟩,Z1248,(R u98 Z2163 98),Z3223⟩,⟨⟨Z665,Z4129,Z665,Z665⟩,Z1424,Z2359,Z3596⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1668 1) 34),(R u55 Z2703 55)⟩,⟨⟨Z356,Z3965,Z356,Z356⟩,(R u82 Z1108 82),(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z554,Z4047,Z554,Z554⟩,(R u18 Z1293 18),Z2226,Z3335⟩,⟨⟨Z719,Z4151,Z719,Z719⟩,(R (R Z1470 u31 31) u61 61),Z2379,Z3649⟩⟩,⟨⟨⟨Z187,Z3903,Z187,Z187⟩,Z962,(R u103 Z1789 103),Z2762⟩,⟨⟨(R u1 Z408 1),Z3984,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u95 Z1169 95),Z2086,Z2995⟩,⟨⟨(R Z614 u108 108),Z4068,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1337,Z2283,Z3462⟩,⟨Z777,Z1504,Z2511,Z3724⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3924,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1000 82),(R u98 Z1841 98),(R Z2805 u114 114)⟩,⟨⟨(R u65 Z450 65),Z4009,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1217,(R Z2115 u97 97),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z637,Z4097,Z637,Z637⟩,(R u95 Z1384 95),Z2332,Z3525⟩,⟨Z793,Z1541,(R u55 Z2607 55),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,Z827,(R Z1627 u31 31),Z2680⟩,⟨⟨Z332,Z3951,Z332,Z332⟩,Z1076,(R u34 Z1918 34),Z2912⟩,⟨⟨Z525,(R Z4032 u23 23),Z525,Z525⟩,Z1265,Z2185,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z685,Z4133,Z685,Z685⟩,Z1432,Z2364,Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z906 82),(R u34 (R Z1729 u2 2) 34),(R u55 Z2716 55)⟩,⟨⟨Z372,Z3971,Z372,Z372⟩,(R u82 Z1115 82),Z2028,Z2966⟩,⟨⟨Z559,Z4051,Z559,Z559⟩,(R u18 Z1305 18),Z2231,Z3384⟩,⟨⟨Z723,Z4156,Z723,Z723⟩,(R u95 Z1475 95),Z2446,Z3665⟩⟩,⟨⟨⟨Z194,Z3909,Z194,Z194⟩,Z970,(R Z1796 u97 97),Z2776⟩,⟨⟨(R u1 Z421 1),Z3988,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1196,Z2093,Z3003⟩,⟨⟨Z618,Z4073,Z618,Z618⟩,Z1355,(R (R Z2302 u47 47) u61 61),Z3488⟩,⟨Z781,Z1510,(R (R Z2539 u97 97) u114 114),Z3737⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3930,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1011 82),(R Z1875 u39 39),(R u55 (R (R Z2829 u23 23) u39 39) 55)⟩,⟨⟨Z472,Z4013,Z472,Z472⟩,Z1224,(R u34 Z2125 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z648,Z4115,Z648,Z648⟩,Z1398,Z2338,Z3559⟩,⟨Z797,Z1547,Z2630,Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3849,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 (R u1 Z838 1) 18),(R (R Z1631 u31 31) u64 64),Z2691⟩,⟨⟨(R u103 Z341 103),Z3957,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u18 Z1083 18),(R u98 Z1936 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z532,Z4036,Z532,Z532⟩,Z1277,(R (R Z2196 u47 47) u59 59),Z3319⟩,⟨⟨Z701,Z4138,Z701,Z701⟩,Z1438,Z2369,Z3632⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,Z917,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2745⟩,⟨⟨Z387,Z3976,Z387,Z387⟩,Z1126,Z2064,Z2972⟩,⟨⟨Z575,Z4057,Z575,Z575⟩,(R u82 Z1322 82),Z2236,Z3432⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4160,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,(R u95 Z1485 95),(R (R Z2458 u47 47) u64 64),Z3697⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3915,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z981 18),(R u34 Z1802 34),Z2787⟩,⟨⟨(R u65 Z434 65),Z3997,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1202,Z2100,(R Z3013 u114 114)⟩,⟨⟨Z625,Z4077,Z625,Z625⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3495⟩,⟨Z785,Z1516,(R u34 (R u18 Z2561 18) 34),Z3745⟩⟩,⟨⟨⟨Z262,Z3936,Z262,Z262⟩,Z1032,Z1886,(R u55 Z2863 55)⟩,⟨⟨Z488,(R Z4017 u23 23),Z488,Z488⟩,Z1228,(R u34 Z2134 34),Z3196⟩,⟨⟨Z653,Z4120,Z653,Z653⟩,Z1403,Z2343,Z3575⟩,⟨Z813,(R u127 (R u95 Z1588 95) 127),(R Z2643 u119 119),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3860,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R u65 Z864 65) 82),(R u95 Z1640 95),(R Z2697 u114 114)⟩,⟨⟨(R u103 Z346 103),Z3961,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u18 Z1094 18),(R u98 Z1950 98),Z2947⟩,⟨⟨Z545,Z4042,Z545,Z545⟩,Z1286,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3325⟩,⟨⟨Z714,Z4143,Z714,Z714⟩,Z1447,Z2375,Z3639⟩⟩,⟨⟨⟨Z139,Z3899,Z139,Z139⟩,Z950,(R u103 Z1777 103),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R Z403 u104 104),Z3980,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u95 Z1160 95),Z2076,Z2990⟩,⟨⟨Z605,Z4062,Z605,Z605⟩,(R u82 Z1329 82),Z2242,Z3452⟩,⟨⟨(R u95 Z758 95),Z4164,(R u95 Z758 95),(R u95 Z758 95)⟩,Z1500,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3718⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3919,(R u1 Z213 1),(R u1 Z213 1)⟩,Z995,(R u34 Z1813 34),Z2794⟩,⟨⟨(R u65 Z443 65),Z4005,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1212,Z2109,Z3071⟩,⟨⟨Z631,Z4085,Z631,Z631⟩,(R u95 Z1372 95),(R (R Z2328 u111 111) u125 125),Z3505⟩,⟨Z789,Z1536,(R u55 Z2600 55),Z3760⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3940,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1058,Z1898,(R Z2885 u64 64)⟩,⟨⟨Z504,(R Z4023 u23 23),Z504,Z504⟩,Z1236,(R u98 Z2151 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z658,Z4124,Z658,Z658⟩,Z1412,Z2354,Z3589⟩,⟨Z817,(R u127 (R u95 Z1595 95) 127),Z2652,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3833,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z822,Z1606,Z2670⟩,⟨⟨(R (R Z323 u23 23) u39 39),Z3946,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,Z1070,(R u34 Z1911 34),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z519,(R Z4029 u23 23),Z519,Z519⟩,Z1251,(R Z2166 u108 108),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z666,Z4130,Z666,Z666⟩,Z1427,Z2361,Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z901 82),(R u34 (R u1 Z1669 1) 34),(R u55 Z2704 55)⟩,⟨⟨Z360,Z3966,Z360,Z360⟩,(R u82 Z1109 82),(R (R (R u103 Z2010 103) u111 111) u119 119),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z556,Z4048,Z556,Z556⟩,(R u18 Z1297 18),Z2228,Z3337⟩,⟨⟨Z720,Z4153,Z720,Z720⟩,(R (R Z1471 u31 31) u61 61),Z2380,Z3651⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3904,(R Z188 u66 66),(R Z188 u66 66)⟩,Z963,(R u103 Z1790 103),Z2767⟩,⟨⟨(R u1 Z411 1),Z3985,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u95 Z1172 95),Z2088,Z2997⟩,⟨⟨(R Z615 u108 108),Z4069,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1341,(R (R Z2297 u47 47) u61 61),Z3463⟩,⟨Z778,Z1507,Z2525,Z3730⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3925,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1007 82),(R (R Z1850 u104 104) u108 108),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R u65 Z452 65),Z4010,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1218,Z2117,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z638,Z4099,Z638,Z638⟩,(R Z1391 u123 123),Z2333,Z3546⟩,⟨Z794,Z1542,(R u55 Z2613 55),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3841,(R u65 Z28 65),(R u65 Z28 65)⟩,Z828,(R (R Z1628 u31 31) u64 64),Z2681⟩,⟨⟨(R u103 Z333 103),Z3952,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u18 Z1077 18),(R u34 Z1922 34),Z2921⟩,⟨⟨Z529,(R Z4033 u23 23),Z529,Z529⟩,Z1268,(R (R Z2191 u47 47) u59 59),(R Z3229 u128 128)⟩,⟨⟨Z693,Z4135,Z693,Z693⟩,Z1433,Z2365,Z3618⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z907 82),(R u98 Z1735 98),Z2732⟩,⟨⟨Z380,Z3972,Z380,Z380⟩,(R u82 Z1119 82),Z2029,Z2968⟩,⟨⟨Z564,Z4054,Z564,Z564⟩,(R u18 Z1306 18),Z2232,Z3385⟩,⟨⟨Z724,Z4157,Z724,Z724⟩,(R u95 Z1476 95),Z2448,Z3670⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3912,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z971 18),Z1799,Z2781⟩,⟨⟨(R u1 Z423 1),Z3991,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1197,Z2094,Z3004⟩,⟨⟨Z621,Z4074,Z621,Z621⟩,(R Z1362 u31 31),Z2307,Z3489⟩,⟨Z782,Z1513,(R u34 (R u18 Z2551 18) 34),Z3738⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3931,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1012 82),(R u103 Z1880 103),Z2859⟩,⟨⟨(R Z483 u2 2),Z4014,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1225,(R u34 Z2128 34),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z650,Z4116,Z650,Z650⟩,Z1399,Z2339,Z3560⟩,⟨Z807,Z1548,Z2636,Z3774⟩⟩⟩,⟨⟨⟨⟨Z88,Z3854,Z88,Z88⟩,(R u18 (R u1 Z840 1) 18),(R u95 Z1634 95),Z2692⟩,⟨⟨(R u103 Z342 103),Z3958,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u18 Z1087 18),(R u98 Z1937 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z539,Z4039,Z539,Z539⟩,Z1280,Z2211,Z3321⟩,⟨⟨Z702,Z4139,Z702,Z702⟩,Z1439,Z2370,Z3633⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3895,(R u65 Z128 65),(R u65 Z128 65)⟩,Z926,Z1746,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z393,Z3977,Z393,Z393⟩,Z1156,Z2065,Z2977⟩,⟨⟨Z587,Z4059,Z587,Z587⟩,(R u82 Z1323 82),Z2239,Z3434⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4161,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,(R u95 Z1487 95),(R (R Z2459 u47 47) u64 64),Z3704⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3916,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z982 18),(R u34 Z1810 34),Z2788⟩,⟨⟨(R u65 Z437 65),Z3998,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1205 u23 23),Z2102,(R Z3015 u114 114)⟩,⟨⟨Z626,Z4078,Z626,Z626⟩,(R (R Z1367 u31 31) u59 59),(R Z2324 u111 111),Z3496⟩,⟨Z786,Z1530,Z2594,Z3756⟩⟩,⟨⟨⟨Z275,Z3937,Z275,Z275⟩,Z1043,(R u103 Z1892 103),(R u55 Z2865 55)⟩,⟨⟨Z489,(R Z4018 u23 23),Z489,Z489⟩,Z1229,(R u34 Z2135 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z654,Z4121,Z654,Z654⟩,Z1404,Z2344,Z3578⟩,⟨Z814,(R u127 (R u95 Z1589 95) 127),(R (R Z2645 u119 119) u123 123),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3861,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R u65 Z866 65) 82),(R Z1658 u128 128),(R Z2699 u114 114)⟩,⟨⟨Z347,Z3962,Z347,Z347⟩,(R u18 Z1095 18),(R u103 Z1997 103),Z2948⟩,⟨⟨Z547,Z4044,Z547,Z547⟩,Z1287,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3327⟩,⟨⟨Z715,Z4145,Z715,Z715⟩,Z1452,Z2376,Z3641⟩⟩,⟨⟨⟨Z172,(R Z3900 u23 23),Z172,Z172⟩,Z952,(R u103 Z1778 103),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R Z404 u104 104),(R Z3981 u23 23),(R Z404 u104 104),(R Z404 u104 104)⟩,Z1161,Z2077,Z2991⟩,⟨⟨Z608,Z4063,Z608,Z608⟩,(R u82 Z1331 82),Z2243,Z3456⟩,⟨⟨(R u95 Z764 95),Z4165,(R u95 Z764 95),(R u95 Z764 95)⟩,Z1501,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3719⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3921,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z997 82),(R u34 Z1815 34),Z2795⟩,⟨⟨(R u65 Z446 65),Z4006,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1214,(R Z2111 u97 97),Z3087⟩,⟨⟨Z632,Z4091,Z632,Z632⟩,(R u95 Z1378 95),Z2329,Z3510⟩,⟨Z790,Z1538,(R u55 Z2601 55),Z3761⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3942,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1059,(R Z1903 u97 97),Z2898⟩,⟨⟨(R Z510 u66 66),(R Z4024 u23 23),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1239,(R u98 Z2152 98),Z3220⟩,⟨⟨Z659,Z4125,Z659,Z659⟩,Z1413,Z2356,Z3591⟩,⟨Z818,(R u127 (R u95 Z1597 95) 127),Z2655,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3835,(R u65 Z24 65),(R u65 Z24 65)⟩,Z823,Z1617,Z2678⟩,⟨⟨Z328,Z3947,Z328,Z328⟩,Z1072,(R u34 Z1916 34),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z522,(R Z4030 u23 23),Z522,Z522⟩,Z1259,Z2170,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z670,Z4131,Z670,Z670⟩,Z1429,Z2362,Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z902 82),(R u34 Z1719 34),Z2710⟩,⟨⟨Z363,Z3967,Z363,Z363⟩,(R u82 Z1113 82),Z2025,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z557,Z4049,Z557,Z557⟩,(R u18 Z1302 18),Z2229,Z3339⟩,⟨⟨Z721,Z4154,Z721,Z721⟩,(R (R Z1473 u31 31) u61 61),Z2381,Z3661⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3907,(R Z190 u66 66),(R Z190 u66 66)⟩,Z964,(R u103 Z1791 103),Z2768⟩,⟨⟨(R u1 Z414 1),Z3986,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1178 u119 119),Z2089,Z2998⟩,⟨⟨(R Z616 u108 108),Z4070,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1344,(R (R Z2299 u47 47) u61 61),Z3465⟩,⟨Z779,Z1508,(R (R Z2537 u97 97) u114 114),Z3733⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3926,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1008 82),Z1852,(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z455,Z4011,Z455,Z455⟩,Z1222,(R u34 Z2119 34),Z3112⟩,⟨⟨Z645,Z4101,Z645,Z645⟩,Z1394,Z2335,Z3547⟩,⟨Z795,Z1545,Z2623,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3847,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R u1 Z833 1) 18),(R (R Z1629 u31 31) u64 64),Z2682⟩,⟨⟨(R u103 Z335 103),Z3955,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u18 Z1081 18),(R u34 Z1924 34),Z2922⟩,⟨⟨Z530,Z4034,Z530,Z530⟩,Z1271,(R (R Z2193 u47 47) u59 59),Z3317⟩,⟨⟨Z694,Z4136,Z694,Z694⟩,Z1436,Z2367,Z3619⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z910 82),(R u98 Z1736 98),Z2733⟩,⟨⟨Z382,Z3973,Z382,Z382⟩,(R u82 Z1120 82),Z2031,Z2969⟩,⟨⟨Z565,Z4055,Z565,Z565⟩,(R u82 Z1316 82),Z2233,Z3412⟩,⟨⟨Z725,Z4158,Z725,Z725⟩,Z1478,Z2453,Z3671⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3913,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z972 18),(R u34 Z1800 34),Z2782⟩,⟨⟨(R u1 Z424 1),Z3995,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1199,Z2096,Z3007⟩,⟨⟨Z622,Z4075,Z622,Z622⟩,(R (R Z1363 u31 31) u59 59),Z2309,Z3491⟩,⟨Z783,Z1514,(R u34 (R u18 Z2557 18) 34),Z3739⟩⟩,⟨⟨⟨Z244,Z3934,Z244,Z244⟩,Z1021,(R u103 Z1881 103),(R u55 Z2860 55)⟩,⟨⟨(R Z484 u2 2),Z4015,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1226,(R u34 Z2131 34),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z651,Z4118,Z651,Z651⟩,Z1400,Z2341,Z3572⟩,⟨Z810,(R u127 (R u95 Z1583 95) 127),(R (R Z2641 u119 119) u123 123),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3858,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 (R u65 Z859 65) 82),(R u95 Z1637 95),Z2693⟩,⟨⟨(R u103 Z344 103),Z3959,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u18 Z1088 18),(R u98 Z1938 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z542,Z4040,Z542,Z542⟩,Z1282,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3323⟩,⟨⟨Z703,Z4140,Z703,Z703⟩,Z1440,Z2371,Z3635⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3896,(R u65 Z129 65),(R u65 Z129 65)⟩,Z937,Z1766,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z400,Z3978,Z400,Z400⟩,(R u95 Z1157 95),Z2067,Z2978⟩,⟨⟨Z588,Z4060,Z588,Z588⟩,(R u82 Z1325 82),Z2240,Z3437⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4162,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1490,(R (R Z2460 u47 47) u64 64),Z3706⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3917,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z983 18),(R u34 Z1811 34),Z2789⟩,⟨⟨(R u65 Z440 65),Z3999,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1210,Z2103,(R Z3016 u114 114)⟩,⟨⟨Z628,Z4081,Z628,Z628⟩,(R u95 Z1368 95),(R (R Z2325 u111 111) u125 125),Z3498⟩,⟨Z787,Z1533,(R u55 Z2595 55),Z3758⟩⟩,⟨⟨⟨Z287,Z3938,Z287,Z287⟩,(R Z1046 u23 23),(R u103 Z1893 103),(R u55 Z2866 55)⟩,⟨⟨Z497,(R Z4019 u23 23),Z497,Z497⟩,Z1234,(R u34 Z2137 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z656,Z4122,Z656,Z656⟩,Z1406,Z2345,Z3579⟩,⟨Z815,(R u127 (R u95 Z1592 95) 127),(R (R Z2646 u119 119) u123 123),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3863,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z890 18),(R u34 (R u1 Z1663 1) 34),Z2700⟩,⟨⟨Z353,(R Z3963 u23 23),Z353,Z353⟩,(R u82 Z1103 82),(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z2958⟩,⟨⟨Z548,Z4045,Z548,Z548⟩,Z1288,(R (R Z2222 u111 111) u123 123),Z3328⟩,⟨⟨Z716,Z4147,Z716,Z716⟩,Z1453,Z2377,Z3642⟩⟩,⟨⟨⟨Z184,Z3901,Z184,Z184⟩,Z953,(R u103 Z1779 103),Z2753⟩,⟨⟨(R Z405 u104 104),(R Z3982 u23 23),(R Z405 u104 104),(R Z405 u104 104)⟩,(R u95 Z1163 95),Z2080,Z2992⟩,⟨⟨Z612,Z4064,Z612,Z612⟩,(R u82 Z1332 82),Z2247,Z3458⟩,⟨⟨(R u95 Z767 95),Z4166,(R u95 Z767 95),(R u95 Z767 95)⟩,Z1502,(R (R (R (R Z2486 u104 104) u108 108) u111 111) u128 128),Z3721⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3922 u23 23),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z998 82),(R u98 Z1828 98),(R Z2802 u114 114)⟩,⟨⟨(R u65 Z447 65),Z4007,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1215,(R Z2112 u97 97),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z633,Z4093,Z633,Z633⟩,(R u95 Z1379 95),Z2330,Z3521⟩,⟨Z791,Z1539,Z2604,Z3762⟩⟩,⟨⟨⟨Z300,(R Z3943 u23 23),Z300,Z300⟩,Z1064,Z1905,(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z512,(R Z4025 u23 23),Z512,Z512⟩,Z1242,(R u98 Z2160 98),Z3221⟩,⟨⟨Z663,Z4127,Z663,Z663⟩,Z1420,Z2357,Z3593⟩,⟨Z819,(R u127 (R u95 Z1598 95) 127),Z2656,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,Z824,Z1620,Z2679⟩,⟨⟨(R u103 Z330 103),Z3950,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1074,(R u34 Z1917 34),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z524,(R Z4031 u23 23),Z524,Z524⟩,Z1260,Z2174,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z671,Z4132,Z671,Z671⟩,Z1430,Z2363,Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z903 82),(R u34 Z1720 34),(R u55 Z2713 55)⟩,⟨⟨Z366,Z3970,Z366,Z366⟩,(R u82 Z1114 82),Z2026,Z2965⟩,⟨⟨Z558,Z4050,Z558,Z558⟩,(R u18 Z1303 18),Z2230,Z3341⟩,⟨⟨Z722,Z4155,Z722,Z722⟩,(R u95 Z1474 95),Z2435,Z3663⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3908,(R Z191 u66 66),(R Z191 u66 66)⟩,Z967,Z1792,Z2773⟩,⟨⟨(R u1 Z417 1),Z3987,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1182,Z2091,Z3001⟩,⟨⟨(R Z617 u108 108),Z4071,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1349,(R (R Z2300 u47 47) u61 61),Z3467⟩,⟨Z780,Z1509,(R (R Z2538 u97 97) u114 114),Z3735⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3929,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1009 82),(R Z1873 u39 39),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z460,Z4012,Z460,Z460⟩,Z1223,(R u34 Z2122 34),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z646,Z4114,Z646,Z646⟩,Z1395,Z2337,Z3553⟩,⟨Z796,Z1546,Z2624,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3848,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R u1 Z836 1) 18),(R (R Z1630 u31 31) u64 64),Z2690⟩,⟨⟨(R u103 Z336 103),Z3956,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u18 Z1082 18),Z1929,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z531,Z4035,Z531,Z531⟩,Z1274,(R (R Z2195 u47 47) u59 59),Z3318⟩,⟨⟨Z695,Z4137,Z695,Z695⟩,Z1437,Z2368,Z3620⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1739 98),Z2736⟩,⟨⟨Z384,Z3975,Z384,Z384⟩,(R u82 Z1121 82),(R Z2034 u39 39),Z2971⟩,⟨⟨Z571,Z4056,Z571,Z571⟩,(R u82 Z1319 82),Z2235,Z3417⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4159,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,(R u95 Z1484 95),(R (R Z2456 u47 47) u64 64),Z3690⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3914,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z974 18),(R u34 Z1801 34),Z2783⟩,⟨⟨(R u1 Z426 1),Z3996,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1200,Z2097,Z3010⟩,⟨⟨Z624,Z4076,Z624,Z624⟩,(R (R Z1364 u31 31) u59 59),Z2320,Z3493⟩,⟨Z784,Z1515,(R u34 (R u18 Z2560 18) 34),Z3741⟩⟩,⟨⟨⟨Z247,Z3935,Z247,Z247⟩,Z1023,(R u103 Z1882 103),(R u55 Z2862 55)⟩,⟨⟨Z486,Z4016,Z486,Z486⟩,Z1227,(R u34 Z2132 34),Z3177⟩,⟨⟨Z652,Z4119,Z652,Z652⟩,Z1401,Z2342,Z3574⟩,⟨Z812,(R u127 (R u95 Z1586 95) 127),(R (R Z2642 u119 119) u123 123),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3859,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R u65 Z862 65) 82),(R u95 Z1638 95),(R Z2696 u114 114)⟩,⟨⟨(R u103 Z345 103),Z3960,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u18 Z1089 18),(R u98 Z1948 98),Z2946⟩,⟨⟨Z543,Z4041,Z543,Z543⟩,Z1283,(R (R Z2218 u108 108) u111 111),Z3324⟩,⟨⟨Z713,Z4141,Z713,Z713⟩,Z1441,Z2374,Z3637⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3897,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z940 u23 23),(R Z1769 u39 39),(R Z2749 u119 119)⟩,⟨⟨(R Z401 u104 104),Z3979,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1158,Z2070,Z2989⟩,⟨⟨Z590,Z4061,Z590,Z590⟩,(R u82 Z1328 82),Z2241,Z3439⟩,⟨⟨(R u95 Z756 95),Z4163,(R u95 Z756 95),(R u95 Z756 95)⟩,(R Z1498 u125 125),(R (R (R (R Z2482 u104 104) u108 108) u111 111) u128 128),Z3716⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3918,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z985 18),(R u34 Z1812 34),Z2793⟩,⟨⟨(R u65 Z441 65),Z4000,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1211,Z2106,(R Z3017 u114 114)⟩,⟨⟨Z630,Z4083,Z630,Z630⟩,Z1370,(R (R Z2326 u111 111) u125 125),Z3500⟩,⟨Z788,Z1535,Z2598,Z3759⟩⟩,⟨⟨⟨Z288,Z3939,Z288,Z288⟩,Z1053,(R u103 Z1894 103),(R u55 Z2869 55)⟩,⟨⟨Z498,(R Z4020 u23 23),Z498,Z498⟩,Z1235,(R u98 Z2148 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z657,Z4123,Z657,Z657⟩,Z1407,Z2351,Z3582⟩,⟨Z816,(R u127 (R u95 Z1594 95) 127),Z2647,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3864,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z894 18),(R u34 (R u1 Z1666 1) 34),(R u55 Z2701 55)⟩,⟨⟨Z354,Z3964,Z354,Z354⟩,(R u82 Z1107 82),(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z551,Z4046,Z551,Z551⟩,(R u18 Z1290 18),Z2224,Z3333⟩,⟨⟨Z718,Z4149,Z718,Z718⟩,(R (R Z1469 u31 31) u61 61),Z2378,Z3644⟩⟩,⟨⟨⟨Z185,Z3902,Z185,Z185⟩,Z961,Z1780,Z2755⟩,⟨⟨Z406,Z3983,Z406,Z406⟩,(R u95 Z1166 95),Z2083,Z2994⟩,⟨⟨(R Z613 u108 108),Z4065,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u82 Z1334 82),Z2276,Z3460⟩,⟨⟨(R Z772 u111 111),Z4167,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1503,Z2488,Z3722⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3923,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z999 82),(R u98 Z1829 98),(R Z2804 u114 114)⟩,⟨⟨(R u65 Z449 65),Z4008,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1216,(R Z2114 u97 97),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z634,Z4095,Z634,Z634⟩,Z1381,Z2331,Z3524⟩,⟨Z792,Z1540,(R u55 Z2606 55),Z3763⟩⟩,⟨⟨⟨Z302,Z3944,Z302,Z302⟩,Z1065,(R u34 Z1906 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z513,(R Z4026 u23 23),Z513,Z513⟩,Z1247,(R u98 Z2161 98),Z3222⟩,⟨⟨Z664,Z4128,Z664,Z664⟩,Z1423,Z2358,Z3595⟩,⟨Z820,(R u127 (R u95 Z1599 95) 127),Z2664,Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
