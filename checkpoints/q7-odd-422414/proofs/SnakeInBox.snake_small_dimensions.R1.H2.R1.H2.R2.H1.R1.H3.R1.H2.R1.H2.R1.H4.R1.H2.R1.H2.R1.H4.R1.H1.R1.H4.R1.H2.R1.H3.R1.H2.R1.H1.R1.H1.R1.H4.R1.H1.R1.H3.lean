import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2546779 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 868387) (lf 548871) (lf 548871)) (lf 2751782921) (lf 8781587041621250719886) (lf 7852679219)) (node (node (lf 43433863667727) (lf 131955220676686) (lf 43433863667727) (lf 43433863667727)) (lf 132503030849705) (lf 1540279456911474710) (lf 3482023)) (node (lf 118209782145171) (lf 106115288719541) (lf 16980353181) (lf 3162451)) (node (lf 18143888220177) (lf 113812943986823) (lf 1071983720075411622) (lf 136349106503696))) (node (node (node (lf 2617434119) (lf 11677769774) (lf 2617434119) (lf 2617434119)) (lf 58827026554891) (lf 123709085573321) (lf 136905641320629)) (node (node (lf 113811198828687) (lf 131956428636256) (lf 113811198828687) (lf 113811198828687)) (lf 133602945179827) (lf 66526963769431) (lf 3359007)) (node (lf 17044376608779) (lf 11946770586) (lf 14966972575) (lf 3539297)) (node (lf 106113677893777) (lf 7047094345) (lf 132506789159081) (lf 16241279000))) (node (node (node (lf 109960827576454) (lf 12214681654) (lf 109960827576454) (lf 109960827576454)) (lf 26941189316623) (lf 1728595) (lf 136905641107641)) (node (node (lf 1204243) (lf 15435907174) (lf 1204243) (lf 1204243)) (lf 1515701) (lf 1117015867454570708) (lf 3506479)) (node (lf 51129237069845) (lf 16979959965) (lf 1013431976714764448) (lf 3506545)) (node (lf 10773348927599370633250) (lf 12175328511995280900106) (lf 110016824868412175078228012) (lf 136349911810076))) (node (node (node (lf 7453250302387237781643) (lf 138551351017536) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 35737416622125) (lf 7852433491) (lf 16980549869)) (node (lf 46731190542357) (lf 101167352037526) (lf 122059885199514) (lf 3522881)) (node (lf 8191075032088930599054) (lf 696397) (lf 57731273252903) (lf 9663873040)) (node (lf 88859811120682653817520134) (lf 14027432077) (lf 1657386792527921200) (lf 133051511095326)))) (node (node (node (node (lf 1335431) (lf 16241279011) (lf 1335431) (lf 1335431)) (lf 7046766601) (lf 1712209) (lf 134706483716275)) (node (node (lf 87420906365063) (lf 123159664394326) (lf 87420906365063) (lf 87420906365063)) (lf 106114751766673) (lf 122610110881943) (lf 3227913)) (node (lf 118209782145159) (lf 136901614297257) (lf 123709890863261) (lf 3424599)) (node (lf 53328528777233) (lf 127008023109831) (lf 66527500754985) (lf 1335320))) (node (node (node (lf 10134610055) (lf 131953073193006) (lf 10134610055) (lf 10134610055)) (lf 783720904639398026) (lf 123709085573265) (lf 139104933028021)) (node (node (lf 7600842271574581174406) (lf 15435874405) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 133602945163411) (lf 53332287332377) (lf 3522847)) (node (lf 10671595675) (lf 2072769) (lf 1585320401323098144) (lf 3424615)) (node (lf 864779649745649808) (lf 7047028745) (lf 9150634525732254580904) (lf 10940022812))) (node (node (node (lf 1812062219) (lf 138550679928886) (lf 1812062219) (lf 1812062219)) (lf 1360112928808026126) (lf 14430150867) (lf 136905573990584)) (node (node (lf 5570224147) (lf 138553901154406) (lf 5570224147) (lf 5570224147)) (lf 1499191) (lf 14967087315) (lf 3326259)) (node (lf 14832345229) (lf 175926222979104) (lf 106994141370980030466244642) (lf 3342709)) (node (lf 1417385) (lf 13893197963) (lf 1135037413527748780) (lf 95668115193886))) (node (node (node (lf 918828891648401546) (lf 15435874371) (lf 918828891648401546) (lf 918828891648401546)) (lf 62126769446959) (lf 6241820693) (lf 1958111)) (node (lf 17044108140563) (lf 31339772813337) (lf 68725987057741) (lf 3227973)) (node (lf 999886538786652302) (lf 1876169) (lf 1612345298024710182) (lf 95667175669776)) (node (lf 100616656707719) (lf 1695823) (lf 132507192107185) (lf 11678277678)))) (node (node (node (node (lf 89070240874630) (lf 16912449571) (lf 89070240874630) (lf 89070240874630)) (lf 12416589993) (lf 53331750412305) (lf 134156727894194)) (node (node (lf 113810124972175) (lf 14362165334) (lf 113810124972175) (lf 113810124972175)) (lf 132504104607913) (lf 8191327264458147414166) (lf 3457297)) (node (lf 963870385950048390) (lf 1116998273120780468) (lf 15101321431) (lf 3244381)) (node (lf 53330676293657) (lf 1035945575865450695) (lf 108807751456828358694338600) (lf 548888))) (node (node (node (lf 13355901063) (lf 105565330604086) (lf 13355901063) (lf 13355901063)) (lf 11879686315) (lf 132505178579089) (lf 2039929)) (node (node (lf 114908697059469) (lf 16107044965) (lf 114908697059469) (lf 114908697059469)) (lf 3825639475) (lf 123709622509781) (lf 3309861)) (node (lf 10671579283) (lf 2072749) (lf 123710025212121) (lf 3211625)) (node (lf 352291) (lf 13490512009) (lf 7315742763) (lf 10469531676))) (node (node (node (lf 11476770955) (lf 123158187999296) (lf 11476770955) (lf 11476770955)) (lf 96218744414351) (lf 16309215443) (lf 1024115)) (node (node (lf 10134659219) (lf 16912449642) (lf 10134659219) (lf 10134659219)) (lf 1396146124410372118) (lf 14967005339) (lf 3506487)) (node (lf 10551681742394114621454) (lf 12953526433) (lf 860261) (lf 3449251)) (node (lf 1876141) (lf 6241787981) (lf 16040911055) (lf 113260301500446))) (node (node (node (lf 17043571204103) (lf 16643981379) (lf 17043571204103) (lf 17043571204103)) (lf 35737416572945) (lf 16443416787) (lf 3195139)) (node (lf 47832447000599) (lf 66524816023607) (lf 15101305045) (lf 3162439)) (node (lf 35736342749213) (lf 1630279) (lf 131407277777095) (lf 113259361976336)) (node (lf 127005875364007) (lf 1504246261309030414) (lf 1085498367919587536) (lf 12886237248)))) (node (node (node (node (lf 2617319431) (lf 11677491246) (lf 2617319431) (lf 2617319431)) (lf 15637749897) (lf 62128917192721) (lf 2007157)) (node (node (lf 113811198697611) (lf 138552827412566) (lf 113811198697611) (lf 113811198697611)) (lf 1466419) (lf 1777753) (lf 3490073)) (node (lf 84628054252200188107210772) (lf 1466539) (lf 1827023) (lf 3440993)) (node (lf 123705863954589) (lf 1646665) (lf 136904835915977) (lf 1875992))) (node (node (node (lf 9740205152083657170950) (lf 123157516910646) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15906250925) (lf 132506252353681) (lf 1693419988130136120)) (node (node (lf 7674638247921714299016) (lf 16643981413) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852171285) (lf 136903762043081) (lf 3326247)) (node (lf 1302683) (lf 12953428125) (lf 123709890961569) (lf 3285391)) (node (lf 1400995) (lf 14564270217) (lf 1941613) (lf 15369207836))) (node (node (node (lf 13624270987) (lf 12885770304) (lf 13624270987) (lf 13624270987)) (lf 1071953480082866318) (lf 1089988771796639890) (lf 8389566557)) (node (node (lf 12013756563) (lf 136355683172466) (lf 12013756563) (lf 12013756563)) (lf 100617327796375) (lf 999920077649821850) (lf 3375425)) (node (lf 88521357615255) (lf 680003) (lf 1908965) (lf 3219847)) (node (lf 30239724216359) (lf 15906480331) (lf 1974385) (lf 15369224222))) (node (node (node (lf 25840603750411) (lf 13825253454) (lf 25840603750411) (lf 25840603750411)) (lf 97318524526737) (lf 14564368533) (lf 3293443)) (node (lf 47830836371463) (lf 35737953542169) (lf 16980353237) (lf 3440975)) (node (lf 53328528793625) (lf 98531217785703672605851654) (lf 1071984270166999206) (lf 126453501706256)) (node (lf 8486322024707362447522) (lf 122609439662223) (lf 1085498367650955440) (lf 14362632278))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1335402) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825606697) (lf 8781650092566125297806) (lf 7718330451)) (node (node (lf 87420906365067) (lf 133054732320846) (lf 87420906365067) (lf 87420906365067)) (lf 106114751783057) (lf 1540279456911376406) (lf 3514795)) (node (lf 100615985488007) (lf 136901614297269) (lf 139103322218709) (lf 3277139)) (node (lf 35736342732825) (lf 127008023060679) (lf 1908841) (lf 138548129792016))) (node (node (node (lf 4764917767) (lf 15369355310) (lf 4764917767) (lf 4764917767)) (lf 11745468587) (lf 132505178595529) (lf 139104664576213)) (node (node (lf 6420178585566483398790) (lf 133055940280416) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 16308936883) (lf 53332287348761) (lf 3440927)) (node (lf 1270030489893355530) (lf 1581237) (lf 1843297) (lf 3309923)) (node (lf 123705863938193) (lf 5436416009) (lf 136904835670185) (lf 16643981336))) (node (node (node (lf 109962438246537) (lf 131953610063926) (lf 109962438246537) (lf 109962438246537)) (lf 1360113478899417126) (lf 63227757764691) (lf 136904835801273)) (node (node (lf 1812111379) (lf 131956831289446) (lf 1812111379) (lf 1812111379)) (lf 16443187381) (lf 1117012018962530504) (lf 3522863)) (node (lf 51129237069837) (lf 1135012671294636188) (lf 1013431976714698912) (lf 3539313)) (node (lf 1384611) (lf 13893214411) (lf 139104396091597) (lf 138548935098396))) (node (node (node (lf 42333143965709) (lf 13825065027) (lf 42333143965709) (lf 42333143965709)) (lf 62125695688749) (lf 6241853525) (lf 16980549853)) (node (lf 116560313360530) (lf 100617260679318) (lf 1810525) (lf 3547567)) (node (lf 999887088878043286) (lf 11953940565911115726914) (lf 1612345848116297798) (lf 85771570872336)) (node (lf 100617059377319) (lf 15906611405) (lf 1657386792527724592) (lf 136350046027806)))) (node (node (node (node (lf 1204363) (lf 16241680498) (lf 1204363) (lf 1204363)) (lf 11879653543) (lf 53331750412365) (lf 134706483585203)) (node (node (lf 96216999387271) (lf 14362124374) (lf 96216999387271) (lf 96216999387271)) (lf 132504104607917) (lf 119311441649815) (lf 3326217)) (node (lf 819742003734659206) (lf 136902151184565) (lf 139103322218653) (lf 3473751)) (node (lf 53330676293661) (lf 118211393151111) (lf 66528037642313) (lf 11677319192))) (node (node (node (lf 11208351879) (lf 133052584837166) (lf 11208351879) (lf 11208351879)) (lf 3288703019) (lf 132505178595473) (lf 9150688575524852891828)) (node (node (lf 44533509398543) (lf 15436914790) (lf 44533509398543) (lf 44533509398543)) (lf 16308920467) (lf 66526963769417) (lf 3178789)) (node (lf 10671595675) (lf 1482909) (lf 1585320401323032608) (lf 3457383)) (node (lf 1008911880453079196) (lf 14027399367) (lf 9150666052578913616040) (lf 95667980976156))) (node (node (node (lf 5033287691) (lf 12885450816) (lf 5033287691) (lf 5033287691)) (lf 97318524510375) (lf 133605092925651) (lf 1121530463204868280)) (node (node (lf 3422773267) (lf 16107044970) (lf 3422773267) (lf 3422773267)) (lf 1396146674501828646) (lf 14832787659) (lf 3359031)) (node (lf 8117288054694580748428) (lf 175926222913568) (lf 126459139874978) (lf 3252619)) (node (lf 1482921) (lf 113263389532298) (lf 16175194343) (lf 100066161770526))) (node (node (node (lf 918828892453707914) (lf 868419) (lf 918828892453707914) (lf 918828892453707914)) (lf 62125695688721) (lf 7852433429) (lf 1949918)) (node (lf 17044108140551) (lf 66524279136309) (lf 53332555702301) (lf 3260741)) (node (lf 1318945) (lf 1745101) (lf 131407277777123) (lf 100065222246416)) (node (lf 127005875314855) (lf 44535523106831) (lf 132507192074449) (lf 12214255651)))) (node (node (node (node (lf 1105927) (lf 16912769148) (lf 1105927) (lf 1105927)) (lf 15637815465) (lf 62127843434513) (lf 134156727763122)) (node (node (lf 113811198713999) (lf 131955757547606) (lf 113811198713999) (lf 113811198713999)) (lf 132503030800529) (lf 999917878962176150) (lf 3490065)) (node (lf 963870386419851398) (lf 1116994424628740264) (lf 15101321423) (lf 3318163)) (node (lf 53330676293649) (lf 963883583378350214) (lf 136905372803303) (lf 13825064984))) (node (node (node (lf 13356032135) (lf 12214362166) (lf 13356032135) (lf 13356032135)) (lf 1417387) (lf 132506252353737) (lf 66527500640313)) (node (node (lf 114910844690577) (lf 16108003440) (lf 114910844690577) (lf 114910844690577)) (lf 3557187605) (lf 136903762043093) (lf 3326245)) (node (lf 10671579283) (lf 2072733) (lf 123710025179345) (lf 3309929)) (node (lf 417827) (lf 14564335817) (lf 7181459531) (lf 113260167282716))) (node (node (node (lf 13624254603) (lf 12885729344) (lf 13624254603) (lf 13624254603)) (lf 131403384971407) (lf 14430134419) (lf 1024107)) (node (node (lf 10403111059) (lf 133057014022256) (lf 10403111059) (lf 10403111059)) (lf 101717107957927) (lf 14966939803) (lf 3522871)) (node (lf 1288047087694594070) (lf 106115221553312) (lf 893029) (lf 3506553)) (node (lf 1876149) (lf 7315628109) (lf 16040911023) (lf 117658348077086))) (node (node (node (lf 25840603766799) (lf 16912449603) (lf 25840603766799) (lf 25840603766799)) (lf 62126769446953) (lf 14295916693) (lf 3227907)) (node (lf 30238650327059) (lf 31339772715033) (lf 15101305037) (lf 3211591)) (node (lf 53328528793629) (lf 47834058006599) (lf 131407277777063) (lf 117657408552976)) (node (lf 127005338427527) (lf 1504245711217672206) (lf 1085498367919587504) (lf 13825064995)))) (node (node (node (node (lf 1543626759) (lf 113261375242286) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034123400) (lf 123709085573325) (lf 112434676543674628493180980)) (node (node (lf 96217938911367) (lf 15369764960) (lf 96217938911367) (lf 96217938911367)) (lf 63225610002451) (lf 53332287348821) (lf 3522841)) (node (lf 84628054252200188107210760) (lf 1466523) (lf 1826975) (lf 3473761)) (node (lf 106113677910161) (lf 5973286983) (lf 136904835915945) (lf 15435874328))) (node (node (node (lf 92918464454791) (lf 12214640694) (lf 92918464454791) (lf 92918464454791)) (lf 1417357) (lf 8855446076609906966728) (lf 1693419987324829752)) (node (node (lf 7674638256168252850316) (lf 16644874360) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12416622771) (lf 136904298930389) (lf 3359023)) (node (lf 1269907) (lf 16980123821) (lf 123709890896033) (lf 3375473)) (node (lf 1466531) (lf 8560262142083443769480) (lf 68727060930667) (lf 10469851164))) (node (node (node (lf 11476885643) (lf 131954281152576) (lf 11476885643) (lf 11476885643)) (lf 1071953480082833550) (lf 1744981) (lf 8389501021)) (node (node (lf 14161240211) (lf 138554706460786) (lf 14161240211) (lf 14161240211)) (lf 828762948696850582) (lf 122060556353690) (lf 3440961)) (node (lf 88521357582479) (lf 811075) (lf 1941733) (lf 3391869)) (node (lf 56628540203047) (lf 13758980237) (lf 62129722695729) (lf 126454441230366))) (node (node (node (lf 43432789794827) (lf 15369617486) (lf 43432789794827) (lf 43432789794827)) (lf 132503030849709) (lf 16443482325) (lf 3326211)) (node (lf 47832447049751) (lf 66524816023605) (lf 14832803997) (lf 3457359)) (node (lf 35736342749201) (lf 98531217821732469624815622) (lf 8781695141208057757862) (lf 9664544784)) (node (lf 8486285992611741450374) (lf 131405532684431) (lf 1085497268139327664) (lf 15033720928))))) (node (node (node (node (node (lf 1138823) (lf 16107044899) (lf 1138823) (lf 1138823)) (lf 7046832169) (lf 8781650092566125265038) (lf 7718199347)) (node (node (lf 96216999387275) (lf 136353267253326) (lf 96216999387275) (lf 96216999387275)) (lf 132504104607919) (lf 1540278906820018198) (lf 3547567)) (node (lf 118208171532423) (lf 106115288719529) (lf 123709890928797) (lf 3342675)) (node (lf 53328528777241) (lf 118210990497927) (lf 66528037642343) (lf 10469212184))) (node (node (node (lf 10134560903) (lf 126455514972206) (lf 10134560903) (lf 10134560903)) (lf 11611234443) (lf 114912858284177) (lf 139104664576181)) (node (node (lf 7600842263877932630150) (lf 136354475212896) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12282388627) (lf 48934106505241) (lf 3473695)) (node (lf 87421711769747) (lf 1581229) (lf 53332555800657) (lf 3342691)) (node (lf 123708011454621) (lf 7047159881) (lf 9150666052579048063176) (lf 16912449560))) (node (node (node (lf 1138699) (lf 133053121708086) (lf 1138699) (lf 1138699)) (lf 1360113478899417102) (lf 63227757748243) (lf 136905574121688)) (node (node (lf 3422724115) (lf 133056342933606) (lf 3422724115) (lf 3422724115)) (lf 1482901) (lf 1117015867454570696) (lf 3277107)) (node (lf 10805813389) (lf 1581121) (lf 1013431976446263456) (lf 3277173)) (node (lf 1417379) (lf 113813212455051) (lf 139104396091565) (lf 10603487262))) (node (node (node (lf 9887797121271134789642) (lf 14362001475) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 35737416622121) (lf 7852466261) (lf 16980484317)) (node (lf 954862087519248530) (lf 1515577) (lf 68725987057749) (lf 3178821)) (node (lf 999887088878043278) (lf 1679561) (lf 1612345848116297766) (lf 86871082516496)) (node (lf 96218610196615) (lf 14832738445) (lf 1657386792259289136) (lf 138549069316126)))) (node (node (node (node (lf 1335435) (lf 16643981347) (lf 1335435) (lf 1335435)) (lf 12416524455) (lf 53331750412361) (lf 133605898215603)) (node (node (lf 113809185431687) (lf 15369683030) (lf 113809185431687) (lf 113809185431687)) (lf 132503030833297) (lf 118211661586583) (lf 3244301)) (node (lf 963857191810515078) (lf 136902151184553) (lf 9298167940976408625308) (lf 3490135)) (node (lf 35736342700049) (lf 127007486173319) (lf 66528037642281) (lf 12214255640))) (node (node (node (lf 13355835527) (lf 136351119769646) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 132506252353741) (lf 9298262528114529304756)) (node (node (lf 82209907429036952849072140) (lf 868453) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8929043885775664726162) (lf 53332287234073) (lf 3195173)) (node (lf 10537361547) (lf 2072757) (lf 1585320401054597152) (lf 3506535)) (node (lf 1008911880453062800) (lf 14564270279) (lf 7315742819) (lf 100066027552796))) (node (node (node (lf 2885902347) (lf 113262583201856) (lf 2885902347) (lf 2885902347)) (lf 97318524510351) (lf 16309199059) (lf 136904768684216)) (node (node (lf 5570256915) (lf 16241279082) (lf 5570256915) (lf 5570256915)) (lf 1396146674501828630) (lf 14832787611) (lf 3424567)) (node (lf 1302559) (lf 1441187618644951072) (lf 133056209641634) (lf 3375481)) (node (lf 1876137) (lf 1679437) (lf 16175194319) (lf 105563719991326))) (node (node (node (lf 1171471) (lf 16107044931) (lf 1171471) (lf 1171471)) (lf 35737416605713) (lf 14564368595) (lf 3162371)) (node (lf 30238650343447) (lf 35737953558569) (lf 68725987057693) (lf 3293509)) (node (lf 18144022470681) (lf 1876181) (lf 128108608643271) (lf 105562780467216)) (node (lf 127004935774343) (lf 1504246261309063238) (lf 132507057856721) (lf 12215148598)))) (node (node (node (node (lf 1006706695) (lf 100067235512366) (lf 1006706695) (lf 1006706695)) (lf 12416524425) (lf 62128917192781) (lf 1099011914909499570)) (node (node (lf 96217938911371) (lf 133055269191766) (lf 96217938911371) (lf 96217938911371)) (lf 132504104607889) (lf 999917878962077846) (lf 3522833)) (node (lf 48929945346057) (lf 1116998273120780456) (lf 15101321375) (lf 3375457)) (node (lf 88521357631633) (lf 1035941177416278150) (lf 132506789404873) (lf 14362001432))) (node (node (node (lf 7305658333200028598407) (lf 113261912113206) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1450157) (lf 123709085524113) (lf 1693419988130267224)) (node (node (lf 6493974569610265067656) (lf 16241279077) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7852171315) (lf 123709622509769) (lf 3211559)) (node (lf 10671579275) (lf 12953493661) (lf 123710025179297) (lf 3342697)) (node (lf 811043) (lf 15638077641) (lf 7181459499) (lf 117658213859356))) (node (node (node (lf 10403045515) (lf 15369502784) (lf 10403045515) (lf 10403045515)) (lf 792729753094504590) (lf 133605092909203) (lf 942187)) (node (node (lf 12013723795) (lf 136355548954736) (lf 12013723795) (lf 12013723795)) (lf 101717107957911) (lf 14161633435) (lf 3326265)) (node (lf 1288047087694594062) (lf 581699) (lf 958565) (lf 3539321)) (node (lf 1026919682631073954) (lf 14027432139) (lf 16040714415) (lf 123155906297886))) (node (node (node (lf 43432789811215) (lf 117661569302606) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446929) (lf 14832836821) (lf 3260675)) (node (lf 47830836371475) (lf 66524279136297) (lf 16980386013) (lf 3162443)) (node (lf 18144022437905) (lf 56630687948871) (lf 131407143526567) (lf 123154966773776)) (node (lf 127005875298439) (lf 131405666967755) (lf 8892402629997261095088) (lf 13825761358)))) (node (node (node (node (lf 2617368583) (lf 117659421818926) (lf 2617368583) (lf 2617368583)) (lf 1400875) (lf 132505178595533) (lf 139104933028083)) (node (node (lf 113810124955783) (lf 126458870415456) (lf 113810124955783) (lf 113810124955783)) (lf 11289920812058490978322) (lf 48934106603545) (lf 3244315)) (node (lf 1269787) (lf 1400987) (lf 14967038159) (lf 3490145)) (node (lf 123705863954577) (lf 7047028807) (lf 136905372803273) (lf 868376))) (node (node (node (lf 110510650499207) (lf 15369420854) (lf 110510650499207) (lf 110510650499207)) (lf 1941677) (lf 8855378520966094717072) (lf 136905641238745)) (node (node (lf 7674638256168252850312) (lf 16912449637) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1482931) (lf 136904298930377) (lf 3440943)) (node (lf 1269899) (lf 16980123805) (lf 123709622460577) (lf 3457393)) (node (lf 1859747) (lf 1663051) (lf 62129722712141) (lf 131951865233436))) (node (node (node (lf 13624369291) (lf 133053792796736) (lf 13624369291) (lf 13624369291)) (lf 1071952929991475342) (lf 5973385299) (lf 1711436585663037532)) (node (node (lf 14161436819) (lf 138555109113976) (lf 14161436819) (lf 14161436819)) (lf 101167352135846) (lf 122060556288154) (lf 3473729)) (node (lf 122606352326807) (lf 598083) (lf 2007269) (lf 3416479)) (node (lf 56628540137479) (lf 14832771277) (lf 62129454063665) (lf 10604068894))) (node (node (node (lf 25840603750407) (lf 126457662455886) (lf 25840603750407) (lf 25840603750407)) (lf 106114751783081) (lf 1761367) (lf 3350935)) (node (lf 100615985488019) (lf 66524816023577) (lf 16980353229) (lf 3490127)) (node (lf 53328528793617) (lf 118211393167559) (lf 1044962122311188646) (lf 131951059927056)) (node (lf 8486322021408760414342) (lf 8781650092566125297862) (lf 1990771) (lf 1876131))))) (node (node (node (node (node (lf 1204359) (lf 16107462768) (lf 1204359) (lf 1204359)) (lf 7046897705) (lf 8781650092016033906830) (lf 134706483716307)) (node (node (lf 113809185431691) (lf 138552290541646) (lf 113809185431691) (lf 113809185431691)) (lf 132503030849681) (lf 119311441748119) (lf 3211529)) (node (lf 118209782210711) (lf 136902151184567) (lf 139103322218701) (lf 3359063)) (node (lf 35736342732817) (lf 127007083520135) (lf 66527500755017) (lf 10603446296))) (node (node (node (lf 13355786375) (lf 11677810734) (lf 13355786375) (lf 13355786375)) (lf 11745452171) (lf 132506252353743) (lf 139104933028053)) (node (node (lf 7600842271574581174410) (lf 138553498501216) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 16308953267) (lf 66526426882073) (lf 3490079)) (node (lf 87421711769739) (lf 1581213) (lf 1585320401323098192) (lf 3359079)) (node (lf 123708011454609) (lf 5973286921) (lf 8855486620552901755048) (lf 86871887822876))) (node (node (node (lf 1812045835) (lf 136351656640566) (lf 1812045835) (lf 1812045835)) (lf 1360113478899384334) (lf 12470512450370236071954) (lf 136905574121656)) (node (node (lf 1812127763) (lf 136354877866086) (lf 1812127763) (lf 1812127763)) (lf 2007221) (lf 1117015867454554312) (lf 3309875)) (node (lf 14832378013) (lf 175926222979120) (lf 1859683) (lf 3309941)) (node (lf 1482915) (lf 13758980235) (lf 1080994217999302828) (lf 10940039198))) (node (node (node (lf 86321394720907) (lf 15033172035) (lf 86321394720907) (lf 86321394720907)) (lf 35737416622097) (lf 7852499029) (lf 139104597410012)) (node (lf 1237015) (lf 35737953558581) (lf 53332555767837) (lf 3195205)) (node (lf 999887088878010510) (lf 1745097) (lf 1612345848116068390) (lf 10939924496)) (node (lf 127005338443943) (lf 15906480269) (lf 132507192107217) (lf 11677319203)))) (node (node (node (node (lf 1335443) (lf 16644333688) (lf 1335443) (lf 1335443)) (lf 15637749927) (lf 62128917192783) (lf 134156727894226)) (node (node (lf 96217938927759) (lf 126458199326806) (lf 96217938927759) (lf 96217938927759)) (lf 106114751733905) (lf 999917878962176198) (lf 3326221)) (node (lf 963870386419851410) (lf 864792845495992488) (lf 1843423) (lf 3539287)) (node (lf 53328528744465) (lf 127008023044231) (lf 108807456308923179341512744) (lf 12885426200))) (node (node (node (lf 11208417415) (lf 138550143057966) (lf 11208417415) (lf 11208417415)) (lf 7315234829) (lf 123709085556881) (lf 9298276040562678857908)) (node (node (lf 82209907429036952849072136) (lf 1876074) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1482805) (lf 66526963769369) (lf 3260709)) (node (lf 1286299) (lf 1417373) (lf 12986944727638820388896) (lf 3539303)) (node (lf 319523) (lf 15638012103) (lf 7315742795) (lf 105563585773596))) (node (node (node (lf 9597722763) (lf 117660629778496) (lf 9597722763) (lf 9597722763)) (lf 131403519221931) (lf 14295916691) (lf 1121530463204868280)) (node (node (lf 5570453523) (lf 16643981418) (lf 5570453523) (lf 5570453523)) (lf 1396146674501730326) (lf 14832722075) (lf 3473719)) (node (lf 17044242358287) (lf 12953526449) (lf 827491) (lf 3424633)) (node (lf 1482925) (lf 6241755211) (lf 16175194287) (lf 10603749406))) (node (node (node (lf 17043571204107) (lf 16241279043) (lf 17043571204107) (lf 17043571204107)) (lf 62126769446957) (lf 14832804051) (lf 3187075)) (node (lf 47830836387863) (lf 35737953558553) (lf 12839492372788570325020) (lf 3342661)) (node (lf 18144022470673) (lf 125358554317000) (lf 128108608643239) (lf 9664225296)) (node (lf 100617059360903) (lf 1504246261309063182) (lf 132507057660081) (lf 12885426211)))) (node (node (node (node (lf 1543577607) (lf 105564793733166) (lf 1543577607) (lf 1543577607)) (lf 15637881001) (lf 62128917192777) (lf 133605831098546)) (node (node (lf 113810124955787) (lf 136353804124246) (lf 113810124955787) (lf 113810124955787)) (lf 8855301943827363070096) (lf 999917328870719638) (lf 3424537)) (node (lf 84628054144109948558278664) (lf 1116998273120764072) (lf 1827031) (lf 3408225)) (node (lf 106113677910173) (lf 1035945575462789254) (lf 132506789404841) (lf 15033171992))) (node (node (node (lf 1122313) (lf 117659958689846) (lf 1122313) (lf 1122313)) (lf 11879686285) (lf 132505178546321) (lf 1693419988130267192)) (node (node (lf 7674566190327676371080) (lf 16242221170) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7852204085) (lf 136904298930391) (lf 3309863)) (node (lf 10671579275) (lf 16980123829) (lf 123709890961617) (lf 3342701)) (node (lf 1368227) (lf 15638143177) (lf 7181262891) (lf 123155772080156))) (node (node (node (lf 11476787339) (lf 126456722931776) (lf 11476787339) (lf 11476787339)) (lf 1071953480082866342) (lf 16309182611) (lf 2072701)) (node (node (lf 14161207443) (lf 138554572243056) (lf 14161207443) (lf 14161207443)) (lf 101717107859607) (lf 122060556353738) (lf 3350935)) (node (lf 1288047087694561294) (lf 614467) (lf 1876195) (lf 3187075)) (node (lf 1368103) (lf 14832738507) (lf 1080995317645164718) (lf 10604027934))) (node (node (node (lf 43433863553039) (lf 123159127523406) (lf 43433863553039) (lf 43433863553039)) (lf 106114751783085) (lf 16443449557) (lf 3285391)) (node (lf 30238650327047) (lf 66524279136281) (lf 15101304989) (lf 3359055)) (node (lf 35736342749209) (lf 47834057990151) (lf 1071984270166999238) (lf 15369109520)) (node (lf 6715398561535624495238) (lf 131405532717199) (lf 1085498367919390896) (lf 14362001443)))) (node (node (node (node (lf 4764852231) (lf 123156980039726) (lf 4764852231) (lf 4764852231)) (lf 58827026571307) (lf 114912858316945) (lf 136905641320661)) (node (node (lf 113811198697607) (lf 15033253984) (lf 113811198697607) (lf 113811198697607)) (lf 12282405043) (lf 53332287348809) (lf 3326235)) (node (lf 17044376608787) (lf 12013887643) (lf 14967038111) (lf 3514795)) (node (lf 123708011454623) (lf 4899528713) (lf 136905372803241) (lf 16107044888))) (node (node (node (lf 110512261177481) (lf 126456051843126) (lf 110512261177481) (lf 110512261177481)) (lf 1433647) (lf 8855446076609772716176) (lf 136905641238713)) (node (node (lf 7674638256168252833928) (lf 16913309820) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16443154611) (lf 1008925627905638600) (lf 3457327)) (node (lf 1286173) (lf 16980025501) (lf 1013431976714764496) (lf 3482023)) (node (lf 434217) (lf 58829174317131) (lf 62129722712109) (lf 133051376877596))) (node (node (node (lf 13624500363) (lf 136352327729216) (lf 13624500363) (lf 13624500363)) (lf 1450033) (lf 6241820755) (lf 139104664527069)) (node (lf 29139004497941) (lf 101167352135830) (lf 120960373571738) (lf 3506497)) (node (lf 87421577519247) (lf 630851) (lf 1892455) (lf 3383707)) (node (lf 88859811084653856798556166) (lf 15906513101) (lf 1657386792527921232) (lf 131951999451166))) (node (node (node (lf 43432789794823) (lf 13825294414) (lf 43432789794823) (lf 43432789794823)) (lf 97318524493969) (lf 1540279456911474758) (lf 3449251)) (node (lf 118208171532435) (lf 94300641436780481642561560) (lf 14832738461) (lf 3539279)) (node (lf 53330676293663) (lf 127007486189767) (lf 1071984270166769830) (lf 133050571571216)) (node (lf 1384489) (lf 8191291231262545068174) (lf 7852679251) (lf 15436374118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x237e3ba826b103d 0x205a2e0c5530b81 0x1db2470c26b04ea 0x238e470876904d2) (w 0xdba472c40f07d9 0xeac20148e78766 0x1cc12248e9880e 0x1c9e3af872691d7)) (q (w 0x1b64350c75f0d41 0x2292477c15311db 0x1b62478c89d0b0a 0x1a1437048f38ebe) (w 0x1b7a47ac34d0dc3 0x23de353834d0d06 0x1b6c47cc7510e9d 0x18e4342875491f7))) (q (q (w 0x1d7c35d48fd8d52 0x2406350874c91ff 0x240e3a787510e31 0x241e31c89058a5a) (w 0x18d2484c17f0a59 0x1a8438a490b8b0a 0x1d32487c157121b 0x1d3c31c49118ebe)) (q (w 0x1d7c38a474f8cfe 0x230c20c87789227 0x1cae340872a922b 0x1b2a35dc8f30d75) (w 0x12bc3ca49119222 0x246610785aa922f 0x239a48dc0290809 0x247e202891d87aa)))) (q (q (q (w 0x107e20f842506dd 0x18e4490c2fd0f39 0x249648186389247 0x1a4a493c6850d51) (w 0x24a63a086938e3e 0x1e5a495c1db0485 0x9a41a6492d894e 0x1afc39f86a4925f)) (q (w 0x247e48f84069263 0x1dd2499c05509b9 0x179249ac17f02f6 0x1cec1a6852d0c66) (w 0x42319c6d90e2a 0x5a249bc1bb0556 0xbc41654939820e 0x24f6161862e9277))) (q (q (w 0x24fe1d583b30929 0x55a4a0c93102a9 0x21824a1c17901da 0x24724a2c85109ea) (w 0x136c2a0854308da 0x15e24a3c50f09ba 0x1874309494983e2 0x253647681569297)) (q (w 0xc9c430494f8696 0x2840b249518666 0x25563fc801092a7 0x204c41780950021) (w 0x256638f871c92af 0x2576295895b8dbe 0x1bf24afc73f0df5 0x19fc36646fd8e3e))))) (q (q (q (q (w 0x1b36486852a8cff 0x424aec95d0695 0x1fc400849619026 0x1fee3fd80108fe3) (w 0x1acc1b1867d0ddd 0x2596210836e92c7 0x25924b3c38907f9 0x140c1b7496589e6)) (q (w 0xf0c26e49698a0e 0x1144247496b89fa 0x25be27a894692db 0x91c35fc6810d7d) (w 0x175440b49718dba 0x106c1b74973909a 0xdbc3fe801092eb 0x25de3af86ca8ffb))) (q (q (w 0x18e24bcc911059d 0x25dc36c497b91f6 0x1b424bfc2cf12fb 0x1a9c16789818d06) (w 0x156c2ae86669307 0x150c26b891d130b 0x1c224c3c50f09ea 0x262635187098ea2)) (q (w 0x1d7c383498b8906 0x1a8a4c7c74d131b 0x1a143a149918cfe 0x260416849938bca) (w 0x1a1438749958d4e 0x1fb63f68010932f 0x1be2342c6850d85 0xbc444b49998e12)))) (q (q (q (w 0xdba4cdc84f106e 0x1284423499d89fa 0x1c524cfc839106e 0x1d743ad49a1931a) (w 0x1a0e34186a68eb7 0x1c1a353c20f03a9 0xbc4452475d91e6 0x752479c83910a2)) (q (w 0x22fc409882f04ee 0xa7433b86c49347 0x9f441746778d5e 0x1fe40ea49a39346) (w 0x1b941b147f9911a 0x22fc40981d4934b 0x70433e86b29027 0x1ace04a81648cfb))) (q (q (w 0x1a9a4d3c61d0c91 0x1924326855d0c42 0x157430846a7836e 0x1c524d5c5571353) (w 0xd2a4d6c24711fe 0x4e40b449af92b6 0x26ce22984929363 0xb8a4dac0970fe1)) (q (w 0x5a24dbc1b70376 0x26ee09a89b9812a 0x5a24dac9b51099 0x19aa4dec0a10a42) (w 0x187430849bf8baa 0x270e4b8834a9383 0x58a4e2c5130cd5 0x272607e89c78266)))))) (q (q (q (q (q (w 0x1c5437bc75f0ded 0x25a24e6c3f11397 0x1f643f287df0866 0xdbc216853e939f) (w 0x1934313859d12d2 0x187432249d18c92 0x27564af86a493a7 0x15fa4ebc5c30bed)) (q (w 0x120a4ecc1e70b2e 0x1c2a4cbc6d3132e 0x16405149db8e56 0x55a4eec40507fa) (w 0x1d4437c49df9316 0x278e1e484d693c3 0x27960f885d30afd 0x1f9432882a70fc1))) (q (q (w 0x23de47b815693cf 0x424f4c7e90021 0x1fd400849b7936e 0x155c2ae860e8feb) (w 0x27b6113825893d7 0x27be123893102ad 0x191a0fdc1b703f5 0x17e24f8c5590aba)) (q (w 0x1cf24f9c3b3076e 0x128441649f58d02 0xe3420249f7903a 0xc540e5831093f3) (w 0x7240e783128623 0x27ee133834c862b 0x27f602880570169 0x136c27083d70795)))) (q (q (q (w 0x7e2500c0a113ff 0xe2c01a41f9841a 0x2816224836e9407 0x42297c9030a5d) (w 0x1012503c10501fe 0x156c2e44a098812 0x28360c887949417 0x1aac507c7570cd9)) (q (w 0x87c11081c10006 0x284e2c186369423 0xd2a50ac4af0c71 0xbbc3ca4a178db2) (w 0x91435d834a9433 0x19bc33680029437 0x19be01884048cdb 0x18ea50ec6bf0485))) (q (q (w 0x1432488c2cf1222 0x1b641a44a1f88de 0xbbc17887a29443 0x205417888169447) (w 0x289e09c84da944b 0x18e2514c42306dd 0xbdc50a4a2b85ee 0x14be257852f142b)) (q (w 0x24ea516c1db0ad1 0xbc41a64a2f92fa 0x28ce2c2863a9463 0x199a340c6810db9) (w 0x1a0439e4a358c32 0x1cf617b87948d03 0x267251bc2f10f99 0x28e626b899d89f2))))) (q (q (q (q (w 0xb3251dc0d702c5 0x28fe1a48a3d92fa 0x1dd251ac5b91469 0x136a520c7d500e6) (w 0xb1c3334a438276 0x8cc11a8258948b 0x29261058258948f 0x292e33382c70c55)) (q (w 0x1012526c47108b1 0x10940d64a4f8846 0x294e2f785c694a3 0x17c252ac27f04b5) (w 0x4e41904a578b2a 0x1c063ab870094b3 0x58a37ac7570de9 0x13c44b24a5b833e))) (q (q (w 0x2976213853e92cb 0x297e04e80a113d1 0x1df2530c5f910b5 0x8fc134882904ce) (w 0x299610e832094c7 0x5a2533c2f710bd 0x12c41b74a69805e 0x29ae24b849306fa)) (q (w 0x124c536c3ad0729 0xdf424a4a6f892e 0x13540b44a71896a 0x29d622884e094e7) (w 0x1ca253bc5bb0bc5 0x17444b34a798ea2 0x29ee279836e92cf 0x125a4bcc9790c6d)))) (q (q (q (w 0xdba53ec02f0066 0xdf41fe4a7f88ea 0x213404e89b49503 0x2a0e0998168936b) (w 0x17c42fb82130b51 0x11dc1dc836e950b 0x14fc1fa866a950f 0x12c425a836e9513)) (q (w 0x2a362e6866a9517 0xdba547c38b092d 0x72418b4a91897a 0x1934161862c9527) (w 0x13c453d4a958c8a 0x2a662538638952f 0xc3a54dc2990641 0x160c3264a9d8422))) (q (q (w 0xaec1874a9f85ca 0x192410b85a69543 0x84c3264aa38c8a 0x25d62108974954b) (w 0x2a9e2ea80a1080d 0x2aa62e6842707f9 0x7ea361c9930d85 0xb8c4c9c2df041a)) (q (w 0x1e263c480109557 0x1b92556c2c106a5 0x1b961b18003141e 0x18ba507c5d30a95) (w 0x42557c663058e 0x10cc1b741c38386 0x2ace04181649563 0x150255ac5470c21))))))) (q (q (q (q (q (q (w 0xdac261854507ba 0x160c3234ab786ca 0x24742a04ab985ca 0xa9c1904abb8a86) (w 0x258e4b181c0957b 0x2afe2a183b30a81 0xdbc560c4770ccd 0x1912561c42d0bce)) (q (w 0x6740b24ac58b46 0xb1c1a14ac78106 0x155c2a54ac98cc6 0x73401f836e8a97) (w 0x2b3606b81109597 0x14a2567c3ad0725 0x10642964ad1935e 0x2b5638f874095a7))) (q (q (w 0x124a56bc2a705c5 0x11ec3074ad988a2 0x2b7622684db15b7 0x192256fc4a30a51) (w 0xd32570c645042e 0x20b451282cd12fa 0x1daa571c815102e 0x702572c81500e6)) (q (w 0x19de15a86010cee 0x2b9e0a989890901 0x199c1ec823d0b8d 0x2bae486852895d3) (w 0x135c08e84e302a6 0x2bb6228851714ea 0x2bbe27083d709b5 0x185a578c0ef02a5)))) (q (q (q (w 0x10bc2a14af3854e 0xeac2bf4af5834e 0x1741e54af7876a 0x55a57cc4db09ae) (w 0x18aa57dc2cd1322 0xd2257ec2bf0c16 0x68c21e4aff92f6 0xdac1b3853f0a82)) (q (w 0x17261f185c89603 0x17e2554c5131551 0x26842964b038b26 0x2aea582c4831343) (w 0x160c2fc4abb8cd2 0xbf41a6863b04be 0x2a4625d8a90960f 0xf2a558c42d1561))) (q (q (w 0x24342964b0980be 0x1d420881551617 0x12bc482863a961b 0x128c4c549058b0a) (w 0x1e12587caf101de 0x125a588c76102de 0x972589c51d0712 0x2c562ea8a499492)) (q (w 0x2c5e02e80550805 0x184238ecad50e39 0x5e43c54ad5854e 0x2c6e4e583ec9633) (w 0x26043864b1d8a5a 0xb3258fc2cd1303 0x26441664b218532 0xb32592c1531647))))) (q (q (q (q (w 0x3c43c54b2785ca 0x2cae4c481569653 0x2c2c0a94b2d8902 0x2cc620785de965f) (w 0x3ec4c5c98b02a5 0x1f2409387aa9667 0x207a59ac179030a 0x165c2bc4b378a1e)) (q (w 0x10342964b3983d6 0x2cf620788289677 0x1e2a59fc1730f55 0x2c643e44b4181de) (w 0x2d16257878a9687 0x54a377c6ef06c5 0x2d1e08e812f167e 0x5a2365c9130d95))) (q (q (w 0x17b43224913812e 0x205417b878a9693 0x3c40c88b049697 0x2d3e251878a969b) (w 0x5a2386c71f0e19 0x24340a94b518222 0x2d560b5816496a7 0x124a369c6e30da5)) (q (w 0xff25abc48f0062 0x20725acc403005a 0x1c742934b5b969e 0xec05c4b5d8bbe) (w 0x2d8636982d096bf 0xe565ab8395091d 0x2d8e3b480910f91 0x2d661fe8b59072d)))) (q (q (q (w 0x178a5b2c3090c99 0x12dc5514b67881e 0x2dae25b853e96d3 0xb7416f802f03f5) (w 0x2dbe261853e96db 0x14fa5b8c0fb02a5 0x1eaa5b9c3e307be 0x2dd60b581730296)) (q (w 0x186c37687130e8d 0x16142b14b7786c6 0x2dee384848096f3 0xc1416e4b7d8e32) (w 0x15e4106864c96ff 0xa843084b818b36 0x1ba41b142a18c42 0x15e401983928dd3))) (q (q (w 0x24642c04b838aee 0x164c32249198aee 0x2e1e2388644970b 0x1d7c3838b290901) (w 0x1d7e36f83488e0f 0x2d0a5c4c61d0ccd 0x169a3f4c7e9140e 0x1bb41b14a07841e)) (q (w 0x185c15f862e8ddb 0x240c31a4b8b8c1e 0x2e3e5128348971b 0x2d8a5c8c4b70729) (w 0x55a5b1c17f0326 0x1aa637180e70d52 0xfbc5c9c9cb0a55 0x10440be8075172b)))))) (q (q (q (q (q (w 0x1cfc3528154972f 0x1d41f886fb8df6 0x27364e6852c9733 0x205a5cdc13d09c1) (w 0x5e45824b9d8676 0x3ec1664b9f81de 0x2e3e5c788169743 0x20a25d1c4f90ccd)) (q (w 0xd225d2c82516f2 0x2ea631d8ba791f6 0x2e9447289e10e51 0x140c33347299052) (w 0x2e9616e8a2493c3 0x2eae2a184750a89 0x199a594cb291029 0xf545b74bad92d2))) (q (q (w 0x2ec61ba88e4975f 0x14b252ec51314b9 0xe242474bb38812 0x2ede2c985f0976b) (w 0x2bfa5dcc98f08fd 0x1d40aa4bbb85fa 0x2efe1b883f0977b 0xb725e0c2ef0699)) (q (w 0x152a5e1c2df005e 0x6dc0fb454b837a 0x18ae2ae862a83ef 0x1532316c55d0c59) (w 0x6ec156454d837a 0x8a60dc8228855b 0x24f20fec1b703f9 0x1574317493d8aba)))) (q (q (q (w 0x171e2ad85c68c5f 0x169a2d2c5590b49 0x15642d545a78ab2 0x16a62ac85a88b57) (w 0x29d24b5c51912d5 0x14744b34a758a2e 0x297e04b8a5e92cf 0x2a1a0fcc1b703f1)) (q (w 0x14845534a878aba 0x283e0de8a0e954f 0x2aba57ec55d15f9 0x14445b54aaf88f6) (w 0x163e2a8858e96d7 0xdea30dc5550c35 0xd5c1e0437b86aa 0x16462a885908783))) (q (q (w 0x111a14ec1b30539 0x6bc0f0444786b2 0x77e0d781de83c3 0x15221bcc35506f1) (w 0x14644f141b5836a 0x278e28e8a8e8a93 0x294a538c51114e1 0x14545634a538ab6)) (q (w 0x2f1628f8168958f 0x2c0239ec73d112d 0x155433b4b018a0a 0x28460d88a108cef) (w 0x274229bc5371585 0x128c5a649d193e2 0x19e633c80029587 0xa33dc67b0005))))) (q (q (q (q (w 0x19cc00146718ce2 0xe33a80028ce7 0x70233ac6ab0381 0x1abc0e046ab8d5a) (w 0x70635881c08d5b 0xd8a357c6e706c5 0x1d4434b43638dd6 0x1a4639f86908d2f)) (q (w 0x1a5234cc71f0d31 0x1b8c34d46958dc6 0x1ac63ab86f08d37 0x1aaa338c7590ce1) (w 0x1d6435746ab8eb2 0x1a263a586888d5f 0x1ba2339c74b0ce5 0x1ce400146e38e96))) (q (q (w 0x1ab639c86ac8007 0x19e21b1c73906c5 0x1c4c37646798e26 0x1a2e36b868a8dcf) (w 0x1a7a347c6d70d1d 0x1b5c35c469f8dae 0x1b2636b86c88d73 0x19ea36ac6d70da9)) (q (w 0x6dc008467b8dae 0x71e0e38010836f 0x420dec1bd0021 0x6ec00841b98372) (w 0x7160e280108377 0x4236bc7c70021 0x202c00846e98ffe 0x1bb640380108dd7)))) (q (q (q (w 0x42378c7a90021 0x200c0084713901e 0x463b380108e3f 0x752004c00903a9) (w 0x3c0ea400d801a 0x153c1ad81b4801f 0x7562ab854c836b 0x2bf22a6c557141d)) (q (w 0x1574557454f88e2 0x1cfe1ef8a528e73 0x29aa33bc1b30ced 0x10cc29b474b8a22) (w 0x1d460be8b0c8a6f 0x242a3abc179161d 0x16a42fc47599772 0x16a650582390392))) (q (q (w 0x135c57c84771511 0xdbc22684f10c1e 0x6ea3b3c54b1046 0x175a3d4c00d0012) (w 0x258a3e3c42d0836 0x4422c3c5870b12 0x35c55545898052 0x8cc11447ff800e)) (q (w 0x36c403c3211007 0x1f1c335480b8016 0x1b1a407c53f0f8f 0xc6c30b49638cf2) (w 0x2dba507c54b15de 0x1d9c279836b0f8e 0x263c24047c788a2 0x1f1c5074a538c72)))))))) (q (q (q (q (q (q (q (w 0x13cc40747c78ece 0x29ae1948816901f 0xb3432982ef105e 0x3c4240870f0da6) (w 0x2a2614c82a7102a 0x194c417861d0c22 0x1f1c40784990f16 0x283c2208451103a)) (q (w 0x1d9e3b3854b104e 0xb323e3c3c316b1 0x11bc56d480f8da6 0x18442388616941f) (w 0x2b6e37d83f2955f 0x19aa3b3c50f0ecd 0x2c3640d8afd8ba2 0x20a4587c5cb0cd5))) (q (q (w 0x13c41f48af8969b 0x282a5acc82306de 0x2dbe2f885f90472 0x11343b38b591619) (w 0x171a5acc82306de 0x2f1e4f08bb9847a 0x55c07c80f50cf5 0x2f2e30f8b849793)) (q (w 0x49c0b2804f0295 0x2d662878b58979b 0x2f3e20989f50bc5 0x38a5e8c36b0985) (w 0x58c0a580d1058a 0x10bc0d1854281a3 0x15c11440e38a12 0x2f4e12f834a858b)))) (q (q (q (w 0x23ee1a688fb0c75 0x17dc2f8825f0b06 0x3c00489e897ab 0x11043094bd7801a) (w 0x1bec1f74bd98532 0x2f6e03a84130df7 0x2f6a55ac2991569 0x3f416f4bdd82ea)) (q (w 0x129c5bd4bdf8552 0x39c0a8878b0d46 0x5bc03a81f515ae 0x4bc3e489e90f56) (w 0x54608e8139027a 0x4f416e81f513d1 0xca44174b7b854e 0x23da5f0c8270ca6))) (q (q (w 0x28940b8807501f6 0x5443e487ab102a 0x238c40b8139025e 0x20743b4876717c2) (w 0x206c220845108ae 0x106c26b84dd1052 0x143c21783d5085a 0x5464168b5909e6)) (q (w 0xf0c40d8bdd1699 0x2bbc26b811d077a 0x1f243c584c308a2 0x1d9c57a819f0ed2) (w 0x13cc29f854306d6 0x16bc2f147678a1e 0x1bdc03a841307de 0x2d3636e89f50db2))))) (q (q (q (q (w 0x143c2798bd10a7d 0x209a5e8cb5902a2 0x4244f44be18ca6 0x2f844174be38202) (w 0x2f962e585f097c3 0x2eb45f3c61915fd 0x135c17e83d917c2 0x205c5e884510f16)) (q (w 0x14fc0b584990ece 0x13cc28788230a86 0x5460a8882d16b2 0x2af23b3c20b05b9) (w 0xf5426b48039006 0x13cc2878b6b08a2 0x2fa60778ae697a3 0x4745f481390f91))) (q (q (w 0x110424c878b02d6 0x135c26e85430a7e 0x2f845c483d907be 0x13cc0a88bd1103a) (w 0x2f2a0a8cb590a1e 0x1b841a44b598976 0x294e0788a529797 0x208c185830d17ad)) (q (w 0x2fb6476834897d7 0x12525f7c9191049 0x3c42404bf181ce 0x199c2dc85de97e7) (w 0x2fde01581b697eb 0x1cca529c2f714a5 0x5d45964bf98dce 0x1c3a5fdc4a701de)))) (q (q (q (w 0x1cc42c74bfd9796 0x2240b346ab8d56 0x20ac32a882697ff 0x2fba601c1511803) (w 0x2fbe411837106ea 0x136c069805d13d1 0x30162498b5709ae 0x1e2c3e4807517f5)) (q (w 0x1b645834c07833e 0x302635186a111f2 0x2e1a605c50f0a81 0x199a2f5caf90bd6) (w 0x2ee63138b879772 0x135a606c6270ccd 0x30462208c0f877a 0x304e1a686810bc9))) (q (q (w 0x18aa3ffc0dd0ffd 0xb424b4c15858e 0x305660a8666982f 0xdea5ebc82317ad) (w 0x81c2c7401f803e 0x1eac19e8816840f 0x30660b9817f06f7 0xd2460dc6e10dfd)) (q (w 0x307e1b584c6983b 0x2b0660a84751581 0x18da610c1910691 0x16362c685e50406) (w 0x308e0c8818506f5 0x17ca612c1d50aed 0xfb2613c5f7076a 0x17e200fc3ef003e)))))) (q (q (q (q (q (w 0x308c3c54c29852a 0x120c00d83f29857 0xadc30d4c2d86ee 0x112c3074c2f8c76) (w 0x30bc31a4c318c46 0xf441e783ec985f 0x12c00d867a879f 0x111a00dc3f107da)) (q (w 0x30ce23f84830192 0x324223801b0e09 0x18e2064c47f0906 0x2d0a103c635040e) (w 0x1cc41034b438a36 0xa3c5eb47318d5e 0x1da419d8353066e 0x5ac0c58189102e))) (q (q (w 0x1b8c38884ee866f 0x1b8e28b866a89df 0xfc41f6804b0781 0xf061d684c68097) (w 0x1c4628b84511809 0xd24602c95b0a51 0x30de5e58720986b 0x58a61cc1f505c5)) (q (w 0x39c0b587c90272 0x2564240852d1212 0x2dc43e44c3b8e1a 0x30fe35b81de987b) (w 0xdea620c5ff0901 0xdee296890902e6 0x310e2c083af0af1 0x7b457f82e51749)))) (q (q (q (w 0xca418d8bd7102e 0x199c30c86250662 0x27a43d587c902e6 0x4bc09c813b07b2) (w 0x136c26b8af9027a 0x209c329882f07d2 0xc84198822883db 0x54a269c4d3174b)) (q (w 0x1d54622c0e7124e 0xb940fa863915ae 0x47409d8b7b13d2 0x184c30c84d309be) (w 0x146c3e482a71632 0xca412f8ae296f7 0xf5414c8c190bee 0x19a41e583d909a6))) (q (q (w 0x184a571c51b0f92 0x117c39886190636 0x2cbc294840d0816 0x5cc47c871515ce) (w 0x2d1c3d586a30d42 0x2b8c26f811d025e 0x20845bd881501f6 0x20bc2af83e91032)) (q (w 0x146c3e488270ca6 0x20744fb8c0103da 0x28fa398c5d9105a 0x2d0c40b8a2501f6) (w 0xa641538329102a 0x4f426f805f0642 0x209c329882f0e62 0x30040f6851b0f92))))) (q (q (q (q (w 0x1cc6416881d13ee 0x182460c8bef1639 0xf2c2698ae906ca 0x20741f48823077a) (w 0x146c3e4866913ee 0x2cba269c829081e 0x137c08e812f167e 0x2dec40a80fb09a6)) (q (w 0x1f244138653105e 0x27dc60081ed0a36 0x20a4207882d103a 0x2dd457f44d38e62) (w 0xca40728817144a 0x188c31282a70666 0x14c57483210c32 0x2c09e84df00be))) (q (q (w 0x146c3e4873109a6 0x27dc416882303da 0x209c329882f1802 0x199c3058ba483db) (w 0x134e1e584d507b2 0x3ec40a82a71871 0x1f240b98ae701ce 0x47409781390f56)) (q (w 0x20bc4f484d309ba 0x115c22088270ca6 0x28940bf8bfc8e63 0x2ba61948ae3902e) (w 0x1f2459fc0fb0902 0x16455e881516a2 0x1409e84dd00be 0x27dc40e882d0e62)))) (q (q (q (w 0x11044138653105e 0x30040f683e908ae 0x7ac0868ad68e63 0xcb41148bd7000a) (w 0x2d0e15383210662 0x1f245a18b3f1029 0x115c398851b09a2 0x207441681ed0882)) (q (w 0x194c4178c0113ee 0x249429341ed904e 0x186416e840f05ca 0x2c3c30985751052) (w 0x1cc633582a715e6 0x1f240b98aeb16e1 0xb42492c11d0272 0x163417581df053a))) (q (q (w 0x111c23082070c72 0x1c1439a86c50d6e 0xfac33d80030cf2 0x12046168483023e) (w 0x27d447c815302ae 0x249c36986f7131a 0x1c8438a871b0e32 0x1f240b980fb0a52)) (q (w 0x2c022805916a2 0x13841de83cb000a 0x20643988815124a 0x207441683e90fce) (w 0x30042af85fd13ee 0x26741cc84fd09c6 0x7b428087ab1046 0xe4138653105e))))))) (q (q (q (q (q (q (w 0x30fa103c6630c25 0x47c17a807f0cf2 0xb340ab82d10242 0xa9c40a80fb16e2) (w 0x249c36982070532 0x1f240b985290e42 0x1f9c40c80030a36 0x157c4fb881d105a)) (q (w 0x14043d584e31802 0x209c329882f03da 0x30ec172875e8007 0x15d40c5840f05ba) (w 0x2c3c30888171052 0xa9c33183290cd6 0x14a2175c5010f56 0x1c1c38a446196fa))) (q (q (w 0x2054414840f0a4e 0x110426482eb161e 0x20bc0f684e30006 0x27dc40e88270ca6) (w 0x152c57940039802 0x7b4599881483db 0x4e43d587c902e6 0xdd426d811d025e)) (q (w 0x27dc6008003104a 0xc0f642eb903a 0x2ba45f0458d9802 0x163440a80fb0906) (w 0x20b4175851b0f92 0xc412837513ee 0x198c30742eb903a 0xbac5f0858d8a96)))) (q (q (q (w 0x18ba175cc010006 0x30ac1a446c5858e 0x2af41948817144a 0xfa426e84d300be) (w 0x1b92269c70f0dc2 0xf3c273840d00f6 0x3d4294852d02aa 0x1f240098b4702e6)) (q (w 0x4bc09c89e90f56 0x2084269811d027a 0x249c22b87e71032 0x1c64385895f0e1e) (w 0xdd4220847f0e12 0x16842f843cf904a 0x19842048bd7150a 0x18442968331065a))) (q (q (w 0x2cf441182a71632 0x152c1948ae306f6 0xf3c334851b0f92 0x1c64600882d17c2) (w 0xbac220847f0e12 0xc412837513ee 0x30ac5f0437b903a 0xdec2718529079f)) (q (w 0x110423f87090e32 0xc412837505d6 0x1252001c9f7103a 0xaf415642eb871e) (w 0x307a269c32106f7 0x1c4457c870786ca 0x148c1f48c0108a2 0x30ba3afc0030a2e))))) (q (q (q (q (w 0x1cdc3a485c106c2 0x8b410182b70cfa 0x23e42f2890b0c76 0x2d7438d871913ea) (w 0x54a116c5850a4e 0x1b4c59042b78d9a 0x205417b82cc86c3 0x152a2e0c299054e)) (q (w 0x184c30b865f17ca 0x14a439086d30b82 0xedc073878b1846 0x138c24784970766) (w 0x11441c1858c8e6f 0x123c24c87368b1b 0x208c5f0899d0b1a 0x16362288517105a))) (q (q (w 0x14bc41287311029 0x170430986191216 0x1c640c286d311f2 0x39c293878b0e42) (w 0x138c24784970932 0x16b4394452f881e 0x20841168b5d0b5e 0x20942c2840f0fce)) (q (w 0xdc41c18b451052 0x267428087ab0a5e 0x16344148be10cae 0x138c60085fd08a2) (w 0x20b441185170ebe 0xa8c30840038006 0x36c22c422d8c4a 0x2ac42a1452f89ba)))) (q (q (q (w 0x16b61ba847e8b1b 0x202a2e0c44108fd 0x1cc622c872981ba 0x14442c684b10a81) (w 0x14fc2198c028e6f 0x172c2ca8b6e8ebf 0x2afc60147e786ca 0xc40f8be109ea)) (q (w 0x20861e584dc9017 0x2be422c800b01b6 0x12645a08480924b 0x289615382dc93ef) (w 0xc40f850f1015 0x2b8e1988bd69017 0x2a22574c003166d 0x2c241904a898882))) (q (q (w 0x4e458cc4dd15d7 0x2fa408e8b189643 0x11045448b210f92 0x20743c5882715f2) (w 0x2ba43af8499096a 0x30040a8836507d2 0x202c0b58003103e 0x1e2c2538a888ebf)) (q (w 0x143c57c88271642 0xd2a544c15106ca 0x238c54487c9169a 0x2be42208c07102e) (w 0x14fc21a8769104e 0xd9441683e90a1e 0xc40f8c0102a2 0x1d7c414880b02d6)))))) (q (q (q (q (q (w 0x2a24388881c9513 0x28d42f14a899802 0x1b7447c89f50c72 0x104c17e834d0db6) (w 0x67c3b4881711c6 0x205a51ac16b033a 0x2af41948b4b17fa 0x47426e83cb00be)) (q (w 0x2be422089f717d2 0x14d424c816b06ca 0x5443c584b5103a 0x12643c58a350f92) (w 0xfa43af88291512 0x207c6008be1105a 0x2f8427a880b0006 0x19aa001c003103e))) (q (q (w 0x13ec1b7475f8a36 0x63c3b444fb89fe 0x5943f4878b0106 0x5ac40e87c902c6) (w 0x12c37a89a489ff 0x1bd61c284948097 0x7da405cbf90b21 0x170c3334a358066)) (q (w 0x15e451a85769513 0x12540368bbe946b 0x12cc1b74ae982d2 0x16642bb4b198972) (w 0x2cde08482ea9643 0x2cf62bb83ad1705 0x239e23a83dd11cd 0x2f5a297c52f09ad)))) (q (q (q (w 0x4540ab4b3f8582 0x18f45fa4b41815e 0xc0c3234b438b06 0x1ac05c4b478c52) (w 0x2d364a683489697 0x4045a8c2a505c5 0x2dee163862c96eb 0x300a5bec59b16c9)) (q (w 0xf5c5b54bbf86ce 0x72c3164be587aa 0xc245944bef8b4e 0xcfc1a08bd697eb) (w 0x300e1d7848e97f3 0x19aa603c4570c2d 0x62c40b4c198bae 0x2fe45eb87ab0676))) (q (q (w 0x3b40a9433b8582 0xf8c1ec84d6983f 0x30be27e8b889847 0x2e2420785b916b9) (w 0xedc2c9899d1052 0x2d7624c88230b06 0x12fa61cc0e7092d 0xf2c26f4c3b86ca)) (q (w 0xd941b584be987f 0x145c6118b18988f 0x25642964c4988a2 0x2d0c3d58741066e) (w 0x166c4148bf9081e 0xcde24c86430b26 0x26725a1c3dd06dd 0x1c4422885171806))))) (q (q (q (q (w 0xa8c3094bf99046 0x31246174c038c42 0x2fd45714c2f9632 0xaec1538815059a) (w 0x19aa15dc2e50532 0x1f2456b851b0aea 0x1e2c07880ef102a 0x184c220848101ce)) (q (w 0x1b4c4c682bb0c22 0x187424c87210e2a 0x31264118c2f103a 0x191c6248c2b0a51) (w 0x187424c881f16ba 0x2d760018c0117c2 0x26341668bd90901 0x6441a486d912ee))) (q (q (w 0x2fd4184878b102a 0xb045f58bd7102e 0x8f419b864705ca 0x207c5ae84e31712) (w 0x30bc40e861d0932 0x208c0018c0117c2 0x170c4728828866f 0x26741b785b31712)) (q (w 0x191c2c183b70ac6 0x1b4c4af872b0576 0x11b423f870f0e16 0xdd430786110882) (w 0x207419b88250a96 0x2f8430e8827185e 0xc60088230932 0x146c0b242bb903e)))) (q (q (q (w 0x1f2440bc12f066f 0x5ac0c5817f0f56 0xd245ce8bd6904f 0x1c84370833b0582) (w 0x20745a782e50a4e 0x2b8440f840f17f2 0xaec30e86450c92 0xcee0018be11802)) (q (w 0x2e22571c2c115c5 0x26745a7c36f0b86 0x16742a5860f089a 0x208c19d88290b26) (w 0xaec5f0861d0c8a 0x2cfa19dc0031802 0xcec2718b89047a 0x2f8430e8ae10c92))) (q (q (w 0xaee0018c010576 0x42a19dc2a716d9 0x13d429f4b3f800a 0x12f430e8645076a) (w 0xaec0018c0102a2 0x143c15d400397c2 0x6540b240038006 0x84c2d342bb8122)) (q (w 0x17441c4857696bb 0x2443f48166973b 0x1f2427f8769166a 0x13fe0b58179031e) (w 0x1da4095809102c9 0x6140c787c90f56 0x1eae3c5816b02f2 0x14ba27fc47d09fd))))))))) (q (q (q (q (q (q (q (q (w 0x13fc3c547e98786 0xe2c48d8494966b 0xd9c3138aa29237 0x2fae238836e97b3) (w 0x2fd6046808713d1 0x2fca586c0031619 0x2ee41b74bf38946 0x2fe61b587e89773)) (q (w 0xdba615c3b50c89 0x192a606c99d181a 0x4845e4464b85ca 0x2d8c4134bc982aa) (w 0x2d8e38e85e2904f 0xde2624c4fb09b9 0x8e240847f0046 0x14a2625c0570805))) (q (q (w 0x240c29447ab8f56 0x2cd659a85289207 0x313613782730cf9 0x183a627c0fb02ad) (w 0x2bf42a58c5188a2 0x2f8430e80031036 0x26c2629cc01105a 0x3ec3e48a5f94be)) (q (w 0x120407382a7102a 0x183c308844101ba 0x1c544c68b0d0a96 0x315630e80031036) (w 0x29aa62bc3d714fd 0x207462a8529104e 0x206c4168be118a6 0x209e600881f0006)))) (q (q (q (w 0xf243e484ff15d9 0x206c5f181070f16 0x183a27fc0e70006 0x23e448586190a96) (w 0x2cd441288290e32 0x29ae001881b08a2 0x11041538b290901 0x242c30c860f0c22)) (q (w 0x1c5438c898d11f2 0x20742a587ab15db 0x209c586882514d6 0x300440f80031036) (w 0x187c30747ab9052 0x115c09d84e0904f 0x19245708ae294d7 0x30044168be10c3a))) (q (q (w 0x1eac5a287ab0932 0xf642f847ab903e 0x28a620e8a2895c7 0x124a540c4231501) (w 0x2a343d54b0d88aa 0x17e23d5c0031036 0xf642d44a8d8422 0x2b8e5718b6e8b53)) (q (w 0xc822d4c5a91509 0xc6c26d4a858556 0x188c22686151653 0x2cd61948b8e8c2b) (w 0x1eac00185191035 0x177c38e852c8f57 0x2e3e250852c968b 0x19aa504c3711411))))) (q (q (q (q (w 0x35c5da4be38a3a 0x314e1c4851d092a 0x315606d80d31625 0x24662bb83b71231) (w 0x30525c6cb8d0a59 0x2c8262cc36b0b86 0x2bf2590c5d106fe 0x14643354c5b8a32)) (q (w 0x317e001881b18bb 0x1014630c409165d 0x27a408280290f92 0xe245898c5501ce) (w 0x285262ac11d0ba2 0x1f2440a81531202 0x125c08280e709fe 0x186406c837d13d2))) (q (q (w 0x30c43078617098e 0x4743c58c550a96 0x30bc2a484db105a 0x208c38884510932) (w 0x30043d584e3103e 0xc40d851917c2 0xc62d881a89ff 0x2b4c38e85e48e23)) (q (w 0xc6c4b5471d8832 0x199c308823d0b8e 0x2052480c0031036 0x2bcc08e8139187a) (w 0x200c59a49e989b6 0xdc41ff83c909aa 0x110422b875917ea 0x1da4370892713d2)))) (q (q (q (w 0x14b456987550812 0x18744168aed1216 0x173441489010c32 0x20945ad8c5f0a96) (w 0x146427f881d0e22 0xc40d8be11802 0xf3c3d584e3103e 0x3f40b143cf903e)) (q (w 0x1c4607882ce89ff 0x2a4425b84f30a5d 0x11441be848e8eb3 0x1f240738a5e8ed3) (w 0x110422b89f70902 0x1d34493898d13d2 0x240430c890b0eaa 0x1734412854b1052))) (q (q (w 0x20b440e8c5f0ba2 0x30040a884bd096a 0x14fc2a1849902d6 0x144c4ba8be109ea) (w 0xc40d83cf177e 0x18a432440039046 0x150c25e896882a3 0x3b457d43cf8a8a)) (q (w 0x206e20d8a908f57 0x17c240fc30d0c99 0x208e2e186670c7a 0x191c412c4770c59) (w 0x10645b18ad29053 0xbc06b81b6905b 0x96c0f9854a9203 0x27de082816893d3)))))) (q (q (q (q (q (w 0x2b4252fc18d0f19 0x129c3c64aed89da 0xbf44234b35908e 0x2d8e0c2878c96b7) (w 0x247a5dfc1830f19 0xe2c24a8be188da 0xbf461a4bf593c6 0x14141b74c01895e)) (q (w 0x30f629f8c358a12 0x7024ebc43113ad 0x138262ac26104ca 0xaf41904c5f8272) (w 0x3c00687ec98c7 0x183a632c009107a 0x96a633c47708da 0x79c2bf4c698116))) (q (q (w 0x31b6077878c98d7 0x31be58a81fd04b9 0x277a53dc47514f5 0xa1c12d49df81de) (w 0x4a40cc816498e3 0x138c2944c738a2a 0x31de55f84c298eb 0x13124e5c9cb07dd)) (q (w 0x3192260c4c106ce 0x10a42a144c5907a 0x9a42c288fa98cb 0x31e610781fc91f7) (w 0x1fb263dc8f91215 0x301a63ec08d010e 0x1842603c7ed126e 0xd4a63fc2a30c42)))) (q (q (q (w 0x79c12b4c818336 0x321611a85f69907 0x1a2643c00b0221 0xdba034c14b0476) (w 0xa72644c96b06fe 0x228a645c2b50d8e 0x136a646c651054e 0x2fbc5514c8f933a)) (q (w 0xafc1564a95952a 0x123c480849497df 0x1b0e36182469923 0xd0a541c0ff1505) (w 0x325611a8c93857a 0xc8264bc05f09b9 0x25fc1a64c9985b2 0x326e08287fa92ff))) (q (q (w 0x2d0a64ec0d50375 0x2d0e27084dd08de 0x185a4e3c0ff138d 0xafc30b4c9f88a2) (w 0x134a650c4510c1e 0x7c41704ca3844e 0x6e40db825c994b 0x25fe177897e994f)) (q (w 0x15dc2c0820f03ed 0x278c23684949953 0x17444fc4cab8716 0x32b607f816293f3) (w 0x32be3ca80ff0f11 0x1e22658c3890b01 0xeac5a14cb385de 0x59265ac4070806))))) (q (q (q (q (w 0xe0c1b74cb7826e 0xb4410e8a9a9973 0x27c445d4cbb8486 0x15645ce88aa997b) (w 0x9a45e04cbf8aae 0x1aee35d82429783 0x33061db83af0929 0x2b841608351061d)) (q (w 0x198c5bd4cc38c92 0x124c0168a6c96f7 0xb42c04a6d892e 0x18f43334cc58056) (w 0x267426e83d9182a 0x7542be8cc106de 0xbae175802d0056 0x331e09980d702d1))) (q (q (w 0x3326095850109b9 0x332e08180fd12a9 0x19aa643c005190d 0x11bc26e4ccd87ee) (w 0xf24667cb9b08b2 0x242e30c890a99a3 0x1602669c46f08b1 0x76c44e4cd583aa)) (q (w 0x17341c08a4e99af 0xdbc2268c8e949f 0x2dbc1d7840499b3 0x25d266dc5cd0846) (w 0x27e266ec5450a0a 0xebc1cb4cdf813a 0x338e1d6839699c3 0x17c2672c61d15a9)))) (q (q (q (w 0x33a62e68ce78b3a 0x1d925ccc4131731 0x1dc2675c0770102 0x33ae67587d100e6) (w 0xfc2676c50f097d 0x104c2f24cef86ea 0x2d162078b4499e3 0x14b266bccd71071)) (q (w 0x33ce20789cb9396 0x120267ac37513bd 0x76c4bf4cf781f6 0x1db267dc26919f3) (w 0x33f642887cd02fa 0x23da67fc4ed0a51 0x8443234d0181da 0x341607d8afa9a07))) (q (q (w 0x1f443e68c1d1761 0x30763e987df0fb6 0x1f32683c40f07dd 0x158a684c84d0102) (w 0x2634393847f0c06 0x24375460386ea 0x22685c8b7001a 0x1ea2686c27d04ee)) (q (w 0x7f2687c27d04ee 0x344612c82550ba6 0x240dc81b704ad 0x175457c4d13801a) (w 0x3c6894d158cd2 0x2400686d69a27 0x345e3ec800f0fb2 0x2468cc00f0fe1))))))) (q (q (q (q (q (q (w 0x346e42a8223044e 0x2154004800d1a31 0x1844557893c9a33 0x347604d87f0927b) (w 0x282a68fc5cf04ad 0xf7e2f985f907be 0x348604a809b038d 0x18e268ec0951a39)) (q (w 0x4d43f849039206 0x310c1c94d238262 0x215c1ba884e9a4b 0x84410682569a4f) (w 0x34ae1b885809a53 0x952696c23d0ccd 0x2202697c211041a 0x1842698c4110832))) (q (q (w 0x2ac42fc4d338a9a 0x63c20c89049a6b 0x34e637b83ee9a6f 0x32b269dc5d314dd) (w 0x147c4e34cad824a 0x23c04a8010938f 0x26c0b44d3d8136 0x350628f8d3f820a)) (q (w 0x6e42298a011505 0x89c28f81391a82 0x2a0e0f782e29403 0x3506185830d0011) (w 0x26da6a1c3d91515 0x351608380830112 0x20d26a3c5cb0a95 0x6043b54d4986ea)))) (q (q (q (w 0x35362e8854a9a97 0x27fa6a7c20d04b5 0x28ee005851b1476 0x42a6a8c30d06a5) (w 0x96a6a9c49316ae 0x7946344d5583e6 0x356604582549aaf 0xdba6adc27f03ca)) (q (w 0x96a6aec42f086a 0x19a46afc029005e 0xb8416e8c9d1ac3 0x359632987dc9ac7) (w 0x191c32483b7140d 0xd9c503864c9acf 0x281e6b3862d08ee 0x661d380190071))) (q (q (w 0x1b5a6b4c4af0f0d 0x14aa6b5c087011a 0x16142f04d6d881e 0xa4c68b4d6f84d2) (w 0x172c52b4d71851a 0x164c2e585f294af 0x35d62878af89ae7 0x1f826bbc59d1339)) (q (w 0x8442fd4d798caa 0x12f4562864d0cbe 0x195c3ec8969139e 0x35e232fc59f0bb2) (w 0x35e63ee89cf8c3a 0x1b4c3884d7b95c2 0x1f6c39087d303b6 0x172c2948b190f92))))) (q (q (q (q (w 0x17e40c885c30b9e 0x1f343c387cb0bf6 0xb9418683090422 0x197c3ea84e30b3e) (w 0x197e3ec88e70932 0x1f7432f89cf0c8d 0x1f7232fc59f1af6 0x1e1a388c7e10caa)) (q (w 0x2ac429f47c98322 0x19a42e68af8939f 0x14b422084090bf2 0x1b7c4c6895917e6) (w 0x1f4c0c883490db2 0x2c643e687870f96 0xb9418683090422 0x1f6433386470b86))) (q (q (w 0x197c6bc84990b3e 0xccc0d483ce9af3 0x208c1948d710cd2 0x2a4421685c30bf6) (w 0x167c3ec8d790faa 0x19a469a465f8cbe 0x197c6bd4d71939e 0xdba32fc32d1a2e)) (q (w 0x97c47a4d79886e 0x2e462888b9091eb 0x16aa6bdc12f09b5 0x190e3218217076e) (w 0x35f63d381850f0d 0x96a6bfc59b0af1 0x294a6c0c5790426 0xb4c3264a53894e)))) (q (q (q (w 0x1002169c5991886 0x17e21ffc3ff0cd2 0xc1c16e44018b9a 0x36161da85aa9b07) (w 0x24b26c3c3070c99 0x128c452492d8942 0x22226c4c92d0f46 0xf544924917922e)) (q (w 0x245c44b4d8b8a5e 0x128c43a49179b12 0xf1c26c4d8d8f26 0xebc1ca4d8f89e6) (w 0x128c3ce4d91891e 0x128c4514d93913e 0x15c12b4d958f42 0x10e46754d9784b6))) (q (q (w 0x3c43c34d99884e 0x84c107825a9b37 0x4d409889b69b3b 0x336a6cfc1071272) (w 0x167c1ef4cdb86ca 0x307e0b68c1e9b43 0x3504006800f0e3d 0x368e186830b115e)) (q (w 0x369624783af0c99 0x2c126d3c09513d9 0x193448b4da986ea 0x79c6894dab8932) (w 0x19aa6d6c5570a96 0x138c26d4daf8ba6 0xd541b9880a9b63 0x64c3ea480b8aa2)))))) (q (q (q (q (q (w 0x131249ac9350eca 0x251a6d9c289051e 0x2a2c2a24db589ee 0x36e604088349b6f) (w 0x14b2636cc6d106d 0x12d453d4dbb881e 0x1cfe11c873e9b7b 0x17225bdc47b16f5)) (q (w 0x145c4b645c98ab6 0x2ede2e58bb692db 0x24e2665c1071995 0x24d467e49398a3e) (w 0x332628d8cc8926b 0x6266fc52119bd 0x2446b540198402 0x2ed628e8bb48403))) (q (q (w 0x27625d1c6231745 0x148415d49d98b96 0x2a0628e8a808577 0x322a3d4c00f0f51) (w 0x146c6634c8b8c02 0x33a62118ce8998f 0x320a655c51d1955 0x143c6c74c838ba6)) (q (w 0x32c62e88cb099fb 0x246a541c1091505 0x14743b4491b8a3a 0x34ee3348d3a8ed3) (w 0x2e2a6b5c4b91b49 0xdb45ec4b8b93d6 0x2e7e2518b9e97b3 0x359a637c5d518dd)))) (q (q (q (w 0x62c5764d6793e2 0x28ee0998a3a95db 0x202a6c7c1c91b41 0xd943e3480b86ea) (w 0x27a62a689e88f8f 0x32d230ac4f90c29 0x15442c34cb58a32 0x36962e7866a8b0f)) (q (w 0x2ba23acc4bb0eb1 0xa41754ae98a3e 0x29c00280a885d7 0x43c0038112814f) (w 0x43e2e68a808153 0x328a089c5d51a75 0x147c6cf4a818016 0x1f1e28c87c69947))) (q (q (w 0x2fd2600c1911801 0x143c3ac4bf58a3a 0xbae28b82ea8eb3 0xdd4208807707e1) (w 0xca4191862e9a77 0x2abc31786109b3f 0x305e0148c169b7f 0x1e0a6e0c9590a51)) (q (w 0x1eca6e1c8870822 0x2f5a6e2c7630822 0x17ca5ebc3050602 0x23226e3c5590ab6) (w 0x13fa6e4c88706ea 0x7c46b34125824a 0x6143d74dcb85c2 0x15e462185aa9b9b))))) (q (q (q (q (w 0x296e28a8a5a8b57 0x310e464858511b9 0x293a6e7c5750c21 0xb1c3234dd1813a) (w 0x175404f866e9ba7 0x375e0c787869bab 0x376632382bf05bd 0x376e462858511b1)) (q (w 0x346eec00f194d 0x377e13b827d1a1a 0x24006800f0e25 0x34942c04de19176) (w 0x75430684e09a4b 0x37962878dae9bc7 0x13726f3c0d30215 0xf9c0354de98a1e))) (q (q (w 0xc941918d1287cf 0x37b6153893c9bd7 0x37be6df81eb0a95 0x1e1a6f8c2a7144a) (w 0x82c5124df3894e 0x24a40574df58676 0x3400781bc9253 0x1ea26fbc5570012)) (q (w 0x3c0db4df9853e 0x18b26fec00d1bf7 0x104c4414dff88e2 0x36bc2a54e018efe) (w 0x381659a88369c07 0x271254ac47b1529 0x14642704e078baa 0x382e2288b569c13)))) (q (q (q (w 0x3836090811f0cf5 0x1372707c50f09c1 0x27d453b4e11825e 0xc841978df89c27) (w 0xa241478df89c2b 0x289401782de9c2f 0x37e416f4e19854e 0x43270dc02f03d2)) (q (w 0xeb453f4e1d896e 0xb8253fc493092e 0x193270fc02b0052 0x18b2710c3b50766) (w 0x972316c2a7053e 0x9ac3b24e2383de 0x389e2208db09c4b 0xb7c17081eb1bf1))) (q (q (w 0x38ae0f58d249c53 0x1f92244c4890219 0x20a46c34d659aca 0x1f42716c59f1053) (w 0xdd40644e2f86ea 0x38c61948d648193 0x38ce32388250c99 0x244271ac30d0b36)) (q (w 0x244617b84a701e2 0x2b524e2c5d11389 0x14641c94e37858e 0x17c53a4e398a2e) (w 0x414657405b80b6 0x3c3c44caf88fa 0x1e640048799001a 0x38f639486129c77)))))))) (q (q (q (q (q (q (q (w 0x3c00680090e3d 0x240dc4e3f915e 0x37dc6df4e41801e 0x1fd2721c307060a) (w 0x21ec007800d0012 0x21f40ed88349c8b 0x195429488a29c8f 0x342c32a8e3e9c93)) (q (w 0x18743234e4b801e 0x1d5e1ba87569c9b 0x392e3d489c11c95 0x220a727c5cf0005) (w 0x3b43ca4e5180ee 0x243fd4e5381f6 0x1d8272ac00d001e 0x31b272bc189030a))) (q (q (w 0x5e43ba4c6d9ca6 0x340084e5382ea 0x395644d8e549cb3 0x342a72dc2f70f39) (w 0x76c4f74d0b801e 0x211c0ed88c69cbb 0x398621584009cbf 0x11445778a7f09b5)) (q (w 0xedc4b64e638a2e 0xecc4b64e65875e 0xf246c84e678756 0x184c2b680d50376) (w 0x11ec5078e0b12da 0x29d4732836f18ae 0x145c26d8aef1cc6 0x2044874e6988a2)))) (q (q (q (w 0x2041f94e6b9ada 0x39be07d82ce9cdb 0x24ec2b286191569 0x23e433f8a790c6e) (w 0x39c60148162956b 0x1e5a739c2690695 0x5dc1a44e7582ee 0x166c40f4e7785de)) (q (w 0x39ee04089ee9cf3 0x23da73ec51910ed 0x1d2273fc26700e6 0x156432246c98d92) (w 0x238c42d47498aba 0xa9c30948e394c6 0xbbc51e8bc094c7 0x3a0e06a84929d03))) (q (q (w 0x2a4a742c54d0451 0x79412d4a93839e 0x3a2603981549d0f 0x3a2e28a819f02c9) (w 0x1f4a746c9c11131 0xbf46104e8f80e6 0x9e413f87f89d23 0x13a427286ee9d27)) (q (w 0x2cee2558b3a89cb 0x90c122801d03c1 0x3a560478c7283c3 0x3a5e2bc8d9d0b55) (w 0x1e5274ccc6d0fa5 0x39c0a94e9b82ee 0x3a7e22b8a429d3b 0x592506ca0d1111))))) (q (q (q (q (w 0x2144f6408f811e 0x3a8604c825893db 0x1ed2692ccc51a49 0x49c5594ea389da) (w 0x3a9e1e489009d4b 0x3aa604383c90805 0x35fa755c5930c8d 0x9ec3fc4d7f83ce)) (q (w 0x10a42a24ead8502 0x113426d4eaf8a26 0x15042828d5c9d63 0x9d467845058a8a) (w 0x3ace0c6879499e3 0x2ac275ac1830f29 0x1b412d4eb796b2 0x1f1e20d87c69d73))) (q (q (w 0x143c1b584f30fd1 0x3aee0eb82548fd3 0x3af6310830b0c91 0x19b251eca3d1ced) (w 0xac63c4ebf81ee 0x3b064ba853e98f3 0x28fa761c5c31521 0x143c26d4ec585de)) (q (w 0x3b2620789049d8f 0x1e52509c8f91425 0xa547304ecb9286 0x3b2e0408eca9cc3) (w 0x151275fc0f31d7d 0x14245484ecd9522 0x28a2284c5430a8a 0x1d1430d4ecf8c4e)))) (q (q (q (w 0x1f403c86789da3 0x67421c854280f3 0x31960d38c649da7 0x3b564278a19106d) (w 0x91276bc1d50af9 0x24f416f4ed99262 0x35e62188d78927b 0x327276dc6531121)) (q (w 0x329416e8d971abe 0xafc5034ca583e2 0x365c6b142bf9ace 0x39341db8b5c9ac7) (w 0x10dc52b4b5d934e 0x18ec232861a94af 0x10dc2fc44658c6e 0xb0416e4edd8b2a))) (q (q (w 0x1e462a4edf857a 0x3b86526866698ab 0x1dca771c4711ae9 0x3a6c3e94ee5833a) (w 0x3ace759884e9d37 0xc1c2c9828516d9 0x258e4b1829c9dcf 0x358a487c90f0a59)) (q (w 0x6dc1714ee983de 0x37e40078009001a 0x128420888849dd7 0xd0a776c5290a56) (w 0x48a777c3210466 0x922339c6730d3a 0x87434ec1571262 0xb7c19081d701ce)))))) (q (q (q (q (q (w 0x1a7c382493185ba 0x48e06684470246 0xd661aa83590909 0x75c120825b0005) (w 0x258a34fc25f00da 0x17e2382c1b30196 0x146443f49638b3e 0x355604f8d549de3)) (q (w 0xef44c685c109bd 0x17062968b1d0e2a 0x2c8e07d8b2316e1 0x253a779c0991629) (w 0x249c5b84ef580e6 0x194c32888cc9def 0x3bee1ba8a2c9df3 0xa77ec2e70ce9))) (q (q (w 0x146c3d34eff948e 0x8d46b94f0189da 0x10345824f03847a 0x972782c373093e) (w 0xb45674f07813e 0x3c2e1338ef49e13 0x3bb429484a10f01 0x1f046e28b8e9ddb)) (q (w 0x23746e18b8e9b8b 0x370e7768dc509da 0x371641f85931085 0x1df26d0c2911b41) (w 0x1df66988771081e 0x14a420c84a111a9 0x194c44f4d318a56 0x3c362cd857e9ddb)))) (q (q (q (w 0x18b2787c6531091 0x3c451f4f1188f6 0xedc25f4f1385de 0x3c56324864708ea) (w 0x10ac2cf82930bf1 0x88c13c82589e2f 0x3c6e0788e809e33 0x1e326dccdb90f95)) (q (w 0x1e3a5adca2316b6 0x366a533ca2314ce 0x55a6cdc47d18da 0x3c7e0778f1d8102) (w 0x3c8613f81e304b5 0x3952720c00d1c81 0x1ea2791c331065a 0x1c12792c28d0526))) (q (q (w 0x27ac45b4f27856a 0x21fc32a888293d7 0x342e45b8d0a9e53 0x1dc50d4f2b8caa) (w 0x19544694f2d84ce 0x2d9a798c8cb1e5f 0x6dc16e4b6784d2 0x3cd6004800d1e67)) (q (w 0x3cde42680770ed9 0x22ba498c0811261 0x19544674f398caa 0x17fc4624f3b91b2) (w 0x18d4241848106ea 0x1aa43904f3d8942 0x35b44ad892e8d53 0x1ea472083209e7f))))) (q (q (q (q (w 0x13ac27386ee9e83 0x3d16271852a9e87 0x19da7a3c67b1e85 0x1a243464f49819e) (w 0x75c17282e08d13 0x1932346c247069a 0x7ac5124f4b8b26 0x25f64be8e6e9e9b)) (q (w 0x2bfa7a7c6211025 0x37e45b64f518cb2 0x3d56196800c9ea7 0x3d5e09e813b0fe9) (w 0x3966004800f1cb1 0x3d0619683311e81 0x3cca79ac7a91e69 0x19a44eb4f338376))) (q (q (w 0x3d6603380b693af 0x15e2316c62d0c91 0x3d6e3348217041a 0x3d7628c851b0fa1) (w 0x1f2a692c6691a49 0x16dc1f74f5f8a36 0x152c0fa81bc9ec3 0x3d9632988ca9ec7)) (q (w 0x16ec4404f6791ae 0x239c0a54f6990fe 0x20d417888849ed7 0x13141788de09edb) (w 0x2400786f09edf 0x13c1f34f71801a 0xf9e2fb80bf017a 0x34004800f0dd9)))) (q (q (q (w 0x17dc146876c9ee7 0xa3633484090822 0x191a7bac29905a1 0x75c6954f778c42) (w 0x3de628b884e9a57 0x191a221c4430dc9 0x5cc3d74f7b8c12 0x216c2e2828c9efb)) (q (w 0x8c4720428d881e 0x3e0632a88909eff 0x19544684f83912a 0xc841928e409f0b) (w 0x1bdc7b082449f0f 0x3d8639087150d0a 0x91c0aa8e250fbd 0x1842712c685124e))) (q (q (w 0x3e2e15e8f89858e 0x3cd27c6c74314ed 0x9ac3b84f35801e 0xef45ed4f8f9102) (w 0x3e4e2768d6c9f23 0x3e563cf819110b5 0x3e5e0bf81790f1d 0x1e123e4c17f0f91)) (q (w 0x35f66be817902e6 0x22127b9c8b31ee5 0x2d027ccc793095e 0x3de25a0c9270d2a) (w 0x3e764938f9b9e3e 0x195442c4f9f8e42 0x29827d1c85d1f43 0x29863348409081e))))))) (q (q (q (q (q (q (w 0x16841b7845b09dd 0x1db41498a6113ae 0x103c208840d10b6 0x195c29685290816) (w 0x214c4258855109a 0x3de2277c7cd1f2e 0x1c8427789d78946 0xd0419f8d191f3a)) (q (w 0x3e5c3c7884d027e 0xcfe28c83290f9a 0x3e7c1a0c9d70a59 0xa367cb878f051a) (w 0xf9a0a8c30302a1 0x1db41498a610432 0x1024207841110b6 0xcb468c83410cd2))) (q (q (w 0xa347cd86a10e2a 0x1e3c7cb833f0356 0x146419487cd109a 0x1ddc72c428d8a46) (w 0x1e140c78762867f 0x146c14643419cae 0xf9e2c28856851b 0x1f92277c51710e9)) (q (w 0x245a4ebc7a51e3e 0x2262530c5230a2e 0x1e1272bc5171d46 0x275c2768f011e3e) (w 0x3a8e27687c09cb3 0x3c063d984ed110d 0x1ef27bcc07302ad 0x22627cdc8d709da)))) (q (q (q (w 0x23727cec7a50946 0x194c3ce4ea39d46 0x1e4c07784ee9f3f 0x13be0aa81530102) (w 0x3e966c68f010a51 0x3e4e3c28f930f3d 0x128c4498e571ad9 0x22da7c9cf9d1f26)) (q (w 0x37dc2ae8ad50ca2 0xc8c1928f351026 0x3ea63288d0a9f4f 0xc944098df71bda) (w 0x3e9e7d38301060e 0x258e334829112c5 0x3eae14781a106a5 0x82c1098a251051))) (q (q (w 0x3e6a7d6c3050396 0x14b4207840912c6 0x3c024b1cfa50a52 0x221a72cce571cb2) (w 0x15924ebc89913ae 0x151c32e82430bb6 0x185c43e8619043a 0x75c0f58d670642)) (q (w 0x120451282a70882 0x21d4440888301de 0xafc17045db8f26 0x55c15380e71c6a) (w 0x19442ed80811262 0x4746d08e5913ae 0x2634393875b09de 0x1c5438b8685124e))))) (q (q (q (q (w 0x73433489630e42 0x72c1938e31060a 0x176e28b8fa70392 0x3e4c04086a905c1) (w 0x36ac6c6820f0b3e 0x38c418285170bb6 0x176e2918fa7064e 0x19760e486691b41)) (q (w 0x3cf22edc5190bb5 0x165c1708a2501ce 0x19a46148583041e 0x23e43848f9b060a) (w 0x39642048dc30d46 0x14b42078e571d46 0x3e9c1938fa50a52 0x176e2ed8a610a2e))) (q (q (w 0xa9c44a8f1f0f41 0x194c328887f1262 0x47428b89d7060a 0x176c390892709de) (w 0x13be28c8fa71c62 0x1d822edc17d1bad 0x176e2ed876502f2 0xc142778d7d1f56)) (q (w 0x3da444344ef9f4e 0x5741928e288d53 0xb7c1538a068e2f 0x35440ae871705c2) (w 0x7340e5865d1f5a 0x146c277465d860a 0x2184329885889df 0xa3614684ef0e2f)))) (q (q (q (w 0xb7416f81f50219 0x32f43d444ef96da 0x24c63d489c08eb7 0x269c63385a3097d) (w 0xa8400749639c9a 0xcec19284ef0aea 0xc1c4f882a7144a 0x34c40142a18cd6)) (q (w 0x386416f810d0016 0xa456b44ef854e 0x36fc1928df693af 0x33d26d0c32314c3) (w 0x3e1446d4dab8102 0x15d430b48db9df2 0x3dea6ebcd831b87 0x15c44b64e358ad6))) (q (q (w 0x122c2be4e579b0e 0x314472b863d05b2 0x375e2288dd71c6a 0x2e2a6e1cdc305b9) (w 0x47415b4e5798ce 0x3a8e48c84949cb3 0x37be0e58def16fd 0x2db2721c3011c85)) (q (w 0xa9c18382a11bae 0xa9c1918a610cd6 0x29862ba854a8543 0xb7c56b83071bda) (w 0x19ac1508dd7854e 0x2bcc22884ee8543 0xc145bf81eb0a96 0xa3411f82a70542)))))) (q (q (q (q (q (w 0x3ea440942a1868a 0xc1c6ec882889df 0x220c208877e9bb3 0xe2465f8ea29e03) (w 0x2ed475389669d47 0x32fc5ce89191b0a 0x24662d5855f0712 0x105420b84a90ddd)) (q (w 0x32fe2af8ea2882f 0x3d4a6c2c3d909b9 0x3a8e18389f1064a 0x243a150c2a111b5) (w 0x15f2487c081081e 0x72c71646438c86 0x104469c4e2d860a 0xe2424a4d398e2a))) (q (q (w 0x340048dfa9d4f 0xa8619482a09bf7 0x125a79ec23f0bad 0x359a1e0c4930782) (w 0x174448f4f538c3a 0x165c1ef4f7b8712 0x3e4e0e482911f0b 0x103c29686030e29)) (q (w 0xc42458ace8c07 0x3e962c98d869f37 0x161420c826b0bc9 0x3eae135871c9f4f) (w 0x24027d7cf9f0f49 0xc941918dc3001a 0xa9c16f8cbd0cd6 0x36fa6e1ca2503d6)))) (q (q (q (w 0x289433583230aea 0x37bc6d04fb1854e 0x84c2bc4da1854e 0x2504122457983d6) (w 0x3dc63dc8f709283 0x3ece3d086550f39 0x224a7dac3c91e65 0x22427dbc79f0946)) (q (w 0x166425f4fb99b26 0x32de0418cb69f77 0x1c7a7dec10317fd 0x17ea7dfc9610ca6) (w 0x12fc1b28e211416 0x360c6fa859f0d4e 0x41c1838ea3064a 0x351c6eb8dbf155e))) (q (q (w 0xa9c3358b0f0646 0x375e728877e9417 0x3742705c5171c15 0x8fc4714dd18a42) (w 0x39462ac8e6891c7 0x366a59cc5cb1671 0x174c4a44d9b8592 0x39a62e58edc9293)) (q (w 0x3192751c5151da5 0x17547834c658a26 0x3b762e68f169da7 0x3a92774c6691dd1) (w 0x146c65b4ea5832a 0x32962e98ca4996f 0x358a773c59f1dcd 0xca47164d638cd2))))) (q (q (q (q (w 0x3c1e28e8f7a9c5b 0x38f26d6c54d1b59 0x5ec7854e3d8556 0x39fe0bd8e7e9e17) (w 0x32fa414c3071051 0x27c45034cbf8a3a 0x37c60e58df0940f 0x2d0215fc9f1057d)) (q (w 0x65c40b4b4182ea 0x2f1e3118bc69e2f 0xd141468a0b11b5 0x282e1508523047e) (w 0x333a7bdc41107dd 0xffc2eb4fc180b2 0xeb47108f3300be 0x370c6b3861f097e))) (q (q (w 0x289470c86310d4e 0x19ac15383250642 0x3ec42a58dbe9acf 0x56c0ac83231ace) (w 0xd4415382df17be 0xd141468a0b11b6 0x5661508523047e 0x282e08180fd0371)) (q (w 0x1164237836b1041 0x6ec190482193fe 0x13fc0148fc11416 0x56409c816502c6) (w 0x2f7e1a2828d0542 0x18c46e18df506a5 0xa3411f8bdf1b42 0x390a0acc159068a)))) (q (q (q (w 0x2f7c153828d864a 0xa3416f415982b2 0x56408388db054e 0xa8619481598542) (w 0xeea5efcfb509b9 0x114460b4d6786e2 0x37d677688a69b87 0x195444f4e218542)) (q (w 0x38bc3ed4e439146 0x3bb6329877a9c5f 0x129c3d24fb18f06 0x236a7e2c8dd1f87) (w 0x3b6c44c4da19b42 0x36861948da09db7 0x1fea7e3c32911b5 0x2eac2614fc99d4a))) (q (q (w 0x5d43b14bab8a8a 0x2c4658887869f97 0x3f363f2816d0f85 0x3f3e19283231bc1) (w 0x3f4619283231a15 0x3f2e588816d1f95 0x3400781b71b05 0xc8c7d6875b0012)) (q (w 0x8d418389f10c62 0x3f4e2098cee9f5b 0x1e727eac35910c9 0x150a7ebc891094e) (w 0x13d44c24fd989ea 0x3f7613e80029fb7 0x1e6a7efc2a50375 0xa7f0c88f094e)))))))))) (q (q (q (q (q (q (w 0x128444c4fe3994a 0x5b43db4fe5914e 0x3fa609c8a5a9fcf 0x2fc27f5c31b09b9) (w 0x10643b04bf186e2 0x112c1ca4fed895e 0x12d473385449fdf 0x32fc10789189fe3)) (q (w 0x24662e88b9d1962 0x1efa5cec45109ad 0x1e8a65fc7a102da 0x1d9c5b64ff382da) (w 0x1e9c0c087648ecf 0x345a588cfcb1622 0xa2471d8f7102da 0x128472a42899622))) (q (q (w 0x228271dc7f91bc2 0x3f2e46a88930942 0x2c127fac3051a25 0x3fe61ba8ff7881e) (w 0x39027fdc17d15a5 0x4044d94ffd8446 0x3ffe17e88fa9367 0x1ba43f886ed0f12)) (q (w 0x3e5c3e487cca003 0x63e0c7876ca007 0x51605e81450171 0x23e449783e70c75) (w 0x14b439087190dc2 0x34740c98d3c87cf 0x40160c887889a7b 0x594803c1351a46)))) (q (q (q (w 0x2724801816b1a7a 0x36fa804c16b2006 0xa9c2a68d33058e 0x152c71b8dbea017) (w 0x264c56b500d854e 0x403446d4993854e 0x40461e485d6a01f 0x2aae15281011555)) (q (w 0x1372809c65915a1 0x152c02f8ad50cc6 0xcc47aa50158642 0xc841968d1a9eab) (w 0x89c09e8320a02f 0x405280dc2a72033 0x1fc47d19015854e 0xffa80ecd2301fa))) (q (q (w 0x1374246899d084a 0x407e04383c91c12 0x2174153805b0641 0x1fc4086813d1f42) (w 0xa940698ba49f43 0x3e8680e8fa10016 0x3e867d089931f45 0x4076152813b1749)) (q (w 0x36847d050218016 0xbf43b04fa1a01e 0x3eae2c288fb1f56 0x1e6c48a82fd07cd) (w 0x33443c949159f56 0x1e5400587a10c06 0x180e2c288fb05fa 0x103c66783c910f9))))) (q (q (q (q (w 0x180c3cd82fd07ce 0x2c6d08107202a 0x5a4041891487cf 0xc8078da107ce) (w 0xbf473f43e79f42 0x3eac3cd87790fb6 0x245635081568c07 0x9a420780810c66)) (q (w 0x334480f879299a3 0x23ec17e87990f0e 0x407c43e4fab81ce 0x3eac45587db19a2) (w 0x2c073810d0c06 0x23ec17e8fb28c07 0x231432a88c090fb 0x180c4c9887d1157))) (q (q (w 0x3e84807800307ce 0x180e1528ba487cf 0x403c6d083e72002 0x4ec80043e78006) (w 0xc6d083e7027a 0x18cc039891487cf 0x12bc1348fed0ec2 0x3e643cc901e90fb)) (q (w 0x41c3c3887d19a2 0x39c2578523122e 0xccc0d6487d827a 0x5a40b18083122b) (w 0xdf44b5836e99a3 0xfc437b863286fb 0xdf47cc840f0102 0x9a466887870892)))) (q (q (q (w 0xdc424984af0f32 0x12642918917092a 0x2aac3c4887d027a 0x36841f384af122e) (w 0x3e84001900f0a46 0x644199878486fb 0x3e84807837d0316 0xc8410e8a1a86fb)) (q (w 0x18ce79c88b687cf 0xdf480790151e61 0x1aee35d834a90fb 0x403c43e86030dd9) (w 0x4ec376460386fa 0xdf4301887d827a 0x180e17e87a086fb 0x137422084e308c1))) (q (q (w 0x63c3c7446189c2 0x2aae0b58ab3031f 0x26da79ccf7d0f99 0x3e8a665c1331996) (w 0x3df61138321054e 0x9d412a80850ec1 0x89c748834b04be 0x11242e38a4a9d23)) (q (w 0x3e6626e84db078e 0x35b425084e31f06 0x3a4436f89590a5a 0x78c7798f29081e) (w 0xa9c7be86331eaa 0x368411383210662 0x101a748c37d201e 0x112c3094f7d8baa)))))) (q (q (q (q (q (w 0x3a4609e8e909f43 0x6ec7d5c1b90641 0x70c0e383169fdb 0x78c72043179e66) (w 0x2b5406b855d16a2 0x30047d9500195e6 0x407e06b8a4309c6 0x407c16d82e51751)) (q (w 0x78c7d184a1054a 0x40047c186331c82 0xc84196854b0662 0x18ca5d4c585054a) (w 0xcc40f18e412002 0x2d44190832d0a96 0x231280fc101054a 0x230419886552002))) (q (q (w 0xa94190832d0a96 0x36847f6901f1752 0x2ea6748837d201e 0x407e37586550e3d) (w 0x3a445d4813b062d 0x5fc3d34ba99b42 0x136a748cf390316 0x40143f84f398a02)) (q (w 0x36848048ba8a00b 0xa9c7984ba986fa 0x408e11383212013 0x152c46590011e5d) (w 0xa9419683310642 0xdf480790230dda 0xdf65d4887d1752 0x40325d4c0951271)))) (q (q (q (w 0xc8279dcf3b202a 0xcb4800500f8452 0x194c32a88dd11b2 0x8cc807854b119e) (w 0x3cec38982a50642 0x4f43894f3b86fa 0x3cec1be813b201f 0x312e02f8c4a86fb)) (q (w 0xaa615487ff0c2d 0xa043ffc1e304ad 0x6ec5d24f3b8b9e 0x19b422d89a4a047) (w 0x4096005804508b2 0x2e92813cd271099 0x1dea814c2a7202a 0x10dc815c77f0caa))) (q (q (w 0x2b4412f82670bf6 0x138c7aa85a10cca 0xa947f6502d8c66 0x12bc7d94fed974a) (w 0xdbc7f6902d205f 0x13e400186331f46 0x236c6d084db15de 0x21ac2c3502d86fa)) (q (w 0x1e8432a85671002 0xd2c1f982610482 0x257c39582fb05fa 0x1c3c3858bfd0dc2) (w 0x116c2e0847f0816 0x11047c1845906ea 0x1f74785877a8483 0x3a40758f4688b7))))) (q (q (w 0x1f743ce845b1802 0x2004456886b0f76 0x99c7b0852c81d7 0x3ac32a877f1e02) (w 0xe640d580bb19d6 0x19ac1b785e70bd2 0x148c12084491272 0x3e8c26e83bd130a)) (q (w 0x199c455902f1e52 0xf2419983210a9e 0x11402c805f00a6 0xc6d08fed0e52) (w 0xdf462c84dd205a 0xeb91b6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1425454),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(12,1188999232510689289),(13,8296332496021207130562548075782162),(15,827042477460455760500823244872),(17,846849518089030855946956030024),(37,55497419007051623021921723318199173186),(45,133605092581515),(52,544755278406032920444406988938),(60,122406174417886809864421391),(71,8191142586633432547473),(83,927837191354318991),(84,117659959279767),(100,465561775529117575319551556915063255744546),(104,549711876184927797274760921228),(113,1013431975707648145),(117,2765621836168784856480335691222215960512176160),(135,1085485721589465289),(137,8818512056613516525702),(145,4206235996806088712202),(146,8191178615430451536019),(162,7674638254518985408648),(168,1139547609419407541),(172,1135013221251162159),(199,864770299802419233),(218,194621209395299),(219,91819019944070),(220,94018043199622),(221,98416089710726),(222,124804368777350),(224,14905419600110310195234),(225,92918531571846),(226,95117554827398),(227,99515601338502),(234,1982691),(239,10847144907794660253702),(240,747804643539490373091471999016),(246,133606099534007),(251,819750800968704134),(252,1035929631336022183),(253,1035923583082487942),(254,1035927981128999046),(256,932325396946477086),(259,1139544311220289714),(276,95669055742090),(278,139104530219189),(324,58337312421501896743944225),(326,9298253493974353764530),(334,1378164161628233746),(336,106115153797167),(340,8966153571994233585811),(342,1089971177462849682),(347,29319845686869884500394006),(349,932332544577454225),(351,623997044361407791257462661287),(354,95669055742095),(361,616566079173800141666003640499),(373,5132048862526765507744630599442567),(392,136352328261814),(394,136351858475181),(395,9150449852303505703046),(411,87971601793166),(413,8966153548904489402536),(415,810742502202146832),(416,85771571437601),(428,188022327369750),(432,1950157048700657686),(433,14794739153262386675778),(444,12027736546106405347334),(445,133053122240658),(446,74962256289212361784475745),(458,69521425955105635693084872),(480,74961665957369359715942550),(487,76473745596118427655340192),(495,9298244511517264707756),(499,53802880862786068028850190),(511,936862535504150670),(512,1085495067505451184),(523,1010193227901060130431339872281),(527,1026937277300465809),(545,156546505898354161178027518096747805097990),(547,1522279351851835410),(560,549706433878633453079281008662),(562,931043344219167655751412285492),(580,8228225224865152647302),(608,136354476007638),(610,819754099772031030),(617,1089971176791556242),(626,123315045737123898500644930),(631,1135040159085330600),(637,125359158263965),(639,8191178615430451511443),(642,68917073752784907527233681),(644,75264044999740253589995677),(663,8929224051753341321418),(667,76473450497754493672431825),(676,120960373612683),(677,1884387),(678,16040878255),(679,136355885244595),(700,8781690634856765464745),(708,963870385950048399),(710,72846193360510996046315680),(711,13282160193960348811304),(712,13282196222757367775272),(722,1117024664621465800),(723,1080992019110232232),(724,5111781311226268813364823393394888),(725,74962256325246109491724454),(726,12618036865563303231567),(739,131957301805228),(740,138554371711148),(749,86871083065377),(757,41377110021322428875643836423493763276),(769,1089937637928083513),(778,1139544311555932373),(781,13724936101522781667380),(789,1117027414004367540),(790,76171514087164425457295539),(791,1135043461982617780),(793,1982693),(801,72544072590572630381633702),(805,1121530463204868153),(814,76171514118679177421201567),(815,9335174030106943537182),(822,14351864145614343323654),(823,71939277558301695017074823),(824,14499438098204019736582),(825,19948530528354027813552134),(826,14315123789751604543522),(827,526949196901974034),(828,14942159955973048975366),(829,15089733908562725388294),(830,15089887040847405711394),(831,3449143),(832,3023169),(833,3514655),(834,3547439),(836,2203913),(837,3350793),(838,6491118844266153468700924303376398),(839,3350797),(840,3481873),(841,3514641),(842,3547409),(843,3449113),(844,3514649),(845,3547417),(846,14206428078128464511811598),(847,130845172359183),(848,3383583),(851,9187573042176412975271),(852,1135039061318017102),(853,2271889873848535090615370251567138),(854,14794739135668052885538),(855,14499591248083033849922),(856,3187015),(857,8191142586633432547467),(860,3350823),(861,2398292928205697630240),(863,3481903),(865,34155991687194967395319822),(866,138555110105300),(868,3055923),(869,2892087),(870,1292586425543950368),(873,3547447),(874,3350841),(875,711649014735487006),(880,3547457),(881,1949911),(882,2028448957264014187361744988487686),(883,14942313105852063088706),(884,1035908187906162790),(885,1089951383434608754),(886,1080944184179867760),(887,15052993570294320398402),(888,702641815480746012),(890,8191327264457543041159),(891,3383631),(893,24181431311140196295327758),(894,3514703),(896,3187027),(898,34456821063449881121734662),(899,136354476007629),(900,3449175),(902,3514711),(904,16241639454),(905,1116972981198831736),(907,16913006656),(910,34155991763778151360233489),(911,80273610948714),(915,3383655),(916,14161395859),(917,3481959),(920,1089988771796639918),(923,8892357587952868188320),(924,16645005533),(926,1117010361103884343),(927,15906513073),(932,16711983320),(933,68917073721256414755258518),(935,1896081971361808440),(936,3579064710499651502097),(939,31133418915283601272815641),(940,9187568545176607203530),(941,6789212565475876470904),(942,2810177),(943,1949855),(947,8486331036855090684078),(948,1094493471136932041),(958,1080977169931051089),(964,80273610948632),(980,1026919683100868776),(981,16926990841650492131713038),(995,8781686130709462900941),(996,86867928686625),(1011,1135039612752363721),(1012,1089994819244777677),(1014,819735405792378934),(1016,864771402066083904),(1018,927821796849270862),(1020,963869287847886934),(1021,1008886590141939808),(1022,7822338331537795268742),(1023,8781474434586324058281),(1025,1094475326443176074),(1027,97868213076106),(1029,297137346941367964621597106216),(1031,1950089428668399638),(1033,1135006073687965820),(1035,87971601817742),(1037,9187505493132019638479),(1039,1121523865061171369),(1040,73148203404937372401549450),(1041,626472924403076050965243756749),(1042,1135041812513890484),(1043,1121529913046376658),(1044,76171514204269011489185972),(1046,34156139337730741036646417),(1086,131951798304880),(1109,16242229350),(1133,2064626),(1135,8264925050529462878257),(1136,864786793550454801),(1137,1080969473349263407),(1138,12322934001327489499206),(1139,125359158403281),(1140,8781650092016033931406),(1141,11142049619144025038865),(1142,2629919),(1143,1445673074652561430),(1144,9150621011627119288416),(1145,9150593972441799458873),(1146,1950155949793017888),(1147,19647110820264355939139598),(1148,3449209),(1149,299615645461891771489036132384),(1150,1292599621294161976),(1151,3383599),(1152,116009685147786),(1153,36574286124867380446691360),(1154,299615645461932312132019552281),(1155,36574286124865180886564896),(1156,12986944725439260139551),(1157,13873054991866326212696),(1158,2892063),(1159,279803768576604364068803043350),(1160,4464580488031405129753),(1161,8191286701271417012363),(1162,1139533863913267344),(1163,136354475982937),(1164,9150666051479267893455),(1165,8781623074816718921863),(1166,1026940026280878283),(1167,589328375662890811123247399054),(1168,66527567552569),(1169,13872496542763283316801),(1170,73148203431963372105089228),(1171,3547423),(1172,111526358554691710335696904),(1173,11142297321521979711530),(1174,123153423212631),(1175,11806425149669892284448),(1176,626472924476817994559859818664),(1177,999920077112467595),(1178,1008911880251637793),(1179,133602676392070),(1180,968374535870169230),(1181,11437526296992653131814),(1182,76171477315281164491440278),(1183,999917328803635350),(1184,14508844018487257410519054),(1185,10551974489564368805902),(1186,995401079087431744),(1187,1026944424863858842),(1188,1044962122311065775),(1189,1139547611231568050),(1190,1445673074652528654),(1191,2398292919958622093326),(1192,10537107520),(1193,8191286710067912761498),(1194,963850593868234838),(1195,76168193357941247314985006),(1196,3514721),(1197,2892097),(1198,3579082725450198679584),(1199,3481935),(1200,1134987379708313724),(1201,626472924476808986263375249577),(1202,1026944424931369167),(1203,1040449725382910154),(1204,1139536065151606984),(1205,139102114128026),(1206,133605160050886),(1207,1139536065151107226),(1208,1445681871819423758),(1209,1076465869292830766),(1210,1026944424327389391),(1211,3383607),(1212,36574286156372784414244886),(1213,1445722008624758840),(1214,11843201539279130247199),(1215,19647073926779507122053142),(1216,2810167),(1217,1292563883072208918),(1218,16980418780),(1219,9335065930524431892640),(1220,2810143),(1221,26599578080260235488083990),(1222,3383639),(1223,3088727),(1224,2547999),(1225,8966153548354129412230),(1226,1292563332980850710),(1227,1400667868462891030),(1228,2810191),(1229,9150548936445525671993),(1230,139103523545288),(1231,9150593984536427307062),(1232,1544788004408262688),(1233,9298028306845622304814),(1234,14315123807345938333762),(1235,1139547611231617208),(1236,133606032556210),(1237,16309330098),(1238,1589797059895279630),(1239,194068164771872),(1240,122056462221454),(1241,999917878961954963),(1242,7084265876919165763648),(1243,824241204979908742),(1244,8191142586083341156491),(1245,999895335215218827),(1246,932341340804694166),(1247,14899863727),(1248,1139547611231699122),(1249,2398292928205429145614),(1250,15503990991),(1251,118208238706835),(1252,999899733328912531),(1253,29319698112943136232964110),(1254,29319698112943135964528654),(1255,72846193360510996046348500),(1256,76473745654665222811222200),(1257,1139547611231748312),(1258,2744607),(1259,1094475325906215047),(1260,1085494517078286505),(1261,2941271),(1262,4827763193918320733557128191672454),(1263,26599578080260235488075790),(1264,1139544861982859477),(1265,968389382498336903),(1266,1044962120432017583),(1267,1135007723425087518),(1268,1022413884181561479),(1269,15369650290),(1270,1071953480082661515),(1271,14508844000472858901004302),(1272,16711983288),(1273,1085498366644265136),(1274,3481969),(1275,8191322730068435910791),(1276,8523395675534191083655),(1277,11806208971939372072977),(1278,6494024117452704669832),(1279,999914579822854282),(1280,118209245438111),(1281,64987400504012844940984455),(1282,1026938926702100680),(1283,623997044361407791257462669479),(1284,8781650092012006416455),(1285,824252750724522122),(1286,1008923970047057953),(1287,133605831188693),(1288,2170465435547780508135207559380998),(1289,1896143544348737592),(1290,13872496542762679066649),(1291,226503757791264),(1292,963817603619823671),(1293,2398292928205697581070),(1294,1914056233065988134),(1295,9298167940976341516444),(1296,226503757856800),(1297,136343804387383),(1298,133603012305062),(1299,122060556353695),(1300,1085492868750647503),(1301,13872496542762075086873),(1302,13208332681418425950255),(1303,11843354666614263267366),(1304,11806461178466844147744),(1305,13872496541113814548536),(1306,71939646596776408078729384),(1307,7084261359569871495198),(1308,9335079444071958790344),(1309,113260436381843),(1310,19647110851799448935407638),(1311,2398328961401299927062),(1312,8264852992934283698191),(1313,122060556353683),(1314,139104060407989),(1315,130853629173902),(1316,1071952929991499918),(1317,76473708765686722736128212),(1318,1103514963975757970),(1319,8892330556458223648903),(1320,67707557569797681046626460),(1321,4464634531228745654297),(1322,8781438401940410212494),(1323,1085497268072161425),(1324,11946770591),(1325,1013416029702013078),(1326,1085491220020134095),(1327,819690869933482001),(1328,16040878247),(1329,134156727763127),(1330,11946639403),(1331,136352327213111),(1332,8191106557286322126983),(1333,133605562597523),(1334,69521425950599287017750671),(1335,69521425950599287017750662),(1336,1013428127551529110),(1337,8191304739859517849742),(1338,133605092835482),(1339,13577366650333239574576),(1340,3449191),(1341,1026944424931434696),(1342,999917328870465671),(1343,68916963067816319242567830),(1344,1089971177127100555),(1345,968374537145409671),(1346,133602072543379),(1347,134704738697353),(1348,1139544862318362829),(1349,1026944424662982860),(1350,8892402627796627038377),(1351,8191322758109539254407),(1352,1121521666642092236),(1353,136352328261805),(1354,41875732793879927379801613684080050376),(1355,125359426871496),(1356,13872496542762007986201),(1357,11409768499),(1358,864792845495992497),(1359,136903694032953),(1360,864792845495984296),(1361,75264635363109006095352008),(1362,1121515066820534441),(1363,932356186829086879),(1364,1085491219147604166),(1365,549703411748808590460417736737),(1366,106115020226720),(1367,133605831123122),(1368,1085492869623087313),(1369,8191075032088930558091),(1370,8539496118570289373311757392994342),(1371,9150598492536249622688),(1372,136905573081145),(1373,72241730450702581410390176),(1374,133602945089690),(1375,1013431976714641568),(1376,9335169527061367455961),(1377,29319661219450040407744537),(1378,1121530462131003561),(1379,1013397337668722827),(1380,1103503417626951836),(1381,954875282531164297),(1382,963886330949066886),(1383,977398780709625990),(1384,3579082729848245190688),(1385,12987016787981636993041),(1386,134156727894199),(1387,133602945056918),(1388,1094496769738989718),(1389,23879015370781403396653070),(1390,1094498969164882074),(1391,12986944727638752886809),(1392,136905573990569),(1393,9298244511517264969931),(1394,6715398548333900587023),(1395,26599578134303431016529942),(1396,827009236169709322316370542671),(1397,927853687048913050),(1398,4612122915974116933661),(1399,122059885224090),(1400,10551929440923711389721),(1401,133605831098551),(1402,8302034753246612430993),(1403,1071983718934585510),(1404,999920077649854668),(1405,16926990841650492131688462),(1406,15503966415),(1407,4464634531777360625696),(1408,72543851211628798608523421),(1409,9187564047074940551344),(1410,29319698144468883111936022),(1411,62480206769723252257225476491819876377),(1412,113263389532331),(1413,1292586425275514912),(1414,8966117537701803770003),(1415,16175128798),(1416,86871888756769),(1417,1040449725517127830),(1418,932341341543014542),(1419,8781650092566124912779),(1420,1121521666105204940),(1421,1589814654229102662),(1422,29319698112943136233275424),(1423,1544765462205054998),(1424,1121523315976560841),(1425,26296202859679909463449626),(1426,16926990841650492131721238),(1427,1396217593001820182),(1428,122060556353715),(1429,1544752266454679566),(1430,26599578134303431016497166),(1431,29319698112917294823981078),(1432,13577312604388730871887),(1433,26599578080272879938953242),(1434,1116992769119412278),(1435,8523395679932774801543),(1436,1085494518957400233),(1437,12987052816778052313120),(1438,71939646596776410427867342),(1439,819742003734659211),(1440,1072082975572320985181528924174),(1441,8412715211641354518682),(1442,34156139369260888915304480),(1443,1139547610493149365),(1444,9187577559523492823249),(1445,4219246330294658328979492876402824),(1446,2398328948755641057294),(1447,626472924476876542457211945160),(1448,100616455241875),(1449,1589788262728417302),(1450,999886538786586657),(1451,999917878962176135),(1452,9187573055923462873301),(1453,136351656190009),(1454,76473745663680668939780273),(1455,62870636635062723996123271),(1456,1950088878576943126),(1457,819708462119526429),(1458,1121523865061089449),(1459,111225344855148633803726895),(1460,616567892894588977933727752392),(1461,1121520017039089872),(1462,8486331036855090659496),(1463,9298244511517264969932),(1464,10551929453568162258970),(1465,1067476821644869837),(1466,118209782268051),(1467,2515308503280075497729613917339700),(1468,13208413754460270772294),(1469,16443654365),(1470,1121523315305275561),(1471,869295345343209638),(1472,9187550532427432263849),(1473,71939646596776410226475208),(1474,1121530463808970968),(1475,1139544862251253964),(1476,1139547611231781084),(1477,9298276039463033012434),(1478,36574286156395326617550880),(1479,12987052816778589241376),(1480,75264118786712700272099528),(1481,1508759207657734176),(1482,29319845686895725909377038),(1483,3579082724901046706193),(1484,34155069304946488477171729),(1485,122059885199499),(1486,1094496770007425226),(1487,3579060207452397232153),(1488,11437373169657520209951),(1489,139104530301141),(1490,1139508573937811594),(1491,207262304370720),(1492,7932924206644854997131),(1493,74961702850856957110714528),(1494,9335151509363786260680),(1495,5030594721826793206153856572547272),(1496,100949475365906288218857546),(1497,1585381974309797920),(1498,1040450275608510671),(1499,1121528814205984976),(1500,76473745650163272316977352),(1501,4464634531777360429081),(1502,10551893412126692425745),(1503,819690869933482013),(1504,96718234826095207838384153),(1505,101167352135815),(1506,968361341395058830),(1507,9335147007962980720844),(1508,8296213655892576140887563882962958),(1509,238048629948448),(1510,67103500276667713489895563),(1511,15680241428789941633041),(1512,1121529912979284173),(1513,175933739245600),(1514,4888650045273050160963861810184224),(1515,7121276478999942758446),(1516,9335174029561080512725),(1517,34155069322960886986653713),(1518,34155069322960336895287313),(1519,549711876000568456122660438150),(1520,589328375662890810573491585166),(1521,15973671119),(1522,1121520016703463627),(1523,9039449580055466278944),(1524,26599578134303431016529945),(1525,1103507267192979656),(1526,157784281120800),(1527,1103514961828012178),(1528,999917878961037335),(1529,12618009843415447429145),(1530,71939498950755776856178823),(1531,91819019985034),(1532,8929224051753341280461),(1533,36573216146123571549315086),(1534,188570606698528),(1535,8191075032088662122631),(1536,544988887400325145),(1537,136905506832565),(1538,1445708812874612768),(1539,8966135533403448066102),(1540,5821648315285725622554399351242777),(1541,123709823844512),(1542,9335174027361922941128),(1543,122060556353611),(1544,122060555313227),(1545,34155991687204313848217632),(1546,9335169527061367455956),(1547,999917328870269063),(1548,1080990369305968814),(1549,2744641),(1550,326709291889925485768097604504792905023518),(1551,10551785325185745502233),(1552,1441205211435040793),(1553,130307027779789),(1554,1090001967278514374),(1555,1085498367919333552),(1556,8892402627796627103889),(1557,1121530462131069129),(1558,103375480398456633684475911),(1559,9335174031210213744855),(1560,1139544311555875029),(1561,103375628089503363965288518),(1562,1026944424931295389),(1563,194068164837408),(1564,999917328870719511),(1565,1008925627905638605),(1566,68917073752784910748811421),(1567,8117513261617339646090),(1568,12618099930801560543254),(1569,9298276032309361516649),(1570,1950141653927059482),(1571,123159866687693),(1572,8412715207792929251482),(1573,8781650092566125043851),(1574,123616834470152191827386402),(1575,10551929453568162258958),(1576,134156727894231),(1577,1040450275608486035),(1578,16616688747293212372292601788047179791),(1579,1026942225639629000),(1580,9335169527061703000269),(1581,1892559),(1582,1949903),(1583,122059885199519),(1584,63169953139549035506647062),(1585,12148097178),(1586,1013430876330533009),(1587,133605831155925),(1588,8781442908838572466311),(1589,8781695141206178521257),(1590,117659958239255),(1591,69520872399639044158505094),(1592,8892402596457726746766),(1593,123705729720462),(1594,1585388571379564576),(1595,614086269754247219197479911584),(1596,1049465169229701263),(1597,15532703509397612847192),(1598,7637771781922016583734),(1599,136905506963637),(1600,869295894964723857),(1601,1040428282691272873),(1602,1085498367919390893),(1603,117659959222411),(1604,76473081513324626279194778),(1605,222109200965650),(1606,1008906933858443360),(1607,9335079444071958773914),(1608,8191327264457341853834),(1609,1135012671227527324),(1610,1135012671227568284),(1611,999920075032182923),(1612,824252201505603735),(1613,67707778714526292569571424),(1614,98416425255046),(1615,133605831139506),(1616,133605831139509),(1617,968374535870070918),(1618,1040432681274704047),(1619,8781438389294415822982),(1620,71939609680754869359984774),(1621,968391031765778567),(1622,8191322730618527391891),(1623,968361341193633816),(1624,1040455773166624934),(1625,5387070839943407804471),(1626,8781677113613797769358),(1627,87971601719435),(1628,8523422700980582056135),(1629,767614103938161574013628104726),(1630,15369437304),(1631,1089956879381307423),(1632,1049460773398061206),(1633,1121530462130847905),(1634,1071983720074961031),(1635,116009148244110),(1636,139101778206877),(1637,6752224488539861074006),(1638,122059683881103),(1639,73148203404935173378293899),(1640,626465367915519985609746858123),(1641,1089992620221554834),(1642,1090001967211135142),(1643,8486511180284925698087),(1644,76473524235187892665254042),(1645,9298244502719494168718),(1646,564568668182836511250916311197),(1647,1040445877024710791),(1648,1049465171377447046),(1649,1035947225669755014),(1650,1139547611231699127),(1651,9187564047075276095689),(1652,1121528814205788361),(1653,927828394320977935),(1654,1004422028278268104),(1655,12322888959833724805134),(1656,13577312602188029632529),(1657,34155733468823776722681870),(1658,255042247670909129261354000398),(1659,12617969311018801094687),(1660,255035295166715121084143968278),(1661,279805581116675472230868787222),(1662,1013425378637856907),(1663,12987070831177165439005),(1664,160949132097932079029763121166),(1665,1121530463204548777),(1666,26296202859679909463449614),(1667,12322934001327489499150),(1668,7600923336362504347663),(1669,1089970077414260850),(1670,8412584591307564245127),(1671,68915892971992665942253714),(1672,55012618834602977764950150),(1673,71939498793112749145948328),(1674,1076481271315136687),(1675,810742502202261534),(1676,864790096045736000),(1677,7084360468456138932288),(1678,7084337941660231131200),(1679,1085464278964977830),(1680,815247750492995727),(1681,864778550032515136),(1682,69823805015486530030190735),(1683,8486466149785069477952),(1684,1071958427885191337),(1685,1071983720074371111),(1686,139104597278893),(1687,833262149740863630),(1688,871584749912597875665628561425),(1689,1099011915781652655),(1690,72846562326920966499369136),(1691,36574175471427282584936465),(1692,13023838208638473871374),(1693,100949106403997718168330257),(1694,58034896418080613427060769),(1695,8191322738864864575623),(1696,9187505475537685807239),(1697,8744783635362990448843),(1698,7932924197847889485967),(1699,16175194339),(1700,7600878270131204579382),(1701,6715263390865646919705),(1702,16040878287),(1703,8781483441785578791054),(1704,1121502421899878560),(1705,67103352950441142543171730),(1706,8781690624410935222407),(1707,8781442908838773792903),(1708,6494042137350181625991),(1709,788223404620783751),(1710,1026944424327389329),(1711,1071953480082710663),(1712,1004399485672153223),(1713,8228076619823022727334),(1714,16912728094),(1715,8560262142083443261511),(1716,711635268088307742),(1717,9187478466036227449016),(1718,12987016787981905813536),(1719,111225640025577860217970735),(1720,596757225045819669482001039536),(1721,1121528814205984944),(1722,1013430876531966156),(1723,9335174030111037751517),(1724,1085492868750647441),(1725,122060556353693),(1726,86871888371745),(1727,9187550532427431927977),(1728,71939609680742224103784590),(1729,1121502422369714342),(1730,1067475172243120282),(1731,1121523865061171383),(1732,136354474958935),(1733,73148203431963372105113806),(1734,963883576465236046),(1735,9298280541963953766569),(1736,70428415494743934782554318),(1737,123152416579671),(1738,1089994262777110615),(1739,1071953480082833547),(1740,8892344068353730928655),(1741,86867257516055),(1742,1071984816164249742),(1743,136355885252801),(1744,16644579511),(1745,1121502422503882858),(1746,16175055023),(1747,1071953480082776203),(1748,255044967790932805512935505942),(1749,255042247670909137507758366745),(1750,8375632554165831827623),(1751,15503966383),(1752,122059884806237),(1753,7121262966551994310710),(1754,1026944420837302426),(1755,68917073752784360993030304),(1756,7600878300365559554063),(1757,12987016787981637378080),(1758,1026944424931434711),(1759,9298276039463032750258),(1760,1932097572630626336),(1761,1094496769671291015),(1762,9187527987483609186358),(1763,132507124932784),(1764,9298194954321929101383),(1765,75264635363083714307678358),(1766,7084252339176946802713),(1767,9003105614086855344295),(1768,1085481323139948679),(1769,136904768422069),(1770,8191291231260732743815),(1771,8929151952371149299727),(1772,76171514204269011489185942),(1773,9150675058121249792105),(1774,4827778040735130712100415426609286),(1775,71939498851661743459262606),(1776,1116991675178483832),(1777,1022439174761242778),(1778,15503990959),(1779,819742004003135622),(1780,123709823729818),(1781,8781677105915471716520),(1782,9298276039463032791223),(1783,76171477315263022549581993),(1784,9298276039460214202537),(1785,711635267551420446),(1786,16913268832),(1787,124806650757288),(1788,1026921332368310440),(1789,1026919682631073959),(1790,8412526040113757872262),(1791,1135041812513841332),(1792,8929151952371149840465),(1793,15235530927),(1794,1117010367546597430),(1795,15101190319),(1796,115462614106266),(1797,133605160050823),(1798,123615100178952994481725446),(1799,123709152641178),(1800,122060556288157),(1801,15680295474736128458800),(1802,8412539549813128274074),(1803,8412584592956965920913),(1804,133603012305031),(1805,8412544060559849742471),(1806,75263934283211826116313222),(1807,101167351849095),(1808,1135030264353185839),(1809,8781474434036232470663),(1810,8782877617357913024862267493269518),(1811,122056126210131),(1812,8523422683936205406358),(1813,589329282504815960585776996486),(1814,9187568552321285021865),(1815,8486430102296889712670),(1816,12953305118),(1817,9298280542513306992820),(1818,75264598465117808737321139),(1819,133605830877365),(1820,122608969900166),(1821,74961665921321318558793817),(1822,134156727468179),(1823,98967590600810),(1824,1026919682631098536),(1825,16242180192),(1826,927840490828922958),(1827,8486430115490425069607),(1828,106394401359084189374939168),(1829,76473745596118974592286888),(1830,1139547611231748280),(1831,16175194158),(1832,133606300901530),(1833,1008885483583037465),(1834,1008905284121591904),(1835,9298276039463033053394),(1836,46849454592792328503812118),(1837,66527567487031),(1838,255032272593907155633241767950),(1839,9150620988537844391975),(1840,1085495067438227601),(1841,1094500068206264470),(1842,133606300901577),(1843,133605092892873),(1844,1085494517279621265),(1845,279803768724178316658479456278),(1846,12322780866295170981919),(1847,11437373169657520111647),(1848,8191075032088930541703),(1849,1441214007527989280),(1850,1008859097451470879),(1851,1441187618577702937),(1852,1121523315305357481),(1853,23878056036510077672480790),(1854,123160268374094),(1855,2398328957001978265617),(1856,279794095952431733781381193750),(1857,8191327264458147258515),(1858,1076485117055426698),(1859,8781442908838773768327),(1860,10551749296938616569873),(1861,1013416029702013070),(1862,75264598406561664443842646),(1863,7895918079570966880271),(1864,864778000343506977),(1865,7896017208799139078230),(1866,1013406134097387665),(1867,614090803816416128956676489358),(1868,963870386419318807),(1869,963857187447775265),(1870,1288112508703596570),(1871,133605562744979),(1872,8781582520977380950155),(1873,1085491220019667089),(1874,999886538987937931),(1875,8523395679932774998166),(1876,8781650092566124830859),(1877,1121530463808970936),(1878,8892294512816187367510),(1879,1013428677307007121),(1880,1094496770007408794),(1881,963875879145185297),(1882,963817603619627037),(1883,75264598474125008059506897),(1884,1071953480082833423),(1885,792729753094307879),(1886,1121529912375124149),(1887,117570471175457090184601610),(1888,68917073752787110309036239),(1889,76473745654671820283715801),(1890,2398324455051685470230),(1891,123709823795354),(1892,299615645461932311582263738393),(1893,708166383581642603205153382431),(1894,75264044999740253590356128),(1895,76473745672688417816322255),(1896,14757953769650516557876),(1897,932341341542989959),(1898,963875885588070457),(1899,1089998668676251814),(1900,1292559484488859662),(1901,16913186902),(1902,1121528812259319953),(1903,12282405030),(1904,76473487377727443424665746),(1905,9039918026994413584588),(1906,8301998692010912563216),(1907,75264524651099022461124785),(1908,8228076619823022727303),(1909,8412539555310954938518),(1910,9664700432),(1911,9298023803246062305434),(1912,14966145102),(1913,932341341543014539),(1914,19646815667855576958943249),(1915,15975272211238770434074),(1916,1982589),(1917,108202661326189092844003375),(1918,960671696029278924051612762146),(1919,130853494702126),(1921,136905372786861),(1922,3579060206902842753046),(1923,69823878775441777262977166),(1924,977398780709625999),(1925,292759816382890001),(1926,9187550532425552830630),(1927,138550679789622),(1928,1135041811104325811),(1929,3210026233041166532633),(1930,9187577550176570228920),(1931,106113543676046),(1932,1071952930192629902),(1933,279800745413397015364444094489),(1934,10551893420373096783894),(1935,86441406191725022686732313),(1936,8781474434036165386382),(1937,139103254675552),(1938,8892357563211104788625),(1939,35365286378642323902906374),(1940,16242032718),(1941,1089970077414260843),(1942,2914878323463230324753),(1943,133057014005867),(1944,16242311280),(1945,828762946549137542),(1946,8412544060560386654376),(1947,7600923328665922953231),(1948,1139532765609566362),(1949,1085468127255675049),(1950,1080995317645164591),(1951,279803768724178326555694850080),(1952,139103523111066),(1953,123314123386407213708361757),(1954,1585388571379499040),(1956,526966789557813288),(1957,1121528813870317752),(1958,1094501715393568937),(1959,76171514217785856275841148),(1960,37783396393906147640672288),(1961,76473745663680668939780263),(1962,139103523111051),(1963,113260100632654),(1964,62870046285209169762017416),(1965,1040455773703315625),(1966,14965915678),(1967,122607760752670),(1968,106691651544554202632413198),(1969,1022417731935420554),(1970,16107151472),(1971,16913399920),(1972,1080977168656080974),(1973,564566249851307184059699069068),(1974,9150512902143969075257),(1975,74960116241692341310070841),(1976,810742502202245148),(1977,1080962878159519856),(1978,1396214294466838550),(1979,1121529913448792245),(1980,10551749296938616537105),(1981,12322861933837510909966),(1982,8191286724913870004366),(1983,1026919682966642856),(1984,14362239062),(1985,16242098262),(1986,76171219038348882730123433),(1987,8412584591307631296666),(1988,133605830860978),(1989,16309305525),(1990,15938549891768062181424),(1991,8855364976073895190575),(1992,61357154665405053803905041),(1993,9298244511517197738153),(1994,1080969471202172961),(1995,105559626096671),(1996,344406966300796461636519409179721576169611),(1997,119310837670039),(1998,1135024762163830873),(1999,1024024),(2000,1099011914171326642),(2001,16241918016),(2002,9187564043225643098295),(2003,111225640025575111036100625),(2004,1089970077414260861),(2005,801725405866311814),(2006,1135044008248533169),(2007,2064408),(2008,16912613392),(2009,1982488),(2010,7637866378407462453382),(2011,1080981565830078553),(2012,123159664476249),(2013,75264229494203688565784788),(2014,8191178615430451437703),(2015,138548264124550),(2016,73148203404908784562331787),(2017,1134975283939188823),(2018,1135043453861437527),(2019,1982657),(2020,554664238849610735929219137632),(2021,9150666047630171045977),(2022,9297870667660967288857),(2023,136352395231352),(2024,133053860348018),(2025,100949475365900790123339790),(2026,188030850195478),(2027,117655865213017),(2028,1139534415682732192),(2029,16980418785),(2030,106114751733806),(2031,100617327558790),(2032,1035945570160394329),(2033,1040432681274703918),(2034,9298167937122211668057),(2035,8264843959342521901081),(2036,123708011438230),(2037,122060556288179),(2038,9334876755696689430662),(2039,601708380518649919236868784328),(2040,8966131051799221182624),(2041,1116958680500396061),(2042,4827778044664508610275629688283308),(2043,279803768576640410460558196758),(2044,279805582297415733729370046486),(2045,12987016787981636984849),(2046,1026919682832425128),(2047,299615645461891771488432029721),(2048,601707170153822115278779408531),(2049,105563720261665),(2050,7084207325725359611937),(2051,58034306104255855607947297),(2052,131953677721712),(2053,9298276039463905190063),(2054,1135043461848547511),(2055,1116977929538027640),(2056,8855513642148988043403),(2057,37783248837967956473675808),(2058,76473524244195090510332043),(2059,76471642442086551982915648),(2060,11946811531),(2061,133602945130635),(2062,1139511322716823690),(2063,133050705985670),(2064,139100503261331),(2065,9334836212304389947526),(2066,329428892308288283059520311762498661531654),(2067,8486466157489234174016),(2068,76473524244195090510495898),(2069,16241524752),(2071,133049027928153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546779,get4 s2546779 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546779 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d82120c6550efd 0x97c13385fb086e 0x138c3328c0115a2 0x18cc7aa85a11f46) (w 0x18cc7f6899d205e 0x236c001837d1b42 0x3ae1be8da501d6 0x369407590292019)) (q (w 0x28a41fe40eb86fa 0x218427687ae886f 0x4ec09e901e88b7 0x4dc665456781d6) (w 0x36c30b458788fa 0x4f418b40db81b2 0x152c06d80eb1b42 0x1d82075c0eb0ace))) (q (q (w 0x2acc18bc1930322 0xe5a2b3c16b1556 0x159c80245c18762 0x2724803816b09fe) (w 0x3ce443044ff82d6 0x3ac27f90028acf 0x111422140eb9b42 0x17342158ea88887)) (q (w 0x13fe210853e888b 0x38624e4c3c31521 0x8447fe4aab9bda 0x244a559c25b04ba) (w 0x2846534913826e 0x89c1904ca78baa 0x37b63118fa09997 0x1d2a5b4c61f16d1)))) (q (q (q (w 0x1d2e20d89750896 0x333a754ca4d170d 0x135a780c00b027a 0xf642974f47878e) (w 0x1644db4fa186d6 0x29bc0b484dd08a6 0x2b8a2c3c1070b0e 0x17c22d4c5a90ab2)) (q (w 0x13722adc5590ab6 0x6a24dbc3c7027a 0x2b8e2fd8a6f8526 0x25c6497826912e1) (w 0x314c64881bd1961 0x114c5214c538712 0x32c67a38af89923 0x2a2a7a3c2690bc1))) (q (q (w 0xf247804fed8786 0x3a666cd8e989ffb 0x25d2802c1db059e 0xffa20dc41b178e) (w 0x2a5455150078996 0x40360c38760952b 0xc825ffc10517fd 0x113457c501f9402)) (q (w 0x6343b1502986d6 0x3fc586502d8306 0x40368068784961b 0x1aa817cc8702d1) (w 0x32e44b64237846e 0x2b8455086109973 0x33c43bd4aa18c92 0x1dac6788842a063))))) (q (q (q (q (w 0x164c59e5033906a 0x40de3298898a06b 0x1bb2661c61d1985 0x31ba81cc131026a) (w 0xeac2474c6f844e 0x40f61ea83caa077 0x2f12210c4211771 0x40325e2c105013a)) (q (w 0x299c418500da05a 0x215c72e8830a05b 0x125281fc7cd1a12 0x1e0a820c02d0052) (w 0x394c3ea504380ea 0x21622edc5db0f2e 0x1dc2822c89f02fe 0x411e43b884d0326))) (q (q (w 0x41263ce81830f75 0x1ebc3c7816d0f99 0x41360bb8784a097 0x413e42c81910f39) (w 0x3272828c28f017d 0x3b44775053820a 0x34e429550559cee 0x1dd269cc41100ee)) (q (w 0xc5e18b8797031a 0x1b3620886cd1779 0x1d8282bc59f16c9 0x10d42a2505982ee) (w 0x2a8e3a48aa2a0b7 0x15b6322856d0c1d 0x354282ec1a50a11 0x15da552c30d154a)))) (q (q (q (w 0x5c4826505f8ba6 0x7342ac8a34a09b 0x413c44f50618aae 0x1edc0b887d4a09f) (w 0x1f52748ce9110a2 0x39d680188511cea 0x1f7a801c98302a5 0x19d2831c7d1081e)) (q (w 0x42437a42fb85f6 0x1bd613483468ceb 0x63e18b818f10a1 0x25a282dc1a720b5) (w 0x2d6c1a65065896a 0x41a62078f94a0cf 0x41343c381830f4d 0x1444335504ba096))) (q (q (w 0x41ae18c8610a09b 0x41b63bc81db0ed5 0x3e12741ce831aa5 0x31a27c2c5cb0392) (w 0x24dc4034c6983e6 0x41c67528788a0df 0x3c362e981e71e19 0x174c1c781f30b01)) (q (w 0x35fe2e98d7ea0e7 0x1e4c0c88c051781 0x21dc4268881106a 0x41d60768f1c980b) (w 0x2ad283bc2270371 0x76c4214ab585e2 0x144458750799186 0x260e4c18f1ca0f7)))))) (q (q (q (q (q (w 0x41f621a819d0a89 0x41fe03a827511ed 0x1e72840c6970db5 0x2d72482c8c1120a) (w 0x37dc49850838422 0x23b64768e729263 0x4040dc508582a6 0xb7a843c2e31506)) (q (w 0x3bae7758df90582 0x3bac0f18d2905c1 0xa47114eeb8cd2 0x422607787a09c47) (w 0x342a411c8231521 0xb04685508b8422 0xdbc3138ae10c92 0x423645b85c30b8a))) (q (q (w 0x207a847cab30005 0x3b0c2fd481f8b3e 0x2d3a761cab11ae2 0x3a643e54b4f930a) (w 0xc943ad4e9998da 0x2044ef42bd857a 0x2a7654e85faa123 0x12124c4c9890909)) (q (w 0x341441f509386ea 0x17aa84ac88f0fb6 0x1d244e7853f06d6 0xfba2f5c50f0b9a) (w 0x27540ab509792be 0x426e0ed8982a133 0x96284ec02b03f9 0x223a63ccd1f18f2)))) (q (q (q (w 0x427e3e988371cba 0x33ba747ce8f0ee5 0x231470080752132 0x1dfc44a88d31106) (w 0x1d40ab4e018fc2 0x42861e18966a133 0xfc2851c9272131 0x19c0a54bf197e2)) (q (w 0x1d413a894ea14b 0x12a425686eea14f 0x12b63708e768953 0x14b2854c2c3061d) (w 0x84469a495b92b6 0xb0c1948627061e 0xb9412f8fe2a157 0x3f8e1a58e730692))) (q (q (w 0x9a404080ef129d 0x2df4567857ca15b 0x21c20250af8b36 0x27e41e486eaa163) (w 0x42ce28c85d10806 0x1cec29583d30bc5 0x2d285ac4150e2a 0x12bc3d050b78356)) (q (w 0x19242ce8beaa173 0x10640574beb8c9a 0x42f608086eaa177 0x89c09e8c9904a9) (w 0x42fe4ea8d069933 0x422a85ec1092179 0x3b640ab42318462 0x432845c0731db3))))) (q (q (q (q (w 0x1e82860c0050016 0x42b446950c38322 0x4316370834aa15b 0x1b92863c5190809) (w 0x462372c4690186 0x2c0a840c92f2102 0x13433d4b038b96 0x91c12280c70042)) (q (w 0x1a8447f8f1d02aa 0x180c46c404d8102 0x32162e28c848cf7 0x2c0a864c6271709) (w 0x334211ccbb70472 0x14747534b03826a 0x464061815299a3 0x1a1434640c381d2))) (q (q (w 0xc9c42e40e98dc2 0x6143d0468da186 0x30d2346c68d0f7e 0x2fa753c54120b6) (w 0x13dc2a141498292 0x1a34451816b2187 0x43362368d7aa197 0x3a9c867cd5d11ce)) (q (w 0x22dc34688a302d6 0xa3c19a8d0aa1a3 0x2eac2a183b90292 0x2a2c548833921a2) (w 0x5ac45b80e31d4e 0x3420a4c68d1146 0x12c419ac3e10256 0x1a34451816b1516)))) (q (q (q (w 0x239c3d081750fc2 0x5243bf88b72196 0x2f3409580688673 0x5ac55b84c308f2) (w 0x5d43f0868d1146 0xecc45b88e70f42 0xce40a4877f2196 0x2a4425d83348673)) (q (w 0x1f8434688a302d6 0x432c47387a102ea 0xce40a4877f116e 0x1a3427b88a28293) (w 0x228c0b581490a82 0x13c42a041498d1a 0x6043bf8d5d02d6 0x228c3d081490f7e))) (q (q (w 0x289a19ac8b70d1a 0x357419a88e708da 0x1f8434688a3116e 0x1efc0c0877f197e) (w 0x3f4219ac7a10292 0x13cc1dc806b20a2 0x22dc1928a7b196e 0x1e843df81810efe)) (q (w 0x15140a48cbf0fc2 0x5ac34688a30a86 0x21c7ac4149866a 0x150483e8c34866b) (w 0x60c27b87be8673 0x228c0a4885d0f42 0x43346ae4a7b8d1a 0x1efc19c8a7b0a86))))))) (q (q (q (q (q (q (w 0x6340c187e10efe 0x52442e87a102ee 0x22dc0b5868d1146 0xce6207895a8293) (w 0x1baa346c2fd17d9 0x10244fc8b170266 0x1b7c2e889590a5a 0xbf47ff892f118a)) (q (w 0x2440a481690f42 0xae420a8b7692b7 0x14a42c5901308ce 0x256431d86390a5a) (w 0x420436d86df11f2 0xae613482fd125e 0x22d44ad80e70f42 0x1056415814910de))) (q (q (w 0x1c843708603125d 0x1054441840f0a5a 0x42e441588d90292 0x103c4e6441591b2) (w 0x186c364829c8b17 0xdac2ec8b868c07 0x1f82364c47708ea 0x323c513811d15e2)) (q (w 0xbf445b8bed0a1e 0x5dc28a87e092b7 0x23643d0895b0292 0x22dc54584bb112a) (w 0x11d4236836b06ce 0x27362e686e292b7 0xdac260851715f2 0x11d436488d308da)))) (q (q (q (w 0x3c2a53dc63112b6 0x3b743f0877f01de 0x21125bbcaf9144e 0xc2446280ef2136) (w 0x40d43f0888305ca 0x19a428d85190c8e 0xcb4685859f16ee 0x199c11e81d508da)) (q (w 0x11dc23a86c911a6 0xdac45b8b19112a 0x29ec46c87a10322 0x39ba364c95b1146) (w 0x23aa4adc6a30cfe 0x3b43d048eb84d6 0x2dde1968d0a94f7 0x38ac6b1827f1c01))) (q (q (w 0x388c0f18d291e76 0x22dc7758b7701ce 0x145c28c81d50cd2 0x228c19987bf02e6) (w 0xcc428d87e10a1e 0xc6411882dc916f 0x8c645b824b1dbe 0x1e846be8d9513bd)) (q (w 0x349446283750666 0x220c334825b00da 0x1f8428b88950a32 0x92e28788a30a36) (w 0x8c412581e316ed 0x236c45b81d50446 0x1efc19e885c8463 0x2dda125c17302fe))))) (q (q (q (q (w 0x171446281d51672 0x243c4ef88d306ea 0x1e846ca8f9701de 0x1f8445180810542) (w 0x146c2878883112a 0x8c441585190a2e 0x2ce6253878e916f 0x2aca5d5c13909b9)) (q (w 0x2bcc531854d0586 0x32fe4c68480979b 0x6ea700c44114c5 0xc82753ced30132) (w 0xb7c76ec2a501a6 0x35c4ff4eeb854a 0x6da7cbc13b1eb3 0xb8416f81ef054a))) (q (q (w 0x404e4c78a989fa3 0x3281ac5d30b01 0x41461138a471492 0xd0c840c14709b9) (w 0x179c29f5015a02a 0x433623686672197 0xd0c27a8ea91961 0x186470050d18332)) (q (w 0xb7a869c4811c03 0x7ac85750d58612 0x43666d78856a1af 0x1fc286dc4cf07fd) (w 0x344286ec10501fe 0x324e6498c950392 0x1c241688d2b0909 0x423a688c6690cfe)))) (q (q (q (w 0x423e334806d0102 0x19a42cf8d030bf1 0x265e4cb82cc9a07 0x2d9432290ab0c99) (w 0x14cc41150ab8b3e 0x14c633490ab0a62 0x17c42fb82131bc1 0xcb43fc4533990a)) (q (w 0x42ae0bb87a49047 0x5a286fccc708b1 0x246ee50e19abe 0x8cc7204ddd801a) (w 0x438e32482c115c2 0x10062cf82110801 0x3c02872ce9902a5 0x20c2873c22900be))) (q (q (w 0x40b2874c78f01e2 0x13d4492502d96b6 0x43b62838c58a1d7 0x43be0ce8d5d0a85) (w 0x1374220811d15cd 0xa878c3d91846 0x68c2a0505fa0be 0x428c37f450b8a16)) (q (w 0x36466c88644a147 0x170c57c50f3970a 0x43de3318644a1eb 0x344a4f0c62713c1) (w 0x17bc32782c11a9e 0xc31385c50bda 0x10cc6cc8ab1181a 0x14fc2f58985085a)))))) (q (q (q (q (q (w 0xfca219c06d09ea 0x1c244af84851822 0x313c07d86a30d4a 0xef408e8ada8bdb) (w 0x5522f7c4d7191e 0x7545c04627823a 0x193e2cf89d30b96 0x18a43278f031c89)) (q (w 0x2c843fe4adb970a 0x3c00680090b86 0x28a411c8bb71bee 0x193c2ae862915b6) (w 0x38fa007cb852192 0x171420086291e56 0x274c2f8864d0c8a 0x37dc72544018b9a))) (q (q (w 0x1734200859f0ab6 0x1922200c5cd190a 0x100620086290582 0x3b3a314cce91819) (w 0x128c7d9464f8aba 0xd2436f89591212 0x1ff61728fa31f06 0x193c20e8b490c51)) (q (w 0x97c4ae441d930a 0x1ddc6e384e30326 0x64e42a89851136 0x109c0c984231339) (w 0x10742e684090856 0xd0418b88508327 0x64e0c98400883b 0x21ec3228d770ccd)))) (q (q (q (w 0x415c0a88e450b8a 0x108e31f8b6c8803 0x64c200861d1e51 0x18a687a86668803) (w 0x3ca4200861d1541 0x3e00781930a96 0x64e076817712fd 0x15da200c17720a9)) (q (w 0x21fa2bbcb830756 0x3db4426464f8ca6 0x129c077848092bb 0x2b6e13a85e29543) (w 0x19a42d58d251b01 0xd240b887b28b57 0x19a41694b21865e 0x61c86286fe85a7))) (q (q (w 0x2d2621a8a96830f 0x14ac4444b83911a 0x30360c08794970b 0x2fc06b8b831485) (w 0x2b1c044806b12aa 0x2adc10a8e8b14b6 0x35440b687d30a2a 0xc9c3da81851112)) (q (w 0x1fe414783530f2a 0x290e0b583250646 0x1ac4aa80890169 0x2adc52181350262) (w 0x5b444487d30a2a 0x8543da8795030a 0xa3c6a88353064e 0x5ac19283230ff2))))) (q (q (q (q (w 0x4c475a884e8263 0x1944837889492ab 0x2b1c04483331132 0x25543da8e9518e6) (w 0x290e098884f1d36 0x213c52181291d35 0x28344aa87b50262 0x1ed2098c131109e)) (q (w 0x4c43b98327181a 0x4c609887731d66 0x17e2058c0b11ed5 0x14b24aac5970b96) (w 0x1c5431d834d0bba 0x1a8c35088f90db2 0x28361608dd28bbb 0x290e11482c5205d))) (q (q (w 0x1dcc0ce83cf1db5 0x145444684090826 0x12645d94b839126 0x187441189d31a06) (w 0x3dda411c1310662 0xb41c9430b8616 0x1fe2606c3f91767 0x1932608c323064a)) (q (w 0x2532642c6452152 0x3c644a6c34900da 0x340e62d887499d3 0x3496448832d206d) (w 0x22443fc8331206d 0xeb46068ab29a9f 0x194c44c89d31c9a 0x353c2cd81e71e1a)))) (q (q (q (w 0x36bc2e9888d1122 0x7246a74c0d9a4a 0x166c4e990369a9f 0x35de19490369aa3) (w 0x2e0c39a804d0fa5 0x178c44483a10b22 0x21943fb8b670bc2 0x9a431885d90262)) (q (w 0x13d456888888b23 0x16442dc8b8909c6 0x22644fa8c5b10ea 0x39cc32986d90dba) (w 0x12646bb884f04d2 0x353c3fc81ff1aa2 0x4c4606881d1122 0x23aa2c8cd250abe))) (q (q (w 0x2e0e2f187358b62 0x9ac35289f50d7e 0x34961948eda981b 0x75c12d832d1d25) (w 0x25dc0ab82cf00da 0x28846a7c1310d42 0x20dc098907f0ee6 0x34944cd884f1db6)) (q (w 0x354668185d30b22 0x9a447b80811a05 0x4c474c8d51103a 0x1644692899b109e) (w 0x174c3af4d038fa6 0x28fc14c83e69aa3 0x58c0b280e700da 0x22242098ee49aef)))))))) (q (q (q (q (q (q (q (w 0x9142db8d0707de 0x3a0414c88069b03 0x1b40b480e7190e 0x21d46bb87951b02) (w 0x1bdc62d81390a36 0x9a449786d911fe 0x266c6818d51103a 0x4c44488d25109e)) (q (w 0x22222c8c591106e 0x304c20c8d038a1e 0x4c444b899b0b0a 0x2d7481b4d51909e) (w 0x9f410887731aa2 0x223c2ec825f1d26 0x1864835825696bb 0x23e455a863703ae))) (q (q (w 0x266c2c283490db6 0x19a441b8131112e 0x2d7476d8329109e 0x16444478f8b1122) (w 0x34a47a98256956b 0x3b6c55a89c10632 0x19a47c5889116ba 0x95a55ac5d90b22)) (q (w 0x8d45aec259213a 0x3e2c55a87f90446 0x16442a586690b22 0x64e1348192956b) (w 0x1f4c040851910e9 0x26c26a8c81d0a36 0x4c43ca897f01ce 0x76c134806d1aef)))) (q (q (q (w 0x36066a8881d106e 0x32ee34286d31975 0x14ac27683291131 0x9ac20c8cbb0e42) (w 0x1ed4073819b0ee6 0x4e478b816902ca 0xa3c6084cbb8262 0x360465d884e9823)) (q (w 0x1b440e883703b6 0x64c3ca4cbb9aa2 0x20dc0ed884f1b03 0x366640e8cbb0fa6) (w 0x22442a586531d19 0x30441a94dc7912a 0xa6414d8dc69823 0x307c351867f05a2))) (q (q (w 0x2872079c0f3023e 0xb4444886cf1422 0x3e04432888b053a 0x1e436381c104c6) (w 0xba4179889701e6 0x21943fb888b05ee 0x1ed403e81db0abe 0x3ce60887950342)) (q (w 0x13b467f84170a55 0x1b444ac83291132 0x3cc80182cf1c1a 0x6843da87951d32) (w 0x3a3c03e8d991822 0x1fdc4458cbb0fa6 0x20dc0ed813110ca 0x69c60840f3903a))))) (q (q (q (q (w 0x3a3c09c8e8a84c7 0xa6e036881d04c6 0xa76073897f0f29 0x9a40368d771d1d) (w 0xa740b34417909e 0x1f4a0b3c131033a 0x9a420b81671b02 0x3cc444829b109e)) (q (w 0x20dc0ed806d1aa2 0x28644b840f3903a 0x20dc0ed8131109e 0x371c44b4167903a) (w 0x226417b82990ca2 0x19fc19482cf05a2 0x1e5474c89430d46 0x3044444819b0fa6))) (q (q (w 0x76c2af816704c6 0x59e079881d106e 0x1b0c10483a90071 0x1b0434984192176) (w 0x427a131c26b048e 0x9ac2af81311d32 0x3cc40e81670ee6 0x2f047f4884e8537)) (q (w 0x39c40e81310f2a 0x98c34586ee853b 0x5c1d4811508c6 0x42ec56986c30a56) (w 0xa744448419216a 0x1a4c09888651116 0x23fc36c86c112b2 0x76c3b9826b048e)))) (q (q (q (w 0xca44274017903a 0x4c43ca8bc104c7 0x19446e3873c853b 0xb4414c829d1132) (w 0x1b6414d8017059e 0x91c35e88ff0cfe 0x3cc0b3877304d6 0x207441b855f03b6)) (q (w 0x3ce09c896e802f 0x59e44785911f05 0xd9c5dc4017802e 0x222214dc4f906d6) (w 0x4c427184f51ada 0x105e20c852a853b 0xb2c10e829914b1 0x20dc0b381db0486))) (q (q (w 0x1b644bb88ff04d2 0x207400b82e5125e 0x401441b46518262 0xb9449786d912ee) (w 0x1944098881d002e 0x5e76d826302ce 0x9bc33b8ba70c6d 0x14645fc416784e6)) (q (w 0x19460f98ed284c7 0x2bd48148abf06dd 0xd2233bcc65034e 0x1a2e692884f0262) (w 0x16e45b98b311111 0x176414e8667170e 0x1af44df88748d7b 0x18dc31d86190932)))))) (q (q (q (q (q (w 0x1b6c36e88f913ea 0x194c44c8ab50d16 0x3e0c2c8888f0b0a 0x213c0988c37002e) (w 0xc6c6c2468b9a4a 0x18745c48b870d7b 0x1b0c61b829c8d87 0x270433585d510ea)) (q (w 0x1764098868b112e 0x194c44c8ab5109e 0x34947c185910a96 0x22446928ed5002e) (w 0x81610286aa802f 0x96c2bd83ab1765 0x173c2cb81e712aa 0x3aac4128f4a8af7))) (q (q (w 0x1a2e50986da8b23 0x1aae04885210809 0x2eac26e86270fa5 0x30dc41146278262) (w 0x393429882e51112 0x2234098859f1b4a 0x3dc70646c7909e 0x353a07bc15502ae)) (q (w 0x1d403d87731d7e 0x14643e9887501ee 0x12ac37789a50ebe 0x14ac29684eb09ce) (w 0x4c443287f71116 0xc6455744ab8d42 0x168463c854b06de 0x1cf62e785f912aa)))) (q (q (q (w 0x1cf420484ab1a05 0x173c7c1888d106e 0xcb475683330f6a 0x1b6444b80171126) (w 0x266c1a486df12b2 0x12ae194884f0262 0x2eaa07bc07501ed 0x3dc3e98da70796)) (q (w 0x14ac43a87731e86 0x22242048a291af2 0x27cc2d08d710bf2 0x152c30a836f0732) (w 0x222c54484ab161e 0x223441b88650fee 0x3ab419987b50b9e 0x256436c86a1065a))) (q (q (w 0x1b1c4cd83490dbe 0x4c400b88931f06 0x2e1207bc329109e 0x17dc6138409175a) (w 0x256407b84e30cca 0x1b1c4cd83490dbe 0x213c7c1888d0262 0xcb475685cf0652)) (q (w 0xd2207bc0171126 0x225c4cd85f30d16 0x3dc30c861d0cc2 0x173c19687f91d5a) (w 0x3e0c00b88930262 0x245a07bc329109e 0x2222255c66b0a1e 0x143c43a87d31d96))))) (q (q (q (q (w 0x207433585190a36 0x20dc1a486d90d42 0x1a2e194884f0262 0xb944cd859f1c99) (w 0x224c3fc868b0d8f 0x3dc1948f83002e 0x1b1c449468b865a 0x1b1e1948f83002e)) (q (w 0x13543e980810c4d 0x325c40346278272 0x185c56486270642 0x25dc16582990c22) (w 0xccc1a486d90d42 0x8b40ed87f90d8e 0x17346a3888f10ea 0x207434586690b96))) (q (q (w 0x224c41b813101ee 0xca44278f83002e 0x31fa00bcedb0662 0x351c7c440f78a96) (w 0xcc468946278546 0x40cc418468b865a 0x1cf678788408d8f 0x2fda3b9c1570f95)) (q (w 0x2d0c2708af708ae 0x184c23d841e8f2b 0x6f409980d90146 0x41843ca84cd1952) (w 0x14642e883fd080e 0x2bdc587843e8147 0x28c046802b12ca 0x14641fe83dd080e)))) (q (q (q (w 0xc82051c5d120c2 0x15c02a8ca91bc6 0x174420380a3000a 0x127c37740a38a32) (w 0x419456043fd8936 0xf2c1ec8c148937 0x13d44ff84dd0892 0x28cc41f47958a1e)) (q (w 0x1d3458347b5908e 0x114415647f78db2 0x128c296481d88a6 0x9b413882fa9047) (w 0x315a136c34b0692 0x9c62018405075a 0x3dca17dc13d0dd9 0x3d9c0f1832d0662))) (q (q (w 0x209456b8f30904b 0x358c1928ff4904b 0x40e466548378cd2 0x209407e81030dda) (w 0x224c8098aa09117 0x184464f84410c32 0x153432a88d30c2e 0x1f7c46588d505ca)) (q (w 0x223641282d51116 0x22cc446894d1565 0x1f7c0bb82e501ce 0xc1442d879f1116) (w 0x223641282d705aa 0x3dca447c4a713bd 0x21414b488d911a 0xa5e1138d9704ba))))))) (q (q (q (q (q (q (w 0x3dca446c2c11119 0x223644683030612 0x5dc459c8ef0691 0x222c19087df023a) (w 0x209416a82e501ce 0xc1c42d888d0446 0xc94549488b8f3e 0xb74445c88d1116)) (q (w 0x22340f782fa911b 0x40244128edd0642 0x7c448081ec85f7 0x3cbc0f6c227144a) (w 0xbec46588251116 0x1f840a48c4e85f7 0xbc44974825908a 0x222e422885d11b2))) (q (q (w 0x1722446c73909b5 0x90a332c23d0cca 0x3eb41a9424384d2 0x19a46f548ef860e) (w 0x72c0f18836929b 0xcfc13e8777129a 0x40aa41bc323064a 0x9024b7c1e3144a)) (q (w 0x9063bd8d5f15ae 0x3f43b281771699 0x9040088b5101ce 0x2acc3b0822700da) (w 0x1db41728d290422 0x1ddc334883712de 0x111a008c1e30396 0x906241848508ba)))) (q (q (q (w 0x2e222ec68116cd 0xece1b78acb0766 0x11041b8898902a5 0x137426b8f7d023a) (w 0x2fc027806a8d03 0x6ac05d4777817a 0x20de20087a08177 0x1baa4b7c3310b8d)) (q (w 0x1ca44ff4971827a 0x39ca4cdc00b0276 0x1404708445d88ba 0x10ee580843a93e7) (w 0x35b2508c199157d 0x34024d7c269135e 0x376c2f24a1385de 0x105620a87e09433))) (q (q (w 0x287617781770f55 0x23b608e88ed02a9 0x294a519c26907ce 0x2fca55ac6010c0a) (w 0x3b47404abf931a 0x2c0603989ee9583 0x3b4583c2ef059d 0x2d360bd8f789663)) (q (w 0x103c86287430bc9 0x26246274b5184d2 0x287c2704b7381f6 0x5ec8534a1f89ba) (w 0x13842438a94970b 0x20a42d18ccf09ba 0x1643c18b8510c2 0x255c64e87e5010a))))) (q (q (q (q (w 0x354073823f0052 0x19a418d82a711ae 0x95c12a85d5110e 0x3cec1538e330426) (w 0x27c43d481e305c2 0x2a561538fc692af 0x2ece14f83250f51 0xc0ac8c8d114d)) (q (w 0x89c77c89569783 0x35fc14f82d50392 0xa5a4abc2a703aa 0x174c6528591046a) (w 0xd9c1db862c852f 0xa7c1538e330b4e 0x27c43d4459185aa 0xa5c2c88d1f04f6))) (q (q (w 0xb5414f82a712ae 0xa5e54a822705b2 0x33d213dc27b0f51 0x3e0c7948fb300ea) (w 0x176c28c87111156 0x126423b8ced097a 0x84c008864d0c8e 0x7547bf85791e42)) (q (w 0xa7c1538ee91c46 0x3f7c0848e1f0206 0x4616a89f10cd2 0xdd42bcc1792121) (w 0x22544158d950b23 0x23143f088a30f42 0x39d470b83528c5b 0x4242415c16b0bb6)))) (q (q (q (w 0x3e7444c87a51b92 0x23161f488a70fca 0x3e0c7d98d931b55 0xc32a87111156) (w 0x143c41580110c5a 0x42416a810313e2 0x3ca2008c2a71fbe 0x4415389578a32)) (q (w 0x2fde7888f148023 0x1f843d090ad1129 0x335400848839106 0xc416c82a70cd2) (w 0x11b432440119fbe 0x236a44acdff08b2 0x1d5c7944bf9854e 0x1c444558f831f66))) (q (q (w 0x17345878821023a 0x138c59447578cd6 0x54c350871515be 0x136c3318f149823) (w 0x3e0c7d98c11023a 0x1c444f8829b08b2 0x27c44158bf90eae 0xb5407382a5054e)) (q (w 0x3f7c08180110212 0x1d5e1348a768537 0xa6e14d82a71c85 0x20ae687831904a9) (w 0xc6c2d18a9709b5 0xca43ad8829112a 0x27c40848631064a 0xa6c152829f05aa)))))) (q (q (q (q (q (w 0x30461538fdf0022 0x1e943c18bdd110d 0xdcc2214bdd91ae 0x25d440d8bd886e7) (w 0x14fc3f48a90983f 0x27c42eb8c1f09ea 0x307e19880088fd3 0x27fa613ced70b36)) (q (w 0x31961b584590636 0x31945488bd921d5 0x19ac61387e91c0e 0xa7c15282a717f2) (w 0x44018810905b2 0x3f7c16a829b13e2 0x309e08e88208fd3 0x18f43d4833315c5))) (q (q (w 0x170c5448331079e 0x12f4548853712d2 0x2fe44f889d10cd6 0x4414d8c110fd2) (w 0xb5414f8fdf0206 0xa6e0e48f548023 0x27c400889e70cbe 0x27c414d453785aa)) (q (w 0x1a8450b8fa28537 0x14c41e747e982ae 0xca40b589351562 0x1fa4039902a8a63) (w 0xca412f82930a62 0x170c21885fa8a63 0x86c1dc8a870082 0xa0429880028083)))) (q (q (q (w 0x415c32384770082 0xa9c14d87a90b3e 0x1416c80e7053e 0x14dc16a89f10022) (w 0xa6e58c810c8083 0x106153804111b5 0x2b24218c51b144d 0x191c52683290666)) (q (w 0x2fe47aa81c90b3e 0xa9c4f88041020e 0x10600882d5054a 0x3062298cfb71141) (w 0xa94477815b1056 0x435c02082d9053e 0x75400880051766 0x14de1948107054e))) (q (q (w 0x2ecc29b83290cb9 0x9fc48a8e328a6f 0x27c429b465d8426 0x41c28d8ffd05aa) (w 0x2fda29bc011054e 0x22542cc8431152e 0x40448578f551c66 0xa7c15289f10cd6)) (q (w 0x10400282d905aa 0x146c7fe8f0103aa 0xb6600882a7020e 0x8d43d490d10cb9) (w 0x14dc4f882d91932 0x3c040b28ffd078e 0x41c09a851b1f82 0xb5414f82a5054e))))) (q (q (q (q (w 0x2b1216cc0410022 0x3d544ce8663090e 0x16414b84dd1736 0xa5e008813d0a2e) (w 0x191c14d8b7b136d 0x8d43d482130c9a 0xa9c28b82971932 0x44002829f054a)) (q (w 0x43416a89f105b2 0xa9416c8011000a 0x145c08642978006 0x19762438b9a8a6f) (w 0x20ae46b826910c1 0xf5c244865d1e01 0x145bd86490536 0x3d546ff448993e2))) (q (q (w 0x175c14d8b7d0c92 0x14dc33589b709b6 0xc6c24489f1000a 0x10416c8297047e) (w 0xa9c152829f0022 0x3874324429785aa 0x3c744ea8e6c8913 0x24d409690a48cbb)) (q (w 0x2d244ac16b1d22 0x385403382190426 0x5ac7488935025a 0x3c442a040b58ab2) (w 0xa9428984891c3a 0xb64008800505aa 0x21c05a4489852e 0xa9c7198489126a)))) (q (q (q (w 0xb6400882d5053e 0x2d618c816b052e 0x2d4244c3332095 0xca447740b585b2) (w 0x2d60b580b50ab3 0x2f7a49ac51d0219 0xe5a4e8c005027a 0xf841ff49d58916)) (q (w 0xd941e289d500c2 0x2742030c0050536 0x2bf4030864916f6 0xc6418d893513e2) (w 0x4416c8297000a 0x18615382a505aa 0xc47187e90e21 0x18403680870132))) (q (q (w 0x10400880e7054e 0xb6454a80b5052e 0xc242cf8e328023 0xb8471482be8083) (w 0xa9c3d483090082 0x1ffa020c011053e 0xa9c33484ef04fa 0xc9418c8bc1053e)) (q (w 0x78c79a40618652 0x20473e40b58646 0x14dc775821d0d3a 0x5740018e3102b2) (w 0x3cd4105835302d6 0xc9405a83290646 0x39c16e81d71786 0x3ea2030c06105be))))))))) (q (q (q (q (q (q (q (q (w 0xc940e9855715aa 0x157419488bf039a 0xca4277406180c2 0x155c2ae81d115aa) (w 0x2d603083050602 0x566182834f1299 0xc0472a82a117ad 0x2d40ac8325060a)) (q (w 0x1324307406180c2 0x5664868cfe816b 0x3d320aecceb13dd 0x54c3ef429b8612) (w 0xb663708927125e 0x8e2180c6a11d39 0xfc21a7c1d11d6e 0xb0472047e98826))) (q (q (w 0x188475547ff841a 0xa0c1a9490d8606 0x3c42414283834e 0x5924a6c4a3126b) (w 0x37e24eac05f202a 0xb8416f832503c6 0x101c1ea840493cf 0x237c4f787d4880f)) (q (w 0x5743e848df9142 0x5ac43b8f8f033e 0x285e0cf8e1c82bb 0x289e1948e210005) (w 0x7bc543c3231bf9 0x104571c2dd03c6 0xc1c4f88a27064a 0x2b8a513c3291b42)))) (q (q (q (w 0x27c419289e70022 0x19aa4f3cda1060e 0x2ece5138ae38a1e 0x360c5e0c01105c1) (w 0x15cc6ec4bc3860e 0x441948307057e 0xafe6d08bc31766 0x17441918329140d)) (q (w 0xafc16f80e702ba 0x279c00185231766 0x289c2ac81a7060e 0x5766d08bc303ae) (w 0x285c86080d3100d 0xc9416f86a7096e 0x2f0c0ae82a71c32 0x36841838559033e))) (q (q (w 0x221a0aeca2713ce 0xca42e682bf8c9e 0x14d4030457382ba 0xc1c35385730cd6) (w 0x15ce1928bc30ab2 0x386c2b98e2d150d 0xc1c4f88bc3064a 0x36fa0aecda102ba)) (q (w 0xcc411a85fb0c7e 0x18440e48b6d047a 0x19842fd4573854e 0x84418482171b7e) (w 0x66470e464f8c22 0x17246f88343139e 0x1d9c10785fb0cc2 0x193c70c8a2505be))))) (q (q (q (q (w 0x189c0ae85731c8a 0x18446d28b0f0552 0xa9c6a38aaf1562 0xaa633585cd10f6) (w 0x142656485090e71 0x7245b686411525 0xaa42c685450a12 0x21ec3088aaf1562)) (q (w 0x369458785cd1a8e 0xaa6153815d0cd6 0x36346728bbb1109 0x6443298c9f110e) (w 0x2134154887710fe 0x351c308861902ba 0x1e4c153866b0b9a 0xc82154c66b0b9a))) (q (q (w 0x2b5a284cc4b162e 0x275a2b9c0330062 0x8cc76e402b8056 0x193e2538afe8b1b) (w 0x26a243dc05b2181 0x8cc3ff89a99bee 0xb0410682a7157a 0x217c54c878e93af)) (q (w 0x1a8447c86d90692 0x3a145794a878d46 0x2c76e80d70b1a 0xb7c4eb82e29527) (w 0x15d44c949d7854e 0xb8c4eb80db0a9a 0x36e15380071526 0xa9c1718a610cd5)))) (q (q (q (w 0x29862518aec9327 0x1db43b087830ec6 0x1cc6b247638eea 0x1d8e4718e8f0ec6) (w 0x216c42c8f8d10c1 0x238c3b189c31c4a 0xffc204841f12ea 0x135409c904b0bae)) (q (w 0xcbc5558641092a 0x275c08e81d70662 0x15cc0018af3155e 0x157400481f50056) (w 0xb7c10686110586 0xb0e33582a705c6 0x574161813d036d 0x275c33580db0552))) (q (q (w 0x1256153899305c6 0x12540f785d51ead 0x19ac15382e313ae 0x3d5c1728e18892b) (w 0x54c35086d91642 0x21343d987d102e2 0xa9c1978eef023a 0x264e0ae81cf0662)) (q (w 0x1a9442d8e1310b1 0x1f4a4e1c15311ee 0x1e9c3ea878714c2 0x1e9e82589c30f9a) (w 0x1e9c43088f70fc9 0x107c4ba88e30ec6 0x42426a83ff0812 0x47407385730056)))))) (q (q (q (q (q (w 0x152c57982a7155e 0x4f40e24763a096 0xc5b682e50ec6 0x36c4c985d50ba2) (w 0x3bbc0e881c901ce 0x73c19882a7065e 0xcbc777813902ba 0xa9c0ae81cf0662)) (q (w 0x34cc6e781fa8ec7 0x7ee0e582c71dbe 0x1e9e55e805713a9 0x1dc46c68f691059) (w 0x21dc8238881110e 0xc63985d111c6 0x3a9411380570f4e 0xd0c0948abd0372))) (q (q (w 0xaa43b180db02ba 0x125408181fb020e 0x21da416c2a70cd6 0x17c15c84dd09ea) (w 0x60c4428abd094e 0x21d43c9829b026a 0x213472287b30fea 0xc43c88631102)) (q (w 0x17f40ae85d30ba2 0xaa43b180e701b6 0x125408181fb020e 0x20b419982a70cd6) (w 0x2af43d381b8905b 0x40c0fd882d0272 0x1d8c06d82a702ba 0x1e9e154866b092a)))) (q (q (q (w 0x1e9c24a80db0219 0x3bd4428482d8cd6 0x25d447187750faa 0xc2eb83ff083e) (w 0x12342ae837d2036 0x152c579861119ca 0x1541a1904b1bda 0x39c0ae812d00ba)) (q (w 0x7ec3d382a90ec6 0x125441682a70cd6 0x5dc8428002825b 0x1b5c3fa87890baa) (w 0x47409687f10dda 0x19ac06d82a902ba 0x4b63d3849501ce 0x2894184837d1481))) (q (q (w 0x20b650d86bb03ae 0x20b43e6908b0ed9 0x107c4ba88e30bb6 0x39c086848d07fe) (w 0x1844557855d1c82 0x152c00185d715e6 0x6e402b805f044e 0x5740968abd043a)) (q (w 0xaa424a876301b6 0xa9c33581fb0f4e 0x47443d8abc825b 0x1b640bb86a102a6) (w 0x289417283470f26 0x1f443fa826903d6 0xc440884d1c8a 0x7ec09685d30ba2))))) (q (q (q (q (w 0x39c06d82a702ba 0xaa433584950ec6 0x3804550412d8f4e 0x129c4c68aff0feb) (w 0x5dc1a388850db2 0x1e4c43a82690612 0x22044268e450fa2 0x225a1a3c2e502ba)) (q (w 0xb6457f870f0902 0x1e3c5f4884e85b3 0x25d448b82d90f9a 0x2482583ff0612) (w 0x18642ae812f09aa 0x1844557811d0882 0x17442a5880315e6 0xa9c0ae8003068e))) (q (q (w 0xb940158573000a 0x193c44242d99c32 0x21d430c830902ee 0x25cc72287d10f26) (w 0xb6411f85d51a66 0x386408482e50582 0x5743b187a7025a 0x39c33582a9054e)) (q (w 0x54c3e6412d892a 0xb660c1879c8553 0x9a418d8db115a1 0x3e8c33585cd11a6) (w 0x5e41508f2912ae 0x3e0c4518d950c5a 0x1c4400182a508b2 0x13fc87543479f66)))) (q (q (q (w 0xdbc28784f51522 0xf2c1fb816889ff 0x317c09c8b030cd6 0xc15083470a36) (w 0x236c31984ff1146 0xd1e15284590022 0x37e46e58fc11a5d 0xc641988b7b1042)) (q (w 0x19ac2ea8d150636 0x236c31982311b4a 0x18b615284590022 0x234c271826915a1) (w 0x365462d8b0f124a 0xd1c7d981911f06 0x18b400182a11f46 0x236c31984ff1146))) (q (q (w 0x19a459e82d28c9f 0xd1c62d85990c9e 0x18cc1b781d50c5a 0x15dc673888285a7) (w 0xc33488b70a36 0x26ba1a3c5991292 0x2c3c49288d309c6 0xa847d18191068e)) (q (w 0x25247948fb30006 0xdbc0ea8c5b0b32 0x236c31984ff1146 0x6e41118008868f) (w 0xb8c12a83091f2e 0x15a412f81d705ba 0x16bc2d98f010bc6 0x33bc5d8806d077a))))))) (q (q (q (q (q (q (w 0x1c6c37b872713ea 0x175c2078d6d0e2a 0x19ac466863311a6 0x22ac79483750292) (w 0xc2432345b39f06 0x2d1c1988d0b16f6 0x5442d9462d91b6 0x138c316859d076e)) (q (w 0x13fc451836f124a 0xd1c16988db0c66 0x108e2d1842282a3 0x19040d587670179) (w 0x436c5c384230776 0x1b43bf841f007a 0x1c441c08a3300e6 0x3e8c09d81390dd6))) (q (q (w 0x574001880711a6 0xfa42ea8ffd0b9a 0x19ac199814902a2 0x236c31984ff06de) (w 0x424205ec34705a6 0x1f240018fb31b2a 0x8c47d183750e22 0x2f403089570a36)) (q (w 0x228c7c183471156 0x2f646d863309fe 0x1c447d98d950af1 0x228c4ab851b06ea) (w 0xca442e41518006 0x1a8c33f8b3105a7 0x13f4131434782ae 0x13e42e68bb88847)))) (q (q (q (w 0x18cc05e866b06ce 0x15e646d84230a32 0x228c2508fff0f41 0x17541fa80030a7e) (w 0x11dc51c866b0292 0x18cc4698b8708e2 0x5747d188db0846 0x11f42bc88d907d2)) (q (w 0x146457e88ab06ce 0x2be4238892487eb 0x2b0c7d9442398b2 0x17e4455840906ea) (w 0x342c1408d7f0b3e 0xcc47c188a3108a 0x255c28b850f0462 0xca47d1832d1b4a))) (q (q (w 0x15e62e788db03aa 0xdd42d9cbfd0905 0x128445580fb05e2 0x3e0c2bd8711108a) (w 0x145c28c851b0462 0x15e446c81d512ae 0x62c1988d0b0502 0xca47d183330f7e)) (q (w 0x4e480f457991b6 0x143c2bc88a28c5b 0x2fb45b845799b4a 0x15e23b1c2f10c9f) (w 0x39222bcc8db065a 0x36ac3d047a7a172 0x208409c87111007 0x20b600380051e52))))) (q (q (q (q (w 0x3ecc7d1868d1e3d 0x143c0308f830e22 0xc4ab85170a36 0x22aa42ec66b0af2) (w 0x22dc7c18d7302a2 0x236c33585170a1e 0x18474848758af2 0x52428d83330a1e)) (q (w 0x236c43a88d910ba 0x17c1bd8ba490bb 0x2eac39484d310eb 0x21d2441c4310272) (w 0x21d626d84dd0e52 0xd1c4558d2b13bd 0x3a640a880810496 0x1c444518d951f66))) (q (q (w 0x145c28d850f1f06 0x2174422866b12ae 0x15e400188db03aa 0x277c6958e7a8497) (w 0x2040bc80ef1156 0x228c6ca8fb302a2 0x146c2878f830e22 0xc0ea89570a2e)) (q (w 0x92c12f866b02a3 0x1c54724424b8af2 0x52441284a10d42 0x128445148259146) (w 0x217627184f51c92 0x266c1e5805f09a5 0x167458c90f6916f 0x19a40a487a692e7)))) (q (q (q (w 0x299c16747a79146 0x5a40b2819b01ce 0x1b4c124806d1bae 0x23643d387210d0a) (w 0x22dc62f873112e6 0x267427c84f5043a 0x134c0ed84e309fa 0x233431988451106)) (q (w 0x172c455800311b6 0x19a42bc85cd1336 0x273a3d3c1390496 0x13d487688b79516) (w 0x16dc37f8f7b1146 0x11241338f2d01d2 0x1b46a28a6d0efe 0x16de0a481071272))) (q (q (w 0x108c33386c92195 0xf1c45184f521d6 0x20840028f0101d6 0x233431988d90b6e) (w 0x266c79485cb0006 0x3e8c33485790b9a 0x4e412587a70652 0x387c2c345b791b6)) (q (w 0x2dec21887311272 0x415c18486c90c8e 0x3e8c68585b70b3e 0x1e9c194832d0662) (w 0x15e400188db0272 0x92c2e685cb0cd2 0xb8470d86ea8b0f 0xc2458c8487136e)))))) (q (q (q (q (q (w 0x18cc1988d0b20ae 0xcb42bc85cd1336 0x92c33484db11b6 0x16dc43a84d28b6f) (w 0x15e42e6899b11b6 0x1e822dbc24b0cd2 0x1cc642281db1662 0x415c3d3c3311a15)) (q (w 0x386c16d4939865a 0x2a2432083310636 0x1cc485e89391632 0x55437586a30cfe) (w 0x18cc2db811d027a 0x266c2e588ab0292 0x161c38880810cd2 0xc12585cd1e52))) (q (q (w 0x236c1948fa30af2 0x16745bd864485b7 0xb6c27e899d1632 0x17ba16dc8db0c66) (w 0x5244ce908d1dc2 0x76c07d89828b6f 0x2f4326884505ca 0x16dc1b283670b3a)) (q (w 0x266c0a488db0c66 0x161c38880810cd2 0x3e0c1ba85790006 0x22ac2e68f2905b6) (w 0x200a2dbc24b0b96 0x3e0c2db85ef8932 0x22ac334814905b6 0x3ca42c387110b96)))) (q (q (q (w 0x15e4001824b0b9a 0x14613815485b7 0x209439080eb124e 0x249445184e310ba) (w 0x19a40a485ee8b6f 0x15e400185870e22 0x22ac2e68f291f06 0x16da2f7c24b0b96)) (q (w 0x236c1b2836721d6 0x266c0a485cb119a 0x161c38880810cd2 0xc12585cd1e52) (w 0x3e0c16d88d90af2 0x128441680ea8b6f 0x21142f3853f1146 0x267421185ed0cce))) (q (q (w 0x3e0c1ba85ef0b6e 0x19a40a488db0c66 0x1c4404085cb1156 0x92c2e68f290b0e) (w 0xb6c46c85790006 0x31645028af88b6f 0x6ac05f45e7933a 0x8540358035014e)) (q (w 0x7240f482e10666 0x17145bb45ed800a 0x17162e685ed0bf6 0x1c8427184991c91) (w 0x97c2f490c51496 0x24fc54583b70b8a 0x233408483850cea 0xd942bc85870292))))) (q (q (q (q (w 0x17342db85e706ce 0x36847d188db0c66 0x1716125866905b6 0x3aa2f4c4f5116d) (w 0x228c46c85cb0b8a 0x179c1b283670bd2 0x19a42db85cd05b6 0xb6e46d86330496)) (q (w 0x76c7d980ed068d 0x1c4404082db108a 0x5244558f290b0e 0x92c33485cb0b9a) (w 0x92e46d85790006 0x222a16dc3470f41 0x15f42cc83478652 0x92c46988db03aa))) (q (q (w 0x22ac1c382c90292 0x1a840eb81db0db2 0x29ec0a4815705b6 0x64c16942db91b6) (w 0x42cc45581db1f66 0x1cc794877f083e 0x236c16d806d0102 0x1c12588d30c66)) (q (w 0x93c5a542db86ce 0xcc45bb43878446 0x10d485b45799ab6 0x88c1b2838700d6) (w 0x15e419489f3049e 0xf2c03a877f007a 0x236c33585d51e52 0xc0a68365000a)))) (q (q (q (w 0x3e8a16dc06d05b6 0x55c35086d91cee 0xb6c1948fb301da 0xada16dc14911b6) (w 0x39644104387881e 0x1c00283e9081e 0x92c4698f292112 0x3e0c27a88a309c6)) (q (w 0x28622bcc8db0292 0x10142c0825f0812 0x7bc04f85d504b6 0x161c73980028b0f) (w 0x1b844fa85790702 0x75442e87210e36 0x92c46988cd11b6 0x3e8c46c8f830292))) (q (q (w 0xd9c1b280bd1b42 0x1e822bcc2db108a 0x24bc36c86a115e2 0x16de12588d30cf6) (w 0x19ec12d88f50e85 0x7bc04f85d50b0e 0xe0408e85b70006 0x3e8c2bc892509b6)) (q (w 0x3e0c22c80bd1b42 0x52412588d303aa 0x21141b38365000e 0x34dc3bf40bd85b6) (w 0x41cc01a88ab0116 0x92c46981d503de 0x7d42be45798212 0x15e40018fff1156)))))))) (q (q (q (q (q (q (w 0x36844518fa305fa 0x2c6454583b911b2 0x19d46608fb30932 0x211405e83850212) (w 0x234c31981d505b6 0x2f61b281490496 0x26c41082eb1831 0x140818169013a)) (q (w 0xab216dc139000e 0x145d28229039e 0x25d452842eb800e 0x20846ea8f390652) (w 0x28040b4816521be 0xb6c26982eb0136 0xd9c05e87e10272 0x14125863311b6))) (q (q (w 0x3b8464740bd800e 0x18cc05e899d000e 0x193c38842db91b6 0xbc416d811d0272) (w 0x25bc46c83291f46 0x26740a4824b1772 0x211446d8633017a 0x356c68542db9f06)) (q (w 0xcb42bcc331063a 0x4743888bdb0efe 0x3ca44108431077a 0xdac13184590a5e) (w 0x52412588d305b6 0x2f44ce8007000a 0x253a16dc8db0c66 0x1c4413480fb0102)))) (q (q (q (w 0x3ca419484311f46 0x234c1b5826308b2 0x267400381490496 0x3e0c46d8633017a) (w 0xbae17584d28b0f 0xbaa2dbc0070272 0x1b641a342eb800e 0xbac08e8b710d42)) (q (w 0x161c5dc85b70e22 0x234c7c182db0006 0x2f44ce81490496 0xb6e42288db0c66) (w 0x1b2436c83010921 0x2be47d1888b0716 0xdbc5dc84490652 0x26740a4824b11a6))) (q (q (w 0xc16d8633017a 0xbae46d85b70e22 0x107c1c583c307fd 0x2040398f290efe) (w 0xc061b5863300da 0xca47d1837b1465 0xbac1a3c30111b6 0x1c0a4824b11a6)) (q (w 0x16dc388800305b6 0xdba175c11d11b6 0xbac6478449068e 0x234c00185b70e22) (w 0x2f400381490496 0xbae16d88db0c66 0x1bec70684a90f41 0x22d4437880919e6))))) (q (q (q (q (w 0x2d7c3bf4347881e 0x94c127834700ea 0x2f943df866b1146 0xcb43158d0b0666) (w 0xf341b580130292 0x88c1ed83d5077a 0x1c44333800709a6 0x25ac1ec8a011e52)) (q (w 0x92c46984dd09a6 0x18cc05e899d000e 0xd1e17582db11b6 0x1c44422811d106d) (w 0xd1e1a38fa30272 0x27c1c583c31ef9 0x236c19483468923 0x97c743868a868f))) (q (q (w 0x10146ed84091826 0x27c1c5891905e2 0xca457c8d151f46 0xdbc5dc844911b2) (w 0x211416d82eb068e 0x52412588d303aa 0x236c31980bd133a 0xbae0848caa85b7)) (q (w 0xbae17583f51f05 0x18cc4ce824b06de 0x1244131434791b6 0x18cc05e899d068e) (w 0x30521a3c2db11b6 0x2a0c1b5899d0d7a 0xfd418487a687eb 0x4245418fd1053e)))) (q (q (q (w 0x236c31980bd000a 0x29142bc429f85b6 0xef43888bdb0efe 0x3e84297811d0272) (w 0x234c1b5829f1042 0x1c00281490496 0x236c31980bd133a 0x3aa214fc3471e52)) (q (w 0x92c1b78af90892 0x18cc05e899d000e 0xa7e14f834711b6 0x7d41c7864305c1) (w 0x42433585d7166e 0xfd60408a32868f 0x208409c87110636 0x234c0ea8f29068e))) (q (q (w 0x1c00281490496 0x3e8c14f800305b6 0xc0447643479f8e 0x98c4b581390e22) (w 0x52412588d3068e 0x236c31980bd133a 0x3f1c7d1829f0006 0xdbc1758346853f)) (q (w 0x2f44ce82db053e 0x2f6125863311b6 0xc8214fd01d0dd5 0x26dc02f8b870a9e) (w 0x4f427a8ec71bd2 0x3d0c35c81e085b7 0x11746b68b3b0b62 0xdf42af85d11e52)))))) (q (q (q (w 0x23fc4ac82db1146 0x19ac73986d90dbe 0x233445a886f11b2 0x92c46982690292) (w 0x7fc19987bf0592 0x8fc14f86331eaa 0x3b5a0f0c8db017a 0x7ac8578e290916)) (q (w 0x7245be85d10b36 0x2dec57042eb8612 0x3ff44b589d11632 0xc2433582eb0bae) (w 0x2c09e8f5503c2 0x18cc46d81d5053e 0x78611f80bd0496 0xcb46858b7b1589))) (q (w 0x21d427e899d1632 0x2c269822521ce 0x1c4456087a0844b 0xa6427083f702d2) (w 0x2e944cd80d50e52 0x52431982250dd6 0x92c469823f017a 0x89646d81e1108a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1425454),(4,1026919682631073927),(6,1026919682631073931),(7,9335174030109896605774),(8,136901480046743),(11,14362787926),(12,1188999232510689289),(13,8296332496021207130562548075782162),(15,827042477460455760500823244872),(17,846849518089030855946956030024),(21,133602944868487),(32,9298280534813437223084),(37,55497419007051623021921723318199173186),(38,8377647825138995449960361045000223),(45,133605092581515),(48,123160269168823),(52,544755278406032920444406988938),(60,122406174417886809864421391),(71,8191142586633432547473),(81,601708682713170795202264613038),(83,927837191354318991),(84,117659959279767),(88,4624926718781908451817054773846159),(90,1099011914909606109),(93,4543774792309250200229201235263628),(94,133055806234738),(97,708186330525489717430808944659),(100,465561775529117575319551556915063255744546),(104,549711876184927797274760921228),(109,133606703292563),(113,1013431975707648145),(116,1072111387911702669827462397966),(117,74961887318280646809296993),(121,1139536065151107231),(123,136905506996405),(135,1085485721589465289),(137,8818512056613516525702),(145,4206235996806088712202),(146,8191178615430451536019),(150,133605562441806),(152,14362001441),(162,7674638254518985408648),(164,133055806062625),(168,8929296110993961533488),(172,10588994101594923728925),(174,12953509966),(179,2454451367925200256179305359605778),(195,1508741612518481937),(199,123158188392481),(201,34154552728566677006180377),(218,194621209395299),(219,91819019944070),(220,94018043199622),(221,98416089710726),(222,124804368777350),(224,14905419600110310195234),(225,92918531571846),(226,95117554827398),(227,99515601338502),(234,1982691),(239,10847144907794660253702),(240,8929224031405664116783),(246,8965946382771337650327),(251,819750800968704134),(252,1035929631336022183),(253,8966194080751245738118),(254,1035927981128999046),(256,932325396946477086),(258,2271889873848535090615370587144226),(259,1139544311220289714),(274,616567288394749612985321791535),(276,95669055742090),(278,139104530219189),(280,1089993717652512882),(283,918831641232777354),(284,1121528813870252205),(288,103375628089502813068115986),(289,11142342363015744405542),(293,16242319474),(305,1089992070465708237),(310,960738189015586725192555298833),(312,589328375662908828270603133070),(317,72846193157825370428661928),(321,1013416031379906705),(324,58337312421501896743944225),(326,9298253493974353764530),(331,1121509569195303063),(333,1121529913381675177),(334,106394807174001837384319055),(336,106115153797167),(340,86445280363774218103635990),(342,1089971177462849682),(347,29319845686869884500394006),(348,1349350272047792569611518550783156927389179926),(349,932332544577454225),(350,869295895166124152),(351,16913121358),(353,4929219813218712922938154501193863),(354,95669055742095),(361,139104462192704),(364,58278478618653),(365,9335169525961117646987),(381,131953677688944),(389,1121529913448865973),(392,136352328261814),(394,136351858475181),(395,123154966519841),(410,62871780292669494613074056),(411,87971601793166),(412,11843318655411645177888),(413,8966153548904489402536),(415,810742502202146832),(416,85771571437601),(423,9187573055923462873261),(428,188022327369750),(432,1950157048700657686),(433,14794739153262386675778),(441,156546505898354162084869479295900759179270),(444,12027736546106405347334),(445,133053122240658),(446,74962256289212361784475745),(451,279803768724178308412075098134),(458,69521425955105635693084872),(473,4624926719690226215583152151314572),(480,74961665957369359715942550),(487,76473745596118427655340192),(495,9298244511517264707756),(499,53802880862786068028850190),(506,53801368292831764477640735),(510,123314123386405015691821122),(511,936862535504150670),(512,292764214429433881),(515,8781650092016235233422),(522,41210976762154446830191946390020038686),(523,12987016787981905428497),(525,76473524289234388137943247),(526,1008911880117420065),(527,1026937277300465809),(528,5132066196407398642241792841998540),(529,5132063722038993926892287667388622),(536,14765670559),(537,626472924403017505269532049423),(539,596759038434535576228230414534),(541,4868328015543697124120356732862621),(545,19109680895795185690677187267669344262),(546,1085489569879695499),(547,1522279351851835410),(557,9298023790046486437952),(558,34156139337725794375295008),(560,549706433878633453079281008662),(562,931043344219167655751412285492),(580,139101107109921),(586,1094496767523864654),(589,626472622208505632654697898199),(596,123314123386405014953541657),(597,136355415507033),(598,1950094376470568985),(608,136354476007638),(610,819754099772031030),(617,1089971176791556242),(626,123315045737123898500644930),(631,1135040159085330600),(637,125359158263965),(639,626472924439924505864966930636),(642,68917073752784907527233681),(644,8781650092566125101195),(645,9335065933273478963345),(664,1080987070233444441),(665,626472622171621156103438893176),(667,1004389588456849542),(676,120960373612683),(677,1884387),(678,16040878255),(679,136355885244595),(684,136902151168160),(685,132507124932816),(691,67103131485900327661568064),(694,75264635376620353927921863),(697,133604018937991),(699,71939646596776410226499790),(701,596756922740528242234702028969),(708,963870385950048399),(709,34155733468823776454246414),(710,100616925012115),(711,13282160193960348811304),(712,255044967790932804961032200217),(722,1117024664621465800),(723,1080992019110232232),(724,623996742093050392255105949896),(725,5030631862748276263157399928823974),(726,12618036865563303231567),(729,26599578080278379107713046),(736,1035945575395172486),(739,131957301805228),(740,138554371711148),(749,123155906691105),(750,710614156725252678529719926816),(756,626470506071762930094667628748),(757,9187564047624293810392),(769,37481017459623292949651474),(778,1139544311555932373),(781,13724936101522781667380),(787,133606837969077),(788,76473561187222836313997518),(789,1117027414004367540),(790,118209446797471),(791,1135043461982617780),(793,1982693),(805,1121530463204868153),(807,26296534905579584641818650),(808,1040445325121503367),(814,23879015370789649801011222),(815,9335174030106943537182),(818,1941725),(822,14351864145614343323654),(823,71939277558301695017074823),(824,14499438098204019736582),(825,19948530528354027813552134),(827,73450656270318310633513105),(828,14942159955973048975366),(830,15089887040847405711394),(831,3449143),(832,36890539525712452315611871675955798038),(833,3514655),(834,3547439),(836,2203913),(838,1292599617871151129),(839,3350797),(840,3481873),(841,3514641),(842,3547409),(843,3449113),(844,3514649),(845,3547417),(846,14206428078128464511811598),(847,130845172359183),(848,3383583),(851,9187573042176412975271),(852,1135039061318017102),(853,8781587041620981964945),(854,14794739135668052885538),(855,14499591248083033849922),(856,3187015),(857,8191142586633432547467),(860,3350823),(861,2398292928205697630240),(863,3481903),(865,76473745663680668403204275),(866,138555110105300),(867,911196412064140109638250856502),(869,2892087),(870,29319845682366284873023505),(873,3547447),(874,3350841),(875,711649014735487006),(880,3547457),(881,1949911),(882,16617236399593237087901235419493253126),(883,14942313105852063088706),(884,1035908187906162790),(885,1089951383434608754),(886,1080944184179867760),(887,15052993570294320398402),(888,702641815480746012),(890,1441214007528063023),(891,3383631),(893,24181431311140196295327758),(894,3514703),(896,3187027),(898,34456821063449881121734662),(899,136354476007629),(900,3449175),(902,3514711),(904,16241639454),(905,1116972981198831736),(907,16913006656),(910,34155991763778151360233489),(911,80273610948714),(915,3383655),(916,14161395859),(917,3481959),(922,91278068836016347458822161),(923,8892357587952868188320),(924,16645005533),(926,16912924726),(927,15906513073),(932,16711983320),(933,73450656270314461604733078),(935,1896081971361808440),(936,3579064710499651502097),(939,111225787599529898595065903),(940,9187568545176607203530),(941,6789212565475876470904),(942,2810177),(943,1949855),(945,36573216069575572493426714),(947,8486331036855090684078),(948,1094493471136932041),(953,86444911428887246354432014),(955,515044718053547161499015979144),(958,1080977169931051089),(964,80273610948632),(970,626472622208456085910695657610),(980,1026919683100868776),(981,16926990841650492131713038),(986,931005871429744064899861381174),(995,8781686130709462900941),(996,86867928686625),(1011,1135039612752363721),(1012,12322933991431280402446),(1014,819735405792378934),(1016,864771402066083904),(1018,846824435866795027613241040921),(1019,8356949515742184425547805761994777),(1020,963869287847886934),(1021,1008886590141939808),(1022,599227663629856379279237185567),(1023,1026922431410167975),(1027,97868213076106),(1029,297137346941367964621597106216),(1031,1950089428668399638),(1033,1135006073687965820),(1035,87971601817742),(1037,9187505493132019638479),(1038,968389930576674995),(1039,1121528812863496361),(1040,73148203404937372401549450),(1041,12986944724889504055321),(1043,1121529913046376658),(1044,76171514204269011489185972),(1045,9298239982621621100591),(1085,1094468728299643019),(1086,131951798304880),(1089,76473487314677046493692063),(1093,6490985164575116540406651842584608),(1094,1117027412662173850),(1095,36573216092080926179401742),(1098,67707963330589665793237025),(1109,16242229350),(1113,2398328948755641090070),(1122,5111736740246034038280858540302368),(1133,2064626),(1135,326708294157513406181957256344753058005006),(1136,864786793550454801),(1137,1080969473349263407),(1138,12322934001327489499206),(1139,125359158403281),(1140,8781650092016033931406),(1141,11142342353119804121105),(1143,1135044008248533152),(1144,9150621011627119288416),(1145,9150593972441799458873),(1147,19647110820264355939139598),(1148,3449209),(1149,299615645461891771489036132384),(1150,1292599621294161976),(1151,3383599),(1152,116009685147786),(1153,36574286124867380446691360),(1154,569488992246759864536675057696),(1155,36574286124865180886564896),(1156,12986944725439260139551),(1157,13873054991866326212696),(1158,9187573055923462529205),(1159,279803768576604364068803043350),(1160,4464580488031405129753),(1161,999912927401263243),(1162,1139533863913267344),(1163,136354475982937),(1164,9150666051479267893455),(1165,8781623074816718921863),(1166,1026940026280878283),(1167,589328375662890811123247399054),(1168,66527567552569),(1169,13872496542763283316801),(1171,3547423),(1172,111526358554691710335696904),(1173,11142297321521979711530),(1174,123153423212631),(1175,11806425149669892284448),(1176,76473745663674068514472104),(1177,999920077112467595),(1178,12617969311017995788313),(1179,133602676392070),(1181,11437526296992653131814),(1182,76171477315281164491440278),(1183,999917328803635350),(1184,14508844018487257410519054),(1185,10551974489564368805902),(1186,995401079087431744),(1187,1026944424863858842),(1188,1044962122311065775),(1189,1139547611231568050),(1190,12618009843414642122777),(1191,2398292919958622093326),(1192,10537107520),(1193,8191286710067912761498),(1194,1085494517749383337),(1195,16242171982),(1196,3514721),(1197,10588822942266880737311),(1198,9150512907648506642489),(1199,3481935),(1200,1134987379708313724),(1201,626472924476808986263375249577),(1202,1026944424931369167),(1203,1040449725382910154),(1204,1139536065151606984),(1205,139102114128026),(1206,133605160050886),(1208,1089956331773804658),(1210,1026944424327389391),(1211,3383607),(1212,36574286156372784414244886),(1213,1445722008624758840),(1214,11843201539279130247199),(1215,19647073926779507122053142),(1216,2810167),(1217,195611453197918226425913270294),(1218,16980418780),(1219,9335065930524431892640),(1220,1292580927314640918),(1221,26599578080260235488083990),(1222,3383639),(1223,3088727),(1224,2547999),(1226,1292563332980850710),(1227,26599578080273431238426646),(1228,2810191),(1229,122059616534675),(1230,139103523545288),(1231,9150593984536427307062),(1232,1544788004408262688),(1233,9298028306845622304814),(1234,14315123807345938333762),(1235,1139547611231617208),(1236,8966149043105503215784),(1237,16309330098),(1238,1589797059895279630),(1239,34155733486838174628306976),(1240,122056462221454),(1241,999917878961954963),(1242,7084265876919165763648),(1243,122060556312715),(1244,8191142586083341156491),(1245,999895335215218827),(1246,932341340804694166),(1247,14899863727),(1248,1139547611231699122),(1250,15503990991),(1251,118208238706835),(1252,9187505493132019622091),(1253,29319698112943136232964110),(1254,16174997711),(1255,72846193360510996046348500),(1256,67103500488350641616470155),(1257,1139547611231748312),(1259,133602944958614),(1260,1085494517078286505),(1261,2941271),(1262,4827763193918320733557128191672454),(1263,26599578080260235488075790),(1264,1139547610761928917),(1265,968389382498336903),(1266,1044962120432017583),(1267,12953510063),(1268,1022413884181561479),(1269,15369650290),(1270,1071953480082661515),(1271,14508844000472858901004302),(1272,16711983288),(1274,3481969),(1275,8191322730068435910791),(1276,8523395675534191083655),(1277,11806208971939372072977),(1278,6494024117452704669832),(1279,999914579822854282),(1280,118209245438111),(1281,64987400504012844940984455),(1282,1026938926702100680),(1283,623997044361407791257462669479),(1284,8781650092012006416455),(1285,824252750724522122),(1286,16712007861),(1287,133605831188693),(1288,8302034753246343717021),(1289,19647073926776208520060942),(1290,13872496542762679066649),(1291,616562149648228911029689663622),(1294,2398324455051618361358),(1295,76170591776977940905164954),(1296,226503757856800),(1297,136343804387383),(1298,133603012305062),(1299,15033966775),(1300,1085492868750647503),(1301,13872496542762075086873),(1302,13208332681418425950255),(1303,11843354666614263267366),(1304,11806461178466844147744),(1305,53801368229771473083162638),(1306,71939646596776408078729384),(1307,7084261359569871495198),(1308,9335079444071958790344),(1309,113260436381843),(1310,19647110851799448935407638),(1311,2398328961401299927062),(1313,549710061689456788450974097562),(1315,130853629173902),(1316,1071952929991499918),(1318,1103514963975757970),(1319,8892330556458223648903),(1321,4464634531228745654297),(1322,8781438401940410212494),(1323,1085497268072161425),(1324,11946770591),(1325,1013416029702013078),(1326,1085491220020134095),(1327,819690869933482001),(1329,134156727763127),(1330,11946639403),(1331,136352327213111),(1332,8191106557286322126983),(1333,133605562597523),(1335,72844864978735765826814108),(1336,1013428127551529110),(1337,8191304739859517849742),(1338,133605092835482),(1339,13577366650333239574576),(1340,3449191),(1342,999917328870465671),(1343,68916963067816319242567830),(1344,1089971177127100555),(1345,968374537145409671),(1346,133602072543379),(1347,86749578007165109191245856),(1348,1139544862318362829),(1349,1026944424662982860),(1350,8892402627796627038377),(1351,8191322758109539254407),(1352,1121521666642092236),(1354,12953510067),(1355,125359426871496),(1356,13872496542762007986201),(1357,11409768499),(1358,596758434119136660111943450804),(1359,136903694032953),(1360,12618117929806504124441),(1361,9187577558973267247304),(1362,1121515067424448672),(1363,932356186829086879),(1364,1085491219147604166),(1366,106115020226720),(1367,133605831123122),(1368,1085492869623087313),(1369,71939498815632946306007182),(1370,4464630027627306311705),(1371,9150598492536249622688),(1372,136905573081145),(1373,72241730450702581410390176),(1374,133602945089690),(1375,15237447501882203758617),(1376,279794095952431733781381242905),(1377,29319661219450040407744537),(1379,1013397337668722827),(1381,954875282531164297),(1382,963886330949066886),(1383,977398780709625990),(1384,3579082729848245190688),(1385,12987016787981636993041),(1386,134156727894199),(1387,133602945056918),(1388,1094496769738989718),(1389,13577312604387119996945),(1390,1094498969164882074),(1391,12986944727638752886809),(1392,136905573990569),(1393,1949921),(1394,6715398548333900587023),(1395,26599578134303431016529942),(1396,827009236169709322316370542671),(1397,927853687048913050),(1399,122059885224090),(1400,10551929440923711389721),(1401,133605831098551),(1402,8302034753246612430993),(1403,1071983718934585510),(1404,999920077649854668),(1405,16926990841650492131688462),(1406,15503966415),(1407,4464634531777360625696),(1408,14508844000472858901004305),(1410,29319698144468883111936022),(1411,11437274089914821189654),(1412,113263389532331),(1413,1292586425275514912),(1414,8966117537701803843731),(1415,16175128798),(1416,86871888756769),(1417,1040449725517127830),(1418,932341341543014542),(1419,8781650092566124912779),(1420,1121521666105204940),(1421,1589814654229102662),(1422,29319698112943136233275424),(1423,1544765462205054998),(1425,26296202859679909463449626),(1426,16926990841650492131721238),(1427,1396217593001820182),(1428,122060556353715),(1429,1544752266454679566),(1430,26599578134303431016497166),(1431,29319698112917294823981078),(1432,11437274089914821238809),(1433,26599578080272879938953242),(1434,1116992769119412278),(1436,864757654882017344),(1437,12987052816778052313120),(1438,71939646596776410427867342),(1439,819742003734659211),(1440,1072082975572320985181528924174),(1441,8412715211641354518682),(1442,34156139369260888915304480),(1444,1026944424931369105),(1446,10551830369978246414353),(1447,76473745663681218024734920),(1448,34155991763773204698882080),(1449,1589788262728417302),(1450,999886538786586657),(1451,999917878962176135),(1452,9187573055923462873301),(1453,136351656190009),(1454,71939572589096243238879400),(1455,62870636635062723996123271),(1456,1950088878576943126),(1457,819708462119526429),(1458,1121523865061089449),(1459,111225344855148633803726895),(1460,5050921702712394336472547949453512),(1461,1121520017039089872),(1463,9298244511517264969932),(1464,10551929453568162258970),(1465,26297162157928485549760526),(1466,118209782268051),(1468,13208413754460270772294),(1469,16443654365),(1471,869295345343209638),(1472,9187550532427432263849),(1473,7464674484083645453358037196857361),(1474,4169319980765129392145),(1475,1139544862251253964),(1476,1139547611231781084),(1477,9298276039463033012434),(1478,36574286156395326617550880),(1479,12987052816778589241376),(1480,75264118786712700272099528),(1481,1508759207657734176),(1482,29319845686895725909377038),(1483,3579082724901046706193),(1484,34155069304946488477171729),(1485,122059885199499),(1486,1094496770007425226),(1487,3579060207452397232153),(1488,11437373169657520209951),(1489,139104530301141),(1490,1139508573937811594),(1491,207262304370720),(1492,7932924206644854997131),(1493,122060556288159),(1494,9335151509363786260680),(1495,5030594721826793206153856572547272),(1496,100949475365906288218857546),(1498,1040450275608510671),(1499,1121528814205984976),(1500,76473745650163272316977352),(1502,10551893412126692425745),(1503,819690869933482013),(1504,1121497474567397542),(1506,968387730009702535),(1507,9335147007962980720844),(1508,8296213655892576140887563882962958),(1509,238048629948448),(1510,601707775612878624970067198094),(1511,15680241428789941633041),(1512,1121529912979284173),(1513,175933739245600),(1514,4888650045273050160963861810184224),(1516,9335174029561080512725),(1518,623994322949715681189004828698),(1520,589328375662890810573491585166),(1521,15973671119),(1522,1121520016703463627),(1523,9039449580055466278944),(1525,75264524628593670587252920),(1526,157784281120800),(1527,1103514961828012178),(1528,827011049595584393299989028878),(1529,12618009843415447429145),(1530,71939498950755776856178823),(1533,36573216146123571549315086),(1534,188570606698528),(1535,8191322730618527293575),(1536,544988887400325145),(1537,136905506832565),(1538,4868332964280764831693917704011823),(1539,8966135533403448066102),(1540,5821648315285725622554399351242777),(1541,123709823844512),(1542,86744597003439445391958033),(1543,122060556353611),(1545,34155991687204313848217632),(1547,999917328870269063),(1548,1080990369305968814),(1549,2744641),(1550,326709291889925485768097604504792905023518),(1551,1139536062131273863),(1552,1441205211435040793),(1553,130307027779789),(1554,1090001967278514374),(1556,8892402627796627103889),(1557,1121530462131069129),(1558,103375480398456633684475911),(1559,9335174031210213744855),(1560,1139544311555875029),(1561,103375628089503363965288518),(1562,1026944424931295389),(1563,194068164837408),(1564,999917328870719511),(1565,1008925627905638605),(1566,68917073752784910748811421),(1567,8117513261617339646090),(1568,12618099930801560543254),(1569,9298276032309361516649),(1570,1950141653927059482),(1571,123159866687693),(1572,8412715207792929251482),(1574,123616834470152191827386402),(1575,10551929453568162258958),(1576,134156727894231),(1577,69823657410009292784877702),(1578,16616688747293212372292601788047179791),(1579,1026942225639629000),(1580,9335169527061703000269),(1581,1892559),(1582,1949903),(1583,122059885199519),(1584,63169953139549035506647062),(1585,12148097178),(1587,133605831155925),(1588,8781690607368437637255),(1589,8781695141206178521257),(1590,117659958239255),(1591,69520872399639042279432326),(1592,8892402596457726746766),(1593,123705729720462),(1594,1585388571379564576),(1595,614086269754247219197479911584),(1597,15532703509397612847192),(1598,7637771781922016583734),(1599,136905506963637),(1600,869295894964723857),(1601,1040428282691272873),(1602,9187523502581048852648),(1603,117659959222411),(1604,76473081513324626279194778),(1605,222109200965650),(1606,1008906933858443360),(1607,9335079444071958773914),(1608,122060556394643),(1609,5111642644108036047927687804731526),(1610,1135012671227568284),(1613,67707778714526292569571424),(1614,98416425255046),(1615,133605831139506),(1616,133605831139509),(1617,968374535870070918),(1619,7637740263871517638790),(1620,71939609680754869359984774),(1622,8191322730618527391891),(1623,968361341193633816),(1624,999920077649854603),(1625,5387070839943407804471),(1626,8781677113613797769358),(1627,87971601719435),(1628,73450766964290252902662348),(1630,15369437304),(1631,1860035030454779926),(1633,9335174031209408151713),(1634,1071983720074961031),(1635,116009148244110),(1636,139101778206877),(1638,122059683881103),(1640,1040450275608486038),(1641,1089992620221554834),(1643,8486511180284925698087),(1644,76473524235187892665254042),(1645,9298244502719494168718),(1646,564568668182836511250916311197),(1647,1040445877024710791),(1648,1049465171377447046),(1649,1035947225669755014),(1652,4827646816974238990874512327958550),(1655,12322888959833724805134),(1656,13577312602188029632529),(1657,34155733468823776722681870),(1658,255042247670909129261354000398),(1659,12617969311018801094687),(1660,255035295166715121084143968278),(1661,279805581116675472230868787222),(1662,1013425378637856907),(1663,12987070831177165439005),(1666,26296202859679909463449614),(1667,12322934001327489499150),(1668,7600923336362504347663),(1669,1089970077414260850),(1670,8412584591307564245127),(1671,68915892971992665942253714),(1672,8539466439748039542110470267093014),(1673,71939498793112749145948328),(1675,810742502202261534),(1676,864790096045736000),(1677,7084360468456138932288),(1678,7084337941660231131200),(1680,815247750492995727),(1681,864778550032515136),(1683,8486466149785069477952),(1686,139104597278893),(1687,833262149740863630),(1688,871584749912597875665628561425),(1689,1099011915781652655),(1690,72846562326920966499369136),(1692,29319845682389375690997777),(1693,100949106403997718168330257),(1694,58034896418080613427060769),(1695,8191322738864864575623),(1696,9187505475537685807239),(1697,8744783635362990448843),(1699,16175194339),(1700,7600878270131204579382),(1701,6715263390865646919705),(1702,16040878287),(1705,67103352950441142543171730),(1706,8781690624410935222407),(1707,8781442908838773792903),(1708,6494042137350181625991),(1709,788223404620783751),(1710,1026944424327389329),(1711,1071953480082710663),(1712,1004399485672153223),(1713,8228076619823022727334),(1714,16912728094),(1715,8560262142083443261511),(1716,711635268088307742),(1717,9187478466036227449016),(1718,12987016787981905813536),(1719,111225640025577860217970735),(1721,1121528814205984944),(1722,1013430876531966156),(1724,1085492868750647441),(1725,122060556353693),(1726,86871888371745),(1727,1121523315976298665),(1729,1121502422369714342),(1731,1121523865061171383),(1732,136354474958935),(1733,73148203431963372105113806),(1735,9298280541963953766569),(1736,616567892525618061064776859854),(1738,1089994262777110615),(1741,86867257516055),(1742,1071984816164249742),(1743,136355885252801),(1744,16644579511),(1745,1121502422503882858),(1746,16175055023),(1748,255044967790932805512935505942),(1749,255042247670909137507758366745),(1750,8375632554165831827623),(1751,15503966383),(1752,122059884806237),(1753,7121262966551994310710),(1754,1026944420837302426),(1755,68917073752784360993030304),(1756,7600878300365559554063),(1757,12987016787981637378080),(1758,1026944424931434711),(1759,9298276039463032750258),(1760,1932097572630626336),(1761,1094496769671291015),(1762,9187527987483609186358),(1764,9298194954321929101383),(1765,75264635363083714307678358),(1766,7084252339176946802713),(1768,1085481323139948679),(1770,8191291231260732743815),(1771,8929151952371149299727),(1774,71939498793112199188775054),(1775,71939498851661743459262606),(1776,1116991675178483832),(1778,15503990959),(1779,819742004003135622),(1780,123709823729818),(1782,1139544310817661106),(1783,76171477315263022549581993),(1785,711635267551420446),(1786,16913268832),(1787,124806650757288),(1789,1026919682631073959),(1793,15235530927),(1794,1117010367546597430),(1795,15101190319),(1796,115462614106266),(1797,133605160050823),(1798,123615100178952994481725446),(1799,123709152641178),(1800,122060556288157),(1804,133603012305031),(1805,8412544060559849742471),(1811,122056126210131),(1813,589329282504815960585776996486),(1815,8486430102296889712670),(1816,12953305118),(1818,75264598465117808737321139),(1819,133605830877365),(1820,122608969900166),(1821,74961665921321318558793817),(1822,134156727468179),(1823,98967590600810),(1824,1026919682631098536),(1827,8486430115490425069607),(1830,1139547611231748280),(1831,16175194158),(1832,133606300901530),(1833,1008885483583037465),(1835,9298276039463033053394),(1837,66527567487031),(1838,255032272593907155633241767950),(1839,9150620988537844391975),(1840,1085495067438227601),(1841,1094500068206264470),(1842,133606300901577),(1843,133605092892873),(1844,1085494517279621265),(1845,279803768724178316658479456278),(1846,12322780866295170981919),(1847,11437373169657520111647),(1848,8191075032088930541703),(1849,1441214007527989280),(1850,123158188507169),(1851,1441187618577702937),(1852,1121523315305357481),(1855,2398328957001978265617),(1856,279794095952431733781381193750),(1857,67103352950441142543343774),(1858,1076485117055426698),(1859,8781442908838773768327),(1860,10551749296938616569873),(1861,1013416029702013070),(1864,1008911880251736097),(1867,614090803816416128956676489358),(1868,117659959279639),(1871,133605562744979),(1872,8781582520977380950155),(1873,1085491220019667089),(1874,999886538987937931),(1875,62568515887658852229988495),(1877,1121530463808970936),(1879,1013428677307007121),(1880,1094496770007408794),(1884,1071953480082833423),(1885,792729753094307879),(1886,1121529912375124149),(1888,68917073752787110309036239),(1889,5132066196709777684611588211507376),(1890,2398324455051685470230),(1891,123709823795354),(1892,299615645461932311582263738393),(1894,75264044999740253590356128),(1896,14757953769650516557876),(1897,932341341542989959),(1899,1089998668676251814),(1900,14508844018487257410486286),(1902,100616723685523),(1903,12282405030),(1905,9039918026994413584588),(1907,75264524651099022461124785),(1910,9664700432),(1911,9298023803246062305434),(1912,14966145102),(1913,932341341543014539),(1915,15975272211238770434074),(1917,108202661326189092844003375),(1918,960671696029278924051612762146),(1919,130853494702126),(1920,1089993169977294987),(1922,3579060206902842753046),(1923,69823878775441777262977166),(1924,977398780709625999),(1925,292759816382890001),(1926,1121523314097250473),(1929,3210026233041166532633),(1930,9187577550176570228920),(1932,1071952930192629902),(1933,279800745413397015364444094489),(1934,10551893420373096783894),(1935,86441406191725022686732313),(1937,139103254675552),(1938,8892357563211104788625),(1939,35365286378642323902906374),(1940,16242032718),(1942,2914878323463230324753),(1945,828762946549137542),(1947,7600923328665922953231),(1948,1139532765609566362),(1950,1080995317645164591),(1951,279803768724178326555694850080),(1952,139103523111066),(1953,123314123386407213708361757),(1954,1585388571379499040),(1955,13577312604388730609711),(1956,526966789557813288),(1959,76171514217785856275841148),(1960,37783396393906147640672288),(1962,139103523111051),(1964,8191282194922809221258),(1965,1040455773703315625),(1966,14965915678),(1967,122607760752670),(1968,106691651544554202632413198),(1969,1022417731935420554),(1970,16107151472),(1971,16913399920),(1974,9150512902143969075257),(1975,74960116241692341310070841),(1976,810742502202245148),(1978,1396214294466838550),(1980,10551749296938616537105),(1985,16242098262),(1986,1135039612752101545),(1987,8412584591307631296666),(1992,61357154665405053803905041),(1993,9298244511517197738153),(1994,1080969471202172961),(1995,999912377108553866),(1996,344406966300796461636519409179721576169611),(1997,119310837670039),(1998,1135024762163830873),(1999,1024024),(2000,8929291606847666176205),(2001,16241918016),(2002,9187564043225643098295),(2003,111225640025575111036100625),(2005,801725405866311814),(2007,2064408),(2008,16912613392),(2009,1982488),(2010,7637866378407462453382),(2012,123159664476249),(2013,75264229494203688565784788),(2014,8191178615430451437703),(2015,138548264124550),(2017,1134975283939188823),(2018,1135043453861437527),(2019,1982657),(2020,554664238849610735929219137632),(2021,9150666047630171045977),(2022,9297870667660967288857),(2023,136352395231352),(2025,100949475365900790123339790),(2026,188030850195478),(2027,117655865213017),(2028,1139534415682732192),(2029,16980418785),(2030,106114751733806),(2031,100617327558790),(2032,1035945570160394329),(2033,11806956639300933394464),(2034,9298167937122211668057),(2035,8264843959342521901081),(2037,122060556288179),(2038,8412728726839155613899),(2039,601708380518649919236868784328),(2040,8966131051799221182624),(2041,1116958680500396061),(2043,279803768576640410460558196758),(2044,279805582297415733729370046486),(2045,12987016787981636984849),(2046,1089993169977335947),(2048,601707170153822115278779408531),(2049,16926990787607296603275286),(2051,8154411254464099434638),(2053,9298276039463905190063),(2054,85771571175457),(2055,1116977929538027640),(2059,76471642442086551982915648),(2060,11946811531),(2064,139100503261331),(2065,9334836212304389947526),(2066,329428892308288283059520311762498661531654),(2067,8486466157489234174016),(2068,1094496770007408846),(2070,136352328237113),(2072,111226488575804151412940865),(2074,1040455772025512102),(2076,1080951332146298992),(2077,8191327264458147504329),(2078,114912791191690),(2079,38219483530618670629929661365341126678),(2080,999917878961627271),(2081,9297807599670978142223),(2082,1008911876761067551),(2084,85769021038625),(2085,105563720744993),(2086,15973753047),(2087,123158188081185),(2088,8781677098768578756747),(2089,968372336846889098),(2092,648554082684100624),(2093,8302034751047320739985),(2094,75264044999740253590266013),(2095,1044962122311188526),(2097,8855364983771751915550),(2099,11807033199941621514272),(2100,8855301899840790323233),(2102,8486322008206566809616),(2103,1094470377298542726),(2104,67101249760372774411485208),(2105,1040455773166362759),(2106,86441110935733452277014553),(2107,96218744242310),(2108,8855473083357954695207),(2109,132506655138007),(2110,8302034751047320461457),(2111,279798327561762279809043578897),(2112,999910178756468890),(2113,76473745663680668939722921),(2115,64986515114354248252702858),(2117,14508844018487257410486289),(2119,564568062354682967400718262287),(2121,12618036865013211848726),(2122,4665484102188652763256395961466894),(2123,1914073827399778318),(2124,10551893412126692392977),(2125,255039526444008785631066185750),(2128,1040449725382910157),(2129,12359674331350228451345),(2133,1134975280180633631),(2136,71939277558301698171216011),(2143,10588940058398791647246),(2145,1013431975908999325),(2146,238048629882912),(2147,1071971074416623758),(2148,9335174030110903435477),(2150,5132053817309643071713423004442835),(2151,68917073752785460571381905),(2153,103372123518893676424781846),(2154,1121496924475957398),(2156,999904682137403456),(2158,7932964730244871307328),(2160,589326560576871754073241665671),(2161,1121530462936432811),(2162,86446092128651529427345434),(2164,864791189852258327),(2165,626470808192523854112573997260),(2166,9335169527061703041229),(2167,68917073752787110040166545),(2168,4807480787941372239556977403093014),(2169,616567892931446430686386995406),(2170,76473450488743995547205838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546779 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19aa14fc13b12e1 0x89605e829f044a 0x9a46b785b11255 0xc0648c8ffc85d7) (w 0x267464789b71409 0x105445143478706 0xf9c16d80811bae 0x8fc05e829f11b6)) (q (w 0x3ca4134800b06f6 0x27d417588ab0602 0x222c36c88ff0dba 0x211446c83450292) (w 0x89446688d303c2 0x266a180c1d50496 0xdfc647437b8ba2 0xdec654899b0e52))) (q (q (w 0xbac45583010dd6 0x1b6436e88ff13ea 0x211411288d91116 0x236c0ea834503c2) (w 0x92c46988cd0c66 0x8fc05e829f0292 0x372a0f0c8db05a6 0x3f8c172837d0022)) (q (w 0x35b439086e10692 0x138c27a8b7b1146 0x2e1a112c14911a6 0x34bc17082970a9e) (w 0x32c44db84dd00b2 0x3bcc7d18f29044a 0x3d54194832103c6 0x18cc46d8a81044e)))) (q (q (q (w 0xc05e829f0496 0x12b43d0422583c2 0x1c4407d84850e1e 0x22ac1298375198e) (w 0x11040ea8d7f0cd6 0x21141908c911f06 0xcb468580d721aa 0x78400188db0662)) (q (w 0x3ca437584db01ba 0x18ac05e829f044a 0x1bac26d832d089e 0x2f414f88db044a) (w 0x2fcc3ae8e7684a7 0x13fc38888a31f66 0x2114129896b137a 0x1104319862b21aa))) (q (q (w 0x32447c180d7089e 0x374198832d1a16 0xc11286eb09b6 0x236c05e829f03c2) (w 0x2e1c7d0866684a7 0x324412588db04a6 0x94e05e82250dd6 0xff214bc3751155)) (q (w 0x11fc24283bf0036 0x1c5437b898d07da 0xdd42078d6d0882 0x17544558f2913fe) (w 0x22d443788090ba6 0x52412588d3119a 0x3040f08003053e 0x138c05e82250dd6))))) (q (q (q (q (w 0x19ac46d84f51146 0x6e7d182531f06 0x6c22989bf13fd 0x1bac0f08003053e) (w 0x236c19480bd044a 0xc13481508037 0x6c334824b11a6 0x39ba05ecfc71f46)) (q (w 0x1a7c066866d1dfa 0x26346278cf700f6 0x1c541bb89270da6 0x14b45828b2f0e42) (w 0x5fc45a886f1012 0xf4c2ef40cd81f6 0x1934626858307fa 0x52624c82e505ce))) (q (q (w 0x9cc1378d950199 0x3e8c05e8231108a 0x92c469840f1f8e 0x19a44ab851b0e22) (w 0x143c45185171f06 0x5fc86240bd8036 0x143c4518fc71f46 0x2f400d851b0e22)) (q (w 0x23643fe864c819b 0x179424c84a10b06 0x33439087430a5a 0x3f1c7d1817f017a) (w 0x3e0c38888a3081e 0x255c28b851b0a1e 0x6e12588d30036 0x13ac24f880b0095)))) (q (q (q (w 0x35b429685e508c6 0x1d0c39086ff081e 0x16e44f08d8a8097 0x143c29f84090bc6) (w 0xdca05ec8db09ea 0x2bc424184810242 0xef47d98c2d01de 0x12645488759079a)) (q (w 0x1a84025889f017a 0xccc1a587bb0db2 0x2004456863311b6 0x11f400d865510d6) (w 0x1d0c38786ff07d2 0x6c32a88cb0c62 0x2f62e785f88097 0x1dec02682930006))) (q (q (w 0x102420684111e86 0x1b647dc852d15a2 0x148c199834b0f76 0x21ac40088ad11b6) (w 0x1c8423e801b0caa 0x29bc761404d8b3e 0x167c1e7853f0976 0x10cc67788aa819b)) (q (w 0x10b45588a912192 0x143c31988db0812 0x3bc19980cc81df 0x13444f850f09ea) (w 0x236c71f81ff0096 0xd1400d86550c66 0x236a025c6ff029a 0xcb4025404d8662)))))) (q (q (q (q (q (w 0x14a2025c8db009a 0xa1c2fc404d8942 0x1d542508922819b 0x186400d8655119e) (w 0x227c1b58ee281df 0x19545bd80ef0c56 0x236c19683e90036 0x18c812882081df)) (q (w 0x31c1f880f9073e 0x426405780ad023a 0x10e43bd8bbd00ea 0x113c236853f0812) (w 0x3e848758b871aea 0x236c28784f50cce 0x19544358801115a 0x18e1f4847d0036))) (q (q (w 0x1fc1f5844308fd 0x102c7a18bc900f6 0x2cec250852d0a52 0x1a440778063113e) (w 0x1eec36c86dd0d42 0x22b446d83330696 0x1c3c37f886b1002 0x195402588cf0e42)) (q (w 0x2484467404b8036 0x1b841a6801b0caa 0x2f0416e404b8096 0x3be28c89d080c7) (w 0x32c44db8b191499 0x22546d58fb282a3 0x146c2878f830e22 0x3bc79481510a2e)))) (q (q (q (w 0x2dec81080e51e66 0x1934323849908ee 0x386c10780031156 0xc2403181e303d6) (w 0x38fc19983290c66 0xcb400d86550662 0x36ac45540e591b6 0x1c447488fb31fae)) (q (w 0x146c2878f831c56 0xca40ea86690a2e 0xcb41988e3f0666 0x195407288cf11b6) (w 0x54679480030036 0x3b1c33584232199 0x4f427a82db21d6 0x3f8a0f0cf01078e))) (q (q (w 0x3ac58788cb0672 0x3e0c0f0889f0942 0x3ca400280e5119e 0x195419987bb05b2) (w 0x236c1948fa30036 0x3b5c2c18b5083c3 0x2c3c1a381eb1196 0xcc471f863301d6)) (q (w 0x1407288cf065a 0x195419987bb05b2 0xca47d1813d0036 0x11242f4422591b6) (w 0x13d416d8ec721da 0x5440f08225113e 0x195431988db1e52 0x1400180e50036))))) (q (q (q (q (w 0x2bf41be4225827a 0x267427a810f113e 0x14647da8ffd01de 0x19543198005044a) (w 0x236c81080e50036 0x2bfc4c68c4081df 0xd247c18fd70db2 0xbf40c180e70212)) (q (w 0x70c0f48fb305c2 0x38fc1948fa301de 0xccc3dd832d0662 0x6c32a80e5119e) (w 0x5a2077c8db2042 0xb647d1410f813a 0x236c19987bb0652 0x7820f4c01b0caa))) (q (q (w 0x112464741e19ffa 0x300444f422586ce 0x227a118c4e309ea 0xeec2be8a8b01d6) (w 0x1c44736893f06e2 0xc846518f2905aa 0xef402f80590792 0x8944db84dd06de)) (q (w 0xc31981d503c2 0x1bdc1068215042e 0x1eec0c183490db2 0x3ecc11882e50666) (w 0xcb41988e3f01de 0xca47d180e5119e 0x1446d801b0caa 0x14640a840eb827a)))) (q (q (q (w 0x1c42075c00501d6 0x145c28d8f831e3e 0x43c410415192ae 0x120438880e70272) (w 0x3f5c54c85ff1542 0x3ecc00d86551f06 0x2243ca81ac83c3 0x92e0b4810f02c6)) (q (w 0x227c62c8d071195 0x3ca43ca83cb0102 0xef400d865511b6 0x94c6668a0284a7) (w 0xc6c26e824b0e22 0x5440f0810905c6 0x23e411880eb0386 0x1b6c35086f7131a))) (q (q (w 0x3ecc0c183490db2 0x3bc1728215041a 0xca47d180032042 0x1eec19683311c7e) (w 0x39446788db0666 0x3ca2075c01b0caa 0x3b4c6ad85852062 0x2a0c83983191156)) (q (w 0x233c1948fa303aa 0x38fc07581e301ca 0xcb400d86550662 0x4f47cc40ef91b6) (w 0x1b744fa80ef0e3e 0x18cc17e82310692 0x39446783291f46 0x38fc0f18b7503d2))))))) (q (q (q (q (q (q (w 0x3694465832d0662 0x6c32a80eb11b6 0x3be00d86550f3a 0x26f44a482971e51) (w 0x39c38885830272 0x11fc2408aa10c76 0x1b6436d898d11f2 0xbf457f83490bfe)) (q (w 0x3bc7c18fb31fae 0xca47d181d503d2 0x195407288cf11b6 0x22aa077c0eb0036) (w 0x3d6c8478fb319ea 0x12c250825f1ac6 0x3e0c388889f1d22 0x255c28b851b0a1e))) (q (q (w 0x233c07581e301de 0xccc31981d501ca 0xcc471f83291f46 0x236c196801b0caa) (w 0x3c13184208097 0x13d4287853f10fe 0xdd46bf88aa81cb 0x233c24c8fb901ca)) (q (w 0x181455a8481090a 0x7547c18f1301e2 0xcb41988e3f0c66 0xbbc1a486d9131a) (w 0x1eec0c1804b1082 0x3e8c00d86550666 0x227a072c8db0652 0xf2c1e68be50952)))) (q (q (q (w 0x4747068a8109ba 0x1c44598840103ba 0x2dec6488bef0c5a 0x2004456849915c2) (w 0xcb41988e3f10d6 0xbbc1a486d912ee 0x1eec0c1804b1082 0x3e8c00d86550666)) (q (w 0x17546d788ab0652 0x236c07285170cd6 0x357431681a881d7 0x32445708bd917de) (w 0x13d45b584b70a82 0x3ca40758dbb113e 0x19ac6d285d51196 0xcc471f86331b5e))) (q (q (w 0xd2436f8959065a 0x60c025884105de 0x6c32a83330f76 0x145c46d83291f46) (w 0x273c46540eb81ca 0x77c24c8585113e 0x1ad457f8637142a 0x7411286710c02)) (q (w 0x474090811f147e 0x2cc420080ed02ae 0x3244156862d0e22 0x145c07588cf0462) (w 0x2004319823f01ca 0xcc471f81ff10d6 0x1b644bb86a1065a 0xbbc1a486db11f2))))) (q (q (q (q (w 0x1eec0c1804b1082 0x3e8c00d86550666 0x2be2072c8db0652 0x10a46ae842f0892) (w 0x150429f88830352 0x8c47eb84af113e 0x39400181510c66 0xbbc1a486d90d42)) (q (w 0x3e8c0c1804b1082 0x236c19987bb0652 0x3ae24c801b0caa 0x10e421a842f1771) (w 0x150429f88830352 0x316c43f40ef89ea 0x3b40ed8f1d1156 0x2dec44187111662))) (q (q (w 0x126407588cf15c2 0x25dc19683311c7e 0x1a84072800302a2 0x210417783490db2) (w 0xca47d181830096 0x195446d83330f76 0x50408c40eb8036 0x220c388840101da)) (q (w 0x54436d869709c6 0x1b6435080e50006 0x12c42082ef0692 0x1eec1948fa30306) (w 0x6c32a88db0666 0x3c7c79441d581d6 0x1d6438883c31f06 0x3bc4418a91096e)))) (q (q (q (w 0x754294889f09ea 0x54436f89590c66 0x1b6435080e50006 0x12c42082ef0692) (w 0x1eec1948fa30306 0x6c32a88db0666 0x220c38840ef81d6 0x2bfc3008a3f01da)) (q (w 0x3ac07788cf0462 0x1a84072800302a2 0xbbc0c183490db2 0xccc3dd83291f46) (w 0x1954025884111b6 0x167c05e404b8036 0x1954025879c817b 0x40c0b4401b8036))) (q (q (w 0x35d2025c1390136 0x173421b40e58892 0x3be177879c81d7 0x9a44658d790be9) (w 0x3cb435d877b04be 0x22bc26e82d90b92 0x75628d853682a3 0x17c65a887f02a2)) (q (w 0xc55e821d058a 0x7ec0f8856f027a 0x11342a58457037a 0x386416f81d70f76) (w 0xcac42c8ad514c6 0xcb416382c11dbe 0x22bc00d81cf0646 0x2eac0a3881682a3)))))) (q (q (q (q (q (w 0xd0c228810d0a36 0x3f5c24041cf8036 0x263402d81dd9122 0x1eec0c183490db2) (w 0xb943ce81cf0666 0xa6c0f588cf144a 0x275c07382331c7e 0x2c002801b063a)) (q (w 0x786220885900be 0x73a0eac1d509b9 0x152c30881d50cc6 0x54400d89d703c2) (w 0x2c0028233058a 0x78618e880700be 0x152c14d873909bd 0x6c0f08a6315e6))) (q (q (w 0x38fc18e880700be 0x23ba0f0c1510466 0x227c35381d50a72 0xa845bf83051bde) (w 0x2c02f81e10652 0x275c4038e3f000a 0x54400d831d0466 0x3bc424a41e18006)) (q (w 0x54c0aa80e70102 0x5c41a486d90d42 0xca414641e98036 0x386417281e910b2) (w 0x4e43dd871f0fba 0xc097813d0276 0x6c0f08abd023a 0x3b7409e871e83c3)))) (q (q (q (w 0xc7400d8e1905be 0x95411a8e3e83d3 0x1c7c01581ef1a5e 0xc740f4813d0276) (w 0x7a60f081510036 0x2634531844103b9 0xd2457f86d90c32 0x233c3ce81771fae)) (q (w 0xc243ee908710b2 0x282c17287ff060a 0x88c11381ed1c7e 0x7a44eb8abd01ce) (w 0x544457801b03c2 0x3b742c6822882a3 0x2bcc2a581bd03e2 0x19aa0f0c01b1202))) (q (q (w 0xb1c53181d50992 0xc740058df70aea 0x78402f801b0466 0x157472041e983d6) (w 0x7ac0f486111c6e 0x386416f8233144a 0x14e40ea41e98036 0xd4c6cf88a70c9a)) (q (w 0x78400583290542 0xc00d8e19144a 0x8cc00581ce83db 0x7b471b8af300ae) (w 0x1844557833b041e 0x17c0f487670a96 0xc7451281e1044e 0x194c00d82df1c32))))) (q (q (q (q (w 0x198c0ea41ed82a2 0x152c30881ed03e3 0x2c18e805f03d2 0x386451282df03c2) (w 0x4f455e41e98036 0x289416f81e103d2 0x22ca0f0c01b1c32 0x1bc419487f102e2)) (q (w 0x4bc09e89610dae 0x217a0f4c11d0272 0x213c1848a870fea 0x1b641a48d190f1e) (w 0x54c35186a10e12 0x434c31c41ed85ca 0x1b6c253898d11f2 0xc241a487e30db2))) (q (q (w 0x1e1c68b87d30f9a 0xca4198904b03da 0xa3443041ed85ca 0x2bc435086d90692) (w 0x1f0c44c87a502da 0x194c00d81ed1aca 0x4bc0f082e502a2 0x4740f481090206)) (q (w 0x6c55e82c11dba 0x78417281510ca6 0xc2480541e981ce 0x1411488131d0e) (w 0xc1c6d041ed8056 0x8444d48ab283f7 0xc740f44211849e 0x8c660e87d4844b)))) (q (q (q (w 0x33cc48380750f01 0x2bfc452424b881e 0x245c118824b10a2 0xf54261853f0176) (w 0xef41e5836507b6 0x186433184dd05f6 0x17542e7812d2096 0x184455789c1206a)) (q (w 0x96c6b083290666 0x8cc10881ed13d2 0x40c11282c1100e 0x142b9802b0212) (w 0xb940a886530036 0xae0f481e105ae 0x6e405dc0db0cd5 0xd9461f4103844e))) (q (q (w 0x85c4f283f90726 0x152c6fb82071566 0x400406b81010aae 0x89c08181b90cd2) (w 0xc740f082c105ae 0x7a400d802b0466 0x40443d88068203 0x40600d81e9063a)) (q (w 0x1842081c9a91c81 0x198c21841ed83e2 0x1b620f8c01b0c0e 0xa744494211997e) (w 0x1b7c4c689590902 0x118442842178db2 0x245c10b8349109e 0x59458784f502d6)))))))) (q (q (q (q (q (q (q (w 0x110428d81d5025a 0x7b42a581f114c6 0x3f40dc805700be 0xb941948101020e) (w 0x40c184831d01ce 0x7a401582c10466 0x2e6a080c1e10036 0x146c02b805f039e)) (q (w 0x3f611980fd1416 0x43622b84510219 0x1ce4403805f09bd 0x1b40868a63179a) (w 0xd2436c86a102ae 0x218407e8d6502ee 0xc2408083050f4a 0xc741198103039a))) (q (q (w 0xb5c0f4802b0582 0x544329801b01ce 0x2312015c1e105ca 0x19ac24a82c30bd6) (w 0x327c26684d10c82 0x152c5798611127a 0x7bc0fa81710006 0x1f0c0db8d6510c2)) (q (w 0x4f409d813903f6 0x7840a88653025e 0x6c01589d715ae 0x157460f81b681fb) (w 0x4ec7b18611045a 0x2b5c10689d7027a 0x3f40f0801b0056 0x188c22686128057)))) (q (q (q (w 0x40685889dc81fb 0x28ea07ec0fd0035 0xa416281b912a6 0xc840b1816500ae) (w 0xca41988e910272 0xca4748410382d6 0x43628d850f0666 0x13d44c280f32095)) (q (w 0xccc0b583290206 0x194c71f4103821a 0x43611f89a304fa 0x4e4047c51b011d) (w 0x6046b2877b02a3 0x5ac3dd879d02da 0x5443c141b7864e 0x1f0c3d281811f9a))) (q (q (w 0xc9c0b581b70ca6 0x4e465b880682a3 0x6047e68783036f 0xc9c0b587c30f4a) (w 0x35940db877a839f 0x1eec3ce816d0302 0x40c0b581cf0ca6 0x5460818151064e)) (q (w 0x1e920dbc1850f39 0x28ec0e141cf8306 0xb1405080570052 0x75628d881702c6) (w 0x204c0ea90ab1ac9 0x4bc195832f0642 0x5ac43081cf0f86 0x41120e7c1510206))))) (q (q (q (q (w 0x38fc0ea8d651b6a 0x4bc195832f0642 0x194c457810302d6 0x21648248151039e) (w 0x40e0a881cf0ca6 0x194c430817f114d 0x14642224151a08a 0x75628b8b9c839f)) (q (w 0x183a0f0c51f1619 0xca400741e98c3a 0x7b628d8baa801f 0x32420f7c52112a5) (w 0xdac5e341f18a2e 0x7ee2e58f9283eb 0x41f210bc5191225 0x174c63442258a2a))) (q (q (w 0x92e2878fd88463 0x3552129c5151421 0x146c62f42638ba2 0x43e290810e84e7) (w 0x412a143c5491961 0x2c7cb42898512 0xa4e0bb8a12851b 0x2da214bc5111fe1)) (q (w 0x1474629429b86ce 0x5f60be86cc853b 0x36da14fc51521dd 0x154410242ad8a22) (w 0x4060028100840b 0x15ea161c1cd0765 0xd9c21d42d38502 0xb5e0bf89ae85ab)))) (q (q (q (w 0xae216cc3e321e1 0x146434042b9895e 0x526292814885c3 0x41fa14dc36d0535) (w 0x1d2487142eb82f6 0xc0604a905085f7 0x19da16ac36b05a9 0xe3c2a543058a1e)) (q (w 0x114464f8497063b 0x54c00b80e70a2e 0x40c015801b16e2 0xb8604f82e08677) (w 0x216442084010f39 0x1e921a3c11d0056 0x1a8436c88611cee 0xd1c32988490676))) (q (q (w 0x4f409d8fbf0056 0xbc41a44347823a 0x163c487837886db 0x33c168856103be) (w 0x1ccc38186b1088e 0x1b9c1b189a50d72 0x14a4275845f1e86 0xbdc3d240cf873a)) (q (w 0x110430986190c72 0x6c46e8fc50902 0xcec351870911f2 0x47409e813b1f7e) (w 0x303c5ee437381f6 0x193454884f315ea 0x152c2b58d47138a 0x19ac45f811d0c2e)))))) (q (q (q (q (q (w 0xde61a3801b0a1e 0x204c4ba859b1b91 0x126475e864d0a7e 0x11342668cf7090a) (w 0x3ec19283790882 0x3efc19d86a30e12 0x22fc08e813d0276 0x143c1a383730036)) (q (w 0xdee1928d4086f3 0x4f409d8fbf06f2 0xde61a38373117e 0x221c7b384991b75) (w 0x37dc62d81fb1cf2 0x40c30b8c030a96 0x3e7467b437d8036 0x229c192837d0882))) (q (q (w 0x11f41a3837306f2 0x1a8438a86a30e12 0x4f409d8fbf0676 0x127417f4373823a) (w 0x1c8c39286e70daa 0xb442b282b1036a 0xb8400181db1cde 0xdd426a84cd10fe)) (q (w 0x152c46083cd0c2e 0x187c0ff859b06de 0x192471f85830b46 0x12641cd8ebd0c9a) (w 0x40c2fe8cf7090a 0x3f5453c867f068a 0x47419d86a30e12 0x22b4457847d01f6)))) (q (q (q (w 0x1dea0dac01b0c62 0x13cc57a84d71f22 0x36ec44f850f1522 0x39e443f8f670932) (w 0x152c6fb8c5b03f6 0x6d422086171806 0x1a8438a8103064a 0x4f409d8fbf0676)) (q (w 0xdcc32988af023a 0x33fa0dac3470036 0x6d20ffc89f1f72 0x4ec7df834706f6) (w 0xdcc32988af027a 0x12047a48638836b 0x2a6430c861285c3 0x6c0ee879d0882))) (q (q (w 0x396c07d88cf08fa 0xdcc32981b5119e 0xcec35188f90e12 0x4f409d8fbf023a) (w 0xdac28c8b08836b 0x1ce46cf84db09be 0x3b1c7f242ff8642 0x186446e873915fe)) (q (w 0x184c17f886105e2 0xac39e81030036 0x2a843d2437391ba 0xad400a870486f3) (w 0xbdc529811b1742 0x3c9a00ac04901f6 0x39bc5d08639003a 0x543d2401d8092))))) (q (q (q (q (w 0x1b4c5b88c4f1f86 0xde438789270d36 0x17f446e83730882 0x6d423e81030036) (w 0x56439802b0e7a 0x1e0c2ef80ab0bc1 0x160c7b381a70b7e 0x194c326881f154a)) (q (w 0xf0c84c88868157 0x13cc57a8de90f06 0x22fc28780ab1522 0xe8c08b40ab8ca6) (w 0x2b7c29681411e86 0x19e40e080ab114e 0x1f0c409811f1c1a 0xba443089510646))) (q (q (w 0x1c543d282ef05e6 0x1204385898d13ea 0x22f4408887301f6 0x313c0248653002a) (w 0xc84119810316e2 0xb94015873d036a 0x11f47ce40ab8d36 0x37a41ea853e822f)) (q (w 0x204c2d1836f152e 0x143c32686490c42 0x2ac24c8117114e 0x11043298015117e) (w 0xc84119801b089a 0xb94015873d036a 0x37241e18de88157 0x168c2cd836f152e)))) (q (q (q (w 0x193432486211026 0x45c45341c1917e 0x33dc24284990382 0x3ec17280ab0e1e) (w 0x11342208653002a 0x6d419082330036 0x1bba055c02b0e7a 0x1e941e6849d094a)) (q (w 0x126432685a306de 0x1f0c70688bd117e 0xc34408887312a2 0xc8411983231026) (w 0x4643d2411790c2 0x1b4c5d087050566 0x45c240870f0d36 0x3ec2fe80ab0692))) (q (q (w 0x124329801510e6 0x11040818b71189e 0x1cf40da801b089a 0x12462740ab8056) (w 0x1b6406586a10ce6 0x45e07d8349147e 0x21847778401027e 0x204c172830d0f4a)) (q (w 0x21cc0818a0d0c9a 0x8cc24c80151022 0xac39e81b50642 0x201c1188fbe8383) (w 0x17c84089fc8567 0xa1b9c3210566 0x97c13f894f0102 0xdcc01f8c4886f3))))))) (q (q (q (q (q (q (w 0xdce19082b300be 0xd4c16181a71875 0xdcc777830d1cf2 0x15c11988bf1026) (w 0x138426e846f00a2 0xb0e19082b300be 0x221c1b9c5d11969 0xc8c4308a330102)) (q (w 0x19946b98f670586 0x15c02f800309ba 0x11f408182b3044e 0x6d41908015117e) (w 0x41ba161c02b0e7a 0xdee003800b1b5e 0x1cf40da801b0586 0xdec00d42c38056))) (q (q (w 0x3efc016825a86f7 0x174c6bf8dad1e1a 0x7ec46b437d844e 0x3c2c845886104d6) (w 0x874409837d0006 0x89c13181c68737 0x3c2c5c2882f110e 0xc8c75588611ece)) (q (w 0xdec1cd82c10c42 0x40c00d82c30f06 0xc84119801501f6 0x71e015873d036a) (w 0xe347b38b85110d 0xa047df88610f06 0x89c13e827f1e1a 0x174420f850884c7)))) (q (q (q (w 0x1374270888708de 0x3b6402f87830102 0x40c00188072116 0xc8410e88bf01f6) (w 0x97c015873d036a 0xdfc78641c7838e 0x71e6d781c684fb 0x4c1a581c10421)) (q (w 0x9346ef8fbf10c2 0x3ec0818227049e 0x185c22b8441117e 0x31fc409821304be) (w 0x6c00a81c70a96 0x1cf40da83210466 0xa3c430424d8056 0x76c84586bb0f06))) (q (q (w 0x40c12f824d0006 0x204c464821d01f6 0x540e3854b18fe 0x6d419082330036) (w 0x2e2126c02b0e7a 0x1e0c20f83ff0b82 0x1a740408073110e 0x76c002805100be)) (q (w 0x40c0018807058a 0x8cc45f80fb08fa 0x2b744648321043a 0x1cf40da81c70a96) (w 0x936126801b0056 0x2ae37089270155 0x7042ea809f1b39 0x1c3c2428cf71b92))))) (q (q (q (q (w 0x89c7df80130156 0x110422b8813049a 0x71c2a5861718fe 0x6c00a88d101f6) (w 0x1cf40da83210466 0x3d3c17d41c18056 0xdc46e484991e1a 0x8cc07d848519ee)) (q (w 0x37dc131837c838f 0x6c30b8c030a96 0x2ac38781c6849b 0x4c403824d0882) (w 0x3ec00d8005000e 0xc84119801511a2 0x1464015873d036a 0x1c245f940ab8382))) (q (q (w 0xc78e87a50d46 0x110422b8fbf044e 0x143c45380fb0036 0x31d20e3c519110e) (w 0x3e7435084df0e2a 0xc4038f1d00be 0x143c45380fb08fa 0x2ac0e38519110e)) (q (w 0x1cf40da83210382 0x162a126c1030056 0x19347b38f9d211e 0xe4c5678af70fce) (w 0x9340f38f0d06e2 0x300c2a58df70b36 0x221c05581c70c2e 0x19a42878519114e)))) (q (q (q (w 0x40c19082330382 0xac39e81b508fa 0x5600d8015117e 0x2302055c2672115) (w 0x1aec65a81db0ba2 0xc84403821d00be 0x253c036808110fe 0x1cf407d81b50206)) (q (w 0x5432988af0056 0x164c1ef41c1847e 0x230417885cb119e 0x1a7436c81db0692) (w 0x21fc78e80810d42 0x201c10e8233039e 0x3ec0da81030642 0x54329802b0e7a))) (q (q (w 0x9a47b3825f047e 0x5432988590382 0x227c2208e0e8383 0x1a8c3848cff0902) (w 0x233a0e3c6a10e2a 0x71c24c8e791fae 0x55c34e81db1182 0xe5a0e3c0fb08fa)) (q (w 0x107c05c83ff007e 0x32d470485d1089a 0xa3c0e3808110fe 0x15c028805f001a) (w 0xc94191821d000a 0xc9c19088070f76 0x11f4081801b0382 0x22bc015873d036a)))))) (q (q (q (q (q (w 0xfe11f80150ca6 0x23040fd83231f0d 0x23ac42c81db1ece 0x22bc0da80ab0d3a) (w 0x1cc0ab86a50d7e 0x54329803f0ef6 0x40c015873d01f6 0xac39e81b514ca)) (q (w 0x344c2c980f6807f 0xbc44678d8f07be 0x1b647b383490b9e 0x253c350825f04ea) (w 0x146457801b02ae 0x1b6438286a116e1 0x233c1788349147e 0x6c2fe82af18fe))) (q (q (w 0x2ae329886b01f6 0x21ac40080ef022d 0x40c07d805100e2 0xfc00183210466) (w 0x194c015873d036a 0x363c7b340ef802a 0xbc412f8275119e 0x1a8436c83490696)) (q (w 0x390409f80ef16e2 0x22bc2a580ab1dde 0x21fc2ea807100de 0x8cc42c805100ea) (w 0x1cf407d81b50642 0x5432981030056 0x3ac2037c03f0006 0x15fc1bf836f09f6)))) (q (q (q (w 0x72c6ce81e71dde 0x175465a83c30a32 0x7cc57b89f880e3 0x115c2268fbf06de) (w 0x1c471f82c70c26 0x175465a83c300de 0x1b403a887f0a32 0x3ec081801b00a2)) (q (w 0xc841138233115e 0xc015873d036a 0x543298859007e 0x1adc17681de80a3) (w 0x1c1433c8a3f05a2 0x25dc5b88049023e 0x253c1a586d90d42 0x3efc159801304be))) (q (q (w 0xcac30987bb08ae 0x40c2fe82af058e 0x89c435880101f6 0xac39e81b50642) (w 0x1dec42c803f0006 0x157c00a865300a2 0x3134272406f8036 0x3d9c7828d6d05ce)) (q (w 0x1c547c2889f0692 0x27fc350850f0db2 0x115c0ab894f10fe 0x96c159806d0126) (w 0x1bc72081e704fe 0x3ec081801b0ba6 0x21ac4568801115e 0x6d419082270466))))) (q (q (q (q (w 0xfc001802b0e7a 0x194c028877b10b2 0x524295406f802a 0x27d438a83490696) (w 0x1c3c385898d0dc2 0x227c1ba8485160a 0x35746df887f1ece 0x5142ea85cf0812)) (q (w 0x9fc777803b1d0e 0xac39e81030396 0x21ac4568801115e 0x22c226844110b2) (w 0x6c30b84571f7e 0x2fb201dc321044e 0x1d8c467407185e2 0x2ac63f87bb0242))) (q (q (w 0x4c01d8e3f0656 0x230430b84571f7e 0x1443bd806f0a96 0x3ec081801b10b2) (w 0x89c11980150ca6 0xac39e81b50642 0x7fa01dc03f0006 0x6c6df8da30506)) (q (w 0x2dca028c6530206 0x3a1a037c37500ea 0x142049c5d5013e 0x12143bd898d0e2a) (w 0x24c43f837500de 0x185c22084571f7e 0x40c00d854b1182 0x1eec11380fb08fa)))) (q (q (q (w 0x194c4578e41064e 0x8cc191810d002a 0xac39e81b50642 0x14601d803f0006) (w 0x12642508e79119d 0x1c546f2889f19fe 0x96c03681570d42 0x43402885d303ce)) (q (w 0xc9c19187bb1c82 0xc19082330076 0x5432988af007e 0x1cf408181b501f6) (w 0x145c6d740158056 0xee00d8c9f0a96 0x29d4190805f100d 0x367a01fc03b0036))) (q (q (w 0x1c5467f889f096e 0xcec24c84770d42 0x4ec3dd8fbf1c16 0xfc08e813d025e) (w 0x1144309873d0206 0x6c0158015002e 0x240c44f405191a2 0x2c6454588cf14ce)) (q (w 0x138c23d8cb90932 0x1441a38aef09b6 0x26ac28b873d0206 0x184c30c8c9f0a96) (w 0xac00a801708a2 0x243c7b340518036 0x237425b8b0f114e 0x23e444387a51456))))))))) (q (q (q (q (q (q (q (w 0x125c3518f0701ce 0xe3c19d849908ee 0x4ec7df8c171c16 0xfc001811d027a) (w 0x186402886530076 0x327c4d586130a96 0x5400b851708a2 0xac39e81030036)) (q (w 0x280402d8806802b 0x359409c83210036 0x8441a4403b802a 0x3c443082ef007f) (w 0x9f472040518f4a 0x27fc23d854b06de 0x185c3098aef1806 0x89c00d89ab0862))) (q (q (w 0x8cc28d802b1486 0x359409c83210076 0x3e7402840ab802a 0x2b0c2b0871c81df) (w 0x1dec4608fb912fe 0x3bc329879d10b2 0x359428d8e0281ef 0x5163af8d64822f)) (q (w 0x21643bd827501ed 0x3bc0ca86530efa 0x37d407381651dde 0x5142e78f670baa) (w 0xc408b903518fe 0x3efc04d81691202 0x1104113801b08ae 0x40c39e80170156)))) (q (q (q (w 0x8cc28d802b1486 0x359409c803b0642 0x3ee46d440ef802a 0x2c1207bc87f1182) (w 0x3dc3298f9d1b92 0x3bc6a08c810efa 0x5142ea824f0b9e 0xc481a80e71bea)) (q (w 0x45c04d81691202 0x2ac11384571f7e 0xec00b851b1486 0xc8411981030056) (w 0x26ac00a8d650272 0x31cc77740ef8036 0x45c63f80ef033e 0x115c7df809b02ca))) (q (q (w 0x6c52182270156 0x4e419082330a36 0xac01d80151aca 0x14425388dc8157) (w 0x1d740ee40518f4a 0x216446780f10692 0x299c02886530f3a 0xa451d8fbe80a3)) (q (w 0x3a2c0cf8a5b0142 0x1ce430940ef8272 0x546b2801b0862 0x3bc02840f78156) (w 0x4e439e8103100e 0xec00b80151aca 0x3dc22080ab0056 0x3bc1138a4281df))))) (q (q (q (q (w 0xc84119851b0056 0xec00a8d650272 0x45e32988dc81df 0x39c2304145919e) (w 0x201c162805f02d2 0xc84119851b0206 0x128400a8d650272 0xec00b80ab028a)) (q (w 0x17e0778df50056 0x26c191810d21c1 0x89c6998fbf00a2 0x115c22686c500be) (w 0x5c05580f70882 0x4e419082330076 0x1cf400a8d650a36 0x56081802b0036))) (q (q (w 0x18ec42d858521b1 0xd2468d885f0502 0x1c3c4c686e10e9a 0x1cfc29f403b8902) (w 0x126448b84f50cce 0x6c699825b0076 0xc84196847d0206 0x54194802b205a)) (q (w 0x86c1b285a48077 0x1d7c2ea824f0796 0x39046d78da503da 0x89c198855d0cc6) (w 0x184c220803a80a3 0xac00d831100a2 0x541948321065a 0x5a4012802f01ce)))) (q (q (q (w 0x2704742875e804b 0x54198801b004a 0x11f40888321044e 0x136a012c1690056) (w 0x9406b86130cc6 0x9600a801b02d2 0x26c4ff84570371 0x89c00d80250142)) (q (w 0x180a012c51b0642 0xb3415a846b018a 0x3c417b8a2b0232 0x1c3c369869b094e) (w 0x9201dc98d0e9a 0xcc452140258272 0x9428d81390642 0x9623e80150056))) (q (q (w 0x217c4a284a108c1 0x17e2cd854a80a3 0x2ae04d81e504a9 0x3160ed85851221) (w 0x52077c4a11205 0xcb46fb40f78652 0x187457081498662 0x6d600a801b1382)) (q (w 0x7065c38d470955 0x4741f5896b1109 0x27d45b884850bc6 0x1b6436e86a1131a) (w 0x71e07d834b129e 0x89c12d808b0371 0x1e042a681e71906 0x97c13482750006)))))) (q (q (q (q (q (w 0x70454488d5038e 0x110423e85b90cca 0x5242a58457108e 0x221403683728383) (w 0x22ec7358269129e 0x71c52b8fca838f 0x36bc0018f0b0f02 0x132c264899d114a)) (q (w 0x199c27184f5099a 0x6c308854b0382 0x22ec23e80150206 0x1f8c07d80f710be) (w 0x12640da8847004a 0x1b452a41c18056 0xdd40378b730f02 0x47420087a280df))) (q (q (w 0x231c16985aa838f 0x13447a081e500de 0x22ec220847d0cd6 0x9bc77e406f87d2) (w 0x19b41a583490406 0x1b844938b71023e 0x12145b9870f00f6 0x174c46a88c706ea)) (q (w 0x21c4220806f0b9e 0x1f0407d88b9101a 0x406438980130666 0x14644df406f88ae) (w 0x181c037888500f7 0x23540c987a280df 0x316c3358e5f0b9a 0x3dc42f806f0006)))) (q (q (q (w 0x943f1802b108e 0x12640da85190206 0x64e00a801b0382 0x23543c08c0d1699) (w 0x22ec2048a29083e 0x75c51189828397 0x172c51988d483bb 0x7ec0ee858083f7)) (q (w 0x2dcc1b88375118e 0x3ec42f84410102 0x22120eec003108e 0x181c03781dd0326) (w 0x1f8c423885f0382 0xac00d8499036a 0x3dc01280150206 0xf241c087128327))) (q (q (w 0x25ac65a840506de 0x3c7444285190396 0x2f4c74341c19176 0x291c19687131bc2) (w 0x7060e080032032 0xa037c06f1a65 0xd24173806f18aa 0xccc3e0811f0696)) (q (w 0x249c627806d0382 0x2b9c387811d0dc2 0x3ec67b8457089a 0x233c438880d1172) (w 0x6c3f1884710be 0x9400a81030056 0x1be0c9844101ee 0x20d20e0cbfd19ed))))) (q (q (q (q (w 0x72e0e0884307ea 0x342467b80fb1655 0x12020e5c1cb1062 0x24bc36c898d1b36) (w 0x72c3e587cd0fbe 0x17440018e4d05ca 0x27042a68d470ad6 0x7ee74c803e83bb)) (q (w 0x5220ffc47d05ca 0x7fc72682118b36 0x94081802b0f9a 0x152c0c9844101ee) (w 0x5400d806f1382 0x2eb41ec8de883ff 0xdbc25f811d0a0e 0x15fc74c83ad15ce))) (q (q (w 0x8447268149041a 0x152c23681dd03fe 0x270430e81b51356 0x6c220819300de) (w 0x11f400a81030056 0x136a037c0f7004a 0x211c01287e3038e 0x267407b885f0056)) (q (w 0x54037894b1176 0x42fc0ab41938036 0x8a46d68eb8836b 0x1e041bc81b5078e) (w 0xf5429988d5170a 0x71c26f8321077a 0x40c19881490cc2 0x211c07d80f710be)))) (q (q (q (w 0x189401287e30056 0x143c45286690c26 0x1bc4a58519110a 0x26740c9801b002a) (w 0x184c31188bb06de 0x1bc30b80151296 0x2bac26f41938036 0x1f8c33181c7036b)) (q (w 0x217c0158847004a 0x1bc4a5861301ee 0x64c1b280150036 0x316c2a5419387d2) (w 0x221400d81c78c2e 0x54037894b0326 0x2ebc26b406f8036 0x64e6ba850f06ca))) (q (q (w 0x40b45438aff0551 0x18c423e8e991b12 0xac3348aef023a 0x64c30c80f70206) (w 0x188c1b7802507d2 0x11f4309855d002a 0x77600d806f0c62 0x37dc2cb82810be5)) (q (w 0x405a0ffc5c30662 0x160c08e837118d6 0x103c5c68b2f160a 0x84625081ff10b6) (w 0x40b210dca370f95 0x18c407b821d8056 0x249c78e422980de 0x84431c80030eaa))))))) (q (q (q (q (q (q (w 0x20c442880fb0942 0x3ec5f68f1c8423 0x3042c18166849b 0x6f447b8d050afe) (w 0x96c118806d0726 0x33a46fb81e704fe 0x12847e582eb0eea 0x3ec1f4863108fa)) (q (w 0xc80c81ff15fe 0x170c5ea40c1849a 0x1024207884302cf 0x3044cf8839120e) (w 0x306318847d0422 0x241c204816720c5 0x3043e687d50942 0xac1b781dd0452))) (q (q (w 0x152c30c80f70206 0x189431186170326 0x18c41f486130aba 0x5423e802500de) (w 0x128457f40c18036 0x9408187cd0faa 0x2bfa0b3c06f01ee 0x6c30986190206)) (q (w 0x3bdc41841dd80de 0x24b431c81dd0eaa 0x3dc081802b02ce 0x184c31181930c32) (w 0x47423e806f0c62 0xd941f48015036a 0xac81680c10036 0x81c037863101ee)))) (q (q (q (w 0x20e2060c0150036 0x1daa0b3c0ef049a 0x43144fd825f1cd2 0x13442187210dc2) (w 0x11920c9c83905ae 0x23e435682050e8a 0xad40ec826104d2 0x260c47b86a30366)) (q (w 0x64c07d8c4f1a0a 0xe6432b81670aaa 0x1420b3c0810abe 0x59c028c83101f6) (w 0x13d427186310cae 0x64e61b804c82cf 0x59c0dac7cd0faa 0xa0b3c4f509c6))) (q (q (w 0x59e2fe81671b5e 0x20e444e80fb2125 0x1b7c4c68959009a 0xd2402841dd8db2) (w 0x138c31881b503ba 0x40c015801b02ce 0x1bc07b80250cae 0x5427a84cd0882)) (q (w 0x40b406084c90996 0x1bc31880f70056 0x3dbc71d81c080a3 0x7443ec883d10aa) (w 0x1441b781d3039a 0x40c01584fd09ea 0x3dc012847d002a 0x1134220806f0c62))))) (q (q (q (q (w 0x313a028c01b0182 0x1b4c3a68167803a 0x2b9c387898d124e 0x17f44258b390902) (w 0x77a0dac0fb0036 0x39bc24286b706ea 0x25dc4c68679037e 0x1b640d980cb0e0a)) (q (w 0x12403f8349147e 0x3ec78e8c4f16e2 0x129c3c88bed0197 0x40c2fe81b50382) (w 0x304220806f01ee 0x2ff423f41b38036 0x36ea0dac631166a 0x102448341bf986e))) (q (q (w 0x172c2e18bd50c32 0x20c40df88431512 0x36bc0e58002837f 0x6fc41c850f161e) (w 0x20fc3188b3507d2 0x20c41b781b506ea 0x40c01581b3107a 0x1bc07b8025002a)) (q (w 0x6c060844d0882 0x31b401f41b380a2 0x304220847d0206 0x2cd407b802b1062) (w 0x6d603786310056 0x37a42d588f11f95 0xf2c08e81d709ba 0x40645b88e6f0c6e)))) (q (q (q (w 0xc49386d30e9a 0x1214040870f131a 0x18c423e810316e6 0x144060844107d2) (w 0x6d407d81b306ca 0x417a0dfc06f0942 0x21447e588f1049a 0x160c250863108fa)) (q (w 0x75c4c180028397 0x230a0eec57d1b5e 0x774693877905d6 0x72c287853f086a) (w 0x126407d847d0b06 0x349a0e5c37506e2 0x3c7400190350196 0x25e43aa81d7124e))) (q (q (w 0xd541b881cb0c6e 0x2e1c30c8607037e 0x54081801b0bfa 0x110403780f708fa) (w 0x6cc1b280510182 0x273a0dfc1b501f6 0x276400141cb8a1e 0x15fc0eb89831e46)) (q (w 0xdd444e85cb0b2a 0x32a0eec0fb06e2 0x219c242870f124e 0x6fc0e5885103ba) (w 0x3dc00a81030bfa 0x6c060844d0882 0x3ec0d9836900a2 0x1bc2508499036a)))))) (q (q (q (q (q (w 0x740e0884a80a3 0x249c369874d189e 0x33dc573870f131a 0x17f40da80fb00a2) (w 0x1bc07b81030036 0xfa00ec0c10882 0x37cc3e684411b36 0x40c015801d0f96)) (q (w 0x30403780f7004a 0x18c407b802b205a 0x106c29f401d80de 0xec3c7405194ba) (w 0x30624c865719ee 0x184c31181a9130d 0xccc02880c10882 0x40c00d85fd09ea))) (q (q (w 0x20c40378025002a 0x213428c88550056 0x33a060c0f7003a 0x1c5431c863505ea) (w 0x1a8c35088f90cfe 0x1fc45b88b330026 0xa1c30c87af023a 0x11043098d7b09b6)) (q (w 0x214c42581030bfa 0x1284015883101f6 0x213428c8e9f00de 0x32e00d80f7003a) (w 0x1fc4527896b19b1 0x3fec1e4806d10b6 0x249c38a84dd189e 0x2b9c387898d023a)))) (q (q (q (w 0x6c74f80cb19ee 0x3ec42a80150206 0x213428c802b1062 0x2144250876d003a) (w 0x33e03780f70182 0x263467b8441038d 0x33c271804d0e2a 0x6c06088510942)) (q (w 0xac418806f0206 0x30607b801d109a 0xdc42028d4d0c2d 0x33dc241806d0882) (w 0x1c54493898d189e 0x13420f84a10e42 0x6c27184f9128a 0x1bc00a86570206))) (q (q (w 0xac41880fb10aa 0x3dc00e884d0a32 0x126447e40cf8182 0x4740288b71205a) (w 0x184c26d88510c32 0x40c00d84410196 0x20c40378631002a 0x213428c88550056)) (q (w 0x32e06780f7003a 0xe0420285d51749 0x109403687f10367 0x137466c8c4f0792) (w 0x1c3c08e892712d6 0x540818cf715ce 0xac41880fb10aa 0x14640678e9f0182))))) (q (q (q (w 0x6c07b801d109a 0x14442840c18196 0x33c06084990942 0x6c42a884d0a32) (w 0x7403780f7002a 0x304c6d788f08183 0x1dd45a682750006 0x3f2c0d98409083e)) (q (w 0x40c627806d149e 0x128407b88f3002a 0x18c4015899f01f6 0x1fec5f6847d00de) (w 0x137466c844d0792 0x304081896b09b6 0x126402888f31d3e 0x3dc00d80150a32))) (w 0x1bc318802b0942 0x197 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1425454),(4,1026919682631073927),(6,1026919682631073931),(7,1139547611097399374),(8,136901480046743),(10,2064562),(11,14362787926),(12,1188999232510689289),(13,242),(14,11946090575),(15,827042477460455760500823244872),(17,846849518089030855946956030024),(18,11946680407),(21,1499314),(29,849264348114804446112893894681),(31,26599578134321574636158998),(32,9298280534813437223084),(37,999899734335545479),(38,12987052816778924843040),(40,626471110534672737409590558927),(45,133605092581515),(47,136904835883177),(48,123160269168823),(49,136901547188390),(52,544755278406032920444406988938),(55,11946360919),(56,1292599617871339552),(60,122406174417886809864421391),(61,1695919),(71,788217906391629969),(73,932341891634372743),(81,601708682713170795202264613038),(83,927837191354318991),(84,117659959279767),(85,6494042137350383067271),(88,4624926718781908451817054773846159),(90,1099011914909606109),(93,133605562441875),(94,9187564030578574876841),(96,97862373867551),(97,708186330525489717430808944659),(98,36574175471421784959868953),(100,465561775529117575319551556915063255744546),(101,564567156471965981876404543519),(102,8892402627796626956433),(104,549711876184927797274760921228),(109,133606703292563),(113,1013431975707648145),(114,8302025743299115598028),(116,1072111387911702669827462397966),(117,72846193346994698733568198),(119,36574286124867380379582496),(121,1139536065151107231),(123,1581234),(126,16980287666),(128,589326561757607511420547874955),(129,1458209),(134,9298028306845622722732),(135,932332544376094855),(137,8818512056613516525702),(139,138555109081195),(145,4206235996806088712202),(146,8191178615430451536019),(150,133605562441806),(152,14362001441),(162,16913465464),(164,16980402344),(168,1135030264284848159),(172,10588994101594923728925),(174,12953509966),(179,34348745482085125467775979219619586767778369232923),(190,3579082724898160984081),(195,1508741612518481937),(199,123158188392481),(201,36573585126071831024304160),(219,58280626102301),(220,94018043199622),(221,98416089710726),(222,124804368777350),(225,92918531571846),(226,95117554827398),(229,8892357587952868196564),(231,132505043869835),(234,133605428486346),(240,1094493471136538771),(244,1139547611231699154),(246,14765605023),(247,932341340871843994),(248,14765711507),(250,1139544312495481045),(251,819750800968704134),(252,1035929631336022183),(253,4340886313111574242737852258910240),(254,1035927981128999046),(256,932325396946477086),(259,1139544311220289714),(267,113810125013131),(269,7084369466306188484638),(270,136352328204345),(274,1013428676904345745),(278,139104530219189),(283,918831641232777354),(284,1121528813870252205),(288,103375628089502813068115986),(289,11142342363015744405542),(293,139103322112160),(297,1013430875927601309),(310,960738189015586725192555298833),(312,589328375662908828270603133070),(313,14094516383),(317,72846193157825370428661928),(323,122060556353675),(324,6641625096039064371233),(326,122059616346259),(329,2398324453952106733582),(331,1094498418939207840),(333,75264598469620858474914005),(334,8523368657784717525126),(335,8412728728488221335697),(336,106115153797167),(342,8412728725739174199456),(347,29319845686869884500394006),(348,164715609380834053906844411840907626881046),(349,932332544577454225),(350,869295895166124152),(351,16913121358),(354,95669055742095),(362,72543740504141109051113629),(363,34155733486838174628306975),(364,586850681567820297040409387030),(365,9335169525961117646987),(368,62480652685583583982843168605641965590),(373,34155069282441684479819793),(383,9150688557930317758618),(384,8781677098768578896011),(386,8966144564247706214545),(389,1121529913448865973),(394,136351858475181),(395,123154966519841),(398,124808999788679),(410,62871780292669494613074056),(411,87971601793166),(412,11843318655411645177888),(413,10552339325116261589018),(415,810742502202146832),(416,85771571437601),(423,9187573055923462873261),(428,188022327369750),(432,1950157048700657686),(433,14794739153262386675778),(438,1441218405574565920),(451,279803768724178308412075098134),(458,69521425955105635693084872),(480,74961665957369359715942550),(506,53801368292831764477640735),(511,936862535504150670),(512,292764214429433881),(515,8781650092016235233422),(523,12987016787981905428497),(526,1008911880117420065),(527,1026937277300465809),(536,14765670559),(557,9298023790046486437952),(558,34156139337725794375295008),(560,549706433878633453079281008662),(580,139101107109921),(589,626472622208505632654697898199),(596,123314123386405014953541657),(608,136354476007638),(610,819754099772031030),(617,1089971176791556242),(626,123315045737123898500644930),(631,1135040159085330600),(637,125359158263965),(642,68917073752784907527233681),(645,9335065933273478963345),(664,1080987070233444441),(677,1884387),(678,16040878255),(679,136355885244595),(684,136902151168160),(685,132507124932816),(691,67103131485900327661568064),(694,75264635376620353927921863),(699,71939646596776410226499790),(708,963870385950048399),(712,255044967790932804961032200217),(723,1080992019110232232),(724,623996742093050392255105949896),(726,12618036865563303231567),(729,26599578080278379107713046),(739,131957301805228),(749,123155906691105),(750,710614156725252678529719926816),(778,1139544311555932373),(781,13724936101522781667380),(787,133606837969077),(788,76473561187222836313997518),(790,118209446797471),(791,1135043461982617780),(805,1121530463204868153),(807,26296534905579584641818650),(808,1040445325121503367),(814,23879015370789649801011222),(815,9335174030106943537182),(818,1941725),(822,14351864145614343323654),(823,71939277558301695017074823),(824,14499438098204019736582),(830,15089887040847405711394),(831,3449143),(833,3514655),(834,3547439),(836,2203913),(838,1292599617871151129),(839,3350797),(840,3481873),(841,3514641),(842,3547409),(843,3449113),(844,3514649),(846,14206428078128464511811598),(848,3383583),(851,9187573042176412975271),(852,1135039061318017102),(853,8781587041620981964945),(855,14499591248083033849922),(856,3187015),(857,8191142586633432547467),(863,3481903),(865,76473745663680668403204275),(866,138555110105300),(867,911196412064140109638250856502),(869,2892087),(873,3547447),(880,3547457),(881,1949911),(882,16617236399593237087901235419493253126),(883,14942313105852063088706),(884,1035908187906162790),(886,1080944184179867760),(887,15052993570294320398402),(888,702641815480746012),(890,1441214007528063023),(891,3383631),(893,24181431311140196295327758),(894,3514703),(896,3187027),(898,34456821063449881121734662),(899,136354476007629),(900,3449175),(902,3514711),(905,1116972981198831736),(907,16913006656),(911,80273610948714),(915,3383655),(917,3481959),(922,91278068836016347458822161),(923,8892357587952868188320),(924,16645005533),(926,16912924726),(932,16711983320),(933,73450656270314461604733078),(935,1896081971361808440),(936,3579064710499651502097),(939,111225787599529898595065903),(941,6789212565475876470904),(943,1949855),(947,8486331036855090684078),(948,1094493471136932041),(953,86444911428887246354432014),(955,515044718053547161499015979144),(964,80273610948632),(980,1026919683100868776),(981,16926990841650492131713038),(986,931005871429744064899861381174),(995,8781686130709462900941),(996,86867928686625),(1012,12322933991431280402446),(1014,819735405792378934),(1016,864771402066083904),(1019,8356949515742184425547805761994777),(1020,963869287847886934),(1021,1008886590141939808),(1027,97868213076106),(1031,1950089428668399638),(1033,1135006073687965820),(1035,87971601817742),(1037,9187505493132019638479),(1038,968389930576674995),(1041,12986944724889504055321),(1043,1121529913046376658),(1044,76171514204269011489185972),(1045,9298239982621621100591),(1086,131951798304880),(1094,1117027412662173850),(1095,36573216092080926179401742),(1135,326708294157513406181957256344753058005006),(1136,864786793550454801),(1137,1080969473349263407),(1138,12322934001327489499206),(1139,125359158403281),(1140,8781650092016033931406),(1141,11142342353119804121105),(1144,9150621011627119288416),(1145,9150593972441799458873),(1147,19647110820264355939139598),(1148,3449209),(1149,299615645461891771489036132384),(1151,3383599),(1152,116009685147786),(1153,36574286124867380446691360),(1154,569488992246759864536675057696),(1156,12986944725439260139551),(1157,13873054991866326212696),(1158,9187573055923462529205),(1159,279803768576604364068803043350),(1160,4464580488031405129753),(1162,1139533863913267344),(1163,136354475982937),(1165,8781623074816718921863),(1166,1026940026280878283),(1167,589328375662890811123247399054),(1171,3547423),(1172,111526358554691710335696904),(1173,11142297321521979711530),(1175,11806425149669892284448),(1176,76473745663674068514472104),(1177,999920077112467595),(1178,12617969311017995788313),(1179,133602676392070),(1181,11437526296992653131814),(1183,999917328803635350),(1184,14508844018487257410519054),(1185,10551974489564368805902),(1186,995401079087431744),(1187,1026944424863858842),(1189,1139547611231568050),(1190,12618009843414642122777),(1191,2398292919958622093326),(1194,1085494517749383337),(1196,3514721),(1197,10588822942266880737311),(1198,9150512907648506642489),(1199,3481935),(1201,626472924476808986263375249577),(1202,1026944424931369167),(1203,1040449725382910154),(1204,1139536065151606984),(1205,139102114128026),(1206,133605160050886),(1210,1026944424327389391),(1211,3383607),(1213,1445722008624758840),(1214,11843201539279130247199),(1216,2810167),(1217,195611453197918226425913270294),(1218,16980418780),(1220,1292580927314640918),(1221,26599578080260235488083990),(1222,3383639),(1223,3088727),(1224,2547999),(1226,1292563332980850710),(1227,26599578080273431238426646),(1228,2810191),(1229,122059616534675),(1230,139103523545288),(1231,9150593984536427307062),(1232,1544788004408262688),(1234,14315123807345938333762),(1235,1139547611231617208),(1237,16309330098),(1238,1589797059895279630),(1240,122056462221454),(1241,999917878961954963),(1242,7084265876919165763648),(1243,122060556312715),(1244,8191142586083341156491),(1245,999895335215218827),(1246,932341340804694166),(1247,14899863727),(1248,1139547611231699122),(1250,15503990991),(1251,118208238706835),(1252,9187505493132019622091),(1253,29319698112943136232964110),(1254,16174997711),(1255,72846193360510996046348500),(1257,1139547611231748312),(1260,1085494517078286505),(1261,2941271),(1263,26599578080260235488075790),(1265,968389382498336903),(1267,12953510063),(1269,15369650290),(1270,1071953480082661515),(1271,14508844000472858901004302),(1272,16711983288),(1274,3481969),(1275,8191322730068435910791),(1276,8523395675534191083655),(1277,11806208971939372072977),(1279,999914579822854282),(1283,623997044361407791257462669479),(1284,8781650092012006416455),(1285,824252750724522122),(1286,16712007861),(1287,133605831188693),(1291,616562149648228911029689663622),(1294,2398324455051618361358),(1295,76170591776977940905164954),(1296,226503757856800),(1297,136343804387383),(1299,15033966775),(1300,1085492868750647503),(1301,13872496542762075086873),(1302,13208332681418425950255),(1303,11843354666614263267366),(1304,11806461178466844147744),(1306,71939646596776408078729384),(1308,9335079444071958790344),(1309,113260436381843),(1310,19647110851799448935407638),(1311,2398328961401299927062),(1315,130853629173902),(1316,1071952929991499918),(1324,11946770591),(1325,1013416029702013078),(1326,1085491220020134095),(1327,819690869933482001),(1332,8191106557286322126983),(1333,133605562597523),(1336,1013428127551529110),(1337,8191304739859517849742),(1338,133605092835482),(1339,13577366650333239574576),(1340,3449191),(1342,999917328870465671),(1343,68916963067816319242567830),(1344,1089971177127100555),(1346,133602072543379),(1348,1139544862318362829),(1349,1026944424662982860),(1350,8892402627796627038377),(1351,8191322758109539254407),(1352,1121521666642092236),(1354,12953510067),(1355,125359426871496),(1357,11409768499),(1358,596758434119136660111943450804),(1359,136903694032953),(1361,9187577558973267247304),(1363,932356186829086879),(1364,1085491219147604166),(1366,106115020226720),(1368,1085492869623087313),(1369,71939498815632946306007182),(1371,9150598492536249622688),(1372,136905573081145),(1373,72241730450702581410390176),(1374,133602945089690),(1375,15237447501882203758617),(1376,279794095952431733781381242905),(1377,29319661219450040407744537),(1379,1013397337668722827),(1381,954875282531164297),(1382,963886330949066886),(1385,12987016787981636993041),(1386,134156727894199),(1388,1094496769738989718),(1389,13577312604387119996945),(1390,1094498969164882074),(1391,12986944727638752886809),(1392,136905573990569),(1393,1949921),(1394,6715398548333900587023),(1395,26599578134303431016529942),(1396,827009236169709322316370542671),(1399,122059885224090),(1400,10551929440923711389721),(1402,8302034753246612430993),(1403,1071983718934585510),(1404,999920077649854668),(1405,16926990841650492131688462),(1407,4464634531777360625696),(1408,14508844000472858901004305),(1410,29319698144468883111936022),(1411,11437274089914821189654),(1413,1292586425275514912),(1415,16175128798),(1416,86871888756769),(1417,1040449725517127830),(1418,932341341543014542),(1419,8781650092566124912779),(1420,1121521666105204940),(1421,1589814654229102662),(1422,29319698112943136233275424),(1423,1544765462205054998),(1425,26296202859679909463449626),(1426,16926990841650492131721238),(1427,1396217593001820182),(1428,122060556353715),(1430,26599578134303431016497166),(1431,29319698112917294823981078),(1438,71939646596776410427867342),(1439,819742003734659211),(1440,1072082975572320985181528924174),(1441,8412715211641354518682),(1442,34156139369260888915304480),(1444,1026944424931369105),(1447,76473745663681218024734920),(1449,1589788262728417302),(1450,999886538786586657),(1451,999917878962176135),(1452,9187573055923462873301),(1453,136351656190009),(1454,71939572589096243238879400),(1455,62870636635062723996123271),(1456,1950088878576943126),(1457,819708462119526429),(1458,1121523865061089449),(1459,111225344855148633803726895),(1461,1121520017039089872),(1463,9298244511517264969932),(1464,10551929453568162258970),(1465,26297162157928485549760526),(1468,13208413754460270772294),(1472,9187550532427432263849),(1473,7464674484083645453358037196857361),(1474,4169319980765129392145),(1475,1139544862251253964),(1476,1139547611231781084),(1477,9298276039463033012434),(1479,12987052816778589241376),(1480,75264118786712700272099528),(1481,1508759207657734176),(1482,29319845686895725909377038),(1483,3579082724901046706193),(1484,34155069304946488477171729),(1485,122059885199499),(1487,3579060207452397232153),(1488,11437373169657520209951),(1489,139104530301141),(1491,207262304370720),(1492,7932924206644854997131),(1494,9335151509363786260680),(1496,100949475365906288218857546),(1498,1040450275608510671),(1499,1121528814205984976),(1500,76473745650163272316977352),(1503,819690869933482013),(1506,968387730009702535),(1509,238048629948448),(1511,15680241428789941633041),(1512,1121529912979284173),(1520,589328375662890810573491585166),(1521,15973671119),(1523,9039449580055466278944),(1525,75264524628593670587252920),(1526,157784281120800),(1528,827011049595584393299989028878),(1529,12618009843415447429145),(1530,71939498950755776856178823),(1533,36573216146123571549315086),(1534,188570606698528),(1535,8191322730618527293575),(1536,544988887400325145),(1538,4868332964280764831693917704011823),(1539,8966135533403448066102),(1540,5821648315285725622554399351242777),(1541,123709823844512),(1545,34155991687204313848217632),(1548,1080990369305968814),(1549,2744641),(1552,1441205211435040793),(1553,130307027779789),(1554,1090001967278514374),(1556,8892402627796627103889),(1557,1121530462131069129),(1559,9335174031210213744855),(1560,1139544311555875029),(1561,103375628089503363965288518),(1562,1026944424931295389),(1563,194068164837408),(1564,999917328870719511),(1566,68917073752784910748811421),(1569,9298276032309361516649),(1570,1950141653927059482),(1571,123159866687693),(1575,10551929453568162258958),(1576,134156727894231),(1579,1026942225639629000),(1581,1892559),(1582,1949903),(1584,63169953139549035506647062),(1585,12148097178),(1587,133605831155925),(1590,117659958239255),(1591,69520872399639042279432326),(1592,8892402596457726746766),(1595,614086269754247219197479911584),(1597,15532703509397612847192),(1598,7637771781922016583734),(1599,136905506963637),(1600,869295894964723857),(1602,9187523502581048852648),(1603,117659959222411),(1604,76473081513324626279194778),(1605,222109200965650),(1606,1008906933858443360),(1607,9335079444071958773914),(1609,5111642644108036047927687804731526),(1610,1135012671227568284),(1613,67707778714526292569571424),(1614,98416425255046),(1615,133605831139506),(1616,133605831139509),(1617,968374535870070918),(1619,7637740263871517638790),(1622,8191322730618527391891),(1623,968361341193633816),(1625,5387070839943407804471),(1626,8781677113613797769358),(1627,87971601719435),(1628,73450766964290252902662348),(1630,15369437304),(1633,9335174031209408151713),(1634,1071983720074961031),(1635,116009148244110),(1636,139101778206877),(1640,1040450275608486038),(1641,1089992620221554834),(1643,8486511180284925698087),(1645,9298244502719494168718),(1646,564568668182836511250916311197),(1647,1040445877024710791),(1648,1049465171377447046),(1649,1035947225669755014),(1656,13577312602188029632529),(1659,12617969311018801094687),(1660,255035295166715121084143968278),(1661,279805581116675472230868787222),(1662,1013425378637856907),(1663,12987070831177165439005),(1666,26296202859679909463449614),(1668,7600923336362504347663),(1670,8412584591307564245127),(1671,68915892971992665942253714),(1672,8539466439748039542110470267093014),(1673,71939498793112749145948328),(1676,864790096045736000),(1678,7084337941660231131200),(1680,815247750492995727),(1681,864778550032515136),(1686,139104597278893),(1688,871584749912597875665628561425),(1689,1099011915781652655),(1690,72846562326920966499369136),(1692,29319845682389375690997777),(1693,100949106403997718168330257),(1694,58034896418080613427060769),(1695,8191322738864864575623),(1697,8744783635362990448843),(1699,16175194339),(1700,7600878270131204579382),(1701,6715263390865646919705),(1702,16040878287),(1705,67103352950441142543171730),(1707,8781442908838773792903),(1708,6494042137350181625991),(1709,788223404620783751),(1710,1026944424327389329),(1711,1071953480082710663),(1714,16912728094),(1715,8560262142083443261511),(1716,711635268088307742),(1717,9187478466036227449016),(1718,12987016787981905813536),(1722,1013430876531966156),(1725,122060556353693),(1726,86871888371745),(1729,1121502422369714342),(1731,1121523865061171383),(1732,136354474958935),(1736,616567892525618061064776859854),(1743,136355885252801),(1744,16644579511),(1745,1121502422503882858),(1746,16175055023),(1751,15503966383),(1752,122059884806237),(1753,7121262966551994310710),(1754,1026944420837302426),(1756,7600878300365559554063),(1757,12987016787981637378080),(1758,1026944424931434711),(1759,9298276039463032750258),(1760,1932097572630626336),(1761,1094496769671291015),(1762,9187527987483609186358),(1764,9298194954321929101383),(1766,7084252339176946802713),(1768,1085481323139948679),(1770,8191291231260732743815),(1774,71939498793112199188775054),(1776,1116991675178483832),(1779,819742004003135622),(1780,123709823729818),(1782,1139544310817661106),(1786,16913268832),(1787,124806650757288),(1789,1026919682631073959),(1794,1117010367546597430),(1795,15101190319),(1797,133605160050823),(1798,123615100178952994481725446),(1800,122060556288157),(1805,8412544060559849742471),(1811,122056126210131),(1815,8486430102296889712670),(1816,12953305118),(1818,75264598465117808737321139),(1820,122608969900166),(1822,134156727468179),(1824,1026919682631098536),(1827,8486430115490425069607),(1830,1139547611231748280),(1831,16175194158),(1832,133606300901530),(1833,1008885483583037465),(1835,9298276039463033053394),(1838,255032272593907155633241767950),(1839,9150620988537844391975),(1840,1085495067438227601),(1841,1094500068206264470),(1842,133606300901577),(1843,133605092892873),(1846,12322780866295170981919),(1847,11437373169657520111647),(1848,8191075032088930541703),(1849,1441214007527989280),(1850,123158188507169),(1852,1121523315305357481),(1855,2398328957001978265617),(1856,279794095952431733781381193750),(1857,67103352950441142543343774),(1859,8781442908838773768327),(1860,10551749296938616569873),(1861,1013416029702013070),(1864,1008911880251736097),(1867,614090803816416128956676489358),(1868,117659959279639),(1871,133605562744979),(1872,8781582520977380950155),(1873,1085491220019667089),(1874,999886538987937931),(1875,62568515887658852229988495),(1877,1121530463808970936),(1879,1013428677307007121),(1885,792729753094307879),(1888,68917073752787110309036239),(1890,2398324455051685470230),(1891,123709823795354),(1892,299615645461932311582263738393),(1894,75264044999740253590356128),(1896,14757953769650516557876),(1897,932341341542989959),(1900,14508844018487257410486286),(1907,75264524651099022461124785),(1910,9664700432),(1911,9298023803246062305434),(1913,932341341543014539),(1917,108202661326189092844003375),(1919,130853494702126),(1922,3579060206902842753046),(1924,977398780709625999),(1925,292759816382890001),(1926,1121523314097250473),(1929,3210026233041166532633),(1930,9187577550176570228920),(1932,1071952930192629902),(1933,279800745413397015364444094489),(1934,10551893420373096783894),(1935,86441406191725022686732313),(1937,139103254675552),(1938,8892357563211104788625),(1947,7600923328665922953231),(1948,1139532765609566362),(1950,1080995317645164591),(1951,279803768724178326555694850080),(1953,123314123386407213708361757),(1954,1585388571379499040),(1955,13577312604388730609711),(1960,37783396393906147640672288),(1964,8191282194922809221258),(1966,14965915678),(1967,122607760752670),(1968,106691651544554202632413198),(1970,16107151472),(1971,16913399920),(1974,9150512902143969075257),(1976,810742502202245148),(1978,1396214294466838550),(1980,10551749296938616537105),(1994,1080969471202172961),(1997,119310837670039),(1998,1135024762163830873),(1999,1024024),(2002,9187564043225643098295),(2003,111225640025575111036100625),(2005,801725405866311814),(2007,2064408),(2008,16912613392),(2012,123159664476249),(2013,75264229494203688565784788),(2014,8191178615430451437703),(2015,138548264124550),(2020,554664238849610735929219137632),(2023,136352395231352),(2025,100949475365900790123339790),(2026,188030850195478),(2029,16980418785),(2030,106114751733806),(2031,100617327558790),(2032,1035945570160394329),(2035,8264843959342521901081),(2037,122060556288179),(2038,8412728726839155613899),(2039,601708380518649919236868784328),(2041,1116958680500396061),(2043,279803768576640410460558196758),(2044,279805582297415733729370046486),(2049,16926990787607296603275286),(2051,8154411254464099434638),(2054,85771571175457),(2055,1116977929538027640),(2060,11946811531),(2065,9334836212304389947526),(2067,8486466157489234174016),(2068,1094496770007408846),(2070,136352328237113),(2076,1080951332146298992),(2077,8191327264458147504329),(2078,114912791191690),(2079,38219483530618670629929661365341126678),(2080,999917878961627271),(2081,9297807599670978142223),(2085,105563720744993),(2086,15973753047),(2087,123158188081185),(2089,968372336846889098),(2092,648554082684100624),(2093,8302034751047320739985),(2094,75264044999740253590266013),(2097,8855364983771751915550),(2099,11807033199941621514272),(2100,8855301899840790323233),(2102,8486322008206566809616),(2103,1094470377298542726),(2104,67101249760372774411485208),(2106,86441110935733452277014553),(2107,96218744242310),(2108,8855473083357954695207),(2109,132506655138007),(2113,76473745663680668939722921),(2122,4665484102188652763256395961466894),(2123,1914073827399778318),(2124,10551893412126692392977),(2125,255039526444008785631066185750),(2128,1040449725382910157),(2129,12359674331350228451345),(2145,1013431975908999325),(2146,238048629882912),(2147,1071971074416623758),(2151,68917073752785460571381905),(2158,7932964730244871307328),(2162,86446092128651529427345434),(2164,864791189852258327),(2169,616567892931446430686386995406),(2170,76473450488743995547205838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546779 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23cc065811d0c9d 0x40c0158051133e 0x18c407b847d002a 0x1bc25084990182) (w 0x26143c9801b0a32 0x740378015094e 0x11045f386128197 0x1bc081801b007e)) (q (w 0xac41a8f6d01f6 0x30400e806f0c62 0x242c308403f8196 0x3f607e8014819f) (w 0x146426d811d21c9 0x110463684808367 0x11f45fe8bed0366 0xac065803f205a))) (q (q (w 0x18c407b80250206 0x210a01fc0c100de 0x17342a5883f019e 0x32e015801b0ba2) (w 0x6c067c4cb040d 0x9b20d9c015007e 0x3e407a81210cda 0x31f40ab81550ed6)) (q (w 0x20cc4748a6b00da 0x6cc28c883b0fd6 0x1b8449388f90196 0x267402687210e32) (w 0x20d44cf88390f5a 0x40c015801b107a 0x74037863108fa 0x140427a84e30182)))) (q (q (q (w 0x59a065c015007e 0x1c3c43389270da6 0x132c67b8ae708c2 0x18643098441099a) (w 0x40c00d85fd0c72 0x3ec00a803f09ea 0x1bc06080cb05e2 0x32c1788103174e)) (q (w 0x23a207ac06f0182 0x6c627806d019e 0x226c4ce80cb0206 0x1bc28c80f50942) (w 0x33e01f801509ea 0x17442a586630c21 0x40c00d8071019e 0x3040658015007e))) (q (q (w 0x64c43b407180de 0x13d406582f100e2 0x40c060803f09c6 0xfe00e806f002a) (w 0xad42b08a2f0691 0x1104619861b0046 0x184c35887010e8e 0xe8430c89a50dce)) (q (w 0x18ec31c83d108ce 0x1c843aa804d0a5a 0x40c00d85fd0e1e 0x1f2c00e80150cae) (w 0x86c3eb87cf0f9a 0xac01280f7007e 0x1f345e5806f0942 0x3dc037803f0436))))) (q (q (q (q (w 0x8e081802b004a 0x6a41d68201123d 0x1c63ec87c706de 0x173400188fb0fbd) (w 0x27143ed80710baa 0x25d474f84990496 0x8c3ea84f500a2 0x86c3e88f5d0666)) (q (w 0x3f401f87d90f9a 0x40c015801b003a 0x3dc012847d002a 0x34c0de401d80de) (w 0x32e46478a39078e 0x25b4249854b0706 0x145c2288c9f1c16 0x5c4d580151bda))) (q (q (w 0x8e00d802b003a 0x961a286310439 0x8c309849917cd 0x7400b810308a2) (w 0x96012801b0056 0x367a01fc5d517c5 0x5c22886131bda 0x5400d802b003a)) (q (w 0x1a8c816874e80a3 0x7c43e687f10676 0x543318431050e 0x186401184990a2e) (w 0x7400b84510c26 0x18c402888310036 0x2352012c0250056 0xc3f1888507ea)))) (q (q (q (w 0x36bc2188c5b161e 0x152c028885f0cc6 0x114464f894b0c26 0x5c00a81030a2e) (w 0x1be00d802b003a 0xd244284025804a 0x240c3aa86e100a2 0x252c03781030c72)) (q (w 0x136c27a84e30932 0x9408e8517002a 0x114430986190046 0x6c015801d002e) (w 0x8c17f902c8047 0x474228894b0c26 0x5400e8017004a 0x37a200ac01b0056))) (q (q (w 0x8e27a849b1a86 0x251a012c1a50a81 0xb72015c139033e 0x18c465e875b1bf6) (w 0x1f92028cda1060e 0x15646d0406fa086 0xc8c192805080e3 0x18c065c1eb0183)) (q (w 0x285a067cda1060e 0x2d9416f85350176 0x386c0208a07041e 0x33c19283230182) (w 0x18c465e807100c6 0x2ee1948da1060e 0x229c6d08c8d1b05 0xca405d80030542)))))) (q (q (q (q (q (w 0x1844f38c18819f 0x34e05d815d07d2 0x2ec06780611b5d 0x18606980cb01a6) (w 0x1dc3f2819b0f05 0x3e6c61240bb8102 0x3b9c2e58fa5121a 0x5741f482df0ece)) (q (w 0xa440288da1060e 0x18414280610516 0x18c465e828b0082 0x1846d083070652) (w 0x285c06d85f88083 0x361c50688290a7a 0x289c03880610652 0xb7c16e802f0082))) (q (q (w 0x1066d08307152a 0x184020859f0181 0x175475040419b42 0x18630f856c80a3) (w 0x1c66be8fe70f2d 0x30622a82ab0c2d 0xb4416782b10e09 0x2e2411e87a88197)) (q (w 0x86c3f140cf9382 0x216c17888d481a7 0x34243d540db9086 0x216a07ac8310f1e) (w 0x215c42f878f1d92 0x1f3207bc851109a 0x8f45c440f581ea 0x3f6149879681f3)))) (q (q (q (w 0x40e2fb82130be1 0x1dd207ec0fd1071 0x9ea090ce532132 0xbc451f415d8502) (w 0x64e753825c82cf 0x28820d9c5d50005 0x24ec17881b592ee 0x178420786a8837f)) (q (w 0x334c27041c18bca 0x194c43041c789ba 0x77e226801a83bb 0x14842018dd514e5) (w 0x24520f5c0a10baa 0x194c6af88610166 0x7ac42c85d5137a 0x4e40508cc70fe2))) (q (q (w 0x6b4329856683e3 0x2164059843112ca 0x26f40f78dd51abe 0x4e42ea852110aa) (w 0x26f406a801483ff 0x3560ff8d230fe2 0x109c2388b8703b9 0x132c42c81f112ea)) (q (w 0x26f40188aa7080e 0x7ac2ea852110aa 0x3540508cc70fe2 0x3541e48cb481ab) (w 0x2842ea88550272 0x7ae09c816481ab 0x356050852101aa 0x7c616889810909))))) (q (q (q (q (w 0x1f6a0ffc0f10f35 0xa100c83f01f6 0x41a429341e583ca 0x7fc41f42058a52) (w 0x21320ffc5ad0902 0x2f2103c85b081e 0x352410040bd8502 0x38bc240847f19ee)) (q (w 0x1034272420188fe 0x1222107c5290a5a 0x4bc6da42118652 0x86e151801a8427) (w 0x10a46ae843905a9 0x38e07182ad1516 0x233a10ece050f69 0x8a642c88411462))) (q (q (w 0x359a118cd5d0ec1 0x2bc3f48583006e 0x27d4348895f19e2 0x1dda01bc2750826) (w 0x25a211ec28f1596 0x1874570424d8b32 0x9b614c801484c7 0x902137c2631261)) (q (w 0x104c56d424186ee 0x9f618f801484f7 0x259c20280590539 0x196c29542819236) (w 0x1b7c4fa89590bc6 0x52141c34d0dba 0x1792142c01b0546 0xa2e1d283a71252)))) (q (q (q (w 0x98c3a482c11261 0x145c58742a1934e 0x1e5c0c5878e8547 0x60c3db42a98f0a) (w 0x9242da8efa855f 0x1bfc37c868514f2 0x25140f642b383b6 0x34ec1de82b58ca6)) (q (w 0xace1ba82b307e6 0x6244708f610a55 0x20c3f842c1847e 0x216c160876d0112) (w 0x2c3c10384e30f5e 0x146c15a81ed1992 0xaac1de83e900da 0x194c430801b002a))) (q (q (w 0x12644d3885e856b 0xb9438a8529009a 0xb066278d050d42 0xf2a161cb290029) (w 0xf642e3866b0b9a 0x182c7f586671a5a 0x21643298861002a 0xb1c02c8932858f)) (q (w 0x344481342c38586 0x3a446278b730d46 0x14643e6833301f6 0x1b416181ed1bd2) (w 0x216432988610532 0x213c00a82a71062 0xb0e02c805514ea 0xb1e3e68e910581))))))) (q (q (q (q (q (q (w 0x34e415982b510ad 0x1db420e89b500da 0xb1c68e80830006 0x138c4a284f50a02) (w 0x2184418884f0586 0xa64153860d14ea 0x1b442c80150ca6 0x110402a80590016)) (q (w 0xace28b8dc280ab 0x3c52150c0f90541 0xad630e89a71522 0xa146fd8d57126d) (w 0x3c6412d80150036 0x39c440b42c393da 0x217a163c12b0a36 0x4b400d42d38542))) (q (q (w 0xb761f4851905ab 0x19ba133c2672189 0x114400d42df8052 0xbb62e68c5c85cf) (w 0x17345d18a290205 0x2c540014103839a 0x6c153801485eb 0x1404c8c6e85f7)) (q (w 0x11c41e280ea85ff 0x14744f8848f17d6 0xc4665b86f0860f 0x3a5a195ce5716ad) (w 0x24ba0f9ccc503e6 0x126467b43398672 0x136c39c8c508677 0x5821a3c4510a2e)))) (q (q (q (w 0x318a093c1270106 0x19320b0c301044e 0x3fba1b4c59f151a 0xdce28b83670966) (w 0x49a1bbd03b0729 0x1842474127832a 0x18628b8b1906de 0x6560cc851502c9)) (q (w 0x22921bcc51f1959 0xdee41c87971222 0x1eaa071c1a301c5 0x5a21bec2f70532) (w 0x26b420b438d8a36 0x2bd4548439384d6 0x19c434343958a82 0xdd425084828733))) (q (q (w 0xef42718b948737 0x135a1cec4e109b6 0x1a841de87151e8a 0xe7408e81550df6) (w 0xe7e17b82ce873b 0x15da1d0c4a71269 0x14b211cc2390b26 0x1c2438a84831412)) (q (w 0x273a1d3c6a30d42 0x13d46f443ad89ea 0xeee251890e8767 0x1f343c788511cea) (w 0x8c2288c8e877f 0xc6c25a84b70a22 0x3e7c3d28799002a 0x273c22583768047))))) (q (q (q (q (w 0xf162888a5d0a7e 0x144421383890501 0x14441d642818b96 0xe267d787990046) (w 0x140c52e836b01c9 0x3960118faf0712 0x14444dd804b0f11 0x1e344d9878d020e)) (q (w 0x10c21c4c5110046 0xc84649845109ea 0x4d411381951502 0x6a1d6c005012a) (w 0x34fc3c481e183c2 0xb241d680230a22 0x7821c4c1390712 0x41043c441e18046))) (q (q (w 0x144409c816903c2 0x3dd20f0ccaf0046 0x2a6c16843ad8cfe 0xf3e53a84d2879b) (w 0x58c02c8057020e 0x4d4005851102ca 0x1bfc57443df83c2 0x1e4c20983cf01d2)) (q (w 0x1640ad809700ae 0x2c3c7826900da 0xf3a02bc16b026a 0x61c1f740e98016) (w 0xf243c9841300ee 0x1e3c13480e9077a 0x3a63c280e50f3e 0x3a402dc05b0035)))) (q (q (q (w 0xf7c0cc80571946 0x1409a8ac70ec2 0x8c1c4878b03c2 0x274a02bc0e50f3e) (w 0x2a5a074c2a1049a 0x13d47d741359cce 0x37b42258e82830f 0x1e641f48975025a)) (q (w 0x14440c3853f00ae 0xbac118412d8046 0x124c74180e71bda 0x1e3c072879f0f32) (w 0x144429f80570f0e 0xa84816812d0f26 0x6a2072c023030e 0x112c096cd5d0666))) (q (q (w 0x150402b879901ca 0x8c0c385110a7e 0xa9c6f6812c81cb 0x14fc02b879901ca) (w 0x14440c380230a82 0x3142011cfaf0036 0xca43d240578a9a 0x3963ce80230ca6)) (q (w 0x4b603a8bf12131 0x61e3cb851b0f91 0x3a945ff83790f11 0x49e643812683c3) (w 0x4967de812520e1 0xd14154812b0575 0x8c618b87970f92 0xb1c1188f590f11)))))) (q (q (q (q (q (w 0x58c18b8125024e 0x1e5c3e4812b02d6 0x7841a282a9030e 0xc5c3e482a9030e) (w 0x4963cb816b068a 0x1e3a093cc9f0035 0x1e220c3c125064e 0xd0465b8bff138e)) (q (w 0x5ac28b81871afa 0x1d441a41878f2e 0x34c445241e18ed6 0x16141bd42318f02) (w 0x229466b889d1142 0x1e7c0788842849b 0x3ec03988de8553 0xaee41c8cd70eea))) (q (q (w 0x7647378203048d 0x1a9435f86a30cfe 0x321c01480a483b3 0x2960208a5b1d16) (w 0x80e74c80ed01c9 0x235c464826b1cb9 0x13d476342c780e6 0x17342138402862f)) (q (w 0xe2630b801a86f7 0x2d821e7c4410a8e 0xa5464043df8532 0xf8e03a8fd2852b) (w 0x4321f3c1370d65 0x13ba086c2770646 0x44464e80d70c2e 0x2b1c14780891bee)))) (q (q (q (w 0x4e4052816302ca 0x43419280410a2a 0x22ec5fa40898646 0x3b4c01785d5013e) (w 0x3fcc3e040a584fa 0x9de328900e821b 0x9f61f482d505fd 0x2dc435183ad0029)) (q (w 0x4bc3f1810d01f6 0xb74423811d0272 0x3b4c052889703ae 0x29613b827d0e26) (w 0x1f8a13bcfcf2059 0x9f603680a102ae 0x1b644bb8277059d 0x97412f81d70696))) (q (q (w 0x3f3c42f85d504b2 0x75c1e64277908e 0x253c33f825f04ae 0x1c4c3f186a30276) (w 0x264050809f04fa 0x1754423827700da 0x26616e8fcf10be 0x4ec13bca850035)) (q (w 0x2c54779809f0e26 0x26407d889684fb 0x1f8c5ae810d1626 0x211c4de8235065e) (w 0xa9464e80dd1bc2 0x2c09d832118c6 0x26613e85d5000e 0x291c028809f0389))))) (q (q (q (q (w 0x17546318de1046a 0x292028c09904fa 0x14604c80510a32 0x26607d8a75112d) (w 0x1e0442f88d5170a 0x21402c8d0f02ba 0x144442825d04ae 0xc043f18321150a)) (q (w 0x2af442388bb18c6 0x2644ca9098814b 0xa64442817b0133 0x318c18087e30642) (w 0x1640eb88471176 0x82c4f6878104b2 0x29455e800503fa 0x5bc04c40dd80a2))) (q (q (w 0x37442f83270f82 0x9644f680590f02 0x2940eb81fd0416 0x221445d83010fc6) (w 0x2af44238c6300a2 0x26600283210532 0x296628881d1119 0x1e8a06ec54d0cd2)) (q (w 0x217c452840f1586 0xdd408b832905b6 0x231c44280dd112e 0x211c631832100a2) (w 0x23544678669157a 0x512028c0990b9e 0x40b451e40998652 0x1e8c076809910be)))) (q (q (q (w 0xa6455e88470fc6 0x2ac7e740998642 0x28fa055c8bb1a1a 0x19a40b480e7205a) (w 0x211c42f809b1492 0x9543348a6881bb 0x43604d8235148e 0x292406e866916a9)) (q (w 0x26c055810d1bc2 0xa6402889370132 0x6c55e832118c6 0x26618c801480a3) (w 0x54055c9370035 0x84a06ec00b000e 0x9fc68c410d834a 0xc3b68f190586))) (q (q (w 0xb040368d0900ea 0x218414c82a71062 0x1f343298285002a 0x45e426885910aa) (w 0x53c7068f051e85 0x904706407f80fe 0x1284169411f823e 0x25543d4413b8932)) (q (w 0x102481383311e4a 0x14b44c5885b0eda 0x1c5408f8dbb0ea2 0x1fbc35186a10e12) (w 0x213442788551096 0x1fc627411f8a32 0x1c0409d811f16e2 0x3ec7828f43134a)))))))) (q (q (q (q (q (q (q (w 0xa1400a82a71062 0x138c22d84e709d6 0x17f428c884d022e 0x1ebc3e686692096) (w 0x213c429884b0fde 0x1fe28788510a2e 0x2cf208bc3311ac9 0x261415080cf0b36)) (q (w 0x145c334861d016a 0x19a47dd8b3c823f 0x1c345f98fae8277 0x19241728ba10da2) (w 0x183c220844d0276 0x35942878df50532 0x1cf428b80170a36 0xa9c1428519023e))) (q (q (w 0xefc426413b802a 0x3ebc0bc8ac1057a 0x19a40018a350c7e 0x3ec6fa82990c62) (w 0x53e00a873d1aca 0x146c192832f00fd 0x28740368a4682df 0x359414c8faf02de)) (q (w 0x8e47b3814f0e7a 0x19a45c0855d0f52 0x1464142811f0276 0x145c00b851b0a1e) (w 0x291a08fc015054e 0x18f459e414f8cd2 0x19a428c813b023e 0x544627411f8a2e)))) (q (q (q (w 0x143c0a7832500da 0x1b9209dc51b1aca 0x21e43f9888709d2 0x2b7c29680490746) (w 0x46408d8af120ea 0x3ebc00981790f56 0x37dc09d800303ee 0x120c1b8857f041a)) (q (w 0x1a0c38689591faa 0x3ec5d086d10d32 0x19a46b28df50e7a 0x5c00a8299050a) (w 0xb9428c850f0a36 0x15fc1b885b28027 0xc3c73a820d01ea 0x5c33480031d32))) (q (q (w 0x126428c850f0a36 0x2aca07ac64705ca 0x5240f38f0d1e12 0x191c009832901ea) (w 0xa6414285170cd2 0x47c3048557054e 0x4e24c8519002a 0x1a9412f89f50381)) (q (w 0x19a4111813b04ae 0x3d9c2878df50a32 0x5e448782be81eb 0x3ec07a80031f5e) (w 0x5246fa873d1ece 0x166c2c98df7022e 0x126400985830ade 0x145c1538017050a))))) (q (q (q (q (w 0x143c28d8015023e 0x50409140138a32 0x14a4024846901eb 0x1eac08c815319ee) (w 0x1c344ac81790946 0x1b447d786990d06 0x37d439e80fb1742 0xb946fb81170292)) (q (w 0x143c009864915c2 0xa6414285fd0a36 0x182428b82a7002e 0x258a009c015023e) (w 0x1c3c370834905ca 0x126403f904b0402 0x261415080cf0666 0x18740f480b50882))) (q (q (w 0x145c15380170652 0x1fe28c850f0a36 0x372405ac6531181 0xa08bc2bf06ea) (w 0x103c7b38f1d017a 0x1c3c4938b050812 0x5e47d740bd8906 0x3eba091cdf5023f)) (q (w 0x48c05e813b8946 0x1cf407d850f1bea 0x45c15f851b1aca 0x152c28c828500fe) (w 0x5415380170026 0x4ec6fa40bd8a2e 0x145c15380170a1e 0x152c00a828500fe)))) (q (q (q (w 0x291c3d441238026 0x3c742ad806d0006 0x103c4938f67189e 0x120c582870f0812) (w 0x143c6fa86690246 0x146c6b2873d01f6 0xa1403f8117057e 0x5c009854b0a32)) (q (w 0x2f428b8015054e 0x1fc6b28df5023e 0x4c2a5851b0a1e 0x1e3a009c015050a) (w 0x1264240407f824a 0x9fc13c8ddc817b 0x41643b2411f8cd2 0x6340bd87868247))) (q (q (w 0x194c3c141238246 0x5066b487e28277 0x6a0a7c6210035 0x184c00d41518c1e) (w 0x5ee306801a82df 0x11620c6c61d0035 0x115c00d41c18bfa 0x7f6305801a83ef)) (q (w 0x6a106c2a70035 0xaac00d42358c3e 0x906353801a8473 0x6a12bca750035) (w 0x2e2c00d425995ba 0xa3e5c4801a84fb 0x6a0fac1f50035 0x2d6400d42a597a2)))))) (q (q (q (q (q (w 0xaae618801a854f 0x6a15eca0f0035 0x30bc00d42c192da 0xb6e535801a85a7) (w 0x6a197cc670035 0x185400d43a38ed2 0xefe650801a875b 0x2a021e6cc7f0035)) (q (w 0x301c00d43eb8bfa 0xfde4e0801a87eb 0x6a1fccd330035 0x382c00d43fd9b7e) (w 0x1036628801a8807 0x6a20acad50035 0x394400d44179c9a 0x1076733801a8837))) (q (q (w 0x6a210ce630035 0x38f400d422d845a 0x1096732801a8847 0x6a214c9a70035) (w 0xa5c00d442d9d3e 0x10be4b1801a852f 0x6a219ce350035 0x1d2c00d429b8536)) (q (w 0x10e6814801a886f 0x6a0eac1d50035 0x330c00d443b9972 0x1116837801a8887) (w 0x6a223d0830035 0x7a400d444b957a 0x11364e9801a83d3 0x6a227cb4f0035)))) (q (q (q (w 0xc1400d44518d86 0xc2e185801a860b 0x6a051c0a30035 0xd3c00d44538c4e) (w 0x11562fe801a869f 0x6a22bc9ab0035 0x17f40e34459904e 0x3e607c801a838f)) (q (w 0x6a137c26f0035 0x98c00d40cf819e 0x306060801a84c7 0x6a081c1030035) (w 0x18400d42b5856a 0x15602a801a80c3 0x6a150c2a10035 0xcac00d445b95b2))) (q (q (w 0xdce1b9801a8657 0x6a1a3c3470035 0xf1400d42b38566 0x4d609a801a878b) (w 0x6a074c0e90035 0x29400d405780ae 0x4e009801a814b 0x6e28f81391a7d)) (q (w 0x36bc2a580a507f9 0xca4020851f0646 0x1acc4e38fbe814b 0x150409a854488cb) (w 0x147c0cf84b70e92 0x6c28f846488cf 0x143421844658652 0x95c17381bb078e))))) (q (q (q (q (w 0x152c060801b0c5a 0x147c6d7819706e6 0xca4052846708ca 0x27fa052c139007e) (w 0x374653819785ce 0x119609c801b0a3e 0x584649866300ad 0xb9c21889eb028e)) (q (w 0x1acc04a80a50036 0xc845d483eb0a3e 0x6e09c8465044e 0x2c7202bcbff1f91) (w 0x352c3c640a5881e 0xfae5df883082c3 0x11960738a5b1d31 0x342233c19f2059))) (q (q (w 0x1a2068c36f07c2 0x12c423c8c870162 0x6540b180d106d6 0x4ac27b82530a86) (w 0x2122034c1990a2a 0x107c3b540b18652 0x1c8416b8267106a 0xca44cf852d1062)) (q (w 0x26743d6841d02e6 0x102441e84f90a02 0x210c39e84e30a46 0x4742108e9881a3) (w 0x3c740aa819581ce 0x249c3e5883d0102 0x1024271852b0e42 0x20d421580d084a7)))) (q (q (q (w 0x55a068c7cb04a6 0x1dac5728e89032a 0x1f2c11f883d01a2 0x138c2958721124e) (w 0xc9c3d640d18812 0x3440bf81731062 0xed422640d18f96 0x239c068873d133a)) (q (w 0x13d439e40d1907a 0x34606881739072 0x65678f84a31615 0x75417383d515f1) (w 0x61428087ac84a7 0x99c27a883884cf 0x7d414f42678f1a 0x6143e588391d46))) (q (q (w 0x99c41e87ad02da 0x1a428541f58f1a 0x20c40c888390a1e 0x7d43c6883d067a) (w 0x5dc19e883084cf 0x1e340fa82670f96 0xcf452f883083eb 0x1e32133c1f50ed6)) (q (w 0x1dac13387ad0302 0x5b43c641f583ea 0x2d8c41c416d8f96 0xa7c236843084cf) (w 0x5ac41e85150a82 0x1eb43c681851072 0x1eb40b687ad02c2 0x99e13387ac85af))))))) (q (q (q (q (q (q (w 0xcf613384f305ad 0xb5c41e8b491d99 0x5ac19e82670a2a 0x13c421a823c87c3) (w 0xf8418a8313152e 0x5ac41e8353155a 0xc4e19e826705ae 0x2440b581f50111)) (q (w 0x8dc1dc84b5016e 0x2a5c65b8225086a 0x99c16b816b107a 0x1eb40b08313067a) (w 0x1eb41f587ad02da 0x24603487ca8113 0x20f43c6883102ee 0x22441e810d0112))) (q (q (w 0x5ac27b854082c3 0x5860b0850f0112 0x20e40c883271061 0x226044878d02c2) (w 0xd220b0c12b1b69 0x14120b6c831205a 0x20f428790cf0346 0x7d60d1850f2186)) (q (w 0x40b4109819903f5 0x35ec08684411062 0x20f400b8e0509ee 0x3fb4760410d8112) (w 0x13dc6bd8e110892 0x436289810d107a 0x7ee27b82e71af5 0x2fec1b284411ae9)))) (q (q (q (w 0x10e40fd80170986 0x1f2c27b88470f1a 0x1dac41e850f00d2 0x2420fdc10d03ea) (w 0x1dac41e81fb00ea 0x246086883503ea 0x20f40b0c19902c1 0x8de66e8c0a83f7)) (q (w 0x9d417285831825 0x11c442186490c8a 0x20f45da82811d82 0x2dac20485110112) (w 0x1a8437b812c84cf 0x417440d8236825b 0x23da11bc513034a 0x3a64755883105ca))) (q (q (w 0x82c262814f0616 0xd3c2bf8d3504be 0x20fc6e285cb054e 0x22441e837106ea) (w 0x53e00b85d90f96 0x13dc4e782a70789 0x3212105c511096e 0xa0661e83690b3a)) (q (w 0x1b62153c83d0425 0x10244fd82d7825a 0xf146d7853f102a 0xc2e044883d0a22) (w 0xc2c74c868d2131 0x244816883509ee 0x1f2c0448847021a 0x20c40fa876b03f6))))) (q (q (q (q (w 0xc2e153878d034a 0xef427b850f1c21 0x4264352895f07e6 0x784105814f1d32) (w 0x1f2c044883d106a 0xc2c0fa876b03f6 0x14e4227873c829f 0x173414084bd0976)) (q (w 0xc2c0a78513084e 0x53e15381a5107a 0x12dc133829b1d81 0x3c2a105c513107a) (w 0x205427b820b1d32 0x7ec3e5810d1c0e 0x69441881f50ed6 0x428a086c14f054e))) (q (q (w 0xef417383ef1d32 0x82e2878e111af6 0x22404882d720cd 0x20c413a81fb0f96) (w 0x20d420982a7034a 0x1dac0a78843021a 0x1b1a048c51103ea 0x1b6439d834d153e)) (q (w 0x144404884b7025a 0x9d40fd87cb0112 0x104c15381a51062 0x53c421810d106a) (w 0x82a048c1f50ed6 0x104c3e581e10112 0x53c421810d106a 0x4b60fd81f50ed6)))) (q (q (q (w 0x30d429c853b006d 0x3a6484c812d0d4a 0x43441a81e10122 0x694418814f1086) (w 0x20f40fa876b054e 0xde0fd87cb0112 0x3e2048c517091d 0x35f43ea40f989ea)) (q (w 0x2ffc3f8407180e2 0x43628f83791d4a 0xaba096c0ff1935 0x3734428414f8322) (w 0x1fea0a7c07f029e 0x147c5ff8cb7138e 0xcfc0c48f70834b 0x103458c87388313))) (q (q (w 0x136c577854b107a 0x2e20fac51705ce 0x1044421876b1e4a 0x14aa0fdc83d081e) (w 0x5cc04481fb1636 0xec441a805900a6 0xb041d187ed06e2 0xef420e81f50806)) (q (w 0x95c577836f09c6 0xb9c28b825909b6 0x152c0938239077e 0xc6c5774053907a) (w 0x49c17385171516 0x1a8c63d884282e7 0x19ac57c81530b9a 0x131c212857d107e)))))) (q (q (q (q (q (w 0x2240f488470e0e 0xcbc24c80e70c32 0x47420682c102e6 0xfd401784310f96) (w 0x125c41e84db027a 0x33fa0fac2e70a2e 0x1f2c0fa884916a6 0x136c21887ad023a)) (q (w 0x125c07380891af6 0x20e424c82e70a2e 0x7d641e82c102e6 0x2bbc58c843b00a5) (w 0x14e41e82e70a2e 0x2dc05c8db30355 0x125c4f1802703c2 0x54c0aa80e700da))) (q (q (w 0x4e435087cb0112 0x100c24c85290e2a 0x14341fa83dd07ca 0x14c08e812f027a) (w 0xb9c28b808904fa 0xaf42718523077e 0x1c846228a7e816f 0x20e405b852909fa)) (q (w 0x1f2c201849902e6 0x22409e813907ea 0x138c41e82e70a2e 0xaf40298346816f) (w 0x14c08e80b680a7 0xf6c0fd8b1c80a7 0x24741b788351072 0x9c24c832f02e6)))) (q (q (q (w 0xacc20183850716 0xef409e837107ea 0x14c0ea84db03ea 0x20f40448127077e) (w 0xe1a013c2e70a2e 0x2edc424884309da 0x22429184c7051e 0xca40b640538f96)) (q (w 0x1a8436c86531092 0x20e425b808902a6 0xe3c24b80e700a6 0xf5441a88410a96) (w 0xd941b58c230786 0x136c08e81d5004e 0x145c6bd87ad0806 0x14e17384310f96))) (q (q (w 0x47457c8c6113f1 0x224073854b09b6 0x145c24c82b3004e 0x20e417384310f96) (w 0x100c41e80531516 0x2dc4f18af8816f 0x14e28b82e700a6 0x174029842d0fd9)) (q (w 0xb9c28b81d509b6 0xadc18e8c3880a7 0x4f409c81bd0f96 0x315c12b811d05b6) (w 0x138c01382e70a2e 0x14c6de8839081e 0x1760448835107a 0x36bc4188e731029))))) (q (q (q (q (w 0x4fc286854b0652 0x1c843708475004e 0x20d46de88391b76 0x1741b280890932) (w 0x17641e851700a6 0x1743d685010e79 0x5b202ec84300a6 0x2c645cb876b1852)) (q (w 0xef426783d70836 0x14a439086e111ce 0x22441e8dbd1072 0x20d402984e30932) (w 0x9c6a3875f0f96 0x31c440a40b780ba 0xacc53e876b1b72 0x4740de817d02aa))) (q (q (w 0x2dc12b82db1736 0x1746a3875f0f96 0x9c1738517106a 0x20e42948721124e) (w 0x1264044883d1b7a 0x1dca02ec05309c6 0x10840de80e701fe 0x249c01384cf0792)) (q (w 0x36f441c85290e42 0x138c24c8089107a 0xacc036805d00a6 0x6f409987ca816f) (w 0x95c08e8b1702aa 0x9c403682b3016e 0x249c47380270a2e 0x36f441c85290e42)))) (q (q (q (w 0x138c24c8089107a 0x1746a6805d00a6 0x267439e405d804e 0xb04013854b0706) (w 0x9e029883d00ba 0x1fea029c51f17fd 0x17604a809b1a7a 0x22ba044cc871375)) (q (w 0x73404ac8130ca6 0x2de7ed81d303a2 0x3fe28784f71af5 0x1e62099c51b1361) (w 0x62c20687f91e26 0x1054199883d0f72 0x74405b889b1a32 0x115c14c81d3039a))) (q (q (w 0x73404a855d0aae 0x35b205bc1d103a6 0x106456d413f89c6 0x25419480b682db) (w 0x2560e981d1039a 0xa404b8c9d1f55 0x263c31d40b781ae 0x21c20f83fe82fb)) (q (w 0x736803853e8357 0x101c57b81df06dd 0xa42e8851905be 0x2540d541d1812a) (w 0x1f747bc877a8357 0x7d6039813a83a7 0x1cf432982c70f05 0x82e11d80b883f7))))))))) (q (q (q (q (q (q (q (q (w 0x10643bd84190275 0x76c1358b008277 0x232c420877b1182 0xb9c16e80a88477) (w 0x1dbc83680ca84cf 0xc572807300fa 0xb7a022c04505fe 0x32e04a85cd1452)) (q (w 0x147422489750399 0x77c4ba4271812a 0x56c1384275812a 0x1484243848d0a8a) (w 0x217a0adc27504ce 0x194c3c788310076 0x1b84471822920ce 0x2aec3878e8b02d6))) (q (q (w 0x132c26a829f0382 0x126423689c90902 0xffc00185cd039a 0x2740188dd505be) (w 0x39c0ad8017159a 0x99c29080d70882 0x56e16e809504ea 0x120438786e106d9)) (q (w 0x11040738d89114a 0x3a0e0c83910a2 0x14841f480cb08da 0xf645c3400f84ce) (w 0x634114c667039b 0x132c0ad88a7001e 0x195c0ad8df484e3 0x11f408881c104e2)))) (q (q (q (w 0x7060ad82dd01ae 0x70400b83c90259 0x4b616e815b04ce 0x12040e0c4091341) (w 0x44448b827185be 0x35c22080e7002e 0xb740ad82670a42 0x2fcc0078fae84eb)) (q (w 0x110400b811104ea 0x3e2e682dd01ae 0x3c243848d0581 0xa6416686d10e1a) (w 0x3e09680e7002a 0x35c08283c90fd9 0x9c2140c2dd04ce 0xa0400b81110946))) (q (q (w 0x1104073800f0f1a 0xb74133852101ae 0x32a007c5cd025a 0x148406b811103be) (w 0x1fb2138c2dd04ce 0x123432483071966 0x40b41388105090e 0x99c06b800f05ca)) (q (w 0xf2486e400f85ba 0xb7a138c00f04ce 0x4442518bf30382 0x1e3c4188271002e) (w 0x148406b8441001e 0x173409682dd04ce 0x1ba467d8002801f 0xa746578ca70fda))))) (q (q (q (q (w 0x35c07386ed21ba 0x121c133810505ba 0x7420e0c00f0792 0xb740888031005e) (w 0x1e920e8c1c101ae 0x2124464886119f2 0x2164177828284e3 0x3d9432988410f3a)) (q (w 0xa8420f88e304e2 0xa0604a840903be 0x972141c09517c1 0xa0c14080030132) (w 0x1484073840504ea 0x27401784cb025a 0x35c088803104ce 0xb740e0800f03a2))) (q (q (w 0xa647408858805f 0x3d9c39e86531f5e 0x20ac138412d802a 0x9d6150825d825a) (w 0x11443238b270e79 0x54369829903fa 0x12fc24083b70e1e 0x110413a849908da)) (q (w 0x2e1c39e4275802e 0x1b4c14c81fd059a 0x245c240870f002a 0x17540018275205a) (w 0x148422080e7005e 0x132c00b815b04ce 0xb740e0800f03a2 0x9b4166400f8786)))) (q (q (q (w 0x128c4d08bf2805f 0x3d9c39e8faf0276 0x32c00b83291bea 0x13540b2819b03be) (w 0x35c2208111013a 0x3c16e815b0a42 0x932007c2e704ce 0xed4322891708c2)) (q (w 0xc41ff8b4311ce 0xb9c22281fd002e 0x13740ad80e7100e 0xc2e682670a42) (w 0x3c65a85d10baa 0x2b32007c09505ba 0xb9c007800505ba 0x99a007c267016e))) (q (q (w 0x2da007c00f0272 0x14840f5826702be 0x3e007816b04ce 0x354a05bc09501c5) (w 0xdba06bc0951632 0x2544b440e3812a 0x56e04a89468277 0x25d20afc0951339)) (q (w 0x254545419b812a 0x74604a8ab08383 0x320f5c0951521 0x254004400d812a) (w 0x99e04a8bac8013 0x2ee213ac0951631 0x25439b4281812a 0xa6e04a82d28507)))))) (q (q (q (q (q (w 0x13ea14ec09511cd 0x2545a142a7812a 0xb0604a8cb4855f 0x343a163c0950f51) (w 0x25468642d3812a 0xb6e04a8c8885af 0x259216fc0951ab9 0x2545144307812a)) (q (w 0xc4e04a8c568617 0x108218ac0951a25 0x254720432f812a 0x3ae04a80ea867b) (w 0x3fb219fc095086d 0x2547924347812a 0xd4e04a843a869f 0x37721b4c095152d))) (q (q (w 0x25414f436b812a 0xc0604a8300853f 0xc12156c0950559 0x2546da4305812a) (w 0x3ce04a80f286db 0xaa1b7c095083d 0x2540e5402b812a 0x9be04a826e8397)) (q (w 0x84a067c095019d 0x2540ae4213812a 0xad604a82b482bb 0xe52030c09500c1) (w 0x2541614383812a 0x3a604a80e88587 0x4d208fc095023d 0x2540344135812a)))) (q (q (q (w 0x58604a816080d3 0x5ca11bc095046d 0x2546de4173812a 0xe16078839e812b) (w 0x1fea1c3c3291be9 0x23cc5d0439581ba 0x5540a18064873f 0x1963498683015a)) (q (w 0x1a3c03286c10e69 0x154c2df85bd0dde 0x9ac14584630bc6 0x31c1cc80188287) (w 0x55405781af0042 0x1a545a0824702ae 0x50c3a18685124e 0x861358ad30a56))) (q (q (w 0x2e0a063c5b10bc5 0x1c8438d868513ea 0x2b2010c26b0042 0x23ac02386c10d26) (w 0x11e13582211282 0x45403286890071 0x178c2f2822f0412 0x2bc0ab8ad30a56)) (q (w 0x1a0c4ac873b015a 0x9ac36088ff0d26 0x6434480648073 0x55c569852b022a) (w 0x31a00cc68312b2 0x6405740658e82 0x23ac10f80650d26 0x41ae8039048e))))) (q (q (q (q (w 0x11c135802106be 0xc6c00a400180da 0x20cc14987908033 0xca44258015041a) (w 0xe632988728043 0x3ec7ea40218042 0xca401c404790ca 0x2ed40078cd08073)) (q (w 0xb41d58e3880cb 0x79c4ec895504b6 0x21cc0ae8331062a 0x172c3298015050a) (w 0x20457d402d9b5e 0x1f3c8168e991cea 0x145c009850f0a36 0xc00a8299161e))) (q (q (w 0xe41648863005a 0x9d4032402d98b6 0xb6016886a8073 0x10242c180cd0edd) (w 0xfcc1f6856300ea 0x3f54385895f0e56 0xd6c1ab835501f6 0x196016886910ca)) (q (w 0x1e4417782951095 0x39b403b87cf0ede 0x1bf4172835707e6 0x20640ed85690e5a) (w 0xb4434835506b6 0x1943af87ce80eb 0x22032c5cf0dc6 0x574198809f1d0e)))) (q (q (q (w 0x5414288730156 0xbfc2e7886b0ca6 0xb403288630592 0x21c4178884a8013) (w 0x16842fc84170522 0xeb42e1830b01c6 0x218c2e685190206 0xb2c16382e500ea)) (q (w 0xa1443982990662 0x1cbc3698653002a 0x2440c81db0ad2 0xb4434886b0a96) (w 0x21c2004c35b06aa 0x3174431402d96f2 0xd2c36c86f711ca 0x1ec457188670316))) (q (q (w 0x21b41ab83550666 0x2443682690012 0x19632988731096 0x1d61ad83551459) (w 0x19640c806510d5 0x2de439786e10de9 0x24436835b06aa 0x2ae4165407785e2)) (q (w 0x21cc14c85e1031a 0x24ac32980150b62 0x21c434286d30e76 0x1d403b872f0e4e) (w 0x24436826903b6 0x3a043c8407590d6 0x5a40b280e702d6 0x1de004886d00da))))))) (q (q (q (q (q (q (w 0x1dbc433819d0495 0x178c13d8b670812 0x1a1439d82450b62 0x1dc1f986ff0dee) (w 0x9a41ab83550272 0x194c439800910da 0x1f3c040802080ef 0x9a400a829900ee)) (q (w 0x218c435800910da 0x19a403a88690ba2 0x8603288191096 0x21ca032c65310d5) (w 0x8601080650652 0x21941aa83a10f21 0x1d601f802080cb 0x21cc39581e90059))) (q (q (w 0x152c1ac86530e16 0x26f4073800f10d6 0x21b4434835b06aa 0x8403a88650012) (w 0x2de44ed8064805b 0x4e4016407790e2 0x4c4df8020805b 0x1c2c3958b7910e2)) (q (w 0x1d401687cf008e 0x21b4434835b06aa 0xb9c741402d8012 0xb242a5801502e6) (w 0x11e28880210036 0x194c206818d10e5 0x2de4438886b0a96 0x219c47286f914f2)))) (q (q (q (w 0xd6c1ab8355008e 0x218c004886d10d2 0x62c5c94047805a 0x219c3d888e5081e) (w 0xd5427184f50a02 0x4c228407586ae 0x1d403b80ad802a 0x194c43983291096)) (q (w 0x21b41ad835510d6 0xb443188690012 0x306c472402d808e 0x412c43382f10692) (w 0xc041948ae31096 0xd5c1aa80ab0666 0x11e010800910da 0x219c032899911c9))) (q (q (w 0xd544ff8ae30a2e 0x218c004886d06ae 0x140f9817b0636 0x218c2e98871008e) (w 0x26004802118b6 0x24023c0130cd5 0x54142865310e6 0x8401685d310d6)) (q (w 0x2417d88328013 0x229c19488508013 0xb62868af88043 0x3562032c511016d) (w 0x4e44fb407584f2 0x1db40ba87cc80ef 0xa057c1230f1e 0x17c20b40b784fe))))) (q (q (q (q (w 0x2bd40e0405f885e 0xbe33f802e818f 0x3641c7813d0375 0x54173832f092e) (w 0x14c410240cd8a2e 0x76c1c240d99142 0xab428385428207 0x241b141158a1e)) (q (w 0x50e00486ae8247 0x1e2064c0090191 0x2438240798012 0x5d600484a882d3) (w 0x83a0bdc0090571 0xca47b340098012 0x79e43e832e8317 0x5ba0f9c10514b5))) (q (q (w 0x81630c872106c2 0x210c2948a23186d 0x2bbc08484e301ae 0xb9c28b832f09b6) (w 0x534201849901ba 0x42417140d782fe 0x10043cf417f841a 0x62c42d80d7023a)) (q (w 0x29f40bf88431142 0x1f7a06bc51705ce 0x145c15980d700ee 0x3e5414c8ec480ef) (w 0x62c42d8a590f3e 0x210c0f380e71142 0x374376805b0896 0x112c085807710fa)))) (q (q (q (w 0x21f40f386ed00b6 0x406203bc0dd00ee 0x164001844b1926 0x1bb4440865d00b6) (w 0x24420183a306e2 0xc5c1de809506d2 0x37428b84e109b6 0x1dc07f87bd02e2)) (q (w 0x16e0c5885b05ce 0x12dc4218a23005d 0x54c20181090d46 0x5c402d811d10fa) (w 0x3fc3de818b10b6 0x16e07382e700ee 0x41481c83171ecd 0x1dc173805b0fbe))) (q (q (w 0x125c18e817280b7 0x1dc02d81e708b6 0x116a02dc51705ce 0x10423240778a2e) (w 0x35e0a682028123 0x22207fc1790329 0x17540c940898082 0x53625185908213)) (q (w 0x8f20b8c517032d 0xdfc08041738392 0x5e653883688203 0x5fe07d898916e1) (w 0x3a641268d8908c1 0x5c6718ce1089a 0x338c14e83fe8317 0xc15d87d48327)))))) (q (q (q (q (q (w 0x2a8c1d78644832b 0x134204823107fe 0x3ec3f141978a56 0x1214322899f0942) (w 0x5c1b88ce108fe 0x1f6c7d387e28393 0x313a0f3c7df0eca 0x3ec022cb71008a)) (q (w 0x3441da864503ce 0x27d40e483ff055e 0x1c6c49386d3131a 0x7f40cb87210e2a) (w 0x5c0c98195003a 0xc002845505ce 0x138c22085cd00f6 0xb7416085d109ba))) (q (q (w 0x1464270800f042e 0x3c10b85db0792 0x3461e4851909c2 0x1cf449386d30089) (w 0x3a64242870f1aca 0x2c4400b81c706e2 0xc1c27b817907fe 0x3c10b80d109ea)) (q (w 0x138426e85d10882 0xf2400585190582 0xcd450f404585ba 0xdbc26e81931d5e) (w 0x141cb83b106ca 0x6ac16085d104ae 0x11428c84e103be 0x4b413840d18792)))) (q (q (q (w 0x68405c8e9904be 0x972033c16b00ce 0x19c286905b1d32 0x73c00180d102d6) (w 0x13740c982dd00f6 0xd941b7800f042e 0x95c00283970762 0x77c0d582c10ba2)) (q (w 0xf24022851909c2 0x13d412b818a80cf 0x13d4280807109ba 0x77c10b81ab00ce) (w 0x138426e85d1001e 0x146402281cf0582 0xc16e83c9000a 0x21c2ed404580f6))) (q (q (w 0x31da033c045012e 0x52c012823708e6 0x146427b80af09b2 0x25c02780870792) (w 0x2c44033816b008a 0x960228097010e 0x14641b483070201 0x2c42027c5d100f6)) (q (w 0x11240cd40b989ee 0x19c05c84d90a86 0xf2428c816b004a 0x960228097010e) (w 0x19e1e4851909b9 0x1cf2068c1fb0475 0xc068c0d101f6 0x2aa4080cd65002e))))) (q (q (q (q (w 0x21c03d82dd0792 0x19c02784f5004a 0x402096c045012e 0x9402784f5010e) (w 0xb7403d8045012e 0xfec1d78b6f00ce 0x13cc1838369025a 0x13e022806709ea)) (q (w 0x13c270800f02f1 0x13e1e4851900ce 0x2033c3c904ad 0x1dac42188410832) (w 0x118459687d48003 0x338c2268e991b12 0x9403682db19c2 0xb740028017009e))) (q (q (w 0x11040338045012e 0xf2426e84e108de 0x76c1c941018a32 0x1f2c3ef87650fb6) (w 0x41e44fa816c825b 0x1a942d8805520da 0x313c11d8ed913de 0x4471806d01f6)) (q (w 0x3ac0518195025a 0x1ec00183290202 0x11404b808700da 0xb7400b804f004a) (w 0x137423784e300ce 0x61e4851909c2 0xdc4027cb730e79 0x1b406880eb00ab)))) (q (q (q (w 0x5c0128045010e 0x1374237844100ce 0xf2428c84e10002 0x21e03d800305ba) (w 0x1ec04380550145 0x5c012804500da 0x1374220806705ba 0x41e4851909c2)) (q (w 0x11404b80011aca 0xbc38c4001827a 0x11617384da804b 0x1db202ac63d02a1) (w 0x215c42d87cd07c6 0x1204713852880cf 0x1b6436f898d12b2 0x21e207839c80f7))) (q (q (w 0x2c9204bc97b0699 0x3022051c2f701da 0xc9c6be40d18812 0xd04029831081d7) (w 0x6140b589c7064e 0x3ae291818701d6 0x15a072c0e50f2d 0x1dd202bc3790a2e)) (q (w 0xc9c3db8181034a 0x39607580e502d6 0x4e452c905314b5 0x4d42a240eb8372) (w 0x4e40f980ea8203 0x3ac02c825681d7 0x271c28b813902ca 0xda2072c16b01ca)))))))) (q (q (q (q (q (q (w 0x12d482d40eba0b6 0x31c2a0412d8a2e 0x4b40b583690a2e 0x31e072832700e2) (w 0x39406380b90bb5 0x4b61ea81d48173 0x2e42a085430382 0x145c07280c70bb6)) (q (w 0x6ec1fe40b982d6 0x41406640c7837a 0x14e0b5805281cb 0x145c49f812d0879) (w 0x41419f81350506 0x14c0b580b9031e 0x4d62a5827c825b 0x1dc17384b70962))) (q (q (w 0x14c0c7812d022a 0x2e40b5810501ca 0x412c03280ae80a7 0x39d402980b900cb) (w 0x39d2029c0530172 0x58a032c0b900ca 0x1a42a040af8a2e 0x4042a0406989ee)) (q (w 0x1fc2072c16b0a2e 0x25414f8cfd201a 0x14c07284b10382 0x145c0838069138e) (w 0x1a605c816b015e 0x348c37881830045 0x2e403481370256 0xb9c0b589c700a6)))) (q (q (q (w 0x1a605c814e80a7 0x19204ac2550005 0x1a6034805380a6 0x63c02b81910219) (w 0x194029806900fe 0x1eea029c16b0172 0x148c8278327036e 0x30400d810a80af)) (q (w 0x19ac2a680770806 0x148c7dc84990082 0x26e400d8c8680cb 0x1da034c041026e) (w 0x10400280690216 0x103c5cf400b8016 0x36bc19488cb022e 0x22443ce887f1b4a))) (q (q (w 0x1a43ee800b00ff 0x1b2c6dd400b8002 0x369414c88cb059a 0x233c17b8057002a) (w 0x1a602088410f3a 0x1a4057c0e70199 0x3694465840f120a 0x148c46784c105ee)) (q (w 0x1e74020884100ae 0x2c000887f00ca 0x44c09b8de680d3 0x1417386e304ae) (w 0x2c0208275078e 0x1fc718400b80d2 0x2e000800b0112 0x23044658ff910fd))))) (q (q (q (q (w 0x19ac6d78da50baa 0x2244078806500ae 0x19602088410f3a 0x29f416b831f04a9) (w 0xb9c01f81710566 0x19400a80ab0436 0x814077400b8016 0x1964515403f8a52)) (q (w 0x25dc4ac874d009a 0x3c446882cd0da2 0xbdc02b88910652 0xa6402088410f3a) (w 0x145c2918fb9002a 0x4c46740658016 0x2a3a005c00b00ca 0x39c0788891103a))) (q (q (w 0xc9c3dd40659082 0x2b44688cff00d3 0x173402b852909c6 0x19416886d112b2) (w 0x19a414280010156 0xc46081db0f3a 0x11c2e888410016 0x19600a82990082)) (q (w 0x19424c84031f71 0x148c00a80010156 0x106c1a8864c80cb 0x1c7c09c805902ca) (w 0x20742018d5304e6 0x5402084991f72 0x1fe06e82850026 0xc9413a8da30c99)))) (q (q (q (w 0x4c09e8aef0836 0xa140208015103a 0x41d40ac88d08113 0x100c3ee87bb0536) (w 0x5c40558139025e 0x10442080570112 0x21fc00580030f3a 0x148c03f801500ca)) (q (w 0x1eec0ac8f1e8113 0x4e409780ad8fba 0x2c001879d00ae 0x1c3c172880e8173) (w 0x7f46238bf30c92 0x148c4ff83cb0882 0x2b2072c0f10532 0x1646438133064e))) (q (q (w 0x234405c846101ca 0x224448832901e2 0x148c00a801300fe 0x1e74020884100ae) (w 0x19443f800b0006 0x1841b383528017 0x4e4197406584ea 0x3c407688910fba)) (q (w 0x1e74020884101ce 0xf440918ed080ff 0x18ec07080df0752 0x14b42948cff1456) (w 0x25643a681190236 0xb3436889770d32 0xbdc00a84550532 0x1a403f8089895e)))))) (q (q (q (q (w 0x21043ce800b119e 0x15e02b88ad0082 0x1a628b8013122d 0x57a03fc2230005) (w 0x2b6150844d0b32 0x3bec1688299079d 0x143c03440b983b6 0xbf47a88c0080d3)) (q (w 0x3c7c06880fe81bf 0x1c542208abe81a3 0x1fda01fc529007e 0x2c144c680e18812) (w 0x3961ba86690736 0x2532058c0b11061 0x1312077c299163e 0x342080c9d90662))) (q (q (w 0xb0c0f040d18cd2 0x4041b889df00da 0x19a4068800302ba 0x195c0588835002e) (w 0x47c16140d18a2e 0x1dac001806d0203 0x1774175817b02ae 0x20fa082c83b0cd2)) (q (w 0x41442180e501a2 0x195c19480b1205a 0x20d439e8285002a 0x115403488471ebe) (w 0x146c74c8519002e 0x217a058c2fb0a2e 0x5419482991e26 0x3d2068c017028a)))) (q (w 0x4645f98a2b08d6 0x25dc34c870d0e9a 0x2bec16680490da2 0xfc00a82990146) (w 0x115403480d105ee 0x145c28d8e99002e 0x1fc0b105f6 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1695883),(1,1425454),(4,1010265462141132823407404638240),(5,136902150537313),(6,98967590600843),(7,14161666199),(8,136901480046743),(9,2040031),(10,178),(11,14362787926),(12,155),(13,14429839519),(14,1458263),(15,827042477460455760500823244872),(16,123153624596544),(17,123709488103448),(18,194067560849430),(19,14429896758),(21,123709823656095),(22,623989487837039325093532631196),(23,231450956193814),(27,123707273224246),(28,1121523315238363340),(29,849264348114804446112893894681),(31,9150589416605302906905),(32,1581239),(34,122060556394650),(35,2040046),(37,999899734335545479),(38,12987052816778924843040),(39,623976789134726926656568811534),(40,9150620984692910014584),(41,1761313),(42,1121524415488270546),(43,12952879201),(45,16107888752),(46,67706930236360894014677025),(47,9335174020763913486505),(48,9187518998432873808072),(49,136901547188390),(50,1121523315238387916),(51,6774919088358833793343727323439168),(55,9297870661063897899023),(56,123155906789409),(58,6457139642003507781767),(59,14497276054),(60,14942074387581001416719),(61,794824606286236820655181135894),(63,11611234350),(67,549708850217639663341953867790),(68,299611716231468458128246513686),(71,788217906391629969),(72,1013427576855805975),(73,932341891634372743),(74,792727004046802990),(75,36574286084320138245832736),(76,171),(82,34155733468823776722993184),(83,927837191354318991),(84,117659959279767),(85,12013617286),(86,139104932913368),(87,15503908887),(88,9150589416606779310105),(90,15436062822),(91,97318121644078),(92,7261870192064704909931283600498710),(93,76169447804081804922970127),(94,1540350375411466262),(96,15168364691),(97,708186330525489717430808944659),(98,36574175471421784959868953),(99,9298276004823047422086),(100,56831271426894235268499945912483307554),(101,8892330559207405445255),(102,15503909014),(103,9335174021863827734696),(105,9150449851754554531870),(106,932350687727312960),(107,1013409975407730711),(108,871582331471189812182235447375),(109,9150666030035837517881),(110,147),(111,37783396411920546149957657),(112,8356949515738974543456344306090009),(113,14228750536),(116,1139547610426384600),(117,8302034753797106442385),(119,443211853725340544760767782934),(121,139103321718943),(123,5030631862445970944704149973303328),(124,139104932864173),(126,67706560945643365637283854),(127,29319661219454987001913369),(128,8781654580770441928846),(129,93696215596118192817561625),(132,7637758287067730985106),(135,932332544376094855),(139,1135033563759697991),(144,708169407630230618701450911766),(146,123149664657432),(147,15168364722),(152,14362001441),(153,10671538318),(154,1135043460975984850),(157,139103322218696),(159,12987503185538090393632),(160,1116979575516766238),(161,1769969634775760968),(162,16913465464),(164,16980402344),(166,31133418915283602346598425),(167,123158188490785),(168,16376414418),(173,123709823385754),(175,16980353224),(176,15100797085),(179,4464404830053416042518),(180,4206091864025759563782),(183,16376283314),(184,118211325673610),(185,524949448326762066995364200593),(186,15052993577442018426905),(190,1544801199621603384),(191,26297162157928485549760538),(196,54408008319310177917214753),(198,16980582645),(199,123158188392481),(202,39881505382408466216133134021791768608),(205,123709286916303),(217,16040714286),(218,170978420654112),(221,98416089710726),(223,4464404830053416091680),(225,92918531571846),(226,95117554827398),(229,1085491220020134100),(230,9335151511563413455051),(232,132506252378321),(233,86444025922149901821804566),(234,14765711562),(236,86743637538542289527496718),(238,138551350878272),(239,1745107),(240,7600878292668978028559),(242,92919940833326),(244,139104932872402),(245,136904298930380),(246,14765605023),(247,932341340871843994),(248,26297162157928486757777430),(250,9297807590322981822479),(251,1728659),(252,1035929631336022183),(254,16443400371),(255,103371643899028217363316815),(256,846820507706706249576388157522),(259,8855365002463449587776),(261,7674638263315078430856),(262,1499315),(264,16979836961),(265,15100805277),(269,1482931),(270,931005871429888218022766116918),(274,1013428676904345745),(276,1139544862251253963),(278,16980394165),(282,16712114389),(284,1466515),(288,1121515066820493479),(289,11142342363015744405542),(294,614090803521236674385374011439),(297,999920077985423566),(299,14430060698),(300,124259713851546),(305,139104932790441),(307,1139544861982859464),(310,51),(311,1139547609419382956),(314,136903762043084),(315,11409768595),(318,1135043460707549394),(320,9335174029560409325768),(322,181),(323,122060556353675),(324,6641625096039064371233),(326,122059616346259),(327,139104932954332),(331,123709488177312),(333,139104932798679),(334,14832836817),(335,1013430876665798801),(336,139104932823256),(337,16175128791),(338,136904298913997),(339,14832697501),(340,1080963973643952151),(341,139103389278421),(345,14429577351),(346,9335174019114646208696),(347,29319845686869884500394006),(350,15168413909),(351,16913121358),(354,95669055742095),(355,98968060395688),(361,7121253958802984001682),(362,14899667022),(363,869293696008708231),(364,586850681567820297040409387030),(367,123709286916241),(368,62480652685583583982843168605641965590),(371,1761491),(374,1974479),(378,932338592696614958),(381,183),(386,123709823656081),(393,121510599155912),(395,139103322128538),(405,76171477238717773950632071),(407,14429667478),(411,87971601793166),(412,279803768576604373966018437152),(413,12618550275370731888671),(414,98967590625448),(419,1013429227600077003),(423,1085466478256726161),(425,1040450275608527052),(436,15101305032),(437,8781460923237484789902),(438,123705796829338),(441,1121522765482598606),(443,69521425955105635693109454),(445,8892344075503846113422),(446,54103894787536067051593742),(449,75263934305763911932313745),(451,15033966688),(452,15168323762),(454,87421510402190),(458,123154564431968),(461,103367622153040725921095702),(463,51512615428902368443526764086327394335),(464,12618117929805699014681),(467,47690882111977470631171091330083586070),(470,139103389335765),(473,139103322063002),(477,2292152471877311495547977237471254),(479,15168364725),(480,74961665957369359715942550),(486,16711958709),(495,1950157048633409558),(499,999895335282401419),(507,139104932872370),(508,134156459065519),(511,936862535504150670),(513,14497276039),(515,8781650092016235233422),(518,16376414423),(525,15638126746),(526,14430118089),(529,16375988371),(532,139104932790456),(534,14899970195),(536,14765670559),(537,9187555036027126481075),(545,1139547609419399329),(546,95667847512198),(547,9335174029561080193193),(553,16175194293),(554,115),(556,136904366006482),(558,34156139337725794375295008),(560,549706433878633453079281008662),(563,9150598470542459920441),(677,1884387),(678,16040878255),(679,136355885244595),(708,963870385950048399),(723,1080992019110232232),(724,623996742093050392255105949896),(726,12618036865563303231567),(788,76473561187222836313997518),(791,1135043461982617780),(805,1121530463204868153),(815,9335174030106943537182),(818,1941725),(830,15089887040847405711394),(831,3449143),(833,3514655),(838,1292599617871151129),(843,3449113),(846,14206428078128464511811598),(848,3383583),(853,8781587041620981964945),(863,3481903),(866,138555110105300),(873,3547447),(880,3547457),(881,1949911),(891,3383631),(900,3449175),(902,3514711),(907,16913006656),(924,16645005533),(926,16912924726),(939,111225787599529898595065903),(964,80273610948632),(981,16926990841650492131713038),(995,8781686130709462900941),(1021,1008886590141939808),(1027,97868213076106),(1038,968389930576674995),(1041,12986944724889504055321),(1095,36573216092080926179401742),(1144,9150621011627119288416),(1145,9150593972441799458873),(1147,19647110820264355939139598),(1148,3449209),(1149,299615645461891771489036132384),(1151,3383599),(1152,116009685147786),(1156,12986944725439260139551),(1160,4464580488031405129753),(1163,136354475982937),(1171,3547423),(1175,11806425149669892284448),(1185,10551974489564368805902),(1190,12618009843414642122777),(1196,3514721),(1197,10588822942266880737311),(1198,9150512907648506642489),(1199,3481935),(1205,139102114128026),(1211,3383607),(1214,11843201539279130247199),(1217,195611453197918226425913270294),(1221,26599578080260235488083990),(1222,3383639),(1224,2547999),(1227,26599578080273431238426646),(1229,122059616534675),(1231,9150593984536427307062),(1242,7084265876919165763648),(1243,122060556312715),(1245,999895335215218827),(1246,932341340804694166),(1253,29319698112943136232964110),(1254,16174997711),(1263,26599578080260235488075790),(1274,3481969),(1279,999914579822854282),(1285,824252750724522122),(1294,2398324455051618361358),(1309,113260436381843),(1311,2398328961401299927062),(1324,11946770591),(1325,1013416029702013078),(1339,13577366650333239574576),(1340,3449191),(1348,1139544862318362829),(1358,596758434119136660111943450804),(1371,9150598492536249622688),(1391,12986944727638752886809),(1393,1949921),(1399,122059885224090),(1402,8302034753246612430993),(1405,16926990841650492131688462),(1407,4464634531777360625696),(1411,11437274089914821189654),(1415,16175128798),(1416,86871888756769),(1422,29319698112943136233275424),(1423,1544765462205054998),(1425,26296202859679909463449626),(1426,16926990841650492131721238),(1430,26599578134303431016497166),(1431,29319698112917294823981078),(1439,819742003734659211),(1442,34156139369260888915304480),(1453,136351656190009),(1455,62870636635062723996123271),(1459,111225344855148633803726895),(1461,1121520017039089872),(1464,10551929453568162258970),(1475,1139544862251253964),(1479,12987052816778589241376),(1480,75264118786712700272099528),(1484,34155069304946488477171729),(1487,3579060207452397232153),(1488,11437373169657520209951),(1496,100949475365906288218857546),(1506,968387730009702535),(1511,15680241428789941633041),(1529,12618009843415447429145),(1534,188570606698528),(1536,544988887400325145),(1538,4868332964280764831693917704011823),(1541,123709823844512),(1545,34155991687204313848217632),(1552,1441205211435040793),(1557,1121530462131069129),(1569,9298276032309361516649),(1571,123159866687693),(1575,10551929453568162258958),(1581,1892559),(1585,12148097178),(1603,117659959222411),(1605,222109200965650),(1609,5111642644108036047927687804731526),(1610,1135012671227568284),(1643,8486511180284925698087),(1645,9298244502719494168718),(1647,1040445877024710791),(1666,26296202859679909463449614),(1668,7600923336362504347663),(1680,815247750492995727),(1699,16175194339),(1705,67103352950441142543171730),(1707,8781442908838773792903),(1709,788223404620783751),(1711,1071953480082710663),(1714,16912728094),(1717,9187478466036227449016),(1718,12987016787981905813536),(1736,616567892525618061064776859854),(1746,16175055023),(1751,15503966383),(1752,122059884806237),(1757,12987016787981637378080),(1760,1932097572630626336),(1768,1085481323139948679),(1770,8191291231260732743815),(1780,123709823729818),(1786,16913268832),(1794,1117010367546597430),(1795,15101190319),(1815,8486430102296889712670),(1827,8486430115490425069607),(1831,16175194158),(1839,9150620988537844391975),(1840,1085495067438227601),(1849,1441214007527989280),(1850,123158188507169),(1852,1121523315305357481),(1855,2398328957001978265617),(1856,279794095952431733781381193750),(1857,67103352950441142543343774),(1861,1013416029702013070),(1868,117659959279639),(1885,792729753094307879),(1891,123709823795354),(1910,9664700432),(1911,9298023803246062305434),(1919,130853494702126),(1929,3210026233041166532633),(1930,9187577550176570228920),(1932,1071952930192629902),(1933,279800745413397015364444094489),(1934,10551893420373096783894),(1937,139103254675552),(1947,7600923328665922953231),(1948,1139532765609566362),(1950,1080995317645164591),(1951,279803768724178326555694850080),(1955,13577312604388730609711),(1971,16913399920),(1998,1135024762163830873),(2007,2064408),(2008,16912613392),(2015,138548264124550),(2030,106114751733806),(2031,100617327558790),(2032,1035945570160394329),(2043,279803768576640410460558196758),(2049,16926990787607296603275286),(2060,11946811531),(2065,9334836212304389947526),(2067,8486466157489234174016),(2070,136352328237113),(2078,114912791191690),(2079,38219483530618670629929661365341126678),(2085,105563720744993),(2086,15973753047),(2097,8855364983771751915550),(2099,11807033199941621514272),(2106,86441110935733452277014553),(2107,96218744242310),(2108,8855473083357954695207),(2109,132506655138007),(2122,4665484102188652763256395961466894),(2123,1914073827399778318),(2125,255039526444008785631066185750),(2128,1040449725382910157),(2147,1071971074416623758),(2164,864791189852258327),(2169,616567892931446430686386995406),(2170,76473450488743995547205838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546779 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xca416681b50f99 0xbdc00a8d650532 0x3a64058803f0fc6 0xfe17d85170a36) (w 0x402034c2f7005d 0x3c740368003050a 0x1a43518121189e 0x1f5428c88770cd2)) (q (w 0xfc41c88a50a36 0xbec00b851b1d32 0xc9c038403f8a2e 0x146c038ce7500d3) (w 0x28fa01fc50f007e 0x8343c6902d1d32 0x49428b80150532 0x146c01f878f0a1e))) (q (q (w 0x2c61948fae8147 0x4e009803f0146 0x227a01fc1df08b1 0x6bc124400b8016) (w 0x13444240a38362 0x256c627404d9ada 0x3960098b0e81a3 0x14aa07ac3a10f1d)) (q (w 0x22080c40b09d2 0xbe433e800982ea 0x4c6d741058202 0x43d412985f6820f) (w 0x42e00982e70a02 0xba083c1070005 0x36ec066871901ce 0x6bc1218804821b)))) (q (q (q (w 0x4561a381d48227 0x369208ccebb0005 0x7f4114411b8026 0xe2414381ba823f) (w 0x4c04341218026 0x2d142d780a4810f 0xe6c6dd88c2814b 0x22c00141238942)) (q (w 0x17342d4837a8117 0x4c2138cdb0026 0x4ae009866a824b 0xd4a056c29b0159) (w 0x4b61b283670972 0x138c24c84030241 0x4de17382b7165e 0xb9c0c6829b21e5))) (q (q (w 0xa6c6c8414b8026 0x56600982e7031a 0x15020aec59901c5 0x3ae00981a701d6) (w 0x19617382a500c9 0x3ac1c184bd06d1 0x15c44f41658026 0x5b62718dc080af)) (q (w 0xb4416782b102d1 0x55c02481db00fa 0x12649386d302a6 0x75203ec17d0741) (w 0x5a685083c307ba 0xf9a0bac4091045 0x1b4c08141798026 0x3c404441038e1e))))) (q (q (q (q (w 0x5f6009854482f7 0x13720c0c0130a7d 0x4c27041838026 0x61e00984d6830b) (w 0x136a0b1c01302c5 0x4c55b418b8026 0x64e0098aee8323 0x9620cbc01315e9)) (q (w 0x4c1d641a18026 0x6ae0098d52834b 0x35aa0d7c01313fd 0x4c6ea41b78026) (w 0x6f60098db08373 0xf020e0c0130859 0x4c23041c78026 0x73e0098f388393))) (q (q (w 0x26da0f3c013050d 0x4c4dd41f38026 0x80e0098e8283f7 0xa32102c0130c51) (w 0x4c16c42098026 0x83e009899a841b 0x12a10bc01305a9 0x4c203404b8026)) (q (w 0x8860098376843f 0xe9a111c0130655 0x4c06542298026 0xb6009802c8197) (w 0x1ea022c0130089 0x7fc3c940138026 0x11040ff407b97e6 0x62e08e818a845f)))) (q (q (q (w 0xa0f1c1e30005 0x26c001409f813e 0x89e11380028137 0xa118c2510005) (w 0x21400140a18142 0x8de1278002810b 0xa0fcc23f03f1 0xb4c001423b8a9a)) (q (w 0x90e16b8002847b 0xa122cd5b0005 0x26f4001424787f2 0x29e11f80a68493) (w 0xa125ce070005 0x3484001424f9abe 0x6e60dc800284a3 0xa129c23f0845))) (q (q (w 0x8fc16242559e32 0x96e11f902284b3 0xa0fdc1fb0005 0x8fc403411b8236) (w 0x9c611f844484bb 0xa047c08f0005 0x324c001427386d6 0x7be0f7800284f3)) (q (w 0xa107c23f041d 0x12c001427ba032 0x24e04980028097 0xa06ac0d50005) (w 0x355c00141098212 0x146028800284ff 0xa141d0770005 0x174001401b8036)))))) (q (q (q (q (q (w 0x1d603a800280bb 0xa0cac23f0329 0x14c098400382f2 0x58c2c483368263) (w 0x16b20b1c05302d6 0x149c09880c908be 0x1bdc4c689591b76 0x161431d874d0ea6)) (q (w 0x1e5c48b807c8193 0x409c07a407d9112 0x4c6220818681eb 0xa020bcc42b0d55) (w 0xa3a0afc15f12d6 0x1b7c2dc8959027e 0x1f4409fce7308ba 0x61e3e687d50fbe))) (q (q (w 0x21a0bcc5cd02f1 0x3cf4095408785ce 0xa0614c83f6847f 0x12dc173822116d5) (w 0x8941b48c0a8443 0xda414f4225833a 0x89611284bb097a 0x2207cc0f90cbd)) (q (w 0xbd413940098202 0xa1e77f81018366 0x313c08e806d18c6 0xe22145c1b316e2) (w 0x7de14180ab03ee 0xc8c19e8fdd0126 0x9fa049c22700fe 0xc641fb427f816e)))) (q (q (q (w 0x103c5cf8fae8507 0x37d415f8d65022e 0xcc4080428d9ece 0xa1400a80ab013e) (w 0x31a148c0010132 0xb9c06083bf0446 0x3ebc2518228818f 0x107400b828b01f6)) (q (w 0x87c8638255087e 0x42404f80330202 0x37d46b280151f7e 0xa4406e82850e7a) (w 0xce04c81b30002 0x79a080c31b02e1 0xb9c20681010cc6 0x40600a80330a96))) (q (q (w 0x2ec40bf83bd0261 0x48c27188c706ea 0x1c244af8715009a 0x1a9435080db12ba) (w 0x3ec5b88b230d46 0x16141ba80a4809b 0x20fc41a8841133e 0x29600b8843108e)) (q (w 0x418c06984a10191 0x1f143e887db0fc6 0x409c58e40c98fbe 0x59c1de884d040e) (w 0x47402884a10392 0x294064804d01f6 0x13600b80150532 0x229442880fb02cd))))) (q (q (q (q (w 0xa6402688390faa 0x60a026c017002a 0x14a4271828f039a 0x1264100898d0e2a) (w 0x11040c6833104de 0x462064c54b03d2 0x2cb40f880d380da 0x111c07d83750932)) (q (w 0x1f5444e887704de 0x3241988f231072 0x1340f484410636 0xa6408080170652) (w 0x11542a58285002a 0x79a026c0330132 0xb9c063862f057a 0xcba063c3bf081a))) (q (q (w 0x4da064c171167e 0xafc6b280ed081e 0x32408e8faf1bea 0x152c02d80270182) (w 0xb42064c04d0066 0x249c07d8c4f01a6 0xa3400b40d38da6 0x1c4019804d0192)) (q (w 0x78c031403385f6 0x313c6b2404d8612 0x1c638789270e7a 0xa1a019c11b0065) (w 0x318c19081bb013e 0x91a064c1b304ee 0x18a06dc3190d8a 0x1fc118833d0606)))) (q (q (q (w 0x4c6fa404d809a 0x245c0d69067039e 0x9cc12780b704be 0x3541c4821b0156) (w 0x3bfc04980e7001e 0x406481ef0492 0x6c00b81b30142 0x4e01981390a96)) (q (w 0x2c7a031c01b122d 0x4cc816807b01ce 0x6bc05584410136 0xa6409c801b002e) (w 0x24e64381fa80f7 0xca408d80a500f6 0x6c03180150026 0x46c7b3407b8066))) (q (q (w 0x11fc4c687151b76 0xafc13e81170882 0x5c0d0806300f6 0xcc09c854b0036) (w 0x23c403e40638026 0x21dc1ba811b1142 0x22741c388a511e6 0x5c00980631072)) (q (w 0x622009c0330036 0x1fec0e181c5064e 0x28ec04d805d04a2 0xc0f7808f066e) (w 0x4e4009816b00bb 0xec1d040138066 0x4e17d801280c7 0x4c03dc1b3008d))))))) (q (q (q (q (q (q (w 0x5404980aa80fb 0xb1a047c0330036 0x6b41418075048a 0x240419b83290666) (w 0xf3404d8133035e 0x3fda050c139000a 0xafc7d78f670946 0x39c00a80a1022e)) (q (w 0x23c04d81330236 0x5c009807d0a96 0x37d203ec0330036 0x6e405981ad039e) (w 0xe1c0078395049e 0x6cc00081ef0492 0x52052c0330272 0x152c0478df50142))) (q (q (w 0xcc009807d014a 0xcc09c805c80fb 0x4ca02ec07d02d6 0x136113804d1416) (w 0x296400881fb1fbd 0x4c02e804b009a 0xe0486340118066 0x3b1a009c19b01c6)) (q (w 0x4a019c4f103be 0x41340fb87c7013e 0x6cc00080c90a96 0x4d2009c0110066) (w 0x4401982e7062e 0x13611381f68097 0x7cc2a78e4f170d 0x17627a831715c6)))) (q (q (q (w 0x3a6408b81f10e79 0x4c11e809503ae 0xa64631804b002e 0x9dc0dd805d0882) (w 0x442a5804d0642 0x1b3c4af806680fb 0x3a6416682bf02ce 0xdc10981a3205a)) (q (w 0x12c00b807d04f2 0x393c14c80510026 0x9dc0dd805d0256 0x442a5804d0642) (w 0x359408b804e806f 0x5c220803700da 0x6ec02e80130096 0x152c026832104ee))) (q (q (w 0x17436281510022 0x13413b83210376 0xde2a580110066 0x13e6f4903d0301) (w 0x17633381cd1bd1 0x223a033c4f50236 0x3ebc0368d65022e 0x90c16381e5012a)) (q (w 0x318c0288017064a 0x59c38b407d8642 0x1f46b2873d01f6 0xc8414c854f00ce) (w 0x140d7809900a2 0x4c0258017006e 0x78201bc0190022 0x412a025c15516e2))))) (q (q (q (q (w 0x9fc5884051825e 0xc8c026833d01b6 0x1f619283270652 0xb1c58882df02e5) (w 0x56c279807d0642 0xc9419383230066 0x1f62a5801102d6 0x412c0b5836d0021)) (q (w 0x5ba03ec03700fa 0xc1426687390636 0x4bc01b80111622 0xdc03e805100fa) (w 0x39c1978090806f 0xb9c0db8b9080fb 0x6bc02c8094811f 0x12642208241030a))) (q (q (w 0x45c3878483090a 0xa646b2873d01a6 0xc8c19282c7061a 0x1f404780170642) (w 0xc94163830d0496 0xc8411e83210646 0xc8c194809904ee 0xfda03ec011006e)) (q (w 0x12dc03b40918636 0x100a03bc0e71d32 0x6403e4099896e 0x1f610c85a68033) (w 0x126425b8201002d 0x6340488066813f 0x49a050c0470476 0x29625b82e70406)))) (q (q (q (w 0x9ec21e81fd1855 0x3b1c6f4804f07aa 0x9e2027c24b0236 0x6bc002822700b2) (w 0xed432281fd030a 0x13c27b83691dde 0xfc1e6824b05be 0x13e05080470476)) (q (w 0x8dc19e806b16bd 0x8ec03f8227009a 0x325401e820a809b 0x3bbc02682790686) (w 0x21404580aa807b 0x7c201eceef007a 0x140eb81af0882 0x325414c8279012a))) (q (q (w 0xda401e81a8800b 0x6040be84f709e6 0x2841e68019009e 0x4401b80470476) (w 0x191c03e80348033 0x2e8416882e503ae 0x1cf47df829903fa 0x1b4c0368d65002a)) (q (w 0x110404f870f00e2 0x2a40c981f30382 0x7ac1b4839100ee 0x29400b8019097a) (w 0x11c11d824b0236 0x6600880370142 0xfc40378b991dd9 0xafc7b3811712be)))))) (q (q (q (q (q (w 0xb7c6b2804b0d4a 0x8840c080170812 0xb1c03a8fb0807b 0x193416885a303ae) (w 0x2e6435182e50cfe 0x45c07d8b71164a 0xf3415f8f670e7a 0x5c18f829906d2)) (q (w 0x13341c480ab0132 0xfc050811d007a 0x11c11d811b0496 0x4401b8019027a) (w 0x4401b80a11aca 0x5c08b898a807b 0x126425b80771aca 0x28400c811d007a))) (q (q (w 0x6601b80110496 0x302c1b484351621 0xf60b5821302fa 0xda482581971621) (w 0x84c01e84bd03d6 0xdc00c803d82d6 0x26c7df40198022 0x3cc00183371476)) (q (w 0x7f403340038272 0x3c458f4037862e 0x1cf408b8faf0742 0x5414c8037028a) (w 0x5c008800308ce 0x6409c80130036 0x7ec04d87888027 0xde07380f10266)))) (q (q (q (w 0x217a025c21d1085 0x1ec009404d81ea 0x19e00d8092809f 0x26c01b83190009) (w 0x284055873d022e 0x67c0cc80dd002a 0x6c00b80670006 0x13c00880130032)) (q (w 0xe17d80190272 0xd22002c39f1071 0x39c57d401192fa 0xe08380028027) (w 0x1fba00cc0b90909 0x2e3a00dc1b10226 0x3fc3c74037840e 0x4141a4404f840e))) (q (q (w 0x22c2033c26104ca 0x1be2a885531e8e 0x1d60418c870719 0x1e4a03dc6e11ce5) (w 0x6b203ece47160e 0xdd400c407f854e 0x27466f81248033 0x5343c64083884e)) (q (w 0x21657d90951072 0x38bc3f1803b1299 0x195c3c387d50f96 0x215c076909a8077) (w 0x1e3c3e68831109a 0x1f540a083388117 0x2144027884c8127 0x1e4c1778834809f))))) (q (q (q (q (w 0x9a40178842812b 0x20478e88f70d46 0x19f4004402f8006 0x40fc34e87150456) (w 0xba407681db0d42 0x215c045894305e6 0x21343c788611a12 0x1fbc42988511062)) (q (w 0x2322004ce750f9a 0x76c3cd88a900ce 0x20447b898319ae 0x3c7435087150db2) (w 0x1e3403388488133 0x28c04c883b1072 0x1a8435f86d90e2a 0x20447b8f1d0d4a))) (q (q (w 0xbbc00c879a80cf 0x29e4384867f0006 0x1e340a6883e8133 0x3c7435180991072) (w 0x40c02640998006 0x40b2026c78f10ae 0x207416681ab0536 0x5414280dd0532)) (q (w 0x1a8c33f80ed0137 0x213441887cd20ea 0x13a04fc0030f1e 0x1f3404f801701ca) (w 0x21640ee8e750006 0x40b414082d0809f 0x215c045800903b6 0x1a8c33f804f0a96)))) (q (q (q (w 0x21343c7907501da 0x39d400187cd1062 0x9a409f80fc8013 0xc040814b00b6) (w 0x22e057802e809f 0x33414c8013004d 0xa8c0454013802a 0x3a02045c04f205a)) (q (w 0x42c3d9409f84da 0x541428089069e 0x22040a585cb110a 0x3b473f8771013e) (w 0x21dc3c98835012a 0x22e001808b10f2 0x2865d0892f1085 0x17c78a8149019d))) (q (q (w 0x394050405f831a 0x5c001805f05ca 0x1e3407088468143 0xbc5d089090b96) (w 0x2848168917000a 0xa6433f86d90e2a 0x7414286a30d42 0x1600b80031e3a)) (q (w 0x20d404f80e51101 0x22c74c80050f26 0x160048e750006 0x1cf47d782ef0025) (w 0x4e15f80030102 0xcbc0b88209167d 0x2473a8012805f 0xa6450e4013800a)))))))) (q (q (q (q (q (q (q (w 0x20439e801d1f5e 0x5c045c003057e 0x1600480050026 0xc78e89910135) (w 0x39c17381c68027 0x142a582ab0026 0x9c73a8009009e 0x400c08e802e809f)) (q (w 0x391c04a80ed0137 0xc0278793106a 0x13e00280091cea 0x19e03382ef1f5d) (w 0xc03380ed1f5d 0x39d402782bf0e7a 0x212027c0050012 0x20404c801d0532))) (q (q (w 0x19e74c80170006 0x20d404a81b500f9 0x140278e9900ce 0x160048e750006) (w 0x3940c3809300b5 0xbbc3e88e750006 0x143c380090f96 0xbbc0da82ce809f)) (q (w 0x5640e340678f0e 0x8b41558015103a 0x19c07380858a96 0x359402787db03b6) (w 0x243e58e750006 0x39401d404f800a 0x35943ef83310cbe 0x13c00b8e99013e)))) (q (q (q (w 0x2400287870f96 0x1600184551cea 0x2134004c0d70025 0x9a009c0051062) (w 0x391c04d40098012 0x35c04f805b20f6 0xc0048835012a 0x2600980050046)) (q (w 0xafc040826d1439 0x8c00187170e7a 0x110a004c009000a 0x56c81684410676) (w 0xc6c3848afb1d8e 0x74351829909ea 0x1e3c684871720ea 0x140018831109a))) (q (q (w 0x4e0048e99002e 0xa3c24c820d03d5 0xb945ad84f50852 0x7414c808115f6) (w 0x2f4221403b8006 0x3b1c0ad88470882 0x1e3427a831b0d1a 0x7435187090076)) (q (w 0xee04580031e3a 0x25400e8299147d 0x14009803b106a 0x260048e99002e) (w 0x84438b81771f5d 0xc6c01740098012 0x38bc0314013802a 0x1f7c07c87e301ca))))) (q (q (q (q (w 0x4c00b8e99013e 0x1e1c00184550cae 0x3592009cd650f96 0x243e680130422) (w 0x3cf2002c2fb000a 0xc0ee8047015a 0x52c0ee400990b2 0x3da004c8590012)) (q (w 0x14c426805b021a 0x1e3c428885f095e 0x39c04487ae8027 0x77407280850666) (w 0x40b442f88590026 0x1e3c42980530012 0x17a004c8511062 0xa6443082cd05ca))) (q (q (w 0x7414286530da6 0x1e3c42888230e42 0x1c138401390b2 0x63c094807502c6) (w 0x1c3a003c003029e 0x76c4a6801d07be 0x81c0728857204e 0xc00280070026)) (q (w 0x2400b90e91062 0xda009c78f10a2 0x39442f8851004a 0x40b442f804d000e) (w 0x2400b90e90026 0x264188003000a 0x4ec13383d903d9 0x63407484bd03d6)))) (q (q (q (w 0x77400180471e7a 0x7ac150401390b2 0x960c684f51512 0x1442c801303ba) (w 0x13400b40138012 0x4e41738316806f 0x13642c81dd0077 0x120420990970e15)) (q (w 0xef4220876d1e6e 0x3cc1d98317033a 0xc42d884d0272 0x5c87484a703ba) (w 0x243c78005009a 0x13e42c801310be 0x13c072804d006d 0x20c4004801310be))) (q (q (w 0x2617d80050006 0xc4c11a864b1e7d 0x106c0c980e309c6 0xb9c12b812d008a) (w 0x16c02980030272 0x1400480ad1bea 0xcda009c0ad057e 0x64c02c802d028e)) (q (w 0xb9c12b804502e2 0x4c11f402d8272 0x3c404f40138006 0x1163cb8839006f) (w 0x30144ac80d91ada 0x2e1c1a484e30dbe 0xc3c1318499188e 0x634196805f05ca)))))) (q (q (q (q (q (w 0x1c00b80090006 0x2122026c0050026 0xbbc4fa884114ee 0x128c41183390e36) (w 0xafc7d7840f04d2 0x1c0268f671bea 0x240028013002e 0xef40f640138006)) (q (w 0xe940a186f3003e 0x304c27183d308c6 0x103c79f8b671b76 0x1b6437b826908fa) (w 0x27d403786df12b2 0x7e029892f0dba 0x20e4026c0af013d 0x13e00180530f2e))) (q (q (w 0x7c3c9804d1069 0x24002855f009e 0x14c009902d0006 0x7e001823f00b6) (w 0xce43c980371069 0x2243de4037808a 0x3d9c46a88b10666 0x210c450879f0552)) (q (w 0x5c0038917006e 0xc009902d003e 0xb2009c009000a 0x7e072814b06e6) (w 0x98c24c8bfd03fd 0x7a4172830f0882 0x3ba01bc01700be 0xbbc078801d022e)))) (q (q (q (w 0x351c01b873d1f5e 0x1c00b812b08a6 0x4c0728009003e 0x1b646104037800a) (w 0x254078807d12ee 0xc01b8793106a 0x394004801f002e 0x7a201bc0050026)) (q (w 0x1c342428df50882 0xbbc1ba82cf0da2 0x20e466b889d01e2 0x5c01b879710ee) (w 0x4ac0728d47003e 0x4c00480050006 0xde0728012803f 0x207420687390861))) (q (q (w 0x152c022c015050a 0xde00f8005006e 0x3ebc026c2991e25 0x7202fc01d009f) (w 0x76c0df404d809a 0xc02687a30f36 0x39400b801d0532 0x4c00f8037000e)) (q (w 0x812026c0050012 0x1864271898d045e 0xd2457f8c010db2 0x211c07280df1092) (w 0x13441a878d1072 0x5c81680130012 0xdc003801f122e 0x13d402e4007800a))))) (q (q (q (q (w 0xa6478d4013831a 0x4c00e8f671f5e 0x2479e8065002e 0x4e4001820f02c6) (w 0x7e0038005008e 0x23c20d86651539 0x114c07281390442 0x3c4c7d74037808e)) (q (w 0x3bbc14c8037002e 0x7c0e8802508a6 0x83c0b180330012 0x58402381390006) (w 0x212200fc007000a 0x104c00987430eae 0x210409c884300f6 0xc41a82250ed6))) (q (q (w 0x4c012873c8027 0x58c0038009003e 0x1409c8003041e 0x5c08f801c8027) (w 0xec27a83b3062e 0x7e0028139000e 0x5c0b1800900be 0xc002820f0272)) (q (w 0x9400f873c804b 0xcbc073809e803f 0x7c011802700b6 0x83c0b180070012) (w 0x7e00281390006 0xf2c64380590265 0xecc0e584c306ca 0x4e4019803b09ea)))) (q (q (q (w 0x74027873c8047 0x152c01180c7002e 0x58c009801f01ca 0x240028139041e) (w 0x1617d8003000e 0x296419b823304b1 0x31442f40078272 0x1e3c418885b10ae)) (q (w 0x30c03c8c8a8013 0x25c3ed879b11ee 0xb3c72f81db1fc2 0x1a5c00d804b059a) (w 0x1a8447f897711f2 0x9a449786d90db6 0x5c81680091d32 0x6e62d80048027))) (q (q (w 0x6c2a5818d0819 0x12bc3aa863a803f 0x217c07680490b0a 0x1e3c418885110ae) (w 0x85c81680030f9a 0x8e22a800507d2 0x25dc0e380e70599 0x1b6414c802705ce)) (q (w 0xc011892f002a 0x141f48217205a 0x13d408a82028047 0x7c011801505ce) (w 0x16c00d854b0556 0x273400283e9042e 0x7240ca401f800a 0x98c01a8499011a))))))) (q (q (q (q (q (q (w 0x132c0fc830f042a 0xe045c384f5056a 0x244055896b02be 0x6341fb81e90002) (w 0x3a6400b8003065a 0x85c00d854b0152 0x8e00f800507d2 0x1f7c42190790021)) (q (w 0x8c81680090026 0x7c00b80030036 0x4600283e9042e 0x84400882ed0009) (w 0x140b480388023 0xc04f8f668027 0x8d40ae401f9f5e 0x1cf2011c6490c9a))) (q (q (w 0xfa410b8025803e 0x85c0098e990e2e 0x394002801107d2 0xffc14e81d48027) (w 0x9d41c582b30786 0x30409381ab0156 0x41f4821705ce 0xde00887168067)) (q (w 0x152c0198e99004a 0x4400283e9042e 0x4e00282ed0026 0x44012c54b018d) (w 0xb8201cc0130036 0x98447c8709094e 0x23dc35181d91cbe 0xee6278d0501a2)))) (q (q (q (w 0x37d44ac8175218d 0x265c09286d106e2 0x129c14c806d1742 0x3ebc00e803b0b9a) (w 0x85c001801f028a 0x5c74c873d07d2 0xdc81680110072 0xfa410b80130036)) (q (w 0x460088d65000a 0x412c0b5805106d9 0x4ca008c0111cea 0x7a4129800f136a) (w 0x152c1f48003031a 0x4400d885903ba 0x43c12d4013800a 0x7600181390002))) (q (q (w 0x6340f48253001e 0x3d9a00fc54b0006 0xde39e8faf1d02 0x974087829901ce) (w 0x85c09c800104e2 0x7c176800307d2 0x14008801b0026 0x45e280aa8027)) (q (w 0x5c00fc0150272 0xfa410b80110012 0xc00d8013000a 0x22457188508013) (w 0x5c87483330f5e 0x214c00485cd0dc6 0xfa410b88310f1e 0x1c5c009885f000a))))) (q (q (q (q (w 0x245c0b6824c8013 0xb3418b84310da2 0x4e400e80e7001e 0x5c00a80dd0532) (w 0x40b40088003003e 0xfa410b801b0026 0x32c1384039800a 0x4e4000801d034a)) (q (w 0x4400ec00301ba 0xe400d854b000a 0x7c70288fa8073 0x40b400880031086) (w 0x211c00d883f0012 0xfa410b80130072 0x442a5801d000a 0x1fa00ec0050036))) (q (q (w 0x10c40bc8dd10106 0xcdc0078031006e 0x5c04e810f01e2 0x406382990156) (w 0xc7d780150272 0xfa410b80130022 0x152c00e8009000a 0x85c00e873d0036)) (q (w 0x58a000c00507d2 0xfa410b80dd0272 0x60008011000a 0x4e4003823902c5) (w 0xca400040058006 0x2600c8002800f 0x1c02d80871be9 0xc04080470b96)))) (q (q (q (w 0x3d9c1dd8df4801f 0x104001800f002e 0x402385cb000e 0x69c0b2400f81da) (w 0x10c01a81208023 0x7f41b284f30ae2 0x39e432480230c9a 0x400880470866)) (q (w 0x110402a857c8027 0x12644ef8b2d06e2 0x10cc00880a70026 0x1eac16882e503ae) (w 0x2a400a80dd0532 0x19fc0078065002e 0xc0408f1d0d46 0x3b400080470082))) (q (q (w 0x1c7d78007057e 0x4e0038d64801f 0x103c07f8027002d 0x9ac5e740198006) (w 0x4478e876b0d4a 0x16ec00c883900ee 0x1e3442488411086 0x172c009800f106a)) (q (w 0x11c00180070082 0xc6c093400f8002 0x152c009c041005e 0x253200cc001001e) (w 0x1c40588df5022e 0x40208019002e 0xc040800f000e 0x152c00980008033)))))) (q (q (q (q (q (w 0x6e05a88c88027 0x29e400980170012 0x3c74351867f0e12 0x104001801901ae) (w 0xafc00780070002 0x1c020873d000e 0x260038d650002 0x51400a837d1f5d)) (q (w 0x1c39e80030102 0xafc00080410012 0x260038d65000e 0x62c0a9400f98b6) (w 0x2b7c341844109c6 0x1c3c39086d10902 0x23240ed804905a2 0x2c6fa86531f3a))) (q (q (w 0x3ebc6b280ed0006 0x5c00a8299000e 0x3c22a854b0066 0x2e00080410012) (w 0x1a0c0ab81f503a5 0x6c0ed82d10da2 0x3b414c800b0022 0xc6b280151f5e)) (q (w 0x1cf40008007001e 0x2e00380010082 0x2c003800f0049 0x160c73087828023) (w 0x244462188d700e6 0xbdc0ed86531a0a 0x3ebc00d80570532 0x4400b8145002a)))) (q (q (q (w 0x2400080410006 0x460058007001e 0x1b42c281251ecd 0xbdc0ed80d11222) (w 0x5c0a28faf0036 0x1040018011004a 0x1c00780090002 0x1cf40038d650016)) (q (w 0x1e0008041000e 0x4b4173819300c1 0x1b405d83368013 0x72420783bd1396) (w 0x3e744438f6701e2 0xca400b80b10042 0x15c09c86530012 0xd1400185d101ca))) (q (q (w 0x402380070082 0x7c0ac802c8013 0x6f2005c54b007e 0x25642408adf0882) (w 0x76c16886d10e1a 0x847ce801b01e2 0x2c19480170162 0x15c09c82990ca6)) (q (w 0xd140018009002a 0xe00080070082 0x51445e80890f85 0x39c1948faf1bea) (w 0x194c0018327019a 0x1f0a004c00100ae 0x840a288bd02f6 0xd1419480170162))))) (q (q (q (w 0x2e02b86530082 0x2c02280090a95 0x1c19380410006 0xa5c08840038002) (w 0x296c74583690052 0x67c06e81390056 0x400380410006 0xc194873c8007)) (q (w 0x1a4001c0010082 0xf400140078002 0x1ac05f4009800e 0x5cc1dc800d0512) (w 0x240c882df01c6 0x2c4419280eb00a6 0x1c001816b064e 0xc1427883230002))) (q (w 0x1c00183271622 0x10400240078002 0x1c001816b0002 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h61 h76 h93 h94 h95 h97 h109 h117 h123 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546779 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4007 u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z973 18),Z2007,(R u61 Z2919 61)⟩,⟨⟨Z320,Z4110,Z320,Z320⟩,Z1215,(R (R Z2193 u47 47) u59 59),Z3335⟩,⟨Z554,Z1421,(R u109 Z2365 109),Z3697⟩,⟨Z788,Z1779,(R Z2646 u123 123),Z3916⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4026,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1039,Z2042,Z2995⟩,⟨⟨Z346,Z4137,Z346,Z346⟩,Z1265,Z2229,Z3460⟩,⟨Z620,(R (R (R u93 Z1499 93) u95 95) u125 125),(R u127 Z2428 127),Z3764⟩,⟨Z817,(R u34 Z1811 34),Z2692,(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R Z4045 u117 117),(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1135,Z2064,Z3113⟩,⟨⟨Z406,(R Z4153 u117 117),Z406,Z406⟩,(R u94 (R u82 Z1325 82) 94),(R Z2272 u76 76),Z3542⟩,⟨Z678,(R u94 Z1546 94),(R Z2484 u128 128),Z3831⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1877 u45 45),Z2778,Z3959⟩⟩,⟨⟨⟨Z244,Z4078,Z244,Z244⟩,Z1184,(R u34 Z2125 34),(R u94 Z3221 94)⟩,⟨Z472,(R (R Z1392 u95 95) u123 123),(R (R u109 Z2328 109) u125 125),Z3619⟩,⟨Z772,(R u34 Z1723 34),Z2604,(R Z3895 u76 76)⟩,⟨Z941,(R u98 Z1944 98),(R (R Z2881 u55 55) u64 64),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4011,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z986 18),Z2011,Z2947⟩,⟨⟨Z331,Z4115,Z331,Z331⟩,Z1222,Z2203,Z3353⟩,⟨Z558,Z1429,Z2370,Z3719⟩,⟨Z792,Z1789,Z2656,(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4030,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1072 u117 117),Z2046,Z3004⟩,⟨⟨Z351,Z4141,Z351,Z351⟩,Z1277,Z2236,Z3467⟩,⟨(R u93 Z647 93),(R u94 (R u93 Z1530 93) 94),(R (R Z2458 u47 47) u64 64),Z3787⟩,⟨(R Z824 u76 76),(R u34 Z1815 34),Z2697,Z3942⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4049,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1155 u31 31) u55 55),(R u109 Z2091 109),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4157,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1341,(R u109 Z2303 109),Z3561⟩,⟨(R u94 Z717 94),(R (R (R Z1629 u30 30) u31 31) u64 64),Z2513,Z3849⟩,⟨(R u82 Z906 82),(R u109 Z1893 109),(R Z2804 u117 117),Z3963⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4091,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1191,(R u34 Z2135 34),(R u127 Z3260 127)⟩,⟨Z513,Z1397,Z2343,Z3635⟩,⟨(R Z776 u95 95),(R u98 Z1737 98),(R (R Z2620 u55 55) u59 59),Z3900⟩,⟨Z951,Z1958,Z2889,Z3982⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4015,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1007 82),Z2020,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z335,(R Z4119 u117 117),Z335,Z335⟩,Z1226,Z2218,Z3395⟩,⟨(R Z562 u76 76),(R Z1443 u76 76),(R u127 Z2414 127),Z3745⟩,⟨Z796,(R Z1793 u97 97),Z2671,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4035,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1103 82),Z2053,Z3071⟩,⟨⟨Z383,Z4145,Z383,Z383⟩,(R u18 Z1290 18),Z2250,Z3495⟩,⟨(R u93 Z656 93),(R u94 (R u93 Z1535 93) 94),Z2462,Z3794⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),(R u61 Z2709 61),Z3947⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4070,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1167,(R u109 Z2102 109),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨(R u65 Z434 65),(R Z4161 u117 117),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1367 u31 31) u59 59),(R u109 Z2315 109),Z3578⟩,⟨(R Z746 u47 47),(R u94 Z1644 94),(R u34 (R u18 Z2557 18) 34),Z3861⟩,⟨(R u82 Z912 82),(R u34 Z1916 34),(R u127 Z2849 127),Z3969⟩⟩,⟨⟨⟨Z305,Z4099,Z305,Z305⟩,Z1199,(R u98 Z2151 98),Z3319⟩,⟨Z522,Z1401,(R u109 Z2356 109),Z3642⟩,⟨Z780,Z1746,Z2626,Z3906⟩,⟨Z961,(R (R Z1983 u47 47) u55 55),(R Z2906 u128 128),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4020,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1012 82),Z2031,Z2965⟩,⟨⟨Z342,Z4123,Z342,Z342⟩,Z1235,Z2223,Z3437⟩,⟨Z588,(R u94 (R u93 Z1478 93) 94),(R u127 (R u109 Z2422 109) 127),Z3760⟩,⟨Z807,Z1799,Z2681,(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4041,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1115 82),Z2057,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z402,Z4149,Z402,Z402⟩,(R u18 Z1308 18),Z2257,Z3506⟩,⟨(R u109 (R u93 Z660 93) 109),(R u94 Z1540 94),Z2474,Z3823⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1840 98),Z2753,Z3954⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4074 u117 117),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1179 u95 95),(R Z2114 u97 97),(R u61 Z3183 61)⟩,⟨⟨(R u65 Z449 65),Z4165,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1381,(R u109 Z2324 109),Z3614⟩,⟨Z751,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2583 82) 98),Z3868⟩,⟨Z922,(R u98 Z1937 98),Z2859,Z3974⟩⟩,⟨⟨⟨Z314,Z4106,Z314,Z314⟩,Z1211,(R u98 Z2158 98),Z3325⟩,⟨Z530,Z1406,(R u109 Z2361 109),Z3683⟩,⟨Z784,Z1769,(R Z2642 u123 123),Z3912⟩,⟨Z965,Z2002,(R Z2910 u128 128),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4008 u117 117),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z981 18),Z2008,(R u61 Z2929 61)⟩,⟨⟨Z328,Z4111,Z328,Z328⟩,Z1216,(R (R Z2195 u47 47) u59 59),Z3337⟩,⟨Z555,Z1424,Z2367,Z3703⟩,⟨Z789,Z1780,Z2647,Z3917⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4027,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u93 Z1051 93),Z2043,Z2997⟩,⟨⟨Z347,Z4138,Z347,Z347⟩,(R u93 Z1268 93),Z2230,Z3463⟩,⟨(R (R Z643 u29 29) u45 45),(R u94 (R u93 Z1527 93) 94),Z2435,Z3773⟩,⟨Z818,(R u34 Z1812 34),Z2693,(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4046,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,(R (R Z1151 u31 31) u55 55),Z2067,Z3117⟩,⟨⟨(R u1 Z411 1),Z4154,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1329 82),(R Z2273 u76 76),Z3543⟩,⟨Z680,(R u94 Z1552 94),(R Z2485 u128 128),Z3832⟩,⟨(R u82 Z901 82),(R u109 Z1880 109),Z2793,Z3960⟩⟩,⟨⟨⟨Z262,Z4079,Z262,Z262⟩,Z1186,(R u34 Z2128 34),(R u94 Z3222 94)⟩,⟨(R (R Z509 u66 66) u76 76),(R (R Z1393 u95 95) u123 123),Z2329,Z3620⟩,⟨(R Z773 u95 95),(R u34 (R Z1729 u2 2) 34),(R (R Z2615 u55 55) u59 59),Z3896⟩,⟨Z948,(R u98 Z1948 98),(R (R Z2883 u55 55) u64 64),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4012,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z997 82),Z2013,Z2948⟩,⟨⟨Z332,Z4116,Z332,Z332⟩,Z1223,Z2205,Z3359⟩,⟨(R Z559 u76 76),Z1433,Z2371,Z3721⟩,⟨Z793,Z1790,Z2664,(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4031,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1077 18),Z2047,Z3015⟩,⟨⟨Z363,Z4142,Z363,Z363⟩,(R u93 Z1280 93),Z2240,Z3488⟩,⟨(R u109 Z648 109),(R u94 (R u93 Z1532 93) 94),(R (R Z2459 u47 47) u64 64),Z3789⟩,⟨(R Z826 u76 76),(R u98 Z1826 98),Z2699,Z3943⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4065,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1156,Z2093,(R Z3121 u123 123)⟩,⟨⟨(R u1 Z423 1),(R Z4158 u117 117),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1363 u31 31) u59 59),(R u109 Z2307 109),Z3572⟩,⟨Z719,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R Z2537 u97 97) u117 117),Z3854⟩,⟨(R u82 Z907 82),(R (R Z1901 u97 97) u117 117),(R u127 Z2837 127),Z3964⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4093 u117 117),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1192,(R u34 Z2137 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z517,Z1398,Z2344,Z3637⟩,⟨Z777,(R u98 Z1739 98),Z2621,Z3901⟩,⟨Z952,Z1965,Z2891,Z3983⟩⟩⟩,⟨⟨⟨⟨Z88,Z4016,Z88,Z88⟩,(R u82 Z1009 82),Z2021,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z336,Z4120,Z336,Z336⟩,Z1227,(R Z2219 u123 123),Z3397⟩,⟨(R Z563 u76 76),(R Z1444 u76 76),(R u127 Z2416 127),Z3756⟩,⟨Z797,(R Z1794 u97 97),Z2678,(R Z3928 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4036,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u94 (R u82 Z1107 82) 94),Z2054,Z3091⟩,⟨⟨Z399,Z4146,Z399,Z399⟩,(R u18 Z1296 18),Z2252,Z3496⟩,⟨(R u109 Z657 109),(R u94 (R u93 Z1536 93) 94),Z2466,Z3799⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1836 98),(R u61 Z2717 61),Z3949⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4071,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1171,(R u109 Z2103 109),(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨(R u65 Z443 65),Z4162,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1369,(R u109 Z2317 109),Z3579⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1657 u95 95) u128 128),(R u34 (R u18 Z2560 18) 34),Z3863⟩,⟨(R u82 Z914 82),(R u34 Z1922 34),(R u127 Z2850 127),Z3970⟩⟩,⟨⟨⟨Z308,Z4101,Z308,Z308⟩,Z1200,(R u98 Z2152 98),Z3321⟩,⟨Z524,Z1402,(R u109 Z2357 109),Z3644⟩,⟨Z781,Z1751,Z2627,Z3907⟩,⟨Z962,(R (R Z1984 u47 47) u55 55),(R Z2907 u128 128),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4022,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1021,Z2039,Z2990⟩,⟨⟨Z343,Z4134,Z343,Z343⟩,Z1251,Z2224,Z3439⟩,⟨Z590,(R u94 (R u93 Z1479 93) 94),(R u127 (R u109 Z2424 109) 127),Z3761⟩,⟨Z811,(R u34 Z1801 34),Z2682,(R Z3934 u76 76)⟩⟩,⟨⟨⟨Z173,Z4042,Z173,Z173⟩,(R u94 (R u82 Z1119 82) 94),Z2058,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z403,Z4150,Z403,Z403⟩,(R u82 Z1316 82),Z2261,Z3536⟩,⟨(R u109 (R u93 Z663 93) 109),(R u94 Z1541 94),Z2476,Z3826⟩,⟨(R u82 (R u65 Z864 65) 82),Z1850,Z2755,(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4075,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1180 u95 95),Z2117,(R u61 Z3185 61)⟩,⟨⟨(R u65 Z450 65),Z4166,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1388 u95 95),(R (R u109 Z2325 109) u125 125),Z3616⟩,⟨Z755,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2586 82) 98),Z3874⟩,⟨Z935,(R u98 Z1938 98),Z2872,Z3975⟩⟩,⟨⟨⟨Z315,Z4107,Z315,Z315⟩,Z1212,(R u98 Z2160 98),Z3327⟩,⟨Z531,Z1407,(R u109 Z2362 109),Z3684⟩,⟨Z785,Z1770,Z2643,(R Z3913 u117 117)⟩,⟨Z966,Z2003,(R Z2911 u128 128),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4009,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z983 18),Z2009,(R u61 Z2931 61)⟩,⟨⟨Z329,Z4112,Z329,Z329⟩,Z1217,(R (R Z2196 u47 47) u59 59),Z3339⟩,⟨Z556,Z1425,Z2368,Z3706⟩,⟨Z790,Z1781,Z2652,(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4028,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u93 Z1057 93),Z2044,Z2998⟩,⟨⟨Z349,Z4139,Z349,Z349⟩,(R u93 Z1273 93),Z2232,Z3464⟩,⟨Z645,(R u94 (R u93 Z1528 93) 94),Z2446,Z3774⟩,⟨Z819,(R u34 Z1813 34),Z2694,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z194,Z4047,Z194,Z194⟩,(R (R Z1153 u31 31) u55 55),Z2080,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4155,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u94 (R u82 Z1331 82) 94),(R Z2274 u76 76),Z3559⟩,⟨(R u94 Z711 94),Z1606,(R Z2486 u128 128),Z3847⟩,⟨(R u82 Z902 82),Z1882,Z2794,Z3961⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4081,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1187,(R u34 Z2131 34),(R u94 Z3223 94)⟩,⟨(R Z510 u66 66),Z1394,Z2341,Z3632⟩,⟨(R Z774 u95 95),(R u98 Z1735 98),(R (R Z2616 u55 55) u59 59),Z3897⟩,⟨Z949,(R u98 Z1949 98),(R (R Z2884 u55 55) u64 64),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4013,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z998 82),Z2016,Z2958⟩,⟨⟨Z333,Z4117,Z333,Z333⟩,Z1224,Z2211,Z3375⟩,⟨(R Z560 u76 76),Z1438,Z2381,Z3722⟩,⟨Z794,Z1791,Z2665,(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4032,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1089 18),Z2051,Z3016⟩,⟨⟨Z377,(R Z4143 u117 117),Z377,Z377⟩,Z1285,Z2241,Z3489⟩,⟨(R u93 Z652 93),(R u94 (R u93 Z1533 93) 94),(R (R Z2460 u47 47) u64 64),Z3791⟩,⟨(R Z829 u76 76),(R u98 Z1827 98),(R u61 Z2705 61),Z3944⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4067,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1158,(R u109 Z2096 109),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z424 1),(R Z4159 u117 117),(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1364 u31 31) u59 59),(R u109 Z2309 109),Z3575⟩,⟨Z724,(R (R Z1631 u31 31) u64 64),(R (R Z2539 u97 97) u117 117),Z3858⟩,⟨(R u82 Z909 82),Z1905,(R u127 Z2840 127),Z3966⟩⟩,⟨⟨⟨Z300,Z4095,Z300,Z300⟩,Z1196,(R u98 Z2145 98),Z3317⟩,⟨Z518,Z1399,Z2345,Z3639⟩,⟨Z778,(R u98 Z1742 98),Z2623,Z3903⟩,⟨Z953,(R (R Z1979 u47 47) u55 55),Z2897,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4017,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1010 82),Z2025,(R Z2963 u125 125)⟩,⟨⟨Z340,Z4121,Z340,Z340⟩,Z1228,(R Z2221 u123 123),Z3399⟩,⟨Z574,(R Z1445 u76 76),(R u127 Z2418 127),Z3758⟩,⟨Z805,(R Z1795 u97 97),Z2679,(R Z3929 u76 76)⟩⟩,⟨⟨⟨Z139,Z4038,Z139,Z139⟩,(R u94 (R u82 Z1113 82) 94),Z2055,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z400,Z4147,Z400,Z400⟩,(R u18 Z1297 18),Z2254,Z3500⟩,⟨(R u93 Z658 93),(R u94 Z1538 94),Z2468,Z3800⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),(R u61 Z2718 61),Z3950⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4072,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1176 u95 95),Z2106,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨(R u65 Z446 65),Z4163,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1370,(R u109 Z2320 109),Z3587⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2561 18) 34),Z3864⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1932 98),(R u127 Z2852 127),Z3972⟩⟩,⟨⟨⟨Z309,Z4103,Z309,Z309⟩,Z1202,(R u98 Z2154 98),Z3323⟩,⟨Z525,Z1403,(R u109 Z2358 109),Z3661⟩,⟨Z782,Z1763,Z2633,Z3909⟩,⟨Z963,Z1987,Z2908,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4023,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1023,Z2040,Z2992⟩,⟨⟨Z344,Z4135,Z344,Z344⟩,(R Z1260 u29 29),Z2227,Z3445⟩,⟨Z618,(R u94 (R u93 Z1481 93) 94),(R u127 Z2425 127),Z3762⟩,⟨Z812,(R u34 Z1802 34),Z2690,(R (R Z3935 u76 76) u117 117)⟩⟩,⟨⟨⟨Z174,Z4043,Z174,Z174⟩,(R u94 (R u82 Z1120 82) 94),Z2060,Z3111⟩,⟨⟨Z404,Z4151,Z404,Z404⟩,(R u94 (R u82 Z1319 82) 94),Z2266,Z3539⟩,⟨(R u109 (R u93 Z664 93) 109),(R u94 Z1542 94),Z2479,Z3829⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,Z2756,Z3957⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4076,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1181 u95 95),(R u34 Z2119 34),(R (R Z3203 u30 30) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4167,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1389 u95 95) u123 123),(R (R u109 Z2326 109) u125 125),Z3617⟩,⟨Z757,(R u34 Z1714 34),(R u98 (R u82 Z2587 82) 98),Z3875⟩,⟨Z937,(R u98 Z1942 98),Z2878,(R Z3976 u117 117)⟩⟩,⟨⟨⟨Z317,Z4108,Z317,Z317⟩,Z1213,Z2170,Z3328⟩,⟨Z550,Z1413,(R u109 Z2363 109),Z3686⟩,⟨Z786,Z1777,(R Z2644 u123 123),Z3914⟩,⟨Z967,Z2005,Z2912,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z985 18),Z2010,Z2946⟩,⟨⟨Z330,Z4113,Z330,Z330⟩,Z1218,Z2200,Z3352⟩,⟨Z557,Z1427,Z2369,Z3716⟩,⟨Z791,Z1782,Z2655,(R Z3919 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4029 u117 117),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u93 Z1063 93),Z2045,Z3003⟩,⟨⟨Z350,Z4140,Z350,Z350⟩,(R u93 Z1274 93),Z2233,Z3465⟩,⟨Z646,(R u94 (R u93 Z1529 93) 94),(R (R Z2456 u47 47) u64 64),Z3784⟩,⟨Z823,(R u34 Z1814 34),Z2696,Z3940⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4048,(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R Z1154 u31 31) u55 55),(R Z2089 u45 45),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4156,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u94 (R u82 Z1332 82) 94),(R Z2275 u76 76),Z3560⟩,⟨(R u94 Z713 94),(R (R (R Z1628 u30 30) u31 31) u64 64),Z2488,Z3848⟩,⟨(R u82 Z903 82),(R u109 Z1887 109),(R Z2802 u117 117),Z3962⟩⟩,⟨⟨⟨Z275,Z4085,Z275,Z275⟩,Z1190,(R u34 Z2134 34),(R (R Z3224 u125 125) u128 128)⟩,⟨Z512,Z1395,Z2342,Z3633⟩,⟨(R Z775 u95 95),(R u98 Z1736 98),(R (R Z2619 u55 55) u59 59),Z3899⟩,⟨Z950,(R u98 Z1950 98),Z2888,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4014,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1000 82),Z2019,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z334,Z4118,Z334,Z334⟩,Z1225,(R Z2217 u123 123),Z3380⟩,⟨(R Z561 u76 76),(R Z1441 u76 76),(R u127 (R u109 Z2411 109) 127),Z3724⟩,⟨Z795,Z1792,Z2670,(R Z3925 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4033,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1095 18),Z2052,Z3017⟩,⟨⟨Z378,(R Z4144 u117 117),Z378,Z378⟩,Z1288,Z2242,Z3493⟩,⟨(R u109 (R u93 Z654 93) 109),(R u94 (R u93 Z1534 93) 94),(R Z2461 u64 64),Z3792⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),(R u61 Z2708 61),Z3946⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4068,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1159,(R u109 Z2097 109),(R Z3123 u128 128)⟩,⟨⟨(R u1 Z426 1),(R Z4160 u117 117),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1366 u31 31) u59 59),(R u109 Z2311 109),Z3577⟩,⟨Z735,(R u94 Z1643 94),(R u34 (R u18 Z2551 18) 34),Z3860⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),(R u127 Z2841 127),Z3967⟩⟩,⟨⟨⟨Z302,Z4097,Z302,Z302⟩,Z1197,(R u98 Z2148 98),Z3318⟩,⟨Z519,Z1400,(R Z2354 u45 45),Z3641⟩,⟨Z779,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2624,Z3904⟩,⟨Z960,(R (R Z1982 u47 47) u55 55),Z2901,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4019,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z1011 82),Z2028,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z341,Z4122,Z341,Z341⟩,Z1234,(R Z2222 u123 123),Z3434⟩,⟨Z587,(R Z1446 u76 76),(R u127 (R u109 Z2420 109) 127),Z3759⟩,⟨Z806,(R Z1796 u97 97),Z2680,(R Z3931 u76 76)⟩⟩,⟨⟨⟨Z141,Z4039,Z141,Z141⟩,(R u82 Z1114 82),Z2056,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z401,Z4148,Z401,Z401⟩,(R u18 Z1303 18),Z2255,Z3505⟩,⟨(R u109 Z659 109),(R u94 Z1539 94),Z2472,Z3817⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1839 98),(R u61 Z2720 61),Z3952⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4073,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1177 u95 95),(R u109 Z2109 109),Z3177⟩,⟨⟨(R u65 Z447 65),Z4164,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1375,(R (R u109 Z2323 109) u125 125),Z3613⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2577 82) 98),Z3866⟩,⟨Z917,(R u98 Z1936 98),(R Z2855 u117 117),Z3973⟩⟩,⟨⟨⟨Z310,Z4105,Z310,Z310⟩,Z1210,(R u98 Z2157 98),Z3324⟩,⟨Z529,Z1404,(R u109 Z2359 109),Z3680⟩,⟨Z783,Z1764,(R Z2641 u123 123),Z3911⟩,⟨Z964,Z2000,(R Z2909 u128 128),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4025,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1027,Z2041,Z2994⟩,⟨⟨Z345,(R Z4136 u117 117),Z345,Z345⟩,(R u93 Z1262 93),Z2228,Z3449⟩,⟨Z619,(R u93 Z1490 93),(R u127 Z2427 127),Z3763⟩,⟨Z813,(R u34 Z1803 34),Z2691,(R Z3936 u76 76)⟩⟩,⟨⟨⟨Z186,Z4044,Z186,Z186⟩,Z1129,Z2063,Z3112⟩,⟨⟨Z405,Z4152,Z405,Z405⟩,(R u82 Z1323 82),(R Z2271 u76 76),Z3540⟩,⟨Z671,(R u94 Z1545 94),(R Z2482 u128 128),Z3830⟩,⟨(R u18 Z891 18),Z1855,Z2757,Z3958⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4077,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1182,(R u34 Z2122 34),Z3220⟩,⟨Z471,(R (R Z1390 u95 95) u123 123),(R (R u109 Z2327 109) u125 125),Z3618⟩,⟨Z761,(R u34 Z1715 34),Z2594,Z3881⟩,⟨Z940,(R u98 Z1943 98),(R (R Z2880 u55 55) u64 64),Z3977⟩⟩,⟨⟨⟨Z318,(R Z4109 u117 117),Z318,Z318⟩,Z1214,(R (R Z2191 u47 47) u59 59),Z3333⟩,⟨Z551,Z1420,(R u109 Z2364 109),Z3688⟩,⟨Z787,Z1778,(R Z2645 u123 123),Z3915⟩,⟨Z970,Z2006,(R u61 Z2918 61),Z4006⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
