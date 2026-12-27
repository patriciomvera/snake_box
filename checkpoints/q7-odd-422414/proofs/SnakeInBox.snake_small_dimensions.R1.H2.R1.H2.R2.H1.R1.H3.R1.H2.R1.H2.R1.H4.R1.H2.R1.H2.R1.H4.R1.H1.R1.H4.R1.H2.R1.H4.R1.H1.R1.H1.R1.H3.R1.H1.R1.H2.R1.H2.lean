import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2568379 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 1917034) (lf 141838208024582) (lf 141838208024582)) (lf 58827831877675) (lf 1646729) (lf 130307900154029)) (node (lf 9961593089371192508422) (lf 132503030849681) (lf 1080987069563076752) (lf 8658034801)) (node (lf 31338296188951) (lf 12282290327) (lf 53332287234073) (lf 3522875)) (node (lf 53330676293661) (lf 12953559213) (lf 15705358563) (lf 3408241))) (node (node (node (lf 11208351879) (lf 113262583201856) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 129207314800843) (lf 1666395641519816786)) (node (lf 10035244966473436856328) (lf 63225878470707) (lf 133605361344659) (lf 3449251)) (node (lf 828750302635262088) (lf 101717107974297) (lf 990912328639266970) (lf 3342661)) (node (lf 864779649611399312) (lf 35737953509409) (lf 127558852591782) (lf 3449251))) (node (node (node (lf 2885804043) (lf 131956428636256) (lf 2885804043) (lf 2885804043)) (lf 26941189349415) (lf 1810637) (lf 136905641320661)) (node (lf 14161207443) (lf 3825639475) (lf 14832803989) (lf 3178789)) (node (lf 981886983818403986) (lf 33539064487979) (lf 121510733455517) (lf 3490135)) (node (lf 56628003266567) (lf 1745097) (lf 136904835915945) (lf 102264245534736))) (node (node (lf 24740957921293) (lf 62125695688745) (lf 13893181585) (lf 136905641238713)) (node (lf 47832446984199) (lf 1499191) (lf 118211661586583) (lf 3506479)) (node (lf 103914386186381) (lf 35738222026797) (lf 6376087631) (lf 3342691)) (node (lf 7046832169) (lf 127007083520135) (lf 130307900137643) (lf 113260167282716)))) (node (node (node (node (lf 9799024774) (lf 105564793733166) (lf 9799024774) (lf 9799024774)) (lf 58827831861259) (lf 58829979623499) (lf 1080994218401956012)) (node (lf 113809185431687) (lf 106114751733905) (lf 63228026216531) (lf 8657969217)) (node (lf 48932092846089) (lf 66524279136309) (lf 1794139) (lf 3375425)) (node (lf 53330676293649) (lf 7084401006900703232156) (lf 57731273482311) (lf 3506545))) (node (node (node (lf 13356032135) (lf 131954281152576) (lf 13356032135) (lf 13356032135)) (lf 3288702989) (lf 1053962173398221003) (lf 134706483716307)) (node (lf 1204243) (lf 11289920815357093109778) (lf 1089990970954113170) (lf 3383707)) (node (lf 50031738724379) (lf 136901614297257) (lf 1810525) (lf 3162443)) (node (lf 434217) (lf 11806492703664302850080) (lf 62129454243913) (lf 3416479))) (node (node (node (lf 9597722763) (lf 131957099724906) (lf 9597722763) (lf 9597722763)) (lf 1360113478899417126) (lf 1695823) (lf 16712114389)) (node (lf 7748434236364146507923) (lf 3825639445) (lf 52232775721043) (lf 3309861)) (node (lf 33537319477275) (lf 1414163272303001626) (lf 15101305045) (lf 3490139)) (node (lf 127005338443943) (lf 47834058006599) (lf 1080992019110232232) (lf 126453501706256))) (node (node (lf 112710479093899) (lf 62126769446957) (lf 16175079629) (lf 16712007864)) (node (lf 118207768879251) (lf 30239992635415) (lf 118211594469526) (lf 3309875)) (node (lf 6936696433977169445004) (lf 35738221977629) (lf 12987084341976450695256) (lf 3506535)) (node (lf 12416524455) (lf 127008023044231) (lf 129758144315562) (lf 128653330300956)))) (node (node (node (node (lf 4764852231) (lf 113261912113206) (lf 4764852231) (lf 4764852231)) (lf 102815948431499) (lf 58829979607051) (lf 13577380161132188991536)) (node (lf 783705509597364358) (lf 7084346957107568115856) (lf 120410953392339) (lf 3195139)) (node (lf 101715631349911) (lf 66524279136297) (lf 12765570287955625001034) (lf 3506497)) (node (lf 123705863938201) (lf 1532087) (lf 1612345848116068390) (lf 3424627))) (node (node (node (lf 110511187370119) (lf 126457662455886) (lf 110511187370119) (lf 110511187370119)) (lf 12684992683) (lf 1679437) (lf 134156727763122)) (node (lf 5570224147) (lf 133602810945683) (lf 6241853525) (lf 3490067)) (node (lf 102814874558611) (lf 136901614280857) (lf 53332555767837) (lf 3457359)) (node (lf 1482925) (lf 12953526449) (lf 66528037642313) (lf 3441023))) (node (node (lf 10403045515) (lf 11879702695) (lf 12322848423038629232654) (lf 2039929)) (node (lf 99516339658901) (lf 12685058227) (lf 52232775720983) (lf 3309863)) (node (lf 33537319477269) (lf 12685107371) (lf 15101304989) (lf 3375457)) (node (lf 127005875298439) (lf 56630687883271) (lf 59930565173291) (lf 1245208))) (node (node (lf 918828891648401546) (lf 106114751783085) (lf 15101141137) (lf 16376496348)) (node (lf 118209782145171) (lf 1396146124410372118) (lf 53332287348809) (lf 3473719)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 12987084341976316444704) (lf 3441003)) (node (lf 11879653513) (lf 1646665) (lf 62129722712109) (lf 1490998)))) (node (node (node (node (lf 10134560903) (lf 105565599039546) (lf 10134560903) (lf 10134560903)) (lf 129204361715851) (lf 129206509478091) (lf 16175177905)) (node (lf 1187857) (lf 32439284441139) (lf 133604958691475) (lf 3293443)) (node (lf 720660063086346376) (lf 35737953443865) (lf 121510733439179) (lf 3195205)) (node (lf 106113677861009) (lf 1581121) (lf 127008828350631) (lf 3342709))) (node (node (node (lf 900812294115631238) (lf 123159932829786) (lf 900812294115631238) (lf 900812294115631238)) (lf 12684992653) (lf 6241755149) (lf 66528306159669)) (node (lf 10403094675) (lf 837769598330101906) (lf 14832804051) (lf 3490073)) (node (lf 120409073885339) (lf 136901614182553) (lf 123709890977997) (lf 3342675)) (node (lf 56628003282983) (lf 869298094524989600) (lf 136905372803303) (lf 83572547584016))) (node (node (lf 13624369291) (lf 1450033) (lf 16174932173) (lf 13872528070710125199448)) (node (lf 1237015) (lf 12416622741) (lf 103366625961301253300994070) (lf 3359023)) (node (lf 85837127663781805736280076) (lf 12550824091) (lf 6510338139) (lf 3514795)) (node (lf 3288670247) (lf 118211393167559) (lf 1630362445917274154) (lf 131951596797976))) (node (node (lf 43431850270727) (lf 97318524493969) (lf 1008919579920498832) (lf 134156258083004)) (node (lf 963870386017198226) (lf 12416639143) (lf 66526426882073) (lf 3359035)) (node (lf 35736342732825) (lf 12685107357) (lf 194620672491619) (lf 3244397)) (node (lf 8560118009301034123400) (lf 1646791) (lf 132507057873101) (lf 1753174))))) (node (node (node (node (node (lf 1138823) (lf 1966192) (lf 1138823) (lf 1138823)) (lf 32438747488267) (lf 15638012041) (lf 16175177933)) (node (lf 96216999387275) (lf 106114751766673) (lf 1728595) (lf 8658034785)) (node (lf 48930482233367) (lf 828762948696850582) (lf 66526963769369) (lf 3244349)) (node (lf 35736342700049) (lf 12953559197) (lf 16242229475) (lf 3441009))) (node (node (node (lf 13355835527) (lf 119859653066816) (lf 13355835527) (lf 13355835527)) (lf 3288703019) (lf 120410416439435) (lf 1666395641519816754)) (node (lf 11879456905) (lf 63225610002451) (lf 981902380739747986) (lf 3482023)) (node (lf 1269787) (lf 136901614297269) (lf 120960977617050) (lf 3162439)) (node (lf 1008911880453062800) (lf 11806492703664571351088) (lf 127008761233574) (lf 3539321))) (node (node (node (lf 5033287691) (lf 136354475212896) (lf 5033287691) (lf 5033287691)) (lf 26941189349391) (lf 1941709) (lf 136905641320629)) (node (lf 12013756563) (lf 4094074931) (lf 16443416725) (lf 3195173)) (node (lf 981886983818403978) (lf 33539064422427) (lf 14832853197) (lf 3211609)) (node (lf 56628540137479) (lf 1745101) (lf 136905372803273) (lf 105562780467216))) (node (node (lf 86321394720907) (lf 35737416622097) (lf 16175079631) (lf 16712106216)) (node (lf 10256632912558071889926) (lf 31339772796967) (lf 14430126278) (lf 3522863)) (node (lf 121506572181645) (lf 35738222026781) (lf 6376054863) (lf 3359079)) (node (lf 7046897705) (lf 127008023109831) (lf 129207851638955) (lf 119857237147676)))) (node (node (node (node (lf 1105927) (lf 131953073193006) (lf 1105927) (lf 1105927)) (lf 10994736874783114616842) (lf 58829979639883) (lf 70926084186217)) (node (lf 113811198713999) (lf 132504104607913) (lf 63227757748243) (lf 8657838145)) (node (lf 84628054252200188107210772) (lf 35737953558569) (lf 51133398278219) (lf 3408193)) (node (lf 10625612834976674545680) (lf 1581243) (lf 57731273252903) (lf 3539313))) (node (node (node (lf 13745036271623) (lf 136352327729216) (lf 13745036271623) (lf 13745036271623)) (lf 7315267629) (lf 981897982156300426) (lf 133605898215603)) (node (lf 5570207763) (lf 133602945179827) (lf 1744981) (lf 3211535)) (node (lf 50031738707987) (lf 136901614297241) (lf 53332555817045) (lf 3342667)) (node (lf 160532187676712) (lf 12953559225) (lf 62129454243881) (lf 3359103))) (node (node (node (lf 10403029131) (lf 136355548954736) (lf 10403029131) (lf 10403029131)) (lf 1360113478899417102) (lf 1504253957890457670) (lf 16712114357)) (node (lf 10182981059645284720658) (lf 7852204085) (lf 48934106587207) (lf 3326245)) (node (lf 51129505521691) (lf 1414163272302936090) (lf 123709890928797) (lf 3539291)) (node (lf 127005875314855) (lf 56630687948871) (lf 1117020816129196200) (lf 128652524994576))) (node (node (lf 95118293082253) (lf 62125695672337) (lf 15101173905) (lf 16443613405)) (node (lf 100615582834823) (lf 1396146674501828646) (lf 14430027926) (lf 3359031)) (node (lf 8117288054694580748428) (lf 11658617006051033448476) (lf 106390194929471084095537184) (lf 3309929)) (node (lf 11342766217) (lf 963883583378350214) (lf 129207784521898) (lf 131951865233436)))) (node (node (node (node (lf 2617434119) (lf 128655075131446) (lf 2617434119) (lf 2617434119)) (lf 129205167038635) (lf 12175328513094859710474) (lf 1657395039200706608)) (node (lf 927820697673220230) (lf 8855234388183685070992) (lf 133605092925651) (lf 3227907)) (node (lf 101715094462601) (lf 66524279136281) (lf 12765570287955625000986) (lf 3522881)) (node (lf 106113677893777) (lf 1532079) (lf 1612345298024710182) (lf 3506547))) (node (node (node (lf 92919001391241) (lf 131955220676686) (lf 92919001391241) (lf 92919001391241)) (lf 15906218155) (lf 6241755211) (lf 133605831098546)) (node (lf 3422773267) (lf 133603213631667) (lf 7852466261) (lf 3277077)) (node (lf 120407060603027) (lf 106115288604825) (lf 53332555702301) (lf 3490127)) (node (lf 12081004712) (lf 12953526433) (lf 66528037642281) (lf 3473791))) (node (node (lf 11476787339) (lf 97318524477583) (lf 13893198023) (lf 66528306077753)) (node (lf 117108525703317) (lf 12148170901) (lf 48934106488855) (lf 3162411)) (node (lf 51131384602653) (lf 12685107355) (lf 14832803997) (lf 3440993)) (node (lf 819750800968704134) (lf 12027664488512367419398) (lf 59930564976683) (lf 100065759117336))) (node (node (lf 918828892453707914) (lf 97318524526737) (lf 16174882961) (lf 16376496316)) (node (lf 118209782145159) (lf 12416639155) (lf 66526963769431) (lf 3506487)) (node (lf 8117414157133615890572) (lf 12685107381) (lf 15101296800) (lf 3457387)) (node (lf 15637815465) (lf 5973286983) (lf 1639370194860736556) (lf 1523770)))) (node (node (node (node (lf 11208302727) (lf 119859250413626) (lf 11208302727) (lf 11208302727)) (lf 129205167022219) (lf 113813212455051) (lf 132506990739632)) (node (lf 26940249612303) (lf 63225610018867) (lf 133605361377491) (lf 3326211)) (node (lf 828750302635278484) (lf 66524816023593) (lf 121510733439131) (lf 3227973)) (node (lf 123705863905425) (lf 35738222010417) (lf 127558852821190) (lf 3252619))) (node (node (node (lf 900812294652502150) (lf 126458467762266) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906349229) (lf 1679563) (lf 1675403390463148084)) (node (lf 14161191059) (lf 1089971177462849682) (lf 16443416787) (lf 3244315)) (node (lf 120409073868947) (lf 7084382990303170461848) (lf 15101305051) (lf 3359063)) (node (lf 56628540153895) (lf 630857) (lf 132506789404873) (lf 1179664))) (node (node (lf 13624500363) (lf 35737416622125) (lf 13893214353) (lf 13872528070710125199416)) (node (lf 30238247673875) (lf 16443187381) (lf 12617996333166656897046) (lf 3408175)) (node (lf 103914654638235) (lf 846779546229620890) (lf 6510338135) (lf 3539297)) (node (lf 3825541159) (lf 127007486189767) (lf 1630361895557480490) (lf 136349643374616))) (node (node (lf 43433863553039) (lf 132503030849705) (lf 1080977173958426768) (lf 134156258083004)) (node (lf 963870386017198214) (lf 12416639127) (lf 66526963769429) (lf 3391803)) (node (lf 53328528777241) (lf 106115557138589) (lf 194621209362531) (lf 3342701)) (node (lf 1400875) (lf 15638012103) (lf 132507057873069) (lf 1785946))))) (node (node (node (node (node (lf 1204359) (lf 1982578) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 1663051) (lf 16175177901)) (node (lf 113809185431691) (lf 132504104607917) (lf 63227757764691) (lf 8658034753)) (node (lf 48932092846103) (lf 1515577) (lf 103972048106303450790821912) (lf 3277117)) (node (lf 53328528744465) (lf 12685058205) (lf 16242262243) (lf 3457393))) (node (node (node (lf 11208417415) (lf 123158187999296) (lf 11208417415) (lf 11208417415)) (lf 4094009387) (lf 129206509461643) (lf 1666395641519685682)) (node (lf 11879587985) (lf 63225878437907) (lf 1089988771796639890) (lf 3514795)) (node (lf 32437539397651) (lf 136902151184567) (lf 120960977551514) (lf 3211591)) (node (lf 1008911880453030032) (lf 11806492703664571351072) (lf 1908841) (lf 3187075))) (node (node (node (lf 2885902347) (lf 128658296356966) (lf 2885902347) (lf 2885902347)) (lf 26941189316623) (lf 1679501) (lf 16443662549)) (node (lf 14161240211) (lf 7852171315) (lf 1098999269653364884) (lf 3227941)) (node (lf 981886983751221386) (lf 32439015923739) (lf 121510733389981) (lf 3359067)) (node (lf 10847144907794660253702) (lf 14228750536) (lf 136905372803241) (lf 119856431841296))) (node (node (lf 95117487743115) (lf 62126769446959) (lf 15101190289) (lf 136905574121656)) (node (lf 10256777027746147745798) (lf 31339772796951) (lf 118211594469526) (lf 3162419)) (node (lf 121508719730837) (lf 33539064504349) (lf 1843297) (lf 3424615)) (node (lf 7046766601) (lf 118211393151111) (lf 129758144512202) (lf 123155772080156)))) (node (node (node (node (lf 1543626759) (lf 102266795671606) (lf 1543626759) (lf 1543626759)) (lf 10994736881380184383498) (lf 50033081278475) (lf 62129722695729)) (node (lf 113811198697611) (lf 132503030800529) (lf 63228026183699) (lf 3162371)) (node (lf 84122774184073) (lf 35737953558553) (lf 51133398278171) (lf 3440961)) (node (lf 88521223381137) (lf 1581239) (lf 1612345848116297798) (lf 3359091))) (node (node (node (lf 84122371432583) (lf 119860592590926) (lf 84122371432583) (lf 84122371432583)) (lf 7315365933) (lf 1053955576194228362) (lf 134156727894226)) (node (lf 1812127763) (lf 102816485367955) (lf 5973385299) (lf 3244303)) (node (lf 50031738707979) (lf 106115288703129) (lf 53332555817037) (lf 3359055)) (node (lf 1417385) (lf 12953559217) (lf 66527500755017) (lf 3383707))) (node (node (lf 11476770955) (lf 1360113478899384334) (lf 1504253957890457614) (lf 16443416757)) (node (lf 86321931657363) (lf 7852236853) (lf 48934106587159) (lf 3162407)) (node (lf 51129237069845) (lf 1414162721943142426) (lf 15101305037) (lf 3244381)) (node (lf 127004935774343) (lf 47834057990151) (lf 1117024664621220008) (lf 131951059927056))) (node (node (lf 112710479126669) (lf 62126769446953) (lf 16174915729) (lf 16443482301)) (node (lf 118207768879239) (lf 1396146674501828630) (lf 118211594469526) (lf 3408183)) (node (lf 8117414157133615939732) (lf 11658630518499183001628) (lf 12987084341976450695200) (lf 3342697)) (node (lf 15637749927) (lf 1035941177416278150) (lf 1941613) (lf 136349911810076)))) (node (node (node (node (lf 4764917767) (lf 131953610063926) (lf 4764917767) (lf 4764917767)) (lf 129204227498123) (lf 12175328519691929477130) (lf 1657395039200673840)) (node (lf 927837190414786698) (lf 8855301943827363070096) (lf 118211795902611) (lf 3260675)) (node (lf 101715094446217) (lf 35737953542169) (lf 12765570287955624935450) (lf 3547567)) (node (lf 123705863938193) (lf 1499311) (lf 128108608643271) (lf 3539315))) (node (node (node (lf 110511187435657) (lf 136353267253326) (lf 110511187435657) (lf 110511187435657)) (lf 12685025453) (lf 7315497035) (lf 2007157)) (node (lf 82814444134824463330082835) (lf 133602945163411) (lf 5973385237) (lf 3162391)) (node (lf 102814874558603) (lf 136902151184553) (lf 12839352759550854397980) (lf 3539279)) (node (lf 1368103) (lf 12953460897) (lf 13282196222757367775272) (lf 3506559))) (node (node (lf 13624270987) (lf 11745452175) (lf 113813011087502) (lf 66528305946681)) (node (lf 954862087250813074) (lf 16443154611) (lf 52232641470487) (lf 3244331)) (node (lf 51131384569877) (lf 103916399648923) (lf 14832738461) (lf 3473761)) (node (lf 1035923583082487942) (lf 12027736546106405347334) (lf 1630362445917470794) (lf 105563317338136))) (node (node (lf 1171471) (lf 132503030849709) (lf 16175079569) (lf 16376365244)) (node (lf 819738705199775878) (lf 101717107957927) (lf 53332287348761) (lf 3522871)) (node (lf 1318945) (lf 103916399599773) (lf 1859683) (lf 3506539)) (node (lf 15637881001) (lf 7047028807) (lf 1639371844329504812) (lf 1572928)))) (node (node (node (node (lf 13355786375) (lf 126456320278586) (lf 13355786375) (lf 13355786375)) (lf 837765199746654346) (lf 129207314784459) (lf 1990771)) (node (lf 10035244966473436872716) (lf 63225475784723) (lf 120410953375891) (lf 3350935)) (node (lf 828746454143238280) (lf 66524816023577) (lf 120410684874907) (lf 3260741)) (node (lf 123708011454617) (lf 35738222010401) (lf 127558852821158) (lf 3375481))) (node (node (node (lf 1138699) (lf 136354072559706) (lf 1138699) (lf 1138699)) (lf 8707709976289488486540) (lf 14832738507) (lf 1675405039931916340)) (node (lf 10403111059) (lf 1089973376486105234) (lf 14295916693) (lf 3522845)) (node (lf 120409073868939) (lf 9150449853405433594024) (lf 123709890977949) (lf 3424599)) (node (lf 30239724199943) (lf 178126521466952) (lf 132506789404841) (lf 95667175669776))) (node (node (lf 7453250302387237781643) (lf 62125695688749) (lf 15101190345) (lf 13872528070710125068344)) (node (lf 47832447000599) (lf 16443220149) (lf 12617996333166656798742) (lf 3440943)) (node (lf 103914386186389) (lf 1548349) (lf 6510338127) (lf 3162467)) (node (lf 7046766631) (lf 127008023060679) (lf 130307900334283) (lf 1277980))) (node (node (lf 43433863536651) (lf 106114751783057) (lf 1080987069697327248) (lf 1056863)) (node (lf 963870385950048390) (lf 101717107859607) (lf 53332287332377) (lf 3440955)) (node (lf 35736342732817) (lf 12953559221) (lf 194621209395299) (lf 3285391)) (node (lf 32438747504683) (lf 13490512009) (lf 15906726093) (lf 1835104))))) (node (node (node (node (node (lf 1204363) (lf 2031736) (lf 1204363) (lf 1204363)) (lf 58827026554891) (lf 50033081294923) (lf 15906480301)) (node (lf 96216999387271) (lf 132503030833297) (lf 63227623530515) (lf 8657969249)) (node (lf 48932092846101) (lf 35737953558581) (lf 103972048137830297449857048) (lf 3350935)) (node (lf 53330676293657) (lf 12684992669) (lf 1892455) (lf 3482023))) (node (node (node (lf 13355901063) (lf 126456722931776) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 129207314768011) (lf 1666395090623021106)) (node (lf 6493974569610265067656) (lf 11289920813158069854226) (lf 1089990970819895442) (lf 3547567)) (node (lf 32437539397643) (lf 101717107875993) (lf 120410617757850) (lf 3342663)) (node (lf 368681) (lf 11806492703664571285536) (lf 66528037642343) (lf 3219847))) (node (node (node (lf 5033385995) (lf 131956831289446) (lf 5033385995) (lf 5033385995)) (lf 25841409253391) (lf 15906611405) (lf 16443662517)) (node (lf 14161436819) (lf 4094107701) (lf 1761367) (lf 3260709)) (node (lf 1286173) (lf 1414163272303001642) (lf 14832853149) (lf 3391835)) (node (lf 10847144912192706764806) (lf 1630279) (lf 136904835670185) (lf 123154966773776))) (node (node (lf 95118293049483) (lf 62125695688721) (lf 16174932113) (lf 16712106168)) (node (lf 100615582834835) (lf 31339772698647) (lf 14430126230) (lf 3277107)) (node (lf 121508719730829) (lf 33539064438813) (lf 53332555800609) (lf 3457383)) (node (lf 11879653543) (lf 127007486173319) (lf 129758144512170) (lf 126454307012636)))) (node (node (node (node (lf 2617368583) (lf 105565330604086) (lf 2617368583) (lf 2617368583)) (lf 129204361732267) (lf 58829174300683) (lf 1657395039200706664)) (node (lf 113811198697607) (lf 132504104607889) (lf 12470512453668838203410) (lf 3187075)) (node (lf 101715094462613) (lf 66524816023607) (lf 51133398212635) (lf 3473729)) (node (lf 106113677893785) (lf 1581231) (lf 1612345848116297766) (lf 3391859))) (node (node (node (lf 92919001325703) (lf 123159127523406) (lf 92919001325703) (lf 92919001325703)) (lf 11879686315) (lf 1053962173263995018) (lf 134156727894194)) (node (lf 3422740499) (lf 133603213615283) (lf 7852433491) (lf 3490065)) (node (lf 10404368996933625331722) (lf 136902151184565) (lf 53332555816989) (lf 3408207)) (node (lf 1482921) (lf 12953559201) (lf 66527500754985) (lf 3408255))) (node (node (lf 13624254603) (lf 1360112928808026126) (lf 1504253957890424846) (lf 1117027414004367540)) (node (lf 117108257235091) (lf 12416622771) (lf 52232775721031) (lf 3211559)) (node (lf 51131384569883) (lf 12685107379) (lf 123709890863261) (lf 3318163)) (node (lf 127005338427527) (lf 56630151012359) (lf 1925227) (lf 136349106503696))) (node (node (lf 112711552966797) (lf 62126769446929) (lf 16175079625) (lf 15906611389)) (node (lf 118209782161559) (lf 1396146674501730326) (lf 53332287348821) (lf 3424567)) (node (lf 8117414157133615939724) (lf 12953559227) (lf 12987084341976450662432) (lf 3391851)) (node (lf 12416589993) (lf 1035945575462789254) (lf 62129722712141) (lf 1425454)))) (node (node (node (node (lf 4765048839) (lf 136351656640566) (lf 4765048839) (lf 4765048839)) (lf 102816082649227) (lf 120410416455883) (lf 16175177961)) (node (lf 927837190414786694) (lf 1466419) (lf 133605361361107) (lf 3285391)) (node (lf 6789122479188201341064) (lf 66524816023605) (lf 12765570287405265141786) (lf 3178821)) (node (lf 123708011454621) (lf 105565600006318) (lf 128108608643239) (lf 3277173))) (node (node (node (lf 110512261243017) (lf 119861129461846) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 7315628109) (lf 66528306159701)) (node (lf 10134659219) (lf 133603213598867) (lf 7852499029) (lf 3277079)) (node (lf 120407060603019) (lf 136902151184537) (lf 123709890978005) (lf 3162451)) (node (lf 30239724216359) (lf 106115288670369) (lf 13282196226605859799080) (lf 3539327))) (node (node (lf 11476885643) (lf 792729753094504590) (lf 15101190349) (lf 66527500640313)) (node (lf 954862087519248530) (lf 12685090997) (lf 12617996333166656897094) (lf 3309867)) (node (lf 85837127663781805736280084) (lf 12550824107) (lf 8265136760400524181660) (lf 3490145)) (node (lf 1035927981128999046) (lf 12027736550504451858438) (lf 1630362445917470762) (lf 123155503644696))) (node (node (lf 25839664226311) (lf 106114751783081) (lf 1080987069697327304) (lf 15839494332)) (node (lf 963853893275631750) (lf 101717107957911) (lf 66526426882121) (lf 3211577)) (node (lf 18143888220177) (lf 12685107373) (lf 63229100089443) (lf 3178861)) (node (lf 15637749897) (lf 7047159881) (lf 16175177963) (lf 1687630)))) (node (node (node (node (lf 10134610055) (lf 131953878499386) (lf 10134610055) (lf 10134610055)) (lf 1053937981860438154) (lf 120410282221707) (lf 63228563054643)) (node (lf 10035244966473436872712) (lf 32439284424723) (lf 133605092909203) (lf 3416479)) (node (lf 828750302635278472) (lf 94300641405253634983526424) (lf 120960977617098) (lf 3293509)) (node (lf 123708011454609) (lf 35738221944865) (lf 1044962122311188646) (lf 3424633))) (node (node (node (lf 1812062219) (lf 128657893703776) (lf 1812062219) (lf 1812062219)) (lf 1433647) (lf 15906480331) (lf 16712114419)) (node (lf 12013723795) (lf 1482805) (lf 16443482325) (lf 3293473)) (node (lf 837755303000948874) (lf 1531963) (lf 14832853205) (lf 3473751)) (node (lf 56628540203047) (lf 1679561) (lf 136904835915977) (lf 100065222246416))) (node (node (lf 15944059559947) (lf 35737416622121) (lf 16174932169) (lf 13872528070709319761976)) (node (lf 47832446984211) (lf 16443154581) (lf 12617996332616565440534) (lf 3457327)) (node (lf 121506572230805) (lf 35738222026805) (lf 6376087639) (lf 3309923)) (node (lf 3825606697) (lf 118210990497927) (lf 130307900334251) (lf 105563585773596))) (node (node (lf 43433863536647) (lf 132504104607919) (lf 1080987069697294480) (lf 25636634718)) (node (lf 1253401) (lf 12282388631) (lf 66526963769417) (lf 3506491)) (node (lf 53328528777233) (lf 106115557073053) (lf 133606435250403) (lf 3375473)) (node (lf 58827026571307) (lf 1908937) (lf 15906726061) (lf 1884262))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2022426c49b09c5 0x1f0a404c26704de 0x1ef640487bd04ca 0x1152404c55d0895) (w 0x3b4004484f87f2 0x214e3de861490a3 0x1b7242ac7ad0ec5 0x215e3b286dd8f42)) (q (w 0x24242cc7ad0e11 0x1a9c389485b80a6 0x201c28187d08e27 0x217e3d0879e90bb) (w 0x1e843c148618e1a 0x9bc1d448638f3e 0x219e2bf859a90cb 0x1b62434c49f0011))) (q (q (w 0x1e843a9486b8f5a 0x1e7e2b787538f3e 0x22436c5a70cb1 0x1eac33f486f803e) (w 0x1eb43ce48718d52 0x21d63d6875090e7 0x1d4443bc7ad0f55 0x21ee2b788798cfe)) (q (w 0x1be243ec8550f39 0x1d3c36446f98f5a 0x21fe1de81ab0e3e 0x164c3b3c6a30ecd) (w 0x21de43b879c9103 0x1b62441c86d0cfe 0x21cc37546d990b2 0x1154029886e90e7)))) (q (q (q (w 0x221e210851e910b 0x1732444c3ff0b99 0x1eb43bf488b83da 0xf12447c7ab111b) (w 0x1de2448c45b08c2 0xef42f9871b0f36 0x1abe3ac86ae9127 0x1dfa44ac1bf0491)) (q (w 0x9941d4489790d6 0x226e3da867e9133 0x214a44ec0ed09d5 0x15643fd48538b4e) (w 0x814125489f8ffa 0x1fbc451c7f31143 0x195e32b8614914b 0x1d443bf83a90ade))) (q (q (w 0xadc00448a78e12 0x1b963d286e49153 0x22ae0d582a70d82 0x13aa456c30f05d5) (w 0x22343b148af87f2 0xfb422c83c48ec7 0xb3c15c48b187f2 0x8c411986729167)) (q (w 0x22de37c8708916b 0x5ba45cc5f70bd1 0x18fc31848bb8706 0x22fe2fb85e4917b) (w 0x1fba460c32d0365 0xe0c3fa48c3871e 0x231e3ac8756918b 0x232e2b688c98e22))))) (q (q (q (q (w 0x1cca398c7870e61 0x233637087338eb2 0x1fea350c6a10ddd 0x4dc00448cf8abe) (w 0x1d12469c13311a3 0x23563a887458f5a 0x1bea37fc6a50dfd 0x1bfc3a446fb8f52)) (q (w 0x1acc3be86c68dff 0x1ff2065c0cb0356 0x1a7439046b38ada 0xf1246bc6cb077a) (w 0x15342a488d988ba 0x236246ec57311b7 0x1ec433f48d98a72 0x15342a483c48f63))) (q (q (w 0x238619988c091bf 0x238e2a184170a49 0x15ca472c4a10011 0x1a8c36f48e78a76) (w 0x50c003814091d3 0x50e22b83c48283 0x23ae3fb85630ff1 0xbba375c7ad0dd5)) (q (w 0x1bac38448ed90e6 0x1c62478c2ef11df 0x23ce1de87430f4e 0x1cea39ec7a10e79) (w 0x23d63ce873b8f5a 0x23de30a86a70f15 0x19fc36f87870f65 0x1b8a47cc24d0dbf)))) (q (q (q (w 0x150c1e248fb8d4e 0x23fe39d875091fb 0x6ac37b87a70d85 0x1a943ab856c8def) (w 0xaa434b86e68d4b 0x1c5c1de46978d8e 0x240619981b28dcf 0x1a760d5869d0d95)) (q (w 0x1ff2365c63f0ccd 0x127427349038ab6 0x241e37d86ec920b 0x179a484c63f0c5d) (w 0x1eb4396490b8afe 0x243623788de8f5b 0x201a487c7a90e8d 0x198a488c7f50d0a))) (q (q (w 0x1a2441549138c7e 0x1a0c40349158d02 0x1a1c42149178ffa 0x1a0c41549198d02) (w 0x1a14421491b904a 0x168248dc91b0d16 0x1bba48ec1c90b7a 0x13743fc46dd8dba)) (q (w 0x233e46787f88ddf 0x1eaa48fc4230a3d 0x216633f83a710b2 0x1852490c5a70b21) (w 0x1bdc18f47638ec6 0x1bde48187f8863f 0x2014481c5771001 0x24962a2816a9247)))))) (q (q (q (q (q (w 0x172a493c49509cd 0x1ed22e5c61b07fe 0x1a0c42547b58eb2 0x1e1248cc9191082) (w 0x8ec2f449298d46 0xf0c240492b8462 0x98c1d4492d8782 0x24c63d08790925f)) (q (w 0x14c05346fd8dfa 0x12442724933809a 0x24de0428008926b 0x12441e249398112) (w 0x24f63d486ec9277 0x1e7432f493f8f1e 0x250e3d2868c9283 0x25160d580010d82))) (q (q (w 0x19724a3c1ff040e 0x1ea43c746378c6e 0x197426882ec9293 0x1aa434f879d0dda) (w 0x134633e878d0f1e 0x132417688730cb9 0x19f4268862509aa 0x1346102824e8993)) (q (w 0x135612586d9074d 0x1a36347868d0001 0x197a1f7c3f907dd 0x1152347c2ef10e6) (w 0x1ea436d43ef87de 0xc3418787da8d3f 0x1b6622f83c48d53 0x1c023c6c0bd0011)))) (q (q (q (w 0x6fc2c946a78d4e 0x15c02c85ea8e03 0x252e210845490e7 0x17aa4a6c93f0c49) (w 0xea24a7c05300aa 0x99c30a4951861e 0x197a4aac67d12a7 0x17dc2f349578b4e)) (q (w 0x1cb6446872c92b3 0x1fda351c6a30e1d 0x1084446c7fd0aba 0x18d4338495b913e) (w 0x1a8e351878492bb 0x18d43c2c35d0ce9 0x25862fb867092bf 0x23f24b1c30f0fe9))) (q (q (w 0x259628f88fd8a7e 0x1e3a4b3c0e909c9 0x17b44ae478f8d3e 0x18d433a49698c42) (w 0x148a4b6c52912d7 0x1e1c3b9413b8276 0x19dc16e86708ee7 0x19c416e864e8f0f)) (q (w 0xa841a4496f8cee 0x25ce10285d892e3 0x1bb43d4c7a90edd 0x25de16882b892eb) (w 0x19da4bcc4bb0949 0x25f61ae897b8bda 0x176c3c887a10ee1 0x1a9c1a347718c42))))) (q (q (q (q (w 0x255444b824a8f23 0x1a7c3b7489784ce 0x1dbe0df82ea8d3f 0x1cda4bfc4bf0ced) (w 0x1e9439447378f4a 0x236629b88d88e53 0x108429349818ae6 0x219633e88649307)) (q (w 0x1f324c2c6490ce9 0x9943e6c80b04c6 0x1ef43e6480b847e 0x255e33e89568f9b) (w 0x13aa4c3c3131055 0x1e843b2498987b2 0x1e861f184548ecb 0xf124c5c3d90789))) (q (q (w 0x6c414a498d8a72 0x263e1f284ec852b 0x1b7617786dd0491 0xf123a3c93d0e8d) (w 0x14dc4c6493d8972 0x264622984e2931b 0x198a4b4c9690ba9 0x169433449938c6a)) (q (w 0x199c0fa85c8932b 0x1dcc2ec49978cc6 0x50e22e81429333 0x1b8a4cdc8e90495) (w 0x250c38b46e391ee 0x251238bc3bd0002 0x163a14cc299053e 0x1d8e2d381bf0ec6)))) (q (q (q (w 0x23de033837f02d1 0x15ca3b1c67d0ec5 0xf124a1c4e70972 0xffc1e2499d88de) (w 0x26862ba862e933f 0x1e224d1c4410ae5 0x126c27347898eb2 0x150c20e8524934b)) (q (w 0x26a625f862c934f 0x19d24d5c4970a46 0x7d433349ad8a76 0x23bc1d449af8cc6) (w 0x1a5c0d548ef85da 0x3c407980088d2f 0xace15986329363 0x19724d9c5990b05))) (q (q (w 0x15aa43bc67f10ee 0x243c3d7487990f2 0x26de33f8511136b 0xa84289874705d9) (w 0x103438b47478912 0xfe42d04407880e 0x164216440d87fe 0x11ea216c5230a3e)) (q (w 0xf0c1e08573032a 0x26ee145861a9373 0x26f626e88ff0add 0x226a4cec4691339) (w 0x197a4dfc7490eb2 0x1e7e2d385030f3e 0x15aa276c3e309d9 0x1caa4e0c51311aa))))))) (q (q (q (q (q (q (w 0x4209869b0e0e 0x1cae2fe85e48827 0x1e243ab49c38832 0x1e262d4860e8eaf) (w 0x235e0d584b311ad 0x7524e2c3350365 0x1ed43a049c783ce 0x1ebc33f47b58cfe)) (q (w 0x2726119821c8f5f 0x45a390c7210779 0x2fc07a49cb805a 0x273e0ce88dc939b) (w 0x15a24e8c6170cc5 0x1d023d5c7ab10ea 0x86c45447418eb2 0x274e35387b690eb))) (q (q (w 0x224eac67f069a 0x1c5437a49d7884a 0x19fc17687b70deb 0x276e06e831313b3) (w 0x2776271802709cd 0x263c1f2801f08a9 0x27741f684e2931f 0x223e447867e93bf)) (q (w 0x19a24f0c5a70b19 0x278e2e0859d03d2 0x16724f2c2f30c5d 0xef24f3c5c10396) (w 0xa41f5471b8e36 0x168a4f4c59b0b3a 0x198a445c59b1116 0x18fc33849eb8b72)))) (q (q (q (w 0x27be1e384e893db 0x27c620e85390a3d 0x224a38fc71f0779 0x1d4c32c49f38456) (w 0x1eae3d5867e8ea7 0x149a3a4c7590e91 0x274c33f49f5827a 0x27de06984c493a7)) (q (w 0x10aa4fcc53f0ce1 0x27ee2f385e500b6 0x19c24e9c9d30691 0x27fe32289fd8a92) (w 0x26d633f89b50a25 0x112a500c537110d 0xf2c4044a038796 0x281e1f184e2940b))) (q (q (w 0x199a504c30d0751 0xe643e64a0b864a 0x21b6340886c8f9b 0x15ba493c0e9124d) (w 0x152c4dc4a0d8d0e 0x26f62ad89bc9373 0x1e7a4e0c5591381 0x1a14453479f8d06)) (q (w 0x283e1ca87ee914f 0x234cc6990001 0x1a44000469b8d36 0x1a4e34980008d23) (w 0x2d2000c6950001 0x1b040d540b58d62 0x1ac636181aa8d2b 0x6aa360c6c50355))))) (q (q (q (q (w 0x1b240d546c38d8e 0x1b1638c83bc8357 0x19fa1dec71d0779 0x1ecc33f46c78f6e) (w 0x1ae63ac86b88cff 0x1af205ac7590169 0x1e943ae46bd8e2a 0x1c563d287228d93)) (q (w 0x1b3235ac7a50d69 0x1e9436946cd8f4a 0x1a463d386908da7 0x1b12358c7a70d61) (w 0x1e6c34946c58f4e 0x1b063cd86c08d27 0x238cc79b0e35 0x1df436140018efa))) (q (q (w 0xef63be83bc8d87 0x1a6235fc74f0d7d 0x1d3c38f46998e9e 0x1a6e383869a8e37) (w 0x1d1a383c68110a5 0x74415c471d8abe 0x1c8e2058a028e3f 0x75217bc2f71165)) (q (w 0xd8c1d247478036 0x16b42d7887e8e9f 0x1d6643887088b5b 0x6ca3aec6a30c25) (w 0x26a23bec2850516 0x12ec319479b8972 0x8ec30447a58c5e 0x1ece4fe87a78cea)))) (q (q (q (w 0x1c5a3dbc7bd0c25 0x128a429c3cd0792 0x1a6c3b049a9818e 0xe9a501c57b13fb) (w 0x1d641d4475d8eba 0x284e24186309423 0xa5c4d04a15852e 0x285e1b786769343)) (q (w 0x286609184830a45 0xe9250dc43b0a3d 0xcbc4e24a1d8e26 0x287e3ac83a4938b) (w 0x19d2510c4bb0ce9 0x37426d4a2386f2 0xf341e48406944b 0x1dae38d876a8793))) (q (q (w 0x15e2513c5f713f5 0x27743c64a2993fa 0xdec0d94a2b89ce 0x28be16b81b2945b) (w 0x19243d3c7a70ce1 0x28ce32486709463 0x28d61d486a30c29 0x35216ec2dd0ced)) (q (w 0x28de0b9816f0172 0x144251cc44312dd 0x102c4db4a3b8816 0xf5e00883d6936f) (w 0x28f62a985550789 0x15d43134a3f8cee 0x191424989f69483 0x291634e877a9487)))))) (q (q (q (q (q (w 0x291e14682870365 0x129a524c1870749 0x292e27584e30182 0x16ee1ee85bb0b35) (w 0x186a526c3dd0b35 0xf5c2254a4f87fe 0x15fc2f243d7889a 0x1914249862c94a3)) (q (w 0x295607784ea94a7 0x18ba52bc3dd0b41 0x10cc2254a598c8e 0x10c006869a94b7) (w 0x1ce452ec44f0896 0x135c26e80b1091e 0x297e1c281b28e73 0x14d638c874d0a69))) (q (q (w 0x113c22580430829 0x185421b89f2882b 0x13aa3a6c5a70c1e 0x10cc2ea4a61878e) (w 0xa3c1dc4a63886e 0x1db634e876c94cb 0x1492533c3dd09c5 0x7e2534c13d084e)) (q (w 0x101422641f98066 0x168c1fd859c94d7 0x29be1a9867694db 0x15fc528843d13f5) (w 0x29ce1f484ea94e3 0x138a53ac3df0789 0xa5c1764a7787f2 0x29ee314867294f3)))) (q (q (q (w 0x2253ec7090751 0x29ec4fd4a7f81d2 0x149406284a494f7 0x14e420e89f11503) (w 0xf2c26b4a838786 0xf041fc8a4a950b 0xf041ee8a4a950f 0x2a2e24186249513)) (q (w 0x47c09080b701ad 0x2a361bb81b2816f 0x2a3e43b895f0749 0x15062a285410789) (w 0x1b5636086d50415 0x105620a87290dcd 0x74a352c6a51135 0x10144b447298052))) (q (q (w 0x25a629185250906 0x1ca62ce87290b35 0x199a548c3dd09d5 0xbe43944a93860a) (w 0xbe62ce89e30cd2 0x17ac30080570439 0x16fc2cd4a958bca 0x29362df8a4c952f)) (q (w 0x147a54cc0f314e5 0x24ac33b4a819502 0xce40d94a9b8bfe 0x2a7e2fe83c4953b) (w 0x148a550c3370cd1 0xe0c33b4aa38266 0x1992553c5ed154b 0x1caa554c64b0646))))) (q (q (q (q (w 0xdcc33a472b883a 0x29ba556c64b1557 0x18824d3c9a70bfa 0x166a557c7b11262) (w 0x278c0d94ab18b4a 0x17fc1c386769567 0x2ade1948668956b 0x171430d81ef0cd1)) (q (w 0xcc08f4ab98bee 0x6ca55ec3391577 0xe1c0d94abf8c96 0x12245424ac1870a) (w 0x24c43d84a858f6a 0x2b164d781b29587 0x27b2563c4a10c65 0x8ec33a4ac991fa))) (q (q (w 0x111c21f851e9597 0x28b61bf8a2c959b 0x199a567c4410789 0xabc3184ad18656) (w 0x1ac0534ad38c86 0x19cc1bc855695ab 0x19ca56bc63f13da 0x26a43174ad98c0a)) (q (w 0xf8c2cd49a98c5a 0x2b7620b8a8095b7 0xf5256fc4190789 0x1a6c20987270776) (w 0x144c00a8047015a 0x104e26d84d70a22 0x1c9e1e08649132d 0xf12570c08508a9)))) (q (q (q (w 0x19241e24ae38976 0x2b9e2ff867295cb 0x2ba625f84bb110d 0xf12512c4f51449) (w 0xf0c56e4a319462 0x23f451983c495d7 0x2a761988a9c9467 0xf52576c5410a49)) (q (w 0x2bbe26d84d7002a 0x2bc61e285fd12dd 0x292a209c4890825 0x322579c3c107b2) (w 0x1c941e94af5819e 0xf4e2c786c5002e 0xe04392c37d0365 0x2be61e0855695ef))) (q (q (w 0x16be2d781bb0b1d 0xf1257dc3830ce9 0x16942d04afd8932 0x127c07884e695ff) (w 0x1b6622c86d89603 0x18c2581c5bd1375 0x10f449e4b058c6a 0x1cec3a28412927b)) (q (w 0x189a209c56b0ea2 0x16e456d4b07852e 0x82610485da9613 0x1682551c4a11545) (w 0x281a585c1d107ce 0x2c361f184eb0182 0x13b2587c4bb140d 0x15ba588c0c5017a)))))))) (q (q (q (q (q (q (q (w 0x180c4b747538ea6 0x18140d94b138786 0x170419c8668962b 0x2a5e1ed8a96962f) (w 0xf1258cc1e703a5 0x89434e4b1b8886 0x2c7e3ab8614963b 0x135a590c48909b5)) (q (w 0x1bfc1a54b238912 0x2c961ec84e28dff 0x237c5784b278936 0xaa637282a895e3) (w 0x19a2372c64b0ccd 0x191c33a4b298766 0x2cb632386729657 0xd2a3bac7330ee9))) (q (q (w 0x1bd41774b2f8d4e 0x2cce06e871c9663 0x19a259ac6051389 0x4a42894b37866a) (w 0x2cee06080089673 0xf942754b3d804a 0xb2405580ca967f 0x77c1148107096a)) (q (w 0xe9c0ac81570a26 0x1c4c35e8745074a 0x2ae1b1875b0ea2 0x17aa065c31d102d) (w 0x262c27541078afe 0x153c2a583c482af 0xd7c18a83a482b3 0xb262a989848453)))) (q (q (q (w 0x12d612d825f0355 0x94e01082531631 0x11522a7c52f1381 0xb4433a46bd811a) (w 0x261630e89b2902f 0x262e29280c50a3d 0x10ba129c2530b39 0x21f42c849b38876)) (q (w 0x217c436487d8cbe 0xabc321862e9383 0x112c21a860e9633 0x21543bf87690e66) (w 0x2d060df88c28ed3 0x225a5a1c3930fdd 0x110c2f4880303f6 0xf142c285a508b2))) (q (q (w 0x168c2d087bb0fde 0x23c24d8491115e 0x263c00f80210112 0x115403a80510012) (w 0x223437b8b1107c6 0x22bc58d4089913e 0xe443f848978bca 0x1e544ae8620931f)) (q (w 0x2d160bf87dc9623 0x2d1e4468b3f0ded 0x19dc353835d0695 0x96412b4b119622) (w 0x2d2e24889649693 0x264437b889f078a 0x1bdc1e28491111a 0x223422d8461113e))))) (q (q (q (q (w 0x2d3e05e84e6969b 0x9325a8c8fd0a45 0x18cc4024b53836a 0x26c64d886f696ab) (w 0x2d5e3d4894912d1 0x225acc4e30ded 0x2d641f28b4f969e 0x2c340044b598a46)) (q (w 0x234047800896b7 0x2d760df87f0811f 0x2c6a5a3c01f168d 0x22342f286f707b2) (w 0xf644b24b5f92b6 0x221444b4b6189c6 0x12442c185eb16be 0x256c5b0849d0936))) (q (q (w 0x221644f888d0dee 0x23ec3b1898f1149 0x184c331878b100e 0x200433e85ed0cd6) (w 0x1fbc1338587110a 0x19ca3b1cb4d0f76 0x1e2c38983a706ba 0x198c40348978cfa)) (q (w 0x225e3fa88970e0e 0xd6c1c882d50575 0x225e1c588970cda 0x17c416281e511ad) (w 0x27c2b889550bde 0x1dfc2eb86210c4e 0x1ea44a486af118e 0x81436d86e110d6)))) (q (q (q (w 0x1d8c44b87f3114a 0x1f74401817f04ce 0x151c1f8845f07fe 0x238c29283c50a52) (w 0x14c04680510fde 0x115403a8b470012 0x1eec3fe888d0cfa 0x12742418801169a)) (q (w 0x126c49188050922 0x161c44286f7113e 0x15c62f6861283cb 0xc14310893f05dd) (w 0x17be33186690c6a 0x48c24184431621 0x149409e87f3040a 0x126c49188051002))) (q (q (w 0xf940048587110a 0xf641e288fd093a 0x1bdc248888d03ca 0x75c12b46e1913e) (w 0x75e1c481ad046a 0x19dc1ca838f0c96 0x1fbc221867112de 0x14409e81370dc2)) (q (w 0x23f41e2852500ae 0x7941f283d90012 0x126c24e8587111a 0x79644f86f70922) (w 0x1c2c3fa830d10c9 0x26c43f88b57071e 0x200422f88af1006 0x221424d8923100a)))))) (q (q (q (q (q (w 0x61428c851d0b0e 0x108c004889d0fa2 0x12441e283d9093a 0x227c44681e5082e) (w 0x1ff45a687bb0dee 0x1fd41b787f28dc3 0xd743b883a7040a 0x17b433886770c6a)) (q (w 0x1d8e33e82670c26 0x200a3b8c38b0fe9 0x1c2c3c0876308be 0x61437087ef16ae) (w 0x241ec889d0fa2 0x108c28e8519078a 0x248c0f28405082e 0x127424d8491100a))) (q (q (w 0x1ff444686f70906 0x200444f8b4d0f76 0x2d620f2c587110a 0x227c44686f7123e) (w 0x2c9447e451d83ca 0x223437b851d0dc3 0x1ffa0f2c1e5113e 0x1bdc44681e5140e)) (q (w 0x1d8e3bf85708a3b 0x9342c2886b0bd2 0x6d44018adb04ce 0x103422f83ff0fde) (w 0x241e28053011a 0x2245a3807511c6 0x2d343dd867d08aa 0x22340f287ff07c6)))) (q (q (q (w 0x1474248849b093a 0x29b2044c89f0dee 0x108c2c283c5167a 0x13ac044895b082e) (w 0x227c28e849b0922 0x22340f287ff07c6 0x2cf427540898dee 0x124450341e589c6)) (q (w 0x6b413a85ca8a3b 0x1b8e371824c8def 0x23ba3c0c43b08f1 0x23c41d44885861a) (w 0x149425c8ace911b 0xb5415c48978a4e 0x18ca44fc6330c5a 0xb5431948d78936))) (q (q (w 0x2512477c49b0c5a 0xae431948f1844a 0x2212477c49b11de 0xc3444648858cfa) (w 0x168c0f681d2911b 0x6f44a2493f8b36 0xd8c0be83a692ab 0x263e066811a92b7)) (q (w 0x26c62f589c90bc9 0x225a4e4c3e30b45 0xf12588c45507f2 0xf8c49f4b2587ba) (w 0x2d362418626968f 0x7060e081b91289 0x19d433984470aad 0x2d7e2bb862096b3))))) (q (q (q (q (w 0x1f025b0c6fd0c49 0xa8431247c184ce 0x1b4e369869496c7 0x9225b2c9490c49) (w 0xa841754b6791f6 0x28261328a0896d3 0xbaa5b5c3fb09d5 0x1fd25b6c7090dd6)) (q (w 0x8c2d14b6f874a 0x151c2924b718042 0x129425c852496e7 0x12e42524b7593ea) (w 0xf1424b8b5096ef 0x14fc5108b5096f3 0x152c0a14b7b8782 0x2dfe2b9808896fb))) (q (q (w 0x13e41d4886112ad 0x25124abc67d063a 0x19ca02fc05f00c2 0xb3c0d985ff06ee) (w 0x31c33389af1166 0x18631f862f0c5a 0x10fe2f3843f0bd5 0x1fdc5c0c07b0f75)) (q (w 0x2e1613287f49707 0x10745c3c5390a49 0x1dbe3b787ee9713 0x1f725c5c5fb0bcd) (w 0x183a5c6c7f50302 0x1e443634b8f8d0e 0x2e4634c86d68f23 0x146c5c9c4b9094d)))) (q (q (q (w 0x2e5e3178804972b 0x7a416782f50679 0x2e6653683ea85eb 0x128a5cdc57f0b45) (w 0x25fc3274b9d8972 0x2e7e018811892ff 0x179a565cacb0ce1 0x2e8e1078ba18bfe)) (q (w 0x1e7a2fdc5fb0b95 0x1eb4226479f830a 0x2e9e2fb861a974b 0xf125d4c40b0895) (w 0xcbc0d94bab892a 0x2ebe31f8672975b 0x1ce053844500e5 0x19cc33a84470c11))) (q (q (w 0x139c4ee80f49763 0x2ed604180089767 0x7ec20585e91001 0x1fbc03d824b089a) (w 0x2ee64f68804976f 0x11ae23584710789 0x110c1ff861708ed 0x9ec13a81b29777)) (q (w 0x2b3e25f8ace977b 0x11f623e83bf08fd 0x46223fc5a70c21 0x2f060cc8bbf806a) (w 0xee25e1c5bf05f1 0x1a525e2c1e903ce 0x2c3c36c4bc78e2a 0x17dc16e8960961f))))))) (q (q (q (q (q (q (w 0x19cc567867685bb 0x1eb45358bb6959f 0x15b43ad875111f6 0x1fd45c181890d16) (w 0x96413a82850fde 0x1fdc23787fd0112 0x293c23987bb08be 0x9d630286770a52)) (q (w 0xa143fa868b0d49 0x151c3ee817f149e 0x19dc29482750ff6 0x11bc3fe80890c0a) (w 0x293a0bfc4730f76 0x5fe302817f046a 0x13541028a9b1001 0x11e43c0868b0882))) (q (q (w 0xddc3f9835d0ffa 0x2e0c1c387dd02fa 0xe043fa87bb04c6 0x9d6302817f159e) (w 0x23ac30d859509c5 0x20044388b8b0bf6 0x13544ad82050e12 0x19c425d86491222)) (q (w 0x98c13a88df133a 0x8c41ae81ad1706 0x5f41bb87f3046a 0x1fd41c387dd0f76) (w 0x18140bf8acf0702 0x1409f8b5084eb 0x95c02a80930856 0x8c45c5892b0b2e)))) (q (q (q (w 0x8d430d838706ee 0x1bdc25d8469159e 0x237c338899d0c92 0x181413a87ef02fe) (w 0x226c399844c8127 0x1fe22fdc5610816 0x1741e3848903ca 0x1d4225851704ae)) (q (w 0x226c2fd87330e92 0x10a42b081290816 0x200421687fb0282 0x192440289110126) (w 0x11a433886450976 0x8e411888df133a 0xddc3f983870fba 0x9d43f787f70702))) (q (q (w 0x18140bf8acf046a 0xc3409087d08127 0xe5400187f10072 0x14944c580d7027e) (w 0x1fec18281ad0362 0x231c1d2856d0a5e 0x1104363889b0e26 0x68c3c0868b0786)) (q (w 0x24c04487fd08f2 0xddc1ae82750fde 0xe1c3ee87bb02fa 0x5fc56783810fea) (w 0x13cc3a940938c0a 0x172c31a8b0f0ff2 0x14fc5198671100e 0x1ff404486d908b2))))) (q (q (q (q (w 0x79630d85a508c6 0x4a42b680ab10f1 0x7943fd80ab8a5e 0x118c04487fd0d16) (w 0x6b43dd817d0126 0x1fd41c387dd046a 0x2b3c1c083770fe6 0x2aa049c60502fe)) (q (w 0x4fa055c68b0302 0x147c5a881e580b2 0x140c3fc87d1124e 0x186c2d2875309e6) (w 0x19c425d8635100e 0x2ac3fd8a330a7e 0x1ff41e281810d16 0x24c23a846d0112))) (q (q (w 0xe043f987dd0fea 0x2b3c1bb8387046a 0x19ca049c60502fe 0x198a055c64b06e6) (w 0x2744055417f8c96 0x2b0c31140ab8c96 0x120c27187f88473 0x248c1fc84f5155e)) (q (w 0x180c3ff83c510f6 0x1a2c0c3861b0b3a 0x1f444ce80890ffa 0x7bc40285850fea) (w 0x19240f483350672 0x26bc33486350c7e 0x2ac0d985c51572 0xa8449182388157)))) (q (q (q (w 0xca42ce87f10ffe 0x2ae4334858503d2 0x18fc40286350b8a 0x1fd211cc0ab0fe6) (w 0x171411c868b166e 0x8e64d785650112 0x267413ac649135d 0x19d211cc2390ffa)) (q (w 0x232c1d2432991be 0x14a451e87dd06c6 0x1ff434581870cea 0x1fd43e883290112) (w 0xc1416b832f0662 0x19ca194c5c30c96 0xca433344298bee 0x8e40d9864b02fe))) (q (q (w 0x2012055c0ab0fe6 0xcd4332417f8c5a 0xca620587fa8473 0x145222cc9230ffd) (w 0x11cc1e245fb8816 0x1d4e10787ee8def 0x182465c3850ce9 0x19c24adc57f13ca)) (q (w 0x6a415349e58a86 0x1a6436886e9038e 0xd1c1a5800f0166 0x21ac37c82490496) (w 0x6a610283a30e12 0x1be4125803f0695 0xe8c0d4870910d6 0x8142eb41a9840a)))))) (q (q (q (q (q (w 0xae400389b0854f 0x21d40d981cb0392 0x15fc31686330c86 0x1ba63da84d68697) (w 0x1ed62bf86431565 0x6ca535c44314a1 0x18bc03082ab13ce 0x2bf23dac57f0f6a)) (q (w 0x85452880090832 0xf6c1f387b50466 0xf1424c80088467 0x8cc2f5843f084a) (w 0x8ce1ed83e70afe 0x6cc3dac5c10b39 0x106452886010696 0x190432183c5087e))) (q (q (w 0xf9c2bf82330c5a 0x1064535423387b6 0x1f741ae81708697 0x275437d8129068e) (w 0x17dc40186810f5e 0x21d402b804d0fe6 0x109452885eb03f6 0x12643fd88cf0012)) (q (w 0xa5c3cd8497097a 0x18b2026c57f0f4a 0xf1402684998c8a 0xf6c11988070696) (w 0x1362bf83e307ce 0x29b4119c4e707d5 0x15fc0d9821d0392 0x8ca1a5c05b009a)))) (q (q (q (w 0x6b4107872907f6 0xac415a80bf0696 0x1342bf8005018e 0x16c21d842a8467) (w 0x125c24c42b1809a 0x107424cc3c50697 0x8cc00483e10562 0x8ce1ab805b0afe)) (q (w 0xac61f580050945 0xac2300c3e910d1 0x27ea158c3c5083a 0xac41df83e111ca) (w 0x8cc31987a50c02 0x1342bf85e100b6 0xac621380088467 0x12621f0c8cd0499))) (q (q (w 0x15fc119843f07f2 0xc52983ea8933 0xfe41e284990856 0x1342bf8233087e) (w 0x2c6c2bf8a528467 0x183a215c23314a2 0x13e426b873f1252 0x120c25e811d0fa2)) (q (w 0x1734316868103ea 0x2a7c2fb86451006 0xfac2d2801d004e 0x158421587f913d2) (w 0x1fdc1e3857f0ff6 0x29442f68807009a 0xd2c58d404d8466 0x1342bf823314a2))))) (q (q (q (q (w 0x22d4485404d87f2 0xaac4f381b30bfe 0x15fc31f80610c5e 0x2962026c04d0467) (w 0x85449f81b30556 0x168c0f680030432 0x85602688670afe 0xabc00481cf0439)) (q (w 0x191c316862f018e 0xd2e0ce87f4839f 0x15fc2d181b1039d 0x220e7c215009a) (w 0xad449f442b8e3e 0x10ae2d1842b000a 0x18bc31f80931111 0x6cc10782130856))) (q (q (w 0x168c0f68215039e 0x73e02688670afe 0x7b411985f71111 0x179c02688670b46) (w 0xf12026c57f039e 0x1640a241cf8b7e 0x8ce18084ea842b 0x2842215c669100d)) (q (w 0x10fe0c3868b061a 0x12662bb88810cfd 0x1f5a192c3250cd1 0x210a2f0c4f309f2) (w 0x17862f087db09ea 0x18061e083c308f5 0x1c7e27183fb13bd 0x1fe239fc4010071)))) (q (q (q (w 0x11d45c1479b81de 0x134402486988c6 0xefc217884e90eb 0x22d61c887f29103) (w 0x1ff2472c3fd0071 0x184a485c7bb0312 0x1dfc29489e792f6 0x19da528c8710f56)) (q (w 0x14f42b94a6b8bfa 0x2ace00c8038953f 0xf12561c0d10241 0x12fc2b94afd8c9a) (w 0x3145ca4b0f8cce 0x2ede48587f4972b 0x2c824fcc64513f1 0x15843914b218abe))) (q (q (w 0x2f26343856c8e47 0x2a12524c68b1491 0x1a044414a858ac2 0x1eae34387aa9107) (w 0x2942209c5590825 0xc04b4a518aba 0x1407d4095812a 0x1a1c3c4409781f2)) (q (w 0x3ee2a98a4281f3 0x2c8a2adc55b1449 0x15745e4455f8abe 0x28263448a088f13) (w 0x26da3d5c55d0f55 0x150c4d349b78ac2 0x1d36340874c934f 0x2162512c68714a1))))))))) (q (q (q (q (q (q (q (q (w 0x1409f4a4386c6 0x15dc2c74a518006 0x2f262108b109647 0x13aa5e5c3cb0b21) (w 0x5ec3ef4bcd87da 0x167453685cc8fbf 0x1ff40cf87ba8b9b 0x2f460218698979f)) (q (w 0x179c2f2805b0439 0x1e603c809e97a7 0x19d204fc76d0b69 0x157c3fd45b58aa2) (w 0x2f5633288068abf 0x168a5ebc5a50b4e 0x10941f74b999732 0x24a42b84bd98006))) (q (q (w 0x2f6e20585da8ae3 0x1f425eec4bb09cd 0x181433b479b8f36 0x2f860c987dc97bf) (w 0x2f8e302897f15b1 0x1c125f2c5770ffd 0x169c32d47058d86 0x2fa6157880497cf)) (q (w 0x14925f5c49b13b9 0xcc0d94bed8272 0x2fc64bf867297df 0x19a222cc4590c45) (w 0xdcc5464bf387fe 0x2fde07787d097eb 0x1fda5fcc2670f75 0xf2c39c4bfb8796)))) (q (q (q (w 0x201402688008e73 0xcd42e08668809b 0x13e406e868e97fb 0xa84176468f8626) (w 0x199411c8bac97ff 0x2eb619d86668473 0x48c2418b610699 0x20425b0c5250a3e)) (q (w 0x2b3a600c831037e 0x19241e28c038c06 0x301633485c30cce 0x922603c5b90e51) (w 0x2aa3c7c6230f1e 0xf12602cc050702 0x2cd46024c0988da 0x302e46f8572966b))) (q (q (w 0x6fc153897505d5 0x1daa4bac2a10aee 0x7842db8435095e 0x176c313862307ea) (w 0x25d4124858f0b26 0x1d9c4748577040a 0x1bb44a486f10ee6 0x1dae0df82a105d6)) (q (w 0x2b624bac9c51809 0xa14602861b0cc2 0x198659a89750702 0x1c24bac6830d49) (w 0x2b660b9816d0096 0x1f7259ac68310f5 0x15843fb4c058252 0x92c466844c981b))))) (q (q (q (q (w 0x17b420285d8919b 0xa2c1428724981f 0x2d9e5b386c68e4b 0x23c2608c3f91099) (w 0x23c612682490082 0x2682609c3050771 0x196c456858f0c6a 0x268642f86a10eca)) (q (w 0x2e82157c2af14b1 0x9941d34ba18426 0x305e14f82f0982b 0xd1c1a480450415) (w 0x2d8e2448b628417 0x20a260cc6350ccd 0x2112405c80b0f7a 0x9344508813037e))) (q (q (w 0x1a24342884a9027 0x212e1878a10908b 0x113a508c0bf09cd 0x1bfc28a4c1b8796) (w 0x3076294816e8dff 0x832524c31d1491 0x9e40d94c1f8082 0x307c126427384e6)) (q (w 0x13fc2b742798492 0x27e0f1809e983f 0x924125800f038d 0x308600981c4838f) (w 0x308e18883090d39 0x71a612c1310011 0x163a613c6950d9a 0x10dc4494c29837e)))) (q (q (q (w 0x30ae3b985d69127 0x1b1a3dac1c90f69 0x10642f44b2f965e 0x17e420e85e88833) (w 0x30be0ba83a6985b 0x30c64758421119d 0x152e2b9854b08d5 0x185202fc05f0139)) (q (w 0x1e94251409d84de 0xdfc4804c338c66 0xf0c29c8adc986b 0x190c197866695bb) (w 0x30e62de8ba6986f 0xf1261dca4f11f9 0x14bc59c4c3d94d6 0x3106257863c987f))) (q (q (w 0x2a2a366c6cd0d29 0x14ec4674a8b8c6a 0x18d44b04c438112 0x311e31f8674988b) (w 0x2f9a624c3670d29 0x14bc3524c4b8d02 0xc440db82ea989b 0x314627f8568989f)) (q (w 0x164a3c8c2050f21 0x314e3b080110afa 0x315634a86c90af1 0x189a62bc6490db1) (w 0x15e4620c6231882 0x1a5434e86c90f32 0x31662bf80608d93 0x188a62dc40d1479)))))) (q (q (q (q (q (w 0x1d7c0d585790c72 0x317e06382b898bb 0x2c42630c6450ce9 0x318e2f5894f00ae) (w 0x141636287430a09 0xd1a37bc46d0ded 0x15dc3134743840a 0x319e5278ace98cb)) (q (w 0x472634c0e70011 0x14a433a4c6b806a 0x12cc31d4c6d86ba 0x17d2259c65b0cbe) (w 0x1e64620463b948a 0xa960e0869d054a 0x291634986ad0101 0x19a251fc473147d))) (q (q (w 0x176a637c32b0b7e 0x31c62bb87af0f52 0x50a4b9c40b12e5 0x11c446f4c738e4e) (w 0x31de0cd857298eb 0x201263cc26312a1 0x1c141b54c7b8c62 0x1c161e5870086d7)) (q (w 0x31f61e285c70cd1 0xe260ccc190c49 0x23cc28344038806 0x23ce2e085a08a0f) (w 0x1f4a2e3c5c70789 0x1f52065c6a90196 0x1f42354c6a9130e 0x99442c47d381ba)))) (q (q (q (w 0x31fe1988666930f 0x18fc4d44c818c96 0x10662fe84189353 0x1792562c63f1589) (w 0x223c30a4adf95be 0x23e60df88f8911f 0x1262634c0eb18d1 0x1efa641c1bf0796)) (q (w 0xe9413187cf061e 0x99430947bf874e 0x321e21385e8990b 0x1d5e64287570f11) (w 0x322605c84c301ad 0x1c82645c44108f1 0x2012298c5330a62 0xf8460d4c8d8c7e))) (q (q (w 0x1b2c40243e1837e 0x2f7e1c38bde991f 0x201c3f8830f143d 0x32462dc8668943f) (w 0x5ba649c52d0d49 0x140a24c9580d6 0x1b40b54c978006 0x326e32486669933)) (q (w 0x45a64ac3871929 0xc9c55d4c9d81a2 0x17fc1c38bae9577 0x3286068811a993f) (w 0x328e34282651095 0x274a4c3c689130d 0x16843ff4ca58542 0x32a60df87fe994f))))) (q (q (q (q (w 0x190c3334cab85d6 0x1cec39c46438662 0x6fc5e547398f5a 0xc3c279865e8f5b) (w 0x17043324bcb8d16 0x34c08d4cad8672 0x32c62a38676995f 0x32ce15084890c4d)) (q (w 0x1d1a65ac06b0479 0x1e94402474783d6 0x18bc06388b28f4b 0x4b434c40c78c5a) (w 0x2ac45c74cb78256 0x17f456f4ab1878e 0x121438b4adf878a 0x32e60df8b228e2f))) (q (q (w 0x2ec265dc38117c5 0x200a65ec1b106fa 0x23ec1268bf997f2 0x33064528800997f) (w 0x212640f82051091 0x330e0d781b10525 0x207a5a2cb450f75 0x2c5c0d947c18f82)) (q (w 0x30d61968c34903f 0x1f72662c1870fa1 0x2c0a0bdc7d102f6 0xc8c3724cc78bee) (w 0x33261e385a08647 0x1f42665c4f50fa1 0xee2666c7bb030a 0x26c2667c1930506)))) (q (q (q (w 0x6c465d4cd18842 0x334e2fb8bd29977 0x26c466ac94f17b1 0x8f41db817299af) (w 0x17211ec37f00ce 0xdfc66743b7887a 0x33660338170999f 0x8f611e805706fe)) (q (w 0x2b8266dc3e309d5 0x222456d4ae1884a 0x2e965d2875099bb 0xf8c50384bb1495) (w 0x86e10d85ea99bf 0x2b9a4a0c8711281 0x169c4a04ae78702 0x181c25d842c99c3))) (q (q (w 0x181e33a86770c9e 0xe042ff897f15cd 0x193e5ee864e99c7 0xa4a5eec49b1009) (w 0x28b41dc4237846e 0x99c4474ce5831e 0x254e2d3895299cf 0x2d9a447c5a7111d)) (q (w 0x15dc4b44ce98382 0x29c200803a92d3 0x322616f8c888077 0x306a405c23f1015) (w 0x15845d44c1b8ac6 0x276344809c9753 0x32ea2acc559187d 0x6c46714c3f8cc2))))))) (q (q (q (q (q (q (w 0x226634488989977 0x11fa60fc55d183d 0x1a0c628447f8d02 0x254e340895298a3) (w 0x2f8a3d9c5490f65 0x158c6414be38362 0x158e2b187389907 0x314239cc683183d)) (q (w 0x15842fd455d8aba 0x17ee32287b28ac3 0x31e23d9c6891909 0x1a144254c1f8d0a) (w 0x1d5e34487569097 0x19c22a7c1290a9d 0x2c4c57e4c518976 0x196263cc8fd0cea))) (q (q (w 0x13e43e845898b12 0x2fee5fd87fe990b 0x148c28f82b503c9 0x99c3e54ce38c66) (w 0x21b23e5c2051092 0x2702424c47f10c6 0x2d143fe486389e6 0x33ae39f81209383)) (q (w 0x1d141a48a151671 0x7b466e47458df2 0x147a50acadb1392 0x22bc23d4cdd8936) (w 0x250e4a1846a99db 0x338a677ca670789 0x1eea671c49b0a76 0x5de3e887dd02ee)))) (q (q (q (w 0x201a424c5ed1091 0x23542b04c85990a 0x33c6094852f0f12 0x2412679cc050ff5) (w 0x33143fa490581e2 0x7560f581d499eb 0x9220c2c1850f85 0x12fc31841eb970a)) (q (w 0x36407786ee99ef 0x33e6210898a8ddf 0x33ee132888f0ffd 0x1fd267ec08517b1) (w 0x17b433c4cff871a 0xf6447183c48cf3 0x1fbc67d87f49a03 0x6160c287d499f7))) (q (q (w 0x5b267dc38d19f5 0xd451e8c9514be 0x63408b4d038066 0x2c040044d05819a) (w 0x34260668d029a0f 0x13cc685c4e70ff1 0x33ee67d88029a1b 0x5a2687c4930c61)) (q (w 0xe5467d4d11831a 0x344e2a3852299f7 0x2e3268ac8af07d9 0xd842d64c25984a) (w 0xc7452482291282 0x201a114c8710e12 0xad456345ad99f6 0x1d663ac892e9493))))) (q (q (q (q (w 0x2b1e25383c11799 0x2cd25e6c48918c9 0x1fca632c7f909e6 0x3bc3fa87d10452) (w 0x8a643c852d0a56 0x139c2f68c51094d 0x20043f98923054e 0x1ea41148c51800e)) (q (w 0x1fbc43c85290f5e 0x3142114c7ff071a 0x31463ff87af0f52 0x2fdc68684a70972) (w 0x1c63282290a06 0x139a114c3910fde 0x12e44b04ac7958e 0x2fdc68684a70976))) (q (q (w 0x1c2d68b350a06 0x8a61ca822918ca 0x33ee3fb89b71001 0x343427584931161) (w 0x140c3fc8d1797ee 0x8a42d68b3509e6 0xf1424a80088453 0x2a1c35285291626)) (q (w 0x140c3fc8bf71a1a 0x8a42d6887b09e6 0x13cc68387f89a33 0x8a668c822910f6) (w 0x334c4ac823117c5 0x1fea68cc5831a0f 0x1c2454742298452 0x8c46694a8f90e2)))) (q (q (q (w 0xff41f64d1b92b2 0x19be3378c3a9a3b 0xfb240bc2d5102d 0x13ac2488d0107f2) (w 0x13cc3fc8bf71a1a 0x8a61148b350a06 0x1fba4b4c9691001 0x34345ca839518a2)) (q (w 0x13cc3fc85030f36 0xe44114887b028a 0x314686887a9877 0x8a61148c3b017a) (w 0x160c11483951a0d 0xfba114c3910b5a 0xe2261dc05900a2 0x12444584c5185ae))) (q (q (w 0x1fe43cd84e709d6 0x16b443d84f30a06 0x345c2d642298452 0x2cd4281822918ca) (w 0x6240c387b88453 0x20042b087f68f73 0x201454287f69163 0x319623387fb0ffe)) (q (w 0x8a42d68565176e 0x345e1c687f909e6 0x2edc3fc84f318c9 0x2edc2338ac698cb) (w 0x2b1e67a80ef0aca 0x3340778d030231 0x2edc5c68d17158e 0x16b42b2838d19ea)))))) (q (q (q (q (q (w 0x3092681c22902ea 0x3192612cb8d026a 0x3142734c658aca 0x31940778ac71a2f) (w 0x16b41c68d0319ea 0x119c3fb4ac78452 0x1bbc681c3cb18cb 0x2edc67a87b10e7a)) (q (w 0x33a2377c4f30aca 0x4ac1cf836106be 0x81414b89d50f22 0x1fec2c088011866) (w 0xaac3238a129867 0x172c1e58a4709ae 0x17dc67e8abb0fee 0x1bbc3fa87f31866))) (q (q (w 0x2edc0ba87f909e6 0x1ec439e8cf50aca 0xaae01e838d0ffe 0x19c422586350b11) (w 0x176c2f685290ace 0x120c2058973136e 0x81423384e70fee 0x1ea4438879d1002)) (q (w 0x1fec33f87310f5e 0x3ec4578c088b13 0x16b400482ab01de 0x2e342b28bb719ea) (w 0x135a377c38d0452 0x127c3fc84f31a06 0x39c06680c90906 0x1ec439e86ef056a)))) (q (q (q (w 0x2edc5c687ff0722 0x15941c687ef19ea 0xad656382290b5a 0x3bc3f988b90b11) (w 0x2410a80570556 0x15945db8cf50b5a 0xe341148c250ffe 0xc14582865c842b)) (q (w 0xc0c0ea81168557 0x2e40628d0d0556 0x1e7410a80c3017a 0xad467a87ef10e2) (w 0x8a40ba838d158e 0x85620f8aec83ab 0x20142a38d0712d1 0x1ec43d789310f52))) (q (q (w 0x2e342d685830722 0xe3411481d50ffe 0x13cc68186e88557 0x344c241849b0ff2) (w 0x1ffc5c68565176e 0x8a40ea85ad0556 0x7545c688d3071a 0xe540eac229071a)) (q (w 0xaae24587168453 0xad604482c90285 0x2dfa2c4c4970285 0x294429e82b502b6) (w 0x22215ac8eb0112 0x1bbe47586e998e6 0xad238bc9810111 0x110c56742b58722))))) (q (q (q (q (w 0xe4452848b9878a 0xf7c2b988b902b6 0x139c275851b0922 0xad604482b501e6) (w 0xad615a8391192d 0x22447584630ddd 0x284e210889692d3 0x310c563c8e31461)) (q (w 0x16842df85b91426 0xad44b481d107ce 0x10ec5c3496991d6 0x13ac24883df078a) (w 0x2244b480f309ce 0x25a646782b5856a 0xf94576cc0d0ff5 0x25a40798b0589d6))) (q (q (w 0x255c3e842b5856a 0x25a604481750322 0x19d433b86351091 0xd8c3858c2e9093) (w 0x29443ee8b570ae6 0x26b2385c0890cfa 0x25a45284b5782b6 0x1c5a4d5c9ab0e2e)) (q (w 0x2014491870b12d2 0x1ffc0a185371356 0x201c47580890b02 0x1c2e40182651002) (w 0x25a622b85fb0285 0x7441f385a30b0a 0x23ac15a80890e16 0x22d41ca87ef0fea)))) (q (q (q (w 0x224231838d0ff2 0x118c401470b91d6 0x29445ab8572916b 0x23640a1889715d2) (w 0x224385842108ba 0x133c424470b91d6 0x21541d389e106ba 0x1c1c3c5877f0e26)) (q (w 0x5d44ab87d10336 0x66e3fa80890cfa 0x2fac267c3910e15 0x21260798b3e8e17) (w 0x11ac23d4897899e 0x10b4275849107be 0xf0c51c49578112 0x14ec44b89571357))) (q (q (w 0x133c07982b50112 0x124453a42b58e16 0x2672385c9dd09d6 0x224079870b0786) (w 0x1c2a15ac2b5099e 0x225e044849b13e2 0x1c2c5c4841d1529 0xad444b85830112)) (q (w 0xe541c884cf01e6 0x233c15ac4cf1532 0x3cc15a8b04899f 0x162448f40f3899e) (w 0x24044853b0112 0x23ac2c08a4901e6 0x2446c898a856b 0xad421080f30112)))))))) (q (q (q (q (q (q (q (w 0x30ec29d8524899f 0x3cc0448421099e 0x148a15ac8eb056a 0x126c04484cf8a76) (w 0x225c09b8ce2912f 0x22452482b30012 0x147a159c49b01e6 0x2c0400484270a76)) (q (w 0xad424d82b30b02 0x343a159c0f30112 0x124c0a142b58c8a 0xc7451a48978112) (w 0x190440389578b4e 0x18c40ba814304ca 0xbfc2b987f50fde 0x19f444b838d072a))) (q (q (w 0x200c57687ff0112 0xacc46780ef0fa2 0x18c425f81429493 0x224524889705fe) (w 0x225e15988cf15da 0x265a4abc67d12ad 0x124c2734a498c82 0x233c44b8a758286)) (q (w 0xacc57680890566 0x310c0cd87168567 0x99446788eb100e 0x248c37787ef0fea) (w 0xacc1c683950ff2 0x262a0cdc8030ffe 0x240cd84211886 0x66e47588cf01e6)))) (q (q (q (w 0x310c48f89790f4d 0x233c04488eb15ba 0x4f45ba46ef800e 0x14dc2524897800e) (w 0x30ec04485270a4a 0xacc46780070846 0x66e47580f30336 0x66c48280f30011)) (q (w 0x26245d584e69247 0x22457680f108ae 0x3cc49180090336 0x248e4c8851e81e3) (w 0x247c4c4c4910285 0x181a4c8c0890a76 0x25bc30481b10476 0x22429d842d0922))) (q (q (w 0x22429d89ab0c0f 0x4dc1c38cd88c13 0x2adc0d080d50366 0x35600383251552) (w 0x149409b838d0341 0x3541ff8a31083e 0x1824393857308d6 0x2644044853b01de)) (q (w 0x356159819b01e2 0x13aa192ca390c0d 0x3cc4c880d51a2a 0x147a06ac0f10336) (w 0x12444ef4607883e 0x14ec43985248c13 0x109c15985830112 0x288206ac0f101aa))))) (q (q (q (q (w 0x3bc1d384e706ba 0x255c3c587d10e26 0xe343fa87bd0e0e 0x23740ba84650286) (w 0xe5440187ff0cfa 0x201c044819b15da 0x2bb457988df01aa 0x224159819b01aa)) (q (w 0x35606a8aed0dd2 0x222078c5710bd1 0x23ac0cdc0d508c6 0x107c09e85248567) (w 0xfee1fd83ec8ae3 0x66c57686091339 0x22406a846f0566 0x2424e813a81ab))) (q (q (w 0x181c216413b8ae2 0x8ce11985a08337 0xace21684270a3d 0x14dc24889050012) (w 0x11a44758aed078a 0x3cc044846308de 0xd743bf89e68ae3 0x2e0c45084d510d6)) (q (w 0x66c102849108d6 0x23ac044867d1002 0x33b226ac26515da 0x17a40d0844301de) (w 0x124402b813708d6 0x1354213851f0a4a 0x2240ba89050012 0x200c0798aed11d6)))) (q (q (q (w 0x1fcc1c687f50ae2 0x15cc1ca87ef0722 0xffc11944d58112 0x14dc1e283dd0467) (w 0x23ac57684d50a72 0x50a26ac0d50112 0x147606a80890a3a 0x2e4a29bc1750e2d)) (q (w 0x3545868a0711b2 0x236446745398112 0x14e626a80890a72 0x1fd228ec51d09a9) (w 0x1ef42f6835d0eba 0xe543388675071a 0x200c46e8cdf02ea 0x15c406a867d0a3a))) (q (q (w 0x22429c84d508ca 0x24229898a8a3b 0x161451886ef1116 0x117406a857101e6) (w 0x233c04484d508ae 0x1d72079c5390a3a 0x26b4338835d0bda 0x1fd429b80f315d2)) (q (w 0x50c1ca838d0f7a 0x14e428e88cf1006 0x135423285710cfa 0x124c50340f38112) (w 0x22426a80d50286 0x28042fd40d581e6 0x3544678143092e 0x15c426a845701e6)))))) (q (q (q (q (q (w 0x3ce3f880d58112 0x25c226aca1b0859 0x18d41ae86250dfa 0x14944f286770246) (w 0x29341e2843b0886 0x48c4b8451d8542 0x10ec45c852506ba 0xc145ff4537877e)) (q (w 0xf144578bf301b2 0x1e5437a86a70a6e 0x14743ff85770c4e 0x3cc40282a1064a) (w 0x267424185851002 0x22447584d50922 0x110c53785248a3b 0x23ac52683c50876))) (q (q (w 0xce4017811c8a6f 0x32240d081b301da 0x149450b837906ee 0x110c09d88b9132e) (w 0x11ac4ce83bf0876 0x2ab404488eb0ae6 0x1c4c43287708277 0xc1431a8b5f0f2a)) (q (w 0xf141ff8bf30cc6 0x5d429b87ff0276 0x14743f98573064a 0x120c2c28801100a) (w 0x11ac3dd899d1006 0x22447584d50922 0x148c159878c8277 0x12444ee84e70567)))) (q (q (q (w 0x23ac0448469133a 0x139c4f882b2864b 0xace475808913ba 0x110c5b081fb0bd1) (w 0xd2c3e843398876 0x3cc0448313061e 0x1f4413788848697 0x169c31c8c5486ef)) (q (w 0x189431381e104d6 0x24a44a486130c1e 0x3645ff86f10dda 0x2bc41a585ed115e) (w 0x173c33e880712de 0x11ac3dd88eb0ae6 0x201407982a10112 0x110c4ae833884d7))) (q (q (w 0x2ffc31a894c8673 0x2fcc06c8663060a 0xce41e288af07fe 0x3cc40282a104d6) (w 0x124424183251006 0x9ae475813b0566 0x1fd44358763142d 0x99c0df888d049a)) (q (w 0x1f443f787ff1706 0x2cf407683930b42 0x1c2c1ff83f901b2 0x29a44d38009078a) (w 0x11ac3dd826b0fe6 0x5d4401849d0922 0x4ec2b983250566 0x3cc47580890cfa))))) (q (q (q (q (w 0xd741b78b6e8277 0x217c32d86350cea 0x19f43c587830e26 0x139c05e8bb284d7) (w 0x148a159c0d50a46 0x248c09d4325969e 0xce609d80891312 0x117428f84531115)) (q (w 0x4ec04484630b0a 0x14de21188968a3b 0x14e63fa826f1469 0x6443fa87d306ed) (w 0xdde0ba8089032e 0xc3c3e889cf0fe9 0x131431a84c90626 0xa841bb813f0172))) (q (q (w 0x3cc3fc87f3100a 0x11943dd81431006 0xce423188dd100e 0xdde291813b0112) (w 0x1fd4383830f04d5 0x1ffc1c585a70726 0x1e9c25d83770a3a 0x3cc22b84650dde)) (q (w 0x5d440381431006 0x22419c846311ba 0x1bf431343778276 0x20142ba82a112e2) (w 0x3cc3f9813f10e6 0xd740ad83530246 0x262c29284830cea 0x30c44438ae902b7)))) (q (q (q (w 0xce40a188dd06ee 0x221a1bbc0890276 0x28c43248c3102b6 0xce40a1837716fe) (w 0x4ec231845d08ae 0x25443fa413b8112 0x3d4046819d0f7a 0x22433e801f16b6)) (q (w 0x13ac58680f301aa 0x5d44678aed07c6 0xce65b487f282b7 0x3d21bbc26f0f75) (w 0x13ac33380250222 0xf8c66f8b0d1392 0x13264678aed01aa 0x1fd451a8b490f99))) (q (q (w 0x7c3d085e30766 0x4442d2859701ea 0x13ac3338663060a 0xf8c66f8b0d0992) (w 0x5d446780d50cfa 0x3c206acaed1006 0xbbc36e86f103f6 0x3cc33e81bf17f2)) (q (w 0x138a078c7ff1006 0x21544f0851d878e 0x18d425d865b0f3a 0xd2c0a1867d0f4e) (w 0x20042bb845711ba 0x28543ff85a7100a 0x200c4038585119e 0x4ec576808908c6))))))) (q (q (q (q (q (q (w 0x15c426486e88ae3 0x2bb42c2846311ba 0x1eda264c13b0112 0x1c3c5ad89290d7a) (w 0xebc3d0815b003e 0x19c433a85ed0bba 0x28541f18cdf09d6 0x118c40184650cfa)) (q (w 0x22446784c911ba 0x56e09d880715da 0xa8431a8785068d 0x1a9c42f87f30cb6) (w 0x183c3c5878304d6 0x17942f585ed03f6 0x5d407988050cfa 0x169c2c188dd0696))) (q (q (w 0x200c403815b0ffe 0x2bb404484c908c6 0x28743c540f38276 0xd741d7860f0fea) (w 0x12ec33886750bda 0x114c0ba867d09c6 0x56c3ff85a701e6 0x200c0a188070696)) (q (w 0x22446788dd08c6 0x1ba2079c13b15da 0x119446e80f301aa 0x4ec57684c908c6) (w 0x29fc27340d58112 0x147c02c8beb0566 0x3ce06a849b0a46 0x135209dc7d30ff1)))) (q (q (q (w 0x126c49180d50936 0x118c4b4415b81aa 0x2240ad88eb04d7 0x1624443415b81aa) (w 0x2240ad80f311d6 0xd2c2b940f381aa 0x2bb4135808882b7 0x201a159c0d501e6)) (q (w 0x124c5038a4902b6 0x118c22e88cf0286 0x3cc04480d515da 0xd2e23287ba82b7) (w 0x13260798aed0112 0x15cc1c781750a71 0x1fbc26480890cfa 0x201c2d3815b01e2))) (q (q (w 0x281c22987ff1492 0x200c24980d909c6 0x119422e814314ea 0x233c57682b308c6) (w 0x35604480d501e6 0x222078c0890a76 0x3c457680d511b6 0xf0c24b842c8113)) (q (w 0x3c61ef84e481ab 0x15ca079cb251099 0x10bc22a415b82b2 0x114e4c680d48567) (w 0x203a264c3e71295 0x22450f44d58d52 0x8c00f84ea89cb 0x14e667d87fa8047))))) (q (q (q (q (w 0x1ff22b8c1830fa1 0x301437f4589999a 0x200410280890816 0x1ec5d2856c8b2f) (w 0x60c3e346078112 0x93a304c7b90fae 0x189604481bf0dbe 0x1ff433ec0890d49)) (q (w 0x277a354c5290d4b 0x120c67746dd8972 0x1ba624f82b88dbf 0xbda1e7c3cf080d) (w 0x165431646ef817e 0xcbc37446f18cc6 0x282c333862d0c5e 0x1bc637884e28dd3))) (q (q (w 0x1fa237eca3b1001 0x243c04489b71672 0x2002383c0890f5e 0x1fec385cc050ac2) (w 0x22438bc7af121e 0x14a438b87f68ebb 0x1c2a38bc0890aa2 0x1c2e04487af121e)) (q (w 0x20a23aec75d0fed 0x22723b1c915108a 0x244438b43df87be 0xf1c40487e48e2f) (w 0x120c2b084e30252 0x226c383890f0e66 0x1c1e044840b0f5e 0x20bc41685590fc1)))) (q (q (q (w 0x1e165c687fc8ee3 0x14a43fb891b0e15 0x18ca385c7170ff6 0x1e2e273889f017e) (w 0x1e3624184e701de 0x1bf23dbc4731479 0x33bc24189bf0112 0x154c2aa891b0a52)) (q (w 0x1e3467a46fd8112 0x160419f87fd0a72 0x14a435487f70dfa 0x1fec38587171236) (w 0x33407481188d53 0xe9418e879a8dfb 0x1f744038363143e 0x144c24184e70fea))) (q (q (w 0x1ebc363890f0e26 0x14a40448c05098e 0x17dc52744c79222 0x1c5e2a887fc8e17) (w 0x294c2ab44c7898e 0x1e36538857f088e 0x2be2263c4c70ff5 0x14a433e479b877e)) (q (w 0x131e26385651236 0x277c22084b90aad 0x1e6a3e6c8df0f73 0x17dc53887cd08de) (w 0xffc1fc88668f9b 0x2ce23f0c78d11be 0x1fa604487e5137e 0x14a44ef848311be)))))) (q (q (q (q (q (w 0x217e60289b4908b 0x21141fc84e30906 0x22435485290fc2 0x15443e647178e2e) (w 0x1f123f0c91b0ec6 0x15443f1846b02fa 0x1c5c41188390a92 0x1c5e35484c70fc2)) (q (w 0x13ec5c789f30c29 0x1f9c2ae87ab0b4e 0x2ce43b887ed0fd6 0x226c3a8877f0e92) (w 0x1576044856510e2 0x1dc638b8b8d098d 0xa3409086090309 0xe1c0d981ef03e2))) (q (q (w 0x1c2c53d838502ca 0x5d42fb83c514ee 0x5962a985550aca 0x6cc0c2c0351585) (w 0x33d443381ed05ea 0x17fc335862f176e 0x29c42bf83dd0b46 0xe8a0f6c56502ea)) (q (w 0x8c5da42f584ca 0x18d43398167014e 0xe84132865b0fde 0x2e3c30a85ed04b2) (w 0x21c42d3877f0f3a 0x15945db88071006 0x5d467a86fd0ffe 0x33d401a87f50112)))) (q (q (q (w 0x7b42b287e1176e 0x1c5c3b88165147a 0xe920b2c6a9098e 0x16e442087850d12) (w 0xd2414b89090b02 0x1d143a587090d4e 0x1f9409483630ac2 0x20fc41c882f104a)) (q (w 0x237a0b3c0890c7e 0x7b631f866307fe 0x1f744008cf11005 0x59c2dc87f70ff6) (w 0x18fc33186cb060a 0x59e0b281ed0a52 0x1fbc3fd85970fed 0x2d64459835d072a))) (q (q (w 0x277c529862f093e 0x1b2c29481670b02 0x5940f6879b0c7e 0x5940f68785067e) (w 0x18bc24f82f682cf 0x16fc5b585810e3e 0x1b2c19f8167147a 0x59e0b2863f0cc6)) (q (w 0xe2217bc63f12b5 0x2d6449e82d71256 0x18fc19f81ed0f36 0x20a2263c4b90d96) (w 0x1ff433e86870d16 0xcc464f81b28ac3 0x170c2b087fd19ea 0x1c7c2638551147a))))) (q (q (q (q (w 0x1b2c294816705ee 0x59431f8663135e 0x59e67a87fc82cb 0x243429489170eb9) (w 0x18c407482b885ef 0x277431889cd09ce 0x22442f44c789ce 0x1a0440345618ff6)) (q (w 0x200c26384830ac2 0x1602263ccbd067e 0xefc316859799de 0xe3426346098782) (w 0x131e0b2852905ee 0x14a4317c9170a71 0x28f430484830aa2 0x1c1c40044c7898e))) (q (q (w 0x237c3fd89190fee 0x1e2a304c2f70a52 0x1a0440145978b2e 0x120c2b0866b900e) (w 0xe341df833f0b2e 0x59429482f70c12 0x18ba17bc4c70c8a 0xcfc29485970906)) (q (w 0xbdc2aa85510c8a 0xbde0b2838d098e 0x29b42758025127d 0x1582263c57f07ba) (w 0x237c3358a770906 0x158617b87cd0a52 0x1fec48c855d0fd1 0x120c25c85570862)))) (q (q (q (w 0x15843cd878d13be 0xbdc2e785290f9a 0x29ec53b83c48863 0x27843ff45578bee) (w 0x1ec43b288071006 0x1e2c1e385750112 0x155c48c833f09c6 0xe0c1e284c70aa2)) (q (w 0xe3c21885550aa6 0x16422aec2f702ca 0x169c0df84fb079e 0x1fc43fe812b0f56) (w 0x144c40388030ffe 0x1ec43a487650a22 0x22448c87f71136 0x131c2ae84830ff6))) (q (q (w 0xe0c2ab83c507e2 0x10c42a885550aa6 0xbdc1c787ef0a52 0xbde0b2838d02ca) (w 0x138a1e7cc050691 0x16fc2ca83c50972 0x2b9c5d78581088e 0x1ba419781b315ee)) (q (w 0x18fc3658663135e 0x59619f816505ee 0x22c217bc0cb0751 0x170411c4431980a) (w 0x1f7211cc1b30b02 0x111e3fa87d102f2 0x1fca0b2c1650fe5 0x28445d9455d8716)))))))))) (q (q (q (w 0x16460768a728ac3 0x27ba2cbc4b919ed 0x72447946098906 0x113e044844e8393) (w 0x32aa317c30f1341 0x6fc40a46a98d42 0x26bc5d646e9908e 0x1c1e25c84bf15a6)) (q (w 0x1c5e30a862f0f05 0x14e23a2c5a704ca 0x14a467784830ec6 0x1d2e48685490a9a) (w 0x18cc37a80d914f1 0x26dc24186c709ce 0x2004319c0890a52 0x201c3fa8581061e))) (q (q (w 0x1fdc48687fb0ec6 0x1a923a5c7f10e96 0x1d2c294891b0f0a 0x13fc27d887e8d4b) (w 0xe4c26383c48e97 0x15fc3c68a530a9a 0x300438b475d82ca 0x20cc41885a704ca)) (q (w 0x1d8c41088351022 0x6fc2d3862e8e2f 0xc3c44c870d0ffe 0x1fbc3b18803100e) (w 0x1d740b2890d0726 0x62f8d4a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(17,14429577351),(29,435805674616520401644369838214),(38,15503081578),(47,45194806660840863775906372992012238854),(48,1121529913650462902),(57,435806883542358030672054009992),(60,82209870535548805429919751),(68,95),(71,113811198722191),(73,1974445),(74,113261375783055),(75,117659959230615),(78,1657386792259166225),(79,36271648864101102483046444),(85,16712081580),(90,129660319644891343849947155),(91,64079857652130375701569672),(99,9003105606937009922230),(101,1116992773347090489),(106,8966171583096624423118),(120,968389382095683719),(121,8966158071747718054092),(124,13577312604388663763017),(125,1094492921246490777),(131,1094503917571096746),(157,117657945169943),(160,119859250954395),(161,15101231311),(171,968390482010407062),(172,123709890822301),(173,123708481208477),(178,8966113035201688486074),(179,123158188458017),(187,85772108693537),(189,85772108308513),(191,134155586912370),(194,60755311652693745165607057),(205,8634067138824709456011),(212,174243515532930815350438074963846827999279),(213,222104838832168),(224,31131758528153741401669642),(227,747804643539490373091471999016),(228,1121523314097250473),(231,1121524415823773900),(234,5030607089438461857925034515636318),(235,313091682872998208164800610350533086134406),(242,914332989407846546),(245,11142698173774585741350),(246,136905506955485),(252,70124486732194071539032209),(260,13355924648406880313355),(261,777516413555760094553181634604),(266,8080597252170094690443),(269,1058470170803527819),(276,614087779472288341232139903070),(281,1040449724913074359),(283,8855504605810728960144),(284,75264635336085756714582188),(286,584374196584054767858239045771),(297,8560329705972183736463),(309,133606368092367),(313,98967926202513),(314,16711852201),(316,747805852612901954708832616486),(330,8855301946026721869968),(332,17833685210871661313736710),(338,4125801216374029101897993369744333886535819274),(339,13355929156955920621615),(340,14352080331592878678034),(341,34759827421229969580310534),(343,133605830910133),(344,1058466322579603590),(345,70730204160229230425260170),(346,133605092925618),(356,136903493386397),(366,132506923532469),(378,96718788444595699669467183),(379,792356585258758943291015036960),(380,1121523866068074670),(399,36269877760486248263516184),(401,16711606453),(402,8117553798962190827654),(404,119853948723275),(412,11437819058456290058278),(421,15101190160),(437,2250764014361208225820),(443,79172421034033),(475,66800715464475091397607563),(478,220457719136328),(484,27506272508047443628711954),(487,11585257889863274291250),(489,59485062437019035034756677438475403335),(491,827042477460491792596377092168),(495,118210990121095),(496,255044061059638563850640809998),(503,8486466158039661658246),(509,1049465170840576134),(513,1049431081818857606),(515,27506161805062804009533446),(518,15503794342),(521,174243681666147888533857810186315397447712),(522,6774587279321063975439518378033222),(524,129206509478058),(532,134156593750204),(533,15570763896),(534,8634067138824709456076),(536,104580717400719211002290235),(543,3579091724402445123609),(547,105563586494497),(551,183623744012302),(553,73450877631245545411035336),(556,111834567592453638510764082),(565,15101231249),(574,131956429406352),(575,13577348635934797389872),(588,38689869460746878073749542),(601,931043344366741608341088698420),(602,1819489987075645487),(611,73450914551753090765602990),(612,8671010166567827783815),(615,123709756686490),(616,11142315338119445266446),(618,9150449851754151936057),(626,9150404786065225777184),(630,1040449725517127830),(642,36271058496239748084465688),(643,36271316764167578900299800),(654,14430126151),(664,1837521980522823709),(666,3431499767861029175324),(667,8929210537655454359691),(668,8634058124473125273682),(672,121510733349021),(677,123705796829329),(679,316941969865886788397945847837),(683,4929222291818727117477766762168508),(684,12765583798204147130397),(685,12618009843415447429145),(686,1581114),(687,12618554794363924963398),(688,968389380820852888),(689,1022572930636017775533137494095),(696,83567246057489),(708,123155504037921),(712,127008022667399),(715,133605495578802),(726,9150666050926625685598),(727,13208413748962376736809),(730,134155519623325),(733,1085494518957662409),(739,1121524414548639913),(741,9150670557827942449320),(742,9150666051479267508390),(752,1117015863091470423),(759,616564261504849560192244039702),(765,8966198612391372693708),(768,131955691208848),(771,316941969902739739749866799121),(772,118207566995527),(786,4722830383870988599310),(791,22655985225461471277194656994619573496534385745952),(793,40379884743771726766759737421214449719),(795,113643749955256794804297784),(797,4132561606655254822952),(801,136905506594969),(807,9150688575523980214422),(811,111225898316026437010137136),(816,16712081601),(821,16644964481),(823,1085489020929548464),(828,134155184078957),(830,70375254491168),(831,28455207006),(838,213856219643910),(839,38690090808156164995727385),(840,216055242899462),(841,218254266155014),(842,213308745809960),(843,34456525915544702910005266),(844,222652312666118),(845,224851335921670),(846,224853617901608),(847,2973999),(848,3449143),(849,3023169),(850,41210997074288818996771518285279051932),(851,3547451),(852,15533194368767754649647),(855,3514641),(856,216057524879400),(857,12987516704583108493344),(858,3186967),(860,3514649),(862,932356186829086859),(863,3318049),(864,218256548134952),(865,220455571390504),(866,216059672625224),(867,28992077918),(868,7504788693721075031186426613301288),(869,16712097976),(870,162181455118376),(873,164380478373928),(874,32038452888361113923944458),(876,16174973135),(878,8486497687635838484680),(879,1040449725651320915),(880,995415928602247375),(881,38689795660229544629288974),(882,16711614645),(883,213310893555784),(884,8855473083357954695207),(885,3383607),(887,102266997989527),(888,9187577560622601789650),(890,3547447),(891,16174973073),(892,3383611),(893,3416379),(894,7932820613957418115208),(895,232760536037143348928926007322),(896,13208332681418425950255),(898,108202661326189092844003375),(899,616567589962081218488046108824),(901,132506923376816),(905,3547457),(906,3187015),(907,5030639293108742566951264738459695),(908,218258695880776),(909,222656742391880),(910,2332704912893443004169322554933270),(911,1049465171444646094),(912,224306009833544),(913,12322906983029065572431),(914,132504104706225),(915,136905305669845),(916,8560329705972183711912),(917,129207784661197),(918,3023183),(920,3481935),(921,3514703),(923,3187027),(924,12987052816778052313120),(925,3383639),(926,3449175),(927,92368641532038),(928,3514711),(929,11585037196439035723823),(930,4928942482911588441779246570266662),(931,126455515504777),(932,3514715),(933,36573585112554983955726376),(934,911160443089524823708240871496),(935,96718788228419618752167965),(937,129204227498030),(939,279807093454708262015361998880),(940,38689094508318756245340177),(942,4929207435329440567276729204654236),(945,136355549544577),(946,3449191),(947,3481959),(948,888879638002563292213115723846),(949,2434173912501107104681488659439663),(950,198465338834984),(951,11437765008663691845682),(953,3481963),(954,2974031),(958,132504104632497),(960,1008919579853389968),(962,123158188490785),(963,15839494325),(964,12987016787981905813536),(965,8966135551550222188726),(967,287236849347309189185243791398),(968,38689574254271261716135983),(973,1008927827197239452),(975,299615645461932319828600889361),(976,1040449725315760270),(978,124259109585010),(979,1099010266179010764),(980,3416427),(981,508960090381549647),(982,108202698242195238399959087),(983,27918336094),(984,28186771550),(985,1657386792527601711),(986,1121523315976298665),(987,132505983492241),(988,569520126071616129197095321756),(990,864786795631353905),(991,6490985146439458115534816635379744),(992,8855274904080005603375),(997,594281947880267333963476230187),(1001,83568722632727),(1007,7084252339176946802713),(1028,1504255607157899334),(1029,1080969473349263407),(1033,747786514375139103323181146126),(1035,14765433011),(1039,1121523312889266329),(1060,118211393020039),(1061,4464535439940503601184),(1062,133605361377478),(1063,113813011112078),(1064,968358042658816138),(1065,26297235985448724523532298),(1066,3383655),(1067,2941231),(1068,4722789856972772868128),(1069,783720353071489158),(1070,136349643186265),(1072,3088705),(1073,127243907148985244444270679),(1076,132506251026447),(1078,13872496542763753201752),(1079,83022926962826),(1080,27717009502),(1081,129207784136843),(1082,15772475506),(1083,4722911482202540408888),(1084,4722803383716721393696),(1085,576514084926324768),(1086,316949223900487379383126261798),(1088,8634058125027780444298),(1089,4464634545523806421080),(1091,1058466873409683663),(1092,136355549880488),(1095,4722911480553876996144),(1096,14228775057),(1097,4021867640762111950892),(1098,11142297321521979711530),(1100,11806425149669892284448),(1101,28723642462),(1102,118210788794503),(1103,8966135548799832473746),(1104,11142315338119512449038),(1105,11142671148878353784846),(1106,11142671185715952746510),(1107,1020099166546597750553035800608),(1108,1094477525801844870),(1109,34456378341592113233592338),(1110,11437526296992653131814),(1111,14430052502),(1112,12766200854575686836250),(1113,837771247731761298),(1114,15101190256),(1115,2629947),(1117,8117436675131752792204),(1118,136905506832562),(1119,132506923581642),(1120,869296444452176025),(1121,1581102),(1122,12684861504),(1123,3514721),(1124,2892097),(1125,134155184021661),(1126,28412671679800195573694478),(1128,986374640459989126),(1129,120407060603014),(1130,2892123),(1131,1094498968963571890),(1132,123709890977999),(1134,15101190304),(1135,15101305032),(1136,106115288629401),(1137,120410416455834),(1138,896308694488260742),(1139,15101288608),(1140,3481903),(1142,1697887849535553558),(1143,73450582456316567458594962),(1144,6125438744705404038538038238920710),(1146,3088727),(1147,58337054090517623562469515),(1148,38689426680315922522431502),(1149,3547439),(1150,14832853192),(1151,2892119),(1152,869296444989079705),(1153,128650578813027),(1155,2580791),(1156,136905506963634),(1157,123154966519841),(1158,16175079645),(1159,3416411),(1160,16644571265),(1161,16712098024),(1163,16644833409),(1165,136354475802753),(1166,1085494517078286505),(1167,990912328639307915),(1168,13208413754460270542886),(1170,66196252509633430609363084),(1171,118211795427475),(1172,3481969),(1173,129206173802669),(1174,131956429463696),(1175,96718788228417968880746513),(1176,3449203),(1177,6494024117452704669832),(1178,986406530189934742),(1179,932325396946477190),(1180,113809252556943),(1181,986406530055766216),(1182,121510196502728),(1183,8523413684433464967302),(1184,4722911475605470642232),(1185,1013428124396994705),(1186,1918659564040838266886),(1187,32340684347767820887670790),(1188,3416435),(1189,1058466322848465038),(1191,129207784038539),(1193,13577348635934461386769),(1194,136189122091238943723326947338),(1196,132506923581610),(1199,14764908605),(1200,134156593750236),(1201,105561236906039),(1202,120410617757896),(1203,968389381894381715),(1205,14765490293),(1206,12617424989),(1207,1117025764334338260),(1208,11585073225236054728730),(1209,109411771653779054783848495),(1210,544988887534764064),(1211,851282596369686674),(1212,1103514963975757970),(1213,14765490285),(1214,14764843069),(1215,9150688575525389566132),(1216,123709756661920),(1217,1058466323049865370),(1218,124807925784691),(1219,4169387534761486311456),(1220,1013430327111737551),(1221,120960977551507),(1222,123709890977992),(1223,6789122481387425939603),(1225,16712007797),(1226,16711614569),(1227,1121530463741853896),(1228,1914089222441615402),(1229,1914056233065988110),(1230,16175079636),(1231,15638102220),(1233,15101173920),(1234,133605361377430),(1236,9187573047676253159636),(1239,16712106153),(1240,8670987639222433071242),(1241,128657491845258),(1242,4722789871818260496410),(1243,4722848418613416312911),(1244,1080987619922919581),(1245,1085497268139204777),(1246,38689205292383033905905686),(1248,123155772473377),(1249,129207784562893),(1250,136902151184556),(1251,1035925232752582790),(1252,1040455773166624934),(1253,55616491349509745386070151),(1255,123708951240857),(1256,136905574195437),(1257,4722789854223926706202),(1258,4722789853673566847002),(1259,1058459725509836934),(1260,4722789852024635015190),(1261,38690090763120168722120729),(1262,14430126215),(1265,136904701657257),(1268,8560329705974331457736),(1269,136905574195431),(1270,136905507045596),(1274,986403780672577675),(1275,9003002017000365203609),(1276,133606502260949),(1277,8707921672962785788108),(1278,195164521971718),(1279,133606502310101),(1281,4206317070394803175430),(1282,12322888965331752706122),(1283,127008023134415),(1284,96718234826095207838384153),(1286,12987016787982040104992),(1287,1499182),(1289,1058466322848481434),(1290,9150666051479267893455),(1292,120960976576539),(1294,15975456864322930016288),(1297,134155184070813),(1298,6936484731804904448048),(1299,8892389113699881304268),(1300,3911169165215450349574),(1301,118211594117258),(1302,106115557032093),(1303,103916265373864),(1304,9187559541275551695048),(1305,1121526064285843656),(1307,544757697290793403921059741836),(1310,14832697501),(1311,1085497265186119825),(1312,1666456664415027250),(1313,38689094508320405579890717),(1314,2877773149089082458118),(1315,132503232192657),(1317,1089990971021230278),(1320,102265051635847),(1321,133605831139541),(1322,118210789040281),(1323,1044962121573015718),(1324,133605830860978),(1325,12322848430735546228806),(1326,123624987904018871474118674),(1327,103915392925853),(1328,14429634631),(1329,1630361895557636173),(1330,8892199941622528737425),(1331,127008023134409),(1333,129207381893308),(1334,127008761258150),(1338,1094498418939256982),(1339,14430126281),(1342,15200693613226860347424),(1344,8929215044004330766538),(1345,8929282601297611768013),(1346,38689869442725882091987023),(1347,133055538454729),(1348,1089998118048161993),(1349,1666466566462398514),(1350,103916399657128),(1351,544732307376330441674763730976),(1352,127008023060630),(1353,16712106041),(1355,1121523315976560841),(1357,129207381868717),(1358,136901614207129),(1359,123709756276893),(1360,136904768495769),(1361,1094495670428213395),(1362,129757137608861),(1363,120959232352365),(1365,134155184070837),(1367,4722888963654916227154),(1368,111229698818183583327068231),(1369,900812294585450633),(1370,129207381631133),(1372,136905372819625),(1373,6752269527285920612497),(1374,9187239745015581425809),(1375,136905640738984),(1376,12684951709),(1377,6789217058629136621704),(1378,136905506586796),(1379,616566683747363393474754314394),(1380,1121529913717514440),(1381,16376365229),(1382,130306826453197),(1383,15839330492),(1384,136905573720217),(1385,1121529911972421813),(1386,53199119357155448965939336),(1387,616567590515533094590562795707),(1388,544755279439118145865691332752),(1389,1044962122311327951),(1391,1058470171474780360),(1392,1058459725174284427),(1393,134704336044232),(1394,136905641001160),(1395,134156190752941),(1396,1103511116020621519),(1397,8929215044004330725581),(1399,6937391252185562137352696987500616),(1400,9150675060877478756552),(1401,1089990971021189321),(1402,64383048328715367900954771),(1403,12953559208),(1405,134155184119965),(1406,134703866249397),(1407,127006881923177),(1409,1085497268072095913),(1411,1666430276136091730),(1412,9187564043226314367183),(1413,1044962121035997319),(1415,1121520016569073824),(1416,986402131404865678),(1417,1117025764669882573),(1418,132507057422504),(1419,136904701190297),(1420,1121529913046163637),(1421,15906537672),(1422,1842005786189193256),(1423,1589841044790116400),(1424,12618090910408166268950),(1425,13208386729564038815782),(1426,1040449725651321031),(1427,1094495120404373705),(1428,136904768495777),(1429,133605428265141),(1430,133606502006965),(1431,4722789854223926640666),(1432,1950089428668301334),(1433,2332704912893443004169322554933273),(1434,544988887534731296),(1435,136904768495785),(1436,104575551798932480008347677),(1437,116008611299462),(1438,116009685147786),(1439,118211392749703),(1440,106109784743975),(1441,1531950),(1442,85771571437601),(1443,69823804979453883109982342),(1445,986406530189967560),(1446,1666447868322136114),(1448,120410617741466),(1449,1360178899908419598),(1450,124258908258418),(1451,9003024538293748605083),(1452,9003020034147788226716),(1453,1040449725315235974),(1454,100062470725671),(1457,111829918476942290041921591),(1458,1878064824006098994),(1459,4722789847626051567654),(1460,11437499272096421175334),(1461,128107534688406),(1462,1445686270402904102),(1464,127008760782983),(1465,120410080518298),(1467,1089992620221554834),(1468,1094495119666118810),(1469,120410818969754),(1470,123709890879645),(1472,79170139185167),(1473,113259361722383),(1474,105560699969583),(1477,1085496717980573866),(1479,1657386792527921249),(1480,164378196393990),(1482,133055739748507),(1483,134155586650226),(1484,8523413693231168536710),(1485,1094503917571063974),(1486,995415378779332754),(1487,7416311777694326096007),(1488,129207784399021),(1489,129207784300717),(1491,132506923630768),(1492,1504261105521385542),(1495,136905507045564),(1496,1099010266178748588),(1497,968389380820631698),(1499,123158188392481),(1500,136905037152370),(1501,130307766091982),(1502,132503232192687),(1503,7416311777694326096017),(1504,7416460396482029322385),(1505,1121523315976511662),(1506,869298093518282912),(1507,179773641162792),(1508,1058466322848104590),(1509,113643491624268673533354039),(1510,111829881547431942942285874),(1511,106113677393936),(1512,1823999081979174918),(1513,8707921672960638042284),(1514,134155989352568),(1515,1098979471732318311),(1516,8671005660219421343883),(1517,13355924648408021327914),(1518,120410953375858),(1519,132505916514461),(1520,106113677795356),(1521,1117025764669620397),(1522,126451555590243),(1523,113643749955257346237980728),(1524,102816485367922),(1525,133605361377415),(1526,990912328102273181),(1527,810742501195522185),(1528,1117025764334076084),(1529,16711753912),(1530,12685107368),(1531,118209782145048),(1532,131951059410991),(1533,126457662332999),(1534,136904701386921),(1535,11437499272096421175318),(1537,132504910102716),(1538,85768014356507),(1539,75264524642109965081100456),(1541,15101132960),(1543,1630433370859986986),(1544,133605361377481),(1545,869298093987987513),(1546,96718788444595699669393440),(1547,11437247068317056942099),(1548,13651712112015071395890),(1549,1504258906229694478),(1550,6936696433977169379421),(1551,96718529974000387191210001),(1552,10847144907794660253719),(1553,1842038771873669164),(1554,7084391982655930638369),(1555,6125540256393235927987932551790632),(1556,13208337187768711438383),(1557,1914089222441812010),(1558,1085496717511073962),(1562,869298644347756697),(1563,136905506693301),(1564,1085496718316142761),(1565,8486466158036507517062),(1566,1058466872939839676),(1567,133057081778349),(1568,112443752355270242096021554),(1570,132506923532405),(1571,136905506914492),(1572,14314948153214964662301),(1573,13872496542763753201720),(1574,4722803383716653826077),(1575,11437526291494759424041),(1576,7084401006901038776476),(1577,1010267275124060900622499700743),(1578,3911169165217732329512),(1579,136905641304271),(1580,1121529913650503862),(1581,127008425427101),(1582,8195009592078595304595239553302568),(1583,950361788171845811),(1584,133605428469948),(1585,8670987648569691422859),(1586,16174424142),(1587,132506990379184),(1588,100615582834826),(1589,7416419864085382987921),(1590,16375324733),(1591,1121523314298642585),(1592,38689869460746878073782314),(1593,1121528264047468751),(1594,15101304977),(1595,123709823328401),(1596,74962330125726604397609141),(1597,134154512908402),(1598,1121512869139513513),(1599,136905573703833),(1600,16711590041),(1601,316947410622438421332469669935),(1602,136349643120727),(1603,1062978719373934731),(1605,1008927826391924880),(1606,16712114290),(1607,16711614578),(1608,136905372786872),(1609,4722803383716654194720),(1610,8117346603139205382289),(1611,119859250946183),(1612,66498483964537087903039633),(1613,16711852216),(1614,55617266144289887205113992),(1615,1121529913650028701),(1616,6789217058629136621718),(1617,36574175430877293685628960),(1618,38689869402176441069002778),(1619,127556637737062),(1620,126447528566823),(1622,1121530463137374361),(1623,7859141725703172726934),(1624,129757070459037),(1625,111829881506892948957519927),(1626,71333560125763489681875089),(1627,1824007880823758854),(1628,108203104088588605979025455),(1629,1117025764267008173),(1630,1099010266178789557),(1631,15975961310911032246286),(1632,11142887365099632590862),(1633,1080963428250927248),(1634,83569393803297),(1635,1085496718316282025),(1636,127558852329543),(1637,83569393999959),(1639,869295894763380881),(1640,71032730817082911062605962),(1641,8892389113697733558444),(1642,8671005666816961405067),(1643,581901340037648775830119596206),(1645,127008023109782),(1646,1094495670428688586),(1647,9039994594235728453839),(1648,38690090848697360352739384),(1650,7121271971551621914777),(1651,4722875446808451342353),(1653,55616786528941771397922950),(1656,279806791223248854758038175773),(1657,119857236893723),(1660,1058466873409659027),(1662,8671005660219421368459),(1663,1499200),(1664,8080642294766793973914),(1666,55616380669045303061651592),(1667,74962330125735402235445422),(1668,48362825755862776908226697),(1669,14094090326),(1672,56825306493165181198278796),(1673,120410617389210),(1675,118207903088787),(1676,74962330125735402503880878),(1677,8892389113697934983342),(1678,1035941177348661382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0c405807b0dc5 0x18bc3fa470d9052 0x5f43dd462f8fe2 0x152423587718fba) (w 0x203c0df870c8f1b 0x20ac41485a708d6 0x1c5c317878d104e 0x24343b185490fde)) (q (w 0x59435283930eba 0x1a943ae87b88c5f 0x1fea317c62f0f36 0x14e2319c8010c66) (w 0x154c2aa85290dbe 0x14e631785511236 0x246c29c85810c65 0x201c3f8830f0fee))) (q (q (w 0x1d1229cc62f0aa2 0x131c3ff8803037e 0x14e42ab83930fde 0x155451e88070fe2) (w 0x246c0b283790aa6 0x131e3fa862f0aa2 0x131a29cc0891369 0x2002263c1650716)) (q (w 0x22435943298652 0x18be2fb8ace8aaf 0x2fd4319c63f135d 0x18fc0b2870716b2) (w 0x2d62352c4c703da 0x59436e86b3951a 0x1b763cd84c70c7e 0x1b7437884b90d65)))) (q (q (q (w 0x1a9436589af0662 0x131c31f816503da 0x2eea0f6c1650716 0x2b5c31f86630aa2) (w 0x7b42aa85530aa2 0x5941c88165098e 0x7b604484d682cb 0x15aa263c0890add)) (q (w 0x22428a44d78112 0x144e04485128a2b 0x15b2288c0890a21 0x2242b4456b8112) (w 0x137604484dc8ad3 0x136a26fc08909bd 0x22428b44db8112 0x136604484d88a2f))) (q (q (w 0x11322b6c089114d 0x224225444d8112 0x114604484508897 0x28322b7c08910f1) (w 0x2244ec46a58112 0x1b7604489da8d67 0x21da36fc08910e1 0x22436346f18112)) (q (w 0x1c1e04487b08d8f 0x226a386c0890f5d 0x22433f47178112 0xf5e04483d68cff) (w 0x27523a2c08914b9 0x22452d475d8112 0x105604484148ec7 0x21ea3c6c08915dd))))) (q (q (q (q (w 0x2243b4479b8112 0x1ebe0448b388ed3 0x2aba24cc0890931 0x2243cf47b18112) (w 0x10fe044843e8f3f 0x220a3dcc0891485 0x22446647c38112 0x1f8604489d28f9b)) (q (w 0x212a37fc0890dfd 0x22459a47e78112 0x1fae04489748fd3 0x21623c8c0890f21) (w 0x224626480f8112 0x20860448c709023 0x23e2413c08916cd 0x2241f048298112))) (q (q (w 0x20be0448c9287c3 0x328a418c089165d 0x2244c348338112 0x20fe0448ca4906b) (w 0x339a420c08919c1 0x2244a048458112 0x75604481d4908f 0x1d62114c0890451)) (q (w 0x2242d647598112 0x212e044888e8b5b 0x2cda044c089151d 0x1d0426e48598b8a) (w 0x4ee09d87f090bf 0x27b2179c2f31165 0x20144ce864113a2 0x1bfe09486fe90cb)))) (q (q (q (w 0x1442432c90d10c9 0x95c3f74867880a 0x21c60118b5a90d7 0x1c8243bc06302d5) (w 0xcea27ec4fd0a02 0x2324263487985b6 0x15ac21b861290f7 0x2b8a43fc7510efe)) (q (w 0x170e33486670b86 0x1722441c52d0ad5 0x1c07b488596d6 0x76c124488b8006) (w 0x16f419381f8911b 0x19244f541f98396 0x21ee43d892e864f 0xe8a447c88d184d))) (q (q (w 0x1a640d5830706be 0x6dc0de81fd0406 0x1c4c47d824d0496 0x1c5c4638568912f) (w 0x15ca44dc68309e6 0x110c2f448a78aa2 0x22e6102875c9167 0x14e2466c9b308a9)) (q (w 0x122428b48cf8912 0x199c16b867491b7 0x1a2440148eb8c96 0x2ac40348f38fea) (w 0x24163c381b291f3 0x1e3a48ac24d0fdd 0x13523c7c1bf0542 0x6542b940cb8196)))))) (q (q (q (q (q (w 0xa8417844d58aa2 0x246e38f86629233 0x10b2491c46f1815 0x23e2497c6030bee) (w 0x24444a0c6510126 0x2b2c05548f391e6 0x278c55c85849223 0x29f22e2c5c51226)) (q (w 0x2284400494d8dbe 0x20324a8c7f31143 0x2036409881d1052 0x2aa409c4890a25) (w 0x23f433a481d8362 0x256e24484de92af 0xe9438888c70aad 0xd745db88f30fea))) (q (q (w 0x1b622abc46708c6 0x155e2ab83051936 0x2ac22f8605159d 0x315c48845578aae) (w 0xaca2abc5570a52 0x60c3ac42b38006 0x179421d89fa8307 0x25762ab87f69223)) (q (w 0x166a497c92f0ce1 0x19fa4b4c9e907f2 0x9bc30949759252 0x25344948656930f) (w 0x1d0426f46578cfe 0x26865b2870c9323 0x19fa4d3ca1d0d8d 0x11bc0ad49999332)))) (q (q (q (w 0x26b626080d69357 0x200c3fd8cf11001 0x1f743fb87f30ffa 0x26d62ca86629367) (w 0x21e633188790cd1 0x31da4dfc7730cfd 0xb0c34b49cd98ea 0x2762d2809c8d2f)) (q (w 0x274633a86490285 0x15ca4e9c52f0a29 0x192c5d849d5833e 0x6444d549d98362) (w 0x276e39987169357 0x128a4ccc40b1331 0x277e25c851b018a 0x1f024f0c8e90cfd))) (q (q (w 0x1f06126824f0f96 0x1f2e27784f10e41 0x2c82391c9db0e45 0x279627a84c711fe) (w 0x203a4e9c12913a5 0xe640be836311e6 0xf2c42f871693cf 0x147c0f2852290bf)) (q (w 0x27ae479870c93d3 0x201a2edc9bf0bb5 0x1fd24dfc7f50fce 0x1fc24f7c8f3129a) (w 0x18142e549bf937e 0xa843ae45cb835a 0x27ce132824893e3 0x280647d8bf90495))))) (q (q (q (q (w 0x123a505c4830a2d 0x123e26e84df095a 0x179a256c6a30f65 0x2fca118c6770462) (w 0x2582351c5730766 0x117c36c88fd15d2 0x28462108c62941b 0x472256c4ad1829)) (q (w 0x6345df4a178062 0x26e64dc84769437 0x5a250ec421109d 0x119c4fd4a1f8262) (w 0x1fd24fdc5f708da 0x1a1c3fe4a21901e 0x252422c4a359006 0x200a22cc80513d6))) (q (q (w 0xf2c4ad4a398c2a 0x22ce21d88b292b7 0x1c5a51dcb851005 0x12ec2534a4391e6) (w 0x21da526c6671493 0x5d43c28bb7026a 0x296e4058a20949f 0x29760ba80a7176d)) (q (w 0x161252dc08514b5 0x29a64e487a1084a 0xee00180650075 0x1372032c32b0cd1) (w 0x29be27a84dd81ba 0x1152538c0031875 0x29442924a738876 0x29e6091816a94a3)))) (q (q (q (w 0x1b6253dcb710121 0x2baa53eca070926 0x13cc4364a7f8a86 0x2a365b6889890db) (w 0x255e1e0864912ad 0x2d4226bc4f309ad 0x18c2547c3c10922 0x1e1254ac645092e)) (q (w 0xccc1dc4a999a26 0x1dc43fa4aa98512 0x18b631f862c955b 0x23ca4aec66112b9) (w 0x84c5c54aaf8cc2 0x2aa60cc8aa88427 0x2c4a2fdc3c30bf5 0x1a2460a4ab78a86))) (q (q (w 0x7e614681f88d13 0x8a2146c6870ad5 0x247c0cd42298d06 0x21fe343887e8337) (w 0x75201dc1ad0075 0x1a2c25641d58d06 0x247e1e08890895b 0x26e2425c6811095)) (q (w 0x1a2c3cd49b98782 0x2b5e0c088109573 0x296a044c6850111 0x23cc1d3468591e6) (w 0x194411443a78732 0x1a0634088408453 0x1e6a0eac65103a9 0xf0c4dc46878d0e))))))) (q (q (q (q (q (q (w 0x1a2e3458ad69083 0x1fc24dcc4f30ff9 0x19b4291496392c6 0x213c58d435386a6) (w 0x296e0cb85728cdb 0x248256bc37d1655 0x201c40187ff17f6 0x48c60e4add8ff2)) (q (w 0x20ea571c5170a22 0x1ffa41bc8371836 0x14401d483b9096 0x2bae5fd81ec8077) (w 0x2442318c6ef0c61 0x12c0b945f98bf2 0x1bc20a0c1450282 0x1440a246ef8626))) (q (q (w 0x25f64be897295db 0x2bbe0ba816f0f09 0x201a137c26f0cad 0x2f9c4034af992c6) (w 0x30144184b018ffe 0x17e62fc8a26960b 0x200c3dd83130f3d 0x1ffc3f888070fa2)) (q (w 0xfe423c479f8ffa 0x289e30d86030dee 0x8ee623823b13d9 0x200a3bac7750899) (w 0x27b63fa837786ee 0x322586c0e91a09 0x191c46540c981d2 0x5060a0816c9627)))) (q (q (q (w 0x19d258dc3cb03d9 0xfe41e28645069e 0x2ddc2934b2b89c6 0xdc05b4b2f8a4a) (w 0x17fc4958bae966b 0x277421383249257 0x1052192ccdd0936 0x1b52225c44b0866)) (q (w 0xd241a380450446 0x1f4418e88068447 0x1f741b183ce8dab 0x13cc5f587f8966f) (w 0x4ec27c885e9673 0x33450f4b498ff2 0x21c0168ad4943f 0x2d265a487d0810f))) (q (q (w 0x1c725a7c4b90285 0x1cb430a471d980a 0x26a2396c5a71836 0x111a4d4c8050b02) (w 0x2d662a889cd071e 0x15445ac838f1559 0xdf419683b896b3 0x2ab40bb82930366)) (q (w 0xccc59a88de96bf 0x2cd62a48551035e 0x2a1a5b0c401016d 0x2d9646f853b02ca) (w 0x200c335872d100d 0x2fe45c187f70ffe 0x2d8419b8b650ff2 0x2cd45af81b111be))))) (q (q (q (q (w 0x5dc46e8aad0fde 0x1cb65ac85490aa2 0x2d6603d826707c1 0x73a5afc44f0fed) (w 0x20120e7c54d0a92 0x1c743f84b61975e 0xb6408c471d8ff6 0x81441842d9823e)) (q (w 0x25c44af8b6296cb 0x26725b3c9490df6 0x1f224ffc5f713fe 0x30e23e4c7cf0b4e) (w 0x11d4556427b84f6 0xf4e1e9858c96db 0x1f6c3e789cd1085 0x5f60bc817d0302))) (q (q (w 0x1f3e101807d0c49 0x8c23edc0df182d 0x18cc51742318bfe 0x3182421cc470d96) (w 0x31c3334a2f8aa6 0x5e60bc87e4818f 0x22523f2c4f30f35 0x1ccc2284b6f840a)) (q (w 0x2dd6238898c96e3 0xbba5bbc23b1085 0x1d84611884709a6 0x19fc3b3858f0afa) (w 0x202a5bfc6c70dea 0x100a5c2c46508c6 0x109435e41f783ee 0x2d6e5ad83e30807)))) (q (q (q (w 0x11e43c084410a3d 0x59a23ccc110936 0x25d430a449b871a 0x2e1e1c68bb692eb) (w 0x20025c4cb7d0ae5 0x2e2e3ff87fb179a 0x15c43dd4b8d8ff2 0x20ee132883a8ae3)) (q (w 0x1464086cb0579 0xe4419580eb0606 0x199c26183c48d97 0x3ac539811d17e6) (w 0x6c01480210656 0x23cc3cd401b8d96 0x1fe4665838d0043 0x20d440140298036))) (q (q (w 0xa601487fc823b 0x155a261c5b91615 0x25d440146cb871a 0x200c13289749727) (w 0xe3447983950fde 0x130c67f8b0b0b4a 0x130c3658c728987 0x5d45c484468987)) (q (w 0x130c42480288d97 0xa400d849a8053 0xf9444e401b8986 0xf961908c9c8053) (w 0x130e44880d30231 0x1e1244ecabb0365 0x5d45c3802d0986 0x1b62261c0eb071a)))))) (q (q (q (q (q (w 0x130c24d4b8793f2 0x19d456583888937 0x30405e89828713 0x1441198a12817b) (w 0x8ce21087a107c6 0x1e1455681751285 0x241e48383468987 0x250e4c58a510011)) (q (w 0xa524c5c2651299 0x195c3f44295835e 0x7d42e6465784ca 0x232435241f58b3a) (w 0x29cc1e24a139132 0x29f653e816494a3 0x190427386310ccd 0xf8c52846318926))) (q (q (w 0x235646a851094a3 0x2e96503849314a1 0x1e24dac9b509c5 0x2c7c2b5402b8056) (w 0x6f403b824e80f3 0x2c7e5088cd080ef 0x25325d5c54717d9 0x28218cc25f0632)) (q (w 0x1e6c08484fd0872 0x28638b86af0cfa 0x61c18e850310f5 0xc762818ab88213) (w 0x137221cc31305dd 0x19bc4b044dd89f2 0x19be0ce857289fb 0x1a6a43dc70b0c5d)))) (q (q (q (w 0xb740d94ab9825a 0x7cc0f385a0975b 0xa742438626975f 0x1ddc3bc868d0e32) (w 0x78430685f50c76 0xfd402180110456 0x23ec591824f104e 0x252433f87670d8e)) (q (w 0x15dc2ed84350e1a 0x121e4ed8ba8853b 0xae22fac53b14f9 0x139c59580bf05fe) (w 0x11a415a8493102e 0x244a17fc5f5133a 0x2632234cb77039e 0x229c22345f59822))) (q (q (w 0x2eca3bbc1750c1b 0x12ec3d34779894e 0x17d62fa816493b7 0x2b140638ae70b01) (w 0x30dc1c684690c7e 0x2cae5cd8804818f 0x144e2b384cd0a25 0x101c03f83cd089d)) (q (w 0x13c427785670a22 0x14ac29686e6879b 0x137c0568512880f 0xf361e58b1b079a) (w 0x1f5a030c0611009 0x151c45d452d998a 0x22ee46b88048faf 0xa844f88a191341))))) (q (q (q (q (w 0x201c3f487fc91af 0x1f6406e88149433 0x1a0e34184c68fb3 0x2004102855d11e5) (w 0x2e6e1c588f28abb 0x215e44a88571971 0x2ed642b85a50cc9 0x300a5ddc661122d)) (q (w 0x118c3fb4bbf877e 0x2eee5dd88f297cf 0x1dd42ec4be797ce 0x93c34f85d68eeb) (w 0x267234fc1bf0aee 0x24345dd86750c9a 0x2b3a326cb151776 0x19365dd864d08de))) (q (q (w 0x1932218c4310ff5 0x248a326c8f315ee 0x2c565dd88f3075e 0x1dd425d842d0651) (w 0x26742f686030cea 0x20042248b03121a 0x114c402477591e6 0x25cc34f83c10ff6)) (q (w 0x319c3f985ed133a 0x1ea440084490716 0x1ffc0df824f0db6 0x2c543f88be70eea) (w 0xe345dd864d0516 0x2eec434855d11e6 0x2d52326ca3508a7 0x187e24185750c3e)))) (q (q (q (w 0x2ed234fc8dd1705 0x1dac3c783050c6a 0x1b6c3d485d70c16 0x194444a857710ae) (w 0x114c2ae87ff17f2 0x8fc23887f31786 0x182e46f88f30716 0x19dc35184431461)) (q (w 0x31c40285850c16 0x114c479838b0c9a 0x31d42b9460b9002 0x1fc23b5c19f0db7) (w 0x182e479838d0c16 0x1fdc3e688e70651 0x157446e8bf90d3e 0xebc305455d88a6))) (q (q (w 0x18fc11c460b91e6 0x182c2ae42399212 0x1dac479455d8c9a 0x20122aec64d0aba) (w 0x157433542398472 0x191c65e445388a6 0x268c587899e8abb 0x182e47983371542)) (q (w 0x20143fc813b0e39 0xfe406383051496 0x14a429d88df17e6 0x15cc479838b071a) (w 0x229c46e86010fe6 0x1984479838b0ed6 0x1a8c1e2463f91e6 0x16fc46f8c3c8c8f)))))))) (q (q (q (q (q (q (q (w 0xecc1d78c9b1652 0x193647984530c7e 0x1a7e3268aaf18e5 0x3062351cca9197d) (w 0x1fe424486a30f2a 0x1c765c187f30542 0x1de4594800507f5 0x20b21fdc38d1496)) (q (w 0x1a8c38e8735106e 0x20141d98c9b07f6 0x2abc3268b9b018e 0x18fc0cf869f1706) (w 0x1cac32343fb91e6 0x31c2c183fb0a76 0x19345cd83b31936 0x1fc431f88f308a6))) (q (q (w 0xb72063c8f3071a 0x2f4a1fdc453121a 0xfec335463f8716 0x31c33543fb818e) (w 0xa141c0887a8c8f 0x114c47986470366 0x14a45b343fb87f6 0xfec66386468c9b)) (q (w 0x346234fc8f308a6 0xa2c43d89ff06de 0x31c1fd869f0c8e 0x31e229823f11e6) (w 0x23cc063819d1245 0x31c0ce860b0cd6 0x198451a80c791e6 0x22f4402436f91e6)))) (q (q (q (w 0x5d4532858887f7 0x31c1b7891688a7 0xdbe33089d8818f 0x31e47980c71185) (w 0xdde3fa837713dd 0x2734223460b95f2 0x211a323c785155a 0x31da335c6150742)) (q (w 0x16c4335469f91be 0x19ae06386df0efe 0x2ab434fc46f0d3d 0x14b629687d48d47) (w 0xbd238ec06b0365 0x31c5c942f5818e 0x1cd606389748e57 0x3442008ab30235))) (q (q (w 0x11323bac1af1586 0xc1c11143c98792 0x1992111c1df0542 0x200c4ba85a50c96) (w 0x964147832f018e 0x18d4214432f9706 0x1bbc4b6856e8ccb 0xaf23bcc0c70a06)) (q (w 0x15fc40242bd8c3a 0x1e3e45488048aff 0x20122c2c61d0b09 0x18a4402462b8c56) (w 0xea606383a88c53 0xaea1d1c0c70745 0x187425342bb8c3a 0x131e06384c6894f))))) (q (q (q (q (w 0x1972322c6451009 0x31c32f465d818e 0x196606386588cbf 0x201232dc0c70cb5) (w 0x125c40244938926 0x129630e84a4892f 0x2012254c61d0951 0x127c40244a18942)) (q (w 0x184e0638612893f 0x1842307c0c70c1d 0x31c2b54611818e 0x15a606385688ad7) (w 0x2012320c6411009 0x31c1d242b7856e 0x18560638614874b 0x160a3e6c61d12f1))) (q (q (w 0x31c31b45838c3a 0x1f5606389bc8c6f 0x1aca2b7c0c70add 0x31c36e46b3818e) (w 0x17ee2fd88048dbb 0x292a416c61d12dd 0x294c40248378c3a 0x1b7e06386de90af)) (q (w 0x2012378c0c70de1 0x31c36340fb81f6 0x1c1e06387068d8f 0x1c5a386c0c70e19) (w 0x31c33f4717818e 0x21a606389b68cff 0x20123aec0c70eb9 0x187454448a993f2)))) (q (q (q (w 0x21364268804917b 0x2a1a479c61d1501 0x1874579490d8c3a 0x25b630e8a82922f) (w 0x2bc24b7c0c71509 0x2c9c40249758c3a 0x267e551880492f3 0x2012209c0c70825)) (q (w 0x31c3cd48ef91de 0x26de58c88048f37 0x1da24decb791009 0x18744bf4769818e) (w 0x27be30e8b9492ff 0x1ec224cc0c70931 0x242440247b1818e 0x6a606381a89213))) (q (q (w 0x19f23dcc0c70f71 0x18745f1467d818e 0x27fe52c880493f3 0x2fc2347c0c70d1d) (w 0x2b4c4024a358c3a 0x227e44f88049497 0x1f82529cac91009 0x304440247e1818e)) (q (w 0x26964d2880494b3 0x1e42157c2af1009 0x31c4074791818e 0x29966238804901f) (w 0x12ca540cc591009 0x31c40844b3818e 0x41e08388049023 0x209a410c0c71041)))))) (q (q (q (q (q (w 0x31c2724827818e 0x20a6063882889cb 0x20c2417c0c7105d 0x31c6414831818e) (w 0x21f6063887c9507 0x193a41fc0c7107d 0x31c422464f8c3a 0x2a1630e8cba908b)) (q (w 0x337a543c61d18f1 0x31c2a74a898c3a 0x2a8e30e8c3e8a9f 0x1d62423c0c7108d) (w 0x31c2d64759818e 0xad615a88048b5b 0x2ada557c61d1a0d 0x29d44024ab38c3a))) (q (q (w 0x14de30e853694eb 0x2012303c0c70c0d 0x31c312416582ca 0xbde06382f68c4b) (w 0x20123c5c78b1009 0x337440240d581aa 0x2b2664f8804956f 0x14e2079c0f31009)) (q (w 0x31c3714539818e 0x220e06388828dc7 0x2532467c0c7119d 0x31c44b494d818e) (w 0x2036063880c912f 0x2012316c62d1009 0x30dc40249139226 0x60e063818295a7)))) (q (q (q (w 0x27c24f0c0c713c1 0x31c3a749f1818e 0x1efe06387be8e9f 0x217a4f2c0c713c9) (w 0x31c2ed485f818e 0x266606389988bb7 0x135a391c0c70e45 0x187452644d7818e)) (q (w 0x28e60638a38949b 0x116253fc61d14fd 0x31c4d044598c3a 0x2a5654a88049343) (w 0x2922534c61d14d1 0x18745974a498c3a 0x8ee11d88048c3b 0x2012421c8431009))) (q (q (w 0x2b14402492b9256 0xc961928804958b 0x201256bcad71009 0x31c4d34af19626) (w 0x9be063826e934f 0x261a579c0c71691 0x31c45c4987818e 0x2c060638b009173)) (q (w 0x2882377c0c70ddd 0x18cc4024a21818e 0x2c0e59c88048c67 0x1f3a582c0c71609) (w 0x29f440247cf818e 0x28be517880494fb 0x201218cc0c70631 0x31c5b24b0f970e))))) (q (q (q (q (w 0x42606381089627 0x1e24c5c0c71315 0x31c32b4079818e 0x2c565d288048caf) (w 0x201258ccb771009 0x11e440246318c62 0x9ae135880488f3 0x2dfa050c0c70141)) (q (w 0x31c3f24b27818e 0xa76063829c8fcb 0x121a2cbc5971009 0xbfc4024487818e) (w 0x11a6234880485ff 0x235a2fac5f51009 0x2cb440240c7818e 0x15762ae880491af))) (q (q (w 0x2452321c6431009 0x2dd463b47bd8f7a 0x1f065c187c0900b 0x2f6a48ac601094d) (w 0xc344d34b298aee 0x1c243758bfe965b 0x19d43018afc965f 0x15dc6154afd8cee)) (q (w 0x184c4014b398cfe 0x200448182a69693 0x169c5914b658ffe 0x2dd61508b8a96cf) (w 0x1aca5bbc7971881 0xa8445c4b798542 0x4a609488ce96ff 0xf0c20e854311e5)))) (q (q (q (w 0x2e4e39e8706970f 0x2f7421d83250859 0xb5c19e4325956e 0x2e5647083b8867b) (w 0x59252dcb7d14b5 0x65c4534b7d8a7a 0x2e9627287f49737 0x5f6415817d0fd9)) (q (w 0x319a3f6c3870f09 0xa14633482b8c0a 0x20aa302cbb70c0a 0x1fb2143c605050e) (w 0x18160ba89230702 0xa1c3f6c1751245 0x19f43fe42878c0a 0x20ae3f387f48c0b))) (q (q (w 0x163c5dac7670cfd 0x2576224895c9777 0xe9240cc9a71031 0x2186187865b10c2) (w 0x323a5e1c5290cf9 0x9fc43d4bdb860a 0xbb461082ea84ff 0x2e9c392842897c7)) (q (w 0x2f9e37b8bb68e4b 0xdf45f74beb8aa6 0x130447083b90242 0xa3c3fe817b0dee) (w 0x1e1414381751382 0x2fb43db858897db 0x2fae5f58bec8f6f 0x1df43bac32d0ee9))))))) (q (q (q (q (q (q (w 0x1edc1438b95051e 0x2fb40ba8beb0706 0x6fc53687fe8f6f 0x10343ff4beb836a) (w 0x209c5f6c1b5037e 0x8141c183b904b2 0x2fbe40087f31186 0xf409688811161)) (q (w 0xbbc03a800d0532 0x98412e84d105d6 0x209c47d86f50e92 0x8143fd86c70e2e) (w 0x9641dc83051002 0x2fb44008205104e 0xe3c3f7852902ea 0xe0c1c687f10fe6))) (q (q (w 0x154c2aa83c51006 0x22061c587b70a8e 0x201a458c4f30d01 0xbbc458813b066e) (w 0x2c9a5f6c38d060a 0x209c2d3892103fa 0xee46478259100e 0xe0c0ba87f917da)) (q (w 0x1d9436386f5037e 0x2c9e1c687f10e0e 0x9645f6c84b100d 0x2fc61c183b9191e) (w 0xc1417780d9115d 0x1b1c37a8b2717e2 0xe2c46187f3037e 0x1fc40ba88750ffe)))) (q (q (q (w 0x154c2aa83c51006 0x46a593c38d0b9e 0x139c3e884a70176 0xbc418280d90202) (w 0x1b1c37a81bf16d2 0x74a05dc2a102ea 0xf7441b4bc5978a 0x2ee1e280bb0ffe)) (q (w 0x32dc0fd80770315 0x15e43af85eb0d7e 0x1fda03bc5750b9e 0x1dc2c383cd19ae) (w 0x156c2888575080a 0x1fe446784891966 0xe6429487f30176 0x23ec11f87fb028e))) (q (q (w 0x1d243a087330d8e 0xe2c38389310e2e 0x1edc4408b271186 0x151c2a9838d0fe2) (w 0x2c9449f40778aaa 0xe345e240bb8006 0x154403b87fc879b 0x5e22a9c55102ce)) (q (w 0x1f7c4124179830e 0x5da0bcc52d02f2 0x11c62a988df08e2 0x11c4296c17b0ff9) (w 0x16142cf44718aa6 0x1bd419c8a85036a 0xe2c3638305066e 0xffc1fc8401016e))))) (q (q (q (q (w 0x6c455188df0e5a 0x27042a4847102ea 0x154e556838d0fe2 0xdf41dc838f1985) (w 0x11bc20088c1016e 0x11c40ba8b350a92 0x237c4e08553155a 0x152663a846f9382)) (q (w 0xccc019853f016d 0xdf41e781b30ff6 0xe2c3f9835d0702 0xbc418889548aa7) (w 0x320406c88070d66 0xafc36386f5023e 0x7f447e80350aab 0xd1c3fd8127024a))) (q (q (w 0x1fcc3ee83cf0fc2 0xbc21e7c6c70d4e 0x1a6406c859f837a 0x120c24687f909ce) (w 0x1bd415085390252 0x4a64f882030d8e 0x122c3ff8a670ff1 0xbc405a81bf0906)) (q (w 0xd42aa811f01b2 0x6ac09487fb11fa 0x80c6408807189e 0xd9c0a4815113e2) (w 0x14a415f832d079e 0x1b1c37a87170fba 0x1fcc150838f0fde 0x1e141c687f10716)))) (q (q (q (w 0x5d4238846f0a92 0x16140fa87fe816b 0x2da454281b5037e 0xa0c1dc8305066e) (w 0x154c55480b50366 0x1fbc36386f50d4e 0xe2c3f982a1071e 0x1edc3c2838d0fe2)) (q (w 0x11bc23881750a92 0x4a62678a98816b 0x1cec2b184af1635 0x22ec05f89a482a3) (w 0x12dc3d841f591de 0x12243c643cf890a 0x1bd4363446f8e2a 0x45a257c2f1090b))) (q (q (w 0xc3c1d2402f805e 0x154e24489a0899f 0x155636387130745 0x18fa2b1c5290f11) (w 0x98c4cd463f871e 0x24e43fa87bb0cfe 0x24dc5db472d80ea 0x28458e8a008e77)) (q (w 0x1b1c3428319062a 0x1d424886d90306 0x1fd43dd818904c6 0xc1452640a1871a) (w 0xe343fa87bb0306 0x169429480788307 0x1b6440189131632 0x2fdc05081830926)))))) (q (q (q (q (q (w 0x6243f782630012 0x201c1c687f50f76 0x7c060808f03aa 0x9340dc831e80f3) (w 0x203c11288e9058e 0x1cb407f867f0eb2 0x1ffc0ea807901ee 0x98c00f82e100ea)) (q (w 0x624060808f0fde 0x1e61c687f50f76 0xf5411281db178d 0x92c12684f1002e) (w 0x23a416384db09be 0x19fc3ac880f0e7a 0x120c0c482630e0e 0x161c1c687f50f76))) (q (q (w 0x1fbc03a80d90ff2 0xbec5448666802f 0x2fdc08488070466 0x1fbc3fa80090f76) (w 0x1e4224801f002e 0x2861c680c1011e 0x6d440185a50dc5 0x60e4e48b0915b6)) (q (w 0x201c0c180a10b09 0x1e400b8bf70212 0x1eec1c687f504c6 0x1124060808f0fde) (w 0xbec64740a180ea 0x2fdc08488070142 0xe343fa8079002e 0x23c22487ef0f76)))) (q (q (q (w 0x17b430840178182 0x93440185e90b16 0x23a44d5880109be 0x1f74102877f0e7a) (w 0x1cb436f87070cfe 0x216c02a826313ce 0x2407b87bb0fde 0x1d400f8939011e)) (q (w 0x1fd4060848301b2 0x1e63fc87ff071a 0x24634801b1909 0x4260c888dc8143) (w 0x1f7426d80a11116 0x98c38389e70e7a 0x30424180d90fde 0x1fcc3fc838d0fea))) (q (q (w 0x12a42fd41838f76 0x1af4211814308c6 0x1cf426f83c70306 0x120c3fc8bd90e0e) (w 0x1194060839101b2 0x1c9c448418398d2 0x170c49641d588ce 0x129464742338786)) (q (w 0xcac0ea80c10466 0x3ac3fe8229100e 0x75403c818283ab 0x136a03cc3910fe6) (w 0x222c05081839726 0x30424180d900f2 0x13cc0c140798ff2 0x2b440eac7f9100e))))) (q (q (q (q (w 0x120c06c84a30976 0x197a119c7fd0182 0x1b542d284db11ea 0x28400d8b0b100e) (w 0x120c06c888b01ee 0x1fe41c687f50182 0x2e1439540a180f2 0x3de1c687ef08c6)) (q (w 0x9bc01c81750241 0x1eec40381cb05fa 0x1942d084bd1006 0x11740a1846308ca) (w 0x137c1e380f70b4a 0x1fd4383873d09b6 0x2841ca80eb071a 0x36424187f900f2))) (q (q (w 0x115449c801680cb 0x1c1c39e84df078e 0x1943fe82330846 0x1fe4060848301b2) (w 0x1b52032c0a118d2 0x283a03cc3050cce 0x200c1c687f51316 0x118c232857100f2)) (q (w 0xe343fa81430976 0x199a03cc06501de 0x2864cb8a6905fa 0xc7440340f7810a) (w 0x3dc00b80a08397 0x1ff45fb87f50396 0x12ec077838d02ce 0x2403c83c10926)))) (q (q (q (w 0x28603280c11092 0x1f7429788d50ad5 0x1014027805902d6 0x120c00b81a508aa) (w 0x304424800909c2 0xe3403c81670ffa 0x1fec25c84bd01de 0x28423380650922)) (q (w 0x244c32b88068143 0x129c1ca83ff0fde 0x1fd420d8423078a 0xe3403c81670ffa) (w 0x28436c880301de 0x19406088490012 0x1ff400b845481ef 0x19427080f700f2))) (q (q (w 0x185200bc0a11122 0x5ac55640658b4a 0x103458a407982ea 0x125c1e240a194d2) (w 0x252c5398585081a 0x1e207bc01f0b46 0x5aa03cc0510092 0x644027c04f00b2)) (q (w 0x72e4c88716834b 0x212a119c18d10ed 0x118c337880313da 0x201c3ff88d908ca) (w 0x9407b8017012e 0x5c06080fd004e 0x12ec088866685f7 0xbec46c81430ae6))))))))) (q (q (q (q (q (q (q (q (w 0x120217dc017012e 0xbec25283c112ba 0x3f4013801f14e6 0x265a17ec0170182) (w 0x1f341e082fd08ce 0x146458c80c1094a 0x3f400f802708aa 0x1f1a17ec0170182)) (q (w 0x60a137c4f304de 0x120c06c88071372 0x3dc17e82fb0ff2 0x30407e8027004a) (w 0x16a428340f7802e 0x136c28884370b4e 0x1d043a486130c2a 0x27b436f87170efe))) (q (q (w 0x120c3ff88030ff6 0x3fc3fc866f0aca 0x10bc59584050956 0x36404b8b9d08aa) (w 0xc25183c3003e 0x9c07b84a9004a 0x120400b80c101fa 0x3dc25183c30782)) (q (w 0x9c15940978182 0x3f404b8961003e 0x12ec1e18b9d002e 0x9e06080f70946) (w 0x3643fe8b1903a9 0x2e7423284a90906 0x9e06080f7004e 0x25e01384931121)))) (q (q (q (w 0x2fe412686130dd1 0x1b7c363877f11f6 0x14c3f785e90bda 0x2421286d9011a) (w 0x24fa07bc0750926 0x23a0c1cb5b0afe 0x30407b42b38182 0x13840768183012e)) (q (w 0x115207bc017004e 0x30407680f713ae 0x1e7a07bc02709c2 0x9459580971226) (w 0x29cc1e283ff0db2 0x3d424984e1003e 0x9c060801701ee 0x29244b0892c804b))) (q (q (w 0x9441b84b90182 0x5aa04bc02709c2 0x30442840f7831e 0x17743384183804e) (w 0x1e6a17dc7271392 0xbec17ec7fd10ba 0x3d400f846708aa 0x30452480170306)) (q (w 0x138401288370972 0x60e59e8097004e 0x19d41d6838300e5 0x59c00c801f15ce) (w 0x25c428817501ea 0x5c0608a490972 0x9427088370306 0x138404b8ae1004e))))) (q (q (q (q (w 0x2fe45a44019804e 0x15ac3aa8929004b 0x17b42a389c10ffa 0x1fbc29285e90a52) (w 0x1084201805100a6 0x1b6444880091296 0x64248894b003e 0x6601384e10182)) (q (w 0x17ba029c0c110dd 0x14c22a40738b4a 0x201a04bc02709c2 0x1cd42bb81bf00e6) (w 0x200c5fc87ff12a6 0x1dfc3f888010f76 0x1af43f78b470dbe 0x1b6404b80031122))) (q (q (w 0x138400b848301b2 0x9c5ee85850922 0x18d43d340738032 0x1ffc481845f0f62) (w 0x108c1e28b3d1392 0x16140398519082e 0x9c2418bdd0922 0x7c46640738032)) (q (w 0x1cc27080c10012 0x2fba00fc019004e 0xe2c29787dd031e 0x101420d8511078a) (w 0x2c044b1830508aa 0x1fec2418909100e 0x1d2436f879d0b02 0x25e3f888030e2e)))) (q (q (q (w 0x1fbc647838f15f1 0xbc417681bf060a 0x36404b8183852e 0x1b1c37a87fd09c2) (w 0x6403987f10ffe 0x5c00f800301ea 0x25e01384930182 0x1fc406c8183172d)) (q (w 0x1bd42c080970c6a 0x6400b87ff0d8e 0x1fbc5fc8828812f 0x60e03a808d1272) (w 0x1694176c30517a9 0x6fc65c82ef16ce 0xa843f983930fde 0x25c52489030c4e))) (q (q (w 0x364401801f0306 0x1bd440080c10906 0x1c1c49887650d8e 0x1cc00b87f10ffe) (w 0x17b4338401f8032 0x25e38687a90baa 0xbbc2d2865305d9 0x23c3f781bf1972)) (q (w 0x1ec404b840508aa 0x20dc52489030972 0x1b1c37a88010906 0x1b6204bc7070eca) (w 0x1ffc00f80970926 0x9c27080c101b2 0x5c3f880730032 0x21c42068a50803f)))))) (q (q (q (q (q (w 0xd141544097967a 0xbc405984070582 0x1bd428b851105de 0x1c5c36385db0e92) (w 0xfc41ff8adb0aea 0x1e8452881b5080a 0x1fec3fe84830142 0x278412640a18926)) (q (w 0x1cd20c1c7ef036a 0x60c2d082a98b4a 0x1d404787ef17f2 0x224440180970142) (w 0x30406c84930db2 0x200400b87f100e6 0x9c00f84e10032 0x245c5188a14811f))) (q (q (w 0x19c204bc3c30b0a 0x12e42cd80970c2e 0x23c41b8a490b0a 0x9c27080c1003e) (w 0x1e1200cc0730032 0x233200fc175009e 0x9c27082b31312 0x2fe45f6404f8032)) (q (w 0x1ce4cb87ff1006 0x115c25d842f0f42 0x1174232814308c6 0x13c43787ef1312) (w 0x13e00c80270182 0x1ddc33a835d1441 0x23e1c7825704b2 0x2064150890717fd)))) (q (q (q (w 0x32c3f8817106ba 0x15cc1c781750342 0x23c0fd820f00e2 0x24f42318465132e) (w 0x124c25d84bd08ba 0x2222038c3930286 0xa545d7833b0cce 0x27242f1838f04ae)) (q (w 0xe4c0a280710b42 0x119453984551296 0x1c60a184bb08c6 0x11944018bf90e69) (w 0x1cc2d085a508c6 0x2cec07680710fde 0x11940a184630976 0x2cf4027805308ba))) (q (q (w 0x138400b80c101b2 0x19ba027c019004e 0x2be44c54053969e 0x5d4038c8030fea) (w 0x50c23184b90ae6 0xc07a80530fde 0x640608017009e 0x2934088857280a7)) (q (w 0x50c24884930972 0x3d400c802700a6 0x30400b804f0006 0x2ab40d2845480a7) (w 0x199c305407380f2 0x19bc03985730222 0x118c49e84bd0976 0x1af422e84650286))))) (q (q (q (q (w 0x13c00180f500a6 0x5c01384e10032 0x108c58840178182 0x131c47f84d88033) (w 0x13e00b84e2804f 0x1c1c3b28b5d0b25 0xe343c585750ffe 0x2462029c38b0fde)) (q (w 0x1ffc3f887f3037e 0x14c039c7070d42 0x281c3f7838d0716 0x5c1c780d9078e) (w 0xe3400180fd009e 0x1fdc399844e80a7 0x230c5c180798e2e 0x48401984e3078e))) (q (q (w 0x59447081b3094e 0x5a407b837b06fe 0x63c1e18069124a 0xdc019847a811f) (w 0x3d407e8053011e 0x59201bc38d0006 0xe3c149408f894e 0x28b40b4806700c6)) (q (w 0x63c089803719ca 0xde1c6800301ea 0xdc09088f711c1 0xe3400180f5031e) (w 0x1ce45e8072806f 0x25e1c681650716 0x161405d89e11019 0x3cc2c040a18fde)))) (q (q (q (w 0x109c1c580a111de 0x17421e83c5012e 0x1fbc04a816f1706 0x9c4033822f199e) (w 0x63c1dc8259071a 0x25e5ee8d1280bb 0xc20f82b10141 0x58c29240a1871a)) (q (w 0x5bc29e847c8177 0x25c1c580a10176 0x9dc554825901a6 0x43c1dc80d10366) (w 0xedc0b740a1831e 0x1cc1e2406980d2 0x92c0fd838b00d2 0x3641c686c711f6))) (q (q (w 0x15cc23e4069831e 0x284034816500e7 0x9dc3f780951706 0x96402e81b31552) (w 0x63c07e80d90772 0x34c068810f00a6 0xe3400180f5006e 0x2fe466040378706)) (q (w 0x1ffa02ec7ef1706 0xf1c03c40699052 0xe343f880690b42 0xee412c87ef1706) (w 0x7cc13b81e700d3 0x63c1998aa90772 0x1acc15087f280f3 0x43c11e809582ca))))))) (q (q (q (q (q (q (w 0x4d409b80d9060a 0x63c149823700d2 0xe3403c800303a6 0x43c04a814080d3) (w 0x1a204ac0d9060a 0x63c04a83b9071e 0xdc09b81350706 0xc07e80f500a6)) (q (w 0x1a61c687f1071a 0x7dc090815f00e5 0x63c3f8809500d2 0x4d4029838301fa) (w 0xc07a8037026e 0x2b0c0d94069871a 0x63c1dc8ccf0146 0x44c1d880a680e7))) (q (q (w 0x1440c7806900e6 0xdc1c180790096 0xe3400180f500a6 0x1a61c183b8806f) (w 0x1ce0c783330516 0x1e600180391585 0xff42718547011d 0xefc1e08ad90242)) (q (w 0xa140d980d100f2 0x28b40c78ce5051e 0x4dc04a87f080f3 0x23841c5806702d2) (w 0x1cc5168079021e 0x3d40c78053006e 0xde1c6800301fa 0x1514047405390a2)))) (q (q (q (w 0xd9462440678786 0x49c09287910d1a 0x6dc0de8b7f0542 0x1e606e843880e7) (w 0x329a04ac3c9089d 0x6d41e3858b0b4a 0xc4c03c84dd108e 0x1d0436386f50fa2)) (q (w 0x4ec4f240a18e2e 0x2c62051c7d10ff2 0x30640380bb8a52 0x19443fc8c850141) (w 0x376173894c8143 0x3d6503801719b5 0x3de2a0813302d9 0x133c12c835d10f5))) (q (q (w 0x2182088c30f0752 0x16941ae8a3d188a 0x17dc30d887b0e16 0x5160e68b2a8227) (w 0x2f74210897912c9 0x58e29f8a3082bf 0x2a4a0b8c5bf10f1 0x60e4d086b30c6a)) (q (w 0x189a0d0c1651631 0x1dea0d2c58d0c12 0x15c20f3c5f31846 0x7ce0b3844709aa) (w 0x139a107c49515e9 0x15c43fa42379276 0x9c61cf867c847b 0x8ac132825f0c75))))) (q (q (q (q (w 0x1fc03e868c84ef 0xb0c1668552850b 0xa4e1c38cb48517 0x201a158c4f30d05) (w 0x13d426342b38fca 0x101c1f9848685db 0xc565b58a5685f7 0xd1a18ec0e909cd)) (q (w 0xac02f437b86ba 0x17e597874e8057 0x2d1c1d6c4831481 0xede0df80788763) (w 0x1b1a064c49f0191 0x1fbc37483bf9662 0x1c01b43c9902a 0xdbe1be836e806f))) (q (q (w 0x1e12047c08f1739 0x8b418f43d596da 0x9bc163810503c6 0x184c3fa898b106a) (w 0x202c26f81ed0e6a 0x115444883c70286 0x1fe424182e10846 0x1cf436f877f00a2)) (q (w 0xe3432388030e0e 0xe543f78497026e 0x9be24b86d917ba 0x1fcc3ee82630f71) (w 0x1fbc32387f50f76 0xe9c1a1824a863f 0xffe2118b7287e7 0xe441c6808d063d)))) (q (q (q (w 0xc7e1ff8019010a 0xc7c0288423109d 0xffc211896487ff 0x1eea137c31f04de) (w 0x4743fa43ff88ce 0x2ab2201c38d023b 0x10e63c2841b88ca 0x2a3c00b8d0109d5)) (q (w 0x108c29b813d13ea 0x27bc370445d84de 0x2b3c1ae840288f7 0x130c427866d0db2) (w 0x11ec28f80170922 0x1fbc137838d0846 0x100e18f8051026e 0x1ff408f85e10f35))) (q (q (w 0x118c1ea873f0346 0x166458f87a708ce 0xb4419182d70606 0xc33a8389035e) (w 0x1fe453f8137071a 0x29c422a88f30976 0x1174201851f002e 0xc7c028842304de)) (q (w 0x9bc42788fc84df 0xe54211831f00a2 0x1e1c0eb867684df 0x259447e84910cda) (w 0xe3c09b8393109e 0x108c3d0826f00ae 0x108c588808d0006 0x1f343d341d7811a)))))) (q (q (q (q (q (w 0x50c22b851f092e 0x213c0038463131a 0xc7e211808d03ae 0x28c42218a7f14a5) (w 0x23442788fd0aae 0xe4e1c781d70846 0x276a1eac8910c15 0x1ff21eac3d50786)) (q (w 0x46c09d85e1004e 0x12f433a838905ae 0x119c36c81a30976 0x259447e848307aa) (w 0x23435e83c7109e 0x1c07e813d0846 0x4dc1c784390006 0x75c3fc8393063e))) (q (q (w 0x1f543fe402784de 0xc7e4d387f48347 0x46c09d85e10345 0xb5c14a8465014a) (w 0x23f433a8389097a 0x2ba430c866312ca 0x16544c2866d04ae 0x9c50885e9020e)) (q (w 0xf1c427838f0872 0x2341f787f90d7a 0x4f409b80570846 0x9bc001800701fa) (w 0x108c0468b1103ae 0x1ffc4a98806804f 0x1cea046c8030f76 0x270400380030fae)))) (q (q (q (w 0x5d400c8049010a 0x2960ba8a9e8093 0x236433740fd8092 0x12407e8aad02ee) (w 0x149200cc019010a 0x1812024c42311b2 0x149429480490032 0x14fc55b40198846)) (q (w 0x17a45ec85830cda 0x14402b84231422 0x2d2c36c40498032 0x108c001884f07de) (w 0x123a001c01900a2 0xa6439b83d1001a 0x1d0413087f90d2a 0x7d4161829f044e))) (q (q (w 0x2c4c38b8625104e 0x8140df8b7f0eba 0x20043ff87f31006 0xc2c085090fe2) (w 0x1fbc137803d0092 0x6409e8123004e 0x15d45a689648007 0x1c1c40089311422)) (q (w 0x9c3f78b7f0542 0x9bc3f8884f0246 0x4f43f980510846 0x19b433b40498032) (w 0xd7414b8a9511fa 0x1240268b131172 0x48c01387ef0fe6 0x144001884f027a))))) (q (q (q (q (w 0x22001c4230032 0x148a00cc00319f2 0x2984490402797ba 0x98c03d824a8093) (w 0x2165da8b2280a3 0x1f2a07eca0b16a9 0x37c26987450ec6 0x4f62078208820f)) (q (w 0x1161a380450691 0x68e48986331109 0x5ca0ebc281174d 0xd1a104c06b070e) (w 0x1a843538bff073a 0x95e15087070d8e 0x233a137c29d1671 0x2dc438b42958ace))) (q (q (w 0x86464342c38796 0xb5e29486768433 0x15b418285a50855 0xd2636f894d0e6a) (w 0x1a9416383f7013d 0x1c243a883a70752 0x184c462897a813f 0x14a4297877f0fba)) (q (w 0xe26401867d0dbe 0xe4e4b888b7099d 0xe161c28a3d15f9 0x19f2044c5290111) (w 0x1c5c399844d0866 0x3b401682d887ab 0x1dc4b586ee87ef 0x1fc4403885d02f6)))) (q (q (q (w 0x5ec1c18565071a 0x103e0df82ee8807 0x108e34084671005 0x1ffa215c6311121) (w 0x2da2219c1bf01ea 0x230c2158433090a 0xe2c1c687f1060a 0x404178442b8b12)) (q (w 0x1b1c37a82a116d2 0x19042e341018866 0x2b4c33386690366 0x333c461810108b6) (w 0x5ec1c587f30856 0x15941c687f10b12 0x332422741018806 0x1c5c39a87330b4a))) (q (q (w 0x10ce12681b50857 0x1b1c41488fb0ffe 0x114c12c8803065e 0x1fc451681b30772) (w 0x230c08087f7071a 0x27140ba856502f6 0x23141dc432f8806 0x2714197828908a7)) (q (w 0x15942c4817b0732 0x1502197c1750806 0x18c451b816514b2 0xec25e8a2a88af) (w 0x14a40b78173146e 0x2de43a881030ad2 0x333c18284570dbe 0x6c41bf806b0506)))))))) (q (q (q (q (q (q (q (w 0x5ec1c587f3065e 0x5d420181010b12 0xee2b2838d0fe2 0x40614483350771) (w 0x40e16d82cf18f5 0x251201dc03b0fa1 0x1ff20bdc1fd0406 0x14b201dc4d50076)) (q (w 0xee0ba803b0db6 0x2df40ac853d1219 0xec2c4817714b6 0x5d401d85890ae6) (w 0x5de01b80088077 0x1bf448a805309d1 0x5645be83f90802 0x15cc29e8a5b1356))) (q (q (w 0xb3c2a48572859f 0x33aa167c1750076 0xe2c17982b9035e 0x3b42608597071a) (w 0x17d453a814301d2 0xec16782db8ae6 0xb3e0ba86db02ea 0xccc5868053023d)) (q (w 0xbce0ba803b0066 0x29c03688af0789 0x5040698115021e 0x8240d9410f8772) (w 0x8c0044115819a 0xcbe38e816e8413 0x6ca19ac2f31459 0xcd41dc832d05e6)))) (q (q (q (w 0x2b52201c03b02ea 0x826004802d0412 0x4dc0b788af0a81 0x100c0358209006e) (w 0x8260ba83350076 0x3a40668bc101ed 0x5d401d83350412 0x1ac68b8d1081ef)) (q (w 0x82607480cd0366 0x12e419ac891011d 0xcba201c14109ce 0x139c19a810f15da) (w 0xcb4104840301a6 0xcb410480530772 0xbcc0ba803b0772 0xe2c1798a2d01ee))) (q (q (w 0x43e07689ca81ef 0x82606880e90235 0x82400480370235 0x6cc19680d1021e) (w 0xa0c17981750076 0x364177403781ee 0x27a2024c1bf0092 0x26941ee80e911fa)) (q (w 0x1fea07bcbdd109a 0x1fdc07b832913a6 0x1243ff887501ea 0x1c1c3a486f50eca) (w 0x3de3ee87170d8e 0x1acc33a80d90c9d 0xc1407b82a1016a 0xcdc403838d0fe2))))) (q (q (q (q (w 0xe3c3f782830772 0x6cc0ba838b0fe6 0x1ff401b803b1552 0xa1c40140f7859e) (w 0xec55481b301ee 0x3da104c3ab01ef 0x33c4bb42838702 0xe3405b8121056a)) (q (w 0x5d40d9838b0066 0x82414180f7006e 0x2a3c05b40cf8076 0xd7441f812319e6) (w 0x6cc1c587f30066 0xa0c07b803702ea 0x1fc4067803b0412 0x331c2c140b7871a))) (q (q (w 0xdf41dc40cf99a6 0xcb40ba828f01ef 0x3da104c03b016e 0xec05b832d02ea) (w 0x15d42e687fe81ef 0x18d42f6862308fe 0xa8405a86750cee 0xa0e403838d0fe2)) (q (w 0x17b443a847f0ffd 0xbce1be88d70aba 0x19d40e982df021d 0x24c417980b50506) (w 0x201c36f87070efe 0x9f43f9837d1902 0xe340ba80f704b2 0xec05b832d035e)))) (q (q (q (w 0xe2c01b82091006 0x313c62a8622806f 0x3de0748176816f 0xb3c01b87751381) (w 0x6ca087c1750076 0xbe07688e1005e 0xdc4e080f70075 0x30d44e040f7859e)) (q (w 0x74e1c58c9682ef 0xccc08b81f10771 0x1bf44728966822f 0x3dc00480c5022e) (w 0x5b40b9804b03a6 0xdc4e0803b02ea 0xccc08d404b859e 0xbc07b8a2d022f))) (q (q (w 0xdc4e0804b06fe 0x5d401d810f059e 0x74e46989c08097 0xbc07b81770235) (w 0x270401d817506fe 0x5de08782cf006e 0xc400e89350789 0x3b4017806f0232)) (q (w 0x5dc0b6817303a6 0x270401d81750096 0xbe08782cf006e 0x13aa018c0ed173d) (w 0x45c01c404b87fa 0xdc01d81750096 0x3dc0ba811901ee 0xa464540398076)))))) (q (q (q (q (q (w 0x5d401780390062 0xa616780370076 0xe0c14389010771 0x43c3be89c102ea) (w 0xbe16780370076 0x47c275801d03ed 0x5d419b8aa100a6 0x270401d8029019a)) (q (w 0x3da014c2cf006e 0x2d7a018c03b01da 0x3d404640399706 0x1c5c3bf87330072) (w 0xa427583c70dbe 0xe3c3f7802f0062 0x11140534029806e 0xc63bb8166805f))) (q (q (w 0x5d45db815b1559 0x111a01bc4010052 0xb40b3803989aa 0x1dda01bc029006e) (w 0x23c078403b8052 0x50c2b9853d02b2 0x3b408c800501a6 0x12e01b81750076)) (q (w 0x46402589ad0ae5 0x5d401d80ed05b2 0x19da01dc037000a 0x7bc0d982350886) (w 0xf1401783f7023e 0x464069802307be 0x1e140b3803701da 0xec0ba8029176e)))) (q (q (q (w 0xf7c4ee83c500ce 0x4640698891000a 0x59c01b817501da 0xa401d8bb70f0a) (w 0x127409985208047 0x12740998128805f 0x2dca01bc0290f0a 0x8c01b8009026e)) (q (w 0x12ba01dc0290f0a 0x3bc3f882a117d6 0x7bc3f7811f01b2 0x6cc01a80a704e6) (w 0x34c64a8585078a 0x15420f802701a2 0x18c00f8137084e 0x5d401b80090a8e))) (q (q (w 0x2edc3c281670046 0x7e01d80290fe6 0x20145564035814a 0x7c01a8029088e) (w 0x5944868158803f 0xe201acb890ae6 0xcc19e40378052 0x200201cc11b0232)) (q (w 0x20fa01dc7f31626 0x273401b404b99e6 0x20fc1ce8b78806f 0x7c0ba803480a7) (w 0xde0148037155a 0x29241e1896108ed 0x3146844055894e 0x15443a40678dfa))))) (q (q (q (q (w 0x243c5608ae280ab 0x20045d4840b0e5e 0x19c004806300aa 0x5d42418abb147a) (w 0x7c3fd8bb70f0a 0x8c1f683c70fee 0xdc0b380ef07f2 0x59c07784e70052)) (q (w 0x8ca02ac029006e 0x2ad440f406781a6 0x2102037ca3d1902 0x1654416839703ae) (w 0x200403789110afe 0x1fdc1e38a3d090e 0xfe401183ed0ff6 0xa40b38785176e))) (q (q (w 0x11da037c01f006e 0x200403784430bee 0x1fdc1e38055090e 0xdc1fc801f0ff6) (w 0x1be24984e280ab 0x36425c8a7900a5 0x1bc0ba84eb09c6 0x1fc437b806f81a6)) (q (w 0x1e14031816714aa 0x21aa052c029176e 0x15c2aa82f504b2 0x5040b5835d15da) (w 0xa6202bc6df0e12 0x1fbc0ee8361037a 0x96413987350746 0x20c1cb40ed807a)))) (q (q (q (w 0x34408680ed014e 0x59c0ba880300ae 0x2edc3c280630fe6 0x6d435986df0e12) (w 0x364403830f05de 0x2c6436386f50fe2 0x24052816714aa 0x20dc27587f30046)) (q (w 0xa401b84e3011e 0x18c037801f00aa 0x2edc3c280230012 0x15452a87f10fe6) (w 0x7e014803702ce 0x15400f80e909d5 0x1fd4014803702ce 0x5c01c401f8052))) (q (q (w 0x18d451e867b13ee 0x1e743078c4b0bda 0x2be42d386df0efe 0x2edc0ba88070b5a) (w 0x200c3c2816701a6 0xa407a87270ffe 0x2edc23384611122 0x7e01b801f0052)) (q (w 0x1ff201bc08b0fdd 0xe543f840398452 0x31464c40558fde 0x33449384e7078a) (w 0x9cc3f7405781d2 0x20e14087ee80df 0xa43c28139012d 0x5940b7408f803e))))))) (q (q (q (q (q (w 0x5d409a889100c6 0x3340644097803e 0x8c004878f0262 0xa43c28167003e) (w 0x23c1bc8096814b 0x2940148785176e 0x1e140b380fb003e 0xdc40b4408f8052)) (q (w 0xaec1ad409781a2 0x844062c391014b 0xdd450f8009026a 0x8c0ba81b100d6) (w 0x2edc3c28167003e 0x312035c08f0052 0x3160ba801f012e 0x312064c0ef1575))) (q (q (w 0x4d4003808f06f2 0x7c01481670f0a 0x1ffc5d588bc800f 0x3243f88827037e) (w 0x1e140b3801f02ea 0x23e0478029176e 0xf14220835115dd 0x7bc09080d3011e)) (q (w 0x16c49987ef04b2 0xcc00381fb042e 0x5d409a80970366 0x2edc3c28167003e) (w 0x462003c06b0052 0x33404b81b30066 0x1c004813101d2 0x59c00f802302ea)))) (q (q (q (w 0x1ac0148bb70f0a 0x6cc156820e800f 0x33450d8033078a 0x2437e813101d2) (w 0x1ac003806300da 0x5d40b38785176e 0x1e00f80230052 0x7e0f981090835)) (q (w 0xa42b98c751559 0xd2011c00702ea 0x1c0ba8023153e 0x8e1428694800f) (w 0x5a2014c3050cd1 0xfc0e0403585a2 0x1b7c384882707e6 0x131a02dc6c711f6))) (q (q (w 0x7f4449406b8f96 0x5340aa897080db 0x1bb435c86fb0216 0x1262047cbff0de6) (w 0x2232008c00f0022 0x16fc47e409783be 0x1fba062cb191226 0xa5c30f40c98392)) (q (w 0x3460df870505e2 0x223a044c0890add 0xd841d340d386c2 0x1fdc4b787fa81d3) (w 0x2b9a076c7f90ffe 0x122440d40ef991a 0x3c631186210542 0x88a07bc4090a21))))) (q (q (q (q (w 0x4365ff810b8736 0x1f2a087c3311941 0x201a07bc56701ee 0xe7c3fa411796ce) (w 0x22c208cc2a1068e 0x1b6208dc80715f2 0x1a2c3ee41218c8a 0xa5c2418b548263)) (q (w 0x5363668be2826b 0xa420aac9fd0af9 0x10a451f897f035e 0x5662fb89f910f6) (w 0x1fe20adcbdf1209 0x1c4c1d3416981ea 0x188412c879502d7 0x56c31a835d1872))) (q (q (w 0x19dc1288c5a82df 0x5662fb811302b2 0x28f433a83850c9d 0x2f7c57881b282e7) (w 0x1d6c131816a82ef 0x18bc15887c506ba 0x208c41c845f08ce 0x17dc0ad416b907a)) (q (w 0x129c25e814082b7 0x63427388bd00ae 0x506279816880af 0x2d4204fc09f0c29) (w 0x1c2c1e284fd0976 0x27a0d7cab310f6 0x1c24074809f8efe 0x7060da81ea81d3)))) (q (q (q (w 0x14944a18ae916ad 0x108429d88dd0286 0x150400c41c98006 0x148c10a893a83a7) (w 0x24ec21641d7826e 0x77e2c285bb1566 0x7be21b8ab10ec5 0x220f8c5470649)) (q (w 0x2f742a3899f0336 0x7ce2ba8b968337 0x1b2a0fbc34505e1 0xd8c37f41098212) (w 0x212411442098a5e 0x13ec27f874c841f 0x13ec3a642118efe 0x85e34387890e72))) (q (q (w 0x806100822b0bad 0x12ca111c52b0e31 0x1b62119c69d0f32 0x289a11ac58110ae) (w 0x2efc27583c516d6 0x1f9c267825906ba 0x9462b286df0e12 0x1faa139c64512c1)) (q (w 0x84636f86870422 0x19aa13ec3bb0e99 0xa0600387f909ee 0x1dfc3c1815110c5) (w 0xc9c37b415189e6 0xc2c13683a88507 0xa461828c90850f 0x10ac1370429)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(1,14698537099),(3,1761313),(8,517972787932028935),(11,14161666199),(12,1058466873409659014),(13,136903090692231),(15,1013423728497270817),(16,105559626547232),(17,23878203610465966420541455),(18,1657456613932236847),(19,990912328974418034),(20,16712007737),(21,370240342391243578016493674917274920820750),(23,8117553798961654112403),(24,12886147105),(26,54710497992602620552970380),(27,113809185431598),(28,1035951071879544953),(29,1053944571412996122),(34,1414163272303001611),(36,7261870225915882372859095769604143),(37,8043483040905179914295),(38,15503081578),(39,118211393142935),(40,11142189240628413808657),(41,34759015656392787813941270),(42,442414),(43,314457465226928890065996275732074309230707),(45,140207136345683326276755943755684906229778),(46,91282754872015458261123216),(47,284745856257174233466464870422),(48,1121525514999611506),(50,202325776801840),(51,66498779098929819039178891),(52,869295894964732061),(53,15054128484547981574176),(54,269902968529905427266192924715),(55,98967925956654),(56,9150666030035836985376),(57,34760565182894980355907613),(59,8265136746652936970273),(60,11437526309087280939033),(65,132503030603822),(66,517972787999858726),(67,435807790716356108556700885127),(68,4464548963384440586272),(70,13577920662914649423919),(71,19109538921396585914690949577579896854),(73,1974445),(74,100948663637102303597707278),(75,1360118426701742121),(78,1657452763560812561),(79,8356649896469834682721455458058272),(80,117657945710647),(81,64684246648835862912786464),(82,465521978768795551508016021619),(85,16712081580),(90,121506504794145),(91,4126059831970073725397927969633190445918314540),(93,16711041117),(94,1058466322848080019),(96,8053997661),(98,136904701599858),(99,66499000275189672045895722),(100,1121523314097201198),(101,1116998272919207993),(103,596758130448736629617025425523),(104,7261870192064704909931283600498710),(105,411078048215947592297046454630857218318378),(106,8634067138824910782578),(110,2398324453952643661847),(116,8356649896469834682721456196288544),(118,8486484176286730051672),(119,1121525512784945266),(120,916141522391061676920597569591),(121,8523382168583935721586),(122,15503909071),(123,8276079805139411769038838992355361),(124,13577312604388663763017),(125,968391028410359922),(126,104580422126690152271659034),(128,9187347846800874930321),(129,115461137539186),(131,826973266125254944300972040215),(132,1013423728498024481),(133,6368961373794592712843636861444142),(134,52178486666293327997505573863945519126),(135,9187293788211378331798),(136,96722957958226299228446752),(137,596758129821416697577467207712),(138,544748025146276650297196699793),(139,108208010958545957809872934),(140,777484377353577194408106082337),(141,74960485185548574801010775),(142,1080969467712102432),(144,134706349334642),(148,986403780001218593),(152,85768417271873),(154,124252465029171),(157,117659959230487),(158,13355924648407215857675),(160,1040445321497026649),(161,15101231311),(162,8671010155020405497970),(166,6287799533827022899667315317899304),(168,7484508759695528735564745124012111),(170,4206335084793312657414),(171,968390482010407062),(172,2765620475870267142455355453277776320546660384),(173,1085496717577879709),(175,1058466323385409650),(177,75264487762128770334032072),(178,995415378846400626),(179,123158188458017),(180,15503843414),(181,337600155745864896236176223535181964107808),(183,22381931382691479006605939656571324265010551070752),(184,75264155572101810371231896),(185,614091105199181172742953287795),(187,1085488467750920306),(188,1008911880117485601),(189,17833574512392270791196678),(190,1116998271174115361),(191,134155586912370),(193,9186996507748172447766),(194,60755311652693745165607057),(205,8634062633022501470322),(208,1121516168412774514),(209,9187559539076192452722),(210,7505377983404543734616880419979314),(212,18943669410322057190275958781503733807),(213,222104838832168),(215,74962293205216857603391603),(224,11142698203465828917290),(227,747804643539490373091471999016),(228,1058469622188728506),(229,47834259308566),(231,1121524415823880413),(233,8670956116774759932038),(234,1117010361842286614),(235,8117553798961519894667),(239,5030634339535233652561609204809843),(242,914332989407846546),(243,36574027910973946985898028),(245,11142698173774585741350),(246,1540279456911474758),(247,7464753747913861870062463093432397),(248,986406529719836786),(249,134152364900451),(250,8338914727845095194738),(251,93693927983656080322551830),(252,8892371075658583056529),(256,13355924648405873598509),(260,29319808766378283138105373),(261,777516413555760094553181634604),(263,8486470661638013788257),(264,4464621030876633636896),(265,1085496717980688557),(266,986401031759044747),(267,7464798280505647108667500210544672),(268,1062978719373975691),(269,1058470170803527819),(273,14647151694822637142088),(276,1035928528602734689),(280,129207784669357),(281,930967483754975363213516177448),(282,8892384612299075870834),(283,986406529585971350),(284,75264266216530858271408242),(285,136903963025522),(286,105563317993505),(296,40047354616034217651647937308151701536),(297,8560329705972183736463),(299,34759015656392788417978390),(309,128657961640050),(311,34760565381062160053256230),(312,436899745752391729),(313,1085496717578248306),(314,16711852201),(315,4021732517377980375087),(316,747805852612901954708832616486),(317,1085496718316134569),(318,911160443089524823708240871501),(319,1085496715766104239),(320,544997682218278945),(321,136905372786833),(322,1751943688910684175),(323,11806425149669825126432),(325,517963990765641781),(326,1585329197751697440),(328,136905372786745),(329,8707655931444491165841),(330,34760196392147388622708762),(332,17833685210871661313736710),(334,284759156212289103443089768486),(338,4125801216374029101897993369744333886535819274),(339,13355929156955920621615),(340,15637291056),(341,34759827421229969580310534),(343,124257364779122),(344,1585333595798167584),(345,136345952116768),(346,118211795632242),(347,102816350888050),(350,837768498751094899),(353,463918595677175822),(356,136903493386397),(363,15839232093),(365,68010010322557285465981042),(366,132506923532469),(374,1585320400987095065),(377,911196411584475190588783599664),(378,11806425149670160793647),(379,96723215973969593341706272),(380,1121523866068074670),(381,117269752542751101043810383),(382,136354475474976),(383,1085494518890553458),(394,1040449724912812182),(396,292759817054060569),(398,118211594100883),(399,105557143257120),(401,16711606453),(404,128657490829387),(412,11437819058456290058278),(420,508960088569282592),(421,15101190160),(425,1103502319323422907),(437,2250764014361208225820),(439,136904902713525),(443,1080969473349320736),(445,1414234190802993194),(450,132504574402717),(452,8854874054576514138144),(457,299616248522722925113529073690),(466,1441187618913452064),(467,1441187618913386528),(468,1441187618644951072),(470,1666456670857748530),(472,61481480574048798025138995563043119154),(475,93696215596118192817561625),(478,220457719136328),(479,30790016876566),(484,72544035498902454085812246),(486,7121289984850552684678),(487,517967839459205205),(489,7261360160768925175141195976376392),(490,436892599731879950),(491,100957333674372041009610824),(496,31133049944360137064308750),(498,55315034689386229911437448),(503,8486466158039661658246),(509,136903291977842),(511,16174931984),(515,1747449987975569480),(518,15503794342),(519,11437445227251558113302),(521,19109802627395240610011181250073182240),(522,826975986097646090377973268550),(524,129206509478058),(529,7637605134989089505336),(532,134156593750204),(533,8523143421719665311758),(536,104580717454789898616406075),(537,91282422285616748326936590),(540,113812339654689),(543,436884901674221593),(547,105563586494497),(549,826975986208353579166975197254),(550,183623744045070),(551,183623744012302),(552,1504245711217672206),(553,7121271971551085043776),(556,8634112159971267207218),(564,136904701649010),(565,15101231249),(567,7890704121567751854611087714009160),(568,14832304161),(572,8265127751551598854258),(578,311),(579,58829979639878),(585,118211795902578),(587,120410819158130),(588,517972787932479526),(589,1008920128266493985),(592,120410684416114),(594,963886882650996851),(598,34156139337718097458356256),(602,1819489987075645487),(612,8671010166567827783815),(615,11806461178467179749408),(616,11142315338119445266446),(618,15100780689),(619,12987052816778924843040),(622,12618117929805699014681),(623,1540278906820018198),(626,1116992767508578336),(630,1040449725517127830),(642,36271058496239748084465688),(649,856683826994317094600625569815),(650,1558296054712582170),(651,1558295504352788506),(654,14430126151),(662,123155772538913),(664,1837521980522823709),(666,3431499767861029175324),(668,50583642456090),(677,123705796829329),(679,29319808829438023770046493),(682,35738154893360),(683,136905372590272),(684,12765583798204147130397),(685,12618009843415447429145),(686,1080992566382862450),(687,12618554794363924963398),(688,968389380820852888),(689,12987503185538090393632),(693,193520556802080),(695,53332488683552),(696,83572547919905),(703,129208120270962),(705,15436898419),(706,15705333875),(708,123155504037921),(712,127008022667399),(719,11437229051170372370439),(727,13208413748962376736809),(730,134155519623325),(738,136905372786857),(741,1117025214175510701),(749,58830449360938),(759,616564261504849560192244039702),(764,1085496717980942542),(768,131955691208848),(771,29319845682389375690997777),(773,9150666030035837780000),(774,1013415480013291553),(775,202317723697256),(776,1657386792527921200),(777,202317723697200),(778,202317723664432),(782,8080637785666051260531),(786,463901001343385614),(788,134705409843314),(789,124808731189362),(790,136904365981810),(791,132506923368636),(793,16711491698),(795,13872496542212319518776),(799,1062978719843885228),(800,136905641074802),(801,136901345615986),(802,16443416690),(803,12886179873),(806,1032476752812825342963425402906),(812,1693419988130267224),(813,1693419988130267192),(814,1693419988130136120),(815,1693419987324829752),(816,16712081601),(818,132506923270261),(822,1067469673812541582),(828,134155184078957),(830,6510313504),(831,424),(832,544997684231733304),(835,62128917250080),(836,11806425149670160719904),(839,4464580488031405129753),(840,216055242899462),(841,218254266155014),(842,213308745809960),(843,34456636623030742931537938),(844,222652312666118),(845,224851335921670),(846,224853617901608),(847,132506251894929),(848,3449143),(849,8892344059007748743201),(850,1585329197751664672),(851,3547451),(852,15533194368767754649647),(855,3514641),(856,216057524879400),(857,30790016974870),(858,3186967),(863,3318049),(864,218256548134952),(865,220455571390504),(866,216059672625224),(867,432),(868,7504788693721075031186426613301288),(873,164380478373928),(874,136349642924089),(876,16174973135),(877,15100805265),(878,544983387359035417),(879,413),(882,16711614645),(883,213310893555784),(885,3383607),(888,66528238829624),(890,3547447),(891,16174973073),(892,3383611),(893,3416379),(896,13208332681418425950255),(898,108202661326189092844003375),(899,420),(902,416),(905,3547457),(906,3187015),(907,428),(909,222656742391880),(911,1049465171444646094),(912,224306009833544),(913,481941791085092943),(914,1099010816002031809),(915,136905305669845),(916,8560329705972183711912),(920,3481935),(921,3514703),(922,7584153648),(924,12987052816778052313120),(926,3449175),(928,3514711),(929,11585037196439035723823),(931,126455515504777),(932,3514715),(933,36573585112554983955726376),(935,11806208973589243494429),(937,129204227498030),(939,279807093454708262015361998880),(940,292764765259038737),(946,3449191),(947,3481959),(948,13245271208861257801798),(949,15101075601),(950,198465338834984),(951,11437765008663691845682),(952,85771571175457),(953,3481963),(955,123707944271905),(956,6936520760599708434457),(958,132504104632497),(960,1008919579853389968),(962,123158188490785),(963,15839494325),(964,12987016787981905813536),(967,842271545871089778),(968,481918149437308975),(973,6510280736),(975,74962256289213461229142160),(978,124259109585010),(979,1099010266179010764),(980,3416427),(981,508960090381549647),(982,108202698242195238399959087),(983,12765561280206010277917),(985,1657386792527601711),(986,1121523315976298665),(987,132506185343009),(990,91280983714334314741415950),(991,792356585258722879859044245536),(992,747788327911550634073107324966),(993,544999334170386520),(996,9150620967646654177296),(999,3800385095994014294027),(1001,83568722632727),(1004,8855256894083166822423),(1005,11437373171306787553299),(1008,32989308665882),(1010,66526963752992),(1011,544971292731113504),(1012,66526963761184),(1013,66526963793952),(1014,16175079457),(1028,1504255607157899334),(1029,1080969473349263407),(1031,35738154827808),(1032,53332421115933),(1033,12765664863547799822362),(1035,14765433011),(1038,16712081589),(1040,517972787932512298),(1043,26391433527334),(1044,463901001410535438),(1045,864757652599996448),(1047,53332421484576),(1048,32989308600346),(1049,4464621008333423632416),(1050,508942496047685664),(1053,1035894442332528687),(1055,517946946456313882),(1057,136903963017330),(1058,62129386676241),(1059,66527433523256),(1065,26297235985448724523532298),(1066,3383655),(1067,124259244089458),(1068,136905372475561),(1070,136349643186265),(1071,463919145969901590),(1074,136905372737650),(1075,1558357077675171922),(1076,481935743771099215),(1078,113643491678320666228826199),(1081,129207784136843),(1082,15772475506),(1085,132506923270320),(1086,36573843430029008950460454),(1087,15200626076826045120544),(1089,1585320401255899168),(1091,1058466873409683663),(1096,14228775057),(1098,11142297321521979711530),(1099,1072075721242671580855396352014),(1100,11806425149669892284448),(1101,66526963794007),(1102,55314997849942927288221841),(1103,8338874179505261527154),(1104,11142887295272188502030),(1105,11142671148878353784846),(1106,11142671185715952746510),(1107,15100805277),(1108,129757070663794),(1109,34456378341592113233592338),(1110,11437526296992653131814),(1112,4464621029226963460152),(1113,15772262570),(1114,15101190256),(1116,481917599077490714),(1118,1040451375120064627),(1119,132506923581642),(1121,1581102),(1122,12684861504),(1123,3514721),(1124,2892097),(1125,134155184021661),(1126,8634058125027579117706),(1127,517964540790104090),(1128,986374640459989126),(1131,129754990026866),(1133,12765664862997775466522),(1134,15101190304),(1135,15101305032),(1137,120410416455834),(1139,15101288608),(1140,3481903),(1141,16711909557),(1142,1697887849535553558),(1144,6125438744705404038538038238920710),(1148,16174645368),(1149,3547439),(1150,14832853192),(1153,128650578813027),(1154,129757137436840),(1156,136904365719666),(1157,123154966519841),(1158,119861197480051),(1159,3416411),(1161,16712007794),(1163,981902930159935603),(1165,9187577553474702426318),(1166,1085494517078286505),(1167,13893181585),(1168,13208413754460270542886),(1169,16175079584),(1172,3481969),(1173,1121525513388925042),(1175,9003096596441435095246),(1176,3449203),(1180,113809252556943),(1183,8523413684433464967302),(1184,2040049),(1185,8117553791813754781834),(1186,1918659564040838266886),(1187,32340684347767820887670790),(1188,3416435),(1189,1058466322848465038),(1190,35737886392352),(1191,129207784038539),(1192,11142887365091176865806),(1195,136903896244412),(1196,132506923581610),(1197,103367400792108542871592982),(1198,16712081615),(1199,14764908605),(1200,134156593750236),(1201,105565331071033),(1202,120410617757896),(1204,1044962122311319758),(1206,8670983144970533838963),(1209,109411771653779054783848495),(1210,9150643530181656510579),(1213,14765490285),(1214,896335083310707226406312960047),(1216,123709756661920),(1217,1058466323049865370),(1219,1657386792527601681),(1221,508942495779250208),(1223,6789122481387425939603),(1225,16712007797),(1226,16711614569),(1227,1121530463741853896),(1228,486447589735653418),(1229,1914056233065988110),(1230,16175079636),(1232,63779392602162),(1233,15101173920),(1234,120410952876146),(1235,35738154893344),(1236,75264266383184937621291122),(1237,132506251927705),(1239,16712106153),(1240,8670987639222433071242),(1241,594281949282553230761127018528),(1242,9187577554025263587538),(1243,1121520564580032626),(1245,1085497268139204777),(1246,986400482003206258),(1247,1116998272918356000),(1249,129207784562893),(1250,136902151184556),(1251,1035925232752582790),(1252,1040455773166624934),(1254,15100747921),(1255,123708951240857),(1256,1121520017039024316),(1257,12765583798203610259485),(1258,123709823656081),(1260,1121528264315601077),(1263,121510397894811),(1265,136904701657257),(1268,8117553796211801292946),(1269,3408064),(1270,131954281414705),(1272,517946396431958042),(1273,11142342363015744405542),(1276,1117025211356913779),(1277,1085496717980942481),(1279,124256962101362),(1281,4206317070394803175430),(1282,12322888965331752706122),(1284,96718234826095207838384153),(1286,132506923524303),(1287,1499182),(1289,34155733468816078933450784),(1290,9150666051479267893455),(1291,7416419864085382987911),(1292,136354474950688),(1294,1058466322848489614),(1297,134155184070813),(1298,6936484731804904448048),(1300,3911169165215450349574),(1303,117110606110834),(1304,9187559541275551695048),(1305,1121526064285843656),(1306,1117022462577901683),(1308,202326246490160),(1309,131954280636463),(1310,14832697501),(1311,1085497265186119825),(1312,1666456664415027250),(1313,3506368),(1314,2877773149089082458118),(1315,132503232192657),(1317,1121511768487010418),(1319,67707963330605608711839777),(1324,120410953293938),(1326,67706930240855147390500897),(1327,103915392925853),(1329,1630361895557636173),(1330,136903963148402),(1333,129207381893308),(1334,127008761258150),(1335,12618009843414642122777),(1337,113813212414094),(1339,14430126281),(1341,8523413671236775043210),(1342,8892371096552592826482),(1343,986405980031524979),(1344,1121525515335155826),(1345,34760565381070958293868591),(1346,1117021913157574771),(1347,74962293133148819010527347),(1349,1666466566462398514),(1350,279794095989347741577211330592),(1351,120410953392282),(1352,127008023060630),(1354,120410818887794),(1355,1121523315976560841),(1357,129207381868717),(1358,136901614207129),(1360,136904768495769),(1361,132504104575091),(1362,129757137608861),(1363,120959232352365),(1365,134155184070837),(1367,74962293205220706565341299),(1370,129207381631133),(1371,990912328974811250),(1372,15089846512297909043206),(1374,9187239745015581425809),(1375,136905640738984),(1376,12684951709),(1378,136901278662770),(1379,616566683747363393474754314394),(1380,1121525511442636914),(1381,16376365229),(1382,130306826453197),(1384,136905573720217),(1386,53199119357155448965939336),(1387,120959232548978),(1390,108208011521560239842902054),(1391,1058470171474780360),(1394,136905641001160),(1395,134156190752941),(1397,12618608887587232473170),(1400,120958427046002),(1401,7896026202250874249295),(1403,12953559208),(1404,136352328237113),(1405,134155184119965),(1407,127006881923177),(1409,8080281956762583310425),(1410,702611573675876394),(1411,1666430276136091730),(1415,1085497267266904178),(1416,986402131404865678),(1417,481918149437284378),(1419,136904701190297),(1420,16711909490),(1421,12618036865563303231567),(1423,8670987648569691291822),(1424,12618090910408166268950),(1426,1040449725651321031),(1428,109412029908202684592807978),(1430,292766964819165209),(1433,2332704912893443004169322554933273),(1435,11585257889863609835570),(1436,517973337956999210),(1439,118211392749703),(1440,106109784743975),(1441,1531950),(1442,85771571437601),(1448,120410617741466),(1449,1360178899908419598),(1450,124258908258418),(1452,34155954825249060334985233),(1456,136905036890226),(1457,111829918476942290041921591),(1458,109416420787241579843117103),(1460,11437499272096421175334),(1461,128107534688406),(1463,91277847448039477437923375),(1466,916146359718112981084990300215),(1467,120906233092572646318964786),(1469,120410818969754),(1471,4243233054552609906714),(1472,79170139185167),(1473,113259361722383),(1475,1058466323318284403),(1477,111834272426527463511351346),(1478,111834272426527470155358258),(1479,1657386792527921249),(1480,164378196393990),(1482,7121289985950399856793),(1484,8523413693231168536710),(1485,15101075613),(1486,995415378779332754),(1488,129207784399021),(1489,129207784300717),(1490,1116998272918454304),(1494,1085496717577912488),(1496,1099010266178748588),(1497,968389380820631698),(1499,123158188392481),(1500,136905037152370),(1501,57181517660198),(1502,132503232192687),(1503,16174915772),(1504,7416460396482029322385),(1505,14831853600),(1508,1058466322848104590),(1509,113643491624268673533354039),(1510,111829881547431942942285874),(1511,106113677393936),(1512,1823999081979174918),(1513,8707921672960638042284),(1515,1098979471732318311),(1517,16711041081),(1518,120410953375858),(1520,106113677795356),(1521,767611684168065468537604784168),(1522,126451555590243),(1523,1085490669727252513),(1524,102816485367922),(1529,16711753912),(1530,12685107368),(1532,131951059410991),(1533,126457662332999),(1534,136904701386921),(1535,11437499272096421175318),(1539,75264524642109965081100456),(1543,1630433370859986986),(1545,869298093987987513),(1549,1504258906229694478),(1551,96718529974000387191210001),(1554,7084391982655930638369),(1555,6125540256393235927987932551790632),(1556,13208337187768711438383),(1558,1085496717511073962),(1575,11437526291494759424041),(1576,7084401006901038776476),(1577,1010267275124060900622499700743),(1582,8195009592078595304595239553302568),(1583,950361788171845811),(1586,16174424142),(1587,132506990379184),(1589,7416419864085382987921),(1590,16375324733),(1591,1121523314298642585),(1593,1121528264047468751),(1595,123709823328401),(1597,134154512908402),(1598,1121512869139513513),(1599,136905573703833),(1600,16711590041),(1602,136349643120727),(1606,16712114290),(1607,16711614578),(1610,8117346603139205382289),(1613,16711852216),(1622,1121530463137374361),(1623,7859141725703172726934),(1624,129757070459037),(1625,111829881506892948957519927),(1627,1824007880823758854),(1628,108203104088588605979025455),(1635,1085496718316282025),(1636,127558852329543),(1639,869295894763380881),(1641,8892389113697733558444),(1642,8671005666816961405067),(1657,119857236893723),(1660,1058466873409659027),(1662,8671005660219421368459),(1666,55616380669045303061651592),(1669,14094090326),(1673,120410617389210),(1677,8892389113697934983342),(1678,1035941177348661382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2564669822f10f5 0x120c2f7422f9a36 0x168427180d9036a 0xab62df83dd1522) (w 0x17fc333815d18a1 0x255c5478491098a 0x23f41e28a330c92 0x18d424189b482bb)) (q (w 0xaee2ba86230c4e 0x120c3d38acd0ce1 0xb3e31186270c6a 0x139c27584911649) (w 0x7360e681b285b3 0x211a192c6410ccd 0x176a193c1b515fe 0x2d2196c2051406))) (q (q (w 0x5ec125432f8a8e 0xee20bdc6c711f6 0xcc612c824106f6 0x2e52199c6351341) (w 0xb40538ad502c2 0x5862bd8200814f 0x1492100c5471549 0xcd62a38201181e)) (q (w 0x986130825d0531 0x6fc12c8c1305dd 0x120c199433d96de 0x9f613e867c8667) (w 0x18921b8c4ff0f35 0x251a0fbc1bf03ee 0xa8c14d826f07a2 0x1dfc13e43758b56)))) (q (q (q (w 0x13c0ab427d8dbe 0x26c2027c3c507b2 0x24e404584a10b06 0xc21089831792) (w 0xbac182806882af 0x20a43128259068a 0x6fc67986c70dea 0x3452240698ffe)) (q (w 0xe3c3f7806906fb 0x2b43f987fb025a 0x314a034c0990892 0x25c12e82610d3a) (w 0xb041508345112a 0x7dc0df82ef05e2 0x200c1c7812d0fde 0x23ec3f987ff0ff6))) (q (q (w 0x1c1c3b286c70dea 0x55c03485cf08ce 0x15d458f40698246 0x2f24241808b0c4e) (w 0x28a4659408b9306 0x2cfc1d8409781c2 0x36404b87f909da 0x5ea04bc2a10b0e)) (q (w 0x15e404086230596 0x1a6c34987610d5a 0xc140ed81bd0662 0x1fbc04b8bff05e2) (w 0x1fec095812d071e 0x161c02682a10116 0x1bd41c685cf00d2 0x1c1c49886c70d4e))))) (q (q (q (q (w 0x48c22480990fe6 0xfc056837c80d3 0xa843d288908117 0x189404582f1052e) (w 0xe3c3f78205037e 0x200422480990fe6 0x1b1c37a85810ffe 0xc1419840ad80d2)) (q (w 0x5ee36386a70d66 0x81438687a90669 0x1d0c1ae8b7a83ef 0x12fc63d42618d4e) (w 0xa5c15084970a46 0xe3c3f7889104c2 0x48c40087f30d8e 0xa2c4e487f884c3))) (q (q (w 0x143c33e428b8b0a 0x89c0d5828b065a 0x6f41748cb70e86 0x229426881d9036a) (w 0x1a9c47d84490116 0x4ac2c388010d8e 0x582045c7ef025a 0x32dc14c82a10ebe)) (q (w 0x13440ec81bd02f6 0x1ea436388fb114a 0x5863f7812d0e1a 0xbbc12c830508a5) (w 0x58452281bd0492 0xe3c3f782050116 0x1fec679812b025a 0x2004056858704c2)))) (q (q (q (w 0x1bd447d839900d2 0x112404c87f30d8e 0x2f0c67c40698ffa 0x1f42045c94b1272) (w 0xac453788071542 0x1ffc1f185950ff2 0x1fbc58f85750e02 0x1d9438b88c70e82)) (q (w 0x22c1c783c70e0e 0x3e4111408b8ffa 0x10142f687030a2a 0x200c2f585e706da) (w 0x8bc0fd81fd058e 0x160c41f89f116d2 0x1fbc0df87f30732 0x28bc44840ad8ffe))) (q (q (w 0x1d240a38383015a 0x1dfc36386f50e2e 0x342a056c38f0dbe 0x14bc241856f099a) (w 0x1d2405687dd0ab2 0x36441787f30e2e 0x1a404587fb0ffa 0x200c17981b2815b)) (q (w 0x9641478289100e 0xe0c66783b9191e 0x58640887dc8257 0xc1436f877f0256) (w 0x2b417882ef0542 0x1b1c37a87ff037e 0x22c3fd87fd0fe6 0x5a2056c38f0fde)))))) (q (q (q (q (q (w 0xdb204bc09701be 0x1b2405b86550a9e 0xb1c36087030542 0xb1c0d58699091a) (w 0xbc45ff81bd03b6 0x27c40fe8203012e 0x161c026883f0542 0xe641c787ef015a)) (q (w 0x24c436386f5071a 0x1ff43f985cf0e0e 0x22e034808b0ff6 0x22e414b8a951121) (w 0x200403487f316fe 0x25e045838f0fde 0x18941be841101f9 0x2dfc3ff8581067a))) (q (q (w 0x22e414f8297040a 0x2de2f682d6815b 0x104428a80fd8bb2 0x1fec17484d106fa) (w 0x3f20dec29f040a 0x1fe40ea84d70a16 0x3d440387fb0ffa 0x14a429c40fd9002)) (q (w 0x3f41fd8a650906 0x1c343d48717118e 0xd7405681bd0ff6 0x81445c8b13052e) (w 0x11243f987fb16fe 0x1bd447d87170e92 0x26438687a90d8e 0x1a404b88c31002)))) (q (q (q (w 0x2f0c29240698116 0x2f0c443408b8842 0x17ac2ba86270906 0x24c415089f103f6) (w 0x25e21087f30e0e 0xac454d8843100d 0x57c33e87f90a52 0x2b62108717118e)) (q (w 0x22e0458123012e 0xcd43ee814f0cf9 0x1a9c46182050e86 0x48c38687a90d8e) (w 0x20043fe87f30542 0x24c3f288f881fb 0x2dbc0fa8bf90ff2 0x1fcc1c687ff0b02))) (q (q (w 0x75411d823882bf 0x12843fc82b901c2 0x9c56b869b0906 0x19f429485310a46) (w 0xcd43ee8127024a 0x26f41f888c3040a 0x1c343d4838d11c6 0x6f6091808b0fe6)) (q (w 0x1c5c46384d702d1 0x88e3f287f882d3 0x22c40080fd0379 0x2dfc46140fd8ffa) (w 0x101453d866c837b 0x17b415385d90aea 0x5a2113c205047e 0x2d8433b88070a52))))) (q (q (q (q (w 0xa5c1ae8a95044e 0x230c45c8b1302be 0x1c343d486c711f6 0x3f40de87f30006) (w 0x1fcc3fe808b1002 0x14a4553408b80d2 0x204433e86130fba 0x1b7c3bf880317f2)) (q (w 0x2bdc16b816881fb 0x2a8c0678583100e 0x3f42fb822f0cc2 0x230c11f87fb0ffa) (w 0x89e034808b02bf 0x163c2d281210e49 0x1d9407e822f0aea 0x1ffc0df823f0e0e))) (q (q (w 0x1ff411388c310ea 0x486034808b0ff6 0x15dc0df829d0e01 0x1c1c3b287ff16ca) (w 0x89e102870d0f52 0x26842ec86350cf1 0x1ea4294850d0a1e 0x81433e82398e1a)) (q (w 0x1a9c150874306ba 0x6f446187f30d8e 0x20043fd87fd0fe6 0x201c11a82228477) (w 0xe0c51786d88493 0x9240b4852f0fba 0x1fec07e8661100e 0x48411d82499186)))) (q (q (q (w 0x1a604580690ffa 0x1fe2045c5f70c7d 0x1a43f8412185da 0xf2c2254069871a) (w 0x8ee27884ef0f12 0x3472045c0930115 0x1fe408f84eb003a 0x1a1c082823b0fa2)) (q (w 0x231c39987ff0fee 0x7618280d90e2e 0x142400e808b1005 0xa8417885830b9e) (w 0x1fcc36386f516d2 0x3e200ec7ff037e 0x85c2828bd30bda 0x14a429581070462))) (q (q (w 0x200c3438789020a 0x1ccc3ff838f0b9e 0x1fec44186df0efe 0x1fdc3fe8717118e) (w 0xbc45b4801d0bf2 0x6fc36382a10dea 0x230c3f987fd0ffe 0xc7200ec0690b06)) (q (w 0x290443940f9893a 0x109c28f85250906 0xe22082c0f90012 0x220c38d8c5d04ba) (w 0x1fe42c881050ff6 0xacc42e8371189e 0x161c2e78399100e 0x1b1c37a87f30542))))))) (q (q (q (q (q (q (w 0x1a1c25887071262 0x231c40187890a52 0x6ca10bc7f70e2e 0x24c447582bb0462) (w 0x5ec03242618e0e 0x41c3e882f11542 0x1bd438b873309ea 0x19636f877f0d8e)) (q (w 0x2ff403282610ff1 0x1a1c3c48529042e 0xa843fe801d1006 0x230c38b88c70fe6) (w 0x188a032c0690fee 0x22c2ba8af70cca 0x24c4032808b998e 0x743f982a10e0e))) (q (q (w 0x18e42f8869c803b 0x188c2588b8f0e42 0x169c1b885af14c6 0xa8448186870f12) (w 0x1fdc3ff8803100e 0x1dfc38b88c70fe6 0x1c1c49887650dbe 0x2004032c70d0f52)) (q (w 0xaaa0bdc01d00d2 0x1fe460d84f10022 0x189c31a84831236 0x240c09e8a630c46) (w 0x200c15086870f12 0x1ccc3f987f70ffe 0x1c1c4988717118e 0x5ec09ec70d0f52)))) (q (q (q (w 0x5ee00e80691002 0x1ff2032c13d00c9 0x1c541eb417b82f6 0x1ccc3fd832905f6) (w 0x29b40eb42178e2e 0x33410b83cd0012 0x21741b887f90b22 0x161c2c288070566)) (q (w 0x200c3c485290d0e 0x75e3fb8717118e 0xbe42d2897b0c1d 0x53c3ee816d03ae) (w 0xd1c091852906ba 0x8145bf82a10f12 0x230c3f987f71006 0x231c2c28801071e))) (q (q (w 0x1dfc36386a70e2e 0x5ec00e80690dbe 0x8c268414f8ffa 0x1cc1b28367024a) (w 0x23ec150879116fe 0x28fc3dd40238d8e 0x25cc11c86070bda 0x81419a87fb0652)) (q (w 0xd7438687a90246 0x313c01187dd0f22 0x1b1c37a82a116fe 0x201c42c8c068047) (w 0x1ff43fb82270046 0x53c1c788c30fe6 0xe3400e88010b0a 0x8443ff401d80d2))))) (q (q (q (q (w 0x72a011c5cf009a 0x1f6c0aa80e101a2 0x6fc1e587050f9e 0x1d9436386f50b9e) (w 0x3e40f240d18e0e 0x1fe40138ab70336 0x1f9442e8b030a52 0x9e40386870cfa)) (q (w 0x200c01180c10cf9 0x147438040238ffa 0x1fe40fa8bdd0aea 0x1fcc383876501a2) (w 0x21d43ff838d0fee 0x26ec0bb40c19186 0x1fe42d287dd02ca 0x15d4382858f1022))) (q (q (w 0x6fc3fb85f7045e 0x1d943fd88750ffe 0xe3c01180c10e0e 0x19f2011c7fd1186) (w 0x200c01380bb8176 0x19f405b89988183 0x1fdc1c187fb0ffa 0x8143fe80c11366)) (q (w 0x259205bc7f31002 0x15d42ed840514b2 0x88c10281f517ba 0x230c1c68661100e) (w 0x1df463340c18fe6 0x1f74068c38311ae 0xca44cc89d30bda 0x1c5c3a480c10ff6)))) (q (q (q (w 0x8c4008205016e 0x230c3f987fd0fee 0xe343f88069003a 0x14940918096803b) (w 0x14a414640698842 0x1ff438b88c700d2 0x64c0af40699006 0x1fec3fe801d02c2)) (q (w 0x169c1e9406980d2 0x1fe407a87ff1206 0x1a9415884b10a66 0x11240c787dd051a) (w 0x1c1c3b28717118e 0x1ffa04bc80306e2 0x1b7434087f9142a 0x25c3e8885d0626))) (q (q (w 0xa844018585100e 0x240c3ff40978fe6 0x28c431a8a970c46 0x14a44a184170f4e) (w 0x200c2c2818f051a 0x1c1c4988717118e 0x3d4113414f8006 0x4843f988011186)) (q (w 0x1fcc150814f0fa2 0x1ff404b8717118e 0x188a090c01d00d2 0x265c3ff86351206) (w 0x1c1c498891701ea 0x1f740c780a3029f 0xe3409087fb1022 0x1ff404b87f30542)))))) (q (q (q (q (q (w 0x412034c01d00d2 0x8443fc87ff0b22 0x24c440188070566 0x173c33e85290e0e) (w 0x199c19989e8812f 0x15e431340a381f2 0x1c6c20a875f0996 0x28c3fc823b09e2)) (q (w 0x14cc3fd8097066e 0x1ccc0c787dd1022 0x1c1c4988717118e 0x1a1c33e84b10a52) (w 0x28e2e787f71006 0x64c29a8bf910fd 0x18f207cc803028e 0x3644d08bff0596))) (q (q (w 0xf1c27184eb0906 0x14cc1de84150f2e 0x1b7c15080f90fba 0x1b1c37a87170e66) (w 0x200c343867d0962 0x20445f080fc81f3 0x1fe41c787ef01f2 0x1f4427a85010a06)) (q (w 0x1a1c3f982a10146 0x742e787f71006 0x1f02051c0690ffa 0x63c3ee88c300e6) (w 0x23ec3f9801d0332 0x1a405188010d8e 0x81431a80c680e7 0xe3c0d987ef1596)))) (q (q (q (w 0x14041b78bfd042e 0x1cc3e8885d09ea 0x1a1c3f980650b0e 0x19f429487f71006) (w 0x28c40080690ffa 0x1e444af80c680cb 0xa841c787ef040a 0x1f7440887fa80d3)) (q (w 0x108a039c18f015a 0x1f443ff879f0626 0xe3443a880710ba 0x1ce032801d00e6) (w 0x200c3ff8bd71851 0x230c2ba83b30eca 0x2a040308c8d0e0e 0x19400e838d00e6))) (q (q (w 0x2862011c0650046 0x8c3fe407390ba 0x63c12489b28047 0x1fe442e81f50332) (w 0x741c687e50fd2 0x201c011858100ca 0x1f440cc80248147 0xebc33b87790bda)) (q (w 0x1b7c0b4877f0a52 0x8c00e8807016e 0x194051838f0fde 0x242462f862c8047) (w 0x28e1d98c8e804b 0x1ff40328023003a 0x7ec1bd827e8047 0xa842c185e7045e))))) (q (q (q (q (w 0xebc43d40658bee 0x8c00e80ad876a 0x1fcc11388c2816f 0x1fe43fd81f5018f) (w 0x63c3ee82b31022 0x1604400801d071a 0x1cc0118661016e 0x286200ec0230cc2)) (q (w 0x1ce47c86610282 0x85c3fc852903bd 0x161c50c82b30ad6 0x3e63fb8717118e) (w 0xacc2b580c1042d 0x1fdc39c80f91432 0x200438b88c700e6 0x198400e8587016e))) (q (q (w 0x1ff4011809311f2 0x1eec42288c2803b 0x201c40185a7139a 0xc4c5a08b688047) (w 0x1b1c37a80230fa2 0x8e40387ff0fe6 0xb6c3fc8b591185 0x1ce3ff89cd0f76)) (q (w 0x1bd43b280491185 0xc4c363870715e6 0x1fdc01180730fa2 0x200c3ff838d11ba) (w 0x31b43d74023900e 0x1ce3ee87fb0096 0x1c1c37a87650091 0x211a024c8c30d8e)))) (q (q (q (w 0x169c02487f909f2 0x6743e883130ffe 0x8e40388030046 0x692024c0c71001) (w 0x240c1508bff01b2 0x24c43b286c70dea 0x8c00e40b78e0e 0x108400189428183)) (q (w 0x2fe45c18828818f 0x193446740f99186 0x1dac63980f881fb 0x7406080f98ffe) (w 0x2b605689228183 0xe3c28b81350edd 0x7d43fd832919e6 0x1f4457983130092))) (q (q (w 0x1fdc491819d032e 0x1b1c3a486f508c6 0x1fcc3ff88070e2e 0x3040568581071a) (w 0x3060608661003a 0x1b6c486860112e9 0x229c679410590ea 0x1c3408287f901fa)) (q (w 0x1fcc47387fb11ba 0x29ac16c410590ea 0x1acc3fc80d9075e 0x21d4150853b0dba) (w 0x6743e883130fe6 0x2cca090c807020a 0x1fe409d8c85011e 0x1f4418987f3071a)))))))) (q (q (q (q (q (q (q (w 0x313c015408f900e 0x1abc37a836501b6 0x12c3598bf91706 0x1fdc46187170d8e) (w 0x1fec679808f01ea 0x1f443ee83130242 0x6740cb819f179e 0x159443a82a1020a)) (q (w 0x201c3f980c1003a 0xe3c4ea805c8057 0x1b1c47d89810a76 0x14a44be8b128097) (w 0xe3c2188cf30fde 0x1fdc38687a91736 0x1d2402587fb11ba 0x12e3f988010e2e))) (q (q (w 0x28202ec38f00b9 0x174047c80701ea 0x23ec025819d033e 0x30400e802b0d8e) (w 0x17611f80908057 0x87a048c23f0439 0x8fc1cb4121847e 0x55612a87ee826b)) (q (w 0x1fba0afc23f0e51 0x8fc4d84161923a 0x5de11f893e82d3 0x301a0bdcbbd0fdd) (w 0x8fc557418f847e 0x66611f8b1e8327 0x271a0cdc23f045d 0x8fc3a3419f847e)))) (q (q (q (w 0x75e3da87ee834b 0x1fba0f2cba30fdd 0x8fc3de4087810e 0x84611f83c883eb) (w 0x1fba067c23f019d 0x9ec3f742198432 0x87e00387f8843b 0x230c0df819915b9)) (q (w 0x1c2c187070eca 0x2e45e0422f8ffe 0x31c09f88fd017a 0x197c0ab83050256) (w 0x21543bf879d011a 0x1a3c2ba87d10b1e 0xc46181bf0332 0x169c10f84f302ea))) (q (q (w 0x8bc3ff88071006 0x79a05cc01d0ffa 0x6fc3d6887d0ed2 0x2e3c30a822b1186) (w 0x2e43fb8bfb02a2 0x169c10f84f30b9e 0x14243ff88071006 0x2e600e87fd045e)) (q (w 0x274c12c84530fb9 0x5a42f684050c22 0x33f42ba80910bce 0x6fc0468add1776) (w 0xc1431a88c315ce 0x1f0c3bf8765121e 0x1b7c383870d1162 0x200c2d380b90ff6))))) (q (q (q (q (w 0x1fcc00381750732 0x1ff440384f30ffe 0x2d12046c01d043e 0x19c406886450dee) (w 0x1fcc2fb87b700ca 0x1ff404686c70d4e 0x26543d64065803a 0x6645b487f7060a)) (q (w 0x6fc3f9821f0b06 0x2f5c5dd408d8ffe 0x1840778575138a 0x6fc0468091991a) (w 0x1bd43ff838d1186 0x7438387650d8e 0x19d2046c80300ca 0x18d467988c500ee))) (q (q (w 0x87c1cc8b6301fa 0x24405cc7fb0ffa 0x1c341c688c3037e 0x200c04687071262) (w 0x19400e87ff0fe6 0x10ba032c0650cc2 0x5fc01e87a70a32 0xf444a28a7308aa)) (q (w 0x1f6c12e8075078e 0x2dbc2688add1242 0x18d446181bf1972 0x22c443683110612) (w 0x1ff400388030b4e 0x1e742c088010ffe 0x1b1c37a88fb0dbe 0x7410f87070eca)))) (q (q (q (w 0xf640387f300ca 0x1eec4a180a707dd 0x1d404d84051622 0xedc26885d90fa2) (w 0x230c0df820516de 0x5d40018b0f0bda 0x20043ff87f3000e 0x1ea436386f511f6)) (q (w 0x2b5c3be821f0e1a 0x148c0618b54811b 0x2345758483113e 0x1cf42c0838d0f6e) (w 0x12440384f30e0e 0x87c3fe8065007a 0x26c1ff4049803a 0x230c0df8b6f09a2))) (q (q (w 0x1b1c47d88010ffe 0xf400e87f300ca 0xf439187f6807b 0x20043ff80490ff6) (w 0xf6032801d043e 0x1261c6855d0049 0x160440088c3044e 0x198401e87f300ca)) (q (w 0x12240c1403d807a 0x6641d6888680cb 0x1afc12e8c5c811b 0x51c462818b144a) (w 0x1c1c498821f09e6 0x54c0a587e08123 0x2441338a248137 0x1eac04d87dd118a)))))) (q (q (q (q (q (w 0x2e4197808d0fee 0x1b7437a8931189e 0xe6436387070e1a 0xa842e788c30b0e) (w 0x13cc01e88750fe6 0x23600e821f0ffa 0x17dc06787b71209 0x74542808d1006)) (q (w 0x201c01e88751186 0x40455f8674811b 0x2461cc88c5156a 0x26e2df8ae50ccd) (w 0x14b2053c3371542 0xcbc05385890122 0x1c3449880b9170e 0x21d400381750e0e))) (q (q (w 0x7401e87f3011a 0x1f7409181f6811b 0x2dfc3c881490172 0x24c438688010542) (w 0x120c0ea40918e0e 0x1bc42ba82e5113e 0x17b445c8635054e 0x80409181330cea)) (q (w 0xe64462833500ee 0x20041028007071a 0x201c279870d0f52 0x234048821f0ffa) (w 0x29e00e88c30fe6 0x226c0a9814b0075 0x1ff410f80a70fba 0x74461808d100e)))) (q (q (q (w 0x29e294889a8077 0x169433682530771 0x15d43fb8405060a 0x26642ec86f10cb2) (w 0x19d42f68635054e 0x231403b8a2f0cee 0x8140ba838d0732 0x1c343d486df0f3a)) (q (w 0x2f610f87fd09e6 0x1ff43ee852f1135 0x1fec05e87fb043e 0xf440380910076) (w 0x23446188010fe6 0xcbc034403b803a 0x20043f9803d018a 0xf601d808d003a))) (q (q (w 0x1c1c49880b90e19 0x1dc1ae8b048123 0xa9c2f68bb916c2 0x198404880490aea) (w 0x1fcc40082050ffa 0x234461870d0f52 0xf43fd803b003a 0x15d4659857e803b)) (q (w 0xe3400e87f08077 0x28a01ec1c9003b 0x118c015404980d2 0x239c3f988010092) (w 0xf600e853b007a 0x1d24039855115f5 0x2d8c24486350e2e 0x1fcc3fd80f50ff2))))) (q (q (q (q (w 0x7443a87071262 0x192024c03d0182 0x23c07a87f90276 0xe344e7826b0542) (w 0x1243f9803d0ff6 0xc9a01ec01d0182 0x237400e4049878e 0x8a01ec03d02ea)) (q (w 0x412034c01d015a 0x22c00e802b02ea 0x21d415087071262 0x10ca034c7f300d2) (w 0x1eec461826700f6 0x19843b5880301f2 0x23ec01e87f7003a 0x1a603480738d8e))) (q (q (w 0x72011c0230039 0x5d401180779246 0x5d402540238182 0xae034801d0056) (w 0x77c09d404b80ee 0x3544ce407797fe 0x1bd401e853b00ee 0xac1c680690d8e)) (q (w 0x1f4418987f30046 0x201c00e804b033a 0x2840de82fe807b 0x65c0ce803d19e6) (w 0x1fcc40088070096 0xac011801d00d2 0x761c687f100e6 0x1c6c13482cd0355)))) (q (q (q (w 0xa1c32d84cf04fa 0x87c27d84ff0752 0x22c434087090f3a 0x169c00e87f50dbe) (w 0x1ffc1708af91006 0x173c00e87fd100e 0xd8465b81aa8047 0xd3415f81c30376)) (q (w 0x1be40bd8b69068e 0x1f7438481130dd6 0x1fec5db82090222 0x1fd43fe8a0d08ce) (w 0x20c5db402b8542 0x1c240918111035e 0xac2fc86df13e2 0x22fc2f3840503f6))) (q (q (w 0x201c3f985830326 0x7457c87f50ffe 0xae01185f705c2 0xf608886df0e11) (w 0x4443db827317cd 0x8c01586df0e12 0x8e00e87f5100e 0x8ca015c467176d)) (q (w 0x1e74136826906be 0xc3c36f87e7134e 0x22a437b84788097 0x29c4b040698bee) (w 0x1ce27986f10c6a 0xddc1b184d50fb9 0x20e3fa89a700ef 0xb8457c87f5007a))))))) (q (q (q (q (q (q (w 0x22e00e87f30046 0x2360ba88a70c8d 0x201c00e80230116 0x199c545871e8047) (w 0x190c562408b8cd2 0x743fa408f9592 0x28740aa85ea8123 0x1c9c1e289170842)) (q (w 0x31f2051c5831386 0x43c16481b3153a 0x3643e989ed031a 0x1fcc3a78bff0fba) (w 0x744d3894d06ba 0x1b1c37a86df0e12 0xd8434e806a814f 0x200c085887f101e))) (q (q (w 0xc2c18387f30ffa 0x270c05187f9014e 0x2442e7858303ca 0x1d4400e89eb0df6) (w 0x1ff2035c0230dbe 0xd74532852904e2 0x1ac5ed89a7129a 0x26ba035c0230122)) (q (w 0x3640d984e71516 0xd24294810d11d6 0x1ff440187f70f12 0x27ac4a486fb0b9e) (w 0x1bd436f8751003a 0x160c0f280230d8e 0x24403587f30542 0x8ec083895a815b)))) (q (q (q (w 0x200c3fb86870f12 0x2b43fc87fd0ffe 0x1ccc36f87510b9e 0x1ae03587170e82) (w 0x1ac056c0bb0ff9 0x2af40d9406b8046 0x1943fd40b9821e 0x5c02981230252)) (q (w 0x87c0ba80b901b2 0x184a029c1e50542 0x17940fd85ed0232 0x1fdc50284050bd6) (w 0x2442c187fd00a6 0x1fcc0b38bb7043e 0x1dfc4f586fb0f0a 0x200c38b87330dbe))) (q (q (w 0x8c00e806b0ffe 0x1ac0b38785011e 0x4d2029c023003a 0x14c035c2e1003a) (w 0x245c39383c480a7 0x2ee5ed898a8173 0x89410680af1721 0xbac1778041001a)) (q (w 0x6fc414889516d2 0x1f8a05ec26505ea 0x27442a8853b166e 0x42c407835d06c6) (w 0x1b1c35382a1014e 0x270c3fc80910fe6 0x14c01185cf0146 0x198a051c58303ca))))) (q (q (q (q (w 0x268431a899716d6 0x2ffc06c84e70906 0x1fcc150808b060a 0x1c1c49886c70dea) (w 0x1f4a045c0a30046 0x1bd45ff8377139a 0x6442b940a38d8e 0xd8c3ee87d10aa2)) (q (w 0xc34085880f014f 0x1fcc36386a70146 0x74048808b0ff2 0x7404680530b9e) (w 0x24ac0d9408b80a6 0x145424184050206 0x1fec3f98cf30a72 0x154429d87170e92))) (q (q (w 0x323c58c86330a52 0x1ac02980230116 0x1ae05782ee80a7 0x8e011894100a5) (w 0x201c3fe84f30041 0x1ff2045c7f900a7 0x7404540218042 0x14a404b80568117)) (q (w 0x1fac42e80d90fba 0xddc359835d06c6 0x1ff43fa84e50042 0x8c170880712c6) (w 0x22c3f982a1003a 0x1fd403b84e480af 0xb8440389630fe6 0x15e02b8077803a)))) (q (q (q (w 0xd841af81d90299 0x1bd44d3894d16d2 0x112045c2a10d8e 0x1b3c34886b106c2) (w 0x16cc31c8339038a 0x1bec37a80e101be 0x1b1c35988470de2 0x13cc150801d13d6)) (q (w 0x87c2c387fd012f 0xb84403896300ae 0x8c3fa87f31006 0x7404640a3803a) (w 0x15e02b80a3015f 0x562051c8c90561 0x201c049821d14be 0x28c08840c18fea))) (q (q (w 0xc5461682368147 0x22b41a381b503f6 0x36467986eb0df2 0x1d3c02f83930e12) (w 0x1fe406087dd06c6 0xb8440389630146 0x3063fe82a10fea 0x1ff40608073043d)) (q (w 0x306170880712c6 0x24c2a8821d1759 0x2f8c0d3820a8187 0x4c34c86d10dae) (w 0x49437586f9115a 0x17c1c98709024e 0x30c3ee83630e9e 0xa8440385870b9e)))))) (q (q (q (q (q (w 0x30e23a857080bf 0x17c06189ab0d45 0x258c3f987f50182 0x7401182e1100e) (w 0xfc4f8405780ae 0x225c0d582470d32 0xd841af8b69189e 0x155437a80e101be)) (q (w 0xa8436386b3043e 0x1fcc3fa898b04ca 0x7440389631006 0x201a02fc05705c2) (w 0x17c36f87090222 0x3842cf40c18122 0x5f46278c5c8187 0x1a6435d812f028e))) (q (q (w 0x1140fe80c30d26 0x10a41ae87e1068e 0xec311848b0c6a 0x1bd435389310c4e) (w 0x161c2e786c70e0e 0x66c2ba82a1043e 0x17c06087f300ae 0x8c43a8023003a)) (q (w 0x161c04587f2808b 0x7401181350122 0x1b940d9405785c2 0x75c0f28057060a) (w 0x740228023026a 0xab40ae405785c2 0x17e0118045003a 0x240d983e90191)))) (q (q (q (w 0x1e1c4a1802f1536 0x17f42a1841d0432 0x114011813500be 0xbe2ba82e1003a) (w 0x17e2df85ff1465 0x6ca060c5870115 0x320458b866900be 0x304182830d0fa2)) (q (w 0x4d40178b870fe6 0xb8400e80450046 0x26d202fc0570122 0xf143248acb0972) (w 0x9d41e240c1917a 0x26e04d8668818b 0x32043e8830d0115 0xa404540c78b0e))) (q (q (w 0x4c2064c5870b82 0x3042f4843d156a 0x3240d985ff0ea6 0x17a2063c7fb018e) (w 0x1d4c1c382d710ce 0x320458b81b30bfe 0x1d2459b855b0fa2 0x1e543c986a70e82)) (q (w 0x31c3fc803b0912 0x17c3f987fb0542 0x8c09a809100ae 0x1ff4170801d008a) (w 0x15e13286108077 0x4d202fc8bd0189 0x1d4c14940c585c2 0x1bc58b81b30bfe))))) (q (q (q (q (w 0x2edc0b387851902 0xec0118045003a 0x5e423888ca8077 0x3c2063c64b1902) (w 0xea064c7071262 0xee170801d026a 0x192c47581cf0cc5 0x57a067c9e30366)) (q (w 0x6b40f28231039e 0x10341e240cf819e 0x19a44d781e90c92 0xbc4b640d18b82) (w 0xb8406781b301a2 0x8c01d853b11d6 0x121419c402f808a 0x19a42068305036a))) (q (q (w 0x192420e83c50b7e 0x14ec0178acb1536 0xbe01180450076 0x23ac46f8c8102e1) (w 0x18d406440d18366 0x26bc077c7f90193 0xec067857500be 0x8c022802f05c2)) (q (w 0xc1400e831e80bf 0x29ac1ae85c10cd2 0xec068805f0a9a 0x741708023008a) (w 0x17f4077867081e3 0x15d4017805f0a9a 0xb84011803b019e 0x8c02280d1008a)))) (q (q (q (w 0x17e01d801d05c2 0x17e02f800701e1 0x1fe42ba80c91595 0x33c017805f0182) (w 0xb8401180450076 0x16fc064866281a3 0x3043fc80d111be 0x11401d80cf0aea)) (q (w 0x17c01782e10046 0x153421d8a9a805f 0xbe01d805f005e 0x332201dc1090871) (w 0xbc43a4045836a 0x169c05b40238046 0x2be402988030ff2 0x7440387ff0fe6))) (q (q (w 0x58a017c02305c2 0x2f0c167405f8782 0x2de38389311206 0x8c3fe813d1001) (w 0x2dc3fe40c1805e 0x1fcc15080230ffe 0x2e2c0a787f8816f 0x1fcc15080b7005e)) (q (w 0x30401187071262 0x1fec19782ce805f 0x1fcc2bb82a11966 0xbc10f88010ffe) (w 0xbe01187071262 0x2f9405bc0231001 0x1c1c498853b059e 0x1fcc150802f0046))))))))) (q (q (q (q (q (q (q (q (w 0x1fe448b89968183 0x3263118bcd0c6a 0xb8400e84650c15 0x33c06487fa819f) (w 0x24c43ff80b70aee 0xa84060802f0e0e 0x2be404140b78fe6 0x2e32041c2e1003a)) (q (w 0x246c38389310542 0x188c24186350106 0xa844008be50c4e 0x1fcc05b87071262) (w 0x20e011802f0182 0x1b7c38484cf100d 0x87c5ba87f2816f 0x1c1c498817511ce))) (q (q (w 0xbe041802f0046 0x251c36182a316ed 0x30653f8a308107 0x22c170801d15f1) (w 0x17441a340c98b0e 0x1dfc5c780e90736 0x199c31a86231006 0xa42d288010ffa)) (q (w 0x24c436386a70dbe 0xc3c18282a10e0e 0x32401185870116 0xa601780910fe6) (w 0x2734334809d0f75 0x1b7c3bf88030fa2 0xc140648029061a 0x161c04887f30116)))) (q (q (q (w 0x25c4014029805e 0x744038af90ffa 0x244017858705c2 0x22e01487f3043e) (w 0x87c07b8ab90a25 0x1640338890812f 0x157c1e38455119a 0x38406f87fd012e)) (q (w 0x3043fd848900ca 0xdc0458a97147a 0x2004485878502ce 0x2440178585003a) (w 0x1d243a0821f000e 0xa43f982a10e2e 0xa400e803b0046 0x325404388d0806f))) (q (q (w 0x31c08a81b300de 0x242c0ba87fb065e 0x214a02cc1670f0a 0x1ff4096880903de) (w 0x21a406f88db096e 0x12245b180650816 0x1fdc0eb880300b2 0x161400e88010116)) (q (w 0x1dfc10f8091005e 0x1c5c3a487330dbe 0x24c401487f30542 0x23401b80230e0e) (w 0x1c2014c029003a 0x3a43fe4037803a 0x24436f858704ca 0xbc01480370ca2))))) (q (q (q (q (w 0xbe40187f305c2 0x1c2441a8a09014d 0xbc3f988030dbe 0x2b1a017c0290122) (w 0x334252403791fa 0x151c689816d097a 0x37c0db894480b3 0x95c4f9835f06c2)) (q (w 0x8145bf8791007e 0x30c47d88011142 0x8c36386f50542 0x1fcc4018265043e) (w 0xa601780290122 0x242401282d113b1 0x96014802305c2 0x17b446385631771))) (q (q (w 0xbe34484ad0e22 0x2d8429485ed0ead 0xbe017835d14ca 0xd741b582211761) (w 0x28f42df8912807f 0x19e6568ac114ca 0x174c226406f991a 0x146028898700f6)) (q (w 0x1ffc40385a70095 0x7401487f30fea 0x46c3ff404b9006 0x74170821f0ffa) (w 0x85a025c8030096 0x25343fb8271004e 0x2be440383710282 0x14c400802109ca)))) (q (q (q (w 0x7401187f50ffa 0xa4170804b0b0e 0x116c3d340219006 0x1bc431a891f147a) (w 0x1e9c2218670804f 0x9c3fb87ab0a52 0x2be427986f10c6a 0x1e145db87fd100e)) (q (w 0x8c010821f05c2 0x2242010c803003a 0xa40564027864a 0x19c0b3404b8042) (w 0x323400e804b0f0a 0x8401285810052 0xbc3fb40218046 0xbe3fa87fd1006))) (q (q (w 0x82024c04909b9 0x11a42c0404b80ee 0xa4011804b004a 0x8601080af0042) (w 0x1e6c35a84f301c9 0x4c05b83610d2a 0x1acc36386f5115a 0x119c49740138542)) (q (w 0x87c5db87b71716 0x189c24180b10026 0x18d431c85770376 0x20043fe84590ffe) (w 0x24c41708af90d66 0x1b1c37a88ad0e0e 0x7440380230042 0x4e3f982a10122)))))) (q (q (q (q (q (w 0x87c5e585a50b39 0x1e743fe85850192 0x1bd445681b50dbe 0xa8440380230d8e) (w 0x61c281879a804b 0x1fcc04880250026 0x16d2009c8070ffa 0xd8c22c87dd0c6a)) (q (w 0x8c05b80c906ba 0x1fcc1508091003a 0x4c01087ed0026 0x17641a086b28027) (w 0x7c4128832901b2 0x17b407d804f0fee 0x319c5df87dd0ff2 0xd8c279885d04b2))) (q (q (w 0x2244a687a906ba 0x201c170870d09ca 0x1fcc3fe8af91002 0x24400e802305c2) (w 0x582012c0130042 0x1c8c24387ff078e 0x6cc37b80d50ff6 0x1edc2338af10fee)) (q (w 0x200410f8785176e 0x740498023004a 0x2672011c0130042 0xd741b187dd145e) (w 0x4c04887f309ca 0x4e01082e10046 0x201c32389ab0141 0x740118013000e)))) (q (q (q (w 0x4e00e80c50042 0x7ca011c4f30111 0x17b43c882a7052e 0x191433a867106ba) (w 0x11cc2368a3d078a 0xa63b685b6804b 0x82025c5c5031d 0x1e2009c0131282)) (q (w 0x1b1c37a83130092 0x152010c7170e82 0x4c3f840498026 0x14e00b81a2809f) (w 0x17a02ac8fd0181 0x126c01c405f8786 0x201c41d87f48073 0x19e024801d1006))) (q (q (w 0x1b543ac84d50f75 0x1de00e87f51356 0xd8c1d382630695 0x1fcc02480770fba) (w 0x7436f87090fea 0x201c107822280ef 0x1dc3fe80130fe2 0x118c01c407980ce)) (q (w 0x1e43f88067100e 0x194c39a40398026 0xd043b085790c46 0x23ec4988c270d3a) (w 0x1c1c1af83610636 0x99441a898b0d8e 0x1f740b7896080f3 0x104c2a7852905ae))))) (q (q (q (q (w 0x28342ba816b0912 0x1fe4224819b0bee 0x200c3fe814101ea 0x161c2e7887500f2) (w 0x1fcc3fa80130092 0x1ee00e8039100e 0x173c43a80791169 0x161c40387f30fea)) (q (w 0x7400980490072 0xd7c069407b80f6 0x1b1c41a898b11f6 0x161c401808784ca) (w 0x1fa2045c801040a 0x25e40380390282 0x22c04b80770ff9 0x4c01c804900f6))) (q (q (w 0x1de00e87f50fe6 0x16c43fd846f0dcd 0x1cd40e984ab086e 0x118444887b31136) (w 0x1c5c3a082650892 0x1ff40a086df0efe 0x161c3c2849b176e 0xe443a821f100e)) (q (w 0x1fc403b80490fea 0x237203dc01d0026 0x1dc03d808b82ea 0x1e143db815a80f7) (w 0xac03b4097803a 0x7403d8803013b 0x1ee03d880308c6 0x1b12053c2a90b39)))) (q (q (q (w 0x12ac35587350b62 0x10c21a88910102 0x29c2ba85db054e 0x201c2248bb70132) (w 0x6d4132870d0f52 0x81440189f3001e 0x22c36388fb0fea 0xe4401826512a2)) (q (w 0x1b1c47d87f50fe6 0x1dc024807b1002 0x7404e800f803a 0x16a007c00f08c6) (w 0x2a41af83610686 0x24132883511b6 0x101440187ff0ff6 0x33544f58169121e))) (q (q (w 0x744e180b90ff2 0x664007804f0036 0x2443f980490b06 0x2874230805c8073) (w 0x66001801911fa 0x21c0fd84190135 0x161c009898b060a 0x26a021c049001e)) (q (w 0x10c401405b8656 0x472021c0910fe6 0x2b142ff8b6106ba 0x13c024801d0646) (w 0xe60218039001e 0x240738caf1121 0x1c0ba801b19fa 0x59c1958bb70f0a))))))) (q (q (q (q (q (q (w 0x3c22d805a8087 0x13c0218bb702ce 0x10e00e8039001e 0xe4021801f0121) (w 0x32c43ee4039803a 0x1fcc5b283630bda 0x27ac41a87a906ba 0x200c0248039003a)) (q (w 0x104415240438122 0xb1c1b081b91292 0x203c41389eb0bb6 0x20041328205129a) (w 0x200c3ff89030ff6 0x194400e80910fe6 0x10c0248039001e 0x1fd405d88028087))) (q (q (w 0x124007801d0086 0x16e5ce8b188087 0x200c4008205010d 0x10c2c387f30fea) (w 0x12401c8013003a 0x1761958c8e8087 0x59c1958027176d 0x74027800f0086)) (q (w 0x208420283ee804f 0x814027801b0ffe 0x254403a87f31002 0x10c00386c711f6) (w 0x200c1328039001e 0x29c024801d0fea 0x9942c28827036a 0x81400e87f51006)))) (q (q (q (w 0x1fcc02480391002 0x10c3fa801f004e 0x742ab401b803a 0x209a007c00f0036) (w 0x114227401b836a 0x9941a4401f849a 0x12404888030ffa 0x7d42c5844e804f)) (q (w 0x1f7426a8b831472 0x200c132883506c6 0x2443f987ff0fee 0x19fc49488e90e62) (w 0x1240078027003a 0xc1464d846a8073 0x1e402640439316 0x1fd42c38087040a))) (q (q (w 0x7400988070fe6 0x11640180390092 0x76c12680431705 0x99433f88e9001e) (w 0x1b2402640439316 0xd8410283410086 0x1fcc41a808706be 0x161c01380130122)) (q (w 0x1c1c49886510072 0x9e4018049008a 0x15d441383cf00d9 0xf1c2d0859b036a) (w 0x1f403f82ab03da 0x1cd421b85a5003e 0x1d0402482650f66 0x226c3bf88e90e62))))) (q (q (q (q (w 0x1b7c33f87170502 0x1fd43f985cf10ea 0x13cc00787f7003a 0x7e013821f0ffa) (w 0x309c18b835f0aa9 0x81439a85f10b66 0x23a402482650f66 0x7c400867f1252)) (q (w 0x1fd43f988070026 0x7e0338587003a 0x9c0ba89cd0c19 0x2d4a00fc01f003a) (w 0x2e0c33f842b11d2 0x7c4f680670092 0x200c007801d0fee 0x6940cf8a5c803f))) (q (q (w 0x120c21385268073 0xf2c4ad81cb0ff6 0x10e10f87170e82 0xc0c15e82d30069) (w 0x253c01c804301b2 0x3c3fb817510e6 0x59c19587ff0f0a 0x242c180130fe2)) (q (w 0x4dc30e4035803a 0x2ca441087fb080a 0x18c01a8801040a 0x3c3fb80070012) (w 0x19fc3b987f30f0a 0x47a01ac01d0ffe 0x5d401a80eb005a 0x1fc400e81670656)))) (q (q (q (w 0xd600f8013004e 0x31ac01985c90cd1 0xd407380cd1a0a 0x740b3832b0f0a) (w 0x7c00980270fe2 0x59c1958c8f0092 0x4c01387f1003a 0x12fc2354035803e)) (q (w 0x152c2238ad118ee 0x5d400e80350073 0x4c01387f1003e 0x2fcc4d183c4806b) (w 0x2edc11e832b0c02 0x7c0ba800f003a 0x10e00980270fe2 0x2e641818575160d))) (q (q (w 0x7ac0fd88b2808b 0x1fec2448045036a 0x5d465783c5042a 0x23a4024832b000e) (w 0x87c38389310cfe 0x4c3f88c6f001e 0x59c00f8803006a 0x10c00e80270f0a)) (q (w 0x168413282a8808b 0x2402283010122 0x1fc463783eb0092 0x7c40180350026) (w 0x3c00e81670086 0x263a022c027000e 0x1e140ba804501ce 0x7c00987f10656)))))) (q (q (q (q (q (w 0x116013801d02ce 0xb418183e50579 0x5d400281d101d6 0x168a002c0130fe2) (w 0x20042c282050382 0x31bc00283eb008a 0xd4003867f11d2 0x3c3f987850086)) (q (w 0x740b3832b1006 0x7c00980270fe2 0x1fc40b3805d0092 0x74013801f0026) (w 0x5d400e80430072 0x4c01387f1003e 0x291c2e5889c803f 0x8a401680eb07ca))) (q (q (w 0x26ac3fe80130fe2 0x612013c807003e 0x27e40d983850642 0x7c00987f103f2) (w 0x1fc401381f91582 0x92016c01f0026 0x7400f89eb0f52 0xb450787f3009a)) (q (w 0x9600987f1004e 0x9417e8475003d 0x6340ca82fc804b 0xd843a54025804a) (w 0x203c50c83170636 0x98c403875907aa 0x1eec5c187f70ffa 0x743fa87f3001e)))) (q (q (q (w 0x26ac36a8758804f 0x1fd400f8049004e 0x9600e80250f76 0x1faa013c69f0ff9) (w 0x1a7c3fe87390a62 0x98c12d87bb0d3a 0x203c46383170636 0x201c00f8a43134e)) (q (w 0x1fdc3f987f506c6 0x269c36a800f003a 0x1fd401287dd06c6 0x9600e80490fe6) (w 0xb0c1cf80471061 0x4101807d0496 0x2c6c05880e30d6e 0x1b1c42f874111f6))) (q (q (w 0x87c009801d1486 0x1ff411484f30016 0x1fcc00987f1100e 0x87c00787f70fea) (w 0x743ff8049004a 0x1a7c3b8400181fe 0x7c000802d9356 0x6012801d0fea)) (q (w 0xd60b384750479 0x74012801f0002 0x16942c289688003 0x7c007884700e6) (w 0x2e6201cc80709e6 0x20042c282050036 0x1404b8007001e 0x1fcc01c83050742))))) (q (q (q (q (w 0x1e14003821f0fea 0x1fc45db81f90ffa 0x1600f8013003a 0x2cc12d825f1155) (w 0x1e4458981a9058a 0x309c0ee88268037 0x6c1b0835f073e 0x1b1c47d86f1108e)) (q (w 0x2cc34c401b840a 0x2c4c03e807f0da2 0xc6c45181c70f22 0x81400d83a1073a) (w 0x1ff42798005009a 0x1fd43f988070026 0x1b1c47d8587043e 0xb4007801d0fee))) (q (q (w 0x9400e87f5003e 0x9401a80010092 0x7a000c01f003a 0x244a000c0011282) (w 0xc5c13b40058b72 0x4e02d862c801f 0x200dc33f0001 0x7e3fa801d8716)) (q (w 0x2012cb430001 0xdcc000403597d2 0x10e3c780008073 0x2022c1390001) (w 0xd6c000404786aa 0x1361bc80008093 0x2027c3910001 0xd64000405b86ae)))) (q (q (q (w 0x18e1a7800080bb 0x2033c3510001 0x26dc000406d856e 0x1e600d827880ef) (w 0x203dca4b0001 0x6c1b5407d855e 0x2065fa800080ff 0x2043cc250001)) (q (w 0xd4c000408b8436 0x25e52780008123 0x204ecba10001 0x288c00040a78426) (w 0x2be5558000815b 0x1a5a000c0a50001 0x6c01f40a58036 0x11c28d8a648037))) (q (q (w 0x11e41587f0807f 0xfe484803f0c59 0x2f2059c6a90e0d 0x1fd43ff880712c6) (w 0x1c1c38488e90d42 0x1fc401286df0cfe 0x2e614b8048816f 0x2a600080a911e1)) (q (w 0x1e611286d300f1 0x1fc40df8895050e 0x23a438485cf0ffe 0x20d44c582c70cfe) (w 0x9436f801f04ca 0x7ec00880a88183 0x6fc44a8829050e 0x3043ff87f11002)))))))) (q (q (q (w 0x262c132835d058e 0x1c24474801f106a 0x2a601286df0cfe 0x200a060c09d0365) (w 0xc1c17540a98152 0x2fc68240c38536 0x30402480010066 0x27cc05e81fb060a)) (q (w 0x200c2c185cf0fea 0x19fc47486df0e12 0x59c5db87070d42 0x1ffc0df8785009a) (w 0x2f32000c7f1011a 0x200424c808506ea 0x1640df87fb0002 0x1e140b387ff009a))) (q (w 0x87c0038175011a 0x27ac4a488030fe2 0x600e80a9004a 0x1e140b3804d00b1) (w 0xce0038175011a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8855473083362518974579),(1,14698537099),(2,136905372786802),(3,1761313),(7,36574027775859910850781231),(8,517972787932028935),(9,9187496482084272357490),(11,14161666199),(12,1058466322847940655),(13,73753330487523611641184284),(14,193),(15,64),(16,8522940745993075220505),(17,4464548962834684772384),(18,46),(19,132501419991136),(20,36271907132028932963270696),(21,1085490669391708193),(22,1085491215522603041),(23,616566683378365446756130742304),(24,12886147105),(25,986393881846112289),(26,12148170866),(27,75264487762128769931346074),(28,1548469),(29,123708951232545),(30,8892389055965251952672),(31,1121520566727303282),(33,98415552807026),(34,14698127515),(35,864791192133828640),(36,103366039781530),(37,9187564043226314096687),(38,1548445),(39,183),(40,7464753769368126177029977337618449),(41,75264487744112172667101298),(42,616566683747358887126347874419),(43,13577312604388730609711),(45,1466539),(46,1466523),(47,1121528264315855061),(48,1121525514999611506),(49,1548467),(50,75259875432023017860251670),(51,1548459),(52,72846451610422778749632626),(53,11437233557519047376915),(54,12013690994),(55,1121523311345606770),(56,9150666030035836985376),(57,8892389055967399698488),(59,136904365744242),(60,6125550162029170395355732733394982),(61,136903292002418),(62,15168086130),(63,274748167525040156),(64,1548456),(65,4125801216374110231535199050606415046567591942),(67,864776349599670305),(68,4464548963384440586272),(69,129207784521867),(70,15101067297),(71,1121525510368862322),(72,134704872964285),(73,1974445),(74,100948663637102303597707278),(75,8265132242502950150177),(77,136904701477048),(78,15772434605),(79,8356649896469834682721455458058272),(80,117657945710647),(81,596758127792004614800076628000),(82,4206132396423546994706),(83,132506923581613),(85,16712081580),(86,16376365213),(87,16376365237),(89,1035858704312188975),(90,121506504794145),(91,74961887183172106957234282),(92,103365502779443),(93,9186992021191646371872),(97,11437499275394888933414),(101,1116998272919207993),(110,2398324453952643661847),(118,8486484176286730051672),(121,8523382168583935721586),(122,15503909071),(136,96722957958226299228446752),(139,108208010958545957809872934),(144,1053936882281431087),(157,117659959230487),(161,15101231311),(162,8671010155020405497970),(178,995415378846400626),(179,123158188458017),(185,614091105199181172742953287795),(187,8523413684433464639535),(208,1121516168412774514),(215,74962293205216857603391603),(230,1040430481513177223),(234,1117010361842286614),(264,72544035498868365467181078),(271,704545),(282,8892384612299075870834),(311,34760565381062160053256230),(320,544997682218278945),(321,136905372786833),(322,1751943688910684175),(323,11806425149669825126432),(328,136905372786745),(330,34760196392147388622708762),(346,118211795632242),(356,136903493386397),(364,1040451924875903126),(366,132506923532469),(378,11806425149670160793647),(379,96723215973969593341706272),(383,1085494518890553458),(396,292759817054060569),(404,128657490829387),(420,508960088569282592),(466,1441187618913452064),(475,93696215596118192817561625),(479,30790016876566),(496,31133049944360137064308750),(509,136903291977842),(515,1747449987975569480),(519,11437445227251558113302),(543,436884901674221593),(552,1504245711217672206),(564,136904701649010),(568,14832304161),(585,118211795902578),(588,517972787932479526),(602,1819489987075645487),(612,8671010166567827783815),(623,1540278906820018198),(677,123705796829329),(683,136905372590272),(688,968389380820852888),(703,129208120270962),(705,15436898419),(706,15705333875),(749,58830449360938),(764,1085496717980942542),(777,202317723697200),(786,463901001343385614),(788,134705409843314),(789,124808731189362),(790,136904365981810),(791,132506923368636),(793,16711491698),(795,13872496542212319518776),(801,136901345615986),(802,16443416690),(803,12886179873),(814,1693419988130136120),(815,1693419987324829752),(831,424),(844,222652312666118),(848,3449143),(867,432),(868,7504788693721075031186426613301288),(876,16174973135),(879,413),(888,66528238829624),(890,3547447),(891,16174973073),(899,420),(902,416),(905,3547457),(907,428),(921,3514703),(922,7584153648),(928,3514711),(932,3514715),(940,292764765259038737),(946,3449191),(947,3481959),(955,123707944271905),(960,1008919579853389968),(962,123158188490785),(975,74962256289213461229142160),(978,124259109585010),(980,3416427),(987,132506185343009),(991,792356585258722879859044245536),(996,9150620967646654177296),(1004,8855256894083166822423),(1011,544971292731113504),(1029,1080969473349263407),(1031,35738154827808),(1033,12765664863547799822362),(1035,14765433011),(1038,16712081589),(1043,26391433527334),(1044,463901001410535438),(1049,4464621008333423632416),(1050,508942496047685664),(1059,66527433523256),(1067,124259244089458),(1070,136349643186265),(1074,136905372737650),(1082,15772475506),(1085,132506923270320),(1086,36573843430029008950460454),(1096,14228775057),(1098,11142297321521979711530),(1100,11806425149669892284448),(1101,66526963794007),(1110,11437526296992653131814),(1140,3481903),(1142,1697887849535553558),(1144,6125438744705404038538038238920710),(1148,16174645368),(1149,3547439),(1153,128650578813027),(1156,136904365719666),(1172,3481969),(1176,3449203),(1184,2040049),(1187,32340684347767820887670790),(1190,35737886392352),(1196,132506923581610),(1198,16712081615),(1200,134156593750236),(1201,105565331071033),(1204,1044962122311319758),(1219,1657386792527601681),(1221,508942495779250208),(1225,16712007797),(1229,1914056233065988110),(1234,120410952876146),(1236,75264266383184937621291122),(1237,132506251927705),(1247,1116998272918356000),(1254,15100747921),(1260,1121528264315601077),(1263,121510397894811),(1273,11142342363015744405542),(1277,1085496717980942481),(1279,124256962101362),(1284,96718234826095207838384153),(1289,34155733468816078933450784),(1291,7416419864085382987911),(1303,117110606110834),(1306,1117022462577901683),(1309,131954280636463),(1314,2877773149089082458118),(1324,120410953293938),(1330,136903963148402),(1334,127008761258150),(1337,113813212414094),(1339,14430126281),(1342,8892371096552592826482),(1345,34760565381070958293868591),(1347,74962293133148819010527347),(1350,279794095989347741577211330592),(1354,120410818887794),(1355,1121523315976560841),(1378,136901278662770),(1391,1058470171474780360),(1401,7896026202250874249295),(1404,136352328237113),(1420,16711909490),(1424,12618090910408166268950),(1430,292766964819165209),(1436,517973337956999210),(1448,120410617741466),(1456,136905036890226),(1472,79170139185167),(1473,113259361722383),(1490,1116998272918454304),(1497,968389380820631698),(1499,123158188392481),(1503,16174915772),(1509,113643491624268673533354039),(1512,1823999081979174918),(1518,120410953375858),(1551,96718529974000387191210001),(1586,16174424142),(1587,132506990379184),(1597,134154512908402),(1599,136905573703833),(1602,136349643120727),(1606,16712114290),(1607,16711614578),(1628,108203104088588605979025455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568379 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x9643df81af13f5 0x9436f880f0e12 0x28d41ae87f50b06 0x166000801d0bee) (w 0xd74407800f0749 0x176c2f68435146a 0x3e36f87091672 0xbac1ae81fb0171)) (q (w 0x2e9448181bf001e 0x1fc4403880112c6 0x1c1c35087f50ffe 0x2504012801d00b2) (w 0x7fc014400f8002 0xa6414862503c2 0x1f44039802d0ff9 0x741db89630fea))) (q (q (w 0x1a843f8821f100e 0x2ac01287ff0e0e 0xaa016c583014e 0x2a0c3fb801d08c6) (w 0x1fc43ff802d1002 0x4012800f043e 0xc2c03c89f28003 0x3e13288351132)) (q (w 0x1ffc40187f5037e 0x1c2400082bf003a 0x9433f88e90dbe 0x189a015c7f10b9e) (w 0x251c15182f10162 0x9944f988290022 0x32e42d5801d0fea 0x200c4008903037e)))) (q (q (q (w 0x1d9c47482bf0ffe 0x1c1c49886a10cfe 0x4012802b0fe2 0xb60df88268057) (w 0xb202cc99b0cfd 0x256443d81fb04b2 0x160c01287ff0072 0x1ce3f8802b0002)) (q (w 0xa5c175881d15f1 0xb40fd801d0092 0xe40df87070d42 0xa8c00a894680f3) (w 0x126445682ef04de 0x97c40088f915f2 0x1e400e881d0fea 0xafc0d887ff037e))) (q (q (w 0x1c1c350802b0002 0xae3f8802500e6 0x1ce3db85510169 0xb7c2b980970241) (w 0xb7440b80af0092 0x9401c801d00e6 0xac0ba80010362 0x11c463f80b680f3)) (q (w 0x12416a88171006 0x401c85cf00f2 0xb2015c02b003a 0x9401581fb1476) (w 0x1ffc00e80790fe2 0x200c08b80b68057 0x743ff89d9037e 0xac33f87670072))))) (q (q (q (q (w 0x9400087f100f2 0x29c08888f88003 0x1a84061800f1006 0x19fc383870911d2) (w 0x743fa85cf0dbe 0x160c01287ff037e 0x9bc24c402b8fe2 0x25340f180828073)) (q (w 0x24c400882430fce 0x7fc38387651972 0x1bd40df80c30072 0x5434c40118d8e) (w 0xc3c45682ef0546 0x93413284b50052 0x1bd447d80c30022 0xfd401c82070d8e))) (q (q (w 0x126438387651972 0x2004481801f037e 0x1fc401580250ffe 0xa1c13288f08023) (w 0x23ec36f8709106a 0x37412640298d8e 0x273404f87fc8057 0x1f4412587bb03fe)) (q (w 0x2824132883300a2 0x7c3bf8709004a 0x23ec36f80110b0e 0x200438b87330d8e) (w 0xb8c032401f9006 0x93401587fb0073 0x22641328a9700aa 0x743fc87f500e2)))) (q (q (q (w 0x200c00f87f701ea 0x1b7c38485850022 0x7e01286c711f6 0x16f41948a870365) (w 0x6d4120859d0bb2 0x17b401288010b0a 0xca2015c25918ce 0x251c00a845105b2)) (q (w 0xac12782eb0546 0x23ec0b987dd06d2 0x1c5c39986c70dea 0x24c400870d0f52) (w 0x9400e87f504be 0x5606c835d177e 0x1fe409d8023004d 0x11cc5d28af9002a))) (q (q (w 0x1eec2c2804b137e 0x1c2404988f9183e 0x743fa80250dbe 0xbba00ac01f0022) (w 0x1b1c37a80150056 0xd7457c870d0f52 0x12c4df8473174a 0x23e460f87bb0b0a)) (q (w 0x9436f87090126 0x7c008801d0fea 0x1fd460f87bb18ca 0x7c049801d11f2) (w 0x5601286df0e12 0x12d41518bd10bb1 0x30c17585ed001a 0x9141218c6705de)))))) (q (q (q (q (q (w 0x26fc3fa835d04b2 0x12c00e8af9174a 0x1b1c37a85850022 0x94400870d0f52) (w 0xd243fe401f802a 0x282413287d1139a 0x200c36f87090fea 0x9e00e80251706)) (q (w 0xa2015c01f002a 0x137c00682e701be 0x26c2448a73078e 0x15418283070ff6) (w 0x1fd40388899152e 0xac07a801d0ff2 0x5403a801f1006 0x1b7c38b87090e82))) (q (q (w 0x1fc42c28011004a 0x24c01e88f8801b 0x56006801d0fea 0x89400782e30d91) (w 0xc1c38488fb1262 0x20d438380590616 0x1f9c4a686df0d8e 0x173c2c3802504ca)) (q (w 0x44006801d0fea 0x9a00fc0151006 0x62013c01f002a 0x37401c40198992) (w 0x23ec07a800f0ff2 0x1b1c03883070e12 0x643fd894d0dbe 0x99400f8075004e)))) (q (q (q (w 0x943fa80151006 0x44006801d0b9e 0x1094045400d8fe2 0x36027800c8023) (w 0x23401980450f09 0xb244484015801a 0x343c28bb7009a 0x15d44c986208033)) (q (w 0x1fec244800712d2 0x3410f87071262 0x99400a87350b4a 0x7e01287f51006) (w 0x37c20382850129 0xa04279889b0c6e 0x7c4038af903aa 0x1c5c36f87330f3a))) (q (q (w 0x1fc400a87fb0912 0x1fd4006821f000e 0x1ff43fb80251006 0xa540764015809e) (w 0x1c09180450ff6 0x13c000401f843e 0x1fc1168612804f 0xbd432e85b3059a)) (q (w 0x6043f88af91796 0x1b1c38987f504ca 0x9436f879d0efe 0x3410f880709e6) (w 0x5400c804f0ffa 0x7c01340159006 0x3400cc7850ffa 0x37c590401f802a))))) (q (q (q (q (w 0x2c4098a450ace 0x11404380410ff6 0x4414802d0246 0x1ff40c487850fe2) (w 0x1d243a087f504ca 0x87c01288030e2e 0x112400a87ff001a 0x2b2000c04f003e)) (q (w 0x2e32e863500e6 0x13cc005804f12c5 0x1b7c3ce8283100e 0x45db8785043e) (w 0x3400c87fd001a 0x345db800108ce 0x600e800d011a 0x1ec2ef89df0091))) (q (q (w 0x20419d8673006a 0x323464786331632 0x2174509400b80c2 0x17a437b8780801b) (w 0x1914314806714ee 0x17e40b289610cee 0x5600085f700d2 0x1ff200cc00110e9)) (q (w 0x2174044400d801a 0xc340008005100e 0x200a002c7d10fe2 0x94002802f001a) (w 0xc343fe81670002 0x163e887f50fe2 0x363e8830d077d 0x10fc059825b0149)))) (q (q (q (w 0x3406d8319165a 0x400287ff037e 0xc343fe8167004a 0x163e887f50fe2) (w 0xbba006c00105fd 0x2cc0df80a501b6 0x200c12d800d0ffe 0x262c4a68b2d0dea)) (q (w 0x9400086c70632 0x363f887d1061a 0x7e4328021100d 0x321400f8af30ffd) (w 0x262c4018865100e 0x94000800d0ff2 0x1fc43e8830d0fee 0x13c00287f50eee))) (q (q (w 0x360008864800b 0x7e4c587d90421 0x8600080f500a5 0x13c010856107f5) (w 0x22443cf40218002 0x402780f5056a 0x18ac5d940278042 0xa6000806d009e)) (q (w 0x22444c387c900ad 0xa442b85e70bda 0x24a407a802700b6 0x13c01082f70e1e) (w 0x94000880304ca 0xad2010c0050fea 0x840a184930ac2 0x860008005009e))))))) (q (q (q (q (q (w 0x84000804f0015 0x29b40e681768017 0x1e9404e8adf07b6 0x13c012857f13fe) (w 0x7c3fc40278002 0x6cc1f38144803f 0x1f4008809d0086 0x46000857f004e)) (q (w 0x1fd400580cb003d 0x14008804f004a 0x18c15a400b8042 0x422f86d90c5e) (w 0x1ff405188068023 0x1fe43fa801f8fe2 0x2c008895d08c6 0x12005c005009e))) (q (q (w 0x2ec3fa402181ea 0x9e0008803004a 0x32c012898b0fe9 0xa64018027009e) (w 0x401480210469 0x201a005c00b000a 0x12010c7f10142 0x82002c0290aae)) (q (w 0xc402780050016 0x17fc5b04005803a 0x190c3198ac50102 0x3a005c0050002) (w 0x6fc4748709060e 0x200c36f867f1316 0x643fa87f10ffe 0x3e02785cf004a)))) (q (q (q (w 0x7c3fc80110029 0x3e007800b0fea 0x460df80a51159 0x26fa007c04f001d) (w 0x27343dd82630016 0x943fa800f000a 0x4047400b809e 0x23b432f400f800a)) (q (w 0x17dc3db8676802b 0x22540208a44803f 0x37c1e588fb049a 0x5443e87a301c2) (w 0x13cc0df85a71796 0x1ff43ff8af904ca 0x7c40187f510ea 0x94026800f100e))) (q (q (w 0x2edc04c80010c8e 0x3e005821f0fe2 0x2e0440583e10ffd 0xec00c854b0fee) (w 0x1fc410f8175004a 0x14027800f1356 0x2992005c00b0c8e 0x682007c04d0a8e)) (q (w 0x18b4036801300a6 0x2532009c0011212 0xa0c3dd82630522 0x563fa8025004e) (w 0xdc50b83051519 0x1b400b800901ae 0x17c007803f052e 0x4c484862d0006))))) (q (q (q (q (w 0x1dc3fa8005005e 0x6fc000800b0b02 0x250440180250ffe 0x2d42001c7f1002a) (w 0x45ee805d14b2 0x180c2a186768013 0x2a5463d809101e6 0x260008bdd0012)) (q (w 0x1a8400080110049 0x1ffc06c840e8023 0x8c3fc8009134a 0x9403887070d42) (w 0x2be43f887f50002 0x19141e24009900e 0x11cc53e8bbf0cea 0x1ac45640158002))) (q (q (w 0x543ff81bf0022 0x1a843dd80230ff2 0x1d6412d825f06ba 0x1c40238ba50e0e) (w 0x1ff457c88070012 0x9400187f50fe2 0x1bc4d44003809e 0x14007804d145e)) (q (w 0xc0008647000e 0xb3400d40078016 0x51c40182f50b66 0x1b7c38487f50c8e) (w 0x2be442386f10c6a 0x1ff4279800b004a 0xc10f8007100e 0x243db80ac8013)))) (q (q (w 0x2be432386f10c6a 0x1c40387fd09e6 0xe0278003043e 0x2c62003c00108d1) (w 0x14ec00940018002 0x1c2c0800d0002 0x1fd43dd8263137e 0x2c0028025139a)) (w 0x13c001808d0006 0x3a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h55 h59 h61 h79 h95 h104 h108 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z3976 u15 15) u79 79),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1032,(R u104 (R u98 Z1838 98) 104),Z2789⟩,⟨(R Z322 u15 15),Z1218,(R u104 Z2063 104),(R u63 Z3269 63)⟩,⟨Z571,(R u95 Z1384 95),Z2241,Z3596⟩,⟨Z793,(R u126 Z1541 126),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3827⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4067,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,Z1892,(R (R Z2933 u59 59) u61 61)⟩,⟨(R Z379 u40 40),Z1248,Z2109,Z3333⟩,⟨(R Z617 u108 108),Z1423,(R Z2324 u111 111),Z3641⟩,⟨(R Z824 u79 79),Z1623,(R (R Z2645 u119 119) u123 123),Z3861⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4137,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1130,(R u104 (R u98 Z1942 98) 104),Z2994⟩,⟨(R u65 Z447 65),(R u18 Z1290 18),(R u98 Z2161 98),Z3488⟩,⟨(R Z667 u79 79),Z1452,Z2362,Z3722⟩,⟨Z936,(R u98 Z1736 98),Z2682,Z3902⟩⟩,⟨⟨Z261,Z1189,(R u104 Z2044 104),Z3112⟩,⟨Z532,Z1341,Z2211,Z3542⟩,⟨Z705,Z1502,(R u63 Z2396 63),Z3774⟩,⟨(R u18 Z983 18),Z1782,Z2736,Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4019,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1043,Z1860,(R Z2802 u114 114)⟩,⟨Z333,Z1225,Z2076,(R u63 Z3273 63)⟩,⟨Z585,Z1398,Z2276,Z3614⟩,⟨Z797,Z1547,Z2597,Z3831⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4075,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1088 18),(R Z1899 u97 97),Z2946⟩,⟨Z406,(R Z1260 u17 17),(R Z2116 u97 97),Z3341⟩,⟨Z628,Z1429,Z2329,Z3661⟩,⟨(R u18 Z891 18),(R Z1631 u31 31),Z2653,Z3875⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4158,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1151 u31 31) u55 55),Z1958,(R u126 Z3003 126)⟩,⟨Z455,(R u18 Z1302 18),Z2171,Z3495⟩,⟨Z674,(R (R Z1470 u31 31) u61 61),(R u126 Z2367 126),Z3739⟩,⟨Z950,Z1751,(R Z2696 u114 114),Z3912⟩⟩,⟨⟨Z282,Z1197,(R u104 Z2051 104),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z542,Z1355,(R (R Z2220 u108 108) u123 123),Z3560⟩,⟨Z718,Z1512,(R Z2456 u40 40),Z3791⟩,⟨(R u82 Z998 82),Z1792,(R (R Z2750 u119 119) u125 125),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4038,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1057,Z1872,(R Z2881 u55 55)⟩,⟨(R Z347 u79 79),Z1229,Z2091,Z3319⟩,⟨Z597,Z1403,(R Z2297 u61 61),Z3618⟩,⟨Z816,(R u127 (R u95 Z1592 95) 127),(R (R Z2619 u55 55) u59 59),Z3837⟩⟩,⟨⟨⟨Z176,Z4108,Z176,Z176⟩,(R u82 Z1107 82),Z1905,(R (R Z2961 u123 123) u125 125)⟩,⟨(R u1 Z421 1),Z1271,(R u34 Z2128 34),Z3408⟩,⟨Z650,Z1436,Z2342,Z3684⟩,⟨(R u82 Z910 82),(R u95 Z1637 95),Z2664,Z3883⟩⟩,⟨⟨(R u65 Z231 65),(R u95 Z1160 95),(R Z1984 u55 55),Z3071⟩,⟨Z497,(R u82 Z1319 82),Z2177,Z3505⟩,⟨Z683,(R u95 Z1475 95),(R u126 Z2371 126),Z3758⟩,⟨Z963,Z1766,Z2707,(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨(R Z296 u66 66),Z1210,(R u104 Z2055 104),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z554,(R (R Z1367 u31 31) u59 59),Z2228,Z3577⟩,⟨Z722,Z1532,(R Z2461 u40 40),Z3805⟩,⟨(R u82 Z1008 82),Z1799,Z2757,(R (R Z3964 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4050,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1065,Z1881,(R u104 Z2901 104)⟩,⟨Z353,Z1236,Z2100,Z3325⟩,⟨(R Z613 u108 108),Z1411,Z2307,Z3633⟩,⟨Z820,Z1606,Z2636,Z3849⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4124,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1119 82),(R u34 Z1923 34),Z2969⟩,⟨(R u65 Z437 65),(R Z1282 u81 81),(R u98 Z2148 98),Z3437⟩,⟨Z654,Z1440,Z2357,Z3706⟩,⟨Z924,(R Z1658 u128 128),Z2678,Z3895⟩⟩,⟨⟨(R u65 Z238 65),Z1182,(R u104 Z2040 104),(R Z3092 u59 59)⟩,⟨Z512,(R u82 Z1328 82),Z2192,Z3536⟩,⟨Z695,(R u95 Z1485 95),(R u63 Z2385 63),Z3763⟩,⟨(R u18 Z971 18),Z1777,(R (R Z2724 u55 55) u61 61),Z3936⟩⟩,⟨⟨Z307,Z1214,(R u104 Z2059 104),(R u126 (R Z3228 u125 125) 126)⟩,⟨(R Z561 u79 79),(R u95 Z1372 95),Z2233,Z3589⟩,⟨Z789,(R u126 Z1536 126),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3813⟩,⟨Z1021,(R u104 (R u98 Z1826 98) 104),Z2782,(R (R Z3970 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3977 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1037,(R u98 Z1841 98),(R u126 Z2793 126)⟩,⟨Z329,Z1222,Z2064,(R u63 Z3270 63)⟩,⟨Z572,(R Z1391 u123 123),Z2242,Z3601⟩,⟨Z794,(R u126 Z1542 126),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3828⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4069,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1077 18),Z1893,(R (R Z2934 u59 59) u61 61)⟩,⟨(R u104 Z398 104),Z1251,(R Z2112 u97 97),Z3335⟩,⟨Z618,Z1424,(R (R Z2325 u111 111) u125 125),Z3642⟩,⟨(R Z827 u79 79),(R Z1628 u31 31),(R (R Z2646 u119 119) u123 123),Z3864⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4139,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1132,(R u104 (R u98 Z1943 98) 104),Z2995⟩,⟨(R u65 Z449 65),(R u18 Z1293 18),(R u98 Z2163 98),Z3489⟩,⟨(R Z668 u79 79),Z1455,(R u126 Z2363 126),Z3726⟩,⟨Z937,(R u98 Z1739 98),Z2690,Z3903⟩⟩,⟨⟨Z275,Z1190,(R u104 Z2045 104),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨(R Z533 u15 15),Z1343,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3543⟩,⟨Z715,Z1503,(R u63 Z2399 63),Z3784⟩,⟨(R u18 Z985 18),Z1789,Z2745,Z3951⟩⟩⟩,⟨⟨⟨⟨Z88,Z4030,Z88,Z88⟩,(R Z1046 u17 17),Z1866,Z2870⟩,⟨Z336,Z1226,Z2080,(R u63 Z3274 63)⟩,⟨Z588,Z1399,Z2281,Z3615⟩,⟨(R Z798 u15 15),(R u127 (R u95 Z1583 95) 127),Z2604,Z3832⟩⟩,⟨⟨⟨Z146,Z4077,Z146,Z146⟩,(R u18 Z1089 18),(R Z1900 u97 97),Z2958⟩,⟨(R u1 Z415 1),Z1265,Z2117,Z3384⟩,⟨Z637,Z1430,Z2330,Z3670⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u95 Z1633 95),Z2654,Z3880⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4163,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1153 u31 31) u55 55),(R (R Z1979 u40 40) u55 55),(R u126 Z3004 126)⟩,⟨(R Z483 u2 2),(R u18 Z1303 18),Z2172,Z3496⟩,⟨Z675,(R (R Z1471 u31 31) u61 61),Z2368,Z3741⟩,⟨Z952,Z1763,(R Z2697 u114 114),Z3913⟩⟩,⟨⟨Z287,Z1198,(R u104 Z2052 104),(R u126 Z3220 126)⟩,⟨Z546,(R (R Z1363 u31 31) u59 59),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3572⟩,⟨Z719,(R Z1525 u62 62),Z2458,Z3799⟩,⟨(R u82 Z999 82),(R Z1794 u97 97),(R (R Z2752 u119 119) u125 125),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4045,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1058,(R Z1875 u33 33),(R (R Z2883 u40 40) u55 55)⟩,⟨(R Z348 u79 79),Z1231,Z2093,Z3321⟩,⟨Z599,Z1404,(R Z2299 u61 61),Z3619⟩,⟨Z817,(R u127 (R u95 Z1594 95) 127),(R (R Z2620 u55 55) u59 59),Z3840⟩⟩,⟨⟨⟨Z184,Z4110,Z184,Z184⟩,(R u82 Z1109 82),(R u34 Z1910 34),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u1 Z423 1),Z1274,(R u34 Z2131 34),Z3417⟩,⟨Z651,Z1437,Z2344,Z3686⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u95 Z1638 95),Z2665,Z3884⟩⟩,⟨⟨(R u65 Z232 65),Z1161,(R u104 Z1985 104),Z3086⟩,⟨Z498,(R u82 Z1322 82),Z2179,Z3517⟩,⟨Z687,(R u95 Z1476 95),(R u126 Z2374 126),Z3760⟩,⟨(R Z964 u81 81),(R Z1768 u33 33),Z2710,Z3923⟩⟩,⟨⟨(R Z298 u66 66),Z1211,(R u104 Z2056 104),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z558,(R u95 Z1368 95),Z2229,Z3578⟩,⟨Z723,(R u126 Z1533 126),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3806⟩,⟨(R u82 Z1009 82),(R u34 Z1801 34),(R (R Z2778 u50 50) u62 62),(R (R Z3965 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4055,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1069,Z1882,(R (R Z2907 u119 119) u128 128)⟩,⟨Z361,Z1239,Z2102,Z3327⟩,⟨(R Z614 u108 108),Z1412,Z2309,Z3635⟩,⟨Z821,Z1617,(R (R Z2641 u119 119) u123 123),Z3854⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4127,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1120 82),(R u104 (R u98 Z1932 98) 104),(R (R Z2990 u50 50) u62 62)⟩,⟨(R u65 Z441 65),(R Z1285 u81 81),(R u98 Z2151 98),Z3445⟩,⟨Z663,Z1441,(R u126 Z2358 126),Z3716⟩,⟨Z926,(R u34 Z1719 34),Z2679,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z239 65),Z1184,(R u104 Z2041 104),(R Z3093 u59 59)⟩,⟨Z515,(R u82 Z1329 82),(R Z2193 u59 59),Z3538⟩,⟨Z700,(R Z1498 u125 125),(R u63 Z2388 63),Z3764⟩,⟨(R u18 Z972 18),Z1778,(R (R Z2726 u55 55) u61 61),Z3938⟩⟩,⟨⟨Z310,Z1215,(R u104 Z2060 104),(R (R u126 Z3229 126) u128 128)⟩,⟨(R Z563 u79 79),(R u95 Z1373 95),Z2235,Z3591⟩,⟨Z790,Z1538,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3817⟩,⟨Z1023,(R u98 Z1828 98),Z2783,(R (R Z3971 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3978 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,Z1852,(R u126 Z2794 126)⟩,⟨Z330,Z1223,Z2067,(R u63 Z3271 63)⟩,⟨Z575,Z1394,Z2247,Z3602⟩,⟨Z795,(R u126 Z1545 126),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3829⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4070,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1081 18),Z1894,(R (R Z2935 u59 59) u61 61)⟩,⟨(R u104 Z399 104),Z1254,(R Z2114 u97 97),Z3337⟩,⟨Z624,Z1427,(R (R Z2326 u111 111) u125 125),Z3644⟩,⟨(R Z828 u79 79),(R Z1629 u31 31),Z2647,Z3866⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4153,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1135,(R u104 (R u98 Z1944 98) 104),(R u126 Z2997 126)⟩,⟨(R u65 Z450 65),(R u18 Z1297 18),(R Z2166 u108 108),Z3491⟩,⟨(R Z670 u79 79),Z1464,Z2364,Z3733⟩,⟨(R Z940 u17 17),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2691,Z3908⟩⟩,⟨⟨Z276,Z1191,(R u104 Z2046 104),(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z534 u15 15),Z1344,(R (R Z2218 u108 108) u111 111),Z3553⟩,⟨Z716,Z1506,Z2435,Z3787⟩,⟨(R u18 Z986 18),Z1790,(R (R Z2747 u119 119) u125 125),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4034,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1048 u17 17),Z1867,Z2872⟩,⟨Z342,Z1227,Z2083,Z3317⟩,⟨Z593,Z1400,Z2283,Z3616⟩,⟨Z814,(R u127 (R u95 Z1586 95) 127),(R (R Z2615 u55 55) u59 59),Z3833⟩⟩,⟨⟨⟨Z172,Z4104,Z172,Z172⟩,(R u18 Z1094 18),(R Z1901 u97 97),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u1 Z417 1),Z1267,(R u34 Z2119 34),Z3385⟩,⟨Z638,Z1432,Z2331,Z3680⟩,⟨(R u82 Z906 82),(R u95 Z1634 95),Z2655,Z3881⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1154 u31 31) u55 55),(R (R Z1982 u40 40) u55 55),(R u126 Z3010 126)⟩,⟨Z486,(R u18 Z1306 18),Z2174,Z3498⟩,⟨Z678,(R (R Z1473 u31 31) u61 61),(R u126 Z2369 126),Z3745⟩,⟨Z953,Z1764,(R Z2699 u114 114),Z3914⟩⟩,⟨⟨Z288,Z1200,(R u104 Z2053 104),(R u126 Z3222 126)⟩,⟨Z547,(R (R Z1364 u31 31) u59 59),(R (R Z2222 u111 111) u123 123),Z3574⟩,⟨Z720,(R Z1526 u62 62),(R Z2459 u40 40),Z3800⟩,⟨(R u82 Z1000 82),(R Z1795 u97 97),Z2753,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4046,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1059,(R Z1877 u33 33),(R (R Z2884 u40 40) u55 55)⟩,⟨(R Z350 u79 79),Z1234,Z2094,Z3323⟩,⟨Z605,Z1406,(R Z2300 u61 61),Z3620⟩,⟨Z818,(R u127 (R u95 Z1597 95) 127),Z2623,Z3841⟩⟩,⟨⟨⟨Z185,Z4112,Z185,Z185⟩,(R u82 Z1113 82),(R u34 Z1911 34),Z2965⟩,⟨Z429,Z1277,(R u34 Z2132 34),Z3422⟩,⟨Z652,Z1438,(R Z2354 u62 62),Z3688⟩,⟨Z917,(R u95 Z1640 95),(R Z2671 u50 50),Z3885⟩⟩,⟨⟨(R u65 Z233 65),(R u95 Z1169 95),(R (R Z2010 u111 111) u119 119),Z3087⟩,⟨(R Z509 u66 66),(R u82 Z1323 82),Z2183,Z3521⟩,⟨Z690,Z1479,(R u126 Z2375 126),Z3761⟩,⟨(R Z966 u81 81),(R Z1769 u33 33),(R (R Z2721 u55 55) u61 61),Z3925⟩⟩,⟨⟨Z300,Z1212,(R u104 Z2057 104),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨(R Z559 u79 79),Z1369,Z2230,Z3579⟩,⟨Z777,Z1534,Z2488,Z3808⟩,⟨(R u82 Z1011 82),(R u34 Z1802 34),(R (R Z2779 u50 50) u62 62),(R (R Z3966 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4059,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1070 u81 81),Z1886,Z2912⟩,⟨(R Z377 u40 40),Z1245,Z2103,Z3328⟩,⟨(R Z615 u108 108),Z1413,Z2320,Z3637⟩,⟨Z822,Z1618,(R (R Z2642 u119 119) u123 123),Z3858⟩⟩,⟨⟨⟨Z194,Z4131,Z194,Z194⟩,Z1126,(R u98 Z1936 98),(R (R Z2991 u50 50) u62 62)⟩,⟨(R u65 Z443 65),(R Z1286 u81 81),(R u98 Z2152 98),Z3458⟩,⟨Z664,Z1442,Z2359,Z3719⟩,⟨Z934,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2680,Z3900⟩⟩,⟨⟨Z244,Z1186,(R u104 Z2042 104),(R Z3094 u59 59)⟩,⟨Z522,(R u82 Z1332 82),(R Z2195 u59 59),Z3539⟩,⟨Z703,Z1500,(R u63 Z2390 63),Z3765⟩,⟨(R u18 Z974 18),Z1780,Z2732,(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨Z316,Z1216,(R u104 Z2061 104),(R u63 Z3235 63)⟩,⟨(R Z564 u79 79),Z1375,Z2236,Z3593⟩,⟨Z791,(R u126 Z1539 126),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3823⟩,⟨Z1025,(R u98 Z1829 98),(R u126 Z2787 126),(R (R Z3972 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3979 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1039,Z1854,(R u126 Z2799 126)⟩,⟨Z332,Z1224,Z2074,(R u63 Z3272 63)⟩,⟨Z581,Z1395,Z2249,Z3613⟩,⟨Z796,(R u126 Z1546 126),Z2594,Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4073,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1087 18),Z1898,(R (R Z2938 u59 59) u61 61)⟩,⟨Z400,(R Z1259 u17 17),(R Z2115 u97 97),Z3339⟩,⟨Z626,Z1428,(R (R Z2328 u111 111) u125 125),Z3651⟩,⟨(R u18 Z890 18),(R Z1630 u31 31),Z2652,Z3868⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4154,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1141,(R u98 Z1948 98),(R u126 Z2998 126)⟩,⟨(R u65 Z452 65),(R u18 Z1299 18),Z2170,Z3493⟩,⟨Z671,(R (R Z1469 u31 31) u61 61),(R u126 Z2365 126),Z3735⟩,⟨(R Z941 u17 17),Z1746,Z2693,Z3909⟩⟩,⟨⟨Z281,Z1192,(R u104 Z2047 104),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z541,Z1349,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3559⟩,⟨Z717,Z1508,Z2448,Z3789⟩,⟨(R u82 Z997 82),Z1791,(R (R Z2748 u119 119) u125 125),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4035,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1053,Z1868,(R (R Z2880 u40 40) u55 55)⟩,⟨Z345,Z1228,(R Z2089 u33 33),Z3318⟩,⟨Z594,Z1401,Z2285,Z3617⟩,⟨Z815,(R u127 (R u95 Z1588 95) 127),(R (R Z2616 u55 55) u59 59),Z3835⟩⟩,⟨⟨⟨Z175,Z4105,Z175,Z175⟩,(R u82 Z1103 82),(R Z1903 u97 97),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u1 Z420 1),Z1268,(R u34 Z2125 34),Z3397⟩,⟨(R Z640 u15 15),Z1433,Z2333,Z3682⟩,⟨(R u82 Z907 82),(R u95 Z1635 95),Z2656,Z3882⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1155 u31 31) u55 55),(R (R Z1983 u40 40) u55 55),(R Z3015 u114 114)⟩,⟨Z489,(R u82 Z1316 82),Z2175,Z3500⟩,⟨Z681,(R u95 Z1474 95),Z2370,Z3756⟩,⟨Z962,Z1765,Z2700,Z3916⟩⟩,⟨⟨Z293,Z1202,(R u104 Z2054 104),(R u126 Z3223 126)⟩,⟨Z548,(R (R Z1366 u31 31) u59 59),Z2224,Z3575⟩,⟨Z721,(R u126 Z1530 126),(R Z2460 u40 40),Z3803⟩,⟨(R u82 Z1007 82),(R Z1796 u97 97),Z2756,(R (R Z3963 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4048,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1063,Z1880,(R u104 Z2897 104)⟩,⟨(R Z351 u79 79),Z1235,Z2096,Z3324⟩,⟨Z612,Z1407,(R Z2302 u61 61),Z3632⟩,⟨Z819,(R u95 (R Z1600 u79 79) 95),Z2624,Z3847⟩⟩,⟨⟨⟨Z187,Z4114,Z187,Z187⟩,(R u82 Z1115 82),(R u34 Z1922 34),Z2968⟩,⟨(R u65 Z434 65),Z1280,(R u34 Z2134 34),Z3427⟩,⟨Z653,Z1439,Z2356,Z3697⟩,⟨Z922,Z1649,(R Z2673 u50 50),Z3886⟩⟩,⟨⟨(R u65 Z237 65),(R Z1178 u119 119),(R u104 Z2039 104),Z3091⟩,⟨(R Z510 u66 66),(R u82 Z1325 82),(R Z2191 u59 59),Z3524⟩,⟨Z694,(R u95 Z1484 95),Z2377,Z3762⟩,⟨(R Z967 u81 81),(R Z1770 u33 33),(R (R Z2722 u55 55) u61 61),Z3931⟩⟩,⟨⟨Z306,Z1213,(R u104 Z2058 104),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨(R Z560 u79 79),Z1370,Z2231,Z3582⟩,⟨Z788,(R u126 Z1535 126),Z2499,Z3810⟩,⟨(R u82 Z1012 82),(R u34 Z1813 34),(R u126 Z2781 126),(R (R Z3969 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4061,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1072 u81 81),Z1887,Z2932⟩,⟨(R Z378 u40 40),Z1247,Z2106,Z3331⟩,⟨(R Z616 u108 108),Z1418,(R (R Z2323 u111 111) u125 125),Z3639⟩,⟨Z823,Z1620,(R Z2644 u123 123),Z3860⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4136,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1129,(R u98 Z1937 98),(R u126 Z2992 126)⟩,⟨(R u65 Z446 65),Z1288,(R u98 Z2160 98),Z3473⟩,⟨(R Z665 u79 79),Z1447,(R u126 Z2361 126),Z3721⟩,⟨Z935,(R u98 Z1735 98),Z2681,Z3901⟩⟩,⟨⟨Z249,Z1187,(R u104 Z2043 104),(R Z3096 u59 59)⟩,⟨Z528,(R u82 Z1334 82),(R Z2196 u59 59),Z3540⟩,⟨Z704,Z1501,(R u63 Z2394 63),Z3773⟩,⟨(R u18 Z981 18),Z1781,Z2733,Z3946⟩⟩,⟨⟨Z319,Z1217,(R u104 Z2062 104),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z565,(R u95 Z1379 95),Z2240,Z3595⟩,⟨Z792,Z1540,Z2525,Z3826⟩,⟨Z1027,(R u104 (R u98 Z1837 98) 104),(R u126 Z2788 126),(R (R Z3975 u15 15) u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
