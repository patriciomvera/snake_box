import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2567254 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3383707) (lf 141838208024582) (lf 141838208024582)) (lf 26941189365777) (lf 8855446076609772716176) (lf 64329148555347)) (node (node (lf 13892706439) (lf 113262180548666) (lf 13892706439) (lf 13892706439)) (lf 66524816023593) (lf 123709622509781) (lf 136905775325369)) (node (lf 10404224881745549475850) (lf 1581121) (lf 1827031) (lf 3162391)) (node (lf 89464347826477860678582280) (lf 129206509478091) (lf 136905372803241) (lf 3391835))) (node (node (node (lf 11208351879) (lf 131951059927056) (lf 11208351879) (lf 11208351879)) (lf 132503030849705) (lf 5973385237) (lf 2007157)) (node (node (lf 3422740499) (lf 117661569302606) (lf 3422740499) (lf 3422740499)) (lf 33539064487963) (lf 9150593986187843240136) (lf 139104664527069)) (node (lf 12684861595) (lf 14228750536) (lf 1013431976714764496) (lf 3391789)) (node (lf 102816082665643) (lf 14832771277) (lf 129207851638955) (lf 3408231))) (node (node (node (lf 5033287691) (lf 1277980) (lf 5033287691) (lf 5033287691)) (lf 63225878454323) (lf 65426915254343) (lf 1135043461982863540)) (node (node (lf 29139004497941) (lf 133055940280416) (lf 29139004497941) (lf 29139004497941)) (lf 1548349) (lf 6510321741) (lf 2023647)) (node (lf 1581209) (lf 127007486173319) (lf 13208400238163494748198) (lf 3408193)) (node (lf 4094009387) (lf 999913480378695822) (lf 13429788193594314162220) (lf 3285391))) (node (node (node (lf 918828892453707914) (lf 123156980039726) (lf 918828892453707914) (lf 918828892453707914)) (lf 7852236853) (lf 9076798002144061571222) (lf 1117028513516142806)) (node (lf 13745439023113) (lf 139100906021045) (lf 139103053652125) (lf 3260675)) (node (lf 56628003266567) (lf 14564270279) (lf 62129454243913) (lf 3457357)) (node (lf 11142112670088899674150) (lf 62128917192721) (lf 62129722499121) (lf 3342709)))) (node (node (node (node (lf 9799024774) (lf 3506559) (lf 9799024774) (lf 9799024774)) (lf 62125695688721) (lf 7718232147) (lf 13651122103080490647602)) (node (node (lf 44531361898505) (lf 133053390143546) (lf 44531361898505) (lf 44531361898505)) (lf 136902151184565) (lf 136904298930391) (lf 136904835801273)) (node (lf 102814874558611) (lf 11806492703664705601584) (lf 106390194929471084095537232) (lf 3375389)) (node (lf 12416589993) (lf 128656552321162) (lf 1080992019110232232) (lf 3539291))) (node (node (node (lf 13356032135) (lf 85772107743256) (lf 13356032135) (lf 13356032135)) (lf 106114751766673) (lf 14832804051) (lf 68727329415253)) (node (node (lf 10134659219) (lf 133054732320846) (lf 10134659219) (lf 10134659219)) (lf 11584834534455803985946) (lf 9150593986187843141784) (lf 139104597410012)) (node (lf 1269903) (lf 56630687899719) (lf 194621209395299) (lf 3506479)) (node (lf 129205167038635) (lf 1695823) (lf 129758144315562) (lf 3178857))) (node (node (node (lf 13624270987) (lf 117658213859356) (lf 13624270987) (lf 13624270987)) (lf 102816485367955) (lf 103367511432038939215151126) (lf 8121147507)) (node (node (lf 954862087519273109) (lf 131956831289446) (lf 954862087519273109) (lf 954862087519273109)) (lf 68723839311931) (lf 6241820701) (lf 8658067553)) (node (lf 1843393) (lf 1035941177416278150) (lf 135805324288167) (lf 3522881)) (node (lf 7315365933) (lf 44535523155985) (lf 139104127639757) (lf 3457393))) (node (node (node (lf 43433863553039) (lf 1523770) (lf 43433863553039) (lf 43433863553039)) (lf 16443154611) (lf 53332287348821) (lf 66528440295481)) (node (lf 10330573028832560988168) (lf 139101174472885) (lf 1135028616360984732) (lf 3350935)) (node (lf 127005338443943) (lf 15638077641) (lf 57731273269289) (lf 3457359)) (node (lf 97318524510375) (lf 123709085573321) (lf 13577380161132188794928) (lf 3424633)))) (node (node (node (node (lf 2617368583) (lf 95667175669776) (lf 2617368583) (lf 2617368583)) (lf 35737416572945) (lf 133604958691475) (lf 135806129692851)) (node (node (lf 10035389090457605750792) (lf 117660629778496) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 136901614182553) (lf 136903762043033) (lf 1121531562716496056)) (node (lf 1286173) (lf 12953559217) (lf 12987084341976450662480) (lf 3195173)) (node (lf 15637881001) (lf 6241787981) (lf 59930564976683) (lf 3440993))) (node (node (node (lf 40133852274697) (lf 117657945423896) (lf 40133852274697) (lf 40133852274697)) (lf 132504104607913) (lf 14564368533) (lf 13724936103172250435636)) (node (node (lf 12013723795) (lf 126458199326806) (lf 12013723795) (lf 12013723795)) (lf 103916399583387) (lf 5570650139) (lf 1139544861982818492)) (node (lf 1826959) (lf 56630687883271) (lf 16242262243) (lf 3359035)) (node (lf 129205167022219) (lf 12322848423588720590862) (lf 68727060930667) (lf 3359083))) (node (node (node (lf 7453250302387237781643) (lf 131951865233436) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 133052988022930) (lf 135804250415303) (lf 7986896983)) (node (node (lf 1252013892092182534) (lf 131957099724906) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 35738221912093) (lf 68725987057749) (lf 8658034753)) (node (lf 1008911880117485712) (lf 7047028807) (lf 135805189808295) (lf 3293509)) (node (lf 12684992683) (lf 53331750412305) (lf 139104396091565) (lf 3391859))) (node (node (node (lf 9731956871) (lf 1835104) (lf 9731956871) (lf 9731956871)) (lf 12685058197) (lf 48934106505241) (lf 113643749955258445950943320)) (node (lf 7969822186296669536392) (lf 139100905906333) (lf 6510338127) (lf 3547567)) (node (lf 126455112851590) (lf 1663051) (lf 13282196222757367775272) (lf 3424597)) (node (lf 792729753094504590) (lf 123709085573265) (lf 132507057660081) (lf 3219847)))) (node (node (node (node (lf 9597689991) (lf 113259361976336) (lf 9597689991) (lf 9597689991)) (lf 97318524526737) (lf 133055135768722) (lf 1108019665061036210)) (node (node (lf 14027202705) (lf 131954281152576) (lf 14027202705) (lf 14027202705)) (lf 1116994424494424216) (lf 136904298930377) (lf 14020102025498824900700)) (node (lf 10478164980977407000588) (lf 178126521466952) (lf 123710025179345) (lf 3162407)) (node (lf 58827026571307) (lf 100344827939109294114947084) (lf 1630361895557480490) (lf 3539297))) (node (node (node (lf 900812294652502150) (lf 131951596797976) (lf 900812294652502150) (lf 900812294652502150)) (lf 8855301943827497320592) (lf 9003002018649834406036) (lf 139104664576181)) (node (node (lf 14161436819) (lf 138552827412566) (lf 14161436819) (lf 14161436819)) (lf 103366643826842) (lf 1558296054108602394) (lf 974943)) (node (lf 1286289) (lf 113812943986823) (lf 57731273252903) (lf 3277117)) (node (lf 1053944578930204810) (lf 114912858267791) (lf 68727060930605) (lf 3506539))) (node (node (node (lf 9887797121271134789642) (lf 1425454) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7852171315) (lf 135804116164759) (lf 16712130775)) (node (node (lf 14429642899) (lf 136355548954736) (lf 14429642899) (lf 14429642899)) (lf 106115557187757) (lf 68725987057693) (lf 3162371)) (node (lf 1482925) (lf 5973286921) (lf 1108013067185733798) (lf 3342663)) (node (lf 15906349229) (lf 62127843418129) (lf 1135037413930401964) (lf 3539315))) (node (node (node (lf 11745222795) (lf 1982578) (lf 11745222795) (lf 11745222795)) (lf 35737953542169) (lf 66526426865689) (lf 136905775554793)) (node (lf 1946378251) (lf 4362592315) (lf 15101321431) (lf 3375377)) (node (lf 7046766631) (lf 7181295691) (lf 132506789404841) (lf 3473751)) (node (lf 96768768655502) (lf 132506252353737) (lf 132506990543024) (lf 3441021))))) (node (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (lf 35737416622121) (lf 1728595) (lf 64329148424243)) (node (node (lf 113811198697607) (lf 123157785346106) (lf 113811198697607) (lf 113811198697607)) (lf 66524816023577) (lf 136903762043093) (lf 136905641238745)) (node (lf 10537361555) (lf 35738222010417) (lf 1827023) (lf 3326231)) (node (lf 11879653543) (lf 113813212455051) (lf 132506789159081) (lf 3440987))) (node (node (node (lf 13355835527) (lf 133050571571216) (lf 13355835527) (lf 13355835527)) (lf 106114751783057) (lf 7852499029) (lf 68727597867123)) (node (node (lf 3422773267) (lf 123159127523406) (lf 3422773267) (lf 3422773267)) (lf 33539064422427) (lf 8265118743802991411352) (lf 139104664527037)) (node (lf 14832345243) (lf 1630279) (lf 1859683) (lf 3359023)) (node (lf 96218878664843) (lf 15906513101) (lf 129758144512202) (lf 3424615))) (node (node (node (lf 5033385995) (lf 102265050841116) (lf 5033385995) (lf 5033385995)) (lf 63225878437907) (lf 65426781003847) (lf 1117027414004367540)) (node (node (lf 46731190542357) (lf 136354475212896) (lf 46731190542357) (lf 46731190542357)) (lf 35738222026805) (lf 8389402717) (lf 2015454)) (node (lf 1843353) (lf 127008023044231) (lf 135805324288227) (lf 3440961)) (node (lf 3020251149) (lf 999912930287337614) (lf 139104396091627) (lf 3375473))) (node (node (node (lf 1171471) (lf 126455514972206) (lf 1171471) (lf 1171471)) (lf 12416622771) (lf 9076798002144061472918) (lf 2039929)) (node (lf 31337759301653) (lf 103916399599773) (lf 1008927826794610844) (lf 3285391)) (node (lf 1324083581899038726) (lf 15638012103) (lf 62129454243881) (lf 3359055)) (node (lf 11142049619144025096206) (lf 123709085573325) (lf 62129454063665) (lf 3252619)))) (node (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (lf 35737416605713) (lf 5839151123) (lf 13651122103080490516530)) (node (node (lf 10035244958226898321416) (lf 136351925076026) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 136901614280857) (lf 123709622509721) (lf 1121531563521933528)) (node (lf 12550627475) (lf 11806492703664705568816) (lf 12986944728738600517712) (lf 3490077)) (node (lf 11879653513) (lf 128656686538890) (lf 1117020816129196200) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 1245208) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132504104607917) (lf 16443416787) (lf 68727597867061)) (node (node (lf 10403094675) (lf 136353267253326) (lf 10403094675) (lf 10403094675)) (lf 11584825526706189451290) (lf 9150593986187708924056) (lf 139104597409980)) (node (lf 1826971) (lf 56630687948871) (lf 133606435250403) (lf 3522863)) (node (lf 102816082649227) (lf 44535523139599) (lf 1062978719843958954) (lf 3211625))) (node (node (node (lf 11476885643) (lf 123155772080156) (lf 11476885643) (lf 11476885643)) (lf 133603213615283) (lf 103367511432038939215052822) (lf 8121147495)) (node (node (lf 1237015) (lf 133056342933606) (lf 1237015) (lf 1237015)) (lf 68723570860061) (lf 8389369933) (lf 8658067521)) (node (lf 10537345169) (lf 1035945575462789254) (lf 128108608413863) (lf 3547567)) (node (lf 7315234829) (lf 53331750412361) (lf 139104127639725) (lf 3482023))) (node (node (node (lf 9731956875) (lf 1572928) (lf 9731956875) (lf 9731956875)) (lf 12685090997) (lf 53332287348809) (lf 66528440164409)) (node (lf 12416393367) (lf 139101174472877) (lf 1826911) (lf 3449251)) (node (lf 127005338427527) (lf 14027399305) (lf 66528037642313) (lf 3490127)) (node (lf 97318524510351) (lf 132505178595529) (lf 13577380161131920359472) (lf 3449251)))) (node (node (node (node (lf 4764852231) (lf 1179664) (lf 4764852231) (lf 4764852231)) (lf 62126769446953) (lf 133605092909203) (lf 134706483716275)) (node (node (lf 10035389090457605734408) (lf 123158187999296) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 864792845361676440) (lf 136904298930389) (lf 1121530463204868280)) (node (lf 51129237069845) (lf 12953526449) (lf 12987084341976316444752) (lf 3260709)) (node (lf 15637749897) (lf 7315529805) (lf 1630362445917470794) (lf 3473761))) (node (node (node (lf 9740205152083657170950) (lf 123155503644696) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 132503030800529) (lf 16443482325) (lf 139104933028083)) (node (node (lf 14161207443) (lf 131955757547606) (lf 14161207443) (lf 14161207443)) (lf 102816351084699) (lf 1558297154291384394) (lf 1056887)) (node (lf 14966546575) (lf 12027736546106405347334) (lf 1892455) (lf 3391803)) (node (lf 837765199746654346) (lf 12322848423038629232654) (lf 62129722712109) (lf 3391851))) (node (node (node (lf 15944059559947) (lf 133051376877596) (lf 15944059559947) (lf 15944059559947)) (lf 133053390676114) (lf 119311441649815) (lf 7986798679)) (node (node (lf 10268893331) (lf 133056611369066) (lf 10268893331) (lf 10268893331)) (lf 68723839311901) (lf 53332555767837) (lf 8657969249)) (node (lf 160532187676712) (lf 5973352521) (lf 1108013067185963206) (lf 3342661)) (node (lf 15906218155) (lf 62127843434513) (lf 132507057627309) (lf 3424627))) (node (node (node (lf 96216999387271) (lf 1884262) (lf 96216999387271) (lf 96216999387271)) (lf 16443220149) (lf 66526426882073) (lf 113643749955258445950943288)) (node (lf 1269787) (lf 7084401006900703232156) (lf 778327) (lf 3383707)) (node (lf 126455515504774) (lf 5302231115) (lf 13282196226605859799080) (lf 3359063)) (node (lf 96768768688294) (lf 132505178595473) (lf 132506789224625) (lf 3375485)))) (node (node (node (node (lf 11208302727) (lf 123154966773776) (lf 11208302727) (lf 11208302727)) (lf 132503030849709) (lf 133055269986450) (lf 1108019665060905138)) (node (node (lf 7674638247921714299016) (lf 133053792796736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1116998273120665752) (lf 123709622395033) (lf 14020102025498824900668)) (node (lf 10478164998020038606868) (lf 1679561) (lf 15101305049) (lf 3211559)) (node (lf 58827831877675) (lf 14027432139) (lf 130307900334283) (lf 3309923))) (node (node (node (lf 900812294652559497) (lf 136349643374616) (lf 900812294652559497) (lf 900812294652559497)) (lf 8855301943827497287824) (lf 1761367) (lf 139104933028053)) (node (node (lf 7748434236364146507923) (lf 126458870415456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103366643761306) (lf 1558297153620230170) (lf 974911)) (node (lf 1581213) (lf 127008023060679) (lf 13208400238713586335814) (lf 3277119)) (node (lf 1053944579064422538) (lf 113813078204559) (lf 68726792233005) (lf 3178861))) (node (node (node (lf 95117487743115) (lf 102266258800686) (lf 95117487743115) (lf 95117487743115)) (lf 4094107701) (lf 135804116066455) (lf 16577880295)) (node (node (lf 14429642887) (lf 138554572243056) (lf 14429642887) (lf 14429642887)) (lf 106115557187741) (lf 139103322218709) (lf 3187075)) (node (lf 12081004712) (lf 7047028745) (lf 1108012517094375590) (lf 3424585)) (node (lf 1433647) (lf 62128917192777) (lf 1135039063399170220) (lf 3178869))) (node (node (node (lf 13892706443) (lf 2031736) (lf 13892706443) (lf 13892706443)) (lf 66524816023605) (lf 66526963769417) (lf 136905775554777)) (node (lf 3959660571) (lf 4362592303) (lf 15101321423) (lf 3457297)) (node (lf 3825606697) (lf 5302214667) (lf 136904835915977) (lf 3490135)) (node (lf 96218677297294) (lf 132505178546321) (lf 132506722107568) (lf 3473789))))) (node (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (lf 35737416622097) (lf 5839167571) (lf 65428660052019)) (node (node (lf 13892968591) (lf 126456320278586) (lf 13892968591) (lf 13892968591)) (lf 66524279021593) (lf 119311441764505) (lf 136905641238713)) (node (lf 10537361547) (lf 11806208975238779568176) (lf 1843297) (lf 3522841)) (node (lf 12416524455) (lf 129206509461643) (lf 136904835670185) (lf 3473755))) (node (node (node (lf 11208417415) (lf 136349106503696) (lf 11208417415) (lf 11208417415)) (lf 132504104607919) (lf 102762974726248130400632852) (lf 66528306159701)) (node (node (lf 5570256915) (lf 126457662455886) (lf 5570256915) (lf 5570256915)) (lf 11584834534455804051498) (lf 9150593986187843240088) (lf 139104664395965)) (node (lf 14832607389) (lf 47834058006599) (lf 63229100089443) (lf 3408175)) (node (lf 129204361732267) (lf 15906611405) (lf 129758144512170) (lf 3457383))) (node (node (node (lf 10403045515) (lf 105563585773596) (lf 10403045515) (lf 10403045515)) (lf 1378133375302656018) (lf 47834326425623) (lf 1135041812513849524)) (node (node (lf 810733705035423890) (lf 138553498501216) (lf 810733705035423890) (lf 810733705035423890)) (lf 35738222026797) (lf 6510321693) (lf 8658067577)) (node (lf 1581201) (lf 1035945575865450695) (lf 128108608643239) (lf 3473729)) (node (lf 3288702989) (lf 1712209) (lf 132507057873101) (lf 3408241))) (node (node (node (lf 43431850270731) (lf 128654538260526) (lf 43431850270731) (lf 43431850270731)) (lf 12685058227) (lf 9076798001593970114710) (lf 66528440393833)) (node (lf 31337759301641) (lf 139100906021037) (lf 1135030266232471708) (lf 3293443)) (node (lf 1324114368224616454) (lf 13490512009) (lf 66527500755017) (lf 3408207)) (node (lf 11142112670088899674126) (lf 132505178595533) (lf 13577380161132188991568) (lf 3375481)))) (node (node (node (node (lf 2617319431) (lf 83572547584016) (lf 2617319431) (lf 2617319431)) (lf 62126769446957) (lf 7718199315) (lf 13651122102529593851954)) (node (node (lf 10035389073414974177288) (lf 138550948364346) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 106115288604825) (lf 136903762043081) (lf 1121531563521933496)) (node (lf 12550627467) (lf 11806492703664571351088) (lf 12987084341976450695256) (lf 3522845)) (node (lf 15637815465) (lf 1679437) (lf 1117024664621220008) (lf 3375457))) (node (node (node (lf 13745036271623) (lf 105563317338136) (lf 13745036271623) (lf 13745036271623)) (lf 132503030833297) (lf 14832836821) (lf 13724918087124272185396)) (node (node (lf 12013707411) (lf 138552290541646) (lf 12013707411) (lf 12013707411)) (lf 11584834533905444192282) (lf 6241804363) (lf 139104597278908)) (node (lf 1237135) (lf 47834057990151) (lf 15705358563) (lf 3162419)) (node (lf 129205167055019) (lf 12322848423588720623686) (lf 129207784521898) (lf 3309929))) (node (node (node (lf 13624369291) (lf 126454307012636) (lf 13624369291) (lf 13624369291)) (lf 133603213598867) (lf 103367511432038389123694614) (lf 8121147479)) (node (node (lf 47830433718291) (lf 136354877866086) (lf 47830433718291) (lf 47830433718291)) (lf 35738221977629) (lf 6241755165) (lf 8658034801)) (node (lf 12953297041) (lf 1646665) (lf 135805190037703) (lf 3178821)) (node (lf 90673421238059478307651596) (lf 44535523123217) (lf 130307900154029) (lf 3506545))) (node (node (node (lf 96216999387275) (lf 1687630) (lf 96216999387275) (lf 96216999387275)) (lf 12416622741) (lf 66526963769431) (lf 66528306077753)) (node (lf 14563877015) (lf 139101174472861) (lf 794719) (lf 3482023)) (node (lf 95668787273862) (lf 15638143177) (lf 66528037642281) (lf 3539279)) (node (lf 97318524477583) (lf 114912858284177) (lf 132507057856721) (lf 3506553)))) (node (node (node (node (lf 2617434119) (lf 102264245534736) (lf 2617434119) (lf 2617434119)) (lf 62126769446929) (lf 133055269994707) (lf 135805995344051)) (node (node (lf 11879456911) (lf 126456722931776) (lf 11879456911) (lf 11879456911)) (lf 1116998273120764072) (lf 123709622493337) (lf 2072701)) (node (lf 51129237069837) (lf 106115490054320) (lf 123710025212121) (lf 3309861)) (node (lf 8560118009301034123400) (lf 5436448781) (lf 1630362445917470762) (lf 3490145))) (node (node (node (lf 756688309946753158) (lf 126454038577176) (lf 756688309946753158) (lf 756688309946753158)) (lf 7084346957107568115856) (lf 14832803989) (lf 136905641320661)) (node (node (lf 12013756563) (lf 133055269191766) (lf 12013756563) (lf 12013756563)) (lf 846779546229620890) (lf 1558297154291384346) (lf 1056863)) (node (lf 122056126677134) (lf 118211393167559) (lf 57731273482311) (lf 3506491)) (node (lf 1053944579064430763) (lf 114912858300559) (lf 68726792478797) (lf 3441003))) (node (node (node (lf 24740957921293) (lf 136349911810076) (lf 24740957921293) (lf 24740957921293)) (lf 1482805) (lf 135804250415255) (lf 16712130803)) (node (node (lf 10268893319) (lf 138554169589866) (lf 10268893319) (lf 10268893319)) (lf 95509714816837451367415836) (lf 68725987057741) (lf 8657969217)) (node (lf 1417385) (lf 7047094345) (lf 1108013067185963174) (lf 3162439)) (node (lf 12685025453) (lf 62128917192781) (lf 139104127393965) (lf 3473779))) (node (node (node (lf 11745239183) (lf 1917034) (lf 11745239183) (lf 11745239183)) (lf 9002857885867424759956) (lf 66526963769429) (lf 113643749955258445950812216)) (node (lf 32437539397651) (lf 9298010295745849426076) (lf 778319) (lf 3293449)) (node (lf 1384489) (lf 7181279307) (lf 136905372803303) (lf 3408215)) (node (lf 792729753094504590) (lf 132506252353741) (lf 132506990739664) (lf 3391869)))) (node (node (node (node (lf 13355786375) (lf 126453501706256) (lf 13355786375) (lf 13355786375)) (lf 106114751783081) (lf 1744981) (lf 1099011914909499570)) (node (node (lf 1204243) (lf 136352327729216) (lf 1204243) (lf 1204243)) (lf 1531963) (lf 136904298930329) (lf 14020102025498824769596)) (node (lf 10478164998020038606860) (lf 1745097) (lf 15101305041) (lf 3326247)) (node (lf 58827831894059) (lf 14832738507) (lf 130307900334251) (lf 3342691))) (node (node (node (lf 5033271307) (lf 138548666662936) (lf 5033271307) (lf 5033271307)) (lf 8855301943827363070096) (lf 48934106587207) (lf 139104933028021)) (node (node (lf 1220629) (lf 128657893703776) (lf 1220629) (lf 1220629)) (lf 846779546229620890) (lf 1810525) (lf 778303)) (node (lf 1843357) (lf 127008023109831) (lf 13208400238713586335782) (lf 3350935)) (node (lf 1417261) (lf 999913480378728646) (lf 13429734148749316948012) (lf 3309933))) (node (node (node (lf 112709673787531) (lf 105564793733166) (lf 112709673787531) (lf 112709673787531)) (lf 3825639445) (lf 9076798002144061571270) (lf 16577880279)) (node (node (lf 963853893275631750) (lf 136355683172466) (lf 963853893275631750) (lf 963853893275631750)) (lf 139101174472891) (lf 139103322218701) (lf 3195139)) (node (lf 1368103) (lf 99135754527527676485877768) (lf 1908841) (lf 3162443)) (node (lf 34637904994343) (lf 53331750363153) (lf 1974385) (lf 3277173))) (node (node (node (lf 113811198697611) (lf 2064508) (lf 113811198697611) (lf 113811198697611)) (lf 66524279119897) (lf 53332287234073) (lf 136905775554745)) (node (lf 3959644179) (lf 4228341807) (lf 1843423) (lf 3490065)) (node (lf 7046832169) (lf 7181262859) (lf 136904835915945) (lf 3539287)) (node (lf 1450033) (lf 8855446076609906966728) (lf 1990771) (lf 3539325))))) (node (node (node (node (node (lf 1204363) (lf 3473791) (lf 1204363) (lf 1204363)) (lf 62126769446959) (lf 7718215763) (lf 13651122103080490647634)) (node (node (lf 7600842263877932630150) (lf 131953878499386) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 106115288703129) (lf 123709622509769) (lf 136905641107641)) (node (lf 12550643867) (lf 11806492703664705601592) (lf 53332555800657) (lf 3244315)) (node (lf 15637749927) (lf 113263389532298) (lf 1117024664621465768) (lf 3490139))) (node (node (node (lf 13355901063) (lf 138548129792016) (lf 13355901063) (lf 13355901063)) (lf 132503030849681) (lf 14564368595) (lf 66528306159669)) (node (node (lf 5570453523) (lf 131955220676686) (lf 5570453523) (lf 5570453523)) (lf 11584834534455804051482) (lf 9150562459341049888920) (lf 139104127525053)) (node (lf 1269911) (lf 56630151028807) (lf 194621209362531) (lf 3457327)) (node (lf 102815948431499) (lf 8707854109071898132620) (lf 1062978719843958954) (lf 3506535))) (node (node (node (lf 11476787339) (lf 113260167282716) (lf 11476787339) (lf 11476787339)) (lf 1378164161628233746) (lf 103367511432038939215151174) (lf 2023543)) (node (node (lf 954848893111279762) (lf 128658296356966) (lf 954848893111279762) (lf 954848893111279762)) (lf 35738222026781) (lf 8389369941) (lf 8658067569)) (node (lf 1843345) (lf 963883583378350214) (lf 135805324288199) (lf 3506497)) (node (lf 7315267629) (lf 53331750412365) (lf 132507057873069) (lf 3441009))) (node (node (node (lf 43431850270727) (lf 131953073193006) (lf 43431850270727) (lf 43431850270727)) (lf 12148170901) (lf 1777753) (lf 66528440295513)) (node (lf 10330573028832560988180) (lf 139100906021021) (lf 1135030266232406172) (lf 3326211)) (node (lf 96218610196615) (lf 14564335817) (lf 66527500754985) (lf 3440975)) (node (lf 11142112670088899641358) (lf 114912858316945) (lf 13577380161132188991536) (lf 3408249)))) (node (node (node (node (lf 1543626759) (lf 85771570872336) (lf 1543626759) (lf 1543626759)) (lf 62125695672337) (lf 133605092925651) (lf 135806129692899)) (node (node (lf 10035389090457605750796) (lf 113262583201856) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 136902151184553) (lf 119311441666201) (lf 1121531563521802424)) (node (lf 837755303000948874) (lf 12953559225) (lf 12987084341976450695248) (lf 3178789)) (node (lf 12416524425) (lf 7315497035) (lf 1925227) (lf 3408225))) (node (node (node (lf 22541666230281) (lf 113259898847256) (lf 22541666230281) (lf 22541666230281)) (lf 106114751733905) (lf 16443449557) (lf 13724936101522781667380)) (node (node (lf 10403111059) (lf 123159664394326) (lf 10403111059) (lf 10403111059)) (lf 103916399648939) (lf 6241804315) (lf 139104060407996)) (node (lf 1826967) (lf 56630151012359) (lf 16242229475) (lf 3309875)) (node (lf 129204361715851) (lf 12322848423588720623630) (lf 1941613) (lf 3342697))) (node (node (node (lf 13624500363) (lf 128653330300956) (lf 13624500363) (lf 13624500363)) (lf 102266662445202) (lf 122610110882003) (lf 7986896999)) (node (node (lf 47830433718279) (lf 138553901154406) (lf 47830433718279) (lf 47830433718279)) (lf 68723839311925) (lf 8389369885) (lf 8658034785)) (node (lf 15100747921) (lf 5436416071) (lf 135805190037671) (lf 3195205)) (node (lf 11879686315) (lf 62128917192783) (lf 139104396091597) (lf 3359091))) (node (node (node (lf 113809185431691) (lf 1753174) (lf 113809185431691) (lf 113809185431691)) (lf 16443187381) (lf 53332287348761) (lf 66527500640313)) (node (lf 14564139161) (lf 139100905971869) (lf 6510338135) (lf 3514795)) (node (lf 126455515512999) (lf 8560262142083443769480) (lf 13282160193960348811304) (lf 3391829)) (node (lf 96218744414351) (lf 132506252353743) (lf 132507057856689) (lf 3187075)))) (node (node (node (node (lf 4764917767) (lf 105562780467216) (lf 4764917767) (lf 4764917767)) (lf 106114751783085) (lf 117661972979858) (lf 1108019665061036242)) (node (node (lf 14026940559) (lf 128655746220096) (lf 14026940559) (lf 14026940559)) (lf 1116998273120764056) (lf 136903762026649) (lf 68727329235005)) (node (lf 10478020865789331144716) (lf 630857) (lf 123710025212113) (lf 3326245)) (node (lf 1400875) (lf 7315628109) (lf 1630362445917274154) (lf 3514795))) (node (node (node (lf 900803498022609030) (lf 128653061865496) (lf 900803498022609030) (lf 900803498022609030)) (lf 8855234388183685070992) (lf 16443416725) (lf 136905641320629)) (node (node (lf 14161240211) (lf 136353804124246) (lf 14161240211) (lf 14161240211)) (lf 103366643826858) (lf 1558297154291318810) (lf 1056831)) (node (lf 1286297) (lf 127007486189767) (lf 65427989127207) (lf 3522875)) (node (lf 1053937981860438154) (lf 122609573945543) (lf 68726792478765) (lf 3457387))) (node (node (node (lf 42333143965709) (lf 138548935098396) (lf 42333143965709) (lf 42333143965709)) (lf 3825639475) (lf 118211661586583) (lf 16712130791)) (node (node (lf 14429659287) (lf 133057014022256) (lf 14429659287) (lf 14429659287)) (lf 106115557187765) (lf 53332555702301) (lf 8657838145)) (node (lf 1482921) (lf 7047159881) (lf 1044962122311188646) (lf 3211591)) (node (lf 15906250925) (lf 53331750395921) (lf 1080994218401956012) (lf 3506547))) (node (node (node (lf 13892722831) (lf 1966192) (lf 13892722831) (lf 13892722831)) (lf 1515577) (lf 53332287332377) (lf 113643749955258445145505848)) (node (lf 1946378259) (lf 9298023808193998979228) (lf 6376054863) (lf 3195149)) (node (lf 3825541159) (lf 5167996939) (lf 132506789404873) (lf 3424599)) (node (lf 96768768688270) (lf 132505178579089) (lf 132506990739632) (lf 3416479)))) (node (node (node (node (lf 10134610055) (lf 128652524994576) (lf 10134610055) (lf 10134610055)) (lf 97318524493969) (lf 7852433491) (lf 1108019114164240562)) (node (node (lf 1812127763) (lf 138551351017536) (lf 1812127763) (lf 1812127763)) (lf 33539064487979) (lf 136903761928345) (lf 14020102025498287898684)) (node (lf 10478164998020038557708) (lf 1745101) (lf 15101272273) (lf 3522857)) (node (lf 58827026554891) (lf 15906480331) (lf 130307900137643) (lf 3359079))) (node (node (node (lf 1812062219) (lf 95667980976156) (lf 1812062219) (lf 1812062219)) (lf 1466419) (lf 65426915254355) (lf 136905641074869)) (node (node (lf 15944596496403) (lf 131956428636256) (lf 15944596496403) (lf 15944596496403)) (lf 102816283967642) (lf 6510321749) (lf 1720445434319323198)) (node (lf 1253521) (lf 118211393151111) (lf 13208400238713586106406) (lf 3375425)) (node (lf 3288703019) (lf 999913480378728590) (lf 13429788191944845393964) (lf 3342701))) (node (node (node (lf 774704907479523466) (lf 113261375242286) (lf 774704907479523466) (lf 774704907479523466)) (lf 7852204085) (lf 8191327264458147414166) (lf 16577781975)) (node (node (lf 1253401) (lf 138555109113976) (lf 1253401) (lf 1253401)) (lf 103916399665309) (lf 139103053717661) (lf 3227907)) (node (lf 56628003282983) (lf 14027399367) (lf 66528037642343) (lf 3342667)) (node (lf 34637770711055) (lf 62127843385361) (lf 70926084186217) (lf 3309941))) (node (node (node (lf 11745222791) (lf 105565599039546) (lf 11745222791) (lf 11745222791)) (lf 35737953443865) (lf 66526963769369) (lf 136905775456473)) (node (lf 3959644171) (lf 1432179870104240174) (lf 14967038159) (lf 3522833)) (node (lf 7046897705) (lf 12175328513094859710474) (lf 136905372803273) (lf 3359067)) (node (lf 35737416622125) (lf 8265082710607389065360) (lf 65428794531923) (lf 3359103))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x218640d820910c1 0x2386104821510b9 0x23844088207102d 0xf3c27883ac9023) (w 0x238e1b3832091c3 0x23961e1835f077d 0x14ea473c653116d 0x20043cf48e98c96)) (q (w 0x1cfa475c73f0f3f 0x1bc43a448ed9002 0x21ec23f882a8e93 0x23c63f587e891df) (w 0x1fac3e348f38e86 0x14ac2a947c78fd2 0x123e247832091eb 0x216247bc8010e45))) (q (q (w 0x1fac3c848f985f6 0x144447ec7e911f7 0x19c2480c67511ff 0x22481c55f0c96) (w 0x1ffc35f4905803e 0x20043ff49078de6 0x242e35f878d1213 0x2004398490d8a22)) (q (w 0x23241f0881c8e63 0x1e9637687a4921f 0x1f92488c02102d9 0x240c35f89099212) (w 0x23b439149138c96 0x24560c3858c8e47 0x2248bc01f0781 0xe6c47149198092)))) (q (q (q (w 0x1f0a48ec3c11237 0xc8248fc7ff1002 0x1fb21f3c3e707da 0x1e5c37e47ed8dde) (w 0x24860d681fa8dfb 0xc2a491c8f70f85 0x13144284925840e 0x24a640486be924f)) (q (w 0x2172495c3e10a21 0xbe4434485d85fa 0x192c32688b0925b 0x24bc47388cc925f) (w 0x24be326887a91cf 0x24741e1493190de 0x21ec3258872923b 0x24d60ce81e49267))) (q (q (w 0x216e17d82f910b5 0x20c426281371091 0x1444287846d08fe 0x19be33785ea926f) (w 0x1e343e1830b0a22 0x93400449398e7e 0x1c3c3f7872c9277 0x162a123c153048e)) (q (w 0xc82396c3630a96 0x24f61af834907ca 0x171c0fb80490b51 0x93a49fc1a50436) (w 0x74c355494184c6 0x1cc439f494383a2 0x1b8c3898152928b 0x1c4e2e185f48dc7))))) (q (q (q (q (w 0x56a4a3c5c30b45 0x1fdc3c74287850e 0x197c36149498fea 0x253603c80089297) (w 0x253e42c808510d9 0xc224a6c94d10b1 0x1e5c3ca495185f2 0x143c4aac74712a7)) (q (w 0x1da63e5876892af 0x1ca43b5c7970ed5 0x2566174815a8e53 0x256e3fa87f70e81) (w 0x20043bf495d8612 0x1cd24b0c78d12bf 0x1fdc39947358dde 0x1cd639a87868e67))) (q (q (w 0x258e43f86d71105 0x1fca4b2c6cb1189 0x255c184496792be 0x40c082800892d3) (w 0xc643748752820b 0xfa4190496b8e2e 0x25be19e83bc92db 0xc82402c8050d7d)) (q (w 0xa1a4b8c4dd09b6 0x12142474287851a 0x12163768726851b 0x21ba247c3e30641) (w 0x1fb433a472789e6 0x25ce47986748fdb 0x1dda4bac4ed10e1 0x20043b949778fd6)))) (q (q (q (w 0x1aa24bdc7e512f3 0x25f619086430746 0x1dea395c6f10e55 0x25dc3b347ed8fda) (w 0x21bc236887a92ff 0x1e324c1c8711303 0x1fdc3fa498592f2 0x26260c3815a930f)) (q (w 0x1bbe37787950a1d 0x7da4c5c21702b5 0x1d3418c498d810a 0x54c3748716931f) (w 0xc6412e87530dd3 0x1c5e319868e84bb 0x262a4c8c5eb1131 0x18dc4c4498b843a))) (q (q (w 0x54a4c9c68f0d22 0xb7415c47118e22 0xae402582b6932b 0x4340858008932f) (w 0x23de47b878c9333 0x7ca4cdc9550611 0x1e409a499d835a 0xbec4a7499f821a)) (q (w 0x6b42d449a190d6 0x21428181349347 0x269e1128314934b 0x1862289c9490a25) (w 0x13ec36149a98c66 0x26b6277850e9357 0x1e344d7c8010ec5 0x1e024d9c3b11363)))))) (q (q (q (q (q (w 0x26d63ba87818fee 0xfd429049b7896a 0x18ec2bf89710642 0x26ee34786911373) (w 0x26f6467857511b5 0x26fe32a86330d15 0x270636686d51139 0x270e44986cf1139)) (q (w 0x270c36b86d11185 0x5a42bc85589387 0x21ec3678870938b 0x21ac36b88ae938f) (w 0x21c436b886a9393 0x273636b88709397 0x273e16482c710ad 0x1afc18488ed0ffd))) (q (q (w 0x2132476c2d30fff 0x22224e8c885058e 0x7da444c853058e 0x275603e89d38356) (w 0x162a49ec93d0bf5 0x275e2fc85f706d2 0x2766329864f1169 0x17ea404c7971011)) (q (w 0x10024edc36706da 0xf041e183670736 0x277e37687c893bb 0x278642584cf1189) (w 0x278e0e881d90b51 0x279618e831f0801 0xf023d8c8010f61 0x9ac14b49e78682)))) (q (q (q (w 0xa5a4f4c2b9061e 0xa6214bc29b02ae 0xc2a14dc15502b2 0x2d412849eb840a) (w 0x27be15b89ed8576 0xe224f8c7eb0fa5 0x27d61e189f38736 0x17623e7c8010f9d)) (q (w 0x27de2fd85f70746 0x162c2fd49f98322 0x176418d83a313f7 0xa524fec9f913ae) (w 0x8d24ffc15502b2 0xcfc0154a018312 0x28164ad83069407 0x19da503c33f0785))) (q (q (w 0x1bac3fc4a098fca 0x22375c7e90d3a 0x9ac15c47e981b2 0x261c3f347f984c6) (w 0x21ba3f3c6730d32 0x73c0ad4a0b8cb2 0x283e39f8306941b 0xae415f81d1036d)) (q (w 0x284e3f786d89423 0x28560a980010e1e 0x1f4250bc6250ce9 0x17f43304a198fee) (w 0x1f443fb87a09437 0x233432f88b68fa3 0x195c32c88b0943b 0x197443c48b1943a))))) (q (q (q (q (w 0x1c8c1844a1d90de 0x1b64000472383ca 0xd7c1a546d98db6 0xc00380dc8db7) (w 0xb640e78314943f 0x1f120ddc1bb036e 0x287c09a47c5930e 0xa42a881709443)) (q (w 0x289601383c09447 0x1b6e1e186db077d 0x7ec0fc81cf0371 0x280c1b5803a944f) (w 0xbd418a403b82de 0xdae1f5832082df 0x1a72378c6f10e6d 0x22aa39bc4d90596))) (q (q (w 0x4d2501c8a10cb2 0x1cc43f94a298196 0x12c02685ac9457 0x17e41b483fe945b) (w 0x1242d64a2f8bee 0x157c33b4a31808e 0x28d62e185a49467 0x1aa2376c6ed0e89)) (q (w 0xa40fc4a378c42 0x1abc21984e29473 0x28f610a88be9477 0x1f2251fc1ad03ed) (w 0x28ec35546ed8dda 0x188416086ac8f93 0x29062e186a89477 0x22521ca0b10f5)))) (q (q (q (w 0x19542974a4580fe 0x10bc3214a478cae 0x292e3e587b69493 0x293635782730d51) (w 0x293e0e981d703ed 0x29460e881d503ed 0x7da529ca4f0d5e 0x940b84a558306)) (q (w 0x295e0fb81fb0306 0x1abc35482730c85 0x1ece3fb87b294b3 0x296e2d786210d55) (w 0x94252ec3eb0781 0x17c42eb4a5f84d2 0x354069800894c3 0x1f4c3f587b494c7))) (q (q (w 0x17d23e9c6070b26 0x248c0f24a658aee 0x299e2d785929247 0x1aba534c5af0be9) (w 0x1fbc3ae4a6b8866 0x29b61f785208ebb 0x17a2537c2dd0d59 0xd8c0ca4a7183fa)) (q (w 0x8144104a7386ca 0x76c103886790ce 0x219e408886694eb 0x29de35c86b51465) (w 0x4d253cc5b10d3d 0x32253dc081004a 0x29f605d826d0862 0x29fe243833508c5))))))) (q (q (q (q (q (q (w 0x1e8a540c5b10bd1 0xb2c42247a38fd6 0x2a1621683209507 0xef2543c085077d) (w 0x56411e4a89866a 0x17e40c6858a9517 0x121c1904a8d8bea 0xcfc2324a8f8902)) (q (w 0x2a4e24c83209523 0xaec54ac26504a1 0xc8254cc2bf152f 0x9bc3224a9b8852) (w 0x19d254ec68b0d22 0x55411c4a9f88e6 0x157434842398476 0x6442c4423b84ee))) (q (q (w 0x7ea550c68b0d1e 0x292c2cb4aa3835e 0x1ab40ec85d6954b 0x50c06e4aa78d52) (w 0x2aae1f4848e9553 0x21b2556c0850785 0x1fcc34f4aaf89ea 0x284c3a646f38de6)) (q (w 0xb43a6c3190002 0x6240ad4a138062 0x2ace1fc83209563 0x54a55ac2d90575) (w 0xb04357496b92d6 0x2ae621786a8956f 0x227a539ca730695 0xd1a55dc6c90dae)))) (q (q (q (w 0x266c2864abd86c2 0x139418f84e69337 0x139e3cb87cc89cb 0x2255fc4330c2d) (w 0x1c5a560c0450042 0x64434747178caa 0x242433a4ac38d16 0x192431189098d7e)) (q (w 0x2b1e485850c958b 0x12cc564c7811005 0x1b242618acb8d7e 0xa140744acd89da) (w 0x197c2974acf805e 0xdec3a64ad18cba 0xd7c2ac4ad386e6 0x12242304ad586d2))) (q (q (w 0x2b660ec86a895af 0xc1a56dc1d902b5 0xc1a56ec6cb05a6 0x17624b9c6d112e6) (w 0x1bcc3bf4adf874a 0x102443746f38966 0x8c42fb477f8a02 0x2b8e2d8859295c3)) (q (w 0xe600e83650071 0x15d42fd418f831e 0x112c4c2851095cb 0x102c202874c95cf) (w 0x2bae32b868c95d3 0x125624d84950641 0x19dc0fe855d0bf5 0x2a4a576c2830616))))) (q (q (q (q (w 0xfd45594a938926 0x1edc3e587849567 0x2bbe2cc84b30f6f 0xe8c2d34af186f2) (w 0x169e1b3891b0642 0x246e1348273056d 0x157c23f88ff0ced 0x13fc19e846491ff)) (q (w 0x2bd626184b695e7 0xefa52aca5503f5 0x143257bc04d008a 0x2bee25a8af992c2) (w 0x1e1c30387970fad 0x1b9c39e875e95fb 0x168a3afc00106fe 0x1e5257fc3810b92))) (q (q (w 0x61c0b644e789ce 0xeb2580c5530ab6 0x1432581c5111362 0x14423bbc77711f6) (w 0x20243bd48fb8796 0x200c35f48098d7e 0x2c1e0e981b2960b 0x2b1a584c4d9158d)) (q (w 0x1fdc4014b0b8986 0x1a643fac6bf0fea 0x1d4e3a983189007 0x1a2a4adc95b0d3d) (w 0x1e5c3bd4b0d8bda 0x2c3e55481348ef7 0xab4588c6f11015 0xe140044b138d7e)))) (q (q (q (w 0x11740138460962b 0xefc01183bc962f 0x2c6e16582a69633 0x2c7609a80270785) (w 0x2c5e58b834908b9 0x2c7e1de8b190695 0x2a82590c3cf0bd1 0x25842874b238912)) (q (w 0x1482593c4b5164b 0x2ca619083a50746 0x16b248fc91f0d7d 0x6143484b2b86e2) (w 0x56a596c57d0aaa 0xa41a34b2f84c6 0x2cce2a98b318aaa 0x24562a989150ab5))) (q (q (w 0x1a2a59ac2af049d 0x18cc3544b378aea 0x2cee1b885a89673 0x6342c44b3d832e) (w 0x2d061c08b1e967f 0x16225a1c3211556 0x188434e4589830e 0x112c4c28508968b)) (q (w 0x1d463a88318968f 0x15ca5a4c8fd0ce1 0x15ce29d854102f2 0x2d2e1d789b10a1d) (w 0x2d36205840515a5 0xeb42238565002a 0x1d8c3b988e90a82 0x1e343cb88010f4e)))))) (q (q (q (q (q (w 0x192c2848b470f2a 0x14423b1c32b0d9e 0x1e5c3c347739366 0x1e5658886be8f0f) (w 0x16942d1804f070d 0xa9e3ca82a69003 0x56a3cac4db0d51 0x2b2425a48e984ca)) (q (w 0x25c435449b38d7e 0x2c4619583ac9593 0x29b25a7c58d1665 0x2c40044a6d89f6) (w 0x2d4e19e845c96a3 0x2a1a5aac5750be9 0x13fc4b74a878a06 0x219e180886692df))) (q (q (w 0x2cda556c5031559 0x197c5794b378cae 0x240e366890295e7 0x29fa548c4ff1521) (w 0x140c53d4a7f89f2 0x2a8e03c8aa294f7 0x24aa57ac4ed15e9 0x19544c9492b8da6)) (q (w 0x2d5e28081349327 0x2cb250bc649142d 0xa0c4354b2d8cae 0x24de276893696b3) (w 0x266a573c4ef15cd 0x13c4581499b8dae 0x2c2e2768b0a9607 0x2bea5a3c4ef168d)))) (q (q (q (w 0x1b2c4764afb89da 0x23fe36788fe91db 0x1d8a49cc6d11271 0x1b94000476388da) (w 0x1b9e37380008dcb 0x236ec6dd0001 0x1b8400046df8dbe 0x1b8638781528003)) (q (w 0x6020a9c71502a5 0x1c840e641818e3e 0xbfe39d82fe839b 0xd7218cc74f0631) (w 0x1d841cc435d8eb6 0x1c3e3b784248733 0x1afa212c7710849 0x201c35f47159016))) (q (q (w 0x7363fb81cc8d7f 0xd72387c7f70e1d 0x1fac212435d8fd6 0x1bee3e586fa884b) (w 0x1c2a1ccc7cb0731 0x1d2c37f470b8f2e 0x1c163a587048dff 0x602386c74b0e19)) (q (w 0x1fbc3aa41818e96 0x1c063f787008e3f 0x1bda38cc7ef0e31 0x1fc436e46f78fe2) (w 0x1c463f887108dbb 0x1b7a18cc7f10631 0x1f0400046df8fc6 0x1bd63c586f48003))))) (q (q (q (q (w 0x1d42372c78b0dc9 0x1cf438147218f16 0x1c7639e871c8e07 0x1cb2373c73d0dcd) (w 0xe8c530472d830e 0x1cf636789368e77 0x23fa3a5c6c91615 0x13dc3b1474f8c96)) (q (w 0x1d5619183bc8ea3 0x2c423adc0290011 0x1e043b2476186f2 0x75c0aa89fa8ec7) (w 0x1dc6546876f8bb2 0xc1a3c5c0fb1635 0x159c4b54797858e 0x2dc50847c18aca))) (q (q (w 0x241c39f47cb800e 0x1fae118815a8fc7 0x1faa3f7c97b0891 0x23c433b47eb8456) (w 0x1fde4bf83b28fe3 0x2afa403c5cf1519 0x10ac30f480b8852 0x26d425d48ff8c32)) (q (w 0x25fe0248388926f 0x17624fdc3c1077a 0x29862fa85fb03ae 0x12da55fc1070571) (w 0x133c07d869f12ce 0xc943a649678596 0x256c1844b0b865a 0x2c46059841692b7)))) (q (q (q (w 0x6da58dc0b9082d 0x5f43744b5b808e 0xc2c479867696bb 0x2d7e201861a91e7) (w 0x43a5b0c57d02b5 0x7f44ad4b63800a 0x15d42fa85fb0b5e 0x2d9616e86ae92b7)) (q (w 0x1abc2bc81d50469 0x2d9e2e785f50bf2 0x2da6033832f0761 0x12ca206c40d15a5) (w 0x1d241834b6b8ec6 0x16c41bc86f296db 0x2c8e32c8b228de7 0x14ec25987870f4d))) (q (q (w 0x56a5b7c3790656 0xeca5b8c289051e 0x1d241864b738ed2 0xd2c1e047fd8ffa) (w 0xe245bac0490006 0x12d25bccb1f16ef 0x2dee34e878b0c06 0x168a538c5af14e1)) (q (w 0x257434e4b7d8b5e 0x257631184cf05a6 0x176a5bfc2e70d59 0x1bac33a4b8183a6) (w 0x188c26782d30dd7 0xc945694b838c92 0x1b9c3d74b85865a 0x2e262e18800970f)))))))) (q (q (q (q (q (q (q (w 0x7242de87210f79 0x1c443d5856e8b7b 0x2e2e52587788e23 0xcac29284470b26) (w 0x17925c6c40906f2 0x28ac34e4b8f8b62 0x133c30285ff0f16 0x1e2e135815a8bff)) (q (w 0x1aa2515c63b154d 0x15d45994b918c76 0x133c07d8b7a9727 0xc2c37685ea96f7) (w 0x2e5e13986ae972b 0x119257ecafd0965 0xe742d14b998046 0x2b2e1bc8aca9737))) (q (q (w 0x11822b7c17f0add 0xc825cec50101ae 0x1abc26fc4df09c2 0x2e8637487be973f) (w 0x296455cc42d1571 0x2e962d886989747 0x118c22e80b30831 0x2ea632f8a8c974f)) (q (w 0x19c434c855d14d1 0xd8c1af85f494d3 0x17e41b485f69757 0x112c00783b2975b) (w 0x14ac2d14baf865a 0x2ece31c86189763 0x1b9a5dac1630a81 0xec41d68041001e)))) (q (q (q (w 0x2ede0c1815a801f 0x15be338856f0ce9 0x1eba5dcc0b30011 0x252428647af8dd2) (w 0x60c0b64bbb8d3a 0x2efe134815a977b 0x93a5e0c371075d 0xd8c2aa4bc384d2)) (q (w 0xb940db4bc58ab6 0xb7415d4bc7857e 0x2f2e1e285f49793 0x2f3632f834308c5) (w 0x2f3e1b3836d0e25 0x25425e8c73f0615 0x5b25e9c2c90fc6 0xcac2234bd58052))) (q (q (w 0x2f6632d86c297af 0x23d23e5c0b90f95 0x6a415d48f58cb6 0xcec5d34bdb85b2) (w 0x298219dc31d0cbe 0x14ba5eec31b0aee 0x170c38988010aee 0x2f86172815a97bf)) (q (w 0x28ee4848a3b060d 0x1f825f1c2e117c1 0xe945c04be58dd2 0x2baa5c0c5a30b5a) (w 0xc1c34e82770c42 0x1e643c78749130e 0x256e4ad83c50a1e 0x256a5e6c0db1799))))) (q (q (q (q (w 0x1bbc494495b8aea 0x2f9e4a4869e8ddf 0x2fa626c82cb0a1e 0x154a5f5c5cf0d51) (w 0x1a3a5eac55517aa 0xc1c563827708ce 0x2fbe32b86c297db 0x2f525f8c7e908c1)) (q (w 0x17142d14bf3965a 0x2fde2bf832097eb 0x2fe624684830641 0x2fee2a983611665) (w 0x2ff624f84970641 0x238e21683a111c5 0x2ffe18e857f1539 0xc1a600c29102b5))) (q (q (w 0xb244a84c038592 0x172c17286ae980b 0x18f417086ac980f 0xc741b48a9c9813) (w 0x20144f886069817 0x303e2ae8552981b 0x1aba608c2730c89 0x1a42609c5cb05e2)) (q (w 0x16042fb8c158312 0x18f40ad4c178b86 0x306e0e782349833 0x103260ecab30e25) (w 0xb244cd440d880e 0x14344b084b6983f 0x193c2048bd69843 0x2026328880917af)))) (q (q (q (w 0x1d3607c84c90e99 0x256a502ca050d39 0x16bc355495b8592 0x30964a987b89847) (w 0x2e3a613c9530a21 0x92c30d4b8f879e 0x17443554c298c6e 0x185c58d86189857)) (q (w 0x1d561b887549637 0x12ca5bdc2cb16f5 0x25e44af84470eaa 0x30b62e283208eab) (w 0x2c7a617c33d0aa5 0xc82618c3bd06c2 0xc5c1994c338702 0x27c373875f0eb2))) (q (q (w 0x12cc25a80170086 0x118a04fc449088e 0x2a8218bc33f122e 0xdfa373c31d0c76) (w 0x18c21bfc98f0eba 0x966303860d04b2 0xc823acc63b0641 0x2e44190475d9456)) (q (w 0x10e021837e8ebf 0xcca1bfc4e70bd1 0xcce2248447002e 0x2e9a04fc409013d) (w 0xefa48bc31d066a 0xe045fa4a2b808e 0x2e46311869c9543 0x1d5a47ec8fd0a19)))))) (q (q (q (q (q (w 0xbac4ac43198632 0x256618e84e28eaf 0x83610682130dd1 0x2a12109c4090ea9) (w 0x1e1c25b4755873a 0xe141df4a859252 0x2fd631a8616974f 0x15d44b7839f0be9)) (q (w 0xe041de4c3587ca 0xdae1f2836a986f 0x2d02544c3eb1511 0x2c44a04b418636) (w 0x2f3c55c83209873 0x6242fd4c3b8b86 0x25bc4bf83c0987b 0x24641de497f867a))) (q (q (w 0x1dba48cc3170782 0xafa3b7ca8d073e 0xe7454d4c3f849a 0x18444a181b69537) (w 0x27a620c2b90576 0x14343c6897912be 0x65c2cc409f8ca2 0x31163ac868e9887)) (q (w 0x1442623c7210fbd 0x17962f28c4989ce 0x2f52625c46d0a21 0x1062626c6570aea) (w 0x2cc5a94c4f884e 0xcf432f84ff08c6 0x154c1b6891498a3 0x2d265a4851098a7)))) (q (q (q (w 0x1f5a62ac26f02b5 0x173c52c4c578ef6 0xa443484a59863e 0x96262cc6570afa) (w 0x9ec3744c47988e 0x317618f85d698b7 0x144433b85e30615 0x241c4a988f10e7e)) (q (w 0x17aa2f1c929100a 0x317e1f0892b09ce 0x1122630c3390781 0x10242234c638812) (w 0x319e2af85ea98cb 0x31a619a841308b9 0x31ae25989b50899 0x27ea636c7350551))) (q (q (w 0x31be18d8361179e 0x12da638c659122d 0x18f43474c7392be 0x31de31e86ac98eb) (w 0x31e635488e30d15 0x31ee1bc8b6b0ec1 0x1aaa63ec6390d59 0x1dac3dc4c7f8c72)) (q (w 0x320e37882a89903 0x321619083a50be9 0x2a4a643c5d116e1 0xa3c3484c8987c6) (w 0x1aa434185f49917 0x75c3554c8d8b9e 0x13645f3850c991f 0x324616b815a97cf))))) (q (q (q (q (w 0x1a34649c42f0c89 0xf841bf892a992b 0x8bc114815a86ff 0x325e26c8bba8453) (w 0x1aec35b86230dd5 0x15b414286769933 0x12d2142c6bb0d6e 0x945dc4c9b81f6)) (q (w 0x7e40b5852c9773 0x185c43c4c9d835a 0x2ede1328bb6993f 0x131443e82e71081) (w 0x4e44094ca18986 0x307a652c8411947 0x108412e4c1f8986 0x46c0bd81c5072a))) (q (q (w 0x186c43c41c5823a 0xb4c26c899a84bb 0x1086141887a872b 0xafa653c0d71055) (w 0x255c6024ca9835a 0x11fc65349578986 0x3016282887b1306 0x1a7a653c52b0b59)) (q (w 0x109c48e4cab8596 0x2a46548833f08c6 0x2102656c1b1057d 0x32be40984c50272) (w 0x20ac658c46f10dd 0x56a659c0d301b2 0x32de1718cb585be 0x32e613d82cf060d)))) (q (q (q (w 0xb3c183825f0d39 0xb0c13c830684bf 0x7fc1018152859f 0x32f632789069977) (w 0xe40c781930d21 0x25d436b85108073 0x99415f418f8a0a 0x294447441938576)) (q (w 0x7ec0c182bb057e 0xf4440948e983ee 0x840f68bbc997f 0x33062628afa977b) (w 0x7ca607c523181d 0x109c30b45498a92 0x29540ad4cc3885e 0x331e03981f8998b))) (q (q (w 0x7da664c51110e1 0x6b415d4ccb844e 0x333e2958cc2999b 0x33462a285f303f1) (w 0x17da669c21b03ed 0x1f41e14cd5949e 0x3366213841699af 0x336e52a817103f5)) (q (w 0x330c43c4cdd835e 0x338613286ac99bf 0x26da667c65b199d 0x56a4dbcc650812) (w 0x133c4204ce382d2 0x339e22886c299cb 0x21f2674c73d10e1 0xbbc3564ceb8d5e))))))) (q (q (q (q (q (q (w 0x33be11381f899db 0xe1a678c1690aa9 0x2141e04cf38736 0x204a67bc6c119eb) (w 0x109c5884cf980ea 0x5a4170815a9623 0x14c45c1855710fa 0x1fb267dc65b10f2)) (q (w 0xcac30e844b0c42 0x1fb6439852d0cc2 0x210467b886d19f6 0x4f428f836d06c2) (w 0x21ec25284a70506 0x1af435b864708ce 0x2c44065886f125a 0x23e452880ed1056))) (q (q (w 0x24741b3834a99fb 0xdc41bc886d150e 0x11243bc8a4b0b32 0x21e443984090a4a) (w 0x119c67e86550cae 0x23e435e86470d82 0x33f643a80cb10de 0x328467fcaf110d9)) (q (w 0x21c42048525155a 0x124c43c88730696 0xc7443786550cae 0x14b430e86609a03) (w 0x10243f786769a07 0x196c67d88790aba 0x21041df8abd1a06 0x12a4141813d0a3e)))) (q (q (q (w 0x10bc1c48d0110f6 0x21d467e831d063e 0xafc5288197035a 0x1400380b10572) (w 0x1af435b864708ce 0x32c43788f9125a 0x1b04076882b1622 0x33f64bc8a088fdf)) (q (w 0x10242ab84490aba 0x191c32d88790a62 0x3416110815a9a03 0x157c15c88770496) (w 0x1f9418686770582 0x191c3be89790e92 0x7f447c892d0d6e 0x1b044fa8cf69a0f))) (q (q (w 0x2f5c5c5859893eb 0x195c43c88730a4a 0x34261bc84670caa 0x19841958d070895) (w 0x21ec1418d0110e6 0x21d44fa886d1a12 0x7e40cb81a1035a 0xc012802711d2)) (q (w 0x3b441587ef01ba 0x1af435b864708ce 0x32c43788f9125a 0xa0c68087ec8fdf) (w 0x27d44368d0910f6 0x65c15981ad10ea 0x94013882b03f6 0x434057800901aa))))) (q (q (q (q (w 0x1adc32384670fde 0x21bc47c892d0d7a 0x1fb60968b110196 0x16bc2ae85f710ed) (w 0x165c33b82150fdf 0x1ecc47882c1061a 0x1d943b382b90e92 0x204c49d810b0eda)) (q (w 0x1fc4a681eb0766 0x191c233806300ea 0xde417d86bd0d6e 0x23e449681ab032e) (w 0x1945744b118506 0x1d841d984470792 0xd344d789791026 0x129425387e5028e))) (q (q (w 0x2c310842f0cea 0xacc66c80091a06 0xa0c58881350216 0x191c36084671056) (w 0x6ac1bc87ed0d6e 0x198443d88f9125a 0x1af443a81971a12 0x2c4643788730656)) (q (w 0x204c43883d11605 0x3406233813f0286 0x1adc439832b1622 0x2c4643a837910de) (w 0x341e28689610965 0x4dc4388841098a 0x296c33a4d0b8286 0x292c478887d0b2e)))) (q (q (q (w 0x21043c287831706 0x3cc08382b10976 0x1af435b864708ce 0x21f252dc197125a) (w 0xabc5c18d0d8d5a 0x109c09e80bb1082 0x12a42168431085e 0x2af42ab836d094e)) (q (w 0x4d403f894d03de 0x342c415828314b6 0x196c43c85310812 0x65c684887b1622) (w 0x1af435b86c108ce 0x21bc47c82fb125a 0x21d443683790fda 0x33ec0c6854894b7))) (q (q (w 0x2e0c43e82e502b6 0x21e443d86610506 0xcac3fb8bd68a93 0x21c42618c988fef) (w 0x2104173813d10fa 0x195c43d85490506 0x342c41587f710e6 0x21e412482c10812)) (q (w 0x42c61f82bf0576 0x18c03f894d157a 0x24b435e86b708ce 0xde443788f905f6) (w 0x152652d887510da 0x24de204893717ad 0x26d625d89b5088d 0xb84588c24b056d)))))) (q (q (q (q (q (w 0x133c43e8a5302b6 0x2f943174c99897a 0xb4c16682d10ace 0x23c4186853f0cea) (w 0x1e143c187490f4a 0x101464c84b70f12 0x195443d8283136a 0x3404415893710f2)) (q (w 0x240b588730656 0x7f40ae81831082 0x3cc08681070216 0x152409a81f703f6) (w 0x119c436837914b6 0x1af435b86470d82 0x1fb443788f9125a 0x50c25042cd90ea))) (q (q (w 0x195430e842f094e 0x12f42678d0c8943 0x21e433089b70cf6 0x7ec15982b10942) (w 0xd841a080290a5a 0x210466c80090646 0x434083810b13ea 0xb34042813501e6)) (q (w 0x1af432386c108ce 0x1fb443788f9125a 0x2642f88400859b 0x16941b3839b0a3e) (w 0xa42978cf70786 0x434085800902d6 0x21409a8a3f03f6 0x24da250c1ad0d82)))) (q (q (q (w 0x5ac439852f1656 0x1fc47481fb01e6 0x1fda2a4c5fd035a 0x119c439852f1656) (w 0xe7c1c348e98bfa 0x21c24dbc5ad0b4a 0x20ac4958a5b8286 0xc34110828310ee)) (q (w 0x7543a4895302b6 0x7cc3ec87d703fa 0x26dc291854f0c1a 0x204c474865710f6) (w 0x253411f82490582 0xaec031807500f2 0x15244cc8135057e 0x17f420484a110da))) (q (q (w 0x1adc32386c108ce 0x1fb443782fb0d7a 0x24b447c82cd035a 0x16bc1b889a28a93) (w 0x1e1c4c3869f096e 0xb843d387a110fa 0x60c0ad85411932 0x28fc0fd8a5102ba)) (q (w 0x41c4cc884100fe 0xadc15f82c101e6 0x6b432385230c2a 0x4d23d3c65b10e6) (w 0x16b44db8079009a 0x21b419587a711d3 0x196c43981ad0d82 0x257c3c6818e8f4f))))) (q (q (q (q (w 0x147c1b884b710e2 0x33dc1e18c99078a 0x3cc08380291082 0x336c09a81fb14aa) (w 0x21e432d87a7010a 0x1fb416681ad0a92 0x1adc360846710de 0x63e47c892d0d7a)) (q (w 0x1b040d684a111d1 0x147c2438ba8859b 0x157c2d7887110ee 0x1e3429e85930a1a) (w 0x1e144af87a51496 0x21ec3238467096e 0x10ec50e85250cb2 0x8f2250c65f10e6))) (q (q (w 0x294c547814714b2 0x133c262887d10e2 0x21b41bc84a1097a 0x60c0ae89f51082) (w 0x7ec079810d020e 0x1964360813503ee 0x1154166887508a2 0x14f2250c65d15a2)) (q (w 0x157c10a830d11d6 0x17ec41588770506 0x21ec323851f0916 0xb3443a85250cb2) (w 0x10ec50e865d15a2 0x115403a881310e6 0x5744cc82bb0582 0x1fc0b88187177a)))) (q (q (q (w 0x1adc35e892d0942 0x63c32f88f90602 0x14344d883ae8a7b 0x152623383d11942) (w 0x1cfc5d187b114cd 0x7f40ea830d05ee 0x14f441581f30506 0x21c4245851b027a)) (q (w 0xaec12482c10a92 0xde44098999057e 0x253c03a807f129a 0x1adc18084a100c6) (w 0x196443d82fb0d7a 0x115416688750a4a 0x24b447c865d15a2 0x197c439843b143a))) (q (q (w 0x157c3f844a1831e 0x173c2cc88770f6a 0x2e0c1d3837910fa 0x210402f886d0716) (w 0x146c09e814719ee 0x1adc32384670a3e 0xb3443a852508a2 0x287432e8ad108aa)) (q (w 0x65c32f88730876 0x23e425081a10356 0x20ac1418a8f125a 0x63c32c887b0916) (w 0xf4461387b880bf 0x1d41bc88130b32 0x12da1d3c467129e 0xde426285990f6e))))))))) (q (q (q (q (q (q (q (q (w 0x3cc083886d1082 0x21c41d3813513ea 0x12840cb81ab00be 0x21cc16688750a4a) (w 0x2b4422a8451143a 0x63c21d865d0cbe 0x1af449682fb11f2 0x12a202fc6c10d6e)) (q (w 0xae20c7c4a5063a 0x197c4c142cd849a 0x1b0410943a78cae 0x11bc52142138c8e) (w 0x157c479445188fe 0x116c06e4455840e 0x61c0b844a1804e 0x92c31b8618894b))) (q (q (w 0x14f60b481f28953 0xada2a4c2d91921 0x21c205ac2bb016a 0x17e23d3c81307a2) (w 0x1d465f47b783aa 0x21e23f6c859129e 0x194463147f197b2 0x27fc52385a491d3)) (q (w 0x79a479c1d103b2 0x144c53c4a4382ba 0xfac1de451387c2 0x2cae2d7859494cf) (w 0xae23e8c7d10c0d 0x2ee42314ba984a2 0x86c4eb4be588ba 0x1cac0f24c2782aa)))) (q (q (q (w 0x2a040ce892298c7 0x324613282f69247 0x313c2314c9983aa 0x5c40aa81b8997f) (w 0x185a67dca2719b6 0x33ea5e1c61f1786 0xf02680ccdb0096 0x342655689f393e6)) (q (w 0x2a62685c3610691 0x8940a84d0d8356 0xcf40278cda9a1f 0x2542688c3c1077e) (w 0xfcc40d4951858e 0x344e1038205117e 0xaec15f82d704a1 0x16b458385a29a2b))) (q (q (w 0x345e1b68558960f 0x2c0268cc33d0ab5 0x57c50a4d1b867a 0xe942714d1d82c2) (w 0x21d268fc6ad0d56 0x119c3454d21833a 0x286650c860a9a47 0x1562692c72b03c1)) (q (w 0x1ecc3d04d27867a 0xa4a3d0c5410b32 0x1a3c561826b061e 0x30463528c109a53) (w 0x119423080231a15 0x84011855a9a17 0x34b621383209a57 0x29725e3cbc70571))))) (q (q (q (q (w 0xd8c1e04a5d8672 0x1552530c3eb14c2 0xfac1a54d2f8aea 0x188c23f86ea9a63) (w 0x34ce04089e68dd7 0x1aba69ac4eb0d85 0x14942ca4d378baa 0xcde19b89709a73)) (q (w 0x732616c9db1859 0xb440cc80550b66 0x34ee1b1834a839b 0x285269ec3610695) (w 0x1822029c05300aa 0x15fc2fa4d3f8a4a 0x99459a85aa9a83 0x172435486ab073a))) (q (q (w 0x16ac5fc8b1a8b57 0x18cc30c86170172 0x1aaa2d5c6551986 0x98c0ad85cb05ca) (w 0x16ac3478ac31282 0x18cc30c86170172 0xe7c2d645ab8caa 0x113c58d4b358b4a)) (q (w 0xf4c2f5444f8d86 0x351647c886a9a87 0x179636983cf0bc9 0x185a6a3c2d31095) (w 0x113e32a8cc3089e 0x1a326a4c4d90a19 0x171c2d24d4b8312 0x13428183869a9b)))) (q (q (q (w 0x16940ec85ad0576 0x98c0ad81a9166a 0x2e434789411586 0x195430b844f0c32) (w 0x12da227c6550d86 0x1af435b84c5164a 0xf4c2fc88769283 0x1d8c1d74b25878a)) (q (w 0x353e4a987d68ec7 0x8402280b50011 0x354615d81f703e6 0x2b040f94d538342) (w 0x102457d4ac183ee 0x12f42678cea9aab 0x355e08682ba99d7 0xb4c26787fd14f1))) (q (q (w 0x1aac21986428ffb 0x6840ad4d598d5e 0x357610d8ac09ab7 0x4d26afc14110d5) (w 0x25026b0c0d30216 0x29126b1c37907a2 0x3ec6b14a4580f2 0x23f647e86749acb)) (q (w 0x1adc1e883791695 0x217443f4b4b8d7a 0x359e5e2834690bb 0x9426b4c52b0ab5) (w 0x35ae15b86ab0c66 0x7ca6b6c26b056d 0x26826b7c189030a 0xada6b8c0631696)))))) (q (q (q (q (q (w 0xb944f74d7384a2 0x35de21484169aeb 0x2d2a535ca6b0c85 0x17446134d79898a) (w 0x68452882ba9af7 0x21d45a588129afb 0x7e40d6806300ea 0x23e40c4818503e6)) (q (w 0x140c43682f910d2 0x26bc5e04d7f9abe 0x143c43a878d1346 0x1fb40ec88131ae2) (w 0x35f415d806300ea 0x1adc6bf815b0342 0x23e417d81410d7a 0x21a43fc850310da))) (q (q (w 0x21025e0cd5f05f2 0x2f065e084c5026e 0x56c29781fd0a79 0xb0447989b7061a) (w 0xaec61f87f90d86 0x21d43cc81ad0e92 0x1adc2628d710a1e 0x21a40a082770d7a)) (q (w 0x2143f6807905f2 0xbec47c807f129a 0x4fc42088131abe 0x296c5e08135026e) (w 0x1fe46be8ab091e7 0x253400481ab03ee 0x35406988f910d2 0x357c17d82f911e6)))) (q (q (q (w 0x296e1318d6c91e7 0x358c4a08b3b10e9 0x86443b881307a6 0x296c0ad8d5d03ae) (w 0x42c47c80f31582 0x13146bf850310da 0xbe443481071082 0x13f44388d5f11e6)) (q (w 0x12dc4c18af89677 0x21d40ad83790516 0x35fc59d81ad0342 0x140c438886d098a) (w 0x1af435b850109fa 0x41c42088f901e6 0x357c47982f910d2 0x260c2018afa95f3))) (q (q (w 0x56c137828b1a06 0xd0419f81f90312 0x21b468486c30052 0xacc0d088751ac6) (w 0x43407986b7035a 0x131409f881300fe 0x23e457c814310e2 0x21a408388411332)) (q (w 0x2be66af88f305f2 0x357c17c8a5b10d1 0x6140f84b3b95f2 0x35ac43e41f18312) (w 0x17a416082d30b5e 0x1e4c3a489df061a 0x8541f0850f0f32 0x56c14a8d5d10ee))))) (q (q (q (q (w 0x131457c8b3b03e2 0x4fc0a1881310e2 0x42c083807f1082 0x1adc47c88691332) (w 0xbe40a082770d7a 0x1902479c8f31abe 0xf84453464194d6 0x131442b48f987a2)) (q (w 0x26644414a6b8986 0x1adc104837e95f3 0x1adc6604b3b8d7a 0x215423f88289783) (w 0x216e42d885c9abb 0x17ea42ec3d30e9d 0xf443b94d5f9566 0x1d3a3b9c6bd0d6e))) (q (q (w 0x1404361474f87c2 0x21aa6b6c6591ad7 0x19643614d71925a 0x360626288409aff) (w 0x119423383230ee5 0x13145934d8388c2 0x1fb46c1840301f6 0x4ec0a4884110e2)) (q (w 0x35c428086bd0d6e 0x2c9e4a7806301b2 0x7da6c1cd8310e1 0x16bc6754d85948a) (w 0x36264d783ae9b0f 0x21da6c5c5c30bed 0x7da6c6c8730e9e 0x197c0b84d8f80fe)))) (q (q (q (w 0x7cc4a68185164e 0x204c1898d8f03ee 0xbf442c8d71028a 0xb2c26c86ea964f) (w 0x16bc69c88749b1f 0x19dc2ae85f71b16 0x1e343c887b111e2 0x33da69cc6bb0d6e)) (q (w 0x17ec0fc886d0e5a 0x21641e287ed07a2 0x34e46c7887c8e5b 0x1d3c43b872d0a22) (w 0x35ac32f8a1d10e6 0x21c423f8b27032e 0x5140a488411026 0x20ac43d813b0626))) (q (q (w 0x1af435d86b705fa 0x35c421d88f304ee 0x6140b8472d9ada 0x2c9e0fb81f300fe) (w 0x149e374879d0a4d 0xeba6c7c3790759 0x19743614d9186f2 0x1cb639688689b27)) (q (w 0xa4c131826b0569 0x6ac0f881f70626 0x23cc06d81270012 0xa5a15aca450e5a) (w 0x7e26cac8f31ada 0xde46394d97830a 0x27d428688190f1a 0x7e4412802908fe))))))) (q (q (q (q (q (q (w 0x6b440f8d6b0cb2 0x43407986bd0d6e 0x7dc083880f098a 0x5140a4880d1036) (w 0x23cc0048d950626 0x140415a8135021a 0x56a15ac72d148a 0x29f42304c7385c6)) (q (w 0x1434612859894fb 0x1af435b84c506f2 0x36467c8134984b 0x1cb428082b50216) (w 0x36c03f8134856b 0x196414b4cf98a02 0xae453e830f1b33 0x23046bc88a894fb))) (q (q (w 0x32041d748a990a6 0x1af41e883790b32 0x17dc3d88b2a9903 0x131428688a70f1a) (w 0x20bc423847f0e9e 0x1af435b8c811406 0x18c21d88f304ee 0xf4c2fd88be914f)) (q (w 0x1ee43b583af078a 0x229c45183790b32 0x18c45486bd0a4a 0x21346bc88ba914f) (w 0x197c03188a7114a 0xa640a4819110ea 0xad44798659052e 0x21439681ad032e)))) (q (q (q (w 0x29f449d86c303d6 0x36409a88f30ff2 0x1cb40d58cf90012 0x2dcc3c248a58a02) (w 0x27a2453c4b30646 0x229405c8d6b0cb2 0x1cb40d588f30012 0x35fc14b48a599f2)) (q (w 0x27a629287a09153 0x210443a8d6310d9 0x7e401489f510e2 0x6ac15a85010d86) (w 0x524004872d035a 0x4a40858d950626 0x1cb40d588a501e6 0x14043f48134914b))) (q (q (w 0x229409d88a88fd3 0xa4a452c50111e6 0x229452281f114b6 0x35420f8c8f30e5a) (w 0x22940f88313061e 0xc3c05a41f18e5a 0x22a60f8872d114a 0x18c2808d831341)) (q (w 0xad423082970912 0x1404396810b026a 0x22a46cc81f101b2 0x2e415f429791e6) (w 0x22940f8810b052e 0x353c30541f18e5a 0x2d440438134852f 0x1af45b583b2856b))))) (q (q (q (q (w 0x22a63fc8ba8914b 0x22a44fac5011b25 0x1cb40868d95061e 0x29f650e86c29407) (w 0x1e4447886750c46 0x280c0044b6b8a1a 0x20ac6c6887a9407 0x6dc0c88d8b1026)) (q (w 0xa6c438829915e6 0x1fe415d82b90172 0x1c47982770d7a 0x136423f8b6a96e7) (w 0x20ac420887b10fa 0x9dc35e86bb0d6e 0x2dcc4388b6b91e6 0x42c06c8135010e))) (q (q (w 0x140421d8a03000e 0x4ec6b681f10e5a 0x52418781450626 0x188c41141f19b2a) (w 0x1adc47e4a03904e 0x2daa47ec6bd0d76 0x4ec6b685010876 0x36540a488711b2a)) (q (w 0x65c52d8d7296d7 0x1d3c28688771a72 0x21cc2288a1d098a 0x204c415884110f6) (w 0x35ac32e865f10e2 0x23cc13b86bd0d6e 0xc4c09d8d6d0876 0x36540a4830f028a)))) (q (q (q (w 0x1cb45b581f1000a 0x1cb630e887883e3 0x1b0a5b5c6330d55 0x16d434c4b738caa) (w 0x1ba43ee87530c5a 0x30c018802f0dc6 0x261c07380e90182 0x14343cc878f0e0a)) (q (w 0x21d443e846f09b2 0x1adc41588411026 0x2dac47982770d7a 0x2dc40de81d317b6) (w 0xaec4388d450cc6 0xcac43641bd8bfa 0x167c1e283c315ce 0x1d3c43b8ae10bf6))) (q (q (w 0x204c43d898310e6 0x6dc0c88bd91056 0x9c0de829b0532 0xaec05880dd1152) (w 0x1af435d86b70572 0xc4c065886f04ee 0x287c3fc88711a8a 0x1ddc47441bd91e6)) (q (w 0x4b409381bc8c5b 0x4ec0a28149025e 0x21ca0dec1f11a8a 0x21b43b9832b17b2) (w 0x1dde45480090102 0x163c32b829b036d 0xea4439809f1602 0x1e344bc8c650646)))))) (q (q (q (q (q (w 0x20ac23786b70a1a 0x1f7635e86bb11e6 0x19dc5ed8b7110f5 0x1f74292853510ea) (w 0x1024632860d0a46 0x1416682b510f2 0x25e40a282770d76 0x1e44478878d0f9e)) (q (w 0x4ec42084c50a1a 0x21c4415846f0d6e 0x8fc35e8d450292 0x21bc15d80470572) (w 0x6f409a88f303e2 0xaec03180470eee 0x11bc0a28813026a 0x23cc43781bd1056))) (q (q (w 0x7c46a2814910e2 0xec41a885ea837b 0x1be437e89af0f9a 0x1af435b80310122) (w 0x1a4409435187a6 0x1bf61d285d68a6b 0x1dde35686ab035a 0x26da3e6cbb7057d)) (q (w 0x187c43c47dd835a 0x2ea60d685ac9603 0x2d7a5dbc65b1a05 0x14c42ab4b5f8c42) (w 0xc742744c818cb6 0x29ac4f044e98636 0x33e60d68d6e93c3 0x186c0d6865b0a59)))) (q (q (q (w 0xb3405b80b50c3a 0x1aac37e86ac9a73 0x353e32d88788dfb 0x186430e865d1aed) (w 0x34ac0b581f89ae7 0x360e0b38cc69aff 0xe8c1b485ed07f9 0x7c01281f887fb)) (q (w 0x36560e9815a9b1b 0x8846ccc21b02b5 0xe844b884e29b37 0x35326cec43309be) (w 0xdb42c44d4d834a 0xca2c4c68d0d1e 0x54a006c359001a 0x2440e1800d0dea))) (q (q (w 0xc7c1ff400d811e 0x70e0c485f68067 0x6e21acc3cf0a1d 0x35bc37ac1f9008e) (w 0x367e0c4818502aa 0x9126d0c55f0bcd 0xc52122c2570142 0x2acc5ee425785ba)) (q (w 0x2e5c5204bdd863a 0x36743574b978b86 0x15d42fb4d9d8d56 0x18f417086aa9b47) (w 0x369e14782569b4b 0x1aaa6d4cab30a41 0x17b43544dab8b86 0x36be1bc84b69b5b))))) (q (q (q (q (w 0x14ea6d8c3fb0641 0x307a3e8c64f0fa2 0x1632282c50512ea 0x1a26344819106da) (w 0x23d260fc19d0b29 0x15526d9c36d06c2 0x60c5ea4db58afa 0x93e05c824e9b6f)) (q (w 0x226dcc52b0b55 0x12f43574dbb82d6 0x2aec4b288929b7b 0x2aee2048c6a92cb) (w 0x2a1617e80fb1509 0x11446dfc14910e1 0x20aa6e0c82b10d6 0x37026e1c87b08e6))) (q (q (w 0x13f43614dc185f2 0x371e6b5886e9b8b 0x21ac0a4887108de 0x37066e0882b05f2) (w 0x20ce23684731065 0x20cc41d846f1185 0x22bc23f88309067 0x2282418c833116e)) (q (w 0xc526e4c82f08de 0x7ca6e5c21705d6 0x5046b84dcd808e 0x34426e0cdc1053a) (w 0x37340fc4d1180fa 0x1a342178c2c9b9b 0x1832616c69113ee 0x315e20488e918ae)))) (q (q (q (w 0x373e0c6818703f1 0x2392530c31b14c1 0x26b26e8c31b0712 0xdc41e284b712c2) (w 0x140c0428aad0782 0x16044fb4dd389e6 0x375e03c89d29bab 0x42c6ecc2490571)) (q (w 0x4340d582ba9bb7 0x377e1958ae69bbb 0x378623386911061 0x27a26f1cce30a59) (w 0x21b443c832b06f2 0x21d44f4c6bb10de 0x7dc4398197035a 0x9240ad818302d2))) (q (q (w 0x140c280815d1276 0x1aec3d04de58012 0x1e344c1850c8f43 0x12cc213895f0d1e) (w 0x186405d8403082a 0x1af435b827304e2 0xf3c2fd887684e3 0x187c2018c7b078a)) (q (w 0x338c0c3887313d2 0x21b41bc827102b6 0x57435e8ca110de 0x21c428185010d82) (w 0x7a40cb82b909fa 0x9c615f81ad10ea 0x186c4f0840319fd 0x378c170827305be)))))))) (q (q (q (q (q (q (q (w 0x21d413885230a62 0xae415f8197035a 0x1b0435e80091bca 0x4ac6be850309fa) (w 0x37743e68dd684e3 0x4ac6be82710356 0x6143fc815a84e3 0x4d41388d7d084f)) (q (w 0x6ac5a842719332 0x246a3e6c2b90576 0xf3c43649e9835a 0xc8267fc87719c7) (w 0x23d443c4ddd8c7e 0x25a616389689bcb 0x128a6f3c53510d9 0x37ae18d8de9863e))) (q (q (w 0x1cea6f6ca1f0712 0x10cc608473b83ae 0x30be32f8c2e9823 0x26a2699c5031a65) (w 0x13fc5a949a98caa 0x2a063638a8096a7 0x3502544c4ff1511 0x1b145c84def87d6)) (q (w 0x29e63638a789723 0x1d82474c4f311d1 0x13d45eb476189ea 0xc5e27f831697af) (w 0x319248bc4ff122d 0xd9c6374c658ca2 0x31a632e8c6898df 0x32e2638c4ff18e1)))) (q (q (q (w 0xbe41674cb98d8a 0x179627885e4859f 0xc1a1acc6d306b1 0x1b145c14df18dae) (w 0x25fe27f897e9707 0x20225c7c6d3171d 0xc688480989ea 0x37560aa8dd49a23)) (q (w 0x2b12489c6cd1225 0x13ec5a14ac58d8a 0x2bc627a8af09687 0x17fa5d7c4f7175d) (w 0x1b144ae45ff8d66 0x28163658a0492bb 0x24da5f9c65717e5 0x13b44ab493789ea))) (q (q (w 0x26d627989b492af 0x31aa1bfc6d306fd 0x1b2c12f4c6b89e6 0x37ce3648c9684bf) (w 0x3422391c2fb0e45 0xbe45e94d098a06 0x1bae32486ea97a7 0x1ff2289c6d30a25)) (q (w 0x1b3c5a447fd8daa 0x2e363288b8c9693 0x2dba22ac2fb08a9 0x1b445764b6f89ee) (w 0xbe617c895a95db 0x2d4a04fc4ed013d 0x1954254495b8cbe 0x2d4e32f8d188953))))) (q (q (q (q (w 0x31a2632c4f318c9 0x12346384c6989fe 0xd66278835898e3 0x344268cc24d1a71) (w 0x1c6864d1189fe 0x346e32f8d1a9a1b 0x17fa565c4f51595 0x1b245f445ff8596)) (q (w 0x2f7e18d8bde97d3 0x1fda4abc6d712ad 0x13dc63d47f789ee 0x34260428d0898f7) (w 0x2a425e9c6cb17a5 0x1b143754a9189fe 0x1ff610a87fc8dd7 0x2e3255dc4f31575))) (q (q (w 0x1b5422a4b8d89ee 0x248e363892288ab 0x1ffa17cc6d705f1 0x19444834d39858e) (w 0x175e0e985d69beb 0xcac1e880690761 0x18542974df789de 0x1341c44df98a9e)) (q (w 0x2e6600f8b989bf7 0x22346fec2d31409 0x1adc0a48cc89bff 0x1e34664cdc10d7a) (w 0x2f02700c29d1ae2 0xcb41d84e038812 0x2ed2702c6bd00ce 0x28a22b4c8730ad2)))) (q (q (q (w 0x2d3425b4a2980c6 0x1adc26280fb15f6 0x21c44af8dc10d7a 0x381409d88410292) (w 0xa746b881451026 0x2cc25dace01135e 0x15a447a865b0a56 0x319443a88790a52)) (q (w 0x1e7c4bc82fd1aca 0x10ec1d4813b1082 0x1e441ae855d069a 0x3c3ce80311992) (w 0x19436e871b0d7a 0x5144098e050ee6 0x2b9c0668e01135e 0x370435d8bb5064a))) (q (q (w 0x20ac0a488710d6e 0x3e14e8d710282 0x17dc2b4c3a307fd 0x158443b82250bf6) (w 0xea4193835d0aba 0x1cdc43e435d869a 0x14044a545618c7a 0x1c6e007886f0dbb)) (q (w 0x20ac018835d10e6 0x33243c888130282 0xa746b881450292 0xc617e88591b82) (w 0x134c26b81c912d5 0x3d405f8119022e 0x1a34310856081eb 0x21cc2af887b1416)))))) (q (q (q (q (q (w 0x56c2f5855d0e36 0x89410b821d10ee 0xbf442c86b703fa 0x4ec420814910e2) (w 0x1e3c4c3879313be 0x21bc0f88d711992 0x371a1aec29d001e 0x373c0ad4561801e)) (q (w 0x3d40328a148e37 0x1c841c78057075e 0x1794312820f02a6 0x240c13e8b691a86) (w 0x21cc42e82850abe 0x282c50e865f10f6 0x370435e86b70ac2 0x5044158e01135e))) (q (q (w 0x52443881451026 0x1e64386813b1082 0x1e44478879313be 0x21bc14e8d711992) (w 0xbd2018c031001e 0x55c18f83a112fa 0x309c5178bad0bf2 0x359443a40f593ae)) (q (w 0x16bc5f4887d0b86 0x1974505865f01ea 0x21c40a288130d7a 0xea409d88410292) (w 0x21bc0f8835d062a 0x21dc14e8d71001e 0x1b0c17e88590062 0x3e007886f0a02)))) (q (q (q (w 0x370435b80fb1aa9 0x3d628186c28063 0x2d8a107c00f10da 0xd2c09a82858006) (w 0xdc457388e50196 0x3ec6e984b70646 0x370435e86bb0d6e 0x5244388e0112be)) (q (w 0x253c6b8813b1082 0x21b42818bd90cba 0xbf442c829d001e 0xbd610785fd143a) (w 0x7f41128c6710ed 0x1f045a4435d8d6e 0x30402b80550c06 0x46c08e82ab080e))) (q (q (w 0xc5416080fb15f6 0x1adc43d866103e2 0x1cc46e086bd0d76 0x204c0a0882b1c02) (w 0x21040a48871028a 0x33243cc870d0276 0xbd443c820f1ae2 0x253c0fb819710e6)) (q (w 0xbf442c800f053a 0x1560188a0a801f 0x21040a48871001e 0x83c14e8d710276) (w 0x21ea007c2f510f2 0x21cc007835d00aa 0x4ec420814910e2 0x35c4664879313be))))) (q (q (q (q (w 0x83c17e8859053a 0xc52007c2f510f2 0xc443740558536 0xbd443c800f0cbe) (w 0x4ec420814910e2 0x3e107829d1ae2 0x21c4018c13b1b01 0xa740078d710292)) (q (w 0x21dc1f08dbe801f 0x83e11182251026 0x51440942ab83f2 0x21641558d7085eb) (w 0xaae007829d05fa 0x35c40a281490f4d 0x12921aec00f053a 0x21c2203c0290a96))) (q (q (w 0x5140a4881307c2 0x101c6b885fb10ee 0x140c00783c50782 0xaac14e835d10da) (w 0x216414e8d71041e 0x36fa107c00f05fa 0x35c4007820f0fda 0x2f9a007c2fd053a)) (q (w 0x209a107c6bd0d6e 0x211a155c8ad07a2 0x14fa17ec80f07a2 0x34c4556435d8f3e) (w 0x15741ae4407950e 0x152e6f483fe86bb 0x158635e86b7192d 0x180e6848dd10695)))) (q (q (q (w 0x2b0239bc04f0db5 0x2f142c6479d8096 0x33f4225458d8aaa 0x1aec35b832b0abe) (w 0x1adc6ef47a78d7a 0x202c58d485d8d76 0x25f60298092929f 0x16942d1804f0365)) (q (w 0x28be03380908367 0x29723d7c7af0ae1 0xca45744a5d8102 0x2ab62628c208653) (w 0x228a598c2730d19 0x26d25b1c81b07a6 0x28925dac6bb0812 0x2cd42ed4bc58106))) (q (q (w 0x359c2ad45db8b4a 0xc1c286da97cf 0x22be47488ae97d3 0x2ab2610c3790b31) (w 0x3542556c6bd0d6e 0xde443a4c27835a 0x2be05782b8992f 0x17da664c5c316c9)) (q (w 0x17443574cfd8b3a 0x17443208c2a9a63 0x35960e982b69aab 0x235a6b3c42b0c89) (w 0x1ce26e0c8db0c46 0x28e41e146e38dc6 0x188c43d47398106 0x2b8a6e3c8791473))))))) (q (q (q (q (q (q (w 0x87418a46018c02 0x371c34c4dd3851e 0x37a66e1886e9bbf 0x16bc2d889a310e9) (w 0x1ce636087389c03 0x14a703c3e11025 0x47408d80bf0182 0x3065a2868e817f)) (q (w 0x46e53c87c51501 0x1d4a039c07303f5 0x11cc474411d841a 0x356462e8642841b) (w 0xd9c34846438dfa 0x75c2d247c586d2 0x10245b74b458bb6 0x25f6072897c96df))) (q (q (w 0x1fd636287f51721 0x1fcc25a8b5f0d39 0x2d7e49489070f0e 0x14f23fac6490fe9) (w 0x324c3484c5d843a 0xa3c32b857d15d6 0x31760d68c5c9927 0xae2704c28f15d5)) (q (w 0x31440044e0b85c2 0x2b6656c86ac98a3 0x17dc2fd85cf07fd 0x383e11883149c1b) (w 0x2dbe327852516dd 0x1ab409d842d09c5 0x173c2f786931526 0x383c60c83150d56)))) (q (q (q (w 0x56a60cc3150456 0x1d5c60c4e0f85d6 0x5cc0428cfa8eaf 0x362c7068037032a) (w 0x2ff40a28007000a 0x173c34989db0a3e 0x195c2fb85fb0d46 0x8c460c858105ba)) (q (w 0x1a8c5704cfb8eae 0x160467d868d15c3 0x1a3267dc7571832 0xf0a708c6550c66) (w 0x43c04081350942 0x1b6a709c5030012 0x140c709800300f6 0xed46f681349c27))) (q (q (w 0x140c7098389009a 0x1a3470486930cb2 0x17ec1f285f70d46 0x33ec6c582ed05ba) (w 0x8c460c85810282 0x276c7064cfb8eae 0xde44514ded8d26 0x383600788689c13)) (q (w 0x306467d8ae11bd9 0x5143ab85810462 0x1a8c28f869295c3 0x160457085f70bf6) (w 0x147e60c87570462 0x15fc5644757990e 0x2b8616e82b69593 0x147a60cc2dd0d55))))) (q (q (q (q (w 0x1a146154c8796e2 0xbac115851f0bee 0x21a228fc757190e 0x1b3c37747579a42) (w 0x33ee367890c990f 0x348643a8d9110d9 0x1ca60f28729075d 0x21c26c8cd250e29)) (q (w 0x3c1534ded8d92 0x2ece1258bb2854f 0x15c2709c2070611 0x322a0bcc53702f2) (w 0x18f44e145378afa 0x204444c4e1592ca 0x24d443a481194ea 0x1b5436888d8926b))) (q (q (w 0x30061458c009c2f 0xec2665c0751995 0x31b425b4e198656 0x386e0b381f898db) (w 0x37c270ec4d10e41 0x87c0ad4e1f8506 0x13443a94e218432 0x11ec47d4e2389aa)) (q (w 0x387626a8e1c91f7 0x149e311862b0a4d 0x5923d7c17f0f5d 0x460f081e50022) (w 0x16326bfcd7f0011 0x29e2712c5551b9e 0xc243a089870986 0x1b8438c80109c4f)))) (q (q (q (w 0x38a60d781f68023 0x1652036c06d13a5 0x34ac5f349d39496 0x38b62ba8aea9c57) (w 0x14ac6dac1691b69 0x320e64187149c5f 0x350a718c0f30269 0x1bd429e4d43842a)) (q (w 0x38d61af83469c67 0x38de1328263134d 0x4726c5c5791b15 0x84252411d87aa) (w 0x38e65558520894b 0x18c271dc4c51935 0x16042fb441f883e 0x16045fe86908c63))) (q (q (w 0x357a71ec2910b9e 0x13144b44e3f8afe 0x390631986ac92d3 0x3c721c4c50ddd) (w 0x228628188a09c8b 0x2fb638a874917d9 0x17e44ed83a50641 0x39262e783209c8f)) (q (w 0x1832725c63b06d5 0x299220fc609083e 0x170c2fc460995aa 0x391e2168e469c9b) (w 0x35ce30e80b71ae5 0x389a691c55d1a45 0x1b5c1648207001e 0x17ec2e98bf69c4f)))))) (q (q (q (q (q (w 0xfdc6d845d38bf2 0xa926d8c5d317ef 0x9ac35542a5833a 0x14943064e4f84de) (w 0x394e5d68d9c9ca3 0x192445a4e558bf2 0x38441b68b3e916b 0xdb426f4b3f8e2e)) (q (w 0x395e38b8e111c82 0x1702532c3fb14c9 0xe3c2e04ba19742 0x15dc1fd85fa9cb3) (w 0x29965328b9e87f7 0x149458287b30b31 0x81c5e949d993b2 0x32f60078cbc973f))) (q (q (w 0x17da72dc5830641 0x188c42b4c2d985a 0x1dfc305485390a6 0x21e43c687cf0c46) (w 0xaec6ad824b10fa 0x79242bc2b9047e 0x227c456820500d2 0x39766a288590e96)) (q (w 0x215c70d82710e95 0x39740fc887b10fa 0x24bc28182bb032e 0x215e28687990e56) (w 0x144c4eb86191b81 0x9c443a816b193a 0x1a7c34e85af158e 0x7e43c789870d82)))) (q (q (q (w 0x7dc0d6887b10fa 0xbdc0ab82730a1a 0xb040fb8d7d055e 0x397e102899a993b) (w 0x397c730c74b113d 0xb0464e8d4510b2 0x309242bc92f10ae 0x371c43686190a46)) (q (w 0x210443a85610d82 0x65c0d6887d0e96 0xbdc1398265057e 0x1d842934c9d8582) (w 0xf4461285b70502 0x21b41078561061a 0x16d4574452785a6 0x1942cb84b3064a))) (q (q (w 0x35e41bc8d8f1c0a 0x21d4293888f07a2 0x1e643a4874b1082 0x1e343d8895f135e) (w 0x6b443d887d0a1a 0x35f464e82bb032e 0x75417b4065925e 0xafc64c82ba8a4f)) (q (w 0x7f40328e5d032e 0x14343cc872b10ae 0x10ec4c1892f0a06 0x2372032c9e112ca) (w 0x1922b0c64d0ca2 0x196098812b025e 0x1922dac74b10f9 0xc8c2ac4065826e))))) (q (q (q (q (w 0x19603288128b6f 0x143c23683d11155 0x74417b48578a1a 0x192612c2b9057e) (w 0x74c15d4065827e 0x1960328870993b 0x39760ad858110ed 0x204a731c5810bf5)) (q (w 0x8441854e65840a 0xb5637182d49ccf 0x21e22e6c5cd0b51 0xb4c42346e38ca2) (w 0x30b62c08c2c9cd3 0x1ca735c0b719b1 0x119c6f94073835a 0x1b0434686910c42))) (q (q (w 0x21d40ae89209be7 0x1d84195853f10b2 0x15d443986531bee 0x37cc2ae8d4310ee) (w 0x37ce40983d105a6 0x37cc13b88f315b9 0x1d244d7879f13be 0x143c3cc878d0f26)) (q (w 0x4fc436881307a2 0x29ac42081310a06 0x19609b806512ca 0x25960ec81d51b45) (w 0x21f2535c21f1b05 0x8b46d8406580ca 0x196032886a9b07 0x1ffa041c08303f5)))) (q (q (q (w 0x1944384db1840a 0x37ce236882480cb 0x312a42bc8570a1a 0x312a736c85505fa) (w 0x39b426c88df0556 0x15d443b4c4b90ae 0x8c46164e6f90e6 0x20641e788208463)) (q (w 0x504032482191f2 0x8c6360823080cb 0x21e2738c57d0ab1 0x1b1c45f4e738496) (w 0x39de237882c9ceb 0x143273cc65310e5 0xdb42514e7b8986 0x39f6347868d085a))) (q (q (w 0xfcc2c082330bf5 0x68410c81f69cff 0x1086210882a9d03 0x1ffa2dbc15d0b6d) (w 0xa2c3474e83840e 0x2c6a742c6c10c7a 0x2b0c0ad4e878c66 0x168a744c6c10c66)) (q (w 0x3a0c4284c339866 0x3a3648f85ea9d17 0x27b26b2c2e51ac9 0x2d24f6c15903a6) (w 0x18f41288007036e 0x6da4f6c9ed0dfa 0x32724cbc2b7132e 0x17245fe4c9d85ca)))))))))) (q (q (q (q (w 0x125c2be8b1b0a5a 0x56c1488ac31c22 0x3a3e36086330496 0x1c5fe8e8504a1) (w 0xaec4f681b70b9e 0x208448649ed993a 0x56c5618e3d08ce 0x3a4636082e10d46)) (q (w 0x247c2f48e4310a1 0x27b42e188211022 0x216464e85af1d22 0x21141e88e42923f) (w 0x247a721c88f102e 0x10ec64e8e8f0dc6 0x17e441086ee923f 0x73c37184e30742))) (q (q (w 0xaec5b584bd0866 0x3a4617286af0d56 0x56c62c84671cbd 0x1b045f68e791026) (w 0x2ce416084bd10d6 0x2fb66d2863316d6 0x7f4433863102b5 0x6dc05a82c10ffe)) (q (w 0x18c612880070dc6 0x14340ae8d250f31 0x2d5423385591022 0x168c2978c590afa) (w 0xc6c1d0839d068e 0x12f4219819709c6 0x1abc35582bb02b6 0xe866d288590d82)))) (q (q (q (w 0x204474584c51335 0xe6c62c8b5508ce 0x16941c3852f02b6 0xe8416082af0b52) (w 0x14371843b0c62 0x3a445f68251000e 0x390c42c891f1b4a 0x247c7488bed0dc6)) (q (w 0x17a444c43a190b2 0x1e4c3a489df0612 0x208440885110f32 0xa44233868d0b02) (w 0x16bc351815b1586 0x18c616088590d82 0x208440883091321 0x15742c0874913be))) (w 0x143434687990f26 0x56c25e846701de 0x1b043198b391d12 0xef90b2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,370242004494155684002153376734995344924686),(7,516155),(8,6125540258811087567217190901202984),(24,12952805469),(25,8265100726655300206736),(28,9187586552976301555849),(29,313095504809186272934324138565507451306119),(33,32039633624114613744893979),(41,15717511525130361974661126),(42,9150454358653925695640),(47,135804249186367),(50,76170591781472191394857047),(54,842269899086766219),(57,8670811983992216232071),(65,932341341542989959),(79,2596433187516747244206932137533518),(87,846779546229465235),(90,103366643761299),(95,5760432126539666074735619711574022),(96,7707932217884106608949100592988220),(119,104090668726985454693845608096686178545970957388589973527245340732),(122,2015439),(130,10537361542),(141,37783101309053563100954672),(142,279803768429039432424491483185),(169,222104838832168),(183,623980117333645621126086623388),(188,13282196230454150496295),(192,130870057148278909912268808),(199,1117015867454570648),(201,102816485294234),(217,8707921672960638042284),(221,8633945522390900760714),(222,67102319806658480809656383),(225,1085497268139139241),(226,47189460052425859839010432891090083866),(230,8458044611512789030347667310616593),(248,14429921343),(262,12618117945200002408470),(263,37782916796574629567627293),(265,8377246771559326952918888156430423),(276,106114953126033),(280,623997044324437721575413088425),(284,1080969475564880016),(285,1121531561641844793),(290,1378133375638200343),(291,4206091864026900660242),(295,116010960453811),(299,1139516821147680944),(300,7545972485668620737230982064275538),(302,1108019662846050418),(303,114859759342597481028894773),(312,56523739179593322934091839),(322,102265051635847),(323,106115288629401),(326,119311441690777),(331,13023932804574365761586),(333,136351858401432),(338,94904624722236330264117295),(339,38689980082640883326271514),(341,9298086833846011830353),(346,549707643727137084852950614150),(358,1094478076094660755),(359,11806492703664504217625),(362,37478951172067865624117276),(378,1581072),(380,5050916748228279694519476251271227),(382,7600761199081552486428),(383,1801475039548620846),(395,9076770979996071747719),(396,179775788908616),(404,31133049962386081989083142),(409,56831109177520624359330127009915977800),(411,9335092956520846581959),(413,8929264585249633525961),(424,279798327856941718981478326286),(428,1585329197751697487),(430,15238060008475365785638),(437,132505379938511),(447,34156139337734042256015377),(458,309514329740854961845161033757),(460,128452353245149422426865676),(464,852710757257265678582893598190310882058558280660244903898148395212862),(467,135805190013017),(499,116562259992721),(509,1085494517279621265),(510,1067481219825541326),(515,72846267097939447437975686),(518,4243124979158011674630),(527,7545972485668620737230982064013362),(528,136349642924089),(530,127243722573444371188432916),(531,842274846687944858),(551,1121530463943221474),(552,135796196319257),(554,299617156988168737889093877807),(578,3481903),(583,1013426478418354376),(586,123709622419609),(592,1112498519569260690),(594,128108541042831),(596,1121529913046163637),(623,139103053611165),(626,138553499295900),(627,3023201),(628,138553297805468),(642,37782510927659966860320816),(649,309519165923789313520106438673),(655,139104932995265),(659,9298023808193999020188),(666,79170139185167),(667,9187586561223779950761),(670,1040428282691272873),(676,106115557187752),(677,554662729721712285920464666768),(688,136355683164247),(692,8744765612167649624208),(695,62481017786297585044886326282075963464),(697,7302553858654858209397898622861382),(708,75264709168105197135134887),(710,74962477695182193261084838),(723,8670987647470515396778),(725,1139547611231772898),(730,1134971983793684542),(731,1108013067184693287),(734,33853944816845430664527933),(742,1058458625931321514),(745,9187564032779745624237),(747,1080994218401956011),(749,9298240006267967209642),(753,21270102396308700823427805779769933880),(754,4169450606599229603919),(767,37783322706006295624245277),(768,896306371691534365523446489162),(769,4746653366775841281546916946067590),(772,9076883581533171556518),(790,316947410253463010211015614486),(792,12706380455346170947896069585253884053155460333557967359819838),(800,9150688575525389566132),(801,626472622208523650349258932396),(823,911162559004888571988586995760),(836,131957033476281),(863,1909596618668884030),(876,213856219643910),(877,69521425946094037854437510),(878,1892567),(879,218254266155014),(880,213308745809960),(881,16241320023),(882,222652312666118),(883,76473745677191467822153941),(884,224853617901608),(885,309521584070576447955929595929),(886,3023169),(887,38689980096170376120893502),(888,3547451),(889,2596457948433337590067968986439740),(890,70729023428980979902275750),(891,3219725),(893,3481873),(894,9335151511563211866284),(895,3547409),(896,3186967),(897,3350807),(898,3547417),(901,3514653),(902,3547421),(903,126034796753829742013726740),(904,33853797224871843798024232),(905,1139543212648366288),(906,1945625415687847998),(907,1139547611231617208),(908,3186983),(909,1049437680969285774),(910,3350823),(911,3187015),(912,222656742391880),(913,38688024574640084908064782),(915,1753183),(916,1906744597028558015456429025345550),(917,3547439),(918,1099002567986659442),(920,3383611),(921,3416379),(922,2842939),(923,569519521350402341061121892486),(924,9113623928597871190151),(925,130307833077937),(926,1585384724699553872),(932,3547457),(933,563014831117631550),(934,28110329535414450065129478),(935,299615645461932319828600889361),(936,299612622962915841421137805391),(937,224306009833544),(938,121510599155912),(939,128655343083563),(940,1139547611365736648),(941,109412615340170),(942,76473745650166570851860680),(943,9335174027361386070216),(944,12322906983028797079631),(945,12802463769505168965646),(948,3481935),(949,3514703),(951,623996742093032377856596467912),(952,623996742093032377856596476104),(953,29319698108434588064948238),(955,626471413208682846405227020459),(957,3514711),(959,14966218835),(960,3416411),(963,3514715),(965,103916265373864),(970,1139544861982859477),(971,96718788228421268221132829),(974,792729752087707787),(975,3383655),(976,264950301862821598836293976102),(977,3449191),(978,3481959),(979,2454451367623817491130021256298518),(983,36271648864101102483046444),(984,3383659),(985,3416427),(987,1085497266528559277),(992,36573880323514957748928556),(994,1121531561172869304),(995,3088753),(996,9335115473968086614172),(997,1053958323832209555),(998,6936818041062713122950),(999,3383667),(1000,35063091988392191936053318),(1001,292188912363356153665662107722),(1006,8670987641421523443850),(1009,1445725857049722942),(1011,2596457950851595156754838317662264),(1012,968358591810584710),(1013,132504104632497),(1014,78621591609390),(1015,96764540330089),(1016,15503966322),(1018,37783396492988639789695036),(1019,34760417739564374207053838),(1020,102816753819802),(1022,37783101309038718083112977),(1023,38689980082643632306749488),(1024,1062978719843991756),(1025,316950433342874385868051415102),(1026,1891582220159402046),(1027,76473708761179823231574216),(1028,38689869442724232757370942),(1029,1108019114164330709),(1032,8855301942176215605295),(1040,1080977169931051089),(1048,1117015867252736089),(1049,1117015863091470423),(1065,9298248970029465772060),(1067,7140022261009866486806498192883799),(1069,105565599940671),(1070,255044967790932805512935759894),(1072,8264925050529462878257),(1075,1080959577744744497),(1092,8929061886975671803965),(1104,122609908498510),(1106,27808319472989616575340558),(1107,60147527928089909834366990),(1108,8929070911222122234002),(1111,103371422682229364935557142),(1112,135797739929686),(1114,1089988765688979542),(1136,12322934001327489499206),(1137,14832836817),(1138,999912930287362190),(1139,136354878636151),(1140,1540294300385599510),(1141,2941249),(1142,37783285717932660425621533),(1143,136349643186265),(1144,3449209),(1145,12416393279),(1146,1094503917638443206),(1147,2892079),(1148,1080977166776803345),(1149,106390195037559124554014793),(1150,36574286124867380446748728),(1151,1108019114164265138),(1152,2596448046424512636449281830158392),(1153,13872496542763753201752),(1154,83022926962826),(1155,1860057022767808574),(1156,316949224417054763541892415544),(1157,1589841045125578814),(1158,38689980096170375852458046),(1159,8855473062466563088465),(1160,95668787273871),(1161,36574286196931022201487422),(1162,74962477695182193261347014),(1163,9076888074136608956617),(1164,609133602681357535295078711442),(1165,134702725243050),(1166,8191331766408306016398),(1168,1058448728514674830),(1169,2535581007247054731934273276076046),(1170,96718788444595699803684911),(1171,1080949679992873053),(1172,1927611017178366014),(1173,12987016787982040104977),(1174,12482781247),(1175,16643973207),(1176,16644751479),(1177,16644882551),(1178,91282532736386614472073230),(1179,34760417739564374207053850),(1180,8356652372349728772538716756885552),(1181,1094477525801844870),(1182,72846340956976084891861126),(1183,1085496714558021771),(1184,3579028678956000976922),(1185,139104596893867),(1186,2629947),(1187,1139543212648317130),(1188,3121505),(1189,15503966423),(1190,80273946492974),(1191,9076897096180008984790),(1192,11806492703664504176669),(1193,3514721),(1194,2892097),(1195,4612122911576070512688),(1196,1008927826257715356),(1197,1040450275608510671),(1198,37783396492972694857711645),(1199,3383643),(1200,2892123),(1201,1008911882130563130),(1202,1121528813870096557),(1203,38690238400127002747559965),(1204,2596388618047743710802222327922717),(1205,3099395317540793450536),(1206,1013426478418354380),(1207,1040449725382910154),(1208,139103322218696),(1209,299617157098781635692355616824),(1210,1835103),(1211,3449175),(1212,3383639),(1213,3088727),(1214,3033010246829383721678415545872637485698392070),(1215,8634116676221453066444),(1216,136353803935833),(1217,136354475982937),(1218,2892119),(1219,3416445),(1220,128105185640615),(1221,106114953126063),(1222,113811266068650),(1223,213310893555784),(1225,9187573042176412975271),(1226,1139516821147631770),(1227,8633923006042299809964),(1228,12550627462),(1230,1058448728581857446),(1231,999901933358727307),(1232,105562713473087),(1233,1062978718233223343),(1234,113811198787734),(1235,1085473625686343855),(1236,1139547611231699122),(1237,16510623951),(1238,12987084341976316436560),(1239,3383631),(1240,2892111),(1241,38689980082658477055918106),(1242,35666558697446786059517978),(1243,1058470171071824010),(1244,626472924550663521501164847320),(1245,626472924587557005250336063672),(1246,9298280537558256320614),(1247,1139547611231748312),(1248,136352327802993),(1249,136354475802753),(1250,9076883578782177681577),(1251,16644833409),(1252,1008923977161121878),(1253,15033958529),(1254,15033442369),(1255,1134992872366907451),(1256,8486340029205837258813),(1257,1914089222441812010),(1258,932347939015483531),(1259,9150670557827942449320),(1260,40213487625096297235249313465680511018),(1261,132505715417264),(1262,594278926894212714844285698190),(1263,3481969),(1264,138553498763357),(1265,129206173802669),(1266,1080987070167130256),(1267,8523395675534191083655),(1268,1103511113872875695),(1269,96718788228421268019732497),(1270,2821383229065531465106991420649186336038928537),(1271,1089974476467503274),(1272,3449203),(1273,70730351734181270345859210),(1274,1990871),(1275,9298244509318241452204),(1276,76171219020309195453202601),(1277,8634076139976448901318),(1278,623996742093032377855052742828),(1279,136352328261805),(1280,7084382987553988771984),(1281,9298248963432396005392),(1282,37783211921949166332772408),(1283,8191322756459936202887),(1284,124524082331790107717861432),(1285,16712130646),(1286,98967926169768),(1287,15200693613227263098936),(1288,8633918497494601515146),(1289,25390246229606303950520329),(1290,1918659564040838266886),(1291,113643749955256794804297784),(1292,15385116046009188368434),(1293,1117028512710705267),(1294,16576823382),(1295,117657945956491),(1296,8191318223719895253131),(1297,135803042070695),(1298,8191291231259122057351),(1299,8633913992245169733770),(1300,122056125636623),(1301,8191291231262544846987),(1302,129207784136843),(1303,82209907568657337390530567),(1304,129207784038539),(1305,930969599633477187580793126968),(1306,1139543212648317098),(1307,139104060407925),(1308,136347831410803),(1309,435603470956614993225384529360389971361848),(1310,8855446014478036377617),(1311,1058448728581857422),(1312,1139544862318485724),(1313,11142585555746422120462),(1314,11745247375),(1315,16712130787),(1316,1117027414004408500),(1317,3481963),(1318,139104060407989),(1319,130303873360014),(1320,103915594293390),(1321,1139531663749259406),(1322,96218677321870),(1323,1035924132972388494),(1324,9335169527061703000269),(1325,102816753819818),(1326,1085489569880154247),(1327,134706416214162),(1328,76171219020329538498928782),(1329,10268893322),(1330,76473450484245341574242449),(1331,8892330556458291241158),(1332,517291676324204091736989631280761314967640),(1333,96218610016391),(1334,1085491220020134095),(1335,1139544860908855483),(1336,13577871088677286715472),(1337,569517102945257209550647640198),(1338,1080943079768596527),(1339,113643491664804369251631160),(1340,14020088508102268911676),(1341,113810661916807),(1342,14899101782),(1343,9076811512392650924182),(1344,13577366650333239574576),(1345,7084252354570109820987),(1346,316948316837138239643833458717),(1347,114363102478511),(1348,1085485721589465289),(1349,8855301946026721869968),(1350,9150670557827942711496),(1351,123709622509772),(1352,9076766471994505019527),(1353,136904298930380),(1354,133053592002706),(1355,8929066403223441719442),(1356,1089973925570625682),(1357,121510196502728),(1358,76171514222288910174322900),(1359,930969599633477189228986564633),(1360,1085496717980852429),(1361,129204361674891),(1362,1914089222441615402),(1363,9335151511563212128460),(1364,1013427574037168262),(1365,123709286916303),(1366,3579064707753019940890),(1367,1687647),(1368,101716906614956),(1369,132506252378321),(1370,869297544030929050),(1371,139104060407869),(1372,139104060383445),(1373,35667554844147513291227158),(1374,977398780709625990),(1375,103366643826845),(1376,792729753094414482),(1377,1121531563521802409),(1378,37783396492988639521259576),(1379,38689980096170376120959038),(1380,76473745668184818726019297),(1381,38689980141205272211873854),(1382,4612217496515235102782),(1383,84629271881429188815798289),(1384,16577749207),(1385,3099408829990284967942),(1386,1108012515953549478),(1387,75264709082526907604025494),(1388,139104597278893),(1389,130304812941480),(1390,11806479192865823457309),(1391,1135037413930541228),(1392,1139516821147631786),(1393,13356005721448725102666),(1394,1121528813870252208),(1395,316948316947800696835816341526),(1396,3210107309380807507974),(1397,1121530463204991160),(1398,62480206769714182103831387148665733145),(1399,32342381659918725506744362),(1400,3948044635120364806186),(1401,1040449725517127830),(1402,1558314197057093658),(1403,999913480378343563),(1404,1008891537675518010),(1405,4722803382616941281306),(1406,292188912363311110522160169034),(1407,1139539913509298381),(1408,1108009767241400434),(1409,38689205292379186219532358),(1410,1873567821649920062),(1411,8670987639222433071242),(1412,316950433342788809778147082269),(1413,26297235985448724523532298),(1414,75264709168105747360973009),(1415,68010268671546610569822342),(1416,1094478076094881962),(1417,316948316837003123408071114778),(1418,1058459725509836934),(1419,609136020754362200886062203080),(1420,999913480378728583),(1421,9076897096180008927444),(1422,8191286724910916944007),(1423,69521425946094587946287304),(1424,111225898279994891749154864),(1425,75264635363109005894017224),(1426,1062946274519146513),(1427,1035929630933377194),(1428,8744770122914773762248),(1429,1630433364417462314),(1430,1121523315976634537),(1431,101716839465128),(1432,9187586561771723751605),(1433,74357498236005668575887560),(1434,129207784546474),(1435,1121530463808970968),(1436,1139547611231781084),(1437,34156139337730742043402257),(1438,129758143275051),(1439,76473745663680668939780273),(1440,71032878404550149388493005),(1441,71032878418060948539039944),(1442,9298240006267967250602),(1443,2596440612436530886939045735743510),(1444,299617157098853710880727302224),(1445,32342344757416230731784206),(1446,3210107311030276784134),(1447,5030646720749015262805150339236008),(1448,98416425255046),(1449,1040455773166624934),(1450,1121528814205984976),(1451,118207835979918),(1452,105561236906009),(1453,1053937981860438159),(1454,1842029975445053484),(1455,334878227961161274750940177612804672946202),(1456,1121524415823511724),(1457,8265069165717538734161),(1458,1139540462862344379),(1459,5132046386646391757549858316468368),(1460,100949106390483070995275783),(1461,1139547611231781052),(1462,15975456864323064266808),(1463,34760565385583354886938703),(1464,136902151184556),(1465,16712098014),(1466,569519521350406864456052703371),(1467,4746653366775841286068112920764616),(1468,579425459811504063240736440520),(1469,63145348290971402350547985948245188637),(1470,129207784521837),(1471,1139544860908806301),(1472,9298240006267967611082),(1473,37783396492985339442823197),(1474,3210111814629904146450),(1475,198463056855046),(1476,9335137998015013961932),(1477,2974039),(1478,34760602292582300919717967),(1479,111225787599529900205940815),(1480,14020088512500852293692),(1481,616568497394396775895111680200),(1482,316946806048744554688426737712),(1483,1139543212648267957),(1484,9076798001593969664135),(1485,1062978719844114637),(1486,1108004270019068057),(1487,37783285803516996465680431),(1488,37480832969660159670714408),(1489,9335169527061367455961),(1490,114852675792886373922201692),(1491,8670969628123867496587),(1492,1058470170803527855),(1493,132506990485703),(1494,132506990485680),(1495,846851936530965895563809734663),(1496,1094504467595583690),(1497,9335160520411197169845),(1498,34759864332731415863484442),(1499,614092919658015431038439407794),(1500,116009685147786),(1501,316950433269001833483577524284),(1502,11879637135),(1503,134702188298408),(1504,3579064712151066451994),(1505,9076892583233458749586),(1506,8191291231260732743815),(1507,76473192009122789901680778),(1508,1139516821147566234),(1509,132506990739537),(1510,1040453574210543751),(1511,1139543212648243401),(1512,15200693613227263066160),(1513,4612217494864826687536),(1514,9076843046387410387112),(1515,12618090917005236035663),(1516,16309346526),(1517,1058452027854921882),(1518,9298244509318174744777),(1519,76473487400253687496032457),(1520,1139514622124392616),(1521,139100906021032),(1522,74357129233564151586283658),(1523,74357461319992925412966534),(1524,71032878404550149320851595),(1525,1139544862318362829),(1527,16711999710),(1528,74357129233564152391352454),(1529,9187523510829668040878),(1530,9187586567821520969938),(1531,132505379938449),(1532,136903762043084),(1533,74357498236005668777279694),(1534,136903761952921),(1535,76171514222288910778302665),(1536,136901614207129),(1537,96718788498638895332155448),(1538,136349576077401),(1539,1139539913106481325),(1540,1139547609687875765),(1541,76171514222288909100523721),(1542,316948317648898574874971881534),(1543,1108012515214565475),(1544,134706416558269),(1545,1139539913106366621),(1546,9187586561773535633577),(1547,76473745677192017913512105),(1548,1139544861982597307),(1549,7084346957107501006992),(1550,9335137998015416770772),(1551,13355929156955920621615),(1552,1630361895557521450),(1553,139104597016685),(1554,76169411027718040785748122),(1555,1058449279075877039),(1556,9187586567820447015093),(1557,1139544862318100653),(1558,623997044508986222157462077609),(1559,1044962122311327951),(1560,69521425959608685430431946),(1561,8707921672962383143112),(1562,9187564043225576104141),(1563,8670969628123868012742),(1564,102266997989527),(1565,1139543212648243404),(1566,1085495067505270953),(1567,1094477525197996179),(1568,5132061245554157059709219137339530),(1569,1630397080533745738),(1570,76473745677178271937659064),(1571,61479310120984488912296079435240144968),(1572,13614273640482575417424),(1573,58491143595836943550005854831098183767),(1574,9187564043226314031272),(1575,133055471313042),(1576,8523368657784717525126),(1577,74962477695182193261486278),(1578,134702590951592),(1579,292188609504648890661361565718),(1580,1121523315305160857),(1581,15089981623587278520360),(1582,8671010152272834715817),(1583,316946806048821131826755403793),(1584,8191291231262477500551),(1585,15975159617400802197518),(1586,1540294300385599558),(1587,111225898316026437949849648),(1588,8966090515553747280019),(1589,35666706271399375735930902),(1590,232760535409900007227272806426),(1591,9335137990867584409801),(1592,1121529362552316105),(1593,851283145991192733),(1594,9335174032858675609781),(1595,1139547609687883957),(1596,76473745677193667248193745),(1597,32342566118349514568499279),(1598,1139544311153000629),(1599,1139544312226742453),(1600,9113745542284175786150),(1601,316948316837003123958430908442),(1602,8892375600151817486536),(1603,36574359911844775065157694),(1604,1121520016837714127),(1605,9187586561773535764649),(1606,76473745654662473696542925),(1607,1139544858761240749),(1608,9298023808193931870364),(1609,76171514204268461733347497),(1610,623997044508990752148120076468),(1611,15704121419),(1612,9298023808193931911324),(1613,12765570287955020832797),(1614,1139541010403401882),(1615,1108019663920054386),(1616,103916398977117),(1617,1286160),(1618,229392),(1619,1094503917571096746),(1620,1058448728716075162),(1621,114852675792881974466011165),(1622,1058448728715903115),(1623,6510321680),(1624,117654254460953),(1625,83022993694809),(1626,851283145454321821),(1627,103916399558813),(1628,11806479223652350410805),(1629,1819489987075645487),(1630,15237587128865224638523),(1631,609139647531816538974129930386),(1632,4722803380417514938394),(1633,1108019114164297941),(1634,810744151738237070),(1635,792729752825897095),(1636,9335137998014611202235),(1637,132502896590993),(1638,1058449279075868826),(1639,1094503917571219669),(1640,72846377854976078946623630),(1641,1085463729074946190),(1642,8892375575410322546830),(1643,8191286724913870004363),(1644,119311374639250),(1645,1035924132972314758),(1646,8671005638774582501510),(1647,1108009767711449202),(1648,1139544860908757171),(1649,113257281757265),(1650,10470006877),(1651,122060355068103),(1652,1585390228499013712),(1653,129754989305885),(1654,1139544860908757149),(1655,1085463728604979342),(1656,9076843046387410395305),(1657,114912791191690),(1658,999913480378695855),(1659,1112503471062958255),(1660,1058448729185837225),(1661,36574359911844774796722238),(1662,8892389116999019921579),(1663,131955220553809),(1664,70730646787495461475434630),(1665,614092919657974896442769817778),(1666,1085466478122492076),(1667,38689205319407381657567306),(1668,1053956125547159690),(1669,609136020754357694537386868879),(1670,1089973925906169995),(1671,72846045570359781437407376),(1672,968388282986913931),(1673,67707557569739948162424879),(1674,8929093429219252453522),(1675,9076838535089524097190),(1676,9003105586046356021395),(1677,8523413693780991524998),(1678,31131758528153741401669642),(1679,9335151502765642449052),(1680,12323478996806791725070),(1681,1121531563520893017),(1683,9076843046386672459942),(1684,9187586568370605498520),(1685,1108012517093924999),(1686,119311173255368),(1687,9187586566722344992934),(1688,1139543211641372845),(1689,127007553347719),(1690,2015327),(1691,1139531665762648237),(1692,316948316837016635856824696861),(1693,1049465171377447046),(1694,1035947225669755014),(1695,111829992268435379989569586),(1696,1121528814205796553),(1697,111225898279992691517825041),(1698,12886327359),(1699,8264843975289668640829),(1700,106390195055573523063570461),(1701,9187586568371679142057),(1702,1085496717980590253),(1703,16577781874),(1704,846779546095444138),(1705,846779546095444141),(1706,76473708765689468830515373),(1707,103366643761291),(1708,9335169527061367193780),(1709,842272098110234792),(1710,9150287705671201398812),(1711,1085495068646342832),(1712,999901931882307726),(1713,32342344698860637201317905),(1714,1139541010403442861),(1715,1135041812513841332),(1716,9076892588182670459046),(1717,2015447),(1718,2040023),(1719,101716571013289),(1720,12886425663),(1721,9003105606939358675099),(1722,9335142475223274987690),(1723,121510397894802),(1724,32342344698860637201244174),(1725,9335169526511208620205),(1726,842269349196808334),(1727,74357461319972032611500170),(1728,10469777501),(1729,1121528812594897041),(1730,96768768688274),(1731,103361408639005),(1732,15237433987234829778958),(1733,9335137998015349260457),(1734,96768768532615),(1735,12322906978080524984390),(1736,316948316837003117360555835430),(1737,16309272791),(1738,130304208887976),(1739,833262699832221838),(1740,1085466478122492072),(1741,132503232192687),(1742,1139540462124204220),(1743,1053944579802652841),(1744,111225898316026438285582384),(1745,1121528814205984944),(1746,1139547610761617589),(1747,9335174003719671251113),(1748,8892344075504718643412),(1749,1139544862318485692),(1750,9335151512112900833489),(1751,12765628835850359529498),(1752,316948316837016635856891797521),(1753,1094503917571219657),(1754,9187586561224450891945),(1755,74357498236005666092597415),(1756,1139547611231772903),(1757,1040427732398391434),(1758,139104060145757),(1759,1581152),(1760,9298249016208954138736),(1761,136349643120727),(1762,2015457),(1763,136355683213429),(1764,7896134288640320413774),(1765,1139516820946280621),(1766,96768768655499),(1767,128104850071694),(1768,8634076139426289926282),(1769,1121502422705234089),(1770,9298280541963685331113),(1771,102816149790859),(1772,846779546430816403),(1773,103366643851411),(1774,1121531011081502901),(1775,114857103538391818492018780),(1776,74357498204473872100819033),(1777,8634098642579275219111),(1778,1058473471284658290),(1779,113259361722383),(1780,136353804386393),(1781,1008925627905581208),(1782,15033442429),(1783,1121528814205788361),(1784,11806353092076257116216),(1785,9150233632238566301712),(1786,15237587128864620601406),(1787,100949106403997718168330257),(1788,135804921208999),(1789,128656552321179),(1790,37783211921949166332739613),(1791,5111627768877078370798842954579997),(1792,7453326875124634099821),(1793,34760196378635488618323994),(1794,100948516031621766676881415),(1795,79172421296209),(1796,1008919573410086987),(1797,1139513522210095258),(1798,1523775),(1799,1139516821281865896),(1800,1139547611231748280),(1801,96718788444595699803717679),(1802,1103505066894467201),(1803,136355549028417),(1804,100949106390486919353589774),(1805,792729753027199111),(1806,1824026575072108616),(1807,96718530118121073832067097),(1808,98967926202513),(1809,1837537373954220104),(1810,614092617278932527195276755086),(1811,37783101309056310873382959),(1812,1058442681200525451),(1813,74357461319992925412966543),(1814,1121530463808970936),(1815,75264709163598848795730089),(1816,122055858176027),(1817,579425760714622238660811366566),(1818,963885233048445062),(1819,1085473625216540847),(1820,8302034753247350784207),(1821,12765583799853414572061),(1822,76473745677192018047344793),(1823,9187564039926839845040),(1824,1139547611231649980),(1825,34231515500386303157437163051579605054),(1826,38689980096170375315415069),(1827,1085489020795486384),(1828,1139543212782420168),(1829,9335174032310597722319),(1830,1139543212648169648),(1831,139104060121269),(1832,111829992263927382047080498),(1833,9335137998563628777648),(1834,1139543212715114672),(1835,9335174031207529119901),(1836,13429788193594314154028),(1837,1085495617529675945),(1838,1121524412400894064),(1840,76169410716924030724079678),(1841,1121528812326486185),(1842,79169199677487),(1843,96718788228421268019683345),(1844,7600761188634916823101),(1845,119311374639259),(1846,58491062362196453627813100680183996444),(1847,136904834941030),(1848,9187586561222571794598),(1849,102816485367922),(1850,1080987064529297504),(1851,7084234324780115484736),(1852,15436013655),(1853,12987084357369814827096),(1854,616568497505045712391198146712),(1855,1121528812259319953),(1856,842269349196734606),(1857,316948317538123516696450269231),(1858,9335174020214291865753),(1859,76473745677193116821143764),(1862,316948317538168568636850552880),(1863,42041886288399769922237171537580228761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567254,get4 s2567254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x247e10280690e45 0x2b2a4c8cdb11031 0x208c40f84c50812 0x3932411cdb1101e) (w 0x1bbc0fe8867078a 0x247c40784c50ffe 0x390c42c89911046 0x65c31880ef0dc6)) (q (w 0x382c15f82c105ca 0x19428183a10572 0x21c409f812b026e 0x18ec72985d281df) (w 0x327415d8c2b039e 0xb844f643a185ca 0x3a3c71e85c302b6 0x142a318c3a10d82))) (q (q (w 0x18842338409052e 0x384434686911136 0x36940ad82910b02 0x10ec360823f0c62) (w 0x23dc28546318742 0x1a440fe846703ca 0xa4471e85810bee 0x382c15f815b032e)) (q (w 0x1a426283a10c62 0x205c422889907a2 0x1b0436b86d3111e 0x4fc43886b310b2) (w 0x19428181370256 0xb94698406581de 0x215c2628e6c81df 0xc221d0c92f1216)))) (q (q (q (w 0x270c1d0450b9cca 0x140c09b813f10e2 0x12f455b406580ca 0x18c61038b208743) (w 0x208e4478069102d 0xd62032cd4500c9 0x209a273c63109ce 0xb4c46d48578986)) (q (w 0x1b643dd48f790a2 0x242e280886e8f77 0x134c3a9406580ca 0x8144b444d389ae) (w 0x21b4409884107a2 0x140c4348859026e 0x2734438806510b6 0xa9a032c86b027e))) (q (q (w 0x255c43e44d7847e 0x255e7298e4c90b7 0x1aba4b4c5750d21 0xe4c2de49918b86) (w 0x1a3a1c9c6990d3a 0x160434845bd9bba 0xbc42708d368d3b 0x255e2e189569337)) (q (w 0x27b62e582f116d5 0x155255bc6d51d05 0x2c863608191030a 0x40636f87070201) (w 0x1b0471540a5814a 0x1ab42ce894e8dbf 0x22da383c6c10d56 0x12d22b0c561116a))))) (q (q (q (q (w 0x1a7245ac4b7081a 0x1a3a34ec6c10522 0x21ba45bc28b0c6e 0x1b5c69c4bed9cf2) (w 0x3496281886c993b 0x34c62fb81d913ed 0x1b9269cc4c311a9 0x30ca07fc0fd01fe)) (q (w 0x112a619c3210b92 0xca632984490652 0x2d526d8c4c51089 0x6345064ddd8b9e) (w 0x38f632788729c57 0xbac6aa4e4390f2 0x397e2928c209ca7 0x39b615c82d902b5))) (q (q (w 0x3a0e0ac82e90df9 0x1b0413282730c31 0x1b4c36488da8c33 0x221c0ce88d09d13) (w 0x1960a08064910f 0x206c5b180691245 0x56411b49239146 0x1b4c43b4e8b82ae)) (q (w 0x3a462928c1e9d1f 0x3a4e0ac86390df9 0x22aa74ace7d0d59 0x203274bc82f08fe) (w 0x3a5c1e8882508fe 0x2ec274bc50d0a1e 0x237a5d8cca703a6 0xaaa653c83d08fe)))) (q (q (q (w 0x3a66288850d0986 0x3a6e74b84c3194d 0x20f641e846f1171 0x128a74cce9b1d31) (w 0x384438b8cc30b0a 0x330e0ac8e528b0b 0x2432729c5c30365 0x16c04d4e9b879e)) (q (w 0x3a7618f84aa80b7 0x3a7e324864b1195 0x2452750c64f11b9 0xcee19e8c530676) (w 0x233674f8ea11199 0x24563c683d11b11 0x2822629c33d08c5 0x323c37e4a09920e))) (q (q (w 0x16263198588991f 0x24726c4c55f1411 0x15e44fb491d867a 0x8de0eb82369d3f) (w 0x157c1f082090bd5 0x192c2af8e8c9d43 0x3a8e1048c5e9d1b 0xbf2401c5b11005)) (q (w 0x22ca752c2ab09b2 0x2122753c83908de 0x2122754c84d0ca6 0xc82424c82908de) (w 0x1ec09a4eab8872 0x37ee1ce8dfa9d5b 0x2972032c4eb00c9 0x76c4084a5d8a06)))))) (q (q (q (q (q (w 0x14de32b85369023 0xaa2757c1411a89 0x3c15642a9801e 0xbfe00782fe855b) (w 0x386267ac50319e9 0x13d46c744f789ee 0x350e36a8d429b1f 0x38ba70cc4ed1c75)) (q (w 0x147c6614e2f8cae 0x17fe00785fe9987 0x2ba55dc6511575 0x193454f40af8162) (w 0x324e0ab8c92953f 0x23ea492c6d51249 0x1b346d044f189e2 0x27ae17d89ea91f7))) (q (q (w 0x3a8248ec4ff1239 0x192c22a4da18d9a 0x1416007850488ab 0x31b2325c1591aa9) (w 0xc7471f4c6d801e 0x162632a85889aab 0x84a589c00f1625 0x1b3c480421389e6)) (q (w 0x315e3288c569203 0x317a49ac00f1269 0x3c6414c5f8da6 0x13b6276862c9907) (w 0x2b1a316c00f16f5 0x147c1184b7b8d92 0x13be2778c4a8463 0x180a491c00f1245)))) (q (q (q (w 0x13cc19446038a06 0xcee27f833a8653 0x2492614c6551851 0x1b3c278492585f6) (w 0x312e27a8dae89e3 0x302a152c00f0549 0x1b543184c0b86ce 0x315e2798c568c63)) (q (w 0x22d2273c6d509cd 0x197c19d44f589ea 0x22d61e883ae8677 0x32fa019c31d0065) (w 0x203a5cccb990046 0x3ec6604cbf898a 0x36be2d888bc9983 0x230446289e10fe9))) (q (q (w 0x7642ed4e3b9186 0x38fe07d884c8bb7 0x1f1e47d87c71205 0x22e21efc3df0e41) (w 0x22fa45cc8c508da 0xf8442b490390c2 0xf7e1ec83de9d43 0xefa6aecd5d1095)) (q (w 0x248c45e4eb183d6 0x308c47d49239106 0x1bd637a81f29847 0x13141ac89611895) (w 0xa0c22a496181f6 0x3ad62618bba9d67 0x13b275bc3cf1b1d 0xb043914eb9898a))))) (q (q (q (q (w 0x1c8e15f82b9032e 0x17aa75dc7491249 0x19a475d4c499892 0x81c2888c490f32) (w 0x17ac37689248cd3 0x24e448386670cd6 0xb143744667840e 0x24e61af83488cd7)) (q (w 0x1f8e17d87e313d5 0x28aa595c1971655 0x10247284a2b809e 0x399e1408e669ca3) (w 0x192a403c8070641 0x3aee7298a3503a2 0xef418d839f1519 0xf944034ebd93f6))) (q (q (w 0x1cfc51d4ebf863e 0x7447294a3b920e 0x188c5dd4ec1946a 0x33861348ce09777) (w 0x3c61b0836501e1 0x1b6a1b2c36b0779 0x226a022c04d008a 0x225c44a887f1d22)) (q (w 0x25164a282a89d23 0x145cc4ec392a2 0x1af46ff88429733 0x37fc4e78a049bff) (w 0x157c1418b949bff 0x1482762c6bd0d6a 0x25d42758ec792e2 0x161c01a836e9d93)))) (q (q (q (w 0x1af41418dfe806b 0x245e24389169bff 0x201a765c1f710b1 0xfbc2448481090e) (w 0x2a341d287709d9b 0x16a767cebd066a 0x6b411a405b845a 0xfbc7668ec89da3)) (q (w 0x1ec5d34ed392ea 0x2e5610a8b94974f 0x25fc1cf8bbd0bf1 0x2ef64b78b53123a) (w 0x2a3a76ac381151d 0x3b544b78a8d0b8a 0xcea76bca6d090e 0x31425dec531177a))) (q (q (w 0x314618b896f070a 0x3b3c4b7839d12fd 0x3b3e19a897092ff 0x1f9e35c86b50fcd) (w 0x25ca76cca9b1701 0x20ac6e382d316b2 0x1af443e887b1082 0x524435813d0d72)) (q (w 0x5244ba497392ea 0x3b6e239882e96b3 0x234a76ec65d1a69 0x188c5018dc10ffa) (w 0x157c3f347fd90a6 0x23dc427884d0b62 0x1af43fe8a0505a6 0x12f44bf833b10fa))))))) (q (q (q (q (q (q (w 0x51c09e853109d6 0x50c0a4886b0842 0x3b744b9433b92ea 0x148423389750286) (w 0x2abc4ba84eb0676 0x54a19dc87b1dba 0x285c3138721039a 0x232c431856b0ada)) (q (w 0x29dc33b884d103a 0x1d043a188f10cea 0x1af435a88670616 0x42c68041cd8d72) (w 0xcfc2298009134a 0x15ae0428cf51a22 0x20dc4638eb310c9 0x21dc2b5887b039a))) (q (q (w 0xe344358ed30842 0x4f40a38149177a 0x119c2458481151e 0x3b7455789751d92) (w 0x197c62841cd8676 0x2e9c18b8bf08677 0x167c66d456b89d6 0x21467a8a87067e)) (q (w 0x209c6fe880e8adb 0x117a33ac6bd1406 0x1ae6275833f01b6 0x261c3f3cddf10f9) (w 0x15b442c89eb0e82 0xcec35a8a8d0b5e 0x10845578ec90cea 0x12f409e81470286)))) (q (q (q (w 0x21ac27589750a42 0x15b60e68edd16b2 0x25d42908ed90ad5 0x3b24275833b0a5e) (w 0x21f46e38dfe8ad7 0x4f40428cdb035a 0x210233ac86b12ea 0x219c43e8a1d12ba)) (q (w 0x2e0454d86b90cea 0x10ec35e856d0ad6 0x21ac0a3813d097a 0x14840a1882b16b2) (w 0x13ac19d852f12ea 0x2abc76481cd1dba 0x339c1de456b90f6 0x25d455784eb1daa))) (q (q (w 0x73639381cd0ad6 0x28822b5c0030711 0x27ec1c483bb15ee 0xae47058be08adb) (w 0x160e3898ebb0b06 0x12e43918e3f1109 0x1b6233ac6b510c6 0x72c07c808b005a)) (q (w 0x1c8c2df84b9107e 0xf7c4c781b30f7a 0x23ec1ec84790b5e 0x163c43b8ec514ee) (w 0x1d0c478873f12be 0xc2c3a286fb13be 0x204c43d86bd0d6a 0x55439f895f0cea))))) (q (q (q (q (w 0x160c43380350616 0x100c20c80b9013a 0x117c34a8d9315a2 0x4a421084e914fe) (w 0xdc40318081025a 0x20ac09e81470676 0xef41e0886b097a 0x2d642908cf513f6)) (q (w 0x1ad42758487066a 0xd3418e831b0d7a 0x7344ba8143155e 0x85408d40358e4e) (w 0x6ce10a8ec48237 0x21da0e5c2d314f1 0x73643688131a86 0x17d40c681cf1da1))) (q (q (w 0x34d219dc5f90b4a 0xd601a84f31416 0x289c0dc81551445 0x15540c18dd487b3) (w 0x6ca1efcc4d0aea 0x21da0d9c035078a 0x25d401a8aaf07de 0x21cc0d9881288f3)) (q (w 0x2abc1f8847910f6 0x34d432f803512ea 0xfbc0a188390367 0x11e601a8975155e) (w 0x20d4406855f1729 0x108423c81b31076 0xf1435e86b50286 0xd44ba8aaf07e2)))) (q (q (q (w 0x21aa01acd350cbe 0x25d401a81b38292 0x256c59140358e4e 0x11e624484290866) (w 0x21bc01a86591a69 0x19544f7403589e6 0x13a654a82be8973 0x186a08dc2d30235)) (q (w 0x2045ab44eb976e 0x2d1451f44f381b6 0x312c4564583835a 0x7c23145bf91aa) (w 0x3c60146758046 0x3ec1658c6c8d6b 0x16dc0f346b9806a 0x1af606d8b508b6f))) (q (q (w 0xd400784d716bd 0x1a448a850e89af 0x2cda37dc03507a2 0x9dc06047238c6e) (w 0x1bce01a86f28183 0x135e16580fb09ad 0x303a393c50117b1 0x363c2c98b8f0646)) (q (w 0x1fec4d787b113be 0x29e42d883cf0fe6 0x14045e6474386f2 0x1fee6d788be8f7b) (w 0x1eaa3fec7811895 0xde457146f78dee 0x270470b88988f57 0xfee11383fa906f)))))) (q (q (q (q (q (w 0x256241dc5c31759 0x1b5c44c483f8636 0x121c4b848538da6 0x219601a8ac690c7) (w 0x22b2465c4210615 0xbec70948d39cd2 0x23ee1e9811a91ef 0x356a48ac3790df5)) (q (w 0x55474f49598496 0xfc03380a492bb 0x257c1d784b31896 0xf44287878d135e) (w 0xae2033c03506f2 0x331a052c2bb12b2 0x24ec508495982d6 0x118c20188a692e7))) (q (q (w 0x2342453c03508c2 0x5a47384975879e 0xec41bc897492ff 0x23124bac0350766) (w 0xb046a847fb8ff6 0x268a4e0c30703fa 0x2c5a4d1c3a5073a 0x39d44624a038a02)) (q (w 0x27041854a059d12 0x26ce01a89b29383 0x2cfa29cc53910e5 0x16042fa4a778312) (w 0xde43b184b294f3 0x192443d4763806a 0x111e01a844694ff 0x1432288c0350a21)))) (q (q (q (w 0xd4495450d806a 0x12de01a84b69257 0x12ca25ac0350969 0xd428744b3806a) (w 0x142601a85088a1f 0x1132225c0350895 0xd4224444d806a 0x12ee01a84ba8893)) (q (w 0xec21d7c035075d 0xd41d643b1806a 0xece01a83b2875b 0x2b12476c03511d9) (w 0xd44834a9b806a 0x242601a8908920f 0x201238ac0350e29 0xd45824805806a))) (q (q (w 0x24a601a8928955f 0x2bf235fc0350d7d 0xd45894ac5806a 0x18b601a862c958f) (w 0x2da24b3c03512cd 0xd417c4ae3806a 0x2bf601a8cbc85f3 0x2bba1bfc03506fd)) (q (w 0xd41994aef806a 0x2c1601a8bd28667 0xe52486c0351219 0xd45424395806a) (w 0x2c4e01a8c9a950b 0x2d2258bc0351819 0xd44804b23806a 0x1d3e01a874e9203))))) (q (q (q (q (w 0x1bba5a4c0351be9 0xd448946ef806a 0x2d5e01a8d209227 0x1fd2394c0350e51) (w 0xd462f47f5806a 0xa9e01a82a696b3 0x33ea5afc03518d9 0xd46434b69806a)) (q (w 0x2e3e01a8b9e9703 0x39123ffc0350ffd 0xd44ec4b95806a 0x2dee01a8b7a93b3) (w 0x39ea5cfc0351b21 0xd46414ba7806a 0x2ede01a8e96975b 0x32725dec0351d31))) (q (q (w 0xd455b4bcd806a 0x2f4e01a8ea2956f 0x200a5f8c0351b11 0xd471d4803806a) (w 0x22d601a88b49807 0x2822606c0351a91 0xd45844a09806a 0x303e01a8c489613)) (q (w 0x1f8a5ddc0351775 0xd475a47e3806a 0x314601a8e9a9893 0x3a322f1c0350bc5) (w 0xd43344c5f806a 0x199e01a86668cd3 0x341a51dc0351475 0x1e1c4944035806a)))) (q (q (q (w 0x2c7c1cf8b7698db 0x2a4a641c3ef0bf2 0x2d5458f4c87991a 0x18c0348eca9937) (w 0x860108170993b 0xa3c64a85811915 0x322e28f81570b02 0x325643586cb10f9)) (q (w 0x211265ec6551b89 0x133c35c4cc7827a 0x22604483b28d73 0x2ac2391c72302b5) (w 0x75c34586910c6e 0x19546aa8d410afe 0x339e27e85209563 0x2d7a65eccbd10f1))) (q (q (w 0xcac2264cfb81f6 0x25c45498ab09a03 0x2ac626d84dd1566 0x341e345857f12e1) (w 0x1132688cb7310f1 0x12940fb4d218812 0xec443644a583e6 0xb7414489ee9a6b)) (q (w 0x2dc412b4d4984ae 0x2e626a4cd490342 0x9bc6b34b99803e 0x1d4a6b3cb3712d2) (w 0xa4a23ec47708fa 0xc8c1d84d8984de 0x25564aa85109b23 0x18ec14981891abd)))))))) (q (q (q (q (q (q (q (w 0x37726d7c26f0a3e 0x14c42ad4dc187ea 0x143c1cb85e89b8b 0xf561ea878d0f86) (w 0x377e1e384c10a1d 0x1eda0bbc17703c1 0x18ec59b41e18ba2 0x2d540eb8ae48f6f)) (q (w 0x25564aa89ea9beb 0x19a2629c4ff18a5 0x199e35d86b30cce 0x1422008c1770021) (w 0x1b3c236892912a6 0x19a603c8cd282ef 0x2aba656c10d1959 0x1c3ce4dfd930e))) (q (q (w 0x37fe3a487148f3b 0x2b1a55bc2fb156d 0x39dc4494ac7833a 0x385e1e8850e9c27) (w 0x2a7a4f9c9f30785 0x133c6634e3b92f6 0x3312663c4c31126 0x12ca662c1ab1afa)) (q (w 0x22d2722c7750f02 0x39a61e8850f1362 0x9143054e718d6e 0x1b9450b86250e5e) (w 0x1aec35b800f15a6 0x5ac138424586f6 0x39d62368bc08e5f 0x18841e285651645)))) (q (q (q (w 0xdd42758a8715d2 0x2ab4201837106fa 0x10ec35d846d1cea 0x15963118a9e86eb) (w 0x197c22f89390a41 0x2c8e20489b29273 0x19434887c50945 0x16042fb82210312)) (q (w 0x352c2fd4e758d82 0x21e26a5c6c10b02 0x36bc3484e778c32 0x321a6d7c5810d16) (w 0x1b046d785150a32 0x307672d8c1c990f 0x1ab26d7c4090975 0x18f43478e5b84d6))) (q (q (w 0x393c3474e7b8d82 0x21da744c6c10c7a 0x1f4a746c86b0daa 0x146456147d38d66) (w 0x1a7274bc6c11a96 0x305234ecc87093a 0x16042fa85f70a32 0x1b4443d45198d82)) (q (w 0x56c5498e7a982b 0x1a9c3518e97190f 0x21ac60a81d90b9e 0x29340ad4e7b9396) (w 0x1454744815a9d2f 0xfe43af45159d2e 0x14540f0851707ea 0x272c4358c150a32))))) (q (q (q (q (w 0x35044b845159cf6 0x341a28bc6af0a2e 0x1a745498c870d42 0x145c2e785d10d82) (w 0x21ac4e58c150a2a 0x325443586d510ee 0x145e3dd85c08a2b 0x17062ba865717f5)) (q (w 0xe1a34ec1eb1835 0x288c1b7475f873a 0x33523ddc1710036 0x2145004c1b8436) (w 0x272a643c09502b2 0x26ee28a8c951376 0x2a2419a8b1513f5 0x13744b8891718d2))) (q (q (w 0x270c1f78a6d062e 0x25c218bc515192a 0x245e5368ab1122e 0x17443458e1502b5) (w 0x2a2664a8def0afe 0x173c558ce4f02b5 0x245c0c48a890642 0x31a618b89bb192a)) (q (w 0x1a1463481e10d55 0x2a2419085cf0bea 0xdac64a89170312 0x39224ddc3171376) (w 0x26ec2fd85f90afe 0x26ee64a831706d6 0x117423180b31231 0x1b5444949198a2a)))) (q (q (q (w 0x2462429c853117e 0x148476788531556 0x32544dd88531556 0x34a435649198a2a) (w 0x11e4629868f01d6 0x20dc42986e70c76 0x272a23cc31d192a 0x246423c8317122e)) (q (w 0x12244e64317992a 0x1aaa23cc31710d6 0x245e64a8da517c2 0x2d9c0f68d931b89) (w 0x247476b85cf0bf2 0x201c4b88321067a 0x20dc1f78481090e 0x145418b84791386))) (q (q (w 0x1a742d241ed992a 0x3af42e18c1d1076 0x13744b883350782 0xfbc7668a6d09b6) (w 0x197c32c89c3106e 0x325428a81ed15a2 0x222c368887e83db 0x226c36888dc862f)) (q (w 0x1a7660a886a88f3 0x28ac1c48eb1036d 0x13744b68807839e 0x20ee64a851509b6) (w 0x18ec34981891561 0x73c2f985f106d6 0x173c1ce8c9a9117 0x214c44588070636)))))) (q (q (q (q (q (w 0x20ee64a85151076 0x17d4361867917d5 0x148440388530b9e 0x325246ecc950a2a) (w 0x1d6434949199116 0xf8c0f58dcf0312 0x214c11c823d07d2 0x73c41d88dd1232)) (q (w 0x1d6634e81ed192a 0x1d7241dc1d102b5 0xfa41f1832109b6 0xaa21f4cc9510a6) (w 0xb1c07d8b130e6a 0x1b5c460884b0812 0x245c5b5896310d6 0x65c0aa85d103a2))) (q (q (w 0x1cd625e8c950c76 0x6e4001807d0e6d 0x160448b407d836a 0x2140fc41b58bee) (w 0x2d6c001873691bb 0x7bc46e4737836e 0x27541c487390db6 0x1f40da8b0d0e6e)) (q (w 0xfac28a84df0e6a 0x18ec0f689c907ca 0x1d641f7836b0f6e 0x7be34e83e9192a) (w 0x1ac62e881d10d61 0x27541c48739080d 0x1ac403e87370d86 0xdac31d87b703de)))) (q (q (q (w 0x325428a83e907ca 0x7be3ac869d03da 0x173c2bf8389163d 0x2b942fc85fb1456) (w 0x235c36a889a87d3 0x250c5438736880f 0x1ac628a81ed192a 0x22ca39ac4091121)) (q (w 0x1cd639a86d50812 0x15cc2268015170d 0xdf43d2877b0a82 0x181c57787d50fae) (w 0x22cc46888c90a4a 0x177c4e947398d66 0x149430387d10faa 0x1ce436a8897112a))) (q (q (w 0x101c35886210e6a 0x241a6809d137e 0xc8c58c8b1f1a76 0x1acc51589fb0712) (w 0x137425e81970cc6 0x7bc1f488530a42 0x14540f6869d0eb2 0x1e2c347434d992a)) (q (w 0xd3419b89fa8bbf 0xfa4429852109ba 0x325428a875903de 0x177a0f7c69d03da) (w 0x2d545a043379586 0xd366f7836b0642 0x258c19d89190369 0x291c2d1837119f6))))) (q (q (q (q (w 0x25c416083371096 0x290435584bd09be 0x14541a6863b1286 0x21ac36b8def032e) (w 0x3a342e181ed0d3a 0x272a0dac1ef192a 0x296c4f741ef87de 0x1a4c2f68d9c866f)) (q (w 0xfa62c08c3c8677 0x17ec2e7857f16f1 0x177e72685f915ca 0xce466d8c871b35) (w 0x1a8411a89fb166e 0x25c46f785d10b86 0xfa44e58a6d09ba 0x1a740f785df036a))) (q (q (w 0xce628a8c9503da 0x1a84358c5211395 0x325428a85ef0d26 0xe241ce86b08e6b) (w 0x2c7c2978b75146a 0x1c5c39a8def16aa 0x14540f785df0672 0x6d434e81ed192a)) (q (w 0xdc46d741b59d1a 0xce61f4869083df 0x226a062c0c50871 0x214a1f4c8c10dae) (w 0x145463788370932 0xc82358c1b5192a 0xfbc2498b1f1b82 0x6d4358869d1396)))) (q (q (q (w 0x1cd628a8c9503da 0x3a3230bc6550c2d 0x5c28b47358e6a 0xe5c0cc819f019a) (w 0x16644748c650966 0x292c3bd87870b26 0x66620487d50fae 0xc8441b849310a5)) (q (w 0x6d464a83811876 0x26921cbc7350d62 0x34f44da802701e6 0x119c3598cf50646) (w 0xe5c75f8b768a2f 0x14544e1883707de 0x1cd435881ed192a 0x1ac43aa8c8c8e73))) (q (q (w 0x1ce40da8a93192a 0x28dc30347598e6a 0x234434a88590332 0x102429285170812) (w 0x232441c88d1080e 0xe7c59c87591166 0x1acc3aa83971526 0x1ac423381ed192a)) (q (w 0x21ac36a873506e2 0x123c39c81b5093a 0x1ce435881b50926 0x1b4442241999396) (w 0x101e07d813d10aa 0x123e64a84e90d59 0xc5c20484071369 0x1acc2fe848f10de))))))) (q (q (q (q (q (q (w 0xc5c5ec8478862f 0x1341f783c10646 0x20dc003804f0092 0x10b424983970712) (w 0x7b428a831f085e 0x1cd41b881b508ce 0x3252024c9cb0332 0x3a5a18bc83716ce)) (q (w 0x17d42bc83170436 0x12543aa839f0bf2 0x325441b84a707de 0x1cd435881b503da) (w 0x12602489cb0332 0x1240dac6571355 0x272a024c1991396 0x30c2024c049028e))) (q (q (w 0x27ec5fc8d3d0ad6 0x7b63c38c4a8333 0x12bc12c84230fa5 0x164c3da89f10d66) (w 0x272c1fa8a9284b3 0x108443543178d3a 0x101e26e8a58872f 0x11e64e58a930d39)) (q (w 0x123e439852510e9 0x325426e83171919 0xc5e4e5869d08f2 0x3a32024c04910d9) (w 0x18c7184317862e 0x3a1a23cc7f7126e 0x1a439444a78caa 0x13a628a86c2895f)))) (q (q (q (w 0x21bc27486590d39 0x62459744e98812 0x15fc6aa82b90d26 0x145e2e889710d4e) (w 0x145465e8b7307d1 0x3b1a1f4c4e90d3a 0x1b62274c57f0bda 0x363c1d7832f007e)) (q (w 0x12f43ed8521078a 0x12ec25980a304b2 0x27c43b587870c1a 0x14942c987b50f72) (w 0x28e1bc86630d66 0x1b0c6c78b0b1161 0x13242668521078a 0x12cc07b80f9097a))) (q (q (w 0xde43b587870976 0x3aaa12cc13d109a 0x2a5435180b9015a 0x38fc44282bf0576) (w 0x32741d740ad81e6 0x2b425d87850ed2 0x20741e283f90be2 0x173c09e81470a42)) (q (w 0x296c4e840ad97de 0x7f40c483050526 0x1a4c13b8d5f0286 0x65c05684db0d42) (w 0x9643a387b90b2e 0x1adc1bc80a3112a 0x16bc331813d0d2a 0x32f42fe8bef09d2))))) (q (q (q (q (w 0xc5c74683e91396 0x170c43a8515192a 0x1e52051cc951d1a 0x2acc2fa40ad8c76) (w 0x3a344e580a3015a 0x2acc5aa4259992a 0x9644dc8ac8860b 0xc5c74689cb0146)) (q (w 0x28e34e8515192a 0x9664b8851d17bd 0x56a18bc6571725 0x15fc2fd432f9b2e) (w 0x2cb460b853087d3 0xfe62c089bf0cae 0x1a4a182c7b70609 0x28c02444e99b5a))) (q (q (w 0x254c6de850e8093 0x86c42f89eb0e8e 0x368c1e288191146 0x37d46c18965060a) (w 0x124447815b0ba2 0x2cdc31e83f90f6e 0x28e32b896904ee 0x28c1b58df502b5)) (q (w 0x2cdc3db83f90c7a 0xc164838bd08147 0x2c6228ac93510d1 0x102425a456b8a06) (w 0x9c14289a48d3b 0x3b040f583c11a76 0xe2451a815b1b4a 0x2dd41ce84df03c2)))) (q (q (q (w 0x17bc58f86a90d56 0x291c2bf85810cf2 0x3d436086590bbe 0x37ec51083888cf3) (w 0x1dc11a46b1877e 0xa2c35686b1010a 0x55c31e869304d6 0x3d436086590bbe)) (q (w 0x17d42e785d10e26 0x121428a46b18cf2 0x2435f86a3016a 0x1dc42c8a010d26) (w 0x2684042807b0102 0x1ca60fe804900c6 0x201c394856d077d 0x19642ef85d10c8e))) (q (q (w 0x3d436085f50b9e 0x15b605186790e26 0x3a443ff84091111 0x2abc4bb87b3089a) (w 0x21bc0658137100a 0xafc09a8d4510b2 0x1c57b8cdb04a2 0x1ca41df83890006)) (q (w 0x27ec19186b10ada 0x16bc2e885cf100e 0x7f433c87130bea 0x191c36080490bbe) (w 0x28c07a86590caa 0x220c57e88c08adb 0x1d1c4a9850f1176 0x17b45b545df8e7e)))))) (q (q (q (q (q (w 0x283c4494679937e 0x1ac602486ef120e 0x2164394c6ef1a25 0x177c03e8309094a) (w 0x177e2f983ef078a 0x70e2c081c30d25 0x35c41e280490ddd 0xdc45af47359c86)) (q (w 0x28d42d180fb032e 0x224c42588830bbe 0x14bc72186590e6a 0x1c5c34786931ae2) (w 0x56c13582ef05c2 0xb041f785030092 0x177e35386a50386 0xc1c4228a8510fd))) (q (q (w 0xdc428787990e92 0x2e742968bed0b52 0xdac42c84291016 0x195413b8293164e) (w 0x1a9c0e180490e2e 0x21c46b881d502b2 0x177c17882e503a2 0xfbc1e282c10d4a)) (q (w 0x70c72186ee8387 0x177c1728d7110e2 0x70e1e283ef0092 0x2d474887290a29) (w 0x18c03d80810012 0x1ecc38a872b078a 0x7467218049155e 0xe24004810f1639)))) (q (q (q (w 0x3ac50f42f18a06 0x140c00180451d5a 0xbc400286da808b 0x74419b80450712) (w 0xcec2d78b0d0cb2 0x216472584df1b3a 0xfbc1f283eb1a8a 0x19e42978a350a06)) (q (w 0x17c46ce40eb8386 0x70c07583eb131a 0x7462e18d9c81d7 0x1140c28a2313e5) (w 0x392c445833b03f2 0x140c36180850cb2 0x1cda022c3eb03a2 0x36746158b0d0cb2))) (q (q (w 0x3ac0e880451c96 0x11628183eb0386 0x1ac2075ce4b0d59 0xfbc13b81db1a8a) (w 0x3ac27482c1078a 0x392c3548b0d0c8e 0x17c419741c3808a 0x1b0c33e86a90ba2)) (q (w 0x21472584e904d6 0x70c42c42f18a06 0x11602280eb05e2 0x224c6d882e71d21) (w 0x2abc39f87b3060e 0x2c344df8647120e 0x1aa413b85af0bda 0x21647258a4109d2))))) (q (q (q (q (w 0x3ac16082f11a8a 0xfbc0248045097a 0x2002022c0a30ada 0x354a051c5a30736) (w 0x11443640eb8436 0x70e52d868e808b 0x154a178c1ad1381 0x3672197cb3306be)) (q (w 0x277c35f433b8b5e 0x14560c6858689d3 0x19ba2b6c2150bd1 0x161e35f830513be) (w 0x155226bc4cf09ad 0x1b042c686df1b9e 0x177e3bd844c8b1b 0x186a2f6ca19155d))) (q (q (w 0x9ce360827304ca 0x1c52337c3f30bf1 0xbc442c467996da 0xbc6180804913d6) (w 0x17ea352caa50d7d 0x9ac59846b18af2 0x6dc5ad8a208e53 0xb6410b8d508e6b)) (q (w 0x8c1a347398342 0x1e5603284a28eb3 0x1e963458d890d21 0xc52075c96501d5) (w 0x292c35f47b58512 0x2de05b84168fa3 0x186415c861f11fe 0x840f946198496)))) (q (q (q (w 0x2ff438b402183ee 0x1f4e27e80648c3f 0x35623eac3e10a1d 0x14423ebc33703a6) (w 0x131425b47db879e 0x56431e86fc8fef 0x17ec1dc85569017 0x246c35543b983f2)) (q (w 0x6b451a483785c2 0x136c2bb8d5e908b 0x5f4388457792e2 0x155c1af875882fb) (w 0x15e40b486b103f2 0x1c4639781f886bf 0xf023acc76b1251 0x214e03b884d8a06))) (q (q (w 0x34641258d7709d5 0x1a961bc86a489d7 0x2b0205bc429016d 0x734435485f8216) (w 0x10241bc84ba839b 0x21e4444c86d10ea 0x1240a489c69117 0x226e0a48048912f)) (q (w 0x2dda458cdfd0d3d 0x22ce3608b1f073a 0x14b4546859b163d 0x166e5688a470d82) (w 0x1b3443989331465 0x1d643b048c190f6 0x1cfc3f28aec91af 0x32a40128b5091bb))))))))) (q (q (q (q (q (q (q (q (w 0x4bc36148ff9242 0x310439d8d8c922f 0x21b41e083c30b3e 0x1e344bc844b0656) (w 0x1aac53784bd0a1a 0x19543088873112e 0x4bc48b86470cb6 0x11bc0138bc90196)) (q (w 0x2d4400f814910e2 0xb7415c86bd10de 0x323a48cca631056 0x1cd60ac87351c6e) (w 0x1cd447f85c31d15 0x94452f82570d56 0x2f2448c86bd1152 0x1cd616e82b90162))) (q (q (w 0x13141bc8e7110c9 0x21d4436889700d2 0x6c41e1865910b2 0x1cd40278a1f0356) (w 0x2f2415c80b10942 0x4b432386c105ba 0x4ec42081451026 0x20ac0a4887108a2)) (q (w 0x34fc43a47358282 0xaec15c81b1047e 0x21ec6e38b910582 0x197432c8a1d10e6) (w 0x191c50f843b0cbe 0x1af4276886e9153 0x1e3c4c388a90196 0x1144606878d0f9e)))) (q (q (q (w 0x21c426c86c91056 0x21f409d88410292 0x1af643c81410e6a 0x2eec43d84ed1415) (w 0x32c35e82b90582 0x504415845109b2 0x21040a488710d92 0x1cd443e88790276)) (q (w 0x9f43158a9e8d7b 0x15c1cc85bb02a6 0x102c07c86e50652 0xf0c1e2837115ea) (w 0x2b3c191886d0782 0x112422583310656 0x195450e887310f6 0x23c435e85fd0cb6))) (q (q (w 0x1e44382897912be 0x30343cc878d0f26 0x1cd443e84d90d92 0x4b432386c10196) (w 0x4ec42081451026 0x20ac0a4887108a2 0x3ec25b40578282 0x112c19183c306e2)) (q (w 0x191c360897912be 0x147c43e432990d2 0x225c2ddc8770733 0x143449586bd8d92) (w 0x13c1e1473588a2 0x36c06c845b0012 0x1b04065832910de 0x282c44b88649153))))) (q (q (q (q (w 0x13b248cc00f0c8e 0x2f645f78879112e 0x2464225832b10e6 0x20ac22886470d82) (w 0x36458a85ac9233 0xca44378ad101b6 0x32c48c886d1152 0x114409d8841025a)) (q (w 0x1e344bc805710d2 0x21c40a0882b0e6a 0xca60a288130292 0x36c06c8d0d0011) (w 0x196c52b48a98cba 0x180a48cc1ab1a1a 0x180a49ac0850cb6 0x21448c88ff1152))) (q (q (w 0xc32301c999134a 0x7e449bc74903fa 0x342447485510efa 0x180c32b8de9072e) (w 0x124435893510f2 0x21bc47f8a630582 0x22a448c87cd00ae 0x2144cc89a50196)) (q (w 0x17cc6e7823c8c07 0x269447f89f28be7 0x33a23e6c0850d82 0x1d1c43b895307de) (w 0x37a41cb88cb17e2 0x21ac02483c510f6 0x14444c288e8926b 0x1ae443e496388de)))) (q (q (q (w 0x4f45558841015a 0x195443c896310e2 0x21bc3238049126a 0x3c1e281fd1056) (w 0xca46758840926b 0x21ca4b6c13b0622 0x25b42f989350aae 0x21a451385a10b3e)) (q (w 0x2640cb83710f9a 0x2f1404183c3039e 0x36c06a80271b1a 0x1b044d28a7b0196) (w 0x2a1a2f9c003010a 0x167c2e188e50802 0x141443e86af0b92 0x21c4435882b08a2))) (q (q (w 0x4ec09c8121026e 0xc087813d0246 0x20c36085f3000a 0x248443481f903fa) (w 0x29bc5a24121810a 0x279448d8df909c6 0x1524112898b056e 0x51408781ad147e)) (q (w 0x14001813b0292 0x257c25b450582ce 0x21c4262850f0f1a 0x1241e2837101e6) (w 0x21041e183810a0a 0xa467b85f3020e 0x1f3604286c10242 0x27bc2c18615056d)))))) (q (q (q (q (q (w 0x8f40ac8c0714a2 0x2643e6851d07de 0x14140b381ad147e 0xa467b83c30702) (w 0x2142f986c10242 0x20ac228890c8b07 0x35c409e813710e2 0x14140248583021e)) (q (w 0xf0c67b8381078a 0xc32381210052 0x21436085f3000a 0x1b2426c86ee821f) (w 0x289c01489f28243 0x43c04286c10006 0x21dc08d886a8a0b 0x46e1e283ef0292))) (q (q (w 0x21e432a837510f5 0x1e344af84b50812 0x21c46f681210a1e 0x3674675887d0236) (w 0xf1404c873b1026 0x3744079800b0c8e 0x21bc08388410d82 0x21cc04281f9067e)) (q (w 0xacc15888750682 0xc68480290106 0x46e2f98505021e 0x21e443b86550edd) (w 0x16642cb85250b62 0x12dc43e87851496 0xe7c1b886af19d6 0x46c40383bf1166)))) (q (q (q (w 0x20c0fc81970562 0xcfc1a0802910e6 0x41c6848dd11082 0x3cc08788750a0a) (w 0x21436080030be6 0x336c2a881fa8107 0x13c1ec410f810a 0x1b041e083bf021e)) (q (w 0x13145a3411b810a 0x210443883a70092 0x21bc09b81430282 0x32c22d84a100fa) (w 0x1c0258ead0346 0x1b04191810f07b2 0x46c1e280850c8e 0xe2203ec0830c06))) (q (q (w 0x1f41e1839b009e 0x180c08d80850d82 0xe9c66043758106 0x50c204884110e2) (w 0x1347568a1f026e 0x21e444b886f0712 0x336c32d86570cbe 0x1f41e1839b06ea)) (q (w 0x21a404286c10236 0x36fa026c0830c06 0x264415823d12c6 0x29544d280cb14c6) (w 0x2fbc44b8bd910f2 0x293c1e2865f10de 0x336c2a785a50be2 0xe144c68cf703f6))))) (q (q (q (q (w 0x214360810f0786 0x36fa03ec083009a 0x2643c6823d0e7a 0x1f407984bb12be) (w 0xf1452785f10812 0x21ec43785a506e2 0x153c1e18cf710f2 0x43c5ec8bef0cbe)) (q (w 0x263466d81fb14aa 0x13404180850d82 0x12436985ba80fb 0x1cf44d682cb10f6) (w 0x257c378878d0552 0x26621d84c50f12 0xdc443c865b0db5 0x26425a84b70812))) (q (q (w 0x26626286c10876 0x2645058b8110f5 0x21a40078647098a 0x210430180f3032e) (w 0x214041807d020a 0x8541638ec28133 0x204c43b804910d6 0x21c40a383ef0292)) (q (w 0x3cc08288410132 0x1f40cb860310d2 0x251204cc3c50106 0x854163895101f6) (w 0x210443b804910d6 0x4f41f781491026 0x2432087c869028e 0xca208dc6470092)))) (q (q (q (w 0x3c08d813b1b02 0x21c4659811b90d2 0xf1404c89a5021e 0x6bc00481970c06) (w 0x266041804d00fa 0x34ea087c0fb0fed 0x21dc43e87130a8e 0x204c02483e1174e)) (q (w 0x43c42081390276 0x1dd44bc87810f1a 0x32cc437844b0236 0x191c065812701b2) (w 0x46e191800910d2 0x33ec43e82c10f91 0x21c442084c50d72 0x40c08d89a48597))) (q (q (w 0x180c43488710596 0x20c0d78009032e 0x167c1c083710782 0x2143608099077e) (w 0x2eb2026c04d00fa 0x2104042c0fb058e 0x524024886b027a 0x21a403e8197009a)) (q (w 0x13632380830c06 0x21bc4db8c6d1115 0x5c432d865f0a9e 0x13432381fb14aa) (w 0x50c1cb879680fb 0x65c5d640838092 0x35c416380fb00fa 0x124003864710d2))))))) (q (q (q (q (q (q (w 0x12ca03ec14910d6 0x1e04073888b0226 0x8343be87750e0a 0x21ec6f483970812) (w 0x20ac32d865710f2 0x21d4436837910de 0x112c3108e3a8133 0x21ec6f483971a06)) (q (w 0x21bc41580490c8e 0x11345c58c2081cf 0x195443c84090a4a 0x21cc19580e70227) (w 0x21bc43a81970132 0x36405988ff057e 0x50c09a80cb16a2 0x191c360807d1332))) (q (q (w 0x524003804d10da 0x2eb40cb8cda80fb 0xb1c024864701f6 0x1ffa08dc86910d6) (w 0x1b04587420d8c8e 0x1e740fe820c8597 0xb1c08d865f0596 0x1f4004804910d6)) (q (w 0x46e0a48869001e 0x46c4cc8919133d 0x1f6360807d0012 0x1da407480891b1d) (w 0x112c3be87790e0a 0x21bc4158de9072e 0x21cc195811306f2 0x191c47f88750132)))) (q (q (q (w 0x21bc065800310da 0x21a407d82a88113 0xb1c4a8873f0e62 0x7f40cb808910d2) (w 0x124435881303f6 0x51c06d80251b1a 0x1b0409a81490286 0x49c044c07d009a)) (q (w 0xa1403e40999082 0x602074c8410112 0x157413f802f0422 0x21dc38689f7017e) (w 0xb4c62588fb0f12 0x44e43a887d099e 0x1ec46258d870b2d 0x2fa08dc37912be))) (q (q (w 0xe5c13f8c09097a 0x20ac4358049061a 0x18843e086728303 0x3024356887b072e) (w 0x191c25e84c9099a 0x21e2106c2550092 0x165c29285af18fe 0x18e433042858b32)) (q (w 0x12f422f8c090d5a 0x12ec625805f0806 0x1ee43d98787155e 0xde40ad8113050a) (w 0x21d40cb81a10562 0x191c3608a3f03ee 0x1eea089c87301e6 0x1cec2f789710a36))))) (q (q (q (q (w 0x246c17088370d5a 0xdba165c15b047a 0x145428e89710a36 0x86c5288a530972) (w 0xb2e0f482cb02b2 0xca6186827f017d 0x312c3c487490e1a 0xb2c43e84cf05a6)) (q (w 0x21ac024881310ea 0x23ac18642cb83fa 0xadc19582c10a82 0x2b446fc839710de) (w 0xb2c3ee8523148e 0x21cc08981fd03d2 0x5ac0b3801b0052 0xc436864702ba))) (q (q (w 0x12440980f30016 0x7b2089c82b10d6 0xa1416887b9041a 0x1cfc1bc886b0302) (w 0x60608d87e50e12 0x7b626782d30651 0x19dc191855d1901 0x232c6f4886f176a)) (q (w 0x197c43c887b072e 0x124323865b0cae 0x33ac3fe420d90d6 0xc8c6c785af0eca) (w 0x21dc01583d30bd2 0x60450682210316 0x7b443e820d10e6 0x1cfc38487c30fca)))) (q (q (q (w 0x7f443a83790236 0x7e449081970562 0x20ac074811303f6 0x50c409804910d6) (w 0x3cc04c81470292 0x21b403e800b0112 0x1ffa03ec841009a 0x22618082c70092)) (q (w 0x2ca204cc12900f9 0x17ec3a9867f083a 0x2c941e483cd1aaa 0x13dc43b86e9078a) (w 0x8541058211059e 0x22439f876b03fa 0x17f457e86611252 0x21bc00786470d82))) (q (q (w 0x37fc041408990e6 0x22443c86550107 0x1240a1882b0c8e 0x226007814910d6) (w 0x191c04486570105 0x3c024806310da 0x20a044c14910d6 0x191c00780890cb2)) (q (w 0x20e0a4886b0092 0x270443a81971cbd 0x241c525873f05e2 0x10ec50e86470d7e) (w 0x134436865f10e6 0x21dc18e893c8113 0x7f410a834906c6 0xb0405c830d08be)))))) (q (q (q (q (q (w 0x197c36082bb057e 0x12f42018af081d3 0xf14191852108be 0x1ee43b58b570766) (w 0x21b436083791842 0x197c43988750a4a 0x65c0d6843b143a 0x22402f812d00c6)) (q (w 0x21a40a18659072e 0x12402688410106 0x21ac03e80751026 0x2eac43b41138292) (w 0xec443e83d30d4e 0x12f419183491722 0x24e422f89af130e 0xb0405c873f0e82))) (q (q (w 0x44c15d82bf01d2 0x18c360808900be 0x4b403f80790012 0x20c434886b0092) (w 0x1f403a88130132 0x21ec21d8a1d1082 0x5240a18659072e 0x226026886d0cbe)) (q (w 0x3e408a8a130119 0x133437f87810976 0x1d8c3b687650992 0x1982046c379075e) (w 0x2b7c35085770a2e 0x14840d081eb164a 0xf4c43b86c1078a 0xc34105817c8173)))) (q (q (q (w 0x37a41cb86270cee 0x182c439865710f6 0x27c4160823f0656 0xafc452874911e2) (w 0x2b2c3c487830576 0x148425e84b30172 0x2341e283cd07a6 0x1b0443a840906f2)) (q (w 0x274031886d0c8e 0x21ac02481431056 0x21a4044886f0292 0x210403a88130106) (w 0x1e403f80090132 0x2362fe804d00fa 0xe5c4ce89370fb1 0x148c5238df90c1a))) (q (q (w 0x12432384090fba 0x333465482c1047e 0x21ac0a1808d0173 0x21a4044886f0292) (w 0x210403a88130106 0x13403e80790132 0x19dc46087ee811b 0x1d9c3d988f10b2e)) (q (w 0x21d41bc83b30eca 0x65c0d681eb0656 0x21cc43d8de9072e 0x191c32d8655187e) (w 0x21bc024806310da 0xc941e4874c81d3 0x2d5c4458acb175e 0x21b4204837918ca))))) (q (q (q (q (w 0x1e1c3bd876b10f2 0x18c02688751252 0x2404e80751026 0x119c437807f00f2) (w 0x23402f80b90c8e 0x22443780e910f2 0x124435808310d2 0x204c04c81430292)) (q (w 0x1e403f80750012 0x4f4026884100fa 0x3ae41e88ca480fb 0x1b4c35e40838a22) (w 0x261404140898092 0x914494408391d2 0x13140668035011b 0x4ec0a088411056))) (q (q (w 0xcb419280830812 0x32846b88df08133 0x12cc25e86ad0582 0x2a7c43e8ad30c42) (w 0xe5c0668565142e 0x21ec20480891056 0x3dc04640b990d6 0x21042628afb006a)) (q (w 0x21ec04c80b9026e 0x21cc192832d0cae 0x1f3c4788bd718ca 0x254c3a4897912be) (w 0x191c3cc878d0f22 0x20e04480830812 0x144428683d1195d 0x3432041c0890106)))) (q (q (q (w 0x21a443a87dd145a 0x13141e88b9518f6 0x4dc09f88411026 0x1144439852f1056) (w 0x191c2048083074e 0x21c4044804d10da 0x241a041c5fd00fa 0xb1c70f408d801e)) (q (w 0x4fc0a2882b10d6 0x84462d4099801e 0x21ac4a887970416 0x1144269882b0282) (w 0x204c1e8890d0a1e 0x1cfc3c684f10132 0x224323800f15fa 0x21dc66588128133))) (q (q (w 0x16641ac8d63032e 0x1e04525878d155e 0x1494625878512be 0x1f74262887506f2) (w 0x224323809910d2 0x21ec568807d10e2 0x21b432f88731416 0x4d40798003009a)) (q (w 0x1fc041886f01b6 0xf445b440b98d82 0x20ac6b8881308a2 0x4dc083813b0272) (w 0x36c09a80b91082 0x21c432386c100fe 0x21bc505887b00fa 0x2e6026886d0106)))))))) (q (q (q (q (q (q (w 0xaec35585251655 0x21a442282e710ea 0x371c3d8808d10fa 0x1444480878d0c42) (w 0x11443a783d110ee 0x41441583971026 0x191c09b813b0272 0x17f403e88710112)) (q (w 0x21cc505887b15a2 0x21b4041886f0cbe 0x2d5a074c0b9009a 0x143c3c689af0fba) (w 0x4d403187ed098a 0x21a44cc8d0d1152 0x2e407488410132 0x197c568887b10e6))) (q (q (w 0x17f4041886f1416 0x13443681db0d82 0x20e03e88710112 0x2663b089b10a11) (w 0x32c02b80b301cd 0x2643f68d61026a 0xb340d688751942 0x1b040858c3f049a)) (q (w 0x260c438808903b6 0xcac03e865d0caa 0x21b443c865b10e6 0x2660418a1d009a) (w 0x26c09c831b00c1 0x240b3801b0b16 0x89c0d581f90bf6 0x204c43b8e811996)))) (q (q (q (w 0xf143f683d1079e 0x21c4026886d03b6 0x21e432a865b00fa 0x1f72030c0990106) (w 0x131443a87510a46 0x41c581884106f2 0x21c404486c1026a 0x197432a898310f6)) (q (w 0x196c439832b00fa 0x2874026886d10f2 0x2403f80610106 0x191c57340998132) (w 0x267c04c409b8112 0x21c4360809b0196 0x1f432e86551306 0x21e432d88730656))) (q (q (w 0x20c50e804d10da 0x5741ae406180c2 0x21ac0fc85fb11ba 0x4fc0a282271056) (w 0xf441e7881310ee 0x76c32383c50fda 0x19544c1887b10e2 0x21cc195807d0cba)) (q (w 0x13443688790cb6 0x21a40078083143a 0x3c486404d80c2 0x260c0308869009a) (w 0x20c43c865d0caa 0x191c03e88710112 0x1434109878c809b 0x1f616488b080c3))))) (q (q (q (q (w 0x3912041c37908f1 0x1662044cc650812 0x195c4b440998fa2 0x32b40d88a968173) (w 0x5542e889d681cf 0x416110853c81d3 0x14b460c859d15c1 0x44e32d860f0c2a)) (q (w 0x21e208acc3b0089 0x17141a6411b8c9e 0x23dc376863082fb 0x39340c687128303) (w 0x59e0b381f483d7 0x24820f6c65f18a5 0x7d60d681f70306 0x82e17381070575))) (q (q (w 0x355a106c2e7157d 0x238c72342118362 0x916237880c8427 0x1b9a126c32b1a41) (w 0x2242142caab1912 0xb9469b42cb91d2 0xbec43542f189ba 0xca60248929061b)) (q (w 0x1bba1a4cea7117d 0x10ac20c434d898a 0x224a1aecc4f0d1e 0x2d8c45f436f9a8e) (w 0xb4c40743759042 0xf26360894e874f 0x236a1e6c5011141 0xf3c6e443d9879e)))) (q (q (q (w 0xd543d744198692 0x276c55984a28857 0x38b405c8ae5085e 0x6845b88314885f) (w 0x2482226c1f70a92 0x4a409384798e5e 0xd942a6859a896b 0xc7c550838107ca)) (q (w 0x31845a144c98636 0xc3c0de44cd9556 0x144c6ea8876837b 0xb042a4831110fa) (w 0x6ec15d8bc913c2 0x21a40de887110ea 0x182269c007001e 0x17c418a4505876a))) (q (q (w 0x21f410782c100c2 0x16bc59d88770a3e 0x6f442086b70b46 0x1144186800f10d2) (w 0x21e45058a4710e2 0x141409a40618caa 0x134c262806100ae 0x114432a8a0b10f2)) (q (w 0x3c43486b701ea 0x21c42818eaf1056 0x21040a288130292 0x1872030c30d0276) (w 0x168416b80c9086e 0x24ec61f82cd0176 0x371c53440c9800e 0x368443b8c3b10fa)))))) (q (q (q (q (q (w 0x21bc32f845f10e6 0x100c06488790a0a 0xe041dd83b5006a 0x21a435d86b706e2) (w 0x277c43d847f001e 0x23c43c789870f26 0x20ac18687350f22 0x21dc2e187e68193)) (q (w 0x21cc2d18da10b5e 0x21ec35b865f15a2 0x1984299809e841f 0x1adc2fe820f10de) (w 0x14a04fc58f10e2 0x2f429d811f0662 0x187421c855d0a46 0x18843158411032a))) (q (q (w 0x299c6248365006e 0x29cc43e84e510ee 0xc4416e8da102ea 0x21cc0b982c10a92) (w 0x24ec32d82cd031e 0x27c43c8a1d0cba 0x1e7c4ef89870192 0x1e343c9878f0e1a)) (q (w 0x1adc26287350f32 0x21040a288130d76 0x27400381bd0276 0x20ac030887b08fe) (w 0x4d40a488711d5e 0xc34007886900ae 0xde42c886d0a06 0x21e41608bbb10f9)))) (q (q (q (w 0x25cc15d8bc913c2 0x4ec35b80370376 0x3c4348503037a 0x18443d847f000e) (w 0x21c4757882b10da 0xde42c830d0292 0x1b0a030cc3f10f1 0xde4368503006e)) (q (w 0x3ab402bc05701e9 0x21a418680370012 0x21644368503001e 0x20402b8134806f) (w 0x140c0078869006e 0xde42c830d10da 0x3940ee81df0121 0x1aec35b86770a7e))) (q (q (w 0x27e13e897c80af 0x14c08c80e10125 0x2fc04f88fd04c2 0x28541bb87c08127) (w 0xc5413b88fd04c2 0xb0404981fd0402 0x21ec02b8567017e 0x102c20288790caa)) (q (w 0x21bc4398e030136 0xf14191833f0682 0x1e7c47883bf0786 0x1e441b886ff0e1a) (w 0x2ab45e087990f1a 0x131407a84510e6a 0x3cc4cc81290016 0x21c44098841006e))))) (q (q (q (q (w 0x140c0a481450276 0x3abc434886d1056 0x2e0078859061a 0x140c01bc04d0d85) (w 0x2e005886d00af 0xf02049c4531a79 0x31a04dc3c30736 0x31d413a84310152)) (q (w 0x35d204fc63d05d2 0x11b428640bd82b2 0x32611385fa817f 0x36d2070c0810269) (w 0x2bc09a41198cae 0x5ce32b897e823f 0x1120ddc6330c2d 0x27d41e440458a3e))) (q (q (w 0x776702800a837b 0x1ad20efc6c91819 0x1b5447b42018d96 0x9f62818eac841f) (w 0x1f52166c1a30cd1 0x1b245d343118da6 0x38628180e08663 0x2a1b2c6d30fb5)) (q (w 0x229400543779af2 0xe6e3b9800a8703 0xf521ddc6571acd 0x1b0430c43c98da6) (w 0x1016007879687ab 0x2c7a218c6d11ccd 0xd44005443796ea 0x114e5a5800a86a3)))) (w 0x2a22fc85d0015 0x17f44ec44d38f4e 0x8c614782308a0b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(5,639039),(6,370242004494155684002153376734995344924686),(7,516155),(8,6125540258811272052672876463357994),(16,1035924683063902376),(24,12952805469),(25,1008923428546789520),(26,4722803382616941281354),(27,1818799),(28,9187586552976301555849),(29,313095504809186272934324138565507451306119),(33,32039633624114613744893979),(34,1139547611097399374),(36,1572993),(38,2023599),(41,15717511525130361974661126),(42,9150454358653925695640),(43,1695919),(45,72845455256518530608226440),(47,135804249186367),(48,842266599142613106),(50,123160269013145),(51,316944992401814766604572131345),(54,842269899086766219),(57,8670811983992216232071),(62,316950433342838348272993026107),(65,549690716404177469393343275087),(66,4722897943363762602013),(68,4243165516503265656902),(70,227057742037051),(73,1035947224662728838),(76,38689980141208570209746986),(77,999912930488664206),(79,42041886295814110534939030779658961047),(81,1062978719844016334),(82,8965964399368870363290),(86,1139547610761928917),(87,103366643605651),(90,103366643761299),(91,121510397894811),(92,1121528813870317752),(94,1139543759182471338),(95,12987084355170791555159),(96,7707932217884106356745869977944121),(98,4949452702198146668784348896100498),(100,1085495067505189009),(112,113809789468807),(115,8929282580402528206987),(116,9335169526511208628397),(117,9187564043223696793773),(119,1139543211641364653),(120,7416487435122425118868),(122,2015439),(127,222655064268806),(128,2139948428184489377798),(130,1085494515534741673),(135,1558298802350678045),(137,9335165024010891698363),(138,76473745654670719161204814),(140,1121523315976298665),(141,16241320039),(142,279803768429039432424491483185),(143,8191201148271659737230),(144,4612217496515100786717),(169,222104838832168),(179,6494042137350382928007),(183,623980117333645621126086623388),(185,1121523314097250473),(187,36574359911843675217985598),(188,13282196230454150496295),(190,616566986015720789730278367437),(192,316946806196395076168551202863),(199,1117015867454570648),(201,102816485294234),(204,616564870211069025041126121676),(217,1843264),(218,136904701649103),(221,1139547611231699154),(222,1099011914909606109),(225,75264709168092000109895850),(226,47189460052425859839010432891090083866),(229,114852565058373786924490781),(230,13577884615423382650984),(232,9335137998013873062076),(238,12322816898390254821383),(239,1585335794821431325),(240,1139543210836074669),(245,1139543212648169641),(246,1040450275608486038),(247,1558357079218642970),(248,14429921343),(250,1058448728514699406),(256,1441220604597854264),(261,139100771664029),(262,139100771729565),(263,1441214007528095791),(264,129205234262155),(265,132505983983792),(276,106114953126033),(280,9187564038826052911273),(283,8855504605810728960144),(284,1080969475564880016),(285,1121531561641844793),(290,5608458770086332391440),(291,4206091864026900660242),(294,103367511526622777727115286),(295,116010960453811),(299,1139516821147680944),(300,76473487400253688637006030),(302,1108019662846050418),(303,114859759342597481028894773),(312,56523739179593322934091839),(313,1094497319091937461),(318,113809789468811),(322,626472924587552504399689031887),(323,106115288629401),(326,119311441690777),(331,13023932804574365761586),(333,136351858401432),(338,11585037196439035723823),(339,4722897940614983598106),(340,1414163272302936090),(341,9298086833846011830353),(342,1414162721943142426),(346,549707643727137084852950614150),(357,103371053648268698405306390),(358,132502896615563),(359,11806492703664504217625),(362,37478951172067865624117276),(376,1139534414541709485),(378,1581072),(380,616566985867709923647262564411),(382,7600761199081552486428),(383,219906621038638),(386,4722897943363964043312),(390,12885418031),(392,1585329197751697425),(395,75264524642109967228846280),(396,179775788908616),(404,235308374212655),(407,74357498236005668575912142),(408,193522435891288),(409,6937391257021560563716393039151176),(411,1089974476467544234),(412,75264709154589999267184809),(413,1139525618113151085),(420,8855446079355061403737),(422,4722897960957358096413),(424,34154847912501202261254158),(428,1585329197751697487),(430,9187586567270758285458),(431,596756922740528242234702028969),(434,1585329197751664719),(437,132505379938511),(439,8265006121920630620221),(442,1080987069696835665),(443,3948040115574261555214),(447,4169450602750334599185),(448,3394570245418630242318),(457,63140926257732844179407098236942032968),(458,37782510927659966860230685),(459,136352327991353),(460,136905372475516),(461,3579064705553996587022),(464,139104059367485),(467,5756032738067560767504),(470,1504246261309063238),(471,1504246261309063182),(472,1504246261309030414),(473,1504245711217672206),(476,596757225156504630374375481510),(477,76171514204273961841918163),(484,1855545175393804336),(486,14965981262),(490,8966135555948537143477),(492,9298239945236414079055),(495,623997044508986249648944201902),(499,116562259992721),(500,1121528812326690992),(508,9335174030110903435433),(509,1085494517279613073),(510,1067481219825541326),(514,11806492703664504242205),(515,9335169527061703041229),(518,4243124979158011674630),(524,594278926599015239825683587153),(527,7545972485668620737230982064013362),(528,136349642924089),(530,127243722573444371188432916),(531,842274846687944858),(533,36271648864106050285371436),(535,75264524642103368145567896),(536,11806461178467313852433),(539,69521425946094587946270859),(547,12618104419557713788998),(548,12618104419557713788950),(549,12618104419557713690646),(550,75262753556493017099337870),(551,1121530463943221474),(552,135796196319257),(553,3948040131519461859342),(554,36574175471422335386845231),(559,31133418919791602235334678),(572,71032915140390865480040511),(574,1837521980254421017),(578,3481903),(583,128658296430691),(586,123709622419609),(592,1112498519569260690),(594,1049465168827113642),(595,9335174031210079502548),(596,1121529913046163637),(599,198094285300995605387404460049),(601,190221686292554),(602,8671010148973494362175),(603,190221686226970),(604,9187591041181961060522),(605,190221015138330),(612,9113777069130230915277),(614,4766935777286482496132558150025351),(617,299615645461891783584133873686),(619,74357903600448996786003997),(623,139103053611165),(626,138553499295900),(627,34156139337732942140547119),(628,202868486225982),(629,41211017378985272475168485672222105775),(630,38689869415704834083577878),(631,7140032177226189398194074076061783),(632,1585333595798102089),(633,118211392782471),(634,104576326562176978068389894),(635,12322888959833724805134),(642,529877026683603504533556674602),(645,96719378807960052919926831),(646,1585337444088905816),(647,1585337444088905808),(648,1585337444088873040),(652,9187564045975026393257),(655,139104932995265),(659,9298023808193999020188),(666,79170139185167),(667,1121523315305357481),(668,126450884206631),(670,1040428282691272873),(676,106115557187752),(677,554662729721712285920464666768),(688,136355683942519),(692,8744765612167649624208),(693,114363102478471),(694,111225898279994890608189457),(695,62481017786297585044886326282075963464),(697,7302553858654858209397898622861382),(706,42041886295829223657404390413010542744),(707,2596448046424401919948344428838960),(708,76473745663680668939780263),(710,5030631862748276263157399928823974),(723,8670987647470515396778),(725,1139547611231772898),(730,1134971983793684542),(731,6125896836928353128327527828676622),(734,75264709041984614346195125),(735,104581381609634144050708506),(736,75264524642109967430238414),(742,1058458625931321514),(745,9187564032779745624237),(747,1080994218401956011),(749,76171182140359338062487722),(751,15827837887833084313622),(753,2596448046424401955981539494314040),(754,4169450606599229603919),(758,38689980181750313241788466),(767,4612222010010534109213),(768,896306371691534365523446489162),(772,9076883581533171556518),(783,9335174031208602861721),(790,940939013525417482116043071517),(792,111225344855148633803726895),(800,9150688575525389566132),(801,626472622208523650349258932396),(805,9335169527061702738093),(819,36574396877392164984201263),(821,15089729419809256800296),(823,1085497266461343889),(826,9076798002144061022343),(828,4722897943363964076088),(836,131957033476281),(846,1558308699163516954),(850,38689980145717117974986794),(856,1085494517749383337),(863,233105055989822),(876,213856219643910),(878,1892567),(879,69823805015486530030190735),(880,213308745809960),(881,16241320023),(882,222652312666118),(883,76473745677191467822153941),(884,224853617901608),(885,309521584070576447955929595929),(887,4722897960958163550270),(888,3547451),(889,316950433158366403937411129404),(890,8633913992795529773222),(891,2957581),(893,38689205310393034637434897),(894,9335151511563211866284),(895,3547409),(896,3186967),(897,3350807),(899,626471413319574999823797420203),(901,3514653),(903,126034796753829742013726740),(904,69822365957758153963716671),(905,1139543212648366288),(906,237503102500926),(907,1139547611231617208),(908,3186983),(909,1049437680969285774),(910,3350823),(911,3187015),(912,222656742391880),(913,75264598474125007253766312),(915,16309346519),(916,1121531562716274869),(917,3547439),(918,1099002567986659442),(919,69822365953250156289835071),(921,3416379),(923,579425459811504062688765771947),(924,106115422871725),(929,4990044728579562079034339897237564),(932,3547457),(933,563014831117631550),(937,224306009833544),(938,121510599155912),(939,128655343083563),(940,184176788553790),(941,109412615340170),(942,76473745650166570851860680),(943,121509860958346),(948,3481935),(949,3514703),(951,623996742093032377856596467912),(952,623996742093032377856596476104),(955,626471413208682846405227020459),(957,3514711),(959,14966218835),(960,3416411),(963,3514715),(965,103916265373864),(970,67708074123674889355853998),(976,264950301862821598836293976102),(977,3449191),(978,75264709114048804916887704),(981,13356005721448725102671),(983,36271648864101102483046444),(985,3416427),(986,1121502422705283248),(987,9335174030110903435477),(990,127008090284167),(992,36573880323514957748928556),(994,1121531561172869304),(995,36574286196933771584536624),(997,1053958323832209555),(1001,14966702233),(1003,626472622208289437329911087277),(1006,8670987641421523443850),(1009,4722897943363561316369),(1012,968358591810584710),(1013,132504104632497),(1016,15503966322),(1018,4612231017210392854588),(1020,102816753819802),(1021,9298240005718076661856),(1023,4722897943363964076080),(1024,1062978719843991756),(1025,316950433342874388617702899774),(1026,230906032734270),(1028,38689869442724232757370942),(1029,9335174029561348718773),(1032,1080969473349263407),(1041,7600923328665922953231),(1048,1117015867252736089),(1049,1117015863091470423),(1053,103915929821352),(1054,9298122867041077305433),(1055,123160135016604),(1060,7895909108658951888924),(1062,114363102445710),(1065,114363102445713),(1067,1134986277444886544),(1069,9297595906298296623152),(1071,842269899086971035),(1072,8264925050529462878257),(1073,1139534415615697111),(1074,4722897960958163615806),(1075,1080959577744744497),(1091,8855491099955487432747),(1092,12766200854577230307354),(1099,2031745),(1101,1843329),(1107,4990022473165680667865276511502350),(1111,103371422682229364935557142),(1114,12322861933837510909966),(1115,9187586567820849619097),(1116,9298167937122211668057),(1125,96723215838848410381172784),(1126,136355684073591),(1129,9298086840439994327101),(1131,316948317316803132304418005054),(1134,8356949506672031031458462607851545),(1136,12322934001327489499206),(1137,14832836817),(1139,136354878636151),(1140,1540294300385599510),(1142,4612217478921706668061),(1143,136349643186265),(1144,3449209),(1145,12416393279),(1146,1094503917638443206),(1148,1080977166776803345),(1149,309519165923766788373600247825),(1153,8855446057364291846193),(1154,83022926962826),(1155,227057742037054),(1156,38690090871222504912306232),(1157,1826902),(1158,4722897960957895114814),(1159,8855473062466563088465),(1160,95668787273871),(1161,4464634545523806371902),(1162,38689574267799654126444561),(1163,2015383),(1165,134702725243050),(1166,8523373161384681005198),(1167,38688541105998743982129169),(1168,1058448728514674830),(1169,38884462646547523806025379523173154863),(1170,1441214007528063023),(1171,1080949679992873053),(1172,235304079245374),(1173,1585329197751664657),(1174,12482781247),(1175,16643973207),(1176,16644751479),(1177,16644882551),(1181,1094477525801844870),(1183,1085496714558021771),(1184,3579028678956000976922),(1185,139104596893867),(1187,1139543212648317130),(1188,3121505),(1189,15503966423),(1190,80273946492974),(1193,3514721),(1194,316941969755170285812619534353),(1195,1139543212648005808),(1196,1040428282691068039),(1197,1040450275608510671),(1198,9298244509318174343337),(1199,3383643),(1200,4169446099150103339037),(1202,1121528813870096557),(1203,4722929492201660964893),(1205,3099395317540793450536),(1207,1040449725382910154),(1208,139103322218696),(1210,100954161428872561093558286),(1211,3449175),(1212,3383639),(1213,3088727),(1216,136353803935833),(1217,136354475982937),(1218,2892119),(1219,3416445),(1220,128105185640615),(1221,106114953126063),(1223,213310893555784),(1224,1139543212648267964),(1225,9187573042176412975271),(1226,1139516821147631770),(1227,8633923006042299809964),(1228,12550627462),(1229,139101979648157),(1233,1058467422225785007),(1234,113811198787734),(1235,1085473625686343855),(1236,1139547611231699122),(1237,16510623951),(1239,3383631),(1240,2892111),(1241,4722897958208713244698),(1243,1058470171071824010),(1246,9298280537558256320614),(1247,1139547611231748312),(1248,792338148881836467957459828792),(1250,9076883578782177681577),(1251,16644833409),(1255,1134992872366907451),(1257,1914089222441812010),(1262,594278926894212714844285698190),(1263,3481969),(1264,138553498763357),(1265,129206173802669),(1266,1080987070167130256),(1267,8523395675534191083655),(1268,1103511113872875695),(1270,9335174031210683146397),(1271,1089974476467503274),(1272,3449203),(1273,8634076139426088599690),(1274,1990871),(1275,9298244509318241452204),(1276,76171219020309195453202601),(1278,623996742093032377855052742828),(1279,136352328261805),(1281,74357424381469331744735432),(1282,138554573062273),(1283,8191322756459936202887),(1284,38690090871215907842539576),(1285,16712130646),(1286,98967926169768),(1288,8633918497494601515146),(1292,15385116046009188368434),(1293,1117028512710705267),(1295,117657945956491),(1298,8191291231259122057351),(1299,8633913992245169733770),(1300,122056125636623),(1301,999913480378474635),(1302,129207784136843),(1303,82209907568657337390530567),(1304,129207784038539),(1306,1139543212648317098),(1308,136347831410803),(1309,5131994362031249055786720396034104),(1310,8855446014478036377617),(1311,1058448728581857422),(1312,1139544862318485724),(1313,11142585555746422120462),(1314,11745247375),(1315,16712130787),(1316,1117027414004408500),(1317,3481963),(1318,139104060407989),(1322,96218677321870),(1324,9335169527061703000269),(1325,102816753819818),(1326,132505044328583),(1327,134706416214162),(1328,76171219020329538498928782),(1329,10268893322),(1330,76473450484245341574242449),(1333,96218610016391),(1334,1085491220020134095),(1335,1139544860908855483),(1336,13577871088677286715472),(1338,1080943079768596527),(1339,76473745663680668939722921),(1340,1121528814205796521),(1341,113810661916807),(1342,14899101782),(1343,16643973235),(1344,13577366650333239574576),(1345,7084252354570109820987),(1349,8855301946026721869968),(1350,9150670557827942711496),(1351,123709622509772),(1352,9076766471994505019527),(1353,136904298930380),(1354,133053592002706),(1356,1089973925570625682),(1357,4612231017210124419128),(1358,76171514222288910174322900),(1361,129204361674891),(1363,9335151511563212128460),(1364,1013427574037168262),(1367,228707009478718),(1370,869297544030929050),(1371,531486882799255599),(1372,139104060383445),(1373,4243165515952637394966),(1374,977398780709625990),(1377,1121531563521802409),(1378,35667591841224500661862474),(1379,38689980141187128122269722),(1381,38689980141205272211873854),(1382,4612217496515235102782),(1384,16577749207),(1385,3099408829990284967942),(1386,1108012515953549478),(1387,75264709082526907604025494),(1388,139104597278893),(1389,130304812941480),(1390,11806479192865823457309),(1392,1139516821147631786),(1393,12322888955985366491143),(1394,1121528813870252208),(1395,316948316947800696835816341526),(1396,3210107309380807507974),(1397,1121530463204991160),(1399,3948044635120364765226),(1401,1040449725517127830),(1403,999913480378343563),(1404,1008891537675518010),(1405,4722803382616941281306),(1406,1860057022566555707),(1407,1139539913509298381),(1408,1108009767241400434),(1409,38689205292379186219532358),(1410,563014828969910320),(1411,8670987639222433071242),(1412,38690238445164649228255261),(1416,1094478076094881962),(1419,38689980181750314315694142),(1421,9076897096180008927444),(1423,69521425946094587946287304),(1424,1040455773703315625),(1425,38689980177234069566242842),(1427,1035929630933377194),(1430,1121523315976634537),(1433,74357498236005668575887560),(1434,129207784546474),(1435,1121530463808970968),(1436,1139547611231781084),(1437,34156139337730742043402257),(1438,129758143275051),(1439,76473745663680668939780273),(1441,71032878418060948539039944),(1442,9298240006267967250602),(1444,1860057022566424638),(1446,3210107311030276784134),(1447,5030646720749015262805150339236008),(1448,98416425255046),(1449,1040455773166624934),(1450,1121528814205984976),(1451,1504330932227276814),(1452,4169432588351825117201),(1453,1053937981860438159),(1454,1842029975445053484),(1456,1121524415823511724),(1458,1139540462862344379),(1460,4464643543925961392190),(1461,1139547611231781052),(1463,34760565385583354886938703),(1464,136902151184556),(1469,4612217496515906306110),(1470,129207784521837),(1471,1139544860908806301),(1473,37783396492985339442823197),(1474,3210111814629904146450),(1476,9335137998015013961932),(1478,34760602292582300919717967),(1479,4612217505310187151407),(1480,14020088512500852293692),(1483,1139543212648267957),(1484,9076888077435143315591),(1485,1062978719844114637),(1487,38689979938519097375277094),(1488,37480832969660159670714408),(1489,9335169527061367455961),(1490,114852675792886373922201692),(1492,1058470170803527855),(1493,132506990485703),(1496,1094503917571096749),(1497,9335160520411197169845),(1499,871584748658467005222938746972),(1500,116009685147786),(1502,871585959134056320822714302561),(1503,134702188298408),(1504,3579064712151066451994),(1505,9076892583233458749586),(1507,76473192009122789901680778),(1508,1139516821147566234),(1509,132506990739537),(1510,35666890639749924906205213),(1511,1139543212648243401),(1513,38689795660256485415706641),(1514,9076843046387410387112),(1515,12618090917005236035663),(1517,1058452027854921882),(1518,9298244509318174744777),(1521,139100906021032),(1522,74357129233564151586283658),(1523,74357461319992925412966534),(1524,71032878404550149320851595),(1525,1139544862318362829),(1526,15436791927),(1527,16711999710),(1529,9187523510829668040878),(1530,9187586567821520969938),(1531,132505379938449),(1532,136903762043084),(1533,74357498236005668777279694),(1534,136903761952921),(1535,76171514222288910778302665),(1536,136901614207129),(1537,623996742129880789318294290492),(1538,136349576077401),(1540,1139547609687875765),(1541,9298280544713001541833),(1543,38689795660256485415977008),(1544,134706416558269),(1545,1139539913106366621),(1548,1139544861982597307),(1549,1085495065290580110),(1551,13355929156955920621615),(1553,911200342474988358849300062256),(1554,76169411027718040785748122),(1555,1058449279075877039),(1556,1121529911972421813),(1558,623997044508986222157462077609),(1559,1044962122311327951),(1561,9335110971468507898056),(1562,9187564043225576104141),(1563,8670969628123868012742),(1564,102266997989527),(1565,1139543212648243404),(1569,1630397080533745738),(1570,76473745677178271937659064),(1571,61479310120984488912296079435240144968),(1573,1558304301116940314),(1574,9187564043226314031272),(1575,133055471313042),(1576,38689980168229619157819454),(1578,134702590951592),(1579,4243192538101029683222),(1580,1121523315305160857),(1582,8671010152272834715817),(1583,38690090848697359413002288),(1585,15975159617400802197518),(1586,1540294300385599558),(1587,111225898316026437949849648),(1589,35666706271399375735930902),(1590,190773858320446),(1591,9335137990867584409801),(1592,1121529362552316105),(1593,851283145991192733),(1594,9335174032858675609781),(1595,1139547609687883957),(1596,76473745677193667248193745),(1598,1139544311153000629),(1601,4888640139939974792731066107494576),(1602,8892375600151817486536),(1605,9187586567272771625129),(1607,9335151511563211866289),(1608,9298023808193931870364),(1609,9298280542513239957673),(1611,15704121419),(1612,9298023808193931911324),(1614,792726998207307791),(1615,1108019663920054386),(1616,103916398977117),(1617,1286160),(1619,9298275989428407902297),(1620,1058448728716075162),(1621,114852675792881974466011165),(1622,129205167079563),(1624,117654254460953),(1626,851283145454321821),(1627,103916399558813),(1628,11806479223652350410805),(1629,1819489987075645487),(1631,702640713217318928),(1632,4722803380417515184157),(1633,1139543762806513837),(1634,6899893027717902352523),(1635,105561505636416),(1636,9335137998014611202235),(1637,132502896590993),(1638,1058449279075868826),(1639,1094503917571219669),(1640,72846377854976078946623630),(1641,1085463729074946190),(1643,8191286724913870004363),(1644,119311374639250),(1646,8671005638774582501510),(1647,1108009767711449202),(1648,139102986346675),(1649,113257281757265),(1650,10470006877),(1651,123709823844560),(1654,1139544860908757149),(1655,1085463728604979342),(1656,9076843046387410395305),(1657,114912791191690),(1660,1058448729185837225),(1662,8892389116999019921579),(1663,131955220553809),(1664,103367511472570785770102806),(1666,1085466478122492076),(1669,609136020754357694537386868879),(1670,1089973925906169995),(1671,72846045570359781437407376),(1672,16711925874),(1673,67707557569739948162424879),(1674,8929093429219252453522),(1675,9076838535089524097190),(1677,8523413693780991524998),(1678,31131758528153741401669642),(1679,9335151502765642449052),(1681,1121531563520893017),(1682,1826894),(1683,9076843046386672459942),(1685,1108012517093924999),(1686,119311173255368),(1687,9187586566722344992934),(1688,9298244509318241558704),(1689,127007553347719),(1690,1504315530608689166),(1692,1135035756072149085),(1696,1121528814205796553),(1697,13577312602188029632529),(1698,12886327359),(1700,76473745659151227903410351),(1701,9187577559522553233577),(1702,1085496717980590253),(1703,16577781874),(1704,846779546095444138),(1705,846779546095444141),(1706,1121528813467541680),(1708,9335169527061367193780),(1709,842272098110234792),(1710,9150593952648576835612),(1712,999901931882307726),(1714,1139541010403442861),(1716,9076892588182670459046),(1717,2015447),(1718,2040023),(1719,101716571013289),(1720,12886425663),(1721,9003105606939358675099),(1725,9335169526511208620205),(1726,842269349196808334),(1727,74357461319972032611500170),(1728,10469777501),(1730,96768768688274),(1733,9335137998015349260457),(1735,1504261104783188038),(1736,1504311682318065678),(1738,130304208887976),(1740,1085466478122492072),(1741,132503232192687),(1742,1139540462124204220),(1743,1053944579802652841),(1745,1121528814205984944),(1746,1139547610761617589),(1747,9335174003719671251113),(1748,8892344075504718643412),(1749,1139544862318485692),(1751,1558308698827866138),(1752,864776896872423488),(1753,1094503917571219657),(1755,74357498236005666092597415),(1756,1139547611231772903),(1757,1040427732398391434),(1758,139104060145757),(1760,9335174030110903509197),(1761,136349643120727),(1763,136355683213429),(1764,7896134288640320413774),(1765,1139516820946280621),(1766,96768768655499),(1767,128104850071694),(1768,8634076139426289926282),(1769,1121502422705234089),(1770,9298280541963685331113),(1771,102816149790859),(1772,846779546430816403),(1773,103366643851411),(1774,9335174030110903369933),(1775,1585337444088799309),(1776,74357498204473872100819033),(1777,8634098642579275219111),(1778,1058473471284658290),(1779,113259361722383),(1780,136353804386393),(1781,1008925627905581208),(1785,9150233632238566301712),(1786,1121528813870252205),(1787,100949106403997718168330257),(1792,7453326875124634099821),(1795,79172421296209),(1796,1008919573410086987),(1797,1139513522210095258),(1798,1523775),(1799,1139516821281865896),(1800,1139547611231748280),(1801,8265006119719191371840),(1803,12987084341976316370961),(1804,1558298802887548957),(1805,792729753027199111),(1806,1824026575072108616),(1808,98967926202513),(1809,1837537373954220104),(1810,614092617278932527195276755086),(1811,37783101309056310873382959),(1812,1058442681200525451),(1813,128105185681579),(1814,1121530463808970936),(1815,9187573052624927580329),(1817,579425760714622238660811366566),(1818,963885233048445062),(1820,8302034753247350784207),(1822,15436013683),(1824,1139547611231649980),(1830,1139543212648169648),(1831,139104060121269),(1832,111829992263927382047121458),(1833,76473450479738993033724076),(1834,1139543212715114672),(1835,9335174031207529119901),(1836,13429788193594314154028),(1837,1139544860908789941),(1838,1121524412400894064),(1839,13355960682153647923242),(1840,76169410716924030724079678),(1841,1121528812326486185),(1842,79169199677487),(1844,38689205310393034637189134),(1845,119311374639259),(1846,7121285484550198460570),(1847,136904834941030),(1849,102816485367922),(1850,5050916749743089991883889011466409),(1851,1017936124017287282),(1852,15436013655),(1854,616568497505045712391198146712),(1855,1121528812259319953),(1856,842269349196734606),(1857,9335151511563211907253),(1858,9335174020214291865753),(1861,1080963428250927248),(1863,16107184225),(1865,9335147007963584495797),(1866,5132066198221377662967195737981080),(1870,9150593986187239162008),(1872,9297807593624872656977),(1874,76169927396920719559073873),(1875,8855401009271242760281),(1876,1035945572509343772),(1879,11678195775),(1881,36574175471422335386771481),(1883,12322934006826255638598),(1885,626472622208528154501192302766),(1888,76473450479738993235148974),(1901,7600743172038122463310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2567254 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f4a284c00f1799 0x1b4c60745138da6 0x145e36386f28a2b 0x5da28ec6511645) (w 0x3c03e41778c9a 0x60636b818080fb 0x200a08ac51f0229 0x1b2458445218d8e)) (q (w 0x151e3668c5e8a7f 0x39d21efc65707bd 0x43466245198a32 0xbee17d850a8a9b) (w 0x39a1afc22106bd 0x19542c240e7800e 0x153e36b85e28a17 0x27a2a8c2e50fad))) (q (q (w 0x124432409f8512 0x159e3688a3a8acb 0x15de18080490611 0x24a2c1c1db1d5d) (w 0x5541184093804e 0x1f6365807c8463 0x3942264c6c10991 0x1b4c62845858c9e)) (q (w 0x153603c854c8b17 0x15422cbc65311ad 0x13ec266455182b2 0x166e2618742899b) (w 0x14b22ddc4fb1905 0x1fc0b345d18afa 0x2dc089861a82cf 0xb7415c8a6f1ae6)))) (q (q (q (w 0x1ab41d28b6a8227 0x15f42bd8be30642 0x2f8c35645e38c66 0x1d54471896e8be3) (w 0xc48e8be48be7 0x346c5a98d2b067a 0x182e1748c7c8c07 0x183e425858b10a1)) (q (w 0x231444184d71095 0x20f4090884889af 0x194c4864615921a 0x219230bc883110a) (w 0x186a30cc90d1d4a 0x11bc3a5461d9872 0x143c261883c8c57 0x56a32ec43b0a22))) (q (q (w 0x15e4678466999c2 0x16a2339cd4d02b6 0x24fc10d85f919e6 0x7da353c5c7034a) (w 0x1ae651886b5968a 0x28c2fc8e2b0be9 0x21da051cb350b8a 0x17d643688751d6e)) (q (w 0x1aba35ec95f0965 0x82172c2e51aca 0x26da363c15b034a 0x26bc5ab46b98d72) (w 0x22f43fd86a48d97 0xeba366ca051146 0x2b6c59c46d186f2 0x29c418a46d59c82))))) (q (q (q (q (w 0x28c5c446d78d5e 0x1b6e67189268147 0x37d2172c2e502b5 0x76459c46ed878a) (w 0x130c45641d99c82 0x14b46f18e328de7 0x7e2382c21d02aa 0x223200cc01b0032)) (q (w 0x6e4e7884305a6 0x12da386c63919d9 0xcac22343ab8756 0x168c6ca85ac888f) (w 0x2484085875a8b47 0x10b44718c848b5b 0x111e22388728e63 0x1cd644c83cf111d))) (q (q (w 0x29e239dc2211cc5 0x18dc227473d8b8a 0x35403f802a8e87 0x3384696861a8e9b) (w 0x1ffa30dc15b0c72 0xf2c711474f90ce 0x1b821e5c50d0a22 0x5ec34f825f038e)) (q (w 0x71212fc309060e 0x173c35741c586a6 0x94a184c4df0642 0x319c44e42538162) (w 0xd4e0248899112a 0x312a370cb6b10f1 0x1c1c15b475198da 0x1c1e170824b1d26)))) (q (q (q (w 0x23723adc6331585 0x83c43b476188e6 0xf4e1e9856c8ec7 0x24322b6c2070bd1) (w 0x9bc72d411b8236 0x243426282fc8edb 0x51417e477390ca 0x17f45ff47758276)) (q (w 0x126432b8b428efb 0xe8c57244938926 0xc7c0be44999b46 0xc841b583e882fb) (w 0x1c5c3ad878a87d3 0x11b448647859c82 0x39340f582348f17 0x1e7632d8d688f2f))) (q (q (w 0x1e123cfc93b1951 0x2e6c5c4478583b2 0x60c62647a78b86 0x20423d8cd2f1b46) (w 0x2c421f8c3f107de 0x29dc6d347b985ae 0x39f23ddc7b902b6 0x195430f87171526)) (q (w 0x36cc190461f8c66 0x74438947c9999e 0x1f3e1e8890c8f9b 0x207a274c4e90bd5) (w 0xc122c2c81d0b0a 0x7c51247d190ce 0x205c4958898803f 0x81c28a47d59126)))))) (q (q (q (q (q (w 0x17451580508faf 0x1460378af70706 0x2c1437785e100f9 0x32a46488ccc80bb) (w 0x1f63c384b680df 0x2a2a1c1c2070609 0x161c5b444b782ae 0x199c1038301061a)) (q (w 0x17862e385a88b0f 0x199e695816b1c49 0x79a2edc5db0b49 0x1acc10485eb02f2) (w 0x9454841798d76 0x965a98d1b1222 0x18d4230861d0d1d 0xce2207c501081e))) (q (q (w 0x36457943398b02 0x20403d80090826 0x10845c14413923a 0x15d443d8dc30c3b) (w 0x2c1d48841039a 0x1f0a359c86b0aba 0x1acc1bc84cf0d7a 0x2c20488751082)) (q (w 0x148c2018aee8d67 0x2940ad83d504e6 0xde42cd88770442 0x7e40fd8875032e) (w 0x21c46be872f00de 0x13f40958131025e 0x1b7426782d30d86 0x21e46a288410cb6)))) (q (q (q (w 0x21ac34a800b1ae2 0x4bc39781fa8d7b 0x1f660d686c30262 0xea443786b31665) (w 0x50c35e85fd0a62 0x18c229887117ba 0x1d440988fb10ee 0x1f6443a8841099e)) (q (w 0x1a546b88d45009a 0x21ea359c86b0016 0x229c23384890c3a 0x114c43881430d66) (w 0x18c03a81311026 0xde442084cf0d7a 0x351402687d910ea 0x114e005886b1ae2))) (q (q (w 0x21bc73789830111 0x1dfc28084fd0a2e 0x156c2aa86c30646 0x133c29984530e5e) (w 0x17f4298884105a6 0x1f6443a83790d7a 0x21ac6b88d45009a 0x351402689170016)) (q (w 0x130c033887488a7 0x13443888130fb2 0x35c46a2813d0272 0x44400586b7001e) (w 0xdec080445388a6 0xd457d80cd019e 0x406237840909da 0x1b0c65b813114a9))))) (q (q (q (q (w 0x19c43a81ad199a 0x4e443888130986 0x1adc007804d027a 0x35c408381110016) (w 0xe045148c6a89db 0x1eac2b943818d76 0x1d9c3d687b30f46 0x11cc1d987210eca)) (q (w 0x4d4041806308e2 0x131c26585250d76 0xde419584090702 0x4ac36140838016) (w 0x21da1d9c04d0703 0x29ac110881311f6 0x30940ad893b1c36 0x140409883d51afa))) (q (q (w 0x21ac42086950016 0x35f403788750a5a 0x1be34a80370262 0x2dbc3108d231b8d) (w 0x21bc4388ac5006a 0x1adc28084fd0efe 0x21e422988730d76 0x2b12238c00b06f2)) (q (w 0x229c20184891b8e 0x20ac041886f1a16 0x204c1bb88710286 0x11c409a806300ea) (w 0x1f7443a848f06f2 0xecc03788790a5e 0x21cc00583a90d76 0x2104267804d08a6)))) (q (q (q (w 0x9c40fd406f89da 0x1bc00180790356 0x2052037c04d122e 0x50c09f88831c2e) (w 0x21ac037892c8107 0x2c6a037c30d10b2 0x18a443c865b0a56 0x1074061870f0c42)) (q (w 0x2ba45e080f715a6 0x11bc0ee832510e6 0x20ac3c7843b0656 0xdec1b988411d5e) (w 0x1a45ab83b10df6 0x2784287878d135e 0xf441d486b70276 0x21c400581451026))) (q (q (w 0x77603786950292 0x11dc06186290e1d 0x13d420680f715a6 0x29f41e88ae3064e) (w 0x21bc280894b10e6 0x20ac42083b103ba 0x1e3c75786fb00d2 0x143c3c6895f135e)) (q (w 0x2c0a2881307a2 0x21c435b813b13c2 0x216403786950292 0x152425a82ba83bb) (w 0x1bc70681ad18ba 0x14ba193c87303ba 0x8944c586b50f72 0x1e7a1bbc1ad147e))))))) (q (q (q (q (q (q (w 0x1fc3ee852f0252 0x14cc706837700f2 0x2c1d48695064e 0x28ba193c1dd00de) (w 0x3e44a0402d805a 0x1ba1bbc00b06f6 0x19c42742f585ea 0x417f437b901e)) (q (w 0x1b44625801301ee 0xc0443a800b1b1e 0x5141bd837703b6 0x1e344af89af001e) (w 0x278400583d10a1e 0xbd435b81490276 0x1bc34a832703ba 0x6037814910e2))) (q (q (w 0x228a009c1310d85 0x1852037c8bd0ea2 0x3de00086950d92 0x776141847309a5) (w 0xc1217ac6c51611 0x255217fc20304fe 0x192a193c28308fe 0x7120f0c79703c2)) (q (w 0x14fc09086790e16 0x343a090c4d91252 0xee21bbc1f919de 0xdee2bc81690442) (w 0x6b452d891b0d19 0x61c37a43b98d82 0x68405e440d82aa 0x10e631f8438883b)))) (q (q (q (w 0xd7c082857919f9 0x14c40f48554820b 0x114e3608ccd0576 0x11c66fa8575065d) (w 0x1562082c2210209 0x30da23bc18d0306 0x1ca1f1ca8f07c6 0x11cc2b3407382d6)) (q (w 0x19b433c44b58506 0x131e18080490cca 0xdfa265c64d0f15 0x25c452c44d38b62) (w 0x34c402a89f689db 0x1d646c744f5844a 0xb041818c228a2f 0xb2406082008607))) (q (q (w 0xff466888008183 0xff467e8b3287fb 0x119c3d2883287fb 0x15e63ce88788ab7) (w 0x187625f84c1131d 0x1e0435f843f0965 0xd7a314c7650ed2 0x190c1bd8b211296)) (q (w 0xdee29885510532 0xc443c6895f0d39 0x1546079880d10f2 0x4a403f893b1329) (w 0x56c31c81128c7f 0x109e21381850566 0x6ac213863f03f1 0xc5439c8d5113ea))))) (q (q (q (q (w 0x18e43bb442785ba 0x87410b815b0f72 0x85e16e8427044a 0x347c4f285ad0781) (w 0x2ea43af81290256 0x33340918a2d0292 0x3332091ca6f05ba 0x204a213c2dd021a)) (q (w 0x4a449045ad86fe 0x14bc213800902d6 0x33340d680b50246 0x88c10b82dd0dfa) (w 0xecc15c4123844a 0x56c09182dd04d2 0x36ec0fc4123843a 0xdec3fc81290216))) (q (q (w 0xcdc0d682870356 0x85c09183151a92 0x4ac3fc41ab85ba 0xa1e09881f88447) (w 0x1b0c111815b030a 0xc546a481ab0cc2 0x107410b82dd0246 0x3a3c4324123842e)) (q (w 0x21dc36988708357 0x143c2048296842f 0x3d41ba821710e2 0x21e44ca823f028a) (w 0x1884661886f0dc6 0x5646ac867d097a 0x2d9416e81cf062a 0xa5e05e894303a6)))) (q (q (q (w 0x21b4438891510b1 0x12ba1bdc8751026 0x22fc45188611c12 0x21641ba88bd1036) (w 0x250c33e83808767 0xc540ac81d31ab2 0x2f414b82dd039e 0x18cc02a42978292)) (q (w 0x15616e8943039e 0x75c35586110701 0x15415b8ab504ae 0xade16e82970282) (w 0xa6432a83811569 0x15415b815502b2 0x1eea02ac2970282 0x1bf46dc85ab0b3a))) (q (q (w 0x15416e863316d6 0x167419b42978a3e 0x291c16e8c191cfa 0x14c42978bef09fa) (w 0xd843ca4299852e 0x56c6d384770a6e 0x13f414c863d0866 0x48c2978a4717de)) (q (w 0x2214cc29700aa 0x31a015c3450056 0x9d2055c4350156 0x10b434940c78512) (w 0x347c6d38189031a 0x31c15bc14902b6 0xb7409d82b90156 0xb7409d82b68157)))))) (q (q (q (q (q (w 0x95c0a28236818f 0x2ac063815704c6 0x138a055c51f1832 0x297c00381b71736) (w 0x30cc01540c78866 0x4a4093883f17de 0x265c656810b0256 0x62c0a480c70572)) (q (w 0x56c4f78da70306 0x2ac31e86a10866 0x48c16e82990276 0x20aa015c29700aa) (w 0x21dc4098b3b08a2 0x13142a840ab90e2 0x31e1a4846f1092 0x31c093c5ad10ed))) (q (q (w 0x52443885af10de 0x8bc0fe851f0276 0x15415c815b1b4e 0xa5c0158c0916ca) (w 0x195c2aa40c785ba 0x378409388708533 0x102450c41278d82 0x2c42c81e50e4a)) (q (w 0x4d415a80630752 0x1b8c43c8127047e 0x1c057814910de 0x31c52f82b3000a) (w 0x6340cb81fd045e 0x56c4f78da70312 0x2d9460486210b5e 0x147c14b802b14de)))) (q (q (q (w 0xae02a812305ba 0x31e31c824b0225 0x204c1cd806910b1 0x21c443981450656) (w 0x131443241138016 0x4ec4208931024f 0xac4188113138e 0x21c4091886f0292)) (q (w 0xf4457341138292 0x49c438424b8656 0x4ec42088970292 0xac6e189310016) (w 0x1894212412790de 0x3342228ad30186 0x1e72061c32d064a 0x21e406388f51312))) (q (q (w 0x13145ab84490186 0xc8c192832d169a 0x26bc4bc88b50762 0xf44288878d0f22) (w 0x5244208871138e 0x44c49880550276 0xac43d886f1b86 0x216403483a91056)) (q (w 0x144202ac1270246 0x15440940c38d9e 0x31e0a08055828a 0x44e0ac82d90971) (w 0x21c44e386c90731 0xefa091c0491136 0xb744cb412787de 0xad666189968567))))) (q (q (q (q (w 0xade32b8db70531 0x48c0248149042d 0x48e6dc8b3e8093 0x14d210bcdcb02b5) (w 0x56a114c86d0452 0x6b40c981f51afa 0xc966fa872285b3 0x1ae21c0c655116d)) (q (w 0x15f45fd4399834a 0x18cc0de87850daa 0xa4a1dfc5010d82 0x17546a9861f00ca) (w 0x2f8c2f886ab03ae 0x13f4280829702b6 0x368c2e38530852f 0x1242744425862e))) (q (q (w 0x278c0d489ee884f 0x2e141d7444582b2 0x12be295874288ef 0x12e649887271265) (w 0x21e2274c6211b55 0x18dc43c45358caa 0x155631c88788aa3 0x1912295c52b10f1)) (q (w 0x17f429845ab8bfa 0x16b630988788a63 0x942185c0490615 0x12428842518bfa) (w 0x1436024850c8a23 0x19da308c63310f1 0x12433846138092 0x104620888788c67)))) (q (q (q (w 0x106a20ac5fd0829 0x1242f4441b8bfa 0x18de02486988bd3 0x179a31cc0490d3d) (w 0x12434d45e78092 0x143e024850e8c7f 0xc1a31ac63510f1 0x1242f543078092)) (q (w 0x19164c988788bd7 0x2922297c5fd0a5d 0x12457346558bfa 0x19862fe8a9c8cb7) (w 0x2c0a332c04910c9 0x2ce443c46718092 0x19f60248afa8cef 0x242234cc049120d))) (q (q (w 0x1242b7469b8092 0x1a7602487148adf 0x2aba34fc0491009 0x12449446a18092) (w 0x1ad602486be8d67 0x18b235bc0491595 0x1244b3462d8092 0x1af62fe8c0a8d73)) (q (w 0x202235fcb1b10f1 0x17f45d146c58092 0x1b3e0248afc8d93 0x31c2369c5fd14b1) (w 0x12416746d58bfa 0x113e2278878859f 0x21e2371c0491219 0x17f468a44a98952)))))))) (q (q (q (q (q (q (q (w 0x1c3e2fe8d0c8df7 0x190238ac5fd1821 0x12458b46418bfa 0x1c964d488788e47) (w 0x1bba39cc0491691 0x17f432546ef8092 0x1d0e2fe8d588c97 0x324a321c5fd0c85)) (q (w 0x384443c47518bfa 0x1d9661488788eb3 0xa9a3b3cbc310f1 0x2ecc43c42a78092) (w 0x1e2e02487fe8eef 0x21e23cace4110f1 0x395c43c47178e2e 0x1e7659f88788f2f))) (q (q (w 0x14123d5cdb910f1 0x38bc43c45058092 0x1eee0248b9e8f73 0x247a1c9c0490725) (w 0x12427747db8092 0x1f9e0248bb689df 0x27ba2b0c5fd0ac1 0x2ec443c47ed8bfa)) (q (w 0x1fde2fe88cc8fdf 0x33023fec5fd1805 0x17f466147ff8092 0x200e0248bbc9003) (w 0x21e2285c50b10f1 0x12450445898b12 0x201e0248caa900b 0x3aea3f1c0490fc5)))) (q (q (q (w 0x17f45cc48098bfa 0xd60248034902b 0x232a40ec9f510f1 0x1244e0481f8092) (w 0x29605288789043 0x2a5241bc9ed10f1 0x1244d948438bfa 0x19e0248066908b)) (q (w 0x322a42eca7710f1 0x17f41dd48658bfa 0x101e2fe84068777 0x1472433c0491bbd) (w 0x17f419b451d8092 0xc160248304866f 0x21e2253c4a710f1 0x26fc43c41bb8376))) (q (q (w 0x9662fe82589117 0x21e2448c5fd14bd 0x12420243d587aa 0xbee02482fa880b) (w 0x21e204cc0490131 0x12435244eb89d6 0x9ce13988788d4b 0x232073c5fd01cd)) (q (w 0x1242cb408d8092 0x2fe02480be8b2f 0x21e232ec0490cb9 0x17f41ae41bd837a) (w 0x1856024861486bb 0x2a622f1c5e310f1 0x17f462748958bfa 0x12426b8878912f))))) (q (q (q (q (w 0x1866024861889af 0x17b230bc0490c2d 0x17f405e45ed8092 0x226e5fa8878817b) (w 0x21e20ecc1d910f1 0x1243b947078e0e 0x94e2fe82528ee7 0x21e2305c60b10f1)) (q (w 0x1243a7470d8e1a 0x21602480848e9f 0xf4a33cc0490cf1 0x12456343d38092) (w 0x22960248ba49143 0xf2a3adc75b10f1 0x12408d43cb8092 0x186c43c411b8bfa))) (q (q (w 0x1b5e02486d68c37 0x21e212fc04904bd 0x12404147278e4e 0xbfe02482fe8107) (w 0x21e230fc61f10f1 0x104c43c47c98f92 0xc9e02483268827 0xe0a037c04900dd)) (q (w 0x1243e843838092 0x176024805c8fa3 0x782453c0491cd1 0x1242c341e18bfa) (w 0x40602481008b0f 0x21e23c2c78510f1 0x1e7c43c440f881e 0x15b6024856c8f3f)))) (q (q (q (w 0x4823e7c0490f9d 0x17f420e41218092 0x114e2fe8452883b 0x132a1a6c0490699) (w 0x17f427644cb8092 0x145e024851689db 0x18a2060c0490181 0x1241bd46298092)) (q (w 0x126024824a86f7 0x21e2125c5fd0569 0xc9443c41238246 0xc961c08878856b) (w 0x21e21c0c3bf10f1 0x17f42124297852e 0x10962fe8444877f 0x21e2222c4af10f1))) (q (q (w 0x6945df44af8972 0x118e28084628973 0x65c525860100c1 0x1a9435a888315f2) (w 0x382435c85210d6e 0x228c00288bd0ff6 0x14864628001117e 0x220c088862d09ad)) (q (w 0x1a844c387810e66 0x21f226bc8c50002 0x1f1c43b45fd8002 0x1ae600088c48c03) (w 0x35aa3e3c4c51185 0x1ae43fe4879809a 0x22a60aa89f88ffb 0x15d45b881a10949)))))) (q (q (q (q (q (w 0x329c46248b1844a 0x1e2c3c687d49167 0xe5c37547d58d32 0x21b2375c82d113a) (w 0x1e466e406780ce 0x29fc18248b78006 0x1edc60248c18842 0xc8c43880ed0cb6)) (q (w 0x32c50f83c506d6 0x26945158cd7024e 0x13c02580790a06 0x16bc1778e548097) (w 0x222407d86a51082 0x56c0f486b30f0e 0x12c5f3886d06be 0xc02686510a62))) (q (q (w 0x6bc43a8197059a 0x1e2c2d783a08097 0x140c43686a50d6e 0x7f4112886b0d86) (w 0x10243288197009a 0x382a0d7c87510de 0x6e40f4c10b0492 0x7e46e6807f129a)) (q (w 0x6be0ac81db035e 0xaa430382c109d1 0x1e243c186f113e2 0x137c42080fb1c32) (w 0x1e9c291852f0c12 0x21a427e850310e2 0x6b436185c3172e 0x123a154c197009a)))) (q (q (q (w 0x12f42f78aef08a6 0x376c44886690d56 0x4ac09882b903f2 0x21a41bc86c305c2) (w 0x21d40d7800f0016 0x1340ab81590552 0x21bc2048651032e 0x6bc68281f8835f)) (q (w 0x1b0c09881a110f2 0x6be026800f10d2 0x123c439832b0f41 0xde40d7815d0e5e) (w 0x21bc097813110ea 0x21a443c86c3035a 0x65c026800f0016 0x1abc526883a835f))) (q (q (w 0x21cc2d784bd06be 0x194428286a50d6e 0x1dfc436886f06f2 0x6bc0cb85030a02) (w 0x274a154c53110ea 0x21c2166c6b50a4a 0xbbe4368e6f0bca 0xe8643a86a510d9)) (q (w 0x11b405f898518c9 0x193c1664453898a 0xa9413085ec859b 0xa9634e86f10482) (w 0x10ae2f4842b0bcd 0x199208ec3db0239 0xf3c33844e9897a 0x179607d851c8a4b))))) (q (q (q (q (w 0x181e33286dd1c79 0x12f4244887108ce 0x29fc23384e88c13 0x21c2352c86310e2) (w 0x1a9443e853f0a36 0x2104233860914fe 0x10b441f84aa8c13 0x21e475744ab8a36)) (q (w 0x78a255c6090956 0xec40cb894b0a72 0x1fb443b83750a2a 0x147c0a281fd0452) (w 0x21646a2825705ba 0x3694280887903e2 0x2c1d48bf9074a 0x1e64395800f10d2))) (q (q (w 0x21c4286878d135e 0x8a623384bd0a36 0x10244d18c970965 0x3c434800b09c6) (w 0x21bc0638d45097a 0x14343c6895f0452 0x12f4216851b10e2 0x8a6007886908ce)) (q (w 0x7d42628c970069 0x4c46be815b10e2 0x102436184fd0256 0x31c6a2886b00be) (w 0x21a4005846710de 0x2cec409405f801e 0x147c0a285af10ee 0x21e442c8d4516ca)))) (q (q (q (w 0x302402f848910e2 0x21a442084670452 0x21d202fc5fd001e 0xcac1bc887308f2) (w 0x21c422984c5006a 0x1b0c27e812f0262 0x21a4233804d0812 0x21bc43d800b001e)) (q (w 0x35140a4818e8453 0x1952114c2291d5e 0x29bc12b8cc91d16 0x1e344d785fd16ae) (w 0x21c41e880690a22 0x7c40a281491026 0x21a423388591a8a 0xe9600583a9001e))) (q (q (w 0x17c11484ab10f2 0x122c438405f9082 0x119c54d853f0842 0x29fc43d805f1082) (w 0x114e26286648453 0x10740ad44ab88ce 0x21dc276887c883b 0x21642338eb30452)) (q (w 0x21cc6b6887b10f2 0x122c41584870dba 0xbd2243c1b3151e 0x21ec02f884108ce) (w 0x175415942f594fe 0x30ec30044ed8b92 0x56412b899703fa 0x9a42d7826f09da))))))) (q (q (q (q (q (q (w 0x29bc5b286210caa 0x119c17a887d05ba 0xe5c2b342f590f6 0x29fc43d8467051a) (w 0x188418144ed90d6 0x1a644898ab70f86 0x13b4369887708aa 0xbd4435822910fa)) (q (w 0x1b74439848710e2 0x21646b6887b14fe 0x17c233860910f2 0x119c53f84528453) (w 0x360430342f580be 0x19e2181c05f08ce 0x12242458a7f072e 0xc0402f830310e2))) (q (q (w 0x8a44348841058e 0x114e18d8e9c8607 0x21c222ac58b10ed 0xbd6420848705ea) (w 0x121c438805f0955 0x8941ef448b9082 0x85a255c51f0932 0x94c344857d013e)) (q (w 0x21f427f8c2f0c06 0x100c2ff886d15e6 0x12ac43b87ff12c2 0x21a423388750a62) (w 0x121c43880df0452 0x19642418bf91082 0x38f4181886b05ea 0x2cf4087409f8916)))) (q (q (q (w 0x1e34378895f055a 0x1314302850d0f32 0x119c2e480fb0ffe 0x121c438822910d2) (w 0x122c17a8bf91082 0x261c316409f813e 0x1e343c786f112be 0x27c43e81df0f32)) (q (w 0x8a4434884108ce 0x143204fc48710e2 0x29fc046878d098a 0x21c404f882b0922) (w 0x119c1148869090e 0x1cc004409f9082 0x119c6c0866480e7 0x27c437865100be))) (q (q (w 0xf4c1de886c821f 0x21dc2d783a3073e 0x25c440984070d92 0x127424d8495029e) (w 0xc8c34c87c309fa 0x1944359877b18ca 0x43c438886f08ce 0x21da0efc05f013e)) (q (w 0x12d40fe82150426 0x1a6439f887b103e 0x188439142139056 0xfd40f58beb091e) (w 0x21d20f5c4dd1b82 0x65c020842b0a0a 0x1fb437285af0b92 0x14c0a9808b0d5e))))) (q (q (q (q (w 0x9e407282c105a2 0x21dc10a83050f16 0x30240ad817503d6 0x198c54984dd05e2) (w 0x1f0c37c84090426 0x21c463280170d32 0x20ac0668841021e 0x1acc3bd88e903be)) (q (w 0x21bc233805f0ca2 0x14c08b4041813e 0x1014167827f01c6 0x10443482c701f6) (w 0x5c34c87090e7e 0x20ac066884118ca 0x1acc3bd88e903be 0x21bc233805f0ca2))) (q (q (w 0x51c4094041813e 0x43c438804100a7 0x10608788710366 0x1acc3bd846711d1) (w 0x17c04f886f0ca2 0x119c29f88708117 0x97a071c87d1082 0x52436c886b05a6)) (q (w 0x33c267851d01f2 0x38c24e882b019a 0x1fcc39f88410116 0x1944020887d0d32) (w 0x22e02f809f10de 0x27e0a18149072d 0x21f4045887b1536 0x21c4233805f0082)))) (q (q (q (w 0x1dec4744041821e 0x10202fc6510d66 0x19ac2bb408b827a 0x3361ed811d0ea6) (w 0x1d4c1628b5d0609 0x189431384c70cda 0x87c03a81f8819f 0x1e3428840e382d2)) (q (w 0x3e653f84ae81cb 0x21a443e82c90cf1 0x45e27e87f0821f 0x4763a089870c7d) (w 0x1bba0bac1890f49 0x1cfc20241b38986 0x7ae3e3885483bf 0x82109c6ef0996))) (q (q (w 0x31a10bc1550342 0x15ec445422990f2 0x97e1b08d1684a7 0x55c0b68a451c51) (w 0x277c2f3427f8012 0xb4610782070e8a 0xbd63cc8749060d 0x1c84181c7ad0add)) (q (w 0x1344478863306aa 0x199434f86e30722 0xf7c43d8a7f1472 0x22c43884670a66) (w 0xd8629888770d2a 0x194453f848310dd 0xf141b386e30642 0xef6045887108ce)))))) (q (q (q (q (q (w 0x194453f8bf910dd 0x21c4233874a87a7 0xfd61e983db8116 0x14c42e08bd710e5) (w 0xea41e788771876 0x21bc045887108ce 0x38b2215c87d17f2 0xc2c0ad82770c7a)) (q (w 0x14c40fe82b719e2 0x2b946fa857510d6 0x1cfc1de851f1876 0xf4c1fa887d0d32) (w 0xc8c42944878cae 0xf84409848b98ca 0x21bc1de848710ee 0xfd4215886d17f2))) (q (q (w 0x21c4371869f12ee 0x121e1e984670116 0x2fe443783bd0915 0x25dc1fa842b10da) (w 0x22c43886e30d3e 0x662245c3d308ce 0x122c40941998a06 0x21c423386e307c2)) (q (w 0x662245c3d30116 0x121c24588771876 0xfd443e842b10da 0x21c423386e3077a) (w 0xf4c34f89770116 0xcce20483328333 0x21ec70e8a390605 0x187438f83328607)))) (q (q (q (w 0x63c43c8d44877b 0x10404581370276 0x6bc2eb8dbc831f 0x41c1058101199a) (w 0xac437882b1a8a 0xb9c0c78bf917fa 0x3c00585fd10d2 0x22c43880410222)) (q (w 0x1ab467086548057 0x21c40208ca1041a 0xab2080c4bd0116 0x3440cd824301fa) (w 0x1874390870102a6 0x30ec00b834f10ea 0x21bc43b805f18ca 0xa0413d828d019a))) (q (q (w 0x12fc37183970506 0x1ccc34f89770982 0x21ec34c873f0d42 0x1d2c43e810110d2) (w 0x21c401586650332 0x21ac1e984670116 0x1a6c1aa80ce802f 0x1b8c4358017100a)) (q (w 0x404434887b0982 0x19940cc874b10fa 0x119c04588710056 0x5e020813b07a6) (w 0x7240bf825b05a9 0x18c4492820f0fae 0x277c3cc8749079e 0x102015c3650f26))))) (q (q (q (q (w 0xc7c18d84a3026e 0x102066c08b002e 0x5c04584530296 0xf843698876819f) (w 0x29fc37180cf1026 0x1384045887108ce 0x311a080c0170082 0xf7425f89f1095a)) (q (w 0x46c332869f0132 0x21d44398e3d091e 0x14444d88b568237 0x180c43683d100d2) (w 0x216429887570236 0x1cf443b411b9c1a 0x254c288892b078a 0x21ac10285770e8e))) (q (q (w 0x1abc0ad82c105da 0x13842e48c13149a 0x52c280811a8297 0x21f442c838d063e) (w 0x46e32c86631c1a 0x14c20a5c6031c79 0xf9c0a5833d186e 0x328a0c7ce3d063e)) (q (w 0x119c70681010236 0x10443e808b10e2 0x1b5a080c0cd002e 0xac3c9886b13be) (w 0x21f414e83cf06ca 0x1c8c25685928057 0x188433286a10f66 0x14c40a588750b5e)))) (q (q (q (w 0x25bc247865909fe 0x2dfc343802b10da 0xc6c18f830910ee 0x444045887110b2) (w 0xe8c1cf80cd08ce 0x40417386af0b92 0x5c43e804109c2 0x2dfc343802b0016)) (q (w 0x22c438811108ce 0xc2443b84e110b2 0x21f4080831f05ce 0xae00b831b0082) (w 0x1b8c1f080cf1025 0x21dc0158a7f074a 0x33408082e70612 0x104233887d09c2))) (q (q (w 0xc7c18d808b10e2 0x160c3a5402b802e 0x21c42338a7f08a6 0xac42c80170116) (w 0x33e1ed802a819b 0x1cac4d785b70761 0x204c3cc878d00d2 0x2d541e283f70a22)) (q (w 0x12642e2886d03fa 0x21dc7378361186a 0x5c045887108ce 0x191c066802b10b2) (w 0x19444378e3d0c9e 0x1bdc0bc4101819e 0xd6c2dc803d00b2 0x1a40478091116a))))))))) (q (q (q (q (q (q (q (q (w 0x204c289820906fe 0x1bfc4d789df0272 0x1e643c687930e56 0x44423383cf06ca) (w 0xe3404588710082 0x198c0158859002e 0xf60678101019a 0x15743958a431a4d)) (q (w 0x24ac28982090f32 0x24740c780631026 0x22c438846709fe 0x191c42c8017063e) (w 0x33c328886f1c7a 0xf443640598202 0x6015800100b2 0x10409b88790945))) (q (q (w 0x5c18f831b0116 0x89c24c40018002 0xae26b884a802f 0x1bba01ec6b90d99) (w 0x21c402cc86f0ca2 0xdd409d89e10a02 0x17f427e8503028a 0x22c02080b88117)) (q (w 0x3a52045c2890276 0xa24045863d05d2 0x50427e85010cae 0x1a3456c8b608117) (w 0x1794441408f9cfa 0x12f470680591096 0x23c18786ad019b 0x21ba067c0c710de)))) (q (q (q (w 0x172c29840cd819a 0x36540fb8bd502b6 0x1a1414780cd0d5e 0x33c0638313061e) (w 0xc544c58236819b 0x383c35741018d46 0x10429b41118202 0x109c44383b28237)) (q (w 0x383442c85a900b2 0x7f44c58a0d0aba 0x128c18a839d0d22 0x12f441f871509c6) (w 0x33408d81010222 0x147c1ba80cf0c76 0x194428186c10116 0x4c40a0814510de))) (q (q (w 0x1404063813b09fa 0x33e3b98870819b 0x31c43786511c1a 0x20c409d81450a06) (w 0x50428084fd019a 0x21c43ff8840819b 0x1862080c8690efe 0x140c43881118bfa)) (q (w 0x13f4280886f0ca2 0x14c41bb858c8237 0x140c28084790e5e 0x52e097813109fa) (w 0x19441ba80590055 0xefa015c9e110de 0x1d440ad877d0456 0x9445ed852082f3))))) (q (q (q (q (w 0x164736884b02b6 0x21bc32886c10056 0x140c1ba89e10a02 0xd9c2b4402b89fa) (w 0x37d40bc822b0bee 0x1d44015815b0aea 0x13f428185010116 0x1b0409581450276)) (q (w 0x46a015c0cd0bfa 0x504066802b1062 0x140427e813b028a 0x16420c86648057) (w 0x56a02cc86f0ca2 0x1adc43a408b92ca 0x46e27e8870819b 0x5e6436845510e1))) (q (q (w 0x20c40c7c5b510e1 0x21f20ccc86f0ca2 0x56a0cdc8710c56 0x43c435420b820a) (w 0x140443786510056 0x43e4348277001e 0x255c5728531065d 0xa7c1d0422b8aea)) (q (w 0x18842d785cb0bda 0x194416086ad0d5e 0x1bba11bc409001e 0xa060078651079e) (w 0xa0445e85230b45 0x12cc15083710c1a 0x8dc25e86b70a3a 0x1e0434f89f10812)))) (q (q (q (w 0x21dc328800f0d42 0x694298423790de 0xa060fc81f30dbe 0x1404281823702b5) (w 0x8de148828b09fa 0x8dc146c67910d5 0x21bc32882770056 0x8aa11bc00f0a02)) (q (w 0xa4411b8d990116 0x1b0441580650516 0x21a427e85030a02 0x4dc41f408b821e) (w 0x36ac2f785311666 0x9ac3b6826f1c9e 0x1404360821b02b6 0x62427e80650a06))) (q (q (w 0x14044c181788457 0x13f400786510a06 0x16743a1422b8456 0xa54590853d1b3e) (w 0x27fc09b82f2846f 0x13f4032802b046e 0x7cc2ce858c846f 0xb5621484148543)) (q (w 0x7dc41f859d169d 0x1b0405d81330206 0x34c27e85030a02 0x1bf4150816b04fe) (w 0x13f403285030a02 0x7da081c15902ae 0x34c05d81b90266 0x2ee27e8065000e)))))) (q (q (q (q (q (w 0x1404437804b0371 0x361427e8065001e 0x2ec27e806502b2 0x9b416a810312ae) (w 0x1db413782631c9e 0x8ac11b815904d6 0x22c415850110de 0x140c436810f10d2)) (q (w 0x208434c873e801f 0x14c2025c00b0342 0x624590853d035a 0x56c025888e8117) (w 0xf3432885030056 0x211c262867c8097 0x22ac079810708da 0x22c025828b0ff2))) (q (q (w 0xf34417840900ca 0x9dc27e85031146 0x149c19b404b801e 0x107405dcd5b03ee) (w 0x22c01581070266 0x40e11184fd00ca 0x102435b86ef1179 0x1982087c3750ca2)) (q (w 0x15141c3831f0082 0x3ac08787dd084a 0x326417b80750502 0x1b045f189e10176) (w 0xafc15d88f30a06 0xac111808b052a 0x40c27e80650e1e 0x22c639850110de)))) (q (q (q (w 0xaec11184fd00ca 0x22c1118d5b0206 0x1782020c4fd00ca 0x14c410881a919e6) (w 0x1b046fa847112ca 0x20aa045c5030a02 0x3e007804b0082 0x31d2020c6510e95)) (q (w 0x1a640ad85fd0002 0x25e4632832302e6 0x12e328850d0f1a 0x56c34c8c090bf9) (w 0x25e4632832302e6 0x2ee25e886f0ca2 0xaac4de80c911b5 0x38c1ba40c9878a))) (q (q (w 0x1a445fe8ddd02b6 0x1b0427e80650a06 0x3246048b61078a 0x2ec3c683650a22) (w 0x14cc02584bd0986 0x13f4032886f0a06 0x236a025c6c10a02 0x2f42fe858b0082)) (q (w 0x194402581a10116 0x140427e806510de 0x14c41dc820a8097 0x22c05c85750b82) (w 0x21c2045c5030a02 0x109a025c4fd0096 0x83444f40bb842a 0x17b410a823f1b62))))) (q (q (q (q (w 0x2f60d984270dde 0x17f4064c63d0839 0x3240d989bc8207 0x8fc31e82e48373) (w 0x1bbc2f68857097a 0x102431081b9017a 0x157427e850306ea 0x40c280886f0ca2)) (q (w 0x224c05d88be817b 0xdd408180bd1036 0x1a4462c855d027e 0x14cc02584670d1e) (w 0x21bc328802b0a06 0x19404586c10a02 0x1fc0fa404b89fa 0x5cc08c8abd0a62))) (q (q (w 0x194281850118b2 0x32445640bb89fa 0x2f647c800b0366 0x2f434784670dc5) (w 0x2f6005865111f2 0x2ec05e813f1031 0x1b04045804b1146 0x13f4032886f0a06)) (q (w 0x14c41af404b8a02 0x4ac705408b820a 0x347a05dc159177e 0x13f41068275086a) (w 0x35fa05ec2e10d5a 0x32636085ef1bae 0xc8c07880cb0895 0x25e406485531666)))) (q (q (q (w 0x140c360850d0f1a 0x140427e806510de 0x140443786511306 0x21c429884fd0096) (w 0x12f405e824904ce 0xb8405d86ad0d56 0x140c27e80650116 0x43438740bb8a02)) (q (w 0x278420480cc817b 0x14044378651026e 0x2ec69284fd0bfa 0x6840988cd28177) (w 0x22c05d80c982b6 0x140428184fd00ca 0x240b589208177 0x56c0c981330216))) (q (q (w 0x22c05d86a7035a 0x19405e85030a02 0x2484298408b89fa 0x1b0403f866702d6) (w 0x19409889208177 0x4c46be40cd89fa 0x64c066816902b6 0x1940d680090216)) (q (w 0x7a44f040cd89fa 0x4fc138810f02b6 0x34c09881371afa 0x16340b480090216) (w 0x22c05d80cd0a62 0x21bc281804b1a4a 0x13f403280bd0a02 0x2202007c00f1056))))))) (q (q (q (q (q (q (w 0x1a642f2878d0106 0x35c42818841098a 0x3c43786510056 0x21c409b850101be) (w 0x5ac0fd400f89fa 0x1ffc438404b80fe 0x20c30788468107 0x131402c40839ae2)) (q (w 0x194404188711092 0x21a443784091ae2 0xcc1fc86608107 0x20c42ba8ae50ab6) (w 0x3724451408b90de 0x157413b8de08177 0x1f0c10a8d43060a 0x91440d40cd8d32))) (q (q (w 0x4c4097871081bf 0x33441640f19ae2 0x2ec06f846f1d4e 0x22e43786510116) (w 0x204c43786510f9d 0x140c360808b10da 0x3c428084fd001e 0x40e27e88710056)) (q (w 0x203441284b5102d 0xf4425e885715ca 0x1b8c33283c506ea 0x3514438808b10da) (w 0x1b0443786510206 0xac00785030a02 0xcca045c00109fa 0xf741eb84bf0632)))) (q (q (q (w 0x1b8c332877b07a2 0x21c440986510652 0x15d40ba41038a66 0x40c23388310172) (w 0x1b040ed82391216 0x13f4015800f0a02 0x315459b41038116 0x416110821b0172)) (q (w 0x194406f80cd1c25 0x2ec082834910de 0xac27e84671062 0x3c36085010a06) (w 0x33608188590116 0x21b4328858b10e1 0x13f4281890b10ee 0x194418240cd819a))) (q (q (w 0xe5c00080b88207 0x3c435810304ee 0x22c06681fd0056 0x8f2066c50110de) (w 0x14c4154858d0232 0x1f6439781fb1afa 0x17f4098812b025e 0x33418688591ae2)) (q (w 0x140c28086c10116 0x202c0a5408b8056 0x4e4710822717c6 0x35c42fe80f108f2) (w 0x38c03a800f0056 0x199c00440cd8116 0x376c03985311016 0x1b0471080bd05c2))))) (q (q (q (q (w 0x20a039c08b044e 0x13f428185010272 0x89c007802b00e6 0x4e404540738116) (w 0x2314476884a817b 0x2f44f080591126 0x140c0fe822700e6 0x22c007802b09fa)) (q (w 0x334280886f0ca2 0x278402c887080e7 0xb846ed800880b3 0x1b4740815b00b2) (w 0x13f428185010106 0x1cc43d2405980ea 0xff42ec8d950eda 0x368c2178575077e))) (q (q (w 0x7dc360801715ca 0x20c4080401787f6 0x3c045813909fa 0x1bac44f40838a02) (w 0x382c16089e1060e 0x241cb82491bb6 0x4ac438869d0e92 0x20c0368e8102b6)) (q (w 0x256409c8059002e 0xac27e80cd00e6 0x21bc328800f0a06 0x22c07180750a02) (w 0x20ac2378178802f 0x5e097801680b3 0x13f4281805910e1 0x14044378651001e)))) (q (q (q (w 0x16601580171a8a 0x40cd83f90f49 0x1b0402c85751056 0x21bc328800f09fa) (w 0xac00b8d450a02 0x21ec27484b480b3 0x20aa036c86b10e2 0x20c40cc806d001e)) (q (w 0x194400b8d4500b2 0xac27e850110de 0x8b4217400f801e 0x13400786c2802f) (w 0xc5202cc8590057 0x10242f6406d84c6 0xc5c2e0877c80e7 0x2a0c44f40838cae))) (q (q (w 0x16c4166408b8036 0x33625e8358817b 0x184a080c07b1209 0x1aca081c44912f6) (w 0x22e446f41058bbe 0x22c00d887e821f 0x206c42b850e8037 0x52e29a87848117)) (q (w 0x5ae26184bd10fa 0x5d628184590d85 0x1a6418287c306a5 0x191c6a78535013e) (w 0xfc41f783c51356 0x2c02b88590292 0x116420d409f8752 0x27c28180b30d86)))))) (q (q (q (q (q (w 0x6660598aa8813f 0x140c22b812d0781 0x7c0cc419b813e 0x27e04f85030336) (w 0x21c20ccc97901c9 0xf140cc419b813e 0x374418801f0892 0x2cc20180cb10de)) (q (w 0x2fb4688809f0a06 0x37420d80270af2 0x2ee40cd85030166 0xc7c20b4199870a) (w 0x66c0cc83888337 0xc420ccc0b3143e 0x21dc4098841098a 0x7a64a981b990e2))) (q (q (w 0x298a0bac1750331 0x21c20ccc175070a 0x14d421b83c50426 0xea400586471a9e) (w 0x106c437809f0a06 0x66c1c48417063a 0x4dc0cc80b301ae 0x140c3f8409f82ea)) (q (w 0x27e04f80f482eb 0x5d207ac1010785 0x105c18e834b0836 0x40601384570166) (w 0x40428180b301e9 0x1dac69a409f813e 0x379c63140f58d66 0x10443e41018d3a)))) (q (q (q (w 0x20c4020c5fd10e2 0x178c296417590de 0x66e23b83b08333 0x7b20fbc94b018d) (w 0x2fe40f6c95b013e 0xf1415a420b986a 0x30ec61a86c88423 0x1f72111c1ed0b86)) (q (w 0x7e2115c8b70a06 0x337c35f422d8442 0x30623380c0846f 0x8f646280c71125) (w 0x8b2122c2df1bb1 0x32d4052422d82d2 0x1bcc26183d884cf 0xf601e86e30cca))) (q (q (w 0x392038c0710269 0x1492072c3af135e 0x7d40b842758646 0x338412841f59242) (w 0x192423f866484ff 0x336420883208503 0x1ca4139868f0afe 0x9ae360855104d6)) (q (w 0x1f5444982c91189 0x1e7a139c6170dc6 0x1d3413981f50266 0x2fb4233849f068a) (w 0xdd4348886f0bfa 0x87c0c5818d1546 0x7f40c18221043a 0x140c14885010d82))))) (q (q (q (q (w 0x220fac0650f72 0x1fc099829580c2 0x206a150ca3f035a 0x9cc3718893147a) (w 0x1914143427386ea 0x9ca143c29102aa 0x2fb4150813f185a 0x1b0443785fd116e)) (q (w 0x140c14881550a02 0xa1c23381410f72 0x373a0fac06503ea 0x1940fa87590262) (w 0x66420641f58522 0x1d6424b86bf031a 0x1404360875b0c22 0x14b435f41998522))) (q (q (w 0x1404360857d0d06 0x4cc14a82728543 0x29540b3807500f2 0x21bc5f6803d032e) (w 0x140c6ea85fd0a02 0x65400c8abc80eb 0xa8403a816902e6 0x5041438467092e)) (q (w 0x66414885030a02 0x204a00cc06503ea 0x21d4261839500ce 0xa74438887d10d6) (w 0x2af40018023144e 0x119c2fe850302e6 0xb0457c82ba8047 0x1b8c3a6829d032e)))) (q (q (q (w 0xd14139803d0faa 0x119c24f802317da 0x6342fe83750d22 0x88410e821f0316) (w 0x66400c81fd0306 0x1b04281886f03ea 0x6603282910a02 0x1d2c3328ea111b5)) (q (w 0x8e34c878d0a22 0x6201ecbed10e2 0x4ec067401989fa 0x19e2fe8503028a) (w 0x119c6f587c917da 0x1d6280801909fa 0x21c41ba80f71079 0x140c0a2813b00ce))) (q (q (w 0x8c403a853717da 0x19e280801909fa 0x38342818145019d 0x95c176846717da) (w 0x18443d58e950246 0xa3c36080670eb6 0x140400c84fd0462 0x2784281837a80cf)) (q (w 0x1d603384fd028a 0x37842d682b70079 0xc544cb818d0d1a 0x1b042fe807505b6) (w 0x13f4118828f02aa 0x51403385010032 0x9c45f681aa807b 0x7e470d8de102d2)))))))) (q (q (q (q (q (q (w 0x278409781311b9e 0x21c410e8dd305b6 0x8c414786c1007a 0xf6280801909fa) (w 0x4646f08bed0045 0x21c410e8705081a 0x8c414781570d82 0xf8406f40759c1a)) (q (w 0x1e34011865d0692 0x140c49140238d32 0x1e646288bf10c2 0x21dc233820909a5) (w 0x21f443a85371026 0x216403c802317da 0x3834118886f00ea 0x8bc0a6816e80eb))) (q (q (w 0x55c280803d00ea 0xa3c27e801902aa 0x39f4553403d80ce 0xf43ad86111bd6) (w 0x1b04147823100ce 0xf627e80190a02 0x19e28585d10eb1 0x21c428882f510d5)) (q (w 0xedc1ff80e31a8a 0x1d741608d4b078a 0x97c251842d0f2a 0x37ac233803d0ab2) (w 0x9dc36086110eb6 0x13f403381850322 0x129a033c5010032 0x1d628086c119be)))) (q (q (q (w 0x1d6c03a80670a59 0x351414640678d82 0xf413b8d6f17da 0x6427e8deb0f92) (w 0x19c55c859d0a02 0x10b43ca82c100ea 0x397203cc6c10eb6 0x15740aa815705a2)) (q (w 0xb042d7803d10d6 0x21643ac842d0f2a 0x217403c858903e6 0x13f46f58c3b0f92) (w 0x2ae42ce85010032 0x1b043ad806700ea 0x33e1c1887680f3 0x2fb406740f7861a))) (q (q (w 0x33e186886b0a02 0x1aac354812505e5 0x21646b78cf90b3a 0xdb43ac8277019e) (w 0x30ec3e480790946 0x18446f5807500ce 0x55c28086c10eb6 0xf427e801902aa)) (q (w 0x1f245f68698807b 0x140400c84fd1bd6 0x8da033c03d0bfa 0x17d203ac5010d82) (w 0x156419188710a06 0x26bc03388a90a5a 0x64401e84fd0d82 0x1a1c03a8189030a))))) (q (q (q (q (w 0x21f4198887080cf 0x119c033878d00f3 0x3502033c4fd007a 0x2294251887706ce) (w 0x176443a86210c6a 0x261c2be87c90d1a 0xcc43a5878f17da 0x1b04438887d0986)) (q (w 0x14046f5846702aa 0x13f400c85fd00ce 0x11bc4154067807a 0x4664a48636819f) (w 0x2cb2091c4c30662 0xf443e41258a56 0x21d40928bec825f 0x140443b85b10d66))) (q (q (w 0x11bc091833112a6 0x21bc3608ac30c42 0x462091c82b0a02 0xf1428c865d0b5e) (w 0x188426181230672 0x21bc3608ac30c6a 0xf403385fd0a02 0x13f4438812f0032)) (q (w 0x81c1018ba08033 0x1cfc3b1403d838e 0x21c2033c30d0d32 0x157c1e781cd029e) (w 0x277c43d88730a8e 0xe5c43682070d6a 0x21dc18089330706 0x59c42f82948233)))) (q (q (q (w 0x375c61381ad0a92 0x169c2d586928247 0x48c0d68033148e 0x37542c0873b0d86) (w 0x89400583a90462 0x38340a481450452 0x8ac361403382ae 0x13d40098dce824b)) (q (w 0x1642978a1b024a 0x4e114887903b6 0x111c31084030e59 0x21ec4bc88f10c66) (w 0x14b43c68791055e 0x2574277855d094a 0x4c091887109ea 0x1aec4d380331062))) (q (q (w 0x504112800b0752 0x4ec0a481450452 0x4e706887910de 0x4c1878c271151) (w 0x4e7068229044a 0xac052812b0fe1 0xae613829b13fa 0x12643f886bd07fd)) (q (w 0x85c09885fb0226 0x2dc422688b10342 0x4c2a489a70056 0x383411481450292) (w 0x2c1d482250282 0xae757882a8027 0xdc43c689470d95 0x21ec22880e50186)))))) (q (q (q (q (q (w 0x204c1e883a900d2 0x2c0a48871028a 0x1b0c568851f0056 0x383475780550a02) (w 0x17f400988590026 0x1b0c05588588027 0x95c74587430b5e 0x14040f881450292)) (q (w 0x35b416e80131d5e 0xce43c8e0d0bfa 0x17f401980c71c19 0x15611485fc8067) (w 0x21ec2af847f16b1 0x7c412b81fd0f3a 0x4c43b8033018e 0x21c40a288130056))) (q (q (w 0x17f402a88730292 0x1c640b281e28157 0x15c443a87a90b22 0x1574191802f1bca) (w 0xe6c0728091005a 0x82459d851506a2 0x21dc019885900d2 0x2ac29988130056)) (q (w 0x14443cc86ff0e56 0xea40a4837510e2 0x1540a280130016 0xb440e8cb0805b) (w 0x21c401580330cc6 0x31a016c0550292 0x21d4540887d103a 0xe6c2ae83231bca)))) (q (q (q (w 0xcc03482090a2a 0x277c055881310ee 0x21ec23f80c30f26 0xdd4438802b005a) (w 0x4c00583a90292 0x15442c8055028a 0x1d542e640139c1a 0x250c30f852d06da)) (q (w 0x7640de87590e2e 0x1e9c5cb402b8c22 0xbe0d88a34805b 0x21c44c183750cb5) (w 0x7744158143027e 0x351402689168067 0xcc43b40558026 0x21ec43583a90d76))) (q (q (w 0x351443c886f0656 0x17ea019c00b0026 0xf143bb82270e36 0x12422f852d1026) (w 0x4ac438898305b2 0x35ec36184fd0262 0x2c35d88730066 0x351443c886f009a)) (q (w 0x12670680130bfa 0x4ac048cbe30149 0x38342fe8d450fe2 0x9d42ac40ab8026) (w 0x2ac1108dcf10ee 0x3c443a872f06f2 0x1f6443889830262 0x2c02481170fe2))))) (q (q (w 0x4c6a28879009a 0x242024c0551c1a 0x3514706812b0032 0x1b0c02ac0130bfa) (w 0x4c6a2804d0092 0x4c01b8d448093 0x31dc62187ec8123 0x1de425e8ca11496)) (q (w 0xcac12683791576 0xb64439848f10ea 0x4c4095800f10e2 0x2c35d809109fa) (w 0x17f46a2887910de 0x30e0248e0d0026 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1777779),(5,639039),(6,370242004494155684002153376734995344924686),(7,15503974515),(8,6125540258811272052672876463357994),(9,1581119),(11,616566985868110791848290877585),(12,136904164319346),(13,1135012671697158205),(15,999913480378310791),(16,1035924683063902376),(17,41875550200191547137030197186535284798),(18,74357461319993475235954856),(21,626472923997180124048473301106),(22,9335137998015013961909),(23,9335137998015013806219),(24,12952805469),(25,1117024655895945238),(26,436899747296067658),(27,1818799),(28,9187586552976301555849),(29,313095504809186272934324138565507451306119),(30,37480722140570882396266543),(32,1135030259117916247),(33,32039633624114613744893979),(34,1139547611097399374),(36,7650926614),(37,127005338452103),(38,2023599),(40,8191291231262745960587),(41,1843216),(42,136904163868735),(43,1695919),(44,15503089710),(45,72845455256518530608226440),(46,309520677302424760689545953339),(47,517962341498208278),(48,842266599142613106),(50,123160269013145),(51,8855301911384588517423),(54,869298094323687600),(55,579423645832046423793671323674),(56,999883789739106439),(57,4353954082179986735154),(58,1099002568859394162),(60,193530959757400),(62,235851418779674),(65,623997044324473768516387455091),(66,531460494117388317),(68,4243165516503265656902),(69,12987642858152588345360),(70,27716927547),(71,42041886295829526073326734807399825560),(72,1818687),(73,126458401448087),(76,4353913540436619149354),(77,999912930488664206),(79,14161666199),(81,9335137998015013961908),(82,6936818041063652671602),(85,127004868231231),(86,1139547610761928917),(87,103366643605651),(90,103366643761299),(91,121510397894811),(92,1121528813870317752),(93,8265105228602035347534),(94,37783175123059703584112682),(95,1585333595798208599),(96,7708108006277486036571359082455099),(97,16710623254),(98,4949452702198146668784348896100498),(99,139102583791803),(100,8892335049061325725864),(102,1585388572453380175),(103,83569393999959),(111,8264825971336050040848),(112,113809789468807),(113,127005338443921),(115,1058448727105167475),(116,9335169526511208628397),(117,9187564043223696793773),(119,1139543211641364653),(120,8523400170335645327423),(122,7600590027109528223758),(123,8855301911384588484655),(124,2031735),(127,222655064268806),(128,62264992903905474960023594),(129,299617156656059790019296428054),(130,4353823459647710281750),(135,9298276029016866521177),(136,76169927396920720968392792),(138,9335174030111171772494),(140,74962256289203557772017711),(141,1826912),(142,1445724207648178236),(143,8191201148271659737230),(144,2535593383624579634378787866779674),(147,8892344075503846113422),(165,1139547609688113266),(169,222104838832168),(181,1121515062122258525),(186,9298276029016866750579),(187,4464548965584940433470),(188,8855446074954732994622),(190,75264524660122166715080909),(192,34156139337725794375401519),(199,1135030259319242814),(201,102816485294234),(205,100948516049636716015927310),(215,9335137965025973395519),(217,563014831117566014),(218,136904701649103),(220,1585399025263411344),(221,1139547610090717298),(222,1099002568859426930),(225,75264709168092000109895850),(226,5760432135305891039584357900853274),(229,114852565058373786924490781),(232,9335137998013873062076),(236,1139547609687761010),(239,1855518784564428829),(240,5132063720829809704225343093735539),(244,1932176196570939536),(245,1117015863360159837),(246,127008090284239),(247,1558357079218642970),(251,1139537714217492667),(256,1441220604597854264),(261,1121528813870309583),(262,139100771729565),(263,1441214007528095791),(264,75264524642104466582945873),(265,614085965087362664669312057406),(273,626470506330044367624853905523),(278,1085494515534733454),(284,1080969475564880016),(285,1121531561641844793),(286,8265105218154795892800),(290,842272646657949843),(291,4206091864026900660242),(293,5132046387552089907998960790126707),(294,103367511526622777727115286),(295,116010960453811),(296,98968060182643),(297,9335174024612338540658),(300,76473450479738445626982515),(302,1108019662846050418),(307,56523739202121217682391154),(309,616566985572962897665128308850),(312,56523739179593322934091839),(318,113809789468811),(319,1139531664017473651),(320,4464630033127347568665),(322,626472924587552504399689031887),(331,626472924513688943268665294962),(332,1121523866068074662),(338,292188609836636226497074864175),(339,531457745338384410),(340,76473450475233743400689779),(341,9298086833846011830353),(342,1414162721943142426),(345,76473192036149335736828076),(346,75264524642104469267742834),(347,9187523510829667721390),(357,103371053648268698405306390),(358,4243237584543737692202),(359,1441187618846318617),(364,1058448728514576526),(375,616564567758181074974916001880),(376,1139534414541709485),(380,616566985867709923647262564411),(381,1441231049958326319),(382,7600761199081552486428),(383,4353724369459248177177),(385,511825888452554170507455424348124944728136),(386,531460494318829616),(387,1441187619047702584),(389,1441187619047669808),(390,12885418031),(402,1121515066619011186),(403,36573585072016539659739153),(404,235308374212655),(407,74357498236005668575912142),(408,193522435891288),(412,9187586566721338212521),(413,1139525618113151085),(420,8855446079355061403737),(422,531478087712882717),(428,1585329197751697487),(430,9187586550226515804275),(434,1585329197751664719),(437,132505379938511),(439,8265006121920630620221),(442,1080987069696835665),(448,626472924034087127944053293170),(449,4353940543891636158511),(457,7707625169460437423097580949741640),(459,136352327991353),(460,76171182131347189663129773),(467,5756032738067560767504),(469,12765561274708250542095),(470,1504246261309063238),(477,76171514199764863649734771),(478,56826890428895424686872647322739261512),(484,1855545175393804336),(485,15054128499941815550031),(490,8338932741693915963506),(495,76171514199766513923932334),(497,71032693937111062030180550),(500,9187564032779678744752),(504,8301976199303757439023),(508,9335174030110903435433),(514,1441187618846343197),(515,9335169526510873321587),(519,75264709041990662532579442),(521,8523373161384681005170),(525,117661905338483),(527,7545972485668620737230982064013362),(528,136349642924089),(531,4353940565333320908848),(535,75264524642103368145567896),(536,11806461178467313852433),(540,75263749811297729922900116),(546,1121525515335147634),(547,103371643610797841211605071),(551,1121530463406276722),(552,135796196319257),(561,1108004270018969750),(568,616568497394396775895111680173),(574,1837521980254421017),(578,3481903),(583,128658296430691),(585,75264746021052700698525903),(592,1112498519569260690),(596,1121520564580032626),(601,190221686292554),(603,1080969475833340048),(604,9039963040448148496552),(605,190221015138330),(612,1112521614883938509),(613,544988887064903742),(614,581901340000755290431814746247),(623,139103053611165),(626,138553499295900),(627,34156139337732942140547119),(629,41211017356698422500746382006816202866),(631,871585959134056323021737304151),(632,1585333595798102089),(633,118211392782471),(635,12322888959833724805134),(644,4353868486297396838429),(646,193520556802136),(647,193520556802128),(651,4353913530541350109246),(654,517964540521463834),(655,139104932995265),(658,4169401058206027432006),(661,129208120270962),(663,15436898419),(664,15705333875),(666,16712130674),(677,554662729721712285920464666768),(678,102816418226315),(679,299617156988141716291329703992),(680,136905640812658),(682,139104664068210),(688,136353804116083),(690,7084081202392986222654),(691,626464155263124762680181112888),(693,114363102478471),(694,13577312604387119996975),(697,7302553858654858209397898622861382),(699,1441187619047702576),(706,916146359717779714712564809744),(707,4464621025927287545903),(715,3948067150369588371518),(717,609136319406684824100871462972),(733,596757829582516449792287637680),(734,75264709041984614346195125),(735,104581381609634144050708506),(745,9187564032779745624237),(749,9298240006267967348906),(756,1657386792527724592),(757,1657386792259289136),(760,1139544860908806312),(761,8523391176882903441608),(762,12323506033805235068998),(766,2064447),(773,1139531664957284466),(776,139104933027954),(778,623986463087249804228442062910),(780,623984045235574546173073752126),(781,5132058762722127908930786189181042),(782,213311766110280),(783,76473745564587181741637746),(788,12359732909485224181822),(793,13872496543863466164312),(795,1711436585663037532),(796,1711436585126035516),(800,9150688572223633391731),(801,626472622134709627167352127603),(805,9335169526508390031475),(814,12987642818567015686224),(818,531478088518402110),(820,1139531664017686696),(823,1085497266461343889),(824,3579064711052628934726),(825,74357830295416143441461423),(826,9076798002144061022343),(827,1139547610761887858),(828,531460494318862392),(844,27716927550),(845,4464643554371321708600),(846,28991995966),(847,28186689598),(848,27918254142),(851,1085496716638412973),(856,1085494517749383337),(857,28723560510),(858,28455125054),(859,4353913537138621276222),(866,4243215056099166773310),(867,8671005641525643567272),(871,227056869498939),(872,1504261104783187982),(874,1121514518608420979),(876,213856219643910),(877,8855364982672240386129),(878,1892567),(880,1139547610761625714),(881,531478088249901118),(883,76473745677191467822153941),(884,224853617901608),(886,1121528813869965393),(887,531478088518336574),(888,3547451),(889,1135020362305347662),(890,8633913992795529773222),(893,7121285479051029528691),(897,3350807),(899,626471413208840487236397342834),(901,3514653),(902,1139531664151781490),(905,1139543212648366288),(907,1139547609419415666),(909,1049437680969285774),(910,3350823),(912,222656742391880),(914,1139547610090455154),(915,15503908978),(917,3547439),(919,69822365953250156289835071),(920,1085495068377948360),(922,8855365002463449587776),(923,579425459811504062688765771947),(924,227056869367870),(929,9335169523759611019379),(932,3547457),(933,563014831117631550),(935,72541969292398623296307260),(937,224306009833544),(939,128655343083563),(940,1139547610493157490),(942,76473745650166570851860680),(943,121509860958346),(944,8356949506672031031457912852037657),(946,1121511768487010418),(947,9076816013242089488498),(948,3481935),(950,139102986379445),(951,623996742093032377856596467912),(952,623996742093032377856596476104),(953,62265435742887623915143230),(954,927847632620625948),(955,9335160511062731038834),(957,3514711),(958,76171514222288359344644211),(959,14966218835),(960,3416411),(963,3514715),(965,531460494318862384),(970,1139547609687883890),(971,9335174000970690699378),(977,3449191),(978,75264709114048804916887704),(981,1139547610694869106),(983,36271648864101102483046444),(984,75264709154592199297220782),(985,3416427),(986,1121502422705283248),(987,9335174030110903435477),(989,4353710850963784679462),(990,127008090284167),(992,36573880323514957748928556),(994,1121531561172869304),(995,1117015860944019485),(997,1053958323832209555),(998,9335137998015416565948),(999,4353868498943122849809),(1000,72541969292398623296307256),(1001,14966702233),(1003,34155991763778153507987503),(1005,2914878330610391531537),(1009,531460493916102673),(1011,106394622638973023098249308),(1012,968358591810584710),(1013,132504104632497),(1014,846779546363838579),(1015,1058472919582482546),(1016,15503966322),(1018,4612231017210392854588),(1019,136354877857907),(1020,102816753819802),(1021,9298240005718076661856),(1022,76171477229674284100354108),(1024,1139543209829310579),(1025,106394770402106484475428961),(1026,4464643547774251941944),(1027,14020088505352482938909),(1028,626472622171607639805522198643),(1029,9335174029561348718773),(1032,1080969473349263407),(1034,9076798001589473304691),(1038,1761394),(1039,11807033183448947212336),(1041,7600923328665922953231),(1048,1117015867252736089),(1049,1117015863091470423),(1051,9335174026808475754610),(1057,103915862507635),(1058,531475339068031002),(1062,114363102445710),(1065,114363102445713),(1067,1134986277444886544),(1069,9297595906298296623152),(1074,9187586566719794389107),(1075,193520556695629),(1084,1761455),(1092,12766200854577230307354),(1096,134702188085363),(1098,842266599142604915),(1099,119311172780147),(1101,9187586558474799693938),(1104,4353913518994531672090),(1107,3579082724901046591502),(1111,103371422682229364935557142),(1113,9298276029012705771609),(1115,129208052736139),(1120,9150269670929579098160),(1129,9298086840439994327101),(1136,12322934001327489499206),(1139,136354878636151),(1140,1540294300385599510),(1142,4612217478921706668061),(1143,136349643186265),(1145,12416393279),(1153,8855446057364291846193),(1157,1826902),(1159,8855473062466563088465),(1171,1080949679992873053),(1175,16643973207),(1176,16644751479),(1177,16644882551),(1185,139104596893867),(1187,1139543212648317130),(1188,3121505),(1193,3514721),(1195,1139543212648005808),(1200,4169446099150103339037),(1202,1121528813870096557),(1205,3099395317540793450536),(1208,139103322218696),(1210,100954161428872561093558286),(1216,136353803935833),(1217,136354475982937),(1219,3416445),(1224,1139543212648267964),(1226,1139516821147631770),(1228,12550627462),(1229,139101979648157),(1237,16510623951),(1239,3383631),(1243,1058470171071824010),(1250,9076883578782177681577),(1262,594278926894212714844285698190),(1264,138553498763357),(1267,8523395675534191083655),(1268,1103511113872875695),(1272,3449203),(1273,8634076139426088599690),(1281,74357424381469331744735432),(1283,8191322756459936202887),(1285,16712130646),(1286,98967926169768),(1288,8633918497494601515146),(1293,1117028512710705267),(1295,117657945956491),(1299,8633913992245169733770),(1301,999913480378474635),(1306,1139543212648317098),(1308,136347831410803),(1312,1139544862318485724),(1315,16712130787),(1317,3481963),(1318,139104060407989),(1326,132505044328583),(1328,76171219020329538498928782),(1330,76473450484245341574242449),(1333,96218610016391),(1334,1085491220020134095),(1338,1080943079768596527),(1341,113810661916807),(1343,16643973235),(1344,13577366650333239574576),(1350,9150670557827942711496),(1352,9076766471994505019527),(1357,4612231017210124419128),(1370,869297544030929050),(1371,531486882799255599),(1382,4612217496515235102782),(1384,16577749207),(1386,1108012515953549478),(1387,75264709082526907604025494),(1390,11806479192865823457309),(1392,1139516821147631786),(1393,12322888955985366491143),(1394,1121528813870252208),(1397,1121530463204991160),(1407,1139539913509298381),(1408,1108009767241400434),(1410,563014828969910320),(1411,8670987639222433071242),(1423,69521425946094587946287304),(1427,1035929630933377194),(1435,1121530463808970968),(1448,98416425255046),(1449,1040455773166624934),(1451,1504330932227276814),(1453,1053937981860438159),(1460,4464643543925961392190),(1469,4612217496515906306110),(1470,129207784521837),(1471,1139544860908806301),(1478,34760602292582300919717967),(1479,4612217505310187151407),(1480,14020088512500852293692),(1493,132506990485703),(1503,134702188298408),(1507,76473192009122789901680778),(1508,1139516821147566234),(1509,132506990739537),(1511,1139543212648243401),(1514,9076843046387410387112),(1524,71032878404550149320851595),(1525,1139544862318362829),(1526,15436791927),(1527,16711999710),(1529,9187523510829668040878),(1531,132505379938449),(1532,136903762043084),(1534,136903761952921),(1536,136901614207129),(1540,1139547609687875765),(1548,1139544861982597307),(1549,1085495065290580110),(1551,13355929156955920621615),(1554,76169411027718040785748122),(1559,1044962122311327951),(1570,76473745677178271937659064),(1573,1558304301116940314),(1574,9187564043226314031272),(1579,4243192538101029683222),(1580,1121523315305160857),(1586,1540294300385599558),(1591,9335137990867584409801),(1595,1139547609687883957),(1596,76473745677193667248193745),(1607,9335151511563211866289),(1608,9298023808193931870364),(1614,792726998207307791),(1615,1108019663920054386),(1616,103916398977117),(1619,9298275989428407902297),(1620,1058448728716075162),(1628,11806479223652350410805),(1629,1819489987075645487),(1631,702640713217318928),(1635,105561505636416),(1637,132502896590993),(1644,119311374639250),(1650,10470006877),(1651,123709823844560),(1655,1085463728604979342),(1663,131955220553809),(1664,103367511472570785770102806),(1672,16711925874),(1673,67707557569739948162424879),(1677,8523413693780991524998),(1678,31131758528153741401669642),(1679,9335151502765642449052),(1682,1826894),(1689,127007553347719),(1692,1135035756072149085),(1698,12886327359),(1706,1121528813467541680),(1710,9150593952648576835612),(1712,999901931882307726),(1718,2040023),(1726,842269349196808334),(1733,9335137998015349260457),(1735,1504261104783188038),(1736,1504311682318065678),(1741,132503232192687),(1742,1139540462124204220),(1745,1121528814205984944),(1748,8892344075504718643412),(1749,1139544862318485692),(1751,1558308698827866138),(1752,864776896872423488),(1767,128104850071694),(1768,8634076139426289926282),(1780,136353804386393),(1781,1008925627905581208),(1785,9150233632238566301712),(1786,1121528813870252205),(1787,100949106403997718168330257),(1792,7453326875124634099821),(1795,79172421296209),(1798,1523775),(1806,1824026575072108616),(1811,37783101309056310873382959),(1814,1121530463808970936),(1818,963885233048445062),(1820,8302034753247350784207),(1822,15436013683),(1830,1139543212648169648),(1833,76473450479738993033724076),(1836,13429788193594314154028),(1839,13355960682153647923242),(1840,76169410716924030724079678),(1842,79169199677487),(1845,119311374639259),(1847,136904834941030),(1849,102816485367922),(1851,1017936124017287282),(1852,15436013655),(1854,616568497505045712391198146712),(1855,1121528812259319953),(1857,9335151511563211907253),(1858,9335174020214291865753),(1876,1035945572509343772),(1888,76473450479738993235148974),(1901,7600743172038122463310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2567254 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc11f81af057d 0xb64439848f18ae 0x4c4095800f1306 0x351443c886f09fa) (w 0x12470680130bfa 0x351402686c30186 0x50c4c140338026 0x4c6a288791bd2)) (q (w 0x1ddc535815a8093 0x332c67782a904e2 0x19c443b83d11026 0x21cc296832b0a4a) (w 0x32c43c886f009a 0x13f443880490066 0xb6443a83791afa 0x3514048812b0262))) (q (q (w 0x4c0058e0d0bfa 0xdd419186708187 0x373c10f822d0ab2 0x16405580f10e5e) (w 0xb6443a83790186 0x13f4098812b10e2 0x2c1d480490122 0x4c6a2804d061a)) (q (w 0xce01980cb1c1a 0x16bc25e8ca10d5d 0xde45c6832b0112 0xb64007887510e6) (w 0x4c4095805510e2 0x21e4437800b09fa 0x383400985fd1a8a 0x351402686c30066)))) (q (q (q (w 0x1c6c348400b8026 0x11bc41588f31d0a 0x4c409588711afa 0x2c233809109fa) (w 0x21e443785fd0066 0x4c7068d45009a 0x141c2cb88728017 0x2c32884090d6e)) (q (w 0x12cc28383ac8027 0x2b8c05080d08067 0x204c381807307a2 0x1a3c09f87530c42) (w 0x1da43c68c0110ce 0x41435a8699034a 0x21d419588b7136e 0x4c4c1882b10e6))) (q (q (w 0x1024007852f0ca2 0x13f428186c108ce 0x21bc234846f08d6 0x58a009c00b0a02) (w 0x15042b98563002a 0x1e6c3d685290a76 0xcac3a987210e3a 0xcc1b983790ca6)) (q (w 0x4143c087a30ed2 0x11b4350869f0d6a 0x194c195846908d6 0x140443781db0016) (w 0x18c0cd40158026 0x86c10c81fb06ea 0x9bc0ad86c7141a 0x15740ae868b0d22))))) (q (q (q (q (w 0x1b04291853b0a82 0xcac29984fd0a06 0x126280886f0ca6 0x113c58084b9136d) (w 0x140c36088b70092 0x174a024c0190a66 0x18c27b8975078a 0x1d9c0028171144e)) (q (w 0xcac0d081a3141a 0x2c045df82691136 0x1b04299852d193e 0x145c0d988d4809b) (w 0x846cd821906ea 0x327c1348bbf009a 0x12429681bb1602 0x13f428186c10032))) (q (q (w 0x1a7c3d1832b0a66 0x21bc32986b50ed2 0x102c43d800b0a02 0x11b423380150806) (w 0x4c280886f08d2 0x8609b84ee802b 0x2342024c5011301 0x1361e283cf056a)) (q (w 0x2c1bc84ad0dde 0xf1415a85f480ab 0x140c2338055075a 0x21bc21e843f0032) (w 0x10fc35a87690a02 0x156005850110de 0x21d41bc816b0c51 0x166005886f08ce)))) (q (q (q (w 0x11042fa82111b1d 0x1ce437846710ea 0x35f436c80fd1119 0x18c01f861d02b6) (w 0x52c32e86d1064a 0x12f4283832d01e6 0x1adc56680330976 0x64235846706f2)) (q (w 0x1a643c686a10f02 0x52c69c40338016 0xcc026850f097a 0x16403986990f1a) (w 0x21bc281846700aa 0x12400580190a02 0x86c2e9404d8026 0x145c47083c51192))) (q (q (w 0xcc201843d1136 0xc9402c837902b6 0x2fb441a88c70a5a 0x11bc3608467009a) (w 0x6400a850110de 0xce00580130092 0x1114339839902b5 0x140c36087ab0a56)) (q (w 0x6cc467404d8032 0x75c10c86e1121e 0x56c36386a703aa 0x1345f68835064a) (w 0x5402480190066 0x140c233846f0026 0x21c4005850110de 0x33c08d401389fa)))))) (q (q (q (q (q (w 0x140443780130fa6 0xf4406f40139a4a 0x5600586150c32 0x1432016c02d0145) (w 0xce45f8349124e 0x792024c00b03cd 0x2c18540558016 0x1ce005857680b3)) (q (w 0x23b2044c00b060d 0x2c33240918016 0x2ae0058acc8147 0x2a6a061c00b15b9) (w 0x2c3a540d18016 0x396005869881bf 0x1a72078c00b0d35 0x2c34f41058016))) (q (q (w 0x45e00586a08227 0x1ad208dc00b0d65 0x2c36241238016 0x4ae0058cb8824b) (w 0x1ce2097c00b0dc5 0x2c37741338016 0x53e00587f48297 0x1e2a0aac00b16d1)) (q (w 0x2c5bd415d8016 0x59600587ba82c7 0x153a0b3c00b1009 0x2c2b341698016) (w 0x5be0058e6082d7 0x207a0b8c00b0ac9 0x2c42241738016 0x62e005851c8307)))) (q (q (q (w 0x5da008c00b0021 0x2c18241778016 0x6460058430831b 0x185204cc00b0131) (w 0x2c3b941998016 0x68e005874e8337 0xbfa0d2c00b0cf1 0x2c03741ab8016)) (q (w 0x6be005838280df 0x1720d8c00b0fa1 0x2c213405d8016 0x73600587ce838f) (w 0xd32090c00b0241 0x2c26541d58016 0x776005876083af 0x23020f1c00b0425))) (q (q (w 0x2c08041e58016 0x3d600580f48203 0x17a05ec00b0179 0x2c0d9405f8016) (w 0x79e00582cc8367 0x5e20f8c00b0549 0x2c14041798016 0x8e005802283e7)) (q (w 0x4620c7c00b031d 0x13e456b400b8016 0x14041ea41198cb2 0x7e632c849283eb) (w 0x38e20fdc6570f61 0x193c126420389f6 0x40e32681028413 0xa12026c00f0099))))) (q (q (q (q (w 0x1554383421187de 0x85e73c84468427 0x77210ec2dd0495 0x90c45041dd8c9a) (w 0x1cc1518054843f 0x6660cc8870844b 0x8a6102806900a9 0x3672115c2c10349)) (q (w 0x4840ae422f8582 0xd5c3d7412185a6 0x1cc02c836504b6 0x143a02cc73f0f1a) (w 0x5aa118c6371292 0x8cc358416b897a 0x17a40e480588467 0x130c11840598bd6))) (q (q (w 0x368c1e2887d0b5e 0x18840c4833907f2 0x39bc59b80b90f4a 0x120c20741c990ee) (w 0x9bc131825c8463 0x197c40a8726846f 0x33940a742438a02 0x9362958bd48497)) (q (w 0x1404231889708c9 0x7f42fc881084af 0x2274125889e84bb 0x89401f8d1c8497) (w 0x1cac072873f02ca 0x33c438403f820a 0x2dc3b242259216 0x2de28082970ff2)))) (q (q (q (w 0x70a112c4fd0449 0x6b636081ad13d2 0x894007877f042d 0x21bc2b0811b0ef6) (w 0x21ca0e1cd250a02 0x28a092c86d024a 0xf140ee416b82d6 0x77632681d701ca)) (q (w 0x28c07886970349 0x236a10bc64d0506 0x85c0b581dd02d2 0x24bc112842110f6) (w 0x1dd20b4c50110de 0x28c09787c70a06 0x21bc4978225113a 0xc41cb41dd8a02))) (q (q (w 0x5e43f585fa8063 0x18ba10bc25510d6 0x1f7c281821701be 0x15741aa84230e42) (w 0xf14018816701e2 0x894051812f0722 0x1404437892f0386 0x56a018c16903ba)) (q (w 0xc443841698c16 0x99c17180a48063 0x20ac27e80308387 0x77632680de8063) (w 0x5c05c87c50a95 0xc428086c11bea 0x32a473581ac802f 0x39cc3b284a90a5a))))))) (q (q (q (q (q (q (w 0xd3c1de41ad8a02 0x28c097877b18ca 0x49443742178236 0x140c280800f044a) (w 0x100c25e803484ab 0x97e36082370eda 0x39f42bd8deb0c35 0x1b0412f87590e2e)) (q (w 0x15440ac82250a02 0x38b42fa425f8062 0x26bc2018443046e 0x1e4261878d006a) (w 0x21b41bc825f10fa 0x894360887510e2 0x8de01884450aa2 0x13141bc870d109d))) (q (q (w 0x894051825f097a 0x9544388031088a 0x98e06f887c84bf 0x8dc438825f044a) (w 0x95448580310032 0x23a12fc86d09fa 0xc428086c10c22 0x9342ae87d6811f)) (q (w 0x894360804d10b2 0x110c01a424d8062 0x21d42fa837904cf 0x23c43e84c3049a) (w 0xd941e7878d135e 0x21c4436801710ee 0x242c112886b0526 0x6412f815b09fa)))) (q (q (q (w 0x63a00bc03104aa 0x89400b8293011e 0x95400c825f09fa 0x101444240178062) (w 0x194c3a48ea910d6 0x21bc3cc88370146 0x2dc28682770a5a 0x76425e8e7d037a)) (q (w 0x89428086c10c22 0x2fac135408f8062 0x1b6c63b85510a02 0x28c09784bd0e1a) (w 0x8941318031044a 0x95400b850117da 0x98a05bc4fd10e2 0x13f45f68225011e))) (q (q (w 0x140405b815b002e 0x21c412a80310032 0x5a200bc50309fa 0x3274453408f83b2) (w 0x204c25e8c8f06f2 0x7644a182eb10ea 0x147c30887ab028a 0x2de281886d001e)) (q (w 0xdc443b82670a49 0x1b0429587ef08e2 0x21bc4368031044a 0x1bb46c741698a02) (w 0xde401a84430bea 0x1e344d7816910ea 0x2dc43e80790986 0x8dc438886d02b6))))) (q (q (q (q (w 0x140c280886f044a 0xd6018800f0032 0x147c097814506e9 0xd40188503044a) (w 0x7340a6885680f3 0x89405189e10de6 0x5c03c80350a06 0x64047403590e2)) (q (w 0x49405184bd04c6 0x21bc281803517da 0xc411280170a02 0x293200bc4fd10e2) (w 0x42412240318b92 0x21bc0098124806b 0x772007c00f0a02 0x140c007407988da))) (q (q (w 0xa2c2a88e2c801f 0x94a047c00f002e 0x7644cd84df17fa 0x66a05bc00f002e) (w 0x140c084c017027e 0x4c280886f125e 0x5a64f080a2829b 0x5a0a6c14d10e1)) (q (w 0x4dc0a6418f826e 0x6f4356414d802e 0x6f60078e770aaa 0x12da0ecc375025d) (w 0x1d42a286f5027e 0xa2c222808f15d6 0x3c0ac83250aa2 0x1d60a6801700ca)))) (q (q (q (w 0x1942ba81311835 0x6403a815b002e 0x21da098c00f029a 0x21b4434884112c2) (w 0xe0429580b710ea 0x6403a815b0a06 0x1d6098800f029a 0x21f4436859b10ed)) (q (w 0x134360801b10ea 0x4c40a6801700ca 0x21c40c780750a06 0xc425e80a28037) (w 0x4c5f68bfd0a5a 0x5c2808325037a 0xc6007814d0036 0x2fb410d821903b1))) (q (q (w 0x250c0158b270026 0x194308803102b6 0x642818501002e 0x5a400d800f029a) (w 0x6c2808bed0026 0x5c0a08871031e 0x14ac27585f08037 0x14040fa82e10aaa)) (q (w 0x24bc051402b801e 0x6c0ab802b13c2 0x194009850110de 0x32400d4031802e) (w 0x38d203ac01700ca 0x8844e286b100fe 0xc403ac075045a 0x5c03285010d82)))))) (q (q (q (q (q (w 0x27840b840318a06 0x21bc497807f8026 0x19428081570056 0x182015c01b002e) (w 0x68402580090216 0x12e2a6800f02b6 0x242c1ba892f03c5 0xc4015804b01c6)) (q (w 0x140c00d801700ca 0x3c0ab81c28057 0x140436080748063 0x186281801700ca) (w 0xdd44978013025d 0x18402580e31216 0x140c01581070062 0xae00d801700ca))) (q (q (w 0x3c00c8611052d 0xe2c70082ee8063 0x1c43b855d10fa 0x23c1098cd915d6) (w 0x1d9419285510516 0x140c2808533001e 0x5c032801b009a 0x21dc4c381ca8097)) (q (w 0x21d443e878f1082 0x3ac4f0850d10d6 0x134025815b0062 0xac00780190026) (w 0x12e00b801b00ca 0x1d9401a8cd90649 0xd600780170a02 0x56c17181070149)))) (q (q (q (w 0xac00c804b006a 0x6c00b8065001e 0x4c47381088033 0x4e00c85010a06) (w 0x6b45f6803100fd 0x19400785010026 0x3e00c801b002e 0x3a009c18d10d5)) (q (w 0x5044388017026e 0x52a007c4fd002e 0xa0c20240178756 0x19040ab82348033) (w 0x192c4ab8dab14ca 0x3c3f8401b8b86 0x88c5e785f28057 0x7b4437403183da))) (q (q (w 0x12e233846d006b 0x3c0f6833d07c5 0x460ce8010809b 0x1861e384d50a1d) (w 0x9e4374847d0795 0xd54319406180c2 0x4446340658606 0x11d423d83928023)) (q (w 0x1fcc26181b301be 0x396404c407581ca 0x1f8420f829f0b2a 0xb0c16286e90f7e) (w 0x22203fc11313e2 0x209a044c5af023a 0x131400b408f8fb6 0x2a3200bc11b0f0e))))) (q (q (q (q (w 0x3c361409986c6 0x170c04c8712814b 0x3c3b781268133 0x2de00783ef14c2) (w 0x1c4c63c863b17ed 0x89c62640c98b86 0x1eda071cae50466 0x38c5fb832f0906)) (q (w 0x255a071c5750cae 0x3b0451a8e53039e 0x426246877c81d7 0x195c064853101c5) (w 0x2246d140c98aea 0x1f0c02c815c8113 0x3c5f7405981ca 0x47676d88aa81c7))) (q (q (w 0x1b0a098c81d17d9 0x188c03a414d8c8e 0x4328803480eb 0x7c425882ac806b) (w 0x5c608286f10482 0x54c68e80ff043d 0x16642d9837d02e2 0x45c3d9848f03ce)) (q (w 0x3fe439816102be 0x6ca0a6c00f0299 0x7f4080415387a2 0x5860078d1082bf) (w 0x201a01bc00f006d 0x93c0dd417189b2 0x5405d418f8e4a 0x73442340158222)))) (q (q (q (w 0x117205dc80f1aba 0x3c1e1419d801e 0x4d600781348343 0x27720d6c00f08c1) (w 0x3c58f41bb801e 0x70e0078c6e837b 0x36a20e5c00f13cd 0x3c6b041cf801e)) (q (w 0x7760078a6083b3 0x2fa20f8c00f1ba1 0x3c51541f5801e 0x86600786748427) (w 0x27ca10dc00f0e6d 0x3c08f421f801e 0x26e007809a823f 0x1420bec00f02f9))) (q (q (w 0x3c00f4051801e 0x49e0078126803f 0x281a0fbc00f03ed 0x3c0384221801e) (w 0x329c26c87e6801f 0x5b2038c1110176 0x76c04340bb83b6 0x4460ed81b6810f)) (q (w 0xea0b6c1db0471 0x76c3e5403b83b6 0x88e0ed8bf2836f 0x2f1a112c1db160d) (w 0x76c68d422783b6 0x8d60ed8c4c845b 0x202211bc1db16b5 0x76c075423983b6)))))))) (q (q (q (q (q (q (q (w 0x9060ed83de81d7 0x86a122c1db1421 0x15c42c421b83b6 0x68e0ed81a280af) (w 0x920fdc1db03f5 0x76c0d8402583b6 0x7860ed81e08363 0xada10ec1db0439)) (q (w 0x76c159424d83b6 0x94e0ed8902849f 0x6a01bc03710b1 0x1ec0fa401b83b6) (w 0x7d62bd8c4483b7 0x29432384510145 0x21c40a0882b098a 0x9560a4813b1082))) (q (q (w 0x5da12fc2c102b9 0x290438984bd078a 0x3c40b386210aba 0x264426417788da) (w 0xc8204cc3f300ee 0x196436a8bf90dce 0x9dc3cb8d1e84c7 0x184455b81af0582)) (q (w 0x9dc30f879484cf 0x9ae55b81af0582 0x9ac16085c90dc1 0x1cd40d9426b956e) (w 0x30406f4271913e 0x3943f9873f0986 0x9ce23682168183 0x214a13ac89d1126)))) (q (q (q (w 0x51c0f0427987e6 0x7d4348428187de 0x339a0fac65717fa 0x9c4449428392e2) (w 0xa1626182f884e3 0x124406b83bb0359 0x95443542878cae 0x63c132880a8517)) (q (w 0x104c0f6418f8e4a 0x254c066867684cb 0x83c0c087470b5e 0x12f42d784e6819b) (w 0x33416087950dc2 0x5ae236816a819b 0x6140fa8bf9085d 0x8d412685cf07f2))) (q (q (w 0x6062ba829903f6 0x61618d873117d5 0x21c443e84c300b9 0x954435886910ee) (w 0x1b54108828280bb 0x2fe42de41f58912 0xe5c3f141fb8212 0x21ac09c81371026)) (q (w 0x714286421184aa 0x101426280fb03aa 0x254c38582c70a12 0x716072873f0236) (w 0x6417d813f1055 0x21ac1088841058e 0x1cfc43d886904aa 0x24cc00cc05701ca))))) (q (q (q (q (w 0x7b410b886e83ab 0x14cc1d48001006a 0xac43d81d50096 0x99201ac1d510e2) (w 0x193443781ed0902 0x6401a81d50c92 0x8c4133401990f6 0xd600c805704d6)) (q (w 0x12e1d4817d0229 0x36bc15180fd007d 0x21bc0ed822506e2 0x1e1c16182c504c6) (w 0x17408d815d15fe 0x21dc4398e3d040e 0x21a400c825510d6 0x59201fc52f00ae))) (q (q (w 0x1d5c43a820701fe 0x95443588771c7a 0xfe434803f00ae 0x6429a803510ed) (w 0x21dc5c7887c806b 0x15c145803510d2 0x36c5484035807e 0x53401a405d8102)) (q (w 0x389c0c7887c806b 0x21a4438887710ea 0x6402b825510d6 0xd601a852d007e) (w 0xd401fc0e30031 0x17632c805c806b 0x16bc09c81711081 0x7f410288130cde)))) (q (q (q (w 0x2fb40728b050fe6 0x30671e80c081fb 0xea4022800102c1 0x196406040ff8032) (w 0x30643e820b103a 0x21f4060828501f9 0x21ac434887101fe 0x6401a805704aa)) (q (w 0xd60a38e648033 0x38f442082c702ba 0x15c12a886b10d2 0x572060c019027a) (w 0x210416380350262 0x15c12a886b10d2 0xfc0608019027a 0x6bc11d81c68033))) (q (q (w 0x21ec32c814d040e 0x161c12a886b0002 0x21ac43b801919fe 0x25aa01ac03704aa) (w 0x96c0bf82c50792 0x71c072846908d6 0x19440bc81af156e 0x33fc103803510de)) (q (w 0x954435886910ee 0x16201ac019006e 0xfe1e782070b0e 0x21ea01ac03510e1) (w 0xa2c00c8cff0b0e 0x33442d4057806e 0x64434886d19fe 0xdc1458207006a)))))) (q (q (q (q (q (w 0xd6438887700ae 0x1cfc3678131156d 0x21cc42082c7041e 0x21ac4348877027a) (w 0x15e01b803504aa 0xb1c0ae821500a5 0x21a443b813d1082 0x3e401a825510d6)) (q (w 0x32ea01ac05701c6 0x4ac1648b911c3a 0x7fc0304053960a 0x397a02bcb050402) (w 0x21f411c88750eae 0x1fcc52584f100a6 0x234091873f0f1a 0x21c4436887310f6))) (q (q (w 0xd412a886b10d2 0xdc00c87f70a5e 0xb0400d8b5680b3 0x204c17d806907a2) (w 0x13c4029887d0272 0x1e343f987691082 0x23409181c50e7e 0x21c44368a7f10f6)) (q (w 0x6412a886b10d2 0x14e01b803500b2 0xe5c04681df1081 0x21ac434813d14fe) (w 0x14e029814304aa 0x20d202cc46f0249 0x3642030c82f0412 0x204c231806907a2)))) (q (q (q (w 0x21bc505813901ae 0x23600c886d10e2 0x16641c7803d02b9 0x21d43ab8c1f00fe) (w 0x15c43e80eb091e 0x4dc41581ab059e 0x48c39f878d1496 0x17742978e3d01ca)) (q (w 0x21a412a886b0cc6 0xd4029813d10e2 0xf601b801910da 0x2b543e68287068d) (w 0x14c46fa89650ab2 0x3164111815b0176 0x9bc32b85750032 0xd400080b9166e))) (q (q (w 0x14cc32b81c900ff 0xdc2ee8255007a 0xd4029813d10e2 0x38f4091403d8002) (w 0x21bc04687bd0ed2 0x2644008408d8002 0x21f425e8df70172 0x9dc12d82c1058a)) (q (w 0x2c140a5872b0ed2 0x41409187e302ba 0x8141e8808d0ca2 0x954435813f1026) (w 0x14c09e887110d2 0x644368001006a 0x3d2008c03d006e 0x38f4191806907a2))))) (q (q (q (q (w 0x1ef406d84631026 0x21c44378a0b0272 0x23600c886d0002 0x204c43e80c90249) (w 0x73439f878d00ae 0x194423780e50356 0xf4008882b011a 0x21ac434887110da)) (q (w 0xd409e801904aa 0x2102008c03700a6 0x38f44348011038a 0x21c201ec25510d6) (w 0x814409803d028e 0x210471e82c702ba 0x4412a886b10d2 0x22443e403d806e))) (q (q (w 0x1fc3d283f90312 0x694328886f0f7a 0x2e459b82770c42 0x21a40008841058e) (w 0xd42ba825510d6 0xdc00880530cae 0x340aa4011807a 0x8a41618049064e)) (q (w 0x1a4102819107a2 0x1cfc43d881305f6 0x41439580e50df2 0x21a412a886b0272) (w 0xdc438801910da 0x9540e2886a801b 0x21c4006884110d2 0x29c680886e801b)))) (q (q (q (w 0x9ec123881d0142 0xa9c3bd81bf02f6 0x3ec08d815d034a 0x4f442082c7010a) (w 0x21ec4398933001a 0x954435886910da 0xaa006c0110032 0x582006c00d0022)) (q (w 0x21ca006c00d0022 0x79a008c87d017a 0x4200cc8bb0ff6 0x4643a8877032e) (w 0x3200cc0191179 0xb5c00640358492 0x14e170800c807b 0x3202bc1a90019))) (q (q (w 0x41c0064069821a 0x216085800c80ff 0x32044c2bb0019 0xae4006408d857a) (w 0x29e173800c8143 0x3205cc2bf0019 0x69c00640bb85ba 0x306158800c817b)) (q (w 0x32064c9990019 0x6dc00640cd956a 0x3d6604800c81d7 0x3205ac0b50019) (w 0x2f2400640f98df6 0x3f6113800c81f7 0x3207fc1d90019 0x306400640af815e))))))) (q (q (q (q (q (q (w 0x42e570800c820f 0x32086cc250019 0x1fb40064125848a 0x39e073800c8257) (w 0x32098c2f10019 0x2254006411f823e 0x596106800c82ab 0x320b8cb7f0019)) (q (w 0x3bc0064179932a 0x31e063800c81df 0x320bdc21d0019 0x93c006417f8326) (w 0x63e0fb800c8313 0x320c8c23d0019 0x484428400d805e 0xbe44c88bf11b6))) (q (q (w 0x21f443581211081 0x64e1b788c48243 0x21f20d3ca1b0149 0x21b20d4ccff0366) (w 0x28a0d5c8731cbe 0x6de4208983098a 0x1820dfc4c51895 0x32c06a806180b2)) (q (w 0x85412f812a838b 0x12f465f892701ea 0x21d20e4c3750296 0x1b412841ab8356) (w 0xb4c039406d9086 0x21ac09e884110fa 0x48c52581aa839b 0x76619f821e83ab)))) (q (q (q (w 0x76e08287490399 0x79443541df83fa 0x7b6444886e83cf 0x7de462836f0ff9) (w 0x190a00ac01510e1 0x4420e9c74303a6 0x1fac1288957000e 0x3ec0bc80bb1002)) (q (w 0x6241348e828403 0x121402a418982b2 0xf43da40558246 0x48e2ed812a807b) (w 0x2134104c06300a9 0x7f4190836b1756 0x255c1ce875f0866 0x65c06086af0d56))) (q (q (w 0x28d42e1800d128e 0x3671e852f006e 0x1e644980791139 0x92087c10f11d1) (w 0x197c5a98c2f030e 0x75c03280be804b 0x21bc32888711306 0x202a032ca3910f6)) (q (w 0xfcc02d405380a6 0x230c19888de80b7 0x1e603c889e830f 0xd6200dc0a70035) (w 0x82e44788931b62 0x95a106c0db001d 0x35b443742118686 0x1412880fc842b))))) (q (q (q (q (w 0x36c12b42178006 0x87604280c90686 0x4fc0358a1f0269 0x4aa10fc00900d7) (w 0x2adc02a82c1032e 0x4d4031820b040e 0x1c43b80fd16a2 0x46c4a98037043e)) (q (w 0x85e01b82170272 0x10ec10b80f31111 0x85e328811b0f0e 0xb0402a81a31045) (w 0x9440aa80a1032e 0x2d4409a40a19022 0x140d1c037010e 0xdc050800701fa))) (q (q (w 0x3c0e288708143 0x194408d877b0012 0x47c0cb82088447 0x89616082098112) (w 0x21dc1058207041e 0x4144a987490446 0x194401b80e70236 0x82e09c80e3042a)) (q (w 0x83e10a8053042d 0x21b402c80171051 0x81c328805510e2 0x5c0cb89b6802f) (w 0x254c09f803310d6 0x82c07980690236 0x10ec01b8139041e 0x38c29782150ca2)))) (q (q (q (w 0x59407f8150802f 0xdc0d180870012 0x5540cb8100841f 0x39c1078005042f) (w 0x14c050420f806e 0x204410a8651041e 0x36c2050c037002e 0x4040a581970392)) (q (w 0xdd443880a100fe 0x194401b80171022 0x5640884017842a 0x286092815504a2) (w 0x21c3f44159800a 0x4920e4c0e7006e 0x2ada107c0370346 0x21dc4358207044a))) (q (q (w 0x440aa42159c7a 0x82c01b8017042a 0x1c0d1401181c6 0x4040cb81550172) (w 0x4440880e31c7a 0x38f410b420b806e 0x4410580051022 0x64a008c03701c6)) (q (w 0x254c55b88d306b2 0x2784138811b005e 0x38f432b821c805f 0x1fc017865110de) (w 0x5c01b801101e6 0x5e011886e8023 0x86a011c22502b9 0x240aa80e7017a)))))) (q (q (q (q (q (w 0x4401b80a50cb2 0x38c01b821501c6 0x167c1178ab6805f 0x4e41f683890066) (w 0x22443494193806e 0x10040b2827706d2 0x64c0a881b10376 0x6840aa8e3d006e)) (q (w 0x5c43841658136 0xf140b281990272 0x46c4a9886b003e 0x13cc04080d5004e) (w 0xbc001800501c2 0x5e00880e31c7a 0x224c6d884090305 0xfb419d856c805f))) (q (q (w 0x15aa0b2c037078a 0x2adc160816503de 0x1e1c01b813f0066 0x3943e1811b12a6) (w 0x46a019c86f005e 0xcc323816583d2 0x191c32c80c90022 0x5c079807f014a)) (q (w 0xce4f0818a8023 0x29432c886f0022 0x4600b80f300fe 0x21c200bc0e70011) (w 0x2c299886d007e 0x21c07f400b90ee 0x21aa01fc007027e 0x4453f80370016)))) (q (q (q (w 0xe5c0d788768017 0x3fe53f827d01ae 0x1dc0c9c1370371 0x364103813503ca) (w 0x254c07f800910ee 0x4453f80370236 0x287a0ccc86b0016 0x254c13e806b0326)) (q (w 0x81c10441938236 0xb040c9800910ee 0xdc435819900ce 0x19e005801114fe) (w 0x3dc08d877b0595 0x3544378833072e 0x19c07084f30196 0x4453f80370016))) (q (q (w 0x143c2c387c68017 0x46c4a988711082 0x22fc493850e80cf 0x19e08d895300ce) (w 0x794438813f1c0d 0x21ac0338877040e 0xdc53f800b00fe 0x604120400b8022)) (q (w 0x38f40ea4011806e 0x19c0cb815480cf 0x14c400880e700cf 0x3de005800901ce) (w 0x19720c0c2d305f9 0x64e417880d07a2 0x21c40ccc0591055 0x35b443781b181c6))))) (q (q (q (q (w 0x3de01b80f7007e 0x30c44e81f31059 0x278405188b31aba 0x254c1cb88030272) (w 0x29fc08287490236 0x1b7400b80668187 0x21b41e88df280cf 0x37409b81e30336)) (q (w 0x24023806b026a 0x21bc07b8a7f02aa 0x8a440d419b80ce 0x65c03588a31126) (w 0xdc0aa80090336 0x3dc53f81050e56 0x3934061406780ce 0x44416080b48337))) (q (q (w 0x30c43580e9034a 0x1b741cb8a7f0336 0x1c0438097012a 0x36409a8871007e) (w 0x5dc00d81ea812b 0xe5c53f80410146 0x2c04a883110de 0xdc033803f01ee)) (q (w 0x3bc1198668812f 0x49410783c5097a 0x25c09780a30082 0x20c4437800714fe) (w 0xfc07b800b012a 0x2540d3803700ce 0xdc03380f70016 0x54c409404190e2)))) (q (q (q (w 0x714007887d10da 0x21bc016811b0ef6 0x38c3238659148e 0x3e020800b014a) (w 0x154409820510d5 0x83409a806300cf 0x140aa819701b6 0x150c5e581e2812b)) (q (w 0xb42e180a50036 0x8200dc00b006e 0x864378175027e 0x84016801b0a5d) (w 0x46c4a9809510de 0x2c01b800f14fe 0xc01b80a10082 0x3e4388041000a))) (q (q (w 0xaac102814f1049 0x782010c14b02ba 0x26409a8947076a 0x29401880d915a2) (w 0x2bc1cb822a8063 0xb040e8404181a6 0x1dc0f082fb07d6 0x14cc13a8041026a)) (q (w 0x1d24018886f1436 0x5342648105022a 0x5c1d48037014a 0x227a018c00b001e) (w 0x25e449889d00ea 0x21c443d807510f9 0x163c2ee8d6d14fe 0x204a04cc0310016))))))))) (q (q (q (q (q (q (q (w 0xfa418e834b04f2 0xb0403981fd040a 0x3c01b80af10d6 0x194408287490016) (w 0xf5c021407390de 0x62c055846b08d2 0x205c66381b30812 0x1944449889f02de)) (q (w 0xdc4055881a8087 0xc7420483c5037a 0x8141f488270116 0x1dc021802303fa) (w 0x38c0be8073026a 0xc42c783a9006e 0x21bc328811b12a6 0x264005800f002e))) (q (q (w 0x206c03a88268087 0x4d41028077104a 0x10c03c80410046 0xc404c886f0ca2) (w 0x2c2ee8037002e 0x742018c58f001e 0x19744384043814e 0x54408d89530086)) (q (w 0x21bc13c83c50ca2 0x13cc06a8027003e 0x3c0188a5d01c2 0x116c09a40318016) (w 0x682021c07704f2 0x8dc13e804f08b6 0xb0432580890222 0x1964435804305f6)))) (q (q (q (w 0x9b421c4073814a 0xe402d815b03f6 0x139419087711cfe 0x115c06c800900a2) (w 0x10c09a83350126 0x1dc09f83f304f2 0xdc298822d0272 0x56c1f281fa8073)) (q (w 0x160404680bd0426 0xb0434786911122 0x8143f1815d04ee 0x38f404980091026) (w 0x36401b8531045a 0x215c0f940438cb2 0x1f8c412881b101a 0x35c6b6839710d6))) (q (q (w 0x4143a480730072 0xdc298822d1c7a 0x14600780310016 0xbec1608e650411) (w 0x14413e800910d6 0x4143a480730072 0x3c01b822d1c7a 0xe601885310016)) (q (w 0x4d4028cb5101f9 0x16e01b807700d6 0x21c2028c051006d 0x84c02283c503c6) (w 0x287c0aa80ed026e 0x3c1d48051000e 0x21bc32880310016 0x2ff40a840518072))))) (q (q (q (q (w 0x70c398818502e2 0xea4022867f0cf6 0x192c088808880d7 0x14cc13a82fb0582) (w 0x14413e806b1436 0xea401b80a500b6 0x4143a4800b001e 0xc401c886f0ca2)) (q (w 0x212c689809080a3 0xf142878893118a 0x4dc1a589e1109a 0x4b408d895303ba) (w 0x16e437865101ba 0x16c00380b10249 0x14429880370022 0x3c018800b0072))) (q (q (w 0x254c2ee806480d7 0x43c00580e50fca 0x194408d877b00d6 0xe4065886f00a2) (w 0x194299805a80cb 0x2c01c8051006e 0x61a02dc00f0062 0x34c418839701a2)) (q (w 0x32c035810f00b6 0x194408d89530ef6 0x146028803910de 0x8c11f82050b09) (w 0x194408989f1024a 0xdc008886b00b7 0x1dc00485310016 0x21bc028827d026a)))) (q (q (q (w 0x19600780310072 0x67c43d8d1d04e5 0x124438825b0382 0x399443a818d00aa) (w 0x274032886b05f6 0x4d403180770012 0x1d24395805104fa 0xe44378651020a)) (q (w 0xc400783a9006e 0x3c0018158801f 0x22ba007c0370062 0x38c41881750036) (w 0x46c3bd80d50196 0x32406d886f0ca2 0x1844384031801e 0x194408d877b0062))) (q (q (w 0x32c06d80d510de 0x842018c00f0192 0xaaa01cc0850cbe 0x30c09f80210302) (w 0x27840fb80970a1e 0x46c4a98039001a 0x177401b8d6d14fe 0x2c00780c900fe)) (q (w 0x21c2010c0310b1e 0x8443786510036 0x4840fb401b81c6 0x1fc07980e30036) (w 0x3c010886f0ca2 0x6c00680328037 0x3cc005802110de 0xe200dc00f00fe)))))) (q (q (q (q (q (w 0x1e1c0f6802181b6 0x3cc0088a7f0236 0x14c4005800f0192 0x6fc43a40318036) (w 0x1e1c438886d1082 0x6c0188e3d0236 0x6e007807f01e6 0x7da018c0c9001d)) (q (w 0x254c00689e10a1e 0x213408d8389078a 0xcfc71e809b0342 0xc4040802100ba) (w 0x6c007807f00d2 0xb0417d40318016 0x170c0e58d9d07e6 0x20452e8037001a))) (q (q (w 0xf941c481a0801b 0x11201cc1cb0682 0xe450d80458002 0xea403480a5001a) (w 0x21bc32881050e92 0xbc06480330102 0x3cc005886f0ca2 0xc400d800f00fe)) (q (w 0x21401080088017 0x11c0aa400d80d2 0x6e0a281c8801f 0xfc071818f02e9) (w 0x2c00d8037002e 0x2940d88a1a805f 0xfc00d886f005e 0x6e0058037002e)))) (q (q (q (w 0xbe0c4825102f1 0x2a018c2531501 0x1c400c4039828a 0x3e409d8d6d032e) (w 0x38f408d89530282 0xe401b800b005e 0x57a00cc6dd0036 0x3ec0368197028a)) (q (w 0xbe71e803702f6 0x56c08081fd0079 0x280a01cc197017a 0x56c144835d0002) (w 0x21940048039019a 0x51401786590212 0x1b7471e801b0032 0x21c2000c0370016))) (q (q (w 0x254c09d803980e2 0x40058e3d0236 0x1b7400c802f028a 0x600581410036) (w 0x36409a8145010d 0x2c01b8001000e 0x22fc01881908003 0xc0410f83750352)) (q (w 0x4cc3e18651018e 0x5d200cc87510de 0x31c29880830282 0x5040c9402f8016) (w 0x514017887100b2 0x4cc3c680c70032 0x6c01b800110de 0x440cc40198016))))) (q (q (q (q (w 0xfc0ba88710352 0x31c43786510032 0xdc00d85310002 0x8340b240018016) (w 0x4d41218e3d0276 0x66005800101b6 0x170c0bc8891020d 0x46c4a980388037)) (q (w 0x38f400c8d6d0036 0x4ec05081350486 0xdc0a080db041a 0x400280030016) (w 0x31c09d80148003 0x504000886f0ca2 0x324000c00b028a 0x1fc01681b8802b))) (q (q (w 0x38f408d89530a5e 0x540a280010042 0x1f9c43840198016 0x644f08d6d0282) (w 0x38f408d895300fe 0x540a280010042 0x74c09540198016 0x6e05d81891ada)) (q (w 0x9fc43684bd1895 0x1e1c079801b02f6 0x60a00dce3d0236 0xbe71e81ad0806) (w 0xbc32c81410fcd 0x16fc037816308ce 0x6443a801b13c2 0x46c3c38953028a)))) (q (q (q (w 0xdc01080db1c7a 0x21403f80f30016 0x21ba00ac0150002 0x1fc00a80c70066) (w 0x6005800101e6 0x5e401a820102c9 0x1d443d4015828a 0x29fc2c78169194e)) (q (w 0x5942ee8d6d10e2 0x35b453f8145002a 0x50401b80170276 0x5600084f30016) (w 0x13c05284a10341 0x3ec004827d00f6 0xd410081b88033 0x4ec0bc81450032))) (q (q (w 0xdc08d89530002 0x23ba00cc00b1c7a 0x21c471e80a31ada 0x8b400c813b13c2) (w 0x50427980150a62 0x56000800b006e 0x2ec085859f0e85 0x278403e811a8033)) (q (w 0xec0ab82510032 0x504110884d06e2 0x8406d833f028a 0x35b453f80c90102) (w 0x3cc000800b006e 0x6600a808500fe 0x64064808103b1 0x6000801500d2))))))) (q (q (q (q (q (q (w 0x21bc32880cf0145 0x31c09d89e110e2 0x600581410002 0x722005c00f0141) (w 0x2092007c001028e 0x11cc08e889d0fb6 0x227c04788ac802b 0x6e020824a8033)) (q (w 0xb2a010c1470001 0x32c020882b002a 0x21bc328811b0ef6 0x4040168810802b) (w 0x38c00a402d8a5e 0x21bc3288037005a 0xb621c81ce802b 0x12f43af8b7d0c71))) (q (q (w 0x4042338811005a 0x1fcc071852f00be 0x194400080e50036 0x6405480b30196) (w 0x65c00a810d006e 0x4d408f80b90582 0x21bc01080870346 0x3c01b801701ce)) (q (w 0x3c09e8000801f 0xa0453a8022801f 0xdc4d5865910d6 0x324200ac001028e) (w 0x4ac2d281230b8e 0x19a00cc17f0172 0xdc00a8019032e 0x13471e852f028e)))) (q (q (q (w 0x36409a80630002 0x21dc0d7886a802b 0x194401b83970502 0x8c435401b8002) (w 0x6c02580239022 0x19440008147006e 0x1f8c409401b90de 0xbe1cb886b005b)) (q (w 0x6f2018c65101c6 0x7f412e8d550b3e 0x69c01b83f11022 0xc4297801903b6) (w 0x40a380370036 0x5c00a886f0ca2 0x3e000813d001e 0x29fc0f2882300a9))) (q (q (w 0x1ecc36e81aa802b 0x65c6b68a7f022e 0x209a00bc00f02aa 0x21ac3f181a5074e) (w 0x73200dc3970033 0x2c09a40319022 0xdc007801701ba 0x1c010820e8017)) (q (w 0x7d2005c00f0016 0x20440f380178cb2 0x4143a4814700e6 0xce29880251c7a) (w 0x41401ac7490061 0x10c43540399c7a 0x1964244819d0072 0x14c40128001028e))))) (q (q (q (q (w 0x2c04f800f006e 0x2dc07f886a8073 0x9f403d80330072 0x14c401b80250012) (w 0xce000800b001e 0xcc06e827d0011 0x1cc01140098016 0x38f40828749028e)) (q (w 0x462011c531004a 0x38f4011801b01d6 0xdc06c8025027a 0x2c0a3800f0a62) (w 0x16a011c0090002 0x21bc0a3886b036a 0x19440a3802f000e 0x3c000803710de))) (q (q (w 0x1e01180090016 0x2632c84890431 0x2453f8095006d 0x1c00080db026a) (w 0x21ac73281008013 0x19440a380370017 0x65c000800910de 0x3e003800502aa)) (q (w 0x4143a480ad0061 0x7c0d083ef0b3e 0x20407084cd004e 0xdc0718155001e) (w 0x19440038147000a 0x284000800910de 0x1c0028003006e 0x8e4088014801f)))) (q (q (q (w 0x56c6c581fd0029 0x170c12c8a1b149a 0x3c0048023014a 0x140aa8057032e) (w 0xdc0008007028e 0xe5c3288018802b 0x51c01b813d002a 0x3c004886f0002)) (q (w 0x10242398102802b 0x15740e388d91072 0x16840528a1b0aae 0x6841e283ef07e2) (w 0x3840658027003e 0x55400a808114f6 0x1c0028001006e 0xe5c004886f0ca2))) (q (q (w 0xc01b80a1001e 0x2001c007000a 0x2001c0030286 0x324001c0030292) (w 0x1e25e818a800b 0x38f44db81970015 0x1a401b80e30a5e 0x4a004c0210006)) (q (w 0x2e1cb8a7f1022 0x29343a180c10b51 0x101c2e18259070e 0xc03480370016) (w 0x3e00080090042 0x3c03f8a7f0035 0xc01b80210012 0x38f4006886e8013)))))) (q (q (q (q (w 0x35b40f6400d8ca2 0x2400683290f0e 0x2601b800301e6 0x2401b8a7f005d) (w 0x52400081430042 0x3d406240098002 0x32426684db0c76 0x5c0fc81290836)) (q (w 0xc042807f01c6 0x3e00480011356 0x3c14081470015 0x5240048001006e) (w 0x19fc0ca400b8002 0x56c00e80290d02 0xc7c098809b0406 0x2940f889710eba))) (q (q (w 0x4a4034805302da 0x400481470192 0x3e01b80030016 0x3c00483a90089) (w 0x20440b9886a801f 0xdc08287490042 0x4e001800d001e 0x101c0948389024d)) (q (w 0x2400180690002 0x524005800f0026 0x51c01a400b8002 0xdc0528647020a) (w 0x29b2007c0010016 0x35b40fc886f000e 0xc00080f3014a 0x16ea003c009001e)))) (q (q (q (w 0x4452e805d03be 0xc005800d0192 0x14c40048001001e 0xe0008149000e) (w 0x34cc426833f1435 0xc05280050102 0x24000800f07de 0x40a180010292)) (q (w 0xaa001c81d0003 0x40b040058002 0x9843e088ce800f 0x7fc1c884230d2e) (w 0x75c0788167017e 0x61c0d2818d10e2 0x5ac01b80e50f1a 0x20c4438887b0056))) (q (q (w 0xe5c001886f1262 0x264358001000e 0xdc43581470059 0xac0038933072e) (w 0x37a003c0090002 0x21f4237800517da 0x21c400180c710de 0x1c0a480071056)) (w 0x6da003c1370007 0x440e81611266 0x50c002800710e2 0x6)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h55 h61 h79 h80 h91 h95 h109 h119 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u45 := (R (R (R Z4040 u27 27) u91 91) u109 109)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2567254 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3881,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1185,Z2063,Z2920⟩,⟨⟨(R u79 Z344 79),Z4053,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1412,Z2250,Z3107⟩,⟨(R Z639 u15 15),Z1606,(R u127 (R u79 Z2427 79) 127),Z3422⟩,⟨Z995,Z1881,Z2691,Z3735⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3914,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1215,(R u34 Z2132 34),Z2965⟩,⟨⟨(R u1 Z420 1),Z4103,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1453,Z2270,Z3220⟩,⟨(R u80 Z700 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2482 u128 128),Z3528⟩,⟨Z1051,(R u98 Z1942 98),Z2745,Z3786⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z3944 u27 27) u91 91),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1242,Z2178,(R Z3013 u114 114)⟩,⟨⟨Z471,Z4138,Z471,Z471⟩,Z1500,(R u45 Z2331 45),(R u127 Z3258 127)⟩,⟨(R u80 (R u79 Z809 79) 80),Z1791,(R Z2620 u55 55),Z3615⟩,⟨(R u18 Z1081 18),(R Z2009 u119 119),(R Z2779 u50 50),Z3823⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4025,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1306 18),Z2219,(R Z3068 u91 91)⟩,⟨Z567,Z1533,Z2375,Z3323⟩,⟨Z936,(R u98 Z1827 98),Z2653,Z3675⟩,⟨(R Z1151 u55 55),Z2031,Z2875,Z3849⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3885,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1192,(R u45 Z2076 45),(R Z2934 u61 61)⟩,⟨⟨Z360,Z4062,Z360,Z360⟩,Z1433,Z2255,Z3117⟩,⟨Z650,(R Z1630 u16 16),Z2456,Z3451⟩,⟨(R u82 Z1007 82),(R (R Z1903 u97 97) u109 109),(R Z2696 u114 114),Z3741⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3918,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1222,(R u98 Z2148 98),Z2971⟩,⟨⟨(R u65 Z434 65),Z4111,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1471 u61 61),Z2274,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u80 (R u79 Z752 79) 80),Z1754,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3542⟩,⟨Z1058,Z1958,(R (R Z2750 u119 119) u125 125),Z3793⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3950,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1267,Z2193,(R u63 Z3019 63)⟩,⟨⟨(R Z511 u66 66),Z4154,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1504,(R u45 Z2336 45),(R u63 Z3267 63)⟩,⟨(R u80 (R u79 Z813 79) 80),(R Z1795 u97 97),Z2629,Z3619⟩,⟨(R u18 Z1094 18),Z2015,Z2787,Z3829⟩⟩,⟨⟨⟨Z310,(R (R Z4034 u27 27) u91 91),Z310,Z310⟩,(R u82 Z1323 82),Z2224,Z3080⟩,⟨(R Z590 u16 16),Z1539,(R Z2380 u109 109),Z3328⟩,⟨Z950,(R u98 Z1837 98),Z2657,Z3684⟩,⟨Z1156,Z2042,(R Z2883 u55 55),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3900,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1199,Z2100,Z2942⟩,⟨⟨(R Z378 u16 16),Z4068,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1440,Z2259,(R Z3122 u128 128)⟩,⟨Z671,(R u80 Z1646 80),(R Z2460 u16 16),Z3489⟩,⟨(R u82 Z1011 82),(R u34 Z1916 34),Z2710,Z3760⟩⟩,⟨⟨⟨Z159,Z3929,Z159,Z159⟩,Z1226,(R u98 Z2158 98),(R Z2991 u50 50)⟩,⟨⟨(R u65 Z446 65),Z4118,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1481,(R u45 Z2294 45),(R Z3229 u128 128)⟩,⟨(R u80 (R u79 Z759 79) 80),Z1766,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3589⟩,⟨Z1069,(R Z1983 u55 55),Z2755,Z3801⟩⟩,⟨⟨⟨Z244,Z3957,Z244,Z244⟩,(R (R Z1285 u81 81) u91 91),Z2204,(R u63 Z3030 63)⟩,⟨⟨(R (R Z533 u15 15) u27 27),Z4158,(R (R Z533 u15 15) u27 27),(R (R Z533 u15 15) u27 27)⟩,Z1514,Z2341,(R u63 Z3271 63)⟩,⟨(R u80 Z829 80),(R u34 Z1802 34),Z2640,Z3639⟩,⟨(R u82 Z1107 82),Z2020,Z2794,Z3835⟩⟩,⟨⟨⟨(R u79 Z331 79),(R (R Z4041 u27 27) u91 91),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u82 Z1331 82),Z2232,Z3092⟩,⟨Z615,Z1546,(R u63 Z2390 63),Z3339⟩,⟨(R (R Z967 u81 81) u91 91),Z1852,(R Z2671 u50 50),Z3710⟩,⟨(R Z1176 u95 95),Z2046,Z2901,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3906,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1211,(R (R Z2115 u97 97) u109 109),(R Z2960 u125 125)⟩,⟨⟨(R u80 Z399 80),Z4075,(R u80 Z399 80),(R u80 Z399 80)⟩,(R Z1444 u91 91),Z2266,(R Z3198 u61 61)⟩,⟨(R Z693 u16 16),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2466,Z3498⟩,⟨Z1027,Z1929,(R (R Z2726 u55 55) u61 61),Z3764⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3936,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1232,Z2166,Z2998⟩,⟨⟨(R u65 Z452 65),Z4123,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1496 u95 95) u125 125),(R (R u45 Z2301 45) u61 61),(R u63 Z3242 63)⟩,⟨(R u80 (R u79 Z805 79) 80),Z1779,Z2604,Z3602⟩,⟨(R Z1074 u81 81),Z1991,Z2768,Z3808⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z4017 u27 27) u91 91),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1297 18),Z2212,(R u127 Z3050 127)⟩,⟨⟨(R u79 Z551 79),Z4163,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1528,Z2345,Z3317⟩,⟨(R u82 Z910 82),(R u34 Z1814 34),(R Z2645 u119 119),Z3651⟩,⟨(R u82 Z1120 82),Z2027,(R Z2804 u114 114),Z3841⟩⟩,⟨⟨⟨(R u79 Z340 79),(R (R Z4047 u27 27) u91 91),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1406,Z2239,Z3099⟩,⟨(R u45 Z627 45),(R u63 Z1557 63),(R u127 Z2414 127),Z3392⟩,⟨(R u18 Z974 18),(R u45 Z1866 45),Z2680,Z3721⟩,⟨(R (R Z1180 u95 95) u119 119),Z2054,(R (R Z2909 u119 119) u128 128),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1187,Z2064,Z2922⟩,⟨⟨Z345,Z4056,Z345,Z345⟩,Z1413,Z2252,Z3111⟩,⟨(R u79 Z645 79),Z1617,(R u127 (R u79 Z2428 79) 127),Z3430⟩,⟨(R u82 Z997 82),Z1882,Z2692,Z3737⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3915,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1216,(R u34 Z2134 34),Z2966⟩,⟨⟨(R u1 Z423 1),Z4105,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1455,Z2271,Z3221⟩,⟨(R u80 Z701 80),Z1746,Z2488,Z3536⟩,⟨Z1052,(R u98 Z1943 98),(R (R Z2747 u119 119) u125 125),Z3787⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3945,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1254,Z2184,(R Z3015 u114 114)⟩,⟨⟨Z472,Z4139,Z472,Z472⟩,Z1501,(R u45 Z2332 45),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨(R u80 (R u79 Z810 79) 80),Z1792,Z2622,Z3616⟩,⟨(R u18 Z1082 18),(R Z2010 u119 119),Z2781,Z3826⟩⟩,⟨⟨⟨Z300,Z4028,Z300,Z300⟩,(R u82 Z1316 82),Z2221,Z3071⟩,⟨Z568,Z1534,(R Z2377 u109 109),Z3324⟩,⟨(R (R Z938 u17 17) u27 27),(R u98 Z1828 98),Z2654,Z3680⟩,⟨(R Z1152 u55 55),Z2039,Z2878,Z3854⟩⟩⟩,⟨⟨⟨⟨Z88,Z3886,Z88,Z88⟩,Z1196,(R u45 Z2077 45),(R Z2935 u61 61)⟩,⟨⟨(R Z374 u16 16),Z4063,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1436,Z2256,(R Z3118 u128 128)⟩,⟨(R u79 Z656 79),(R Z1631 u16 16),(R Z2457 u16 16),Z3456⟩,⟨(R u82 Z1008 82),(R (R Z1904 u97 97) u109 109),(R Z2697 u114 114),Z3756⟩⟩,⟨⟨⟨Z139,(R (R Z3923 u27 27) u91 91),Z139,Z139⟩,Z1223,(R u98 Z2151 98),Z2978⟩,⟨⟨(R u65 Z437 65),Z4112,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1472 u61 61),Z2275,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u80 (R u79 Z754 79) 80),Z1763,Z2525,Z3543⟩,⟨Z1063,Z1962,(R Z2751 u125 125),Z3794⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3952,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1268,Z2195,(R u63 Z3023 63)⟩,⟨⟨Z512,Z4155,Z512,Z512⟩,Z1510,(R u45 Z2337 45),(R u63 Z3268 63)⟩,⟨(R u80 Z814 80),(R Z1796 u97 97),Z2630,Z3620⟩,⟨(R u18 Z1095 18),Z2016,Z2788,Z3830⟩⟩,⟨⟨⟨(R u79 Z328 79),(R (R Z4035 u27 27) u91 91),(R u79 Z328 79),(R u79 Z328 79)⟩,(R u82 Z1325 82),Z2228,Z3081⟩,⟨(R u80 Z597 80),Z1541,Z2382,Z3333⟩,⟨Z962,(R u98 Z1838 98),Z2664,Z3686⟩,⟨Z1158,Z2043,(R Z2884 u55 55),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z3901 u27 27) u91 91),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1200,Z2106,Z2947⟩,⟨⟨(R Z379 u16 16),Z4070,(R Z379 u16 16),(R Z379 u16 16)⟩,(R Z1441 u91 91),Z2261,(R Z3123 u128 128)⟩,⟨Z678,(R u80 Z1649 80),(R Z2461 u16 16),Z3493⟩,⟨(R u82 Z1012 82),(R u34 Z1917 34),(R (R Z2721 u55 55) u61 61),Z3761⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3931,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1227,(R u98 Z2160 98),Z2992⟩,⟨⟨(R u65 Z447 65),Z4120,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1490,(R (R u45 Z2297 45) u61 61),(R u63 Z3233 63)⟩,⟨(R u79 Z765 79),(R Z1769 u33 33),Z2594,Z3591⟩,⟨(R Z1070 u81 81),(R Z1984 u55 55),Z2757,Z3803⟩⟩,⟨⟨⟨Z249,Z3958,Z249,Z249⟩,(R (R Z1287 u81 81) u91 91),Z2205,(R u63 Z3035 63)⟩,⟨⟨(R u79 Z539 79),Z4159,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1516,Z2342,(R u63 Z3272 63)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1810 34),(R Z2641 u119 119),Z3641⟩,⟨(R u82 Z1109 82),Z2021,Z2795,Z3837⟩⟩,⟨⟨⟨Z332,(R (R Z4044 u27 27) u91 91),Z332,Z332⟩,(R u82 Z1332 82),Z2233,Z3093⟩,⟨Z618,Z1547,(R u63 (R u45 Z2394 45) 63),Z3341⟩,⟨(R (R Z969 u81 81) u91 91),(R u45 Z1854 45),(R Z2673 u50 50),Z3716⟩,⟨(R (R Z1177 u95 95) u119 119),Z2047,Z2904,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3909,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1212,(R (R Z2116 u97 97) u109 109),(R Z2961 u125 125)⟩,⟨⟨Z402,Z4076,Z402,Z402⟩,(R Z1445 u91 91),Z2267,(R Z3199 u61 61)⟩,⟨(R Z694 u16 16),(R u98 Z1735 98),(R u80 Z2474 80),Z3500⟩,⟨Z1032,(R u98 Z1932 98),Z2732,Z3773⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3938,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1233,Z2170,Z3003⟩,⟨⟨Z455,Z4135,Z455,Z455⟩,(R (R Z1497 u95 95) u125 125),(R (R u45 Z2302 45) u61 61),(R u63 Z3243 63)⟩,⟨(R u80 (R u79 Z806 79) 80),Z1780,(R Z2615 u55 55),Z3610⟩,⟨(R Z1075 u81 81),Z1997,Z2773,Z3810⟩⟩,⟨⟨⟨Z276,Z4018,Z276,Z276⟩,(R u18 Z1299 18),Z2216,(R u127 Z3055 127)⟩,⟨⟨(R u79 Z556 79),Z4164,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1529,Z2367,Z3318⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1815 34),(R Z2646 u119 119),Z3654⟩,⟨Z1129,Z2028,(R Z2805 u114 114),Z3842⟩⟩,⟨⟨⟨(R u79 Z341 79),(R (R Z4048 u27 27) u91 91),(R u79 Z341 79),(R u79 Z341 79)⟩,Z1407,Z2240,Z3100⟩,⟨(R u45 Z628 45),(R u63 Z1562 63),(R u127 Z2416 127),Z3395⟩,⟨(R u18 Z981 18),(R u45 Z1867 45),Z2681,Z3722⟩,⟨(R (R Z1181 u95 95) u119 119),Z2056,(R (R Z2910 u119 119) u128 128),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1190,(R u45 Z2065 45),Z2928⟩,⟨⟨(R u79 Z346 79),Z4059,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1414,Z2253,Z3112⟩,⟨(R u79 Z646 79),(R Z1627 u16 16),Z2435,Z3439⟩,⟨(R u82 Z998 82),Z1894,Z2693,Z3738⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3916,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1217,Z2140,Z2968⟩,⟨⟨(R u1 Z424 1),Z4108,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1469 u61 61),Z2272,Z3222⟩,⟨(R u80 Z713 80),Z1751,Z2499,Z3538⟩,⟨Z1053,(R u98 Z1948 98),(R (R Z2748 u119 119) u125 125),Z3789⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3946,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1256 u17 17) u27 27),Z2185,(R Z3016 u114 114)⟩,⟨⟨(R Z506 u66 66),Z4140,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1502,(R u45 Z2333 45),(R u63 Z3265 63)⟩,⟨(R u80 (R u79 Z811 79) 80),(R Z1793 u97 97),Z2624,Z3617⟩,⟨(R u18 Z1088 18),Z2011,Z2782,Z3827⟩⟩,⟨⟨⟨Z304,Z4029,Z304,Z304⟩,(R u82 Z1319 82),Z2222,Z3073⟩,⟨Z573,Z1535,(R Z2378 u109 109),Z3325⟩,⟨(R (R Z941 u17 17) u27 27),(R u98 Z1829 98),Z2655,Z3682⟩,⟨(R Z1153 u55 55),Z2040,(R Z2880 u55 55),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3895,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1197,(R u45 Z2083 45),(R Z2938 u61 61)⟩,⟨⟨(R Z375 u16 16),Z4064,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1437,Z2257,(R Z3119 u128 128)⟩,⟨(R u79 Z658 79),(R Z1632 u16 16),(R Z2458 u16 16),Z3458⟩,⟨(R u82 Z1009 82),Z1905,(R Z2699 u114 114),Z3758⟩⟩,⟨⟨⟨Z146,Z3925,Z146,Z146⟩,Z1224,(R u98 Z2154 98),(R Z2989 u50 50)⟩,⟨⟨(R u65 Z440 65),Z4113,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1473 u61 61),(R u45 Z2281 45),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u80 (R u79 Z755 79) 80),Z1764,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3553⟩,⟨Z1064,(R Z1979 u55 55),(R (R Z2752 u119 119) u125 125),Z3799⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3955,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1280,Z2196,(R u63 Z3024 63)⟩,⟨⟨Z516,Z4156,Z516,Z516⟩,Z1512,(R u45 Z2338 45),(R u63 Z3269 63)⟩,⟨(R u80 Z817 80),Z1799,Z2634,Z3632⟩,⟨Z1100,Z2018,Z2789,Z3831⟩⟩,⟨⟨⟨Z329,(R (R Z4038 u27 27) u91 91),Z329,Z329⟩,(R u82 Z1328 82),Z2229,Z3086⟩,⟨(R u80 Z598 80),Z1542,(R u63 (R u45 Z2385 45) 63),Z3335⟩,⟨(R (R Z964 u81 81) u91 91),(R u98 Z1839 98),Z2665,Z3688⟩,⟨Z1161,Z2044,Z2897,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3902,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1202,(R (R Z2111 u97 97) u109 109),Z2953⟩,⟨⟨(R u80 Z387 80),Z4073,(R u80 Z387 80),(R u80 Z387 80)⟩,(R Z1442 u91 91),Z2262,Z3177⟩,⟨Z680,(R (R Z1654 u95 95) u128 128),Z2462,Z3495⟩,⟨Z1021,(R u34 Z1918 34),(R (R Z2722 u55 55) u61 61),Z3762⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3934,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1229,(R u98 Z2161 98),Z2994⟩,⟨⟨(R u65 Z449 65),Z4121,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1494 u95 95),(R (R u45 Z2299 45) u61 61),(R u63 Z3235 63)⟩,⟨(R (R u79 Z776 79) u95 95),Z1777,Z2597,Z3595⟩,⟨(R Z1071 u81 81),Z1988,Z2761,Z3805⟩⟩,⟨⟨⟨Z261,Z3959,Z261,Z261⟩,Z1288,Z2206,(R u127 Z3045 127)⟩,⟨⟨(R u79 Z543 79),Z4161,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1525,Z2343,(R u63 Z3273 63)⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),(R Z2642 u119 119),Z3642⟩,⟨(R u82 Z1113 82),Z2025,Z2799,Z3839⟩⟩,⟨⟨⟨(R u79 Z334 79),(R (R Z4045 u27 27) u91 91),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1337,Z2235,Z3094⟩,⟨Z624,Z1551,(R u63 (R u45 Z2396 45) 63),Z3357⟩,⟨Z970,(R u45 Z1860 45),Z2678,Z3718⟩,⟨(R Z1178 u119 119),Z2051,(R (R Z2906 u119 119) u128 128),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3912,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1213,Z2117,(R Z2963 u125 125)⟩,⟨⟨Z406,Z4077,Z406,Z406⟩,Z1447,Z2268,(R Z3200 u61 61)⟩,⟨(R Z695 u16 16),(R u98 Z1736 98),(R u80 Z2476 80),Z3506⟩,⟨Z1038,(R u98 Z1936 98),Z2733,Z3774⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3939,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1234,Z2172,Z3004⟩,⟨⟨Z459,Z4136,Z459,Z459⟩,(R Z1498 u125 125),Z2329,(R u63 Z3246 63)⟩,⟨(R u80 (R u79 Z807 79) 80),Z1789,(R Z2616 u55 55),Z3613⟩,⟨Z1076,(R Z2005 u119 119),(R Z2776 u50 50),Z3816⟩⟩,⟨⟨⟨Z277,Z4019,Z277,Z277⟩,(R u18 Z1302 18),Z2217,(R u127 Z3056 127)⟩,⟨⟨(R Z562 u91 91),Z4165,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1530,Z2369,Z3319⟩,⟨Z917,Z1824,Z2647,Z3661⟩,⟨Z1134,Z2029,Z2859,Z3847⟩⟩,⟨⟨⟨Z342,(R (R Z4049 u27 27) u91 91),Z342,Z342⟩,Z1410,Z2241,Z3101⟩,⟨(R u45 Z637 45),(R u63 Z1568 63),(R u127 (R u79 Z2418 79) 127),Z3397⟩,⟨(R u18 Z983 18),(R u45 Z1872 45),Z2682,Z3724⟩,⟨Z1182,Z2058,Z2912,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3884,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1191,(R u45 Z2070 45),(R Z2933 u61 61)⟩,⟨⟨Z349,Z4061,Z349,Z349⟩,Z1432,Z2254,Z3113⟩,⟨(R u79 Z647 79),(R Z1629 u16 16),Z2446,Z3445⟩,⟨(R u82 Z1000 82),(R (R Z1900 u97 97) u109 109),(R Z2695 u114 114),Z3739⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3917,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1218,(R u98 Z2145 98),Z2969⟩,⟨⟨(R u1 Z426 1),Z4110,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1470 u61 61),Z2273,Z3223⟩,⟨(R u80 (R u79 Z751 79) 80),Z1752,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3540⟩,⟨Z1057,Z1955,(R Z2749 u119 119),Z3791⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3949,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1259 u17 17) u27 27),Z2191,Z3018⟩,⟨⟨(R Z507 u66 66),Z4153,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1503,(R u45 Z2335 45),(R u63 Z3266 63)⟩,⟨(R u80 (R u79 Z812 79) 80),(R Z1794 u97 97),Z2628,Z3618⟩,⟨(R u18 Z1089 18),Z2013,Z2783,Z3828⟩⟩,⟨⟨⟨Z307,Z4030,Z307,Z307⟩,(R u82 Z1322 82),Z2223,Z3079⟩,⟨(R Z588 u16 16),Z1536,(R Z2379 u109 109),Z3327⟩,⟨Z949,(R u98 Z1836 98),Z2656,Z3683⟩,⟨(R Z1154 u55 55),Z2041,(R Z2881 u55 55),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3896,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1198,Z2093,Z2940⟩,⟨⟨(R Z377 u16 16),Z4067,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1438,Z2258,(R Z3120 u128 128)⟩,⟨(R Z669 u109 109),(R u80 Z1644 80),(R Z2459 u16 16),Z3488⟩,⟨(R u82 Z1010 82),(R u34 Z1911 34),Z2700,Z3759⟩⟩,⟨⟨⟨Z158,Z3928,Z158,Z158⟩,Z1225,(R u98 Z2157 98),(R Z2990 u50 50)⟩,⟨⟨(R u65 Z443 65),Z4115,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1478,(R u45 Z2283 45),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u80 (R u79 Z757 79) 80),Z1765,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3560⟩,⟨Z1065,(R Z1982 u55 55),Z2753,Z3800⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3956,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1282 u81 81) u91 91),Z2197,(R u63 Z3029 63)⟩,⟨⟨Z521,Z4157,Z521,Z521⟩,Z1513,(R u45 Z2339 45),(R u63 Z3270 63)⟩,⟨(R u80 Z821 80),(R u34 Z1800 34),Z2635,Z3633⟩,⟨(R u82 Z1103 82),Z2019,Z2793,Z3833⟩⟩,⟨⟨⟨Z330,(R (R Z4039 u27 27) u91 91),Z330,Z330⟩,(R u82 Z1329 82),Z2230,Z3091⟩,⟨(R u80 Z610 80),Z1545,(R u63 Z2388 63),Z3337⟩,⟨(R (R Z965 u81 81) u91 91),Z1850,(R Z2670 u50 50),Z3708⟩,⟨Z1167,Z2045,Z2898,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3903,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1210,(R (R Z2112 u97 97) u109 109),(R Z2959 u125 125)⟩,⟨⟨(R u80 Z388 80),Z4074,(R u80 Z388 80),(R u80 Z388 80)⟩,(R Z1443 u91 91),Z2265,Z3196⟩,⟨(R Z692 u16 16),(R u34 Z1719 34),Z2463,Z3496⟩,⟨Z1023,(R u34 Z1922 34),(R (R Z2724 u55 55) u61 61),Z3763⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3935,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1231,(R u98 Z2163 98),Z2995⟩,⟨⟨(R u65 Z450 65),Z4122,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1495 u95 95) u125 125),(R (R u45 Z2300 45) u61 61),(R u63 Z3236 63)⟩,⟨(R u80 (R u79 Z804 79) 80),Z1778,Z2603,Z3596⟩,⟨(R Z1072 u81 81),Z1989,Z2762,Z3806⟩⟩,⟨⟨⟨Z262,Z3960,Z262,Z262⟩,(R u18 Z1290 18),Z2211,(R u127 Z3049 127)⟩,⟨⟨(R u79 Z545 79),Z4162,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1527,Z2344,(R u63 Z3274 63)⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),(R Z2643 u119 119),Z3644⟩,⟨(R u82 Z1115 82),Z2026,(R Z2802 u114 114),Z3840⟩⟩,⟨⟨⟨(R u79 Z335 79),(R (R Z4046 u27 27) u91 91),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1394,Z2236,Z3096⟩,⟨(R u45 Z625 45),Z1552,(R u63 Z2399 63),Z3373⟩,⟨(R u18 Z972 18),(R u45 Z1861 45),Z2679,Z3719⟩,⟨(R (R Z1179 u95 95) u119 119),Z2053,(R (R Z2907 u119 119) u128 128),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3913,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1214,(R u34 Z2125 34),(R Z2964 u125 125)⟩,⟨⟨(R u1 Z417 1),Z4078,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1452,Z2269,(R Z3201 u61 61)⟩,⟨(R Z697 u16 16),(R u98 Z1739 98),(R u80 Z2479 80),Z3515⟩,⟨Z1039,(R u98 Z1937 98),Z2736,Z3784⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3943,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1235,Z2173,Z3007⟩,⟨⟨Z460,Z4137,Z460,Z460⟩,(R (R Z1499 u95 95) u125 125),(R u45 Z2330 45),(R u63 (R (R Z3247 u55 55) u61 61) 63)⟩,⟨(R u80 (R u79 Z808 79) 80),Z1790,(R Z2619 u55 55),Z3614⟩,⟨(R u18 Z1077 18),(R Z2008 u119 119),(R Z2778 u50 50),Z3817⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4022,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u18 Z1303 18),Z2218,(R u127 Z3061 127)⟩,⟨⟨Z565,Z4167,Z565,Z565⟩,Z1532,Z2374,Z3321⟩,⟨Z924,(R u98 Z1826 98),Z2652,Z3670⟩,⟨Z1146,Z2030,Z2870,Z3848⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4050,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1411,Z2242,Z3105⟩,⟨(R u45 Z638 45),(R (R Z1574 u15 15) u27 27),(R u127 Z2425 127),Z3399⟩,⟨(R u18 Z985 18),(R Z1875 u33 33),Z2690,Z3733⟩,⟨Z1184,Z2059,Z2915,Z3880⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
