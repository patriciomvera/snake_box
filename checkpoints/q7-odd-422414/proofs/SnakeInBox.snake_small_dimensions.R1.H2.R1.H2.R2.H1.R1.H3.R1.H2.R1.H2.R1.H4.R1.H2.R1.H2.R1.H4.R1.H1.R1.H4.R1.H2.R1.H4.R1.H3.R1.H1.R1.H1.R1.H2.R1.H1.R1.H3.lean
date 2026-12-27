import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2573951 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3162467) (lf 90119) (lf 90119)) (lf 88521357631633) (lf 106115557171361) (lf 136905372803273)) (node (node (lf 25840603766799) (lf 126453501706256) (lf 25840603766799) (lf 25840603766799)) (lf 129204361732267) (lf 6241787981) (lf 13651140117479000129586)) (node (node (lf 10403111059) (lf 136351925076026) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 16309182611) (lf 8255266875)) (node (lf 10671595675) (lf 33539064487979) (lf 1567303803253391388) (lf 3178789))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (lf 12953329817) (lf 56630151012359) (lf 130307900137643)) (node (node (lf 113811198713999) (lf 133051108442136) (lf 113811198713999) (lf 113811198713999)) (lf 7315365933) (lf 12322785372643846045710) (lf 66528306159669)) (node (node (lf 47830433718291) (lf 128657222615126) (lf 47830433718291) (lf 47830433718291)) (lf 63225878454323) (lf 16443416725) (lf 1139544861982818492)) (node (lf 51131384569883) (lf 102816283967642) (lf 6376054863) (lf 3211569))) (node (node (node (lf 900812294652502150) (lf 3309941) (lf 900812294652502150) (lf 900812294652502150)) (lf 95668787273862) (lf 7047028807) (lf 13429788193594314162220)) (node (node (lf 44533509398543) (lf 1294366) (lf 44533509398543) (lf 44533509398543)) (lf 11142112670088899674150) (lf 62127843434569) (lf 1117027414004367540)) (node (node (lf 963853893275631750) (lf 138554572243056) (lf 963853893275631750) (lf 963853893275631750)) (lf 12416622771) (lf 14430036119) (lf 3195139)) (node (lf 8117414157133615939724) (lf 95507501207548606221221916) (lf 16242229475) (lf 3473729))) (node (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (lf 12416524425) (lf 58829174300683) (lf 13577380161132188991568)) (node (node (lf 7674638247921714299016) (lf 1523770) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622097) (lf 16174948553) (lf 13872528070710125068344)) (node (lf 6789122479188201341064) (lf 66524816023577) (lf 14564270233) (lf 3522833)) (node (lf 87971601793174) (lf 9298023808194401697964) (lf 15504007335) (lf 3408207)))) (node (node (node (node (lf 1204363) (lf 3424615) (lf 1204363) (lf 1204363)) (lf 106113677910169) (lf 106115490054304) (lf 1080992019110232232)) (node (node (lf 43432789794827) (lf 136349106503696) (lf 43432789794827) (lf 43432789794827)) (lf 129204361715851) (lf 14027432139) (lf 16443662547)) (node (node (lf 14161240211) (lf 126456722931776) (lf 14161240211) (lf 14161240211)) (lf 106114751766673) (lf 6241820755) (lf 114852675792889672658419804)) (node (lf 102815008776339) (lf 94905178124558541550665754) (lf 1810589) (lf 3309861))) (node (node (node (lf 11208417415) (lf 3375473) (lf 11208417415) (lf 11208417415)) (lf 1417385) (lf 127007486189767) (lf 129758144315562)) (node (node (lf 96217938911367) (lf 95667980976156) (lf 96217938911367) (lf 96217938911367)) (lf 12685025453) (lf 114912858300615) (lf 13724918087124272185396)) (node (node (lf 47830836371475) (lf 138552827412566) (lf 47830836371475) (lf 47830836371475)) (lf 1378164161628233746) (lf 47834326425623) (lf 1007711)) (node (lf 85837127537679366701088780) (lf 35738222026781) (lf 14832836769) (lf 3178809))) (node (node (node (lf 1812062219) (lf 3424633) (lf 1812062219) (lf 1812062219)) (lf 3288670247) (lf 14027399367) (lf 139104127639757)) (node (node (lf 82209907429036952849055752) (lf 126454441230366) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318524510375) (lf 62127843385361) (lf 2040039)) (node (lf 31337759301653) (lf 12685090997) (lf 66526426882073) (lf 3293443)) (node (lf 34636696870935) (lf 139101174472891) (lf 57731273252903) (lf 3178821))) (node (node (node (lf 24740957921293) (lf 3473791) (lf 24740957921293) (lf 24740957921293)) (lf 1400875) (lf 129206509478091) (lf 13577380161131920359472)) (node (node (lf 1204243) (lf 1884262) (lf 1204243) (lf 1204243)) (lf 62126769446957) (lf 8855378520966094717072) (lf 16712016089)) (node (lf 7969822190145161576584) (lf 11511308765289616048152) (lf 14832787611) (lf 3473689)) (node (lf 1318945) (lf 4362592303) (lf 1908841) (lf 3539279)))) (node (node (node (node (lf 1543626759) (lf 3260777) (lf 1543626759) (lf 1543626759)) (lf 12953329823) (lf 1679561) (lf 67627280850987)) (node (node (lf 87420906365067) (lf 1245208) (lf 87420906365067) (lf 87420906365067)) (lf 1053937981860438154) (lf 14832771277) (lf 16309313747)) (node (node (lf 29139004497941) (lf 138551351017536) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607913) (lf 14832804051) (lf 114852565098911132447113276)) (node (lf 12550660251) (lf 103916399648923) (lf 14832738461) (lf 3162411))) (node (node (node (lf 13745036271623) (lf 3482023) (lf 13745036271623) (lf 13745036271623)) (lf 1368103) (lf 118211393151111) (lf 62129722712141)) (node (node (lf 6420178585566483398790) (lf 113260167282716) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 15906349229) (lf 114363102478534) (lf 139104664576181)) (node (node (lf 118207768879251) (lf 136354877866086) (lf 118207768879251) (lf 118207768879251)) (lf 102266662445202) (lf 12617996332616565440534) (lf 8658067577)) (node (lf 121506572230805) (lf 68723570860077) (lf 14765719712) (lf 3391803))) (node (node (node (lf 5033385995) (lf 3187075) (lf 5033385995) (lf 5033385995)) (lf 7046897705) (lf 15638077641) (lf 139104127393965)) (node (node (lf 97317584773263) (lf 138549069316126) (lf 97317584773263) (lf 97317584773263)) (lf 792729753094504590) (lf 132505178595529) (lf 1892567)) (node (lf 48932092846103) (lf 16443220149) (lf 119311441764505) (lf 3482023)) (node (lf 86441664369572614550798350) (lf 139100906021021) (lf 1612345848116068390) (lf 3342661))) (node (node (node (lf 918820095555379338) (lf 85771570872336) (lf 918820095555379338) (lf 918820095555379338)) (lf 32438747488267) (lf 13893197963) (lf 132506789224625)) (node (node (lf 5570224147) (lf 2031736) (lf 5570224147) (lf 5570224147)) (lf 62125695639569) (lf 63227623530515) (lf 136905641238713)) (node (lf 17044376608779) (lf 136902151184553) (lf 120960373571738) (lf 3391773)) (node (lf 18144022437905) (lf 4228243487) (lf 66527500754985) (lf 3408215)))) (node (node (node (node (lf 4764917767) (lf 3391851) (lf 4764917767) (lf 4764917767)) (lf 106113677893777) (lf 1630279) (lf 13355992207901063725098)) (node (node (lf 96216999387271) (lf 117657945423896) (lf 96216999387271) (lf 96216999387271)) (lf 4094009387) (lf 15906480269) (lf 1099011914909499570)) (node (node (lf 954862087250813074) (lf 133054732320846) (lf 954862087250813074) (lf 954862087250813074)) (lf 8855301943827497320616) (lf 16443449557) (lf 139104597410012)) (node (lf 1286173) (lf 103366643826858) (lf 16980353229) (lf 3408175))) (node (node (node (lf 110510650499207) (lf 3391859) (lf 110510650499207) (lf 110510650499207)) (lf 1324114368224616454) (lf 1035941177416278150) (lf 68727060930637)) (node (node (lf 7600842271574581174406) (lf 131951865233436) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 26941189349415) (lf 113813011087502) (lf 136905641074869)) (node (node (lf 118208171532435) (lf 136355146301546) (lf 118208171532435) (lf 118208171532435)) (lf 3825639475) (lf 14564384967) (lf 8658034753)) (node (lf 121508719730829) (lf 68723839311917) (lf 63229100089443) (lf 3350935))) (node (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (lf 15637749927) (lf 15638012041) (lf 1135039063399170220)) (node (node (lf 114910844559497) (lf 131953073193006) (lf 114910844559497) (lf 114910844559497)) (lf 96218677297294) (lf 132505178595473) (lf 66528306077753)) (node (lf 84628054252200188107194376) (lf 66524816023605) (lf 119311441666201) (lf 3391755)) (node (lf 88521357615247) (lf 139101174472877) (lf 15638257863) (lf 3244363))) (node (node (node (lf 17043571204107) (lf 102264245534736) (lf 17043571204107) (lf 17043571204107)) (lf 10994520702001000833034) (lf 1679437) (lf 132506722107568)) (node (node (lf 10134659219) (lf 126456320278586) (lf 10134659219) (lf 10134659219)) (lf 97318524526737) (lf 16309199059) (lf 8389615723)) (node (lf 32437673615371) (lf 1116998273120764056) (lf 14094516378) (lf 3440927)) (node (lf 35736342732825) (lf 96718788228421268288176160) (lf 13282196226605859799080) (lf 3539287))))) (node (node (node (node (node (lf 141838208024582) (lf 3260771) (lf 141838208024582) (lf 141838208024582)) (lf 106113677910173) (lf 106115557105825) (lf 136905372803241)) (node (node (lf 43432789811215) (lf 128652524994576) (lf 43432789811215) (lf 43432789811215)) (lf 129205167038635) (lf 7315529805) (lf 13651140117478999998514)) (node (node (lf 12013723795) (lf 138550948364346) (lf 12013723795) (lf 12013723795)) (lf 106114751783057) (lf 1089988771796639890) (lf 2072701)) (node (lf 10537361555) (lf 33539064422427) (lf 1810645) (lf 3195173))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (lf 12953329809) (lf 56630687883271) (lf 129207851638955)) (node (node (lf 96217938911371) (lf 136349643374616) (lf 96217938911371) (lf 96217938911371)) (lf 11879686315) (lf 12322848423588720623630) (lf 68727329415221)) (node (node (lf 17044108140551) (lf 131955757547606) (lf 17044108140551) (lf 17044108140551)) (lf 63225475784723) (lf 9003002018649834406036) (lf 1056891)) (node (lf 51131384569877) (lf 1548349) (lf 6376054815) (lf 3162419))) (node (node (node (lf 900812294652559497) (lf 3252619) (lf 900812294652559497) (lf 900812294652559497)) (lf 126455515512999) (lf 5973352521) (lf 139104396091627)) (node (node (lf 82209907356971112272592904) (lf 102265185058846) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11142112670088899674126) (lf 44535523123217) (lf 1135041812513849524)) (node (node (lf 963857191877664902) (lf 136355683172466) (lf 963857191877664902) (lf 963857191877664902)) (lf 12685058227) (lf 972895731106496662) (lf 3227907)) (node (lf 8117414155484147122316) (lf 106115557187765) (lf 16242262243) (lf 3506497))) (node (node (node (lf 13624369291) (lf 3383707) (lf 13624369291) (lf 13624369291)) (lf 15637881001) (lf 1486230763086635018) (lf 13577380161132188991536)) (node (node (lf 7674638256168252850316) (lf 1572928) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446959) (lf 14027399313) (lf 13872528070709319761976)) (node (lf 7969714099905612644488) (lf 66524279021593) (lf 16711884953) (lf 3211543)) (node (lf 87971601793166) (lf 9298010295745849426076) (lf 127008828350631) (lf 3440975)))) (node (node (node (node (lf 9799024774) (lf 3457383) (lf 9799024774) (lf 9799024774)) (lf 10805829785) (lf 106115489988768) (lf 1117020816129196200)) (node (node (lf 25840603750407) (lf 138548129792016) (lf 25840603750407) (lf 25840603750407)) (lf 129205167022219) (lf 14832738507) (lf 16443662515)) (node (node (lf 14161436819) (lf 128655746220096) (lf 14161436819) (lf 14161436819)) (lf 132504104607917) (lf 7852433491) (lf 114852675792889672658419772)) (node (lf 10671579283) (lf 94905178124558541550600218) (lf 16980353237) (lf 3326245))) (node (node (node (lf 13355901063) (lf 3408241) (lf 13355901063) (lf 13355901063)) (lf 1482921) (lf 113812943986823) (lf 129207784521898)) (node (node (lf 113810124955783) (lf 1277980) (lf 113810124955783) (lf 113810124955783)) (lf 11879686285) (lf 114912858300559) (lf 13724936103172250435636)) (node (node (lf 47830836371463) (lf 128658296356966) (lf 47830836371463) (lf 47830836371463)) (lf 102816485367955) (lf 12617996333166656897094) (lf 1007679)) (node (lf 85837127663781805736280084) (lf 68723839311931) (lf 14832771233) (lf 3211577))) (node (node (node (lf 2885804043) (lf 3449251) (lf 2885804043) (lf 2885804043)) (lf 3825541159) (lf 14564270279) (lf 139104127639725)) (node (node (lf 88520417992845) (lf 128653464518686) (lf 88520417992845) (lf 88520417992845)) (lf 97318524510351) (lf 14027448525) (lf 2040023)) (node (lf 31338296188951) (lf 12416622741) (lf 66526426865689) (lf 3326211)) (node (lf 86440483642843358226989070) (lf 139100906021045) (lf 56631493189671) (lf 3227973))) (node (node (node (lf 42333143965709) (lf 3506559) (lf 42333143965709) (lf 42333143965709)) (lf 25841543503883) (lf 15772262603) (lf 132507057856721)) (node (node (lf 1812111379) (lf 1917034) (lf 1812111379) (lf 1812111379)) (lf 62125695672337) (lf 1728595) (lf 16712016057)) (node (lf 7969822190145161560200) (lf 106115288703129) (lf 14832722075) (lf 3522841)) (node (lf 18144022470681) (lf 4362592287) (lf 66528037642343) (lf 3277139)))) (node (node (node (node (lf 2617368583) (lf 3309929) (lf 2617368583) (lf 2617368583)) (lf 88521223381137) (lf 1745097) (lf 59930564976683)) (node (node (lf 96216999387275) (lf 102264782405656) (lf 96216999387275) (lf 96216999387275)) (lf 1053944578930204810) (lf 15906513101) (lf 16309313715)) (node (node (lf 46731190542357) (lf 126457662455886) (lf 46731190542357) (lf 46731190542357)) (lf 132503030800529) (lf 16443416787) (lf 139104664527037)) (node (lf 12550627475) (lf 103916399583387) (lf 16980353181) (lf 3244331))) (node (node (node (lf 22541666230281) (lf 3506545) (lf 22541666230281) (lf 22541666230281)) (lf 56628003282983) (lf 127007486173319) (lf 62129722712109)) (node (node (lf 7600770206283894702214) (lf 117658213859356) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 15906218125) (lf 936862535504150670) (lf 134706483601589)) (node (node (lf 87421443301511) (lf 138553901154406) (lf 87421443301511) (lf 87421443301511)) (lf 133053390684339) (lf 119311441748167) (lf 8658067569)) (node (lf 121506840682637) (lf 68723570860061) (lf 14765654176) (lf 3473723))) (node (node (node (lf 5033517067) (lf 3219847) (lf 5033517067) (lf 5033517067)) (lf 11879653543) (lf 14027399305) (lf 1135039063399416012)) (node (node (lf 114909770817679) (lf 1425454) (lf 114909770817679) (lf 114909770817679)) (lf 96768768688294) (lf 114912858284177) (lf 136355684073686)) (node (lf 84628054144109948558278664) (lf 9002857885867424759956) (lf 14564384969) (lf 3514795)) (node (lf 86441664369572614550765582) (lf 106115557138589) (lf 1612345298024710182) (lf 3342663))) (node (node (node (lf 918828891648401546) (lf 86871082516496) (lf 918828891648401546) (lf 918828891648401546)) (lf 58827831894059) (lf 129206509461643) (lf 132506990739664)) (node (node (lf 3422773267) (lf 2064508) (lf 3422773267) (lf 3422773267)) (lf 62126769446929) (lf 63227757748243) (lf 136905641107641)) (node (lf 32437673631771) (lf 136902151184537) (lf 14765670554) (lf 3522845)) (node (lf 35736342749209) (lf 1581121) (lf 66528037642313) (lf 3424599)))) (node (node (node (node (lf 4765048839) (lf 3441003) (lf 4765048839) (lf 4765048839)) (lf 10805813393) (lf 47834058006599) (lf 13355992207350703931434)) (node (node (lf 113809185431687) (lf 126454038577176) (lf 113809185431687) (lf 113809185431687)) (lf 7315234859) (lf 1695823) (lf 2007157)) (node (node (lf 954862087519248530) (lf 136353267253326) (lf 954862087519248530) (lf 954862087519248530)) (lf 8855234388183685070992) (lf 14564368533) (lf 139104597409980)) (node (lf 33537051025429) (lf 103366643826842) (lf 14832738461) (lf 3457327))) (node (node (node (lf 110511187370119) (lf 3424627) (lf 110511187370119) (lf 110511187370119)) (lf 96218610196615) (lf 1035945575462789254) (lf 68727060930605)) (node (node (lf 9346855575561) (lf 133051376877596) (lf 9346855575561) (lf 9346855575561)) (lf 26941189349391) (lf 1712209) (lf 139104664330421)) (node (node (lf 118208171532423) (lf 138554169589866) (lf 118208171532423) (lf 118208171532423)) (lf 4094074931) (lf 14564384919) (lf 8657969217)) (node (lf 6936696433977169445004) (lf 68723839311901) (lf 194620672491619) (lf 3375425))) (node (node (node (lf 10403045515) (lf 3441021) (lf 10403045515) (lf 10403045515)) (lf 12416589993) (lf 8560262142083443769480) (lf 1974385)) (node (node (lf 114910844690577) (lf 133052584837166) (lf 114910844690577) (lf 114910844690577)) (lf 1450033) (lf 16174948557) (lf 66527500640313)) (node (lf 119307280507029) (lf 66524279119897) (lf 16711885013) (lf 3375377)) (node (lf 88521357582479) (lf 139101174472861) (lf 15638257831) (lf 3342667))) (node (node (node (lf 43431850270731) (lf 105562780467216) (lf 43431850270731) (lf 43431850270731)) (lf 10994736874783114616842) (lf 5436448843) (lf 1085497268139327664)) (node (node (lf 10403094675) (lf 128655343566906) (lf 10403094675) (lf 10403094675)) (lf 132503030849709) (lf 14295916691) (lf 8389615675)) (node (lf 10404224881745549475850) (lf 1116994424494424216) (lf 1810525) (lf 3473695)) (node (lf 35736342732817) (lf 96718788228421268019740704) (lf 136905372803303) (lf 3244381))))) (node (node (node (node (node (lf 1138823) (lf 3342691) (lf 1138823) (lf 1138823)) (lf 10805829789) (lf 106115288670369) (lf 132506789159081)) (node (node (lf 43433863553039) (lf 131951059927056) (lf 43433863553039) (lf 43433863553039)) (lf 102816082649227) (lf 7315628109) (lf 13651140116928103333938)) (node (node (lf 14161207443) (lf 113262583201856) (lf 14161207443) (lf 14161207443)) (lf 132504104607919) (lf 1744981) (lf 68727329235005)) (node (lf 10537361547) (lf 67624059232283) (lf 1810637) (lf 3227941))) (node (node (node (lf 11208351879) (lf 3342701) (lf 11208351879) (lf 11208351879)) (lf 7084274890716363292816) (lf 12027664488512367419398) (lf 129758144512202)) (node (node (lf 113810124955787) (lf 138548666662936) (lf 113810124955787) (lf 113810124955787)) (lf 12684992683) (lf 12322848423588720590862) (lf 68727597867093)) (node (node (lf 47830836387863) (lf 133055269191766) (lf 47830836387863) (lf 47830836387863)) (lf 63225878437907) (lf 1761367) (lf 1056863)) (node (lf 51131384569869) (lf 35738222026805) (lf 6375989279) (lf 3277107))) (node (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (lf 126455112851590) (lf 7047094345) (lf 132507057873101)) (node (node (lf 82209907429036952849072140) (lf 105563719991326) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11142112670088899641358) (lf 62127843434513) (lf 1135043461982617780)) (node (node (lf 963857191810515078) (lf 138554706460786) (lf 963857191810515078) (lf 963857191810515078)) (lf 12148170901) (lf 1777753) (lf 3260675)) (node (lf 8117414157133615890572) (lf 106115557187757) (lf 1892455) (lf 3522881))) (node (node (node (lf 13624500363) (lf 3408255) (lf 13624500363) (lf 13624500363)) (lf 15637749897) (lf 1486246156249423882) (lf 13577312604388730732592)) (node (node (lf 7674638256168252850312) (lf 1687630) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695688721) (lf 132505178546321) (lf 16712114393)) (node (lf 7969822190145161576596) (lf 11511056563710483300376) (lf 9150562459341049888920) (lf 3408153)) (node (lf 87971601760398) (lf 9298023808193998979228) (lf 15503777959) (lf 3457359)))) (node (node (node (node (lf 1105927) (lf 3178857) (lf 1105927) (lf 1105927)) (lf 106113677910161) (lf 106115221553312) (lf 1117024664621220008)) (node (node (lf 43432789794823) (lf 85772107743256) (lf 43432789794823) (lf 43432789794823)) (lf 837765199746654346) (lf 15906480331) (lf 134706483716307)) (node (node (lf 7748434236364146507923) (lf 131954281152576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833297) (lf 7852466261) (lf 114852675792889672658288700)) (node (lf 102815008776331) (lf 94905178124557991190806554) (lf 14832803997) (lf 3162407))) (node (node (node (lf 13356032135) (lf 3441009) (lf 13356032135) (lf 13356032135)) (lf 1482925) (lf 118210990497927) (lf 1941613)) (node (node (lf 113811198697607) (lf 102265050841116) (lf 113811198697607) (lf 113811198697607)) (lf 15906250925) (lf 114912858267791) (lf 139104933028083)) (node (node (lf 10256777027746147745798) (lf 131956831289446) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 133603213615283) (lf 12617996333166656897046) (lf 778303)) (node (lf 85837127663781805736280076) (lf 33539064504349) (lf 14564335777) (lf 3309881))) (node (node (node (lf 5033287691) (lf 3473785) (lf 5033287691) (lf 5033287691)) (lf 3825606697) (lf 15638012103) (lf 139104396091597)) (node (node (lf 114908697059469) (lf 131951999451166) (lf 114908697059469) (lf 114908697059469)) (lf 97318524477583) (lf 132505178595533) (lf 1990887)) (node (lf 31337759301641) (lf 16443187381) (lf 66526426767385) (lf 3350935)) (node (lf 86441664234464075638292494) (lf 103916399599773) (lf 1612345848116297798) (lf 3260741))) (node (node (node (lf 95118293082253) (lf 3539327) (lf 95118293082253) (lf 95118293082253)) (lf 58827026571307) (lf 13758980235) (lf 132507057856689)) (node (node (lf 1812127763) (lf 1966192) (lf 1812127763) (lf 1812127763)) (lf 35737416572945) (lf 63227757764691) (lf 16711884985)) (node (lf 1269787) (lf 136902151184565) (lf 14161633435) (lf 3244315)) (node (lf 18144022470673) (lf 4228341807) (lf 62129454243881) (lf 3342675)))) (node (node (node (node (lf 4764852231) (lf 3342697) (lf 4764852231) (lf 4764852231)) (lf 106113677893785) (lf 1745101) (lf 13355992207901063921738)) (node (node (lf 113809185431691) (lf 105563317338136) (lf 113809185431691) (lf 113809185431691)) (lf 1417261) (lf 14027432077) (lf 16309182643)) (node (node (lf 117108525703317) (lf 128656685744206) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607889) (lf 14295916693) (lf 139104664395965)) (node (lf 12550627467) (lf 102816351084699) (lf 16980353237) (lf 3309867))) (node (node (node (lf 40133852274697) (lf 3539313) (lf 40133852274697) (lf 40133852274697)) (lf 56628003266567) (lf 1035945575865450695) (lf 68726792478797)) (node (node (lf 7600842263877932630150) (lf 126454307012636) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 8707709976289488486540) (lf 114363102478478) (lf 139104933028053)) (node (node (lf 118208171548823) (lf 131957099724906) (lf 118208171548823) (lf 118208171548823)) (lf 133052988022930) (lf 14564384979) (lf 8658067521)) (node (lf 121508719763613) (lf 68723839311925) (lf 14497218720) (lf 3522875))) (node (node (node (lf 80396297311661228071944203) (lf 3375485) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 12416524455) (lf 15638143177) (lf 1080994218401956012)) (node (node (lf 114910844559503) (lf 105564793733166) (lf 114910844559503) (lf 114910844559503)) (lf 96768768688270) (lf 16174948559) (lf 2039929)) (node (lf 84628054252200188107210772) (lf 1515577) (lf 16711885015) (lf 3547567)) (node (lf 86441664369572064459407374) (lf 139101174472885) (lf 15638257891) (lf 3490121))) (node (node (node (lf 918828892453707914) (lf 95667175669776) (lf 918828892453707914) (lf 918828892453707914)) (lf 58827026554891) (lf 15772246155) (lf 132506990739632)) (node (node (lf 5570256915) (lf 105565599039546) (lf 5570256915) (lf 5570256915)) (lf 91882494582086001678942224) (lf 1522279351851835410) (lf 1121530463204868280)) (node (lf 32437539397643) (lf 136901614182553) (lf 14765605018) (lf 3359007)) (node (lf 35736342749201) (lf 35738222010417) (lf 66528037642281) (lf 3473751)))) (node (node (node (node (lf 9597689991) (lf 3457387) (lf 9597689991) (lf 9597689991)) (lf 12953329821) (lf 56630687948871) (lf 130307900334283)) (node (node (lf 96217938927759) (lf 128653061865496) (lf 96217938927759) (lf 96217938927759)) (lf 4094042157) (lf 44535523139655) (lf 68727597867123)) (node (node (lf 1237015) (lf 138552290541646) (lf 1237015) (lf 1237015)) (lf 8855301943827363070096) (lf 16443482325) (lf 139104597278908)) (node (lf 51129237069845) (lf 103366643761306) (lf 16980353181) (lf 3506479))) (node (node (node (lf 110512261177481) (lf 3473779) (lf 110512261177481) (lf 110512261177481)) (lf 127005338443943) (lf 1646665) (lf 13429734148749316948012)) (node (node (lf 26939175854093) (lf 136349911810076) (lf 26939175854093) (lf 26939175854093)) (lf 26941189316623) (lf 62127843434573) (lf 1135043461982863572)) (node (node (lf 711652314142883974) (lf 133057014022256) (lf 711652314142883974) (lf 711652314142883974)) (lf 4094107701) (lf 14430134471) (lf 3162371)) (node (lf 8117288054694580748428) (lf 68723570810909) (lf 133606435250403) (lf 3408193))) (node (node (node (lf 11476787339) (lf 3473789) (lf 11476787339) (lf 11476787339)) (lf 11879653513) (lf 1663051) (lf 62129722695761)) (node (node (lf 6493974569610265067656) (lf 136351119769646) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622125) (lf 14027432081) (lf 13872528070710125199448)) (node (lf 119307817394327) (lf 35737953443865) (lf 14564368537) (lf 3457297)) (node (lf 87421577519247) (lf 139100905971869) (lf 128108608413863) (lf 3375437))) (node (node (node (lf 17043571204103) (lf 113259361976336) (lf 17043571204103) (lf 17043571204103)) (lf 10994736881380184383498) (lf 6241755211) (lf 1990771)) (node (node (lf 12013707411) (lf 131953878499386) (lf 12013707411) (lf 12013707411)) (lf 106114751783081) (lf 16309215443) (lf 8255332459)) (node (lf 87421711769739) (lf 1116998273120665752) (lf 68725718556701) (lf 3490079)) (node (lf 35736342700049) (lf 96718788228420168508112928) (lf 132506789404873) (lf 3318163))))) (node (node (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (lf 88521357598865) (lf 106115490054320) (lf 1117024664621465768)) (node (node (lf 25840603750411) (lf 133050571571216) (lf 25840603750411) (lf 25840603750411)) (lf 129205167055019) (lf 100344827939109294114947084) (lf 16443662563)) (node (node (lf 12013756563) (lf 117660629778496) (lf 12013756563) (lf 12013756563)) (lf 132503030849681) (lf 5973385299) (lf 68726792364093)) (node (lf 12550643867) (lf 94905178124558541550665770) (lf 2072797) (lf 3260709))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (lf 160532187676712) (lf 118211393167559) (lf 129758144512170)) (node (node (lf 113811198697611) (lf 86871887822876) (lf 113811198697611) (lf 113811198697611)) (lf 15906218155) (lf 12322848423038629232654) (lf 68727597867061)) (node (node (lf 47830433718279) (lf 136353804124246) (lf 47830433718279) (lf 47830433718279)) (lf 1378133375302656018) (lf 48934106488855) (lf 1056831)) (node (lf 85835946946058649289785356) (lf 35738222026797) (lf 14832836817) (lf 3309875))) (node (node (node (lf 1812045835) (lf 3408249) (lf 1812045835) (lf 1812045835)) (lf 1384489) (lf 99135754527527676485877768) (lf 132507057873069)) (node (node (lf 82209907429036952849072136) (lf 113260301500446) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11142112669538808283150) (lf 62127843418129) (lf 2040051)) (node (node (lf 1253401) (lf 138555109113976) (lf 1253401) (lf 1253401)) (lf 16443154611) (lf 66526426882121) (lf 3285391)) (node (lf 1302559) (lf 106115557187741) (lf 57731273482311) (lf 3547567))) (node (node (node (lf 15944059559947) (lf 3441023) (lf 15944059559947) (lf 15944059559947)) (lf 8560118009301034123400) (lf 13893214411) (lf 13577380161132188794928)) (node (node (lf 7674638256168252833928) (lf 1753174) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605713) (lf 16174948497) (lf 16712114361)) (node (lf 7969822186296669536392) (lf 11511308769138242388008) (lf 14832787659) (lf 3424537)) (node (lf 87421510402190) (lf 4362592315) (lf 1044962122311188646) (lf 3490127)))) (node (node (node (node (lf 1006706695) (lf 3211625) (lf 1006706695) (lf 1006706695)) (lf 10805829777) (lf 178126521466952) (lf 1925227)) (node (node (lf 43433863667727) (lf 86871619387416) (lf 43433863667727) (lf 43433863667727)) (lf 1053944579064430763) (lf 13758980237) (lf 134706483585203)) (node (node (lf 15944596496403) (lf 136352327729216) (lf 15944596496403) (lf 15944596496403)) (lf 106114751733905) (lf 14564368595) (lf 114852675792889672121417788)) (node (lf 10671579275) (lf 103916399648939) (lf 16980353229) (lf 3211559))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12081004712) (lf 127008023109831) (lf 68727060930667)) (node (node (lf 113811198828687) (lf 105563585773596) (lf 113811198828687) (lf 113811198828687)) (lf 12684992653) (lf 113813078204559) (lf 139104664576213)) (node (node (lf 87421443301523) (lf 133056342933606) (lf 87421443301523) (lf 87421443301523)) (lf 133603213598867) (lf 12617996333166656798742) (lf 1720445434587758654)) (node (lf 103914654638235) (lf 33539064438813) (lf 14765719760) (lf 3359035))) (node (node (node (lf 2885902347) (lf 3539321) (lf 2885902347) (lf 2885902347)) (lf 7046832169) (lf 14564335817) (lf 139104396091565)) (node (node (lf 114908697059465) (lf 136350046027806) (lf 114908697059465) (lf 114908697059465)) (lf 96218744414351) (lf 14027448521) (lf 1990871)) (node (lf 48929945346057) (lf 12685058197) (lf 14564384981) (lf 3449251)) (node (lf 86441664369572614550798358) (lf 139100906021037) (lf 1612345848116297766) (lf 3293509))) (node (node (node (lf 112711552966797) (lf 83572547584016) (lf 112711552966797) (lf 112711552966797)) (lf 58827831877675) (lf 15772278987) (lf 132507057660081)) (node (node (lf 3422740499) (lf 1982578) (lf 3422740499) (lf 3422740499)) (lf 62126769446953) (lf 47834460741651) (lf 136905641238745)) (node (lf 17044376608787) (lf 106115288604825) (lf 14765670602) (lf 3375389)) (node (lf 35736342749213) (lf 4228341791) (lf 66527500755017) (lf 3359063)))) (node (node (node (node (lf 2617434119) (lf 3359083) (lf 2617434119) (lf 2617434119)) (lf 10805813401) (lf 14228750536) (lf 13355992207901063921706)) (node (node (lf 87420906365063) (lf 113259898847256) (lf 87420906365063) (lf 87420906365063)) (lf 3288703019) (lf 15906611405) (lf 133605898215603)) (node (node (lf 954848893111279762) (lf 131955220676686) (lf 954848893111279762) (lf 954848893111279762)) (lf 7084346957107568115856) (lf 14832836821) (lf 139104127525053)) (node (lf 6862900449933387776138) (lf 846779546229620890) (lf 14832803997) (lf 3359023))) (node (node (node (lf 92918464454791) (lf 3359091) (lf 92918464454791) (lf 92918464454791)) (lf 1324083581899038726) (lf 963883583378350214) (lf 68726792478765)) (node (node (lf 7600842271574581174410) (lf 128653330300956) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 1433647) (lf 114363102445710) (lf 139104933028021)) (node (node (lf 118207768879239) (lf 133056611369066) (lf 118207768879239) (lf 118207768879239)) (lf 1482805) (lf 119311441748119) (lf 8658034801)) (node (lf 121508719730837) (lf 35738221912093) (lf 1859683) (lf 3244349))) (node (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (lf 11342766217) (lf 14564270217) (lf 1135037413930401964)) (node (node (lf 114910844559501) (lf 126455514972206) (lf 114910844559501) (lf 114910844559501)) (lf 96768768655502) (lf 14027448465) (lf 66528306077785)) (node (lf 84628054252200188107210760) (lf 35737953542169) (lf 14564384921) (lf 3383707)) (node (lf 88521357615255) (lf 106115557073053) (lf 128108608643239) (lf 3162443))) (node (node (node (lf 1171471) (lf 1179664) (lf 1171471) (lf 1171471)) (lf 58827831861259) (lf 1053955576194228362) (lf 132506990543024)) (node (node (lf 5570453523) (lf 113262180548666) (lf 5570453523) (lf 5570453523)) (lf 106114751783085) (lf 14430150867) (lf 8389615731)) (node (lf 32437673615379) (lf 1116998273120764072) (lf 120960373571738) (lf 3408159)) (node (lf 18143888220177) (lf 96718788228421268288241696) (lf 13282160193960348811304) (lf 3490135)))) (node (node (node (node (lf 10134560903) (lf 3539307) (lf 10134560903) (lf 10134560903)) (lf 10805780625) (lf 47834057990151) (lf 130307900334251)) (node (node (lf 113810124972175) (lf 131951596797976) (lf 113810124972175) (lf 113810124972175)) (lf 7315267629) (lf 12322848423588720623686) (lf 66528306159701)) (node (node (lf 17044108140563) (lf 126458199326806) (lf 17044108140563) (lf 17044108140563)) (lf 1466419) (lf 14832803989) (lf 139104060407996)) (node (lf 33537051025421) (lf 846779546229620890) (lf 139103053717661) (lf 3522863))) (node (node (node (lf 900812294115631238) (lf 3539315) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005338427527) (lf 5973286983) (lf 13429788191944845393964)) (node (node (lf 44531361898509) (lf 138548935098396) (lf 44531361898509) (lf 44531361898509)) (lf 25841409253391) (lf 44535523155985) (lf 1135043461982863540)) (node (node (lf 963857191877664914) (lf 136355548954736) (lf 963857191877664914) (lf 963857191877664914)) (lf 7852236853) (lf 14430134423) (lf 3187075)) (node (lf 8117414157133615939732) (lf 68723570745373) (lf 15705358563) (lf 3440961))) (node (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (lf 15637815465) (lf 58829174317131) (lf 62129722695729)) (node (node (lf 7674566190327676371080) (lf 138550143057966) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416622121) (lf 132505178579089) (lf 13872528070710125199416)) (node (lf 119309428007061) (lf 66524816023593) (lf 16711885001) (lf 3490065)) (node (lf 720663361889681550) (lf 7084401006900703232156) (lf 15504007367) (lf 3359055))) (node (node (node (lf 43431850270727) (lf 117657408552976) (lf 43431850270727) (lf 43431850270727)) (lf 102816082665643) (lf 7315497035) (lf 13651140117479000129618)) (node (node (lf 14161191059) (lf 133053390143546) (lf 14161191059) (lf 14161191059)) (lf 97318524493969) (lf 14430134419) (lf 8255332411)) (node (lf 102815008792731) (lf 1531963) (lf 68725718491165) (lf 3522847)) (node (lf 88521357631641) (lf 106115557171377) (lf 132506789404841) (lf 3514795))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235617282f311a9 0x235443a82e310f5 0x2526227841691ab 0x252e25c84490969) (w 0xb0a09bc1370015 0x218c403494d8102 0x1dd64318774929f 0x218c3dd49518f76)) (q (w 0x25564a883f892a7 0x1f0a3e2c7550f89 0x1f0e3be83fb0ea6 0x1efc4abc84b1091) (w 0x2124425882c92b3 0x257617983fa92b7 0x1e5a2acc559082d 0xfa4469495f90c6))) (q (q (w 0x258e3ba884492c3 0x2a4b2c5eb0db9 0x25a608189678046 0x1d5e3ab88610e5d) (w 0x25ae3a788490dc1 0x1eba4b6c86310c1 0x1d4440547af90c6 0x21124b7c5d31017)) (q (w 0x2594397896d92da 0x1e5e4a9879692e3 0x15ba4b3c05d12cd 0x12244a4497388de) (w 0x20a24bbc4b712eb 0x25ee430897990c6 0x1dfa4bec4110c19 0x210c411497f8eaa)))) (q (q (q (w 0x2606113863f0f0a 0xb623afc7ff0ebd 0x257c4144983850e 0x261e17183fa930b) (w 0x21b2435c86b0e5d 0x1dfe3bf872f0eaa 0x26263cd88310ef5 0x7924c5c3a91171)) (q (w 0xf9c470498d8266 0x25de4bb84b8931f 0x2a4c8c2730585 0x83c0f24993865e) (w 0x1e8e42887a2932b 0x265e11383290f02 0x266622685dd0c15 0x201a4cdc34d0d89))) (q (q (w 0x256c331480792f2 0x1cc431785eb0dc6 0x10e42668416933b 0x17c314499f8892) (w 0x26240e849a185aa 0x26961a083309347 0x269e15282a70e35 0x7924d4c7af0f75)) (q (w 0x1e1c11349ab8422 0x161c48847878e8e 0x26be3218672935b 0x16c42d9850f12e9) (w 0x1f2a4d8c5750ae6 0x160420787fb1086 0x1fee32186248b03 0xfac1fc895103a5))))) (q (q (q (q (w 0x1d1c3e6840e9367 0x1f361b5822e8e8f 0x16d24dac36f05ee 0xc1420649b78ac2) (w 0x26ee142800a9373 0x239a4dec4d50b69 0x2a4dfc1e1026a 0x2bc47249c18146)) (q (w 0x270446949c391a6 0x27161f383f89383 0x16d23f2c8310fc9 0x1ffc3f349c789c2) (w 0x8ba3cec79d0fcf 0x21643de49c987aa 0x27361fc89cb90ae 0x1ddc4e7c8590f61))) (q (q (w 0x103415483e293a3 0x1d343e849d38812 0x105a4eac78b081e 0x16642ca89d7899e) (w 0x12c24ecc5b10b6a 0x16144eb49db885e 0x219e433872e93bb 0x105c2cc84cb0b65)) (q (w 0x277e4ec85610aba 0x27862cc8595082d 0x1c7c4f1c2ad0815 0xdbc3e649e587b2) (w 0x163c23385748f9b 0x15462a8855893cf 0x26c22acc5010015 0x1d443cd49e98b0e)))) (q (q (q (w 0x27ae3e082c50f37 0x105a4f6c0a50015 0x8844ef49ef8996 0x15842ae89ee93e3) (w 0x2a4f9c5b10b66 0x27de0c589f5831e 0x15ba4fcc9590dc1 0x27ee2c385b312ea)) (q (w 0x1de43f9c84b0fe5 0x1fba4ffc52f13fb 0x14bc4228a0190c6 0x1d543cf4a038dc2) (w 0xf6417b840a8f3f 0x281e42c8856940b 0x8ba3a9c7530ef9 0x28261e1877d85fa))) (q (q (w 0x28244694a0b878a 0x103420482a911c2 0x63405281e29413 0x23944ef88f2941b) (w 0x28461e287cc941f 0x2382509c2f7045d 0x1bdc3864a159422 0x28663e4840e942f)) (q (w 0x1d36113874d0f15 0x15d23c5c7ef0a5d 0x4142b947ef88e2 0x287605181e29437) (w 0x62450fc12f03c1 0x284a511c00b1443 0x1e0c1134a1385fa 0x28961e4839a8f07)))))) (q (q (q (q (q (w 0x289e1cd80610731 0x28a60c681890015 0x79a511ca2311c1 0xa1c1694a2b8322) (w 0x238c1f489c2945b 0x28c61438628945f 0x101a519c0af03cd 0x62c0f04a35860a)) (q (w 0x28e643187de946f 0x16ba51dc4e113c1 0x18044f0841709b6 0x28ec4764a3d8d6a) (w 0x1cec4874a3b91e6 0x1f943bd4a3f8e6e 0x102a521c4a51483 0x291e1ec8a458616))) (q (q (w 0xd3c28f81b70235 0x12c42458416836f 0x27fc0e94a498b66 0x293607c81b69497) (w 0x22fa527c4710add 0x2182528c3ab0752 0x218639783f912a6 0x22d24a9c6f70776)) (q (w 0x237a529c8f90752 0x74a454c8a90776 0x46a3e1c3eb0f86 0x3ee07d851f0362) (w 0xb520d8c3450235 0x74a1a2c0a7050a 0x29561f882c51312 0x19e24cfc99f0cf1)))) (q (q (q (w 0x11443054a5784b2 0xb5a52cc6770cea 0x5cc45a4a5b85fa 0x74a52ec8f91192) (w 0x115433c4a5f8efe 0x1d444174a61889e 0x18c31485c294c7 0xa94158862894cb)) (q (w 0x29a6249865894cf 0x102a535c02b0015 0x1b9c1bc837b04b6 0x218c40b4a6d869a) (w 0x27d2538c84514df 0x12da539c133025e 0x9cc1c54a758866 0x8ac1bc4a778766))) (q (q (w 0x8b41bd437986fa 0xb841fd437d8452 0xb844f583fa94f3 0x15e24f5c72d0e4a) (w 0x29f622e8a7b89d6 0xcd253fc4a90ce5 0x2a061cc839d020e 0x20ea541c9850cc5)) (q (w 0x25e440b483b9096 0x19d42488656902f 0x218c41b4a858cf2 0x19d42498656906f) (w 0x2a261318a878cf2 0x124c545c60b0cf1 0x2a3652c86570822 0xdda0ffc1ff03c1))))) (q (q (q (q (w 0x11da1bbc229045a 0x2a3e2b985790916 0x96c18b4a91815e 0x2a5612a82429527) (w 0x2a54bc18b0015 0x272c1fb4a998156 0x185453788549397 0x2a7627b84169537)) (q (w 0x2c54fc4310971 0x27b605589ec9543 0x1b8a551c34907c5 0x1d3c42d4aa5908a) (w 0x2a3a7c8490e1a 0x1b3c49748498272 0x104432b4aa78da2 0xe6a554c60b14b2))) (q (q (w 0x211a555c3410692 0x4ec5144aad940e 0x239a557c1e503c6 0xa8c1174ab18d96) (w 0x2ad64d483889567 0xe8455bc2a50521 0x17455b4ab98736 0x2aee428873c956f)) (q (w 0x2af611380030f02 0x1b8255fc26d04ea 0x216441c469f8d3e 0x2b0627f8a8e9073) (w 0x1b4a561c273058d 0x1b444934ac58cfa 0x1b2c48f4ac79262 0x2492563cac70d92)))) (q (q (q (w 0x249a492c6c70d96 0x249649289430d9e 0x239c564c6cf11dd 0xb0c3cb83f89597) (w 0x1c9417083ab159b 0x1cf40014acf8e5a 0x112421d473d8e7e 0x1400481408e7f)) (q (w 0x25ae4b5885a95a3 0x79a569ca071055 0x17941224ad595a2 0xac25b4ad7805a) (w 0x62c50d81e695b3 0x2b6e0c78ad49437 0x12d256ec69d0d05 0xa4a39fc4b90e7e))) (q (q (w 0x21643cc4adf8546 0xb5a3d8c7b10f33 0xe2a570c2d915be 0xeac1fb8ae39352) (w 0x2b9639687290e4a 0x8ac18883e3080d 0x9cc46e4ae78452 0x6442b94ae99202)) (q (w 0x2bb6032857895d7 0x1964577c4d1082d 0x14f427b84970962 0x2a578c5790aea) (w 0x1d543da4af38202 0x1ed605581e48eab 0x2bd603080630c55 0x2bc257bc46f0971))))))) (q (q (q (q (q (q (w 0x11bc3158625054e 0x2bc636886cf0b82 0x2be602e805f0c55 0x189a57dc5eb0dc5) (w 0x25e43ef4afd8c86 0x1d463a887c08fbf 0xb524bcc02d05ad 0x1d444174aff850e)) (q (w 0x20be1d1871c8ea3 0x190c38c4b018d36 0x2c1655888f09607 0x78a583c0a90015) (w 0x1702584c06100ba 0x15ba585c6c90d8e 0x14fc0f34b0d93c2 0x2a0c1614b0f8ad2))) (q (q (w 0x64c27f85789507 0x2c4e28c86c09623 0x15462a881310a85 0x15ca58ac5e908b5) (w 0x27845274b178326 0x11c425c853d084e 0x2076418881c9633 0xd4438c47b38f66)) (q (w 0xab416a4b1b8e3e 0xaa416a4b1d854e 0x2c7438f8b1f854a 0x2c8612982d4963b) (w 0xb6412980290489 0xd1c3604b2385aa 0x2c9e03082d8964b 0xd443604b2995c2)))) (q (q (q (w 0xe2a595c71f0e32 0x1ece13986190f66 0x2062596c62d0e31 0x14fc2bc4b2f90b2) (w 0x1a2438c4b3183ce 0x2cd61a183309667 0x12da59bc5130a05 0xd1c19a4b3989a2)) (q (w 0x2cf633786549677 0x4cc59fc12f0015 0x2b1c2dc89249683 0xe8c316871e924b) (w 0x2d163aa83869687 0xb0a5a3c5fd0ce5 0x1e6440c4985930a 0x20660c883a08f33))) (q (q (w 0x1f5a5a4c51d0e3d 0x8440f047d790a2 0x2d3634e891c9697 0x16d44eec58313b9) (w 0x13542d74b4f8b62 0x2d4e237857896a3 0x39a4c6c0ab1319 0x1c944ae4b5588ae)) (q (w 0xf2438e495d8e5a 0x2364170888496af 0x2d6e2a486e296b3 0x2d7615b82e316b1) (w 0x2bea5acc8d516b1 0x18bc3874b5f8e4a 0x2ac01481e696c3 0x2d961a6872096c7))))) (q (q (q (q (w 0x199a5b3c4fd0af1 0x212c4044b698c5e 0x2dae21784b89013 0x22ba5b6c585082d) (w 0x145c20b4b6f8766 0x2dce05784b496e3 0xc725bac4270961 0x97c3054b77845a)) (q (w 0x105a5bcc6730cee 0x154c20b4b7b8a32 0xf7a5bfc54f16fb 0x8142d94b818552) (w 0x2e1626a86769707 0x105a5c3c55f082d 0x2dfc2a14b898896 0x2e362f386d29717))) (q (q (w 0xe745c7c3430669 0x2e2a5c9c3a11723 0x16ca5cac48b0ace 0x2e2c2b9848903b2) (w 0x160c5b64b95972a 0xecc1cd88f4972f 0x15243704b998746 0x2e7623a85789737)) (q (w 0x1ca43928a9b0e1d 0x2e7e15886549537 0x2e8e38c8ba18e3a 0x27ba5d2c20b0281) (w 0xac44f14ba7899e 0x2bc25c49e394d2 0x2eae26a84b09753 0x2eb620683490815)))) (q (q (q (w 0x2ebe115822d0636 0x103c0018abb0f91 0x43c01a80310f93 0x7dc0aa81570226) (w 0xcc41a184088063 0xd443624abb934a 0x96c1174bb18e2a 0x102412d837a9767)) (q (w 0x138420b4bb58816 0x16d424885b0976f 0x104420a85651773 0x78c08089aa9777) (w 0x2efe2718416977b 0x2f0647285a111cd 0x89a5e1c3c50739 0x113c2d849d593aa))) (q (q (w 0x146438c4bc58b66 0x2f26287856e978f 0x21fe43f85a110f9 0x2f2e49185a1122d) (w 0x78a5e6c4510b69 0x105a5e7c091041e 0x11ac2ba403d807a 0x940054bd18b1e)) (q (w 0x2ad44e24bd380b6 0x28861058a20956b 0x1c725eac46f0961 0x20443b4bd78b0e) (w 0x14b25edc8d317b3 0x2f7639481cf13fa 0x2f7e2bc848b0ae5 0x2f860838391032d)))))) (q (q (q (q (q (w 0x2f8e2d18125039d 0x2f9611184dd0b65 0x25b6397896d0dc1 0xd8c0ab4be78d3a) (w 0x1b442e04be98066 0x27441c54beb8d9e 0x1c625f6c17317c6 0x18c23b4bef8562)) (q (w 0x8ba5f8c5730ade 0xeec1fb4bf38562 0x1a3c3604bf58e6a 0x27e41fb4bf7868e) (w 0x86c27449f98e72 0x105420985af0b62 0x2fee24b865697f3 0x19d25fec1910735))) (q (q (w 0x18bc30a4bff8622 0x17ec33c4c018df2 0x85610a84089807 0x30162b0855d082d) (w 0x1b8c16d85e90cf1 0x2e1a603c36107f6 0x136c5db4b878ab6 0x19cc1568bfa976f)) (q (w 0xd441cc4c098cf2 0x5cc0e74c0b868e 0x7b44464c0d87de 0x740204c0f90de) (w 0xb62071c0e701c6 0x16c25a4b219642 0x19243124c1180c6 0x30560c081e29827)))) (q (q (q (w 0x305e29689fd03a5 0x10224ffc9ff039d 0x21943974c1987b6 0x3076153828c9837) (w 0x8523c5c8630f15 0x21644324215878e 0x1c2442bc72f10ae 0x1f463e8840e90c7)) (q (w 0x1732432c8550e15 0x1fda403c661100e 0x2e940f347f78ffe 0x1d544364ba583c6) (w 0x3086397838d183f 0x308e25a80270961 0xc4433c82630819 0x309e26a8c22984b))) (q (q (w 0x1022614c20b03c1 0x308c21d4c2b8442 0x15542d74c2d8962 0x125c24985ae985f) (w 0x1cba619c4171863 0x17ac2e6497b92f6 0x1f2e3e5840e986b 0x30de3308ad30e11)) (q (w 0x30b261cc8a907ed 0x30ee20b8ba708d2 0x30f623585850add 0x2ee2207c7cf081d) (w 0x210435447cf8422 0x2ee60ca85788d53 0x307e1c48c1f0e5d 0x1abc61fc5950e31))))) (q (q (q (q (w 0x16cc28b85b49883 0x31162c189729887 0x1c62623c10303c1 0xa941464c4993c2) (w 0x3136081800a9897 0x742627c5fb0ce5 0x290c0e84c518106 0x3f40d84a438106)) (q (w 0x2d661f98b588363 0x25925d8c51d1761 0x29456d49658e6e 0x2e661dd8b9895b7) (w 0x2fe253bc6fb14ed 0xfbc5f64bf98b2e 0x290e2d28a4297db 0xa4a9c73512a5))) (q (q (w 0x1d2c00147498e92 0x1d063a080028e97 0xa3a1c7430005 0x1d6402a40038e8a) (w 0x1d163c0822680ab 0x89a3acc785044d 0x1f5422342278f12 0x121e3ee8486888f)) (q (w 0x1cba3c0c86d0e5d 0x21643b8472f90d2 0x15642c80548ee3 0x1d723b3c84b0ecd) (w 0x1ffc223475d9062 0x1d863e38760888f 0x1dca3b5c7c70ed5 0x214440047738f8e)))) (q (q (q (w 0x1e26428878c8f0b 0x1d023c6c8510f21 0x214c3c1474190a6 0x1d0e42187428f07) (w 0x1f2a3acc8430eb1 0x209c40147919086 0x1f2e41388108f8f 0x1d22001c8270005)) (q (w 0x1ff420747498ffa 0x1d2e3dc874a881f 0x2fda3dcc2591331 0x124c59e47d58a26) (w 0x1ff61f68a768fbb 0x2fb23ffc06114c9 0x8a4545480183d6 0x2de4401c657055a))) (q (q (w 0x209e1fa86de9023 0x2752418c3a907ed 0x17c44ea44438886 0x8c0a048438bde) (w 0x214603082909097 0x214e00481091571 0x199a42cc7570f75 0xc44117486992f6)) (q (w 0x119c616486d8616 0x29963268b789333 0x129c53bca4103a1 0x19e415686569517) (w 0x2e8461f4b3d8ce6 0x2fb61dc874c9743 0x5f40f180570379 0x17d42f989d497ef)))))))) (q (q (q (q (q (q (q (w 0x3e41a7811898a7 0x3e60f081bd0382 0x137462ac21b0b65 0x1741484c578b36) (w 0xe6c1d083c518b3 0x2b4c3854c5b83c6 0x25643714c5d8cce 0x1fb2630c3fb18bf)) (q (w 0x29dc2514c638e96 0x7c453bc083098a 0x319e1e4871e98cb 0x15ca434c62f10d1) (w 0x15ba634c16d09d6 0x14044f64c6b8912 0x21ac3a981ce93db 0x31be569866098db))) (q (q (w 0x1f8a638c1ed1485 0x31ce34084a31076 0x8ba63ac7c507ed 0x19da63bc36d06e2) (w 0x10ec25b4c798c5a 0x127a63dc05f000a 0x1c7263ec6610fbe 0xf4438e4c7f8a26)) (q (w 0x320e2fa89d49903 0x18ac642c2a70cb1 0x1b82644c625190f 0xe8c1fe474f8e9e) (w 0x7c460b4c8b8f8a 0x205260bc549024a 0x49429648158e96 0xfdc58086e0991b)))) (q (q (q (w 0x28043e28845191f 0x11bc2ba4c918ff2 0x325604b81e49927 0x16e44b28a711801) (w 0xb6c0634a718d3a 0x5361aa814d081a 0x2f8a64bcc230015 0xf4c1174c9983e2)) (q (w 0x327634e88de9937 0x327e31d863913a9 0x1b6420682db0cd1 0xaa418d4ca186aa) (w 0x1b8a651c40d0812 0x1b7441488451942 0xe8c2044ca1908a 0xd841d589f8994b))) (q (q (w 0xc2c1e2840a994f 0x32ae4bd86609953 0x15d2656c6b51745 0x32c622e8caf82da) (w 0x3222659c6b50e31 0x1d443344c8988de 0x173265bc3fb196b 0x32d41fc4cb9883a)) (q (w 0x32ee1a8871e996b 0x1f4a65ec2510bed 0x1d3441247d38e96 0x2f1e28b8bc6997f) (w 0x18bc3844cc19656 0x18f6411863c9987 0x102a662c6d116f1 0x11243394cc7862a))))) (q (q (q (q (w 0x114433a4cc9889a 0xc5433c4ccb8cee 0x333e2de8624999b 0x3346240847d093d) (w 0x127c02680110e95 0x3c427a87ed094a 0x11da3f6c52b0a5e 0x94c1174cd3891a)) (q (w 0x1b7465e86e099ab 0x335e082800a997b 0x3366322846b0c49 0x129424f804d08c9) (w 0x121423e861499b7 0x337612982408c2b 0x15d266fc69d1985 0x338e0ca8ce188ea))) (q (q (w 0xe6a672c3c90739 0x189a673c71d0d1e 0x61c1cd4ce98d0e 0x33b63c4823699d7) (w 0x33be2278455135d 0x8ba676cced0e89 0x1eec1fd4cf184aa 0x15d4084850299e7)) (q (w 0x16142358c3d19eb 0x2edc2d94cf7882a 0xeac42c89c499f3 0x214e085885299f7) (w 0x18ac31282830cb1 0x5a4526816a99fb 0xa0c1ce41698812 0x153c2d84a4d878a)))) (q (q (q (w 0x10b40054cff99f2 0x10442fe8b3c9a03 0x341667789c69a07 0x424683c4770ae9) (w 0x34265f885030012 0x8ba685c6ff0ead 0x2c041fb4d0d879e 0x34324b6c96d1603)) (q (w 0x163420b4d0d8796 0x125c64245918b22 0x9ea642c6250c56 0x199a3c9c7590f26) (w 0x1c62687c4a30fbe 0x42c19a4d118c9a 0x13cc09485309a27 0x345e1b9840c9a2b))) (q (q (w 0x252628b84911291 0x15ba68cc6450ce5 0x299c38f4cf599ea 0xeac1fb4a678c96) (w 0x34761d589c49a37 0x304a68fc3251579 0xf3c38f4c1388d6 0xf2c38e4d218c96)) (q (w 0x1d2c3ed4d238d6e 0x1d143c682789a4b 0x219c41d867e9a4f 0x34ae1a886c29a53) (w 0x26ba696c6b7045d 0x2edc68c4d2f976e 0x34c64e5870c9a33 0x1c6a699c44f1a05)))))) (q (q (q (q (q (w 0x1b342df4d358c5a 0x125c246856e9a6f 0x326e1eb8c9a9a73 0x32ba69dc491082d) (w 0x34942324caf8af6 0x3496327871a88cb 0x78a69ec3c5080d 0x33d2100c09f0402)) (q (w 0x105a69fc9730a1e 0x27c0f14d418c8a 0x12c42258c2c9a87 0x351e28789729a8b) (w 0x1e826a4c46719e9 0x2a17ac2f50f06 0x25ca3d0c09b012a 0x105a6a5c51d0a26))) (q (q (w 0x10546a44cad995a 0x278465984169a9b 0x105c3248b2a9967 0x18ac02e84b49a9f) (w 0x145c6a34d5188e6 0x354e21484b09a8f 0x27226aac69d142d 0xbbc3a649c987b2)) (q (w 0xce44cb4d5785d2 0x356e0ca800a9ab3 0x2dc2354c40f0d51 0x14343544b718916) (w 0x1134258433f867e 0x1aa623984b48a1b 0xcfe387833f0e11 0x357628081930af1)))) (q (q (q (w 0x2bba6afc48d0ce5 0x180459e4aef899a 0x2dd26b0c41709a2 0x40c4d24d6389a2) (w 0x359e5e384169acb 0x78a6b4c64319de 0x200a6b5c4b900c6 0x357c59e4803891a)) (q (w 0x200e4018b789abf 0xe826b6c5ff17fd 0xe442b94d6f865e 0x1abc27c871d0d32) (w 0x35c63d283268723 0x119c2e685e91679 0x35ce25b84b50832 0x15ca6bac4330971))) (q (q (w 0x19345954d7789f6 0x124c20b4d79882a 0x1c642498b9e9af7 0x105432a4b9f8e3a) (w 0x35fe21584b69afb 0x33d26c0c69d13f1 0x360e5c385550b0a 0x27826a7c9e11a9d)) (q (w 0x36162da85b30abe 0x1c726c3c41d1485 0x1ac438d4d898d62 0x36363aa838a9b17) (w 0x363e20b84970ce5 0x32326c8c64f18ed 0x132c5c34c8d8fe6 0x36562c38b509b27))))) (q (q (q (q (w 0x193438c86ef0ce5 0x365e156871a8ddf 0x8ba6ccc34d0e35 0xc241174d9b8786) (w 0x1c9c62e4d9d861e 0x30445794c5d8e56 0x1a744b58a1695e7 0x97c306496b8e4e)) (q (w 0x1a9464f4d9f88aa 0x123c0394da18d4e 0x17d41b186e29b47 0xa466b4da58e4e) (w 0x7bc0f188c099af 0xb5c4694da783d2 0x33561a18cd49b53 0x23826d5c4fd11dd))) (q (q (w 0x36be37d8dad8322 0x23c26d8c3bb1155 0xa1c1d04db386c2 0x36de17988ec9b6b) (w 0x1c3a6dcc3bb11e5 0x17d464f4dbb8766 0xa2c1d04dbd8be6 0x2d8637c8b609b7f)) (q (w 0xb0a3a8c75116d1 0xed41fb47978f2e 0xb7c3a24dc186b2 0x2b8c68e4dc385ba) (w 0x234a6e2c3ab0df6 0xd5c1fb4dc7850e 0xb7c1134dc9874a 0x6442bc4dcb85ba)))) (q (q (q (w 0xfac51588c09b9b 0xd0c1d04dcf931e 0x36e44554dd1873a 0xe726dcc59b0b32) (w 0x1b244744dd3830e 0x941668cdc9bab 0x375e18282d299bb 0x8926ecc5db05a5)) (q (w 0xf4438f4ddb980a 0x377e143839c9bbb 0x22aa6f0c0a111a5 0x19c416b4de39002) (w 0x62c09781e69bcb 0x176e2ed8de49bcf 0xb626f2c0a70971 0x91416c4de98bca))) (q (q (w 0xd0c38e4deb9642 0x37be01682d89bdb 0x34fa6f8c2f310ed 0x145c5b64d3f88de) (w 0x15d4084856e96db 0x37d61ee871c9be7 0xb5a525c1251495 0x8140f14df7860e)) (q (w 0x15ca6fdc17f1bf3 0x12da6fec5170a1e 0xac21d4dff815e 0x37fc6e7844b1c03) (w 0x25841f988e5145e 0x15d2701c3eb1182 0x1dc253845d0b52 0x3572702c1e703c2))))))) (q (q (q (q (q (q (w 0x1b4c253800b08ba 0x2e1c03b80a30152 0x6442d4858503c6 0x23c41b080309c0f) (w 0x22ac36384bf00f6 0x127c253889110ee 0x57410782050a06 0x15d44d8810508ba)) (q (w 0x37f42a28e070ae6 0x381408e87f90ed6 0x263c0c887f50fca 0x1cb44b083eb1182) (w 0x7842d4857282bb 0x14bc295811d09d6 0x1cb42a2841d02ba 0xfac460898f0322))) (q (q (w 0x38020aec5250b8a 0x380c6e78977089e 0x14940ae88e5145e 0x263c0c88dfd07e6) (w 0x5762e283eb1182 0x14e42bc8b9503cd 0x14ee0c885350a76 0x10440858db508ed)) (q (w 0x16a42b285730aea 0x28c05489c10416 0x37f40f381e1015e 0xa1c23b4b958322) (w 0x4141d08bdf0af2 0x28c05489c10206 0x140a6e7c191015e 0x78c2d485731436)))) (q (q (q (w 0x1b343648b951b9e 0x14ec473815d11d2 0xfa44c781911bfa 0x5761f588c112c2) (w 0x14ee2df86990da5 0x15ca5cac32d0731 0x164c0c383d119ce 0x33ee37d8cfa9b9f)) (q (w 0xe6c1ce810312cd 0x38060f0896783c6 0x1032701c4d70b65 0x6041004e0586de) (w 0xcbc1cd42019156 0x7a42c48e029c0f 0x30440808a6a9c13 0x27c0f181e5096e))) (q (q (w 0x2e22535c4d703d2 0x2e2625a84b70916 0x230470481eb1155 0x16146024a6b94d6) (w 0x380c53588911c13 0x29ae26b81e90b6a 0x318617185eb18c1 0x382e15482ad0e3d)) (q (w 0x150601585410281 0x321a706c2590489 0x1c22643cccf0b7a 0x20a442a86610dae) (w 0x3846106840c9c1f 0xb4a3a7c72b0e9d 0xf146cd4e13847a 0xe7408383989b37))))) (q (q (q (q (w 0x2b425188e49c2b 0x19da70bc72d00ee 0x1c5c5fd4e198552 0x6fc15780729c37) (w 0x1b344774073837a 0x23b42628876837f 0x38765858626855f 0x387e34485130d81)) (q (w 0x3886218809b096d 0x12c2711c9e10ae5 0x1d643ec4e2589a2 0x38a619a839a9c4f) (w 0x2962715c62d0ccd 0xb0a716c22905f6 0x9cc4c24e2f8f3e 0x62c0f3498596d2))) (q (q (w 0x2b8c4e24e318272 0x38ce1a183e495c7 0x144469d4e358552 0x1c2a69dc5790aea) (w 0x4e451b4e378c6e 0x38ee14c8abc9c73 0x2e4a71ec2eb044d 0x1d4468e4e3f850a)) (q (w 0x112469d475185e6 0x35ae0528d6a9c83 0x2712721c13b03c9 0x2572722c3a903f6) (w 0xf0c19a4e4783fa 0x1962724c39d0742 0x30743124e4b892e 0x1e6430c4c1d8c56)))) (q (q (q (w 0x393609c81e08f33 0x390625c8e410969 0x18aa727c18f03c5 0x8cc55e4e5188de) (w 0x27345b04e53846a 0x9cc47549cd8776 0x395e31686289cab 0xb0272cc8390d05)) (q (w 0xc2c69e4e5b8f3e 0x34ae38a8d2a9cbb 0x196255bcab70735 0x17a43314e5f8562) (w 0x2b3e1398ace9cc3 0x398e17083ab07f1 0x39960c5810503cd 0x399e0c085930ae9))) (q (q (w 0x15d2734c4bb0ccd 0x39ae5dc85030a22 0x1c2a0cec19d16c1 0x14442814aad955a) (w 0x2ce62158b389cdb 0x2cf4737c44d096d 0x31fc7114e7189a2 0x2e9a63fc4130b16)) (q (w 0x29d2739c5b50b2e 0x194438f4e758156 0x39e62dc86169cef 0x16c473dcd930b65) (w 0x2d6e3928b5a9cfb 0x10ea73fc44d0875 0x25645af4e818896 0x1c941b0854907f6)))))) (q (q (q (q (q (w 0x1a455e4e838e5a 0x12343154e8580ce 0x13145214e878c4e 0x1cec1718a829487) (w 0x21404788729507 0x231c040887c9d13 0x13143344e899d12 0x3a364b088e29d17)) (q (w 0x297a747c3f11181 0x16142ba4e91811e 0x5fc0f04e9388d6 0x231c0b988b09d2b) (w 0x5cc45c4e9791ee 0x189a74cc8fd119a 0x13e420b4e9b8c8e 0x3a7e74788d29d3b))) (q (q (w 0x3a1c3138e5f0739 0x2d165a287809cbf 0x9e43cac7490f29 0x78c09989c084f3) (w 0x792750c2b703c2 0x27d4751c1330152 0x62c50f49f59d42 0x28541f688d29d43)) (q (w 0x3a9633b88ec942b 0x2a753c4bb098a 0xb4c012805b1c2a 0x9fc754c39d05aa) (w 0xb545e982d29d57 0x8bc1e28eaa97a7 0x3a7a756c36f06d6 0x366c2054eaf8412)))) (q (q (q (w 0x3ab61b78ead1d5e 0x285650a8eaf0815 0x2302757c3ef11c1 0x270250fceaf143e) (w 0xadc50f8b1f0152 0x2f4a50fceaf1182 0x102c3e68a1f054a 0x285475788c10412)) (q (w 0x1f3450f818b1d5a 0x2304104840b142a 0x234a50acead1d5e 0x287e1f687cd05ee) (w 0xe724dac9b51429 0x1f341518ead8322 0x287c47089b51d3e 0x23024daca1507fe))) (q (q (w 0xfac4604a159d5e 0x1b02758c8e3143f 0x1c7c759c71b0a3a 0x1c9c55686de9d6b) (w 0x9fc1174aad8e56 0x3ae617d8bd29d6f 0x2ab631785eb1559 0x238a75dc9b51d61)) (q (w 0x28c58349b5936a 0x3af60858578960f 0x18a42db845d18e5 0x31ce396872b0c4e) (w 0x3afe484841d120d 0xe62760c6cd0d9e 0x9541694ec38692 0x3acc6904ec584b6))))) (q (q (q (q (w 0x3252759c3cf0c96 0xf3c5404c95840e 0x2d265a486c09d8f 0x3b2616c828115c1) (w 0x189a716c64f1c59 0x3b361408ecb8c96 0x3b3e13f8b1f0739 0x2eca614cc291d75)) (q (w 0xa1416a8aab1d9e 0x258447089c10016 0x3aec6148133025e 0x25864da83e907ce) (w 0xb425d9c3411d85 0x3aea614c25b04aa 0x25844da83e71b5a 0x2d265a486be936b))) (q (q (w 0x19e26d6c20b03c9 0x263c4714ec3976e 0xb643688244931f 0x4ec00580611852) (w 0x234c0f281e30272 0x190c33a4c2987da 0x2a471c89c09da3 0x8441f688d31852)) (q (w 0x9541224c29931e 0xb5416980a91da7 0x2da42078e3c9dab 0x38f63938da50be6) (w 0x2a161828a8519fd 0x2c8a76bcb2903c5 0x4ec0058ed980c2 0x3b6e0f281e30272)))) (q (q (q (w 0xc143068d9f1799 0x98c1bd83490816 0x16cc24a81c4979b 0x30a44704edd8b36) (w 0x39360c48e4c9853 0xde64da86cb06f1 0x79a76fc25505ad 0x3b8e09d8ee18152)) (q (w 0x2c27f8a911c61 0xa1c14281911dc6 0x212642481e69523 0x79a771c36d045d) (w 0x38a2772c13b004e 0x1940054e299556 0xde610883789dcf 0x24da48ccb4d1231))) (q (q (w 0x1a744434b4d8d3a 0x6440f04ee99116 0x3bae61483790276 0x2aac776c3350741) (w 0x6340f1805d0d9e 0xde47268eeb0016 0x1a6447743799852 0x39360c88aaa9853)) (q (w 0xe5e0f18969072d 0x1c6a4b4c25b1565 0x1b1c19a4ab38d5a 0xa8c1cb83990202) (w 0x102c12d837b045e 0x26d45688e8d1c9a 0x1074472439786f2 0x3a3410883969c9b))))))))) (q (q (q (q (q (q (q (q (w 0x107436688e8872f 0x3bbe1088e8c9dd7 0x3a7a778c41d11d1 0x25ac6144ef38322) (w 0x316c2bd8bb10c46 0x152458b85790742 0x23cc63b810511e2 0xf241e28141189a)) (q (w 0x2b441cb80230746 0x3a3477981e103c6 0x3a7c1bc88e706aa 0x39221cbc9b51122) (w 0x3bd6746800b00ba 0x3bd41d086951771 0x8c004805d00be 0x3bd674f81e103c6))) (q (q (w 0x2d40828b5318b5 0xc3c77a800b189a 0x8c4b38d9b081a 0x3a7c74681e103c6) (w 0x11043344397872e 0x1d7c51c8833094a 0x1c9c01a80c70eb6 0x21da063c4c50e5a)) (q (w 0x3bcc1cb475f810a 0x259e1e18408872f 0xa1c62dc4970ca9 0x2ecc779c71d0e36) (w 0x224277bc34d1deb 0x282277cc3971d46 0xadc1bf88911d76 0x3be475dceb1072e)))) (q (q (q (w 0x288e0518a229df3 0x77c09789bb05a9 0xe5c5118a29072e 0x9740b04a2386fe) (w 0xe841a180fd045e 0x270470a812f0552 0x25841cb82b70596 0x33541d049619452)) (q (w 0x2c14282d9073a 0x25840ef812f1d9e 0xe5c51488911446 0x78a0efcebb1df2) (w 0x25860c88397160e 0x14ea511c2870c55 0x170c2f34cd58d9a 0x170c5c64ebb8d9a))) (q (q (w 0x1c745368408971b 0x3be6762822e94db 0x33c61e18cf10819 0x3bee4b0818903c5) (w 0x3bf60f08105151d 0x3bfe00483a1050e 0x3bec05789610312 0x1b942b24efb872e)) (q (w 0x3bf2780c719178e 0x2f147804efd8012 0x16e44774f018b62 0x6246238efa9e07) (w 0x33c4169418992c2 0x102c7584961878a 0xdc42064c478312 0x43429086c499e3))))) (q (q (q (q (w 0x1b3c36681430a76 0x2ab447646c5800e 0x3ac429d88e9150a 0x2a1647588f111e6) (w 0x106409285491405 0x2a1436885e711ce 0x1afc2e188ef0d3a 0x51c39687270d8a)) (q (w 0x55235fc8f111e6 0x1dac50381cd033a 0x1fe43f888ed12fe 0x152432b852d0cea) (w 0x13fc4738bbb024a 0xe3c03b86bf09d6 0x3b1416b88eb0726 0xe5c3968727145a))) (q (q (w 0xf2447983a3028e 0x77c1e388ab03d6 0x1034131825506aa 0xf0c1178cf111e2) (w 0x6247588c47078a 0x34da0cec1891182 0x42470a8699050e 0x316c38e41099c0e)) (q (w 0x1b161a686bf8e36 0xe6a501ce7911d1 0x8bc19583c30326 0x3ac40ce82f705fa) (w 0x28220cec3970312 0x3ac41cb82b706fe 0x29d44724a858312 0x6fa556c4bb098a)))) (q (q (q (w 0x20b44ab86e10d3a 0x26744748aad0cce 0x30da416c62f0e4e 0x15ec474869d0bd6) (w 0x16c43688acb0976 0x15142a488e70b6a 0x2c475862f105a 0x2ecc14382850596)) (q (w 0x6740ef872b0e4e 0xb6c1b688f106aa 0xc14476830310ee 0x20b60c483971d62) (w 0x23ca556c5450b61 0xe5c182882d1dea 0xf0c542834d045a 0xf0c20581891d62))) (q (q (w 0x2a1a416c1891d62 0x38f2542c2d3050e 0x385c623c66108be 0x216c51c8a6312ae) (w 0x18bc393885510ba 0x21dc05688e5098a 0x316e35386a50132 0x1d3a73cc57b1361)) (q (w 0x1d3e3938b6118b6 0x171c62dc6d111d1 0x239c25286170cc2 0x152451c8a6f14c6) (w 0x2d843a78e0f10ba 0x21dc31784c51cf2 0x2b404c88eb11ca 0xa141c9800b00ee)))))) (q (q (q (q (q (w 0x3b1416b8269050e 0x77c396872b0e4e 0x23c41d18355033a 0x98c54288ed19e2) (w 0x102c1e28d9b04aa 0x6241cb87031d62 0xe5c15b837f1412 0x102a0cec1891d62)) (q (w 0x3ac40ce88f30792 0xe5c4168a130312 0x10220c4c1891d62 0x1a620cec3c31dee) (w 0x311c25141df8ad2 0x216c51c8a6312ae 0x1cb4393885510ba 0xb421cbc4c50c5e))) (q (q (w 0xb4617f823b0132 0xb5a3a7c4dd177d 0x8ba416c0230052 0xbec1174a09854e) (w 0x278438f4bbf8602 0xac41568eaa988f 0x39e61408e9a9c1f 0x93419e84810885)) (q (w 0x1c2c3848661053a 0xa4a14ec7330cc6 0x3b14221c2d700ba 0x120612d82550452) (w 0xb8c755c5eb0cc5 0x3bde1e88dd29deb 0x3bee19c80ef064d 0x340a782c3c9080d)))) (q (q (q (w 0x2c0a681c413176e 0x65a65dc6431976 0xf2c38d4f0780c6 0x2edc2d74f098d6e) (w 0x3c3637e87569e17 0x3a7a787c6430e35 0x105a788c341146a 0x61c2b94f1389ca)) (q (w 0x1ccc3178caa9e2b 0x3c5e13986169957 0x1cba78cc4750015 0xd40ac4f1b8df6) (w 0x101c3a683550fa2 0x12d20acc2db05e2 0x8442da4f1d88de 0x16e44b7872e9e3f))) (q (q (w 0x38e4583496f8dfa 0x285436882111db6 0x2242790c8e311ce 0x3c84791c8f10a92) (w 0xfb446983e706fe 0xf542b58c849e43 0x31dc50983050812 0xa47648ed705ae)) (q (w 0x78c56881010016 0x1b242e086cb1356 0x3b8a764c2110d8e 0xb2c14086f519e2) (w 0xecc50b86270d36 0x23cc4f188ab08a2 0x2a3c2c48417176e 0x77408285830b0e))))) (q (q (q (q (w 0x16c42bd87cf0e4e 0x28c1f388e30422 0x1f8450380af160e 0xfb44e18077094a) (w 0x1cb425d837f142a 0x7740c58b4a83bb 0x3b2458389c3083a 0x23bc1088f1f0b62)) (q (w 0x170447488e3142a 0x3c8436486c71562 0xf9c1bf854511a6 0x114430641dd87da) (w 0x3b261588a588fc3 0x1144304867105a9 0x104c20a84e89daf 0xbdc1ec84069dc7))) (q (q (w 0x3c9602e82d29e43 0x1c82793c4bb0b5d 0x3ca620a85950caa 0xc0c795c453007d) (w 0x16c4206816905fa 0x26d4751898f0b6a 0x15144698f2d8416 0x23040ee83ed06fe)) (q (w 0x36f433341dd87de 0x268614489a087df 0x271a792cf2505ad 0x3a22797c411180a) (w 0xb5a798c4d509ce 0x39c2799c25f04b2 0x180c5434e718822 0x3cde1b98c2a9e6b)))) (q (q (q (w 0x8ba79cc5c90589 0x313279dc2551556 0x3cf61cd839d050a 0x302a79fc57b0ae5) (w 0x16403a4f41850e 0x3d160b988aa9e87 0x2e9a7a3c5891361 0x3d2e2d98f498a9e)) (q (w 0xc6a7a6cb7f0b69 0x19a27a7cbb70e9e 0x23c47243ef87de 0x3d4e3af88e49ea3) (w 0x239c7aac55316d9 0xf7c38f4f578b42 0x1f7615687dc9eb3 0x3aba28ec51d1a55))) (q (q (w 0x1646d14d2b8312 0x28be5178eb09b47 0x2da268ec7351a39 0x1cc46aa4b698e66) (w 0x2d863998b609aab 0x285264ac1331929 0x16946284eaf960e 0x34562d18d1498a3)) (q (w 0x37226e0c7311b81 0x8b47594dc987ce 0x3c5e3808f169d67 0x2f7277ac7371de9) (w 0x1b2c6624bdd8e56 0x337e37e8cde998b 0x398a6e2c3e71b89 0x1cec3a84e6387d2))))))) (q (q (q (q (q (q (w 0x2e2628b8b888ea3 0x672541c3e91505 0x62c77e419d845a 0x3cd61148f349dfb) (w 0x2f9a4b8c73712e1 0x1ccc61b4be78e62 0x26662088998986f 0x305a53bc5a514ed)) (q (w 0x1cd46984c178b46 0xe462c583909a63 0x33ea566c3e91599 0x168c5254cfb87ce) (w 0x3b6e76d8a149497 0x31826c1c55b1b05 0x52c0a64c6187d2 0x328639b8ca0829b))) (q (q (w 0x301a648c7391921 0x1405c4c078e72 0x1c0a140b7816e 0xcbc08440b9827e) (w 0x4fe39b8cde8213 0x398a0a1c7351b89 0x25245c44cdf8e6a 0x38fe0048e3e9b8b)) (q (w 0x2f9a731c3431e21 0x16946324be78dee 0x33ee39a8cfa98cb 0x32aa76dc6d11db5) (w 0x1cec6304cab8df2 0x2616399898498c3 0x3c4638083a910c1 0x296a7adc2a70ca9)))) (q (q (q (w 0xa14117800b0476 0x3ac474f839d1d9e 0x8bc1a6840694b7 0x366c70a827f0592) (w 0x2ec47034f5d847a 0x2c36381930ae6 0xe6c1cc80610d12 0x133c25b4f5f8d16)) (q (w 0x3d7e4728f5f0856 0x3d862f086930b81 0x2c927b1c37d1a79 0x1c0cb4b258d16) (w 0xeec6984f65800a 0x37ca7b4c9031ecf 0x1b8434e88f30b0e 0x234c75781dd0e4e))) (q (q (w 0x15e27b5c45d07da 0x14b42758f6d8316 0x2e327b7ca150e5a 0xb2c16686671cae) (w 0x3dac1aa840d05b6 0x1b244788ca10bd2 0x1c9c292841d11d2 0xfb446989c303ba)) (q (w 0x263c108845d0832 0x19f44228829142a 0x3dc62f58ca0859b 0x2ac436888f111d2) (w 0x23a27b9c1dd11ce 0x10741668f75837e 0x8441f689c31ee6 0x3db2166ca15131e))))) (q (q (q (q (w 0x1fcc29584eb08ba 0x23a420e84a50fc6 0x1cb40ee88ef0d9a 0x47451b4f6d9596) (w 0x10747bbc7f30a5e 0x1b3425188e90fc6 0x1cb44778acb1eda 0x3abc4e1807703ba)) (q (w 0x3db650a83ed11a6 0x1cb42528f770fc5 0xd544dc4f77942a 0x263c1668f6b11da) (w 0x23a436488f1108a 0x3abc7b68f77083a 0x270c0ee807711a6 0x23ca166ca1507da))) (q (q (w 0x8bc34e84811da2 0x2f341be83490dc2 0x10342058355136a 0x263c0ee8727060a) (w 0x26e636a83ed11a6 0x89c2bd8487081d 0x187c175865f1e02 0x7dc74285e7018a)) (q (w 0x22ac24082551c26 0x102c1a483db045e 0x121e44885e90eb6 0xb6c1ff8d350ccd) (w 0x1a7435088f3090e 0xdf4370869f0d36 0x20a43938355136a 0x17d404e887701d2)))) (q (q (q (w 0x21144dc88ed1942 0x149436982cd131e 0x106c20c86d50cfa 0x3abc7b68f77083e) (w 0x270c0ee807711a6 0x327a166ca1507da 0x22ac4798d550afa 0x326c19b848787aa)) (q (w 0xbf41d18667045e 0x103420482db05ee 0x1c9c7bb841b059a 0x270c03b88551052) (w 0x17d41f688d31d5e 0x3db44dc88ed1942 0x263c0ee8a15108a 0x263c4dc88ed1ee6))) (q (q (w 0x3dda166cf6d108a 0x1b2455888e9083a 0x1dc0ee82cd11e2 0x234c7578a151386) (w 0x263c50a821107da 0x3dc447642cd86fe 0x2c01482d7060a 0x23a459188f100c2)) (q (w 0x234c0ee86cd0d8e 0x8440f1810107da 0xdfc50a898f1356 0xf4c243469f859a) (w 0x23ca243c3370746 0xd34370871b0d3a 0x17d4243840906aa 0x263c0ee87270be6)))))) (q (q (q (q (q (w 0x2e1a243c62d06fe 0xd4437a89b999ee 0x2c8c204806115be 0x121c47886c906da) (w 0x19a4333822f0bd2 0x1c9c16d82f705fa 0x78c42a88451052 0x3b6c34f88ef1356)) (q (w 0xb344c78a150422 0x121e1bf83ed11a6 0xb5c4da80290281 0x121c476469f881a) (w 0x234c76d869f060a 0x8440f1810107da 0xdfc50a898f1356 0xde434f42cd859a))) (q (q (w 0x26ac0f18101081a 0x3dba243ca15131e 0x128c22e8a0103ba 0x4741668a390e5a) (w 0xdfc50a813911ce 0xdfc50a8a370d3f 0x28544c78bbd00ee 0x11e42744adf86fe)) (q (w 0x44c5e285b31432 0x6b40d380350af6 0x7dc3b087730192 0xf546cc8408979b) (w 0x199c316863b11e6 0x3a141d78bcd106a 0x21dc16d87270e8a 0xcdc18288ed0606)))) (q (q (q (w 0x263c17b82fd045e 0x3abc0f1816d0936 0x28541f688d315be 0x375447843af86fe) (w 0x213c3348da50bda 0xb6c0ee8727106a 0xfb4469830511da 0x2ac22f6c37f131e)) (q (w 0x286441984470836 0x94447881131d16 0x55c5f4815300d6 0x17b43b0876b0192) (w 0x1c9c39e83af0066 0xc1447682db03ba 0x2b7c75789ab023a 0x7dc03d807f142a))) (q (q (w 0xdfc4c7830310ee 0x54a03dc3ed11a6 0x77401985ed0ed6 0xdfc4c7830310ee) (w 0x69a019c3ed11a6 0x55405d8355194a 0x7dc3b5877302a6 0x1c346d0836680ff)) (q (w 0x327c3c1857d0f56 0xe8c1ea88f30c76 0x1cac39383550812 0xcdc18288ed07ce) (w 0x234c17b82fd045e 0xd9e1bf898f07da 0xecc2048b6511e5 0x6a40d3857b0746))))) (q (q (q (q (w 0xd9c0aa87650ee2 0xbf411780350176 0x1fc42f81f705ee 0xfb4469830310ee) (w 0x18b40ee837f131e 0x17cc277840e806b 0xdb447388f10a5a 0x28540ee872d06f2)) (q (w 0xbf4117830511da 0x263c1f688d305ee 0x11043e840bb86fe 0x23cc5b4857d19b6) (w 0x10241d183d50356 0x89c3a687d70176 0x32403580690e8a 0x1da43b2875d0ee2))) (q (q (w 0x199c334803502a6 0x43c019807f106a 0x1cb439381f700f6 0xb345008a3903ba) (w 0x23b4181887705b6 0xbf41178337060a 0x263c4d5811d05ee 0x2b7c75781e302da)) (q (w 0xdfc50a83ed11a6 0xdfc60a8a148067 0x23bc1d9896a806b 0x15bc64388f30af6) (w 0x13ac57088e917ae 0x2eec296841d0052 0x239c0a08ad111e2 0xd541bc834d06da)))) (q (q (q (w 0xc140ee872d0812 0x47417b82fd045e 0x22ac50a898f1356 0x234c1bf8eaf006a) (w 0xd8c64f406987da 0x1a74276896b18ba 0x321c2b788ef0af6 0x13ac474802915c2)) (q (w 0x10740a08ad11776 0xcdc0ee85250a5a 0x31c50a89ab023a 0xb6c181887703ee) (w 0x23cc1d1830511da 0x128c22e806907aa 0xd44558033094a 0x2b7c51c872d1d5e))) (q (q (w 0x8bc1668a011122 0xfb446982f705fa 0x1a6478837f131e 0x3abc0348edb11cd) (w 0xdfc1f688d315be 0x2ac420e8dd480d3 0x22ac01984a500d2 0x1cb456f8eaf006a)) (q (w 0xb3451c83ed11a6 0x2b82019c89106fe 0xa45d4803588de 0x14bc0a08ad10832) (w 0x234c0ee872d0a4a 0x26ac08e8bbd07da 0x1a61bf8a15131e 0x35ac030842f1bd5)))))))) (q (q (q (q (q (q (q (w 0x1a4473813b0016 0x270c4d581e3177a 0x234c4c7803311ca 0x28541668a0107da) (w 0x4bc4fa403386fe 0x158401f834f02c2 0x26d47968ea30812 0xbdc17e822f0066)) (q (w 0xfb4469898f0606 0x3aba019c37f142a 0x121c4e180770d3e 0x234c1bf8a150066) (w 0x121c7578a3707da 0x28541f688d30066 0x3bac477403386fe 0x1ae2f58b0480d3))) (q (q (w 0x390203dc5b90b9d 0xdf4203407f88de 0x263c10880328177 0x16ca019c37f142a) (w 0x12ec1088f1f1b8a 0xc0c18282ae818f 0x21dc10684868193 0x32416b4153898a)) (q (w 0x234c4c780c711ca 0xcc1bf8a1507da 0x3240a98a14818f 0x263c1f688d30066) (w 0x8445d6415386fe 0xb541538f33045e 0x54c47686770cf2 0xfb4469898f0192)))) (q (q (q (w 0xcc25d837f142a 0xb42ee8e0c82a7 0x79457981e28353 0x239425b802d0422) (w 0x28544c780c702a6 0x31e01984bb06fe 0x19dc33c826317e5 0x23b4206840b175a)) (q (w 0x32443b84c50422 0x12ec06389c3013a 0x263c50a88d30066 0xa4a019c3ed06fe) (w 0x31e1698f25054e 0x54e48e841d1265 0xd920eec0650e7d 0x251a166c7830f56))) (q (q (w 0x16ba1b3c9330bd6 0x104c20a851109d2 0x1894032828c86f3 0x1e3c11b43af8c4e) (w 0xfb61018c1887cf 0x2ce2223c5210231 0x2744ca44878156 0x1776053800a89df)) (q (w 0x19622f6c0ad15b1 0x250a34fc6271d0e 0x1c723aec92f0bd6 0x11cc39f476587be) (w 0x1e2c4144769800a 0x30b429c84b08ee3 0x19dc40888031862 0xc1411180b309aa))))) (q (q (q (q (w 0xa1c754478b800e 0x9fc75c839c8f57 0xd345eb47d7800e 0x25ae2008263045e) (w 0x1e2a4cac28105a5 0x180c79985ff050e 0x3c146cd83a10c0a 0x1e2e0048305146a)) (q (w 0x19e43c584010735 0x2c5a4faca15060a 0x40c08089f50b56 0x14ea4faca15020a) (w 0x2d9c19a4a378d36 0x28d402f83c30742 0xa144da82d517a6 0x28540058145027a))) (q (q (w 0x34ac182882d13ea 0x88469541459182 0x200c2ba49f59182 0x34ea56fc66b17f6) (w 0x2b7c33b84db08ee 0x99c79a86050bfe 0x34ac20083c90726 0x285416982870452)) (q (w 0x2e32133c8c1060a 0x1c7470f86af1716 0x19e42498ec30b56 0x31dc1318a850cea) (w 0x740138267146a 0xb4c16b8287015a 0xc1411582290476 0x230450a81451a56)))) (q (q (q (w 0x16ac38e4267800a 0xd3433c8a8515bf 0x2f5c618865695e7 0x3c8c47386d114b2) (w 0x2c161bd834d0a8a 0x49447386d11551 0x117c230803117ae 0x18b47534aa991d6)) (q (w 0x29bc55486191c2e 0x213c422876b1472 0x8744558b050dc6 0x23ac43b8af30bd2) (w 0xb5c13482870132 0x34ac395872705a6 0xd3447883551122 0xc143eb8c7706f6))) (q (q (w 0x99c6cd8a3513ea 0x195a554c8c1142a 0x2964305841112d6 0x2b7c543496b860a) (w 0x28d4182896b0cf2 0x9416a8adf850e 0xd346958aa9047e 0xc143eb8c7706f6)) (q (w 0x99c6cd8a3513ea 0x2b7a554c8c1142a 0x2b416b82d5047e 0xdec1a68aa911ca) (w 0x366c51a87d718ee 0x2304695830504ce 0x1d2133c9f5142a 0x28407044998932)))))) (q (q (q (q (q (w 0xb5c3dc84b68faf 0x5b4275810c8f73 0x25fc50081cd0a5a 0x494371884f108a) (w 0x1dc36888e71e46 0x19e42f4896b0f72 0x7a4396872709aa 0x27d444881451a56)) (q (w 0x23c41aa834b1cc6 0x2c182822f06da 0x28d413f8267050a 0x4364608a151b36) (w 0x516460821d1a55 0x28d41c9838f0f15 0x43426a867904c6 0x2c4608d2b060a))) (q (q (w 0x4361338a15050a 0x8bc51a81931555 0x88c0598f331b36 0x99c0058a151a56) (w 0x3d74122478b9182 0x2cc38e82d704aa 0x3c141e482230b56 0xc143c58679150e)) (q (w 0xa14005827f1a56 0x23040868267142a 0x285402d839c821b 0x19e46ec8e0c8f73) (w 0x2a1a4b5c30509aa 0x33946cd83c504b2 0xb4c50a805b0f72 0x1ee6182810d05aa)))) (q (q (q (w 0x1e2c70685fb1ec5 0x1ee405980d30cf2 0x43416982d512d6 0x28544608d2b060a) (w 0x366a086c26713ea 0x2c33c8e1504b2 0x2304695809301a6 0xa1c16a82d304ce)) (q (w 0x24e1828a15021a 0x2be42fdcf610741 0xc1416a82d300b6 0x1e2e50a810d050e) (w 0x385426a8a571b35 0x24c3c5800b0166 0x43414382d305aa 0x24e1828a1504ce))) (q (q (w 0x2752086c1010735 0x161c633426786c6 0x1ee6327871e8f17 0x25ae3278b491a49) (w 0x3a7a4fac5870e3d 0x153464140938126 0x295e39386e10dbe 0x30c062814f02b1)) (q (w 0x1cb42628083039a 0x15fc1de8c528187 0x1c2438586630afa 0x10220a7c72b0e4e) (w 0xefc11341598446 0x2b7e13483989553 0x24f2579c2f71a79 0xf02582c9410d3a))))) (q (q (q (q (w 0xcc0a787590f6e 0x1cac41b88550e16 0x20f453186630bea 0x87445543c18e4e) (w 0x28540c483bf0beb 0x17d475847b79d62 0x23ba2faca150312 0x20ec34188378d2a)) (q (w 0x117427586191036 0x15d42b98269063e 0x2854395839d0736 0x2e2e2f486f496cb) (w 0x298c47886631b06 0x13ac341883d0782 0x23bc39587270ade 0x2b453a88e88783))) (q (q (w 0x300447284bb0b72 0x298c40e80c30cce 0x20f44bf87610ed6 0x2e32341c727107e) (w 0x2b4013847712fa 0x8fc16c86d10d92 0x1a0c34085b911d2 0xd1c47783c108ba)) (q (w 0x101417e8a13065a 0xe6418f8ea905b6 0x23ac0f483f30e56 0x22441118877032a) (w 0x16ba1e0c1890442 0x12ec4788467170e 0x30c333814f11ca 0x1d843b5882910aa)))) (q (q (q (w 0x186440f8a6f12fe 0x53e395872708ba 0x145628a851306a5 0x1a2435e86cb19e9) (w 0x15bc28a811706a6 0xb6c2028a13029e 0x21dc0cc81e90e06 0x9a411088910446)) (q (w 0x2b44bc84b8829f 0x1864472845d0d07 0x1d843b58a6f0186 0x295c427884512fe) (w 0x101c1aa8c7711e2 0x9a413f8395029e 0x230443b88910782 0x2d940ca81930016))) (q (q (w 0x23b40f48e9f0e56 0xef43db83a30126 0x68c2be857f0af6 0x1c1c38281a1034a) (w 0x23ac75882210446 0x30e2fa8a150312 0x18ac32c8beb19ed 0x31ca0a7c2871462)) (q (w 0x21dc47788e5098a 0x3d8416c80770343 0x11bc23586590c4e 0xbf4117832d029e) (w 0xe745e9831f05ee 0x30c14383991c2a 0x3a7c38187050446 0x24c4768a150312))))))) (q (q (q (q (q (q (w 0x23b2061c3a31d62 0x53e75880930342 0x23bc0d0c69d11e1 0xb6403b814f0347) (w 0x189c1968b0b1ec2 0xbdc17e8659045e 0x1c0c237846b17a6 0x62411180931d3e)) (q (w 0x69618f8eb1142a 0x1b242d78ed70de9 0xf060568467170e 0x239426280831a1d) (w 0x230443b81a30782 0x88c74f872d0e4e 0x23ac317800b08ba 0x24c4768a150312))) (q (q (w 0x32447247059d62 0x1ede7588e9f0e0f 0xf0453a8b7f0da5 0x16bc3db80ad08ce) (w 0x217453186670976 0x101c16d87050e12 0x8ac1968bb3068e 0x30c74f872b0e4e)) (q (w 0x18bc0ca800b0ad6 0x38541ce81a511d6 0x23b450a83a30732 0x3aa20d2ceb10126) (w 0x3a7c50a81a51426 0x68a0d2ceb10746 0xf0663b85650d9e 0x6241108a13080e)))) (q (q (q (w 0x16bc20a841104fe 0x11dc2c28eb10912 0x285474f8285050e 0x3ac41e08352907b) (w 0x30bc28143c18d36 0xe5419685730346 0xe8c08b883d0782 0x9fc11085f50332)) (q (w 0x186453788550e12 0x23ac317826908ba 0x1cac04988ed0312 0x105420880c30e4e) (w 0x161475884890b5e 0x694142828708ee 0xe6a1e0ca151d3e 0xf040c98b170216))) (q (q (w 0xa141d184770b0a 0x3a7c50a81a5050e 0xdc417e84068783 0xcac0d1822f107b) (w 0x3a7c7588a150212 0x398437a483f8d36 0x38a42038b8705b6 0x23b450a87270346)) (q (w 0x25e634d8eb10126 0x2b44bc832d14b5 0xa141ca883f0016 0xa1c475862f04fe) (w 0x3ac404988ed142a 0x34dc34c483f9d3e 0x16bc228860892f3 0x8bc1b68b870dea))))) (q (q (q (q (w 0x25e40d186c9107a 0x20fc1cd856d0ad6 0x1c2434d83c108ce 0x1864537882910aa) (w 0xa1c13f88eb0c5e 0x1cac39381a504d2 0x24c4768a151d3e 0x117475880c30746)) (q (w 0xb6c73484b4834b 0xf063938345014e 0xaba41fcf2311cd 0x732157ceb10126) (w 0x22444738083024a 0x23aa4bec72d10ee 0x295e316862f1462 0xa1c52dcb0b0c55))) (q (q (w 0x16a42ad8cf496cb 0x32e25d4ca150312 0x23bc55888e90b72 0x1b245d486f50bd2) (w 0x281c384869b0d8e 0x199c414882b129e 0x1cac393840705b6 0x24c4768a570186)) (q (w 0xe8c0d28b6511d6 0x62411182af1d3e 0xc25d4ceb1142a 0x118422f841b067e) (w 0x1d9c3f284a3094a 0x1dec0418125140e 0x224447387770ef2 0x1cac393897d10ee)))) (q (q (q (w 0xcd433e88c10e5a 0x2f0c1cc8e1502da 0xd541b6822f04fe 0x30c2fa81e91752) (w 0x24c4768a570442 0x2d94475883d0daa 0xabc74f83a3034a 0x3ac450a81890446)) (q (w 0x2a02018c8e50d96 0x3a7c50a822f04fe 0x1824228850c867f 0x11862d68d4488bf) (w 0xb2c4a589ef0969 0x118437a8c0b0d72 0xcfc1b6840708be 0xc436386cb0d92))) (q (q (w 0x28540c48e9f107a 0x69475883a30126 0xd4c28a81168063 0x1c2434d81090d32) (w 0x16fc415832d140e 0xbf45188667045e 0x2bcc2038a6905b6 0xe8c381872b0e4e)) (q (w 0x88406185f50332 0x23b40d28a570312 0x285474f8eb10126 0x49456541178976) (w 0x23040e683539122 0x5b4384885f12fe 0x42470380770d36 0xd14341800b0e7e)))))) (q (q (q (q (q (w 0x1b4c33e8117080a 0x7a4396872b0e4e 0x62411080c30746 0x24c47681a514ae) (w 0xc450a8e9f1d62 0x38541348a028213 0x199c16d86830016 0x1d745378a630782)) (q (w 0x30dc475885510ba 0x2fac0d18cfd0e12 0x12ec26581090d9e 0xe8c381872b0e4e) (w 0x23b40d28a570186 0x285474f8eb10126 0x357436941098062 0x117e2f586de822f))) (q (q (w 0x29bc4ab8617124a 0x68c384885510b6 0x1cac39385250d9e 0x45c758809311da) (w 0x23ac203835511d2 0x385413482870596 0x308c25a80a70016 0x295c06183a30212)) (q (w 0x3ac404988ed034a 0x4260188a151d3e 0x45e0c98ebd0735 0x2a286c0ad1ae9) (w 0x298c1e0850d022e 0x1b340d1870910ba 0xe8c39587270212 0x23b40d28a570186)))) (q (q (q (w 0x285474f8eb10126 0x1b4441f41098062 0x23c42f586e111d2 0x199c16d840706aa) (w 0x217442d8a6312ae 0x1cac3938709186e 0x295c11080c30746 0x3a7c04988ed034a)) (q (w 0x42447282af0062 0x3ac450a81890446 0x10743b886608187 0x2b2c41f85eb024a) (w 0x23a4460889111e2 0x68c33e86cf0d9a 0x42447282af0186 0x884111872d0e4e))) (q (q (w 0x23b40d28a570312 0x285474f8eb10126 0x11bc51840318062 0x42611f85c08187) (w 0x284c056832d05b2 0xe6470a8ea90016 0x69674f8eb1142a 0x23ac50a862d0185)) (q (w 0x3ac404988ed0c5e 0x64c6b740c39d3e 0x1704286c00b0783 0xb4c4d08e130476) (w 0xf141e18403045e 0xa1c3138eb10312 0x68a28ace9f142a 0xb6403b814f0d92))))) (q (q (q (q (w 0x2c19685c1047e 0xc7c03183031426 0xe6470a839d1d52 0x28c431380c30a2a) (w 0x18b431788eb050e 0x24c4768a151d3e 0x42400540c39d62 0x1dc16c869f00c6)) (q (w 0x28e452d845d0946 0x199c19681a31052 0xbf43db822f18ba 0x1cb439382db05ee) (w 0x3ac404988ed0e06 0x239474f80c30062 0x28541ce8e150732 0x62411182ae8213))) (q (q (w 0x17ea0a7ceb1142a 0x62411180b300b6 0x1a7c16a82d3004a 0x285474f8ea9078a) (w 0xabe3818eb10126 0x3ac415784030211 0x12ca084ca150312 0x170416c8a690bc6)) (q (w 0xcb423980a70ffe 0x8bc1cc839d034a 0xbdc17e84030d3e 0x3ac40498e9f0312) (w 0xf042e041a5942a 0x1a7c117800b1c26 0xb541e283c3015a 0x4240d283451d52)))) (w 0x24c50a8e9f0e06 0x2b428641099d62 0x3a7c50a834505aa 0x34b)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(24,86869807718461),(25,516155),(26,62569401380916734968578186),(30,954875282531164297),(42,126033247002113479417102347),(52,62678001901639),(53,62129454243926),(57,544755278406032920444406988938),(61,13208386729564038815782),(63,129206509060238),(73,132504104452159),(91,927837191354318991),(92,117658348617879),(93,9150454358653925695640),(97,86869808095295),(99,8744810635517526139046),(100,869292046606278735),(113,515043509127709532471063355532),(124,544757696257681158551681302668),(125,121508115734677),(132,1058439381524652095),(134,846779546229465235),(139,111063292403859),(155,968358042658816138),(159,114852565094406983399596124),(161,37781330205425513064038426),(162,106113476567103),(166,5517293305408403032455648127361038),(167,86866855059519),(169,9298194954321929101383),(172,106115490054289),(174,14563156031),(180,66801121396443998319747208),(196,12550668351),(206,76473413397078220452782240),(208,136347831410803),(209,136355683213429),(210,8966049961714140823615),(212,15637995687),(216,116560246309013),(219,121508719665298),(223,1892466),(238,69521130766643865874161798),(239,9003105606939358675099),(255,716158662750707862),(256,113810124972060),(266,869297544769020057),(275,222104838832168),(307,299606879753503323454850826265),(316,17531121683048928624328710),(334,517290344743235863483545633632387133505593),(358,2361439975203838165016),(360,788223404620783751),(378,33851841631294956146851856),(415,8929070907372690718783),(418,932347939015483531),(425,83570534375447),(435,9298276032309361516649),(443,136352328261805),(444,8855410050012246818960),(446,136351858401432),(456,1139544311555858619),(459,34803401700232477009281999742426649716815707643918),(471,8707921672960638042284),(499,1765436345381347334),(502,1139516820946149533),(503,7464243684577268257338904820482096),(519,222656742391880),(545,70729023428980979902275750),(547,1103480874954039442),(559,113643749955257346237980728),(560,8486479672687170502817),(562,3911052058430999183366),(576,1053944579802652841),(579,1085481323139948679),(588,1067447680156934282),(631,96217938968721),(654,134706416558269),(669,74962403881183750097879218),(672,109411608748178),(680,7933045819780329840787),(684,133604823875718),(704,418880949934686236),(712,14832697501),(749,8892380109248801398926),(750,932341339932188806),(758,936862533691826311),(778,13355992207350704087117),(798,14610325769466728251436),(833,932356185352691847),(847,9298240006267967209642),(852,1058460275534053515),(863,9335151511563211866284),(866,76473413581726355199271084),(887,76473745654662473696542925),(898,1495896755160894178229074987269387878306561567383227981872),(899,927847637990105169),(919,1909596618937319486),(926,213856219643910),(927,8486466158039661658246),(928,216055242899462),(929,218254266155014),(930,213308745809960),(931,220457719136328),(932,222652312666118),(933,224851335921670),(934,224853617901608),(935,14228791441),(936,309519165923712737481087778833),(937,3514655),(938,3547451),(939,1860057023036244030),(940,218256548134952),(943,79170139185167),(944,3547409),(946,626471412470831097305934168220),(947,3449113),(948,8671005660219421343883),(949,3547417),(953,3547421),(954,3383583),(958,869293696008708268),(959,1292603469987561534),(960,1945625415956283454),(961,216057524879400),(962,3187043),(963,220455571390504),(964,3186983),(965,139104060186811),(966,3186987),(968,218258695880776),(969,32038452888361113923944458),(970,164378196393990),(971,11843088944889862635534),(972,11179276407203336634410),(973,3481903),(974,2744623),(975,3547439),(976,113809252556943),(977,3186995),(981,1058449279075877039),(983,3383611),(984,2580783),(985,2474721399035485505931348510367770),(986,932333094467453063),(988,1139543211641372845),(993,2596381181641910286021285139103758),(994,3547457),(995,3285347),(996,3099395317538511470598),(997,3285353),(998,106115288629401),(999,118761014698143),(1000,224306009833544),(1001,179771359182854),(1002,136355885244595),(1003,62871780364736984255660168),(1006,130307833077937),(1007,3023183),(1008,1117024664621293736),(1010,3481935),(1011,3514703),(1014,56831271426891515185405812996840218694),(1015,120960171851915),(1017,3449175),(1019,3514711),(1021,1139543212648317130),(1022,94905289007684416478355482),(1024,302083665936084429574922018841),(1025,623996742093032377856596467912),(1027,316946806196426614562297086022),(1028,3449191),(1029,3481959),(1032,623996742093032377856596476104),(1034,198463056855046),(1035,3023211),(1036,102816283967647),(1038,3481963),(1043,930969599633468175431185702961),(1046,96768768532615),(1047,139104597278781),(1048,792320313167227029267520159773),(1051,14161436786),(1052,3416435),(1053,3449203),(1054,1121502422705234089),(1055,136353804386393),(1057,36573880323514957748928556),(1060,7932816108707785031814),(1061,963853893275631759),(1064,1053937981860438171),(1065,1053958323832209555),(1067,1715941834960388158),(1068,1445725857318158398),(1072,316949525762836250486066511904),(1073,316950433490448338457727828030),(1074,124524082349806706056069180),(1075,1891582220427837502),(1076,2596457951153642103677663677235248),(1077,1927611017446801470),(1078,132504104632497),(1087,963883579619401744),(1108,9297942725251046023214),(1130,864786795631353905),(1164,9298248997517256466510),(1170,65977879126102),(1188,14832836817),(1189,113813011112078),(1190,91276186993368266130579473),(1191,3383655),(1192,2629919),(1193,309519769906939643234810593309),(1194,86745150216600577596850208),(1195,3449209),(1196,3088705),(1197,3088753),(1198,96718234961208694821617681),(1199,3383599),(1200,58337644507935618977054880),(1201,3088671),(1202,13872496542763753201752),(1203,869297544769216672),(1204,101716906614955),(1205,76473708765689468830515373),(1206,3568463634076590026979136837455786167075536928),(1207,316947410622438425180156444710),(1208,302093943871829718097587798078),(1209,129207381934287),(1210,119311240405195),(1211,977397681265098894),(1212,1099011915446370482),(1213,1661898639431942206),(1214,5801299030925686047474715008950298),(1215,3547423),(1216,37480722275684918531293224),(1217,1058448728514674830),(1218,2535581007247054731934273276076046),(1219,792320314938127972791786790944),(1220,2482463),(1221,8855139778499468304443),(1222,932333094467477639),(1223,12886425663),(1224,91277847263391892245962766),(1225,1094477525801844870),(1226,1058442681200779430),(1227,4206091864026900660242),(1228,1035945575999725773),(1229,1135043461982617785),(1230,309521583996834513706558095408),(1231,72846340956976084891861126),(1232,1062978716488294539),(1233,91579599102934788543299598),(1234,102266997989522),(1235,139104596893867),(1236,2629947),(1237,106113543618702),(1238,121508920787008),(1239,1139543212648366288),(1240,14765260954),(1241,2596381181642057859973874815516686),(1242,12416393279),(1243,114362699481241),(1244,1121529363894575318),(1245,842269349062525062),(1246,132505648357536),(1247,720663361889706070),(1248,716152614698401838),(1249,87420771614766),(1250,96718788228420168709439520),(1251,132505648308384),(1252,139101174472872),(1253,115154906977544363202510880),(1254,21270183513565901463928217454940258333),(1255,3416379),(1256,2580767),(1257,76169447916704787734986908),(1258,3099395317540793450536),(1259,116562259992780),(1260,139102718124192),(1261,1040449725382910154),(1262,14832771279),(1263,139102113759385),(1264,16980353224),(1265,9298240007366338158752),(1266,1139531664957218976),(1267,139102114128026),(1268,16979853466),(1269,235228254575038016285747322894),(1270,1094490721820598415),(1272,139102114029721),(1273,120960171901081),(1274,16980476092),(1275,10671579270),(1276,299616551602750575809202159648),(1277,1139530016965148832),(1278,2810143),(1279,1906764406486890646808698917437462),(1280,3383639),(1282,1139516820342284448),(1283,3416445),(1284,130304208887976),(1285,869298644482138287),(1286,932347937941610635),(1287,87971198894158),(1288,869298644482203801),(1289,106114953126063),(1290,12483543103),(1291,114852675792886374056296508),(1292,213310893555784),(1293,120956950569102),(1294,788217906391629963),(1295,10603733055),(1296,102815008759955),(1297,1058470170803527855),(1298,1139516821147631770),(1299,103366643826827),(1300,102815008776326),(1301,102815008735374),(1302,1058448728581857446),(1303,105562713473087),(1304,1062978718233223343),(1305,932341340804694166),(1306,1085473625686343855),(1307,74962034928279081035645045),(1308,3383631),(1309,121510061637744),(1310,9335174032310597918936),(1311,136352327802993),(1312,2744607),(1313,279798327746256742143903350801),(1314,1085473625686253728),(1315,1139543209829310624),(1316,7822356349788219818144),(1317,217903743633626957657296543758),(1318,1058452027854921882),(1319,120960373612683),(1320,1134992872366907451),(1321,8486340029205837258813),(1322,232747236229651964539936358414),(1324,9150670557827942449320),(1326,8486340030308973068315),(1327,316949525762822723192563613710),(1328,132505715417264),(1329,3481969),(1330,76473708761179823231574216),(1331,1139539913106604205),(1333,13892722721),(1334,9335043399330544484504),(1335,3383659),(1336,309521584070648513799190675530),(1337,87421577535639),(1338,1040445877024571527),(1339,279798327893830694733579763729),(1340,792320313167227027617648738321),(1341,13557252179),(1342,10335445067),(1343,8892393620597305336007),(1344,1089974476467503274),(1345,34156139369243293977493518),(1346,623994626140594960057253593254),(1347,9298244509318241452204),(1348,76171219020309195453202601),(1349,1906742119637174596216205915406350),(1350,623996742093032377854448730280),(1351,1053957775351300234),(1352,968376735967305887),(1353,7084382987553988771984),(1354,126456253759655),(1355,87421577412742),(1356,932332543839166602),(1357,309517654766519300482801418300),(1358,118211661627592),(1359,968387732895285383),(1360,7933032307878446350474),(1361,9298010295746184970396),(1362,15200693644016407478328),(1363,14429339750),(1364,14905532195049333653533),(1365,102816753819802),(1366,14765260889),(1367,968376734960574606),(1368,2039894),(1369,1139547611231781052),(1370,21270122547481245141431125732409737242),(1371,70729060331475776753057935),(1372,8633918497494601515146),(1373,869296994677686418),(1374,1918659564040838266886),(1375,32340684347767820887670790),(1376,8634044613675988443274),(1377,91277847263391892178780174),(1378,136354878636147),(1379,8053899350),(1380,1761394),(1381,933974),(1382,316932297315451575566866841614),(1383,2535566148339252432687478650052622),(1384,117657945956491),(1385,3121521),(1386,7895922620561037049995),(1387,13356040359),(1388,936862532081139847),(1389,963884130382315659),(1390,111830250549877308759097394),(1391,103366643826731),(1392,8633913992245169733770),(1393,21270122547481245141431124632495456282),(1394,309513724207903388917081309210),(1395,76171218835662161023672476),(1396,9150422825756194070571),(1397,120960373448863),(1398,115460197793931),(1399,132505379938511),(1400,1135036313143730330),(1401,869297544769167533),(1402,129207784136843),(1403,129206509420686),(1404,129207784038539),(1405,113643749955255696299327544),(1406,1139543212648317098),(1407,1058448728581857422),(1408,6490997537324055910326588313894944),(1409,1139544862318485724),(1410,9298249016208954138736),(1411,96217938935951),(1412,94018982895755),(1413,2040035),(1414,139102315430088),(1415,995413729310138510),(1416,118211057508499),(1417,1117027414004408500),(1418,7969930299079226622057),(1419,120960373448851),(1420,1139528917117419659),(1421,139104060407989),(1422,1139531663749259406),(1423,103915594293390),(1424,96218677321870),(1425,1035924132972388494),(1426,136355885252787),(1427,788221204657979531),(1428,8633913992245169840270),(1429,9335169527061367455956),(1430,139104597278829),(1431,3416427),(1432,968384981230633102),(1433,1139544312227004627),(1434,103916332540050),(1435,1103514963975757970),(1436,1085481323139809415),(1437,134706416214162),(1438,9298244509318241714380),(1439,716156463526002822),(1440,87421443301514),(1441,139102985756733),(1442,316949525762822738587605680170),(1443,1085497268072218825),(1444,9150688575525389566132),(1445,106113543651478),(1446,8929278042715825545322),(1447,14497210528),(1448,132505916866767),(1449,129206710821018),(1450,65591900464948588764602508),(1451,1139544860908855483),(1452,1080959577744744497),(1453,113643491624267574021652505),(1454,1080943079768596527),(1455,113643491664804369251631160),(1456,14020088508102268911676),(1457,932336942758183047),(1459,133605092835482),(1460,13577366650333239574576),(1461,1040449725315760270),(1462,14832836808),(1463,7084252354570109820987),(1464,121510599155912),(1465,936862535503962271),(1466,968388282987135177),(1467,8855301946026721869968),(1468,9150670557827942711496),(1469,134704738697416),(1470,119311441756364),(1471,14564384972),(1472,7084401006900703273116),(1473,120960239001757),(1474,132506990534832),(1475,16711885004),(1476,995414828620832910),(1477,1121530462130864233),(1478,74962330094208554771202214),(1479,133053592002706),(1480,8929066403223441719442),(1481,1089973925570625682),(1482,1094478076094881962),(1483,1810632),(1484,7084351449708924215325),(1485,113643749955257344492765209),(1486,129206710386827),(1487,9335151511563212128465),(1488,76473561182725833756418252),(1489,9335151511563212128460),(1490,7895922620560634396806),(1491,14228791503),(1493,132505044336838),(1494,106115020226720),(1495,8855306449626147848336),(1496,136355885326525),(1497,102816753819818),(1498,9150454358654194024600),(1499,16174973137),(1500,115462278439051),(1501,1117010369090683032),(1502,869282699684241550),(1503,132503232192687),(1504,14362984543),(1505,869297544030929050),(1506,14765596832),(1507,139104060383445),(1508,120960843423946),(1509,1080981572138434655),(1511,87421510361227),(1512,139103993176218),(1513,792729753094414482),(1514,129206576603334),(1515,16980541628),(1516,79167991570447),(1517,95667175546895),(1518,304559849242337851056201089046),(1519,14094540954),(1520,6973675491067398676618),(1521,86441406115155582617075737),(1522,120960037953681),(1523,37783396492988639521259576),(1524,693282995252667918627511648273),(1525,1859799),(1526,15089999637986056503336),(1527,1139544860908822701),(1528,1053963273178300620),(1530,96718677547956825762299933),(1531,8117288055794293702795),(1532,1080982672120594589),(1533,1135037413930541228),(1534,103366643826847),(1535,1085497268139204777),(1536,13356005721448725102666),(1537,1121528813870252208),(1538,14564294809),(1539,62480206769714182103696266515259326489),(1540,9298244509318241820880),(1541,134702725243050),(1542,86441664356061815668711446),(1543,5756068777307792465944),(1544,114363102093451),(1545,139103993348301),(1546,87971601817742),(1547,299607786669183913019509448718),(1549,1873567821918355518),(1550,8670987639222433071242),(1551,316949525762822738587605680154),(1552,316949525762822738037245820954),(1553,114363102478471),(1554,1085481872358973600),(1555,132505044336775),(1556,1099002567986659442),(1557,106115490054297),(1558,8486466158589753508040),(1559,136903963369680),(1560,15906570445),(1561,130306625142984),(1562,13208413754460270772294),(1564,53174231429467041638035674255289860128),(1565,8671005660219757420744),(1566,15772303565),(1567,139104597410005),(1568,139104530301141),(1569,14295892128),(1570,129206912172239),(1571,139104060244156),(1572,139104597409992),(1573,851282595832750218),(1574,98416425255046),(1575,1121528814205984976),(1576,86441110967250403264249873),(1578,120960238985361),(1579,13758603409),(1580,1053937981860438159),(1581,1761382),(1582,309520072839564486373655674928),(1583,11843386222601269084216),(1584,299615645461891771489036132384),(1585,186368428949510),(1586,279798327893830694183488397329),(1587,1139540462862344379),(1588,14764630043),(1589,120960373629133),(1590,316949525762822723192563646486),(1591,14056995507048637333584),(1592,198094285153421643450671120401),(1594,130870942632534542473691168),(1595,136902151184556),(1596,132505111232621),(1597,69521130771167260804972683),(1598,2596428236361126785952045410631750),(1599,139102516641946),(1600,1139544860908806301),(1602,9298240006267967611082),(1603,76171292834334579537576138),(1604,9298240006267967496396),(1605,130873193419039960562270240),(1606,127242910898690179501121561),(1607,511837854100917207715080482525877593636896),(1608,6957492958207785945055953966006304),(1609,129207381909658),(1610,87421443252359),(1611,936862535503724682),(1612,86441406115155032525709329),(1613,106115557032093),(1614,9297942706013082640430),(1615,37783101318056363772248104),(1616,1020120928945452853645913292880),(1617,72542670448848202592682128),(1619,2535600817008061553569215545606169),(1620,1085473625619144864),(1621,37783101309060161110409278),(1622,76473745650166570851860680),(1623,13556752411),(1624,14764564507),(1625,1139547610761756872),(1626,2596428235151315392007592103772192),(1627,2596428235151315392007591835336736),(1629,1139543212648267957),(1630,7627077366491404415415201427030088),(1631,200664362090536),(1632,9335169527061367455961),(1633,940873120095352198418110701660),(1634,1085497266998477000),(1635,1085473625686147217),(1636,132506990485703),(1637,132506990485680),(1638,1085495067505336465),(1639,1094504467595583690),(1640,12322848430735546228806),(1641,1067481768373346442),(1642,74962403921718345767469234),(1643,116009685147786),(1644,132506923581645),(1645,827043686533885356516693344326),(1646,11879637135),(1647,96718677547955175890878481),(1648,129207381475467),(1649,129207381745803),(1650,1139516821147566234),(1651,76473524199153047258488986),(1652,1103515515208163498),(1653,103366643826845),(1654,1918668573440592896006),(1655,1139543212648243401),(1656,1121502421899878560),(1657,124524082079557739037982752),(1658,1089992070465749194),(1659,133056679297229),(1660,132505916833952),(1661,4612109392530448449568),(1663,132505916858528),(1664,968384434159108234),(1665,1135039612953878729),(1666,1139543212648112288),(1667,8634067131677480796298),(1668,73148646153821141134328012),(1669,15237587128864620396603),(1670,139100906021032),(1672,1139544862318362829),(1673,133055068405939),(1674,12618090908207934595091),(1675,1121502421899804825),(1676,1085496718383546573),(1677,792320315380849830561017430048),(1678,11806479192865622065184),(1679,284744042610167870445854998534),(1680,1139539913106481325),(1681,1139547609687875765),(1682,1139544862318100653),(1683,17531343052985563827470346),(1684,316949526574718189504146587710),(1686,1139547611365474472),(1687,1139543212648366292),(1688,2535603292888287698282355087573024),(1689,9298244509318174679241),(1692,15906521293),(1693,114912522731674),(1695,8929282598548698480847),(1696,1085497818096500936),(1697,932333094467485841),(1698,8486479672687237652682),(1699,129207180632271),(1700,8929215041255417438413),(1701,134705946730703),(1702,1089992070465708237),(1703,9335169527061300281544),(1704,1058470171206344843),(1705,1040445877025063113),(1706,14020088512500852293692),(1707,1842034374364004401),(1708,4206114382025037512722),(1709,102814740267142),(1710,133604220297363),(1711,9298244509318241714379),(1712,76171514199766512648708300),(1713,1085485721589465289),(1714,102266997989527),(1715,1139540462661107912),(1716,1139543212648243404),(1718,1085497268072095913),(1719,1094477525197996179),(1720,1801471740275482642),(1721,7261726632733512488302100442046562),(1723,120960574505107),(1724,9335169527061703000269),(1725,130306356682952),(1726,1080994218402029740),(1727,936862535436583047),(1728,2535600816705830098665558319235104),(1729,136905439781066),(1730,139104932724896),(1731,2089303614924388966931400096956433),(1732,1139544311153000629),(1733,1139544312226742453),(1734,130870721258093759498108954),(1735,8892375600151817486536),(1736,9335174030111305900217),(1737,136903761993935),(1738,139104395919567),(1739,1139544858761240749),(1741,106115557187752),(1742,106114953126033),(1743,1117024664621359281),(1744,37783396502006285545832488),(1745,111611974123661),(1747,693632412302975005),(1748,96768164479022),(1749,14430134386),(1750,87421443293326),(1751,87421577306235),(1752,85770296107069),(1753,136343804387353),(1754,1058448728716075162),(1755,131945757810705),(1756,121509792718909),(1757,940873120095352194018654511133),(1758,37783396483989687744757812),(1759,1058448728715903115),(1760,96718677800160054565314592),(1761,1747432393037717551),(1762,121510599188622),(1763,129205167022126),(1764,96718788228419618550841369),(1765,1819489987075645487),(1766,115462278439071),(1767,139104529899677),(1768,102816485294234),(1769,103366643761309),(1770,2039910),(1771,1085473624813813926),(1772,1049465718582927530),(1773,65591752850455355970519184),(1774,1139540462862295197),(1775,1058449279075868826),(1776,113809185431598),(1777,386274167704540609199871352857),(1778,932356186829086859),(1779,87421443268750),(1780,1040440927074992270),(1781,1035924132972314758),(1782,1139544860908757171),(1783,896312544523829383),(1784,79172421034033),(1785,14765605011),(1786,1139544860908757149),(1787,1085463728604979342),(1788,87421711761550),(1789,102815008792718),(1790,14564368538),(1791,936862535235526815),(1792,846779545021571226),(1793,120960171901073),(1794,869291496448458905),(1795,1094478076094660755),(1796,14832836761),(1797,139102986313901),(1798,128108541042822),(1799,130304678682797),(1800,869295894964723857),(1801,1040428282691272873),(1802,103366643761299),(1804,1085497266528559277),(1805,1067481769379864748),(1806,136905037275306),(1807,136355885244596),(1808,968388282986668167),(1809,139102315413658),(1810,1085481323207401670),(1811,181972664418344),(1813,13577871061738244931632),(1814,9335169526511208620205),(1815,15975159617400802197518),(1816,118208171499662),(1817,9298023808193931870364),(1818,9298023808193931911324),(1819,940873120095352198417707663405),(1820,118208238706835),(1821,18438037404183536125165574),(1822,2305148675174127072932790748060576705874537137533335314449),(1823,1089973925906169995),(1824,113813010727054),(1825,968361891486351495),(1826,96718788228419618215272465),(1827,96718234961208694821560337),(1828,8929093429219252453522),(1829,1135039063399309484),(1830,113256610586695),(1831,87971601694859),(1832,129207784562858),(1833,31131758528153741401669642),(1834,128646820257835),(1835,129206173646957),(1836,15385134060407697850418),(1837,15975159617400802197542),(1838,1085473625619234989),(1839,76171182131347188388020378),(1842,116009148244110),(1843,139101778206877),(1845,73147908202978552159813771),(1846,1089992620221554834),(1847,1049453076279795854),(1848,9298244509316563935374),(1849,995414278797525149),(1850,1040445877024710791),(1851,1139531665762648237),(1852,1085496717980590253),(1853,1121517268058628256),(1854,136903963304096),(1855,1049465171377447046),(1856,1035947225669755014),(1857,2454451367624075745539355601797145),(1858,15717511525130361974661126),(1859,129207784546474),(1860,927828394320977935),(1861,111225898279992691517685777),(1862,12886327359),(1863,10603716655),(1864,2596450515049671072808772833632278),(1865,15772262554),(1866,842261101920100502),(1867,7600896314770914394139),(1868,8855274911783164182555),(1869,1085496717980573866),(1870,133604824416456),(1871,11678236735),(1872,87971601784979),(1874,129756332163184),(1875,1062946274519146513),(1876,846779546095444138),(1877,111225898316026438285582384),(1878,103366643761311),(1880,12886196287),(1881,9335169527061300076717),(1882,9335169527061367193780),(1883,842272098110234792),(1885,1053969871657287846),(1887,8486466149785069477952),(1888,1094480267869478976),(1889,132506722140336),(1890,101716571013289),(1891,9335142475223274987690),(1892,74962293182682366792278184),(1893,1139539913509019818),(1894,1139539913509036205),(1895,842269349196808334),(1896,1139543212648366256),(1897,126456253702278),(1898,8486335536606225973407),(1900,8486290489063469334667),(1902,923341288442667156),(1903,833262699832221838),(1904,788217356300238983),(1905,1080981022584717456),(1906,968383331963191431),(1907,111611907031174),(1908,9298248963432396005392),(1909,133596501893191),(1910,8929066403773197533330),(1911,95668317446207),(1912,126449676312647),(1913,626471413208682846405227020459),(1914,111225640025577860217970735),(1915,139100771664029),(1916,833264898855501994),(1917,1378133375638200343),(1918,1053955573241077907),(1919,510087820035472765319348699283),(1921,133048088453219),(1922,1139516821147680944),(1923,7490215850328657715346),(1924,1139547610761617589),(1925,132505916866772),(1926,15237587128865493073982),(1927,1139544862318485692),(1928,2596413376847976002573060135976989),(1929,1085484072456257681),(1930,120960373448861),(1931,13355929156955920621615),(1932,129206240559238),(1933,15643415503983788671035),(1934,129206576603278),(1935,118761216024735),(1936,1139516820946280621),(1937,136349643120727),(1938,96768768655499),(1939,14765719633),(1940,76473561182725833286451372),(1941,941344690761965702),(1943,132504641339545),(1944,1085482419764977679),(1945,128104850071694),(1946,9298280541963685331113),(1947,136902151209113),(1948,747747521831483638900700078094),(1949,842274846687944858),(1950,6936818041062713122950),(1951,14094123101),(1952,1103511113872875695),(1953,918845935957803149),(1954,85765866643483),(1955,10738704538),(1956,119311441731791),(1957,990911229463224480),(1958,118211460300960),(1959,7822360836893427728552),(1960,113252852031503),(1961,113259361722383),(1962,14832836823),(1963,121510598271055),(1964,626468994619191868047584755868),(1965,1080994218401956011),(1967,74055672474342751537840206),(1968,15235178663),(1969,9150454358104169881752),(1970,837756402579759239),(1971,2535603292888287698282354818940957),(1972,343035532881949172007436824871834881359901),(1978,933990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573951,get4 s2573951 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573951 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2852157cf0311d5 0x11742bc43c18326 0x28542bd8b1688e7 0x29bc2398c008a1b) (w 0x42c2868b6110aa 0x69415783c10742 0x23ac018809311da 0xb54056800b0212)) (q (w 0x8bc70988e9068a 0x285475883c50786 0x2b40058e151d3e 0x3a7c50a834505aa) (w 0x5160a28eb0834b 0x43c089800d0f91 0x6b40d5800b00ce 0x38541ce816d1822))) (q (q (w 0x198c25d8445098e 0x21743b98a630cce 0xc43938b6110be 0x100c16d810911d6) (w 0x884448830310ee 0x30c0d281451156 0x3a7c0f4809311da 0xd1650a81891d62)) (q (w 0x12e425d870518b9 0x2b416c802d096e 0x302c19681950016 0x15ec70a8399073a) (w 0xc404988ed068a 0x101416d81090186 0x8bc50a81890806 0x3a7c75882fd05ee)))) (q (q (q (w 0xf1c6e941a5834a 0x3a121a2ceb1142a 0x2c0878111001a 0x5b40ca81ad0356) (w 0x6240f48e15073a 0x44474243c1942a 0x11160d681ab021e 0x1fcc4be8c690a61)) (q (w 0x12943f487e312fe 0x49443b80830e5a 0x552286c89111ce 0x217c1ad81110ed6) (w 0x23c441f870b072e 0x23a436686c90346 0x239c092850d083a 0x23b40f4872b0e4e))) (q (q (w 0x23ac06180310126 0x884448814f0212 0x62411188770106 0x6944728eb1142a) (w 0xd14455857d0af6 0x17ac63741119182 0x1b2c0d188f10e16 0x44436888e90d9e)) (q (w 0x24c476872b0e4e 0x23940a780c30062 0x23c2088ceb1034a 0x107403543978d96) (w 0xf046cd8e1311d2 0x199c33082db05e2 0x1dcc51c8a63094a 0x2d8442f885510ba))))) (q (q (q (q (w 0x21dc44880830222 0x1cb439382230442 0x23b450a81891d3e 0x30c0188eb10126) (w 0x23940a7810911d6 0x23041a288ab034a 0x1a9c36b8e3c80d7 0xb6c2038c7711e2)) (q (w 0x42639386670cc2 0x15b429c8b870a75 0x29d461184b708ce 0x16bc0c9800b015a) (w 0x12ec14382850af6 0x1314472806b072a 0x28540c4822310ee 0x3a7c758809311da))) (q (q (w 0x1f44091874a8223 0x19c0878113039a 0x1dcc0d681ab017e 0x13245b0885f12fe) (w 0x3d7c2b240bf898e 0x1af400586cf015a 0x16bc37285190326 0xe4c05f857b0222)) (q (w 0x7a4381872d02da 0xa1c47582850062 0x22ac4608e9f00d6 0x12ec1108891043a) (w 0x88c43b84c511ca 0x24c4768a150312 0x323440d410f9d62 0x13ac29a861911ce)))) (q (q (q (w 0x15142ba857308ba 0x1cb4395857b0b5e 0xa1c47582690186 0x22444608e9f00d6) (w 0x28540c484bb0442 0x239a088c10f1d62 0x106429e84eb0a62 0x186422e84b10af2)) (q (w 0x21540e48a0114de 0x43c0888b61017e 0x1cac25d84c511ca 0x24c47681e90e5a) (w 0x23ac13480c30062 0x230474f806b050e 0x88c43b821d1156 0x62475882211122))) (q (q (w 0x375441f40bf942a 0x1cb4298852d0b8e 0x2f40e6410f91ce 0x29ec08740bd835a) (w 0x224446088e7024a 0x28540c48eb10442 0x23a45b382ae821f 0x198422e810f0da2)) (q (w 0x29bc53186170c32 0x2d8442a885d1402 0x24c476872b0e4e 0x23ac13480c30062) (w 0x3ac474f806b050e 0x68a087c0bf142a 0x1c2c2b984fd0d96 0x1864537803110aa)))))) (q (q (q (q (q (w 0x43c2bd857508ba 0xa1c475872b04d2 0x30c74f8a1500d6 0x1a8c47741118e4e) (w 0x20fc3e886c70e9a 0x494298852d087e 0xbc4175811111ce 0x20a442a86670e16)) (q (w 0x186440d8a6f0fe6 0x15d42b9845d09d6 0x43c2bd857f0afa 0x23b4396872b0e4e) (w 0x9a406180310126 0x3a7c035828711d6 0x21dc10e88ab1182 0x3ac411088910446))) (q (q (w 0x43e05f8a150312 0xb6c30b881716d1 0x31dc4748407055e 0x24c476872b0d92) (w 0x23ac13f82690186 0x2fc7588e9f050e 0x1ac50a810f0726 0x25fc03b81cc8223)) (q (w 0x8fc42f82db05ae 0x68c369870b18ba 0x1cb439587270222 0x24c47681e91d3e) (w 0x5b405f80c30062 0x22440928525021e 0x28540c48eb10442 0x1a6c4bc41119182)))) (q (q (q (w 0x281c296870b09d6 0x1984414882b1402 0x23a4478883f0bd6 0x1c9c08886cd0d8e) (w 0x24c476872d0e56 0x2fc14380c30062 0x22440928525072a 0x23040c48eb10442)) (q (w 0xa1408781930016 0x44650a8e9f00d6 0x1dcc53180bd0ccd 0x2d8442f885d12fe) (w 0x1c2a05ec72d0e4e 0x255c41488550212 0xabc30b881b14de 0x1c9c2bf857d0d9e))) (q (q (w 0xc404988ed0e56 0x23ac13f82690186 0x88c43b821d1156 0x2fc0c482211122) (w 0x239c36888e90726 0xa1c0878eb10222 0x42674f8a1500d6 0x298c22282f10ccd)) (q (w 0x217c42e81230ee6 0x5b40848b61017a 0x21dc44880bf021e 0x87411182211156) (w 0x6240f487271182 0xc4758809311da 0x1ac14388eb0186 0x15d2018ce9f142a))))) (q (q (q (q (w 0x11d45dc406b830e 0x2fe5698b68817b 0x298c5b440c396c2 0x43e04c82d88213) (w 0x1c6a088c22d0d89 0xdec208834d1eb6 0x1b02089c2630c1a 0x53e35f8eb51afa)) (q (w 0xb9443941a5869a 0x1bdc42b8d54835b 0xc445c241c98e62 0xbae17e8e12855f) (w 0x1fb2178c19317a5 0x11bc6164345883a 0x16c412e81688783 0xbaa222c221081a))) (q (q (w 0x151c36e44c7850e 0x13263988c9f1b7a 0xdbc286c2210819 0x14742d486f48a2b) (w 0x151e5d98ef88a7b 0x2d9a2f1c3cb0735 0xbcc65a45f580ca 0x1cb439281fb0776)) (q (w 0x18265f7871c8bf7 0x101a35ec27f1c29 0x1e644c846c58622 0x1b5e019870104e6) (w 0x1bd2382c45d11c2 0x1934336875d970e 0x1b1469684070e36 0x2724362c4070616)))) (q (q (q (w 0xcc38087b28ee3 0x1e66380838a8ee7 0x1bd23d9c03311c1 0x19d433c87130b5a) (w 0x1dc4188860319e2 0x1dc66c886c58d8a 0xe623dbc6011891 0xf2438d47e38792)) (q (w 0x1ffe63b86c48fdb 0x1b1433a86f11a49 0x1dc43ff83d90616 0x1bfc37e88fa8d8b) (w 0x1dc672a88e08de3 0x14012829305a9 0x224409288e68fff 0x128a415c8c1102f))) (q (q (w 0x18623cec2c30f3a 0x1e0242bc62d08ba 0x136433c485b9cb6 0x217e2d28a8a90bb) (w 0x25e601987331e35 0x25f620e808f094d 0x307a4f7c20d0815 0xa0c7654a038066)) (q (w 0x296e01181e094af 0x2952534c2e307f1 0x2043e14a7b811e 0x33c01f4a8b85c2) (w 0x235448640cf88a6 0x26444754ad396ba 0x1cec39c893e96cb 0x2e162cd8c0496cf))))))) (q (q (q (q (q (q (w 0x15925d4c3030815 0xc242054bb98a32 0x2f3620e84a48613 0x21a25f7c20b136d) (w 0xb5a5f9c733098a 0x8440f14c198476 0xed61da8bec983f 0x3aa25f6c2871ded)) (q (w 0x11d43154c378562 0xb0c009823898a7 0x14c69340138582 0x324a62ecc010c2e) (w 0x1e240094c69830e 0x140458b40138e8a 0x31ce04d8a7498df 0x185a641c09d03c5))) (q (q (w 0x1be44344c8d903a 0x324e2378c2290d3 0x327e04a84710969 0x140434c86230af1) (w 0x32960bc873c8c47 0x18f265ac46f184d 0x32344bc463d8eb2 0x1e023acc6fb0c5e)) (q (w 0x11a43144cb99b1a 0x1914235862899fb 0x349626b85b49a1f 0x16d42d885970e9d) (w 0x34ae62b8c051a4f 0x34b626a820b0b69 0xb5269ac2f31d15 0x266269bc26905b6)))) (q (q (q (w 0x30145a74d3d8996 0x16146a44d6b8442 0x27440ea4d49882a 0x3b426bac0330716) (w 0xaac0dd4d7d8bfe 0x363660285b08377 0x38326c8cccb13c1 0x124c6024d99804a)) (q (w 0x374e5d385ae9b4b 0x3b0a285c50b0d55 0x156c2d846ab8c02 0x146c0e24e1799f2) (w 0x16cc2ae874e9c53 0x32ec1ef4e3d8b62 0x396e356871c9cab 0x1202730c36b1855))) (q (q (w 0x3812731c2631da2 0x1cdc22f42098412 0x1dfe3bf8c509c0b 0x173c2e984410bf1) (w 0x298424b84169cd3 0xc5442e4ea38cee 0x32960bb8ca49d5f 0xdb42044eb98e8a)) (q (w 0xcc1398b449d7b 0x3b2e5c389c6968b 0x2e1a76bcb870b69 0x3b6e2d985b50b36) (w 0x1a1277bc7850b75 0x1d22285c6810a16 0x1c7277cc08b010e 0x190c33b4f018d5e))))) (q (q (q (q (w 0x83c27385b29e07 0x31562738c549e37 0x3a8a701c2231c05 0x36946604ea38a2e) (w 0x36962c385b30b62 0x16c2796c4d50cf1 0x26241614f5d93c2 0x2be40308e409313)) (q (w 0x137c7894f5f8c56 0x3c4e139838689bf 0x398a7b5c3490e35 0xd347b54e638602) (w 0x3db66658c469ed7 0x19e265fccbf0c81 0x12ca272c5fd09ca 0x20943204f6f88ba))) (q (q (w 0x2cbc30d4f7188fe 0x33ea7b9c5b91836 0xcc6854f7785c6 0x3de677c8dca9a17) (w 0x3aaa7bdc605082d 0x209e39c85eb104e 0x27827becb870b61 0x87c71e4f7f89c6)) (q (w 0x8140c089b09c7b 0x26443d887989f03 0x4243e047b184e6 0x22ec34e88be8213) (w 0x3e0e13f8a869177 0x23ba7c2c5ff10b9 0xa941f24f879326 0x5ea7c4c39b0742)))) (q (q (q (w 0xb5a0bdc7430eda 0x180c476476d815a 0xb8443b4f8b845e 0x3e3e20c84b29f1b) (w 0xfea5e9cbd311a5 0x29c5904f9185da 0x26ce04089b29f27 0x3e5637c86f7126d)) (q (w 0x234a7cbc6f711dd 0xa1c0874f999d9e 0x3e6e05682d8821f 0xfa4d9c2e11365) (w 0xc44794f9d88b2 0x3e8619688ee9f3f 0x297a7d1c6f911e5 0xc4c33c4fa58106))) (q (q (w 0x23027d3c4d90c06 0x36cc4484f519ea2 0x3ea604781d29b67 0xb8c4304fab824a) (w 0x33f63248cfc9f5b 0x1d8a7d7c97b0cd1 0x3852096c12d0e82 0x1d0619a80090522)) (q (w 0x1d8e1cc8a270521 0x289e17080851599 0xfe23dcc3cf0f71 0x18846694fb19f1a) (w 0x21443d4cd380ca 0xeec4a04fb3920a 0x1cf44104fb59172 0x3ee6321871e9f6f)))))) (q (q (q (q (q (w 0x3db2574cae91271 0xea44384f6d8c86 0x3e161898f849f77 0xe6a7d6c73b1f59) (w 0x18bc48b4fbd865a 0x25240de4917922a 0x19d41588a869f7f 0xda43a487ac9f83)) (q (w 0x17e640a85f886d3 0x313a3d6c4ed0f91 0xf644b54fc38c9a 0x3f1e37e893a9f8b) (w 0x23827e4ca110819 0x117c4804fcb8e02 0x23aa22fc8f911fa 0xf5435f4fcb9f96))) (q (q (w 0x6b44664fcd845a 0x3f3e37d88fa835b 0x3f4638086f91205 0x23427e4cfc90815) (w 0xc6a465c8cb0df2 0x31427e9c22b045a 0x6243d94fd582e6 0x3f6637d88f29faf)) (q (w 0x23827a2cf4511c1 0x190c6b64fd99fb2 0x3f762f5889a9fb7 0x3f7e44b8e9717c5) (w 0x3f3a48bc9171239 0x8646634fcf9fa2 0x331e1168fc48433 0x1da27e2c643075d)))) (q (q (q (w 0x3f1c4a24fe195f2 0x1a5c64249459f2a 0x24ea7cac5750af2 0x6ea7e3cfd11f9e) (w 0x2a920ddc3d7080a 0x365c35f4aa58eae 0x3f3e2f58aa49b2f 0x2fc2217c42f12ed)) (q (w 0x1c7c36086510a26 0x17fc5434fd18e3a 0x3f96156831a9fc7 0x25ee172897b1d15) (w 0x2d327d7c5eb1f5d 0x18bc4314b4d8c5e 0x268e4d182c29fcf 0x393a584cb090519))) (q (q (w 0xf5c52240918122 0x393e05281e6948b 0x33a159c2b30931 0xadc56940cf803a) (w 0xe2601983888933 0xe321c5c0330715 0xcc1c3438d8066 0x26460198990870f)) (q (w 0x2f323ccc0330f31 0xd240884ad38b42 0x2f3639d8d348223 0x432663c6c5198d) (w 0x16844be410d8206 0x29ee2d28a7a92fb 0x261a222c36f0889 0x1cdc75549878e76))))) (q (q (q (q (w 0x1ec601987b09a6b 0x3c4a53cc3e914f1 0x1bec6dd4eab8e02 0x2e862ca8ba09b77) (w 0xde24b5c22d12d5 0xcc4c243798a1e 0x1c063808b44930b 0x34aa355c4130d55)) (q (w 0x16847d542138426 0x26ce0fa89b2968b 0x3082545c1f51515 0x3bbc74f4c218066) (w 0x2d960198b649a57 0x32e2748c5a51d21 0x15ac1ce4cb98066 0x3c460198f109e27))) (q (q (w 0xfba3bfc5a50efd 0x24c75843ef8e62 0x2ef61088bbc9f57 0x3aaa4c3c3e9130d) (w 0x1abc5d04eab8066 0x2d161f88b449743 0x21a27f4cd2b0311 0xfc474848698e66)) (q (w 0x2fce37c8bf29d23 0xd127b9c6fd1ee5 0x105468343458b42 0x144654785030a22) (w 0x24fc4918b051735 0x281c09f4d07913e 0x3fb62c385ae9fd7 0x310e2da8c430ac9)))) (q (q (q (w 0x4fa7f7cbbb09d2 0x38a42d840bf817e 0x7c4438413f8b2e 0x303e607888e8b2f) (w 0x38a646881eb117d 0x3fc62d9897519e9 0x16d27f9c1eb1819 0x7ac2cb4ff5980a)) (q (w 0x157467c4597981e 0x13145694ff78b62 0x261626289849ff3 0x38e2da8b5501c5) (w 0x248649085491139 0x25925aac5870b65 0x35c24adcd3512b6 0xa7436f49658006))) (q (q (w 0x3fee6f9800a9ae3 0x3cae2da8f2b02d5 0x28d45738ec91519 0x1bdc4a04ec9860a) (w 0x18a416584b49ffb 0x261617289849fff 0xe22800c4fd0add 0x40161d9900382e6)) (q (w 0x3a8a803c1731485 0x40262da85b3062a 0x160c2c28d03082d 0x40360b68e22a017) (w 0x303c45381f710e5 0x110c16945978b2e 0x10963e984248887 0x10323e9cfdf118d)))))))) (q (q (q (q (q (q (q (w 0x161c2b74c0f85fa 0xc261ec83089fbf 0x16cc20587dd0e3d 0x3182807c59d07b6) (w 0x12ec7c7501186c2 0x40562378df2a027 0x405e2378c851be5 0x2b320bfc17f1c01)) (q (w 0xe841cd82690746 0x406e2378c1ca033 0x15ca629c28918a5 0x112421c501d8b26) (w 0xfa442c8a78a03f 0x3e461af8f9090b3 0x25aa810ca65082d 0x3f167e28afd054a))) (q (q (w 0x408e20a84cd2041 0x25b2812c2770715 0x36424b6c7570f76 0xd1c6f64d918e2e) (w 0x3afe75f89049bdb 0x265a813caef0961 0x16c39f4997852e 0x119c2b8502980c6)) (q (w 0x13ce27987aca057 0x2ad23d6c4d9193d 0x2ad6394872d0e4a 0x2e1a64fc6090ec9) (w 0x3a0c49a502d88ce 0x24d649c892b113a 0x23f447c8e831125 0x251c74188a4a05f)))) (q (q (q (w 0x307421985c0a063 0x40ce002846f15ee 0x16ca807c21d201d 0x2f5a81ac589043a) (w 0xe4c5eb5037835e 0x40e6237862b1912 0x70a81dc3bb1b01 0x22a46c0503d830e)) (q (w 0x2ad281fc8db11be 0x19246244ab594a2 0x29447554c498822 0x1cb47b488ac9d57) (w 0x26a47554f698e52 0x22244a3890119be 0x393e0c78e4e9d57 0x3da67b48a511a61))) (q (q (w 0x1c942f58361196d 0x27842d750418e5a 0x25747dd8878a087 0x21546b8495d87ee) (w 0x206c53789571052 0x1c945388c010a96 0x16e431785eb0e52 0x240ca8e6a9037)) (q (w 0x8b41588fd094e3 0x2fc427b8b2b0caa 0xd847b44d718b0e 0x2f5a735c7290e5a) (w 0x330411682b11626 0x34fc32a4f698b0e 0x35242c38cc11ed2 0x35de0c58d769a7f))))) (q (q (q (q (w 0x33d27ddc18f0fdd 0x225a7e8c415091a 0x168448d50459d06 0x411448d4927924e) (w 0x2572822c5a11226 0x40824aec72d0e4a 0x13542aa854f0aa6 0x200c22a8d5ea08f)) (q (w 0x19da824cd4508de 0x6542ba504b97f6 0x27440e5446d88da 0x22c447b8e970ffa) (w 0x30442b84e97918e 0x30442ba504d88e2 0x2943544c1188e2 0x413e27f8b168d53))) (q (q (w 0x15ba653c72d194d 0x3302828cbf108ea 0x414e2aa8b7f0926 0x13dc5d350558b62) (w 0x23042d288e4a0af 0x1c944e5870a8b4b 0x2fc24e5c7290e5a 0x30c46b84c6b98d6)) (q (w 0x14d469c4d719656 0x1b2c5bf8cc120b3 0x35c65db8d70a0b7 0x41765bf85351879) (w 0x230282fc46716fd 0x12c22d1c8e70b46 0x169482f856f0a66 0x3fee6088ffaa0c3)))) (q (q (q (w 0x41862d190610b5d 0x23b4448904111d1 0x4f40148ae116b2 0x65c10e821711c6) (w 0x23a2831c10103d2 0x23bc44881a31036 0x206e47688eb11e6 0xb6c6d4506589aa)) (q (w 0x20a40e58b690102 0x300440f8a6f12fe 0x251c49c89251112 0x4194014893f119e) (w 0x4740808137027a 0x117425584a90a86 0x293c2b9856f02da 0x2dfc29284d70e5a))) (q (q (w 0x1b440f484bb0996 0x415c2d2906109aa 0x25ca09ec5a520c2 0x1b2c09e481fa0ae) (w 0x207c2658b7f0b62 0x195209ec5a520c2 0xf2463387dd0176 0x418c78a8137044a)) (q (w 0x1b442d884d70976 0x133c6228cad149e 0x40425584cb09aa 0x414c2b784a90a86) (w 0x4f45d384f70ae6 0x32b447885a520c2 0x4f45d384f7188a 0x418426584cf09aa)))))) (q (q (q (q (q (w 0x11c453841378b4a 0x4de09b85a2827b 0x4da40fc3551715 0x2e9a09bc5a30d9e) (w 0x13545c5c4cb1742 0x154c29c8a48a0af 0x366c76445398b52 0x292611180b1146a)) (q (w 0xd8400581311121 0x18140118a4911c6 0x159c2388d5f0a86 0x109c6b18bd5096e) (w 0xd5409b85890b0e 0x161420b85b50daa 0x2a764c1370b06 0x8c36a881b0aa2))) (q (q (w 0x11742b384710a86 0x105c21384b1096e 0x322436885518b06 0x3b245f585850b0e) (w 0x4dc2c186d10a72 0x181452445398b4a 0x206e2c485871812 0x4da1cbc539072d)) (q (w 0x6c21245399eaa 0x17342e7861b009e 0x25fc4a78a6f0396 0x3a436f884f108a) (w 0x23ac00581a30b72 0x230447988ef11d2 0x72e394872d0e4a 0x206c1be84051519)))) (q (q (q (w 0x72a212c1370b0e 0x7a41cb849b0a4a 0x10f436886cb0b6a 0x357c2f4807708ba) (w 0x8c08e858717aa 0x109c2b38543096e 0x105c6b184710a72 0x169409b85830b0a)) (q (w 0x34463c8a9a8397 0x4c421282251732 0x22f449c800b124a 0x8c62681cb128e) (w 0x11c46af85430c0a 0x12dc22e85670ad6 0x105c2138d6317aa 0x160c2c285870af6))) (q (q (w 0x14e42da85250b12 0x169436886cb026e 0x2fac64485508263 0x169436881310b0e) (w 0x72e09b85850a72 0xe8c1d9839b1201 0x24e42dc862f1536 0x251c45e8931127e)) (q (w 0x8c62681cb1286 0x159c2b584710a86 0x109c25884b708ba 0x1b440988c89082e) (w 0x169429c8beb0d96 0x160c2c285870af6 0x4c636781370b12 0x4c409b89dd0b49))))) (q (q (q (q (w 0x4de16580b08263 0x4122098c1310b45 0x72e2258bd51a66 0x4de6a881370c55) (w 0x21dc4698acf11c1 0x83c0f488f311d6 0xe5e098821111c6 0x24bc45a903b1265)) (q (w 0x23842628750884b 0x23cc47288eb10ee 0x2144c2453991da 0x222446e8901127e) (w 0x154648d89471272 0x83c0f481910a71 0x168e098821111c6 0x169617984c52081))) (q (q (w 0x23c447488771122 0x83c0f488ed11ca 0x206e098821111c6 0x240c46ec1911c01) (w 0x4c41d18a510776 0x2dfc27e8c3c924b 0x168a497c54f1a9e 0x2fc469c905b198a)) (q (w 0x14d42b985b30d9e 0x168c61e8b7c8b47 0x23922d1c5350a9e 0x4c22d1c5a31eae) (w 0x168c2d749439e3e 0x2e5c2d745a3972e 0x26162b481e0929f 0x292620a84f917e1)))) (q (q (q (w 0x411254dc2f31d05 0x168c5e04acf85e6 0x7e40fe88708b47 0x82c6d98bf496fb) (w 0x2e66098872d03d2 0x3ba44458f6710e1 0x150a63cc7290e5a 0x34ce09884310276)) (q (w 0x15d429981d90965 0x2db42d981310ade 0x14ce4a785a320be 0x24d455a902f1d55) (w 0xc7c59488d316b2 0x14ec21d802d2092 0x76447384b70d9a 0x7a42b9816d0322))) (q (q (w 0x844471820f040a 0x146428785a31a8e 0x4c42d9820b0aca 0x23ca49ac94f0a66) (w 0x35dc0054ab58346 0x1594287904d1cea 0x14cc09885b30416 0x1b4c2d18b97129e)) (q (w 0x24d65cb89350a66 0xd0c00584330a75 0x6440ec83df096e 0x2e8c711871d0c9e) (w 0x2f1c28785191aee 0x8442b284151a8e 0x16cc7dd82050416 0x168c09889350b0e))))))) (q (q (q (q (q (q (w 0x30a299c94f0a66 0x2c1450b40c385e6 0x168e49e89411f6a 0x34c249acc791111) (w 0x2a9c49983bb0d3a 0x1ca43968ac7116a 0x327446d493d8a4a 0x255c55a86de91b7)) (q (w 0x1cb439283fb0f7e 0x4c41058db303d2 0x22a446d8d30942f 0x2c8c50b82e111be) (w 0x76c005857900ca 0x4e409d853f03ae 0x36cc63c87290e5a 0x4c4102820f0416))) (q (q (w 0x2c1c09848a983d2 0x1f1453c8c3891b7 0x236c55a86df109e 0x22a42a184ff161e) (w 0x83c396872518f2 0x8141058db30af6 0x23c4427c1e90262 0x154c2f486cf089a)) (q (w 0x2bb400548a98da2 0x14fc0eb81db1646 0x237e09881390276 0x79c2a1818f1a01) (w 0x154c0988e31161e 0x28c56088da942f 0x4c446f8a1703b2 0x17ac5e6891691bf)))) (q (q (q (w 0x281c63c85a31a6a 0xfec3e08a630f7a 0x2d64478872d0e4a 0x3024367893d11be) (w 0x8140f48fed1152 0x4c41058db3041e 0x1b442bd894311c6 0x22a629985530b5e)) (q (w 0x14fc0eb8b9d0015 0x237e09881390276 0x15a4005842d0a85 0x245e2a981310316) (w 0x1c3c38483bb1175 0x23cc384c7290e4a 0xb6c1fd87bd140e 0x1134664899f0c5a))) (q (q (w 0x236c05484ff0a86 0x1c94629891703ce 0x1b442a984130e5a 0x8142bd820b1b66) (w 0x307245dc1e90262 0x236e0c8818f0ad6 0x10b400e8b15109d 0x236c0f38af9016a)) (q (w 0x1b3c5f586d1041e 0x16bc09888a911be 0x154c7f6894311c6 0xbcc820484f8a66) (w 0x24642d28b0491b7 0xe8c548839c9233 0x1ca43968d311cd6 0x16944a04a178262))))) (q (q (q (q (w 0x245c48c8a17123a 0x31e44278c531176 0x24f43678beb041e 0x7a41028db30da2) (w 0x82c44888a911be 0x238c2d7857b0262 0x14cc2a98fed1286 0x1284262893e8b4b)) (q (w 0x79c20c8cc900ee 0x11742b3856b0a86 0x281c387862d0c4a 0x2e643dd87bd1472) (w 0x251c44488bd0776 0x2fac46f85a51236 0x1c942d7857b1152 0x250c4718fed0e52))) (q (q (w 0x83c10285330aa6 0x63c67044a18262 0x154c25085b48b4b 0x2d6c47344a18a66) (w 0x2f02427c7bf12ae 0xaac03a44a18942 0x1c3c6de86e28557 0x1ef43df8a0712ae)) (q (w 0x27e45fa86a50d4e 0x1cb4392854903f2 0x188c6b746a78e52 0x22a646e81308c47) (w 0x16ba45dd045123d 0x76c2a188df8ace 0x154c09884b1096e 0x16d429984a1084e)))) (q (q (q (w 0xfda48bc5330aa6 0x7a43968725109e 0x224410888e31b66 0x17a46d881310416) (w 0x238c10289171812 0x213e09885870422 0x1aa40ec85590af1 0x1284243846f1e3a)) (q (w 0x23ca354c5330262 0x1aa62c386a9109e 0x3ed44598a9b1169 0x238c10281e90776) (w 0x23b2427c1310422 0x245c47388ab0d4e 0x8444718db3040a 0x4c410588910af6))) (q (q (w 0x213c43846a78d52 0x238c10782050776 0x245c35381310422 0x4c410588910d9a) (w 0x40c2353c5870d52 0x222c499894105e6 0x245c35486a71252 0x238c107820b03d2)) (q (w 0x161c36681310422 0x27b42b946a791e2 0x16bc225897703b2 0x128429984130d4e) (w 0x248437046a78262 0x1c943848b4d0c5e 0x1c261dd8b608d53 0x23cc35488bd1272)))))) (q (q (q (q (q (w 0x1efc50389571a0e 0x340c5ac83fb0f7a 0x1c942148bd51bfe 0x245c25085330e5a) (w 0x36cc107820503d2 0x161c2bd821111c6 0x1a9c36981310416 0x34fc1cb46a9922e)) (q (w 0x33742b98a6110a6 0x170c22a85e70016 0x76405280ab00ee 0x4c4209844b12ee) (w 0x112c5ea8dff0da6 0x14cc35386a90b5e 0xe5e09889170942 0x3fb2212cb5f0849))) (q (q (w 0x161c0e546a79a7e 0x14cc2098cf9137a 0x72e1cb89170942 0x255c6268a370dc1) (w 0x2df41fd87bf03c2 0x15ac055809f16b2 0x2f546ff84710ace 0x15142258d4512ee)) (q (w 0x104c098872d0e4a 0xe5c48b84a10a66 0x16d42c486cd0396 0x1aa66d983971122) (w 0x2fbc35483970b65 0x1aa647885330262 0x1022427c98d0015 0x313429d8bb11336)))) (q (q (q (w 0x159c2b580ab1696 0x25dc56d858717aa 0x2fbc5e2844b1a8a 0x1b3435488e31286) (w 0x128429984130262 0x168a2b3c397122e 0x281c4ab85e7084a 0x27ac3de87bf0462)) (q (w 0x2d6463c903f07f6 0x1dc04f85c316fa 0x112c4bb8bd51bfe 0x1cb4392854508aa) (w 0x128429984130262 0xe5c2da85670396 0x36cc47885890af6 0x95420644259122))) (q (q (w 0x1b4c2f38cdd0482 0x2f546ff80ab0b86 0x250c22a844b12ee 0x104c098842511c6) (w 0xe5c48b84a10a66 0x9061cb85b30ace 0x72c48b86a70941 0x2fbc12041cb8ace)) (q (w 0x72e09885330396 0x90644b85a11131 0x23821cbc6c70395 0x109647588ab0ffa) (w 0x239443b8bcd11d9 0x14ce3658bc08943 0x18bc30c45678396 0xa4c1148ad68b43))))) (q (q (q (q (w 0xd2429e45a395c2 0x168c1cd8ecf07ca 0x37ac0058a330206 0x2dcc215844d0ad6) (w 0x84410280af1bfe 0x1b2c56d8587072e 0x72c36481310416 0x2734476442b8ace)) (q (w 0x2d6447988eb1156 0x8140f4872d0e4a 0x15ec10888e3041e 0x16142c18d610262) (w 0x1a9e0e585670b0e 0x10ec2b5802b1465 0x1a9c6ff8b730856 0x1b2436585670262))) (q (q (w 0x14f408b442b8396 0x1aac153800b1526 0x18ac3128c1d089a 0x32241e08b73184e) (w 0x1b24215846f17aa 0x16143658adb1616 0x83c10581cb0b0e 0x159c1cb81310422)) (q (w 0x159c8168cf48857 0x10ac2d7855b185e 0x16ca1cbc3970396 0x16d42af842b972e) (w 0x3d9a0e5c1cb072e 0x4c21cbc7290e5a 0x12ec46d4567943a 0x26142a146a78396)))) (q (q (q (w 0x72c2d385ab0262 0x28c76c85668d53 0x42472345678262 0x4260e584bb05e6) (w 0x155c44bc20b0b61 0x1a9c49548998262 0x32dc1b381091272 0x12ec396872505e6)) (q (w 0xd9e0a38db30396 0xd9a459c2110b61 0x3d240e5436783fa 0x245e459813091b7) (w 0x72c48cc4d511d9 0x247e1428dea9237 0x16ac5db84f718d5 0x33fa490c8ed0396))) (q (q (w 0x24a60e584e1172e 0x22e444281fb072d 0x15ec2c185890e9e 0x24a447643978396) (w 0x14d463549219242 0x245a494c5b10a6b 0x7a429c45358a6a 0x14e632d8131041e)) (q (w 0x24f67568b8f0741 0x122427f847700ca 0x14e40c885750ae6 0x24840e581310b56) (w 0x24dc08488a08a73 0xbcc43c4887910e 0x298c3858b690756 0x1b84423884d140e))))))))) (q (q (q (q (q (q (q (q (w 0x12ec39487250d3a 0x228a370c62f0396 0x36cc37088890212 0x1a740fe8ca68dc3) (w 0x24e444e888311f6 0x9c00546e18dc2 0x211e24484768e53 0x36cc1b38b7d1269)) (q (w 0x112435481351122 0x160c2c48b970e9e 0x24a40e581310af6 0x1b3c49081cb0a72) (w 0xdf455143678da2 0x23aa29cc40d0816 0x12ec29c82db017e 0x2fe09882110396))) (q (q (w 0x2abc2bc805f151d 0x2fa426c1310322 0x2a05fc5890af6 0x213405f85510ace) (w 0x4ec09a853f1592 0x2e5c3a784490d52 0x248432d81cb0b06 0xd9c47182111c72)) (q (w 0x238c29a86d10262 0x2fe47981cb06ce 0x13f427b90531ae1 0x72c05f858718d6) (w 0xd9e4ee81ca817f 0x3eec46d8d330015 0x132c20b8d7709ee 0x2fc1b381cb099e)))) (q (q (q (w 0x30a05fc6cb0262 0x2fc5e040c38776 0x12442c189d709fb 0x17c0f344918396) (w 0x72c48c84fc8a6b 0x159e5cd88908aa3 0x146429d8d771575 0x245c36685650a1e)) (q (w 0x133c05f81310422 0x213624881cb09fa 0x23ac43b81091121 0x135c42688e31b66) (w 0x21362a881cb09fa 0x3632450c1331b59 0x4c410581cb0996 0x213627e8491109a))) (q (q (w 0x367c0a080290bcd 0x12ac25485391356 0x37f46bb856f0302 0x245c36985650a1e) (w 0x124405f81310422 0x72c27e84cf09aa 0x20fc37048db8b86 0x236c4718db3110e)) (q (w 0x72c27e84d7017e 0x3632370c84d0aa2 0x4c4370884d8416 0x12440e584fd0996) (w 0x30645ac46e191e6 0x17a43f08cb704be 0x72c25d872d0e4a 0x221c74e8b8c910f))))) (q (q (q (q (w 0x82c0a08cd71b66 0x79c73288e303d2 0x12ac2548c1f03c6 0x1b840c885730aea) (w 0x124405f81311f76 0x133c26b84d50996 0x1b862a881cb09fa 0x255c47887250acd)) (q (w 0x36cc4ae88e70f7e 0x7a4102820b0322 0x245c2d88e2311c6 0x2e9c34d85190a26) (w 0x133c2a886e11746 0x13f426584d509ae 0x2fc0e581310922 0x21dc3a888e08923))) (q (q (w 0x7a40e584bb11d6 0x135c26a88ed11e6 0xd9c73e81cb09fa 0x39f22a8c49109fa) (w 0x159e0e5849113ba 0x13f2370c2a51da9 0x238c10885678ace 0x212a2a8c1310aa2)) (q (w 0x2fc0f181e11dfa 0x14d2425c1310322 0x15d4244847715a2 0x2fc0e5884b0b56) (w 0x246c29ac1310322 0x207c084484b8aa2 0x21dc44888ab0bf6 0x37ec26b84bb11d6)))) (q (q (q (w 0x2cdc2d68c1f11c6 0x399424881e30d8e 0x15cc0e585750956 0x15440c8853506ce) (w 0x23cc42580bf0262 0x13542678cac817f 0x161c24881cb0996 0x159a05fc0bf09fa)) (q (w 0x2fe09880bf0416 0x2df447386cd159d 0x1d3c3678bcb10fe 0x160c44881cb176e) (w 0x2c141cb41098b12 0x160c5db893f1282 0x4ec77343678396 0x1aa43138625072f))) (q (q (w 0x16ac0988beb1c72 0x72c5cb8449017e 0x1f041798a631c56 0xd9c5be895d126a) (w 0x72c25d87250e9e 0x16246d988910af6 0x4260848bc10b06 0x32121b3c6cf1781)) (q (w 0x2fac3548627072e 0x72c2d581311c72 0x2edc22489e3017e 0x160c0e585ab172e) (w 0x14cc08488e31782 0x2f04368881a8213 0x18b40d189ca872f 0x5b457282690c4e)))))) (q (q (q (q (q (w 0xe5c5db84f70ae6 0x42405f83ab17d6 0x7a46d983671782 0xe5e47988e10396) (w 0x22b447f89251b01 0x23cc3968ae51202 0x124c3148b7d04d2 0x153c5bf89750e9e)) (q (w 0x16c40b681810a8a 0x72c09883971362 0xd9c5e08109017e 0x417448b43979b66) (w 0x2fc5e0839711c6 0x42629988910212 0x2b440a089930c45 0x78c5d880230d9e))) (q (q (w 0x72c2d588a903c2 0xe5e05f81310322 0xbcc36686a71175 0x2f2c43f88e303fa) (w 0x25d45db874f122e 0x15d4120892709f2 0x6441cb86cf0ae6 0x90608481cb0262)) (q (w 0x2e3c1d0828b0015 0xa1c05a4397817e 0x2408183a10e9e 0x7840f18023072e) (w 0x72c2d585831152 0xe5e05f81310322 0x21d446c86a711ad 0x23c43dd895f0586)))) (q (q (q (w 0xa1c03b8b5907f6 0x14fc72f8a2b04d2 0x1c945db86d117d6 0x4c40c881cb0e5a) (w 0x3f72248c4f7017e 0x223443785fb0da2 0x124444f88a3114a 0x8444718db3176e)) (q (w 0x12ec0f48205041e 0x124627b81310396 0x12442d8853703c1 0x2f0409881910ae6) (w 0x14cc0848241072e 0x30ec27c8c448213 0x2fc367846f190e 0x42426784d50996))) (q (q (w 0x2ac0f342418396 0x2bda248c13b072f 0x2c05584fd8866 0x17045cb8fbb1be6) (w 0x4c4120846f1912 0x133c26a84cb017e 0x2264084c1cb0212 0x15a439485428483)) (q (w 0x3a846d681e100b6 0x155c09881350416 0x9065e081090482 0x90426589dd1b19) (w 0x72c09881090416 0x90624986248213 0x132e08490550395 0x3f145a48e2d07bd))))) (q (q (q (q (w 0x4245818cbb0c86 0x1b44102881b017e 0x4c410886cb17d6 0xd9c08485870996) (w 0x2cac310893c8997 0x15d42b984f709fe 0x4c436584cb0322 0xd9c0848587017e)) (q (w 0x3e0409844cb9782 0x16c2299c1090b0e 0x82c44c8da51372 0x4c42c383670996) (w 0x189a1b3c0bf0212 0x40ca265c71f0726 0x2c016831d05ae 0x7641ef8af70456))) (q (q (w 0x13e42d8891717ae 0x6445d38d471a96 0x15d42b78a671f76 0x11bc2c385331be6) (w 0x4241b384d509ae 0x2fe09881cb017e 0x21da084c0c70ced 0x21da098c8e518a2)) (q (w 0x21c20e5c8e50106 0x8ba1b3c1f503de 0xcc68d453384c6 0x22540f588c48a6b) (w 0x7cc4464537915e 0x154627185b48a7f 0x234a2b3c2a51611 0x7bc29f4569811e)))) (q (q (q (w 0x17ee17e8cf08a7f 0x16d2353c36f181d 0x2432354c4e3043e 0x332a392ca3f16ce) (w 0xd643a247298c86 0x233c39b88cc8e5b 0x23b439b88f09037 0x15461118550903f)) (q (w 0x2432425c55313c1 0xc3c67848759316 0x22ac0fc888e90ff 0x230229bc5370a7e) (w 0x14fe47188ab03de 0x221e45f81ef1221 0x30a44cc3e914d1 0xcb475b40c3898a))) (q (q (w 0x22ee1148fe29153 0x22a61ce88a90735 0x3d8a46bc9931571 0x80c0bf48d98616) (w 0xe8c754417f878e 0x128246dc3f705b6 0x83c2da48ff8bd6 0xbcc3e1491789c6)) (q (w 0x21ca48dc0bf0106 0xfea453c8a703f6 0x2ebc5da48db91b6 0x24963218c469243) (w 0x2262493c6030ce5 0xd9c453492992a2 0x73e05f81ce86cf 0x14aa0e9c0bf03a5))))))) (q (q (q (q (q (q (w 0x2fc0e8452b817e 0x73605f81cc83a3 0x14ba0eac0bf03a9 0x2fc298452f817e) (w 0x14b605f852c8a63 0x1292251c0bf0945 0x2fc24f44a5817e 0x129e05f84a6893f)) (q (w 0x2952453c0bf14bd 0x2fc3e14935817e 0x24de05f89528f87 0x303249ec0bf17cd) (w 0x2fc63e493f817e 0x1d5e05f87569283 0x219a3c0c0bf0f01 0x2fc60d4867817e))) (q (q (w 0x21ae05f886a9287 0x336a397c0bf0e5d 0x2fc6104947817e 0x257605f8c6c92a7) (w 0x342a4afc0bf19a1 0x2fc67d4985817e 0x266e05f8caa9317 0x34a24b7c0bf12dd)) (q (w 0x2fc78649b9817e 0x273605f8f109397 0x1e724b8c0bf12e1 0x2fc431479d817e) (w 0x72605f81c890c7 0x2fca4ebc0bf1405 0x2fc4bc49eb817e 0x1d6605f875892f3)))) (q (q (q (w 0x21a2380c0bf0e01 0x2fc7bb4869817e 0x218605f886093db 0x3dca501c0bf1ae9) (w 0x2fc42d4a17817e 0x28de05f8cb890b7 0x2a2a4d9c0bf1365 0x2fc7d24a3f817e)) (q (w 0x297e05f8fac94ab 0x3f3a4d1c0bf1345 0x2fc7f34a67817e 0x25ee05f897a94d3) (w 0x2a9253cc0bf1fe5 0x2fc42c4a8b817e 0x2a4e05f8fae90b3 0x3ea24ffc0bf13fd))) (q (q (w 0x2fc4b64a9b817e 0x1c9c09289fe817f 0x2a96012824492db 0x2a9e471873511e5) (w 0x3512557c7f70a5d 0x2ad62aa84d5205a 0x2302563c1cf1181 0x234a567c97f03a6)) (q (w 0x1b1c4774ad7860a 0x3cc41188da895b7 0x202c56985d100ee 0x174620e84bb0fca) (w 0x2b9645a83b311f1 0x2db248ace971229 0x2e5c70b4aed8abe 0x3c2c35c886c95f3))))) (q (q (q (q (w 0xb0c56f8ae4960b 0x1dec503879b0e22 0x24cc46481d30eee 0x394a56fc7270e46) (w 0xb0c4be829900a6 0x1f9447987111a2a 0x1dec50387f30f36 0x74c49a87770ef2)) (q (w 0x230420e87270e46 0x3a2456f88e511ce 0x3c74613813680a7 0xd1c316805308de) (w 0x1b0c3398c09066e 0x2c142bd85830b56 0x2b6c33e86f50d36 0x7a43648b0b0d8a))) (q (q (w 0x101c16d8223043a 0x8444158a3511a6 0x14e79b86cb0812 0x14c3008671129d) (w 0x1aac5cb4053880e 0x2b3c3f441378806 0x23046c388e48d87 0x1c463938ab110ee)) (q (w 0x23242518a4103a5 0x5b422e87111226 0x1bd428985730ade 0x20ac36487270c06) (w 0x39741178e890d96 0x10743fa85308e23 0x245448e45d18ba2 0x24ac13988009227)))) (q (q (q (w 0x226c45a88c911f2 0x13ac48ac9130ba2 0x3a6c33a8bf10bd2 0x239c1f182a50562) (w 0x1b1439387230e22 0x100c1d186c91616 0x3a2420a86cb1056 0x4dc78585af0976)) (q (w 0x84410e82210446 0x24521f1c05303d2 0x17a433584eb075e 0xf0c37a852311ce) (w 0xf8c11686b9069e 0x1c9c39182b71d12 0xe8c3648b0b0d8a 0x100c111821d03d2))) (q (q (w 0x88436582111056 0x14c09b85af1e16 0x1c9c3618ad2875f 0x17a427585d087c7) (w 0x1ae41a786f50a46 0xf8c03b8b1f045e 0x87436288e715ce 0x234c47484bb1e16)) (q (w 0x20ac09b85af075e 0x84420182210d96 0x148e364805303d2 0x2bfc671823b0165) (w 0x366c3018f35150a 0x23922e8c6c515e6 0xebc46985d10a46 0x4dc20182230422)))))) (q (q (q (q (q (w 0x14c09b8b5100a6 0x147433886f4826f 0x4dc2068e170b6a 0x14e56d867d00a6) (w 0x2e1a09bc55f15f1 0x16b42d486731fa2 0x19f402986e9026e 0x24aa029c6cb15b6)) (q (w 0x22d452e88f90ffa 0x1f942988ad302a6 0x1de43bd89cf0fe6 0x13ac46081d30eee) (w 0x31dc3238bf11226 0x1b2436287271e62 0x844415821d03d2 0x12ec796867506e6))) (q (q (w 0x101433c85ab09b6 0x4de36588e70dd6 0x54e6eb8aa505a9 0xbc5e18e151ab5) (w 0x2dc54a8c77026e 0x282421a815311a6 0x1aac33a8f2d0086 0x88c20084050172)) (q (w 0xdc436486cb0422 0x14c375836d06e6 0x385c4e38b968087 0x10e02986ed0086) (w 0xb5a029cb9716a1 0x2de1228f250166 0x2e61698d9905a9 0x3c141e4836d1501)))) (q (q (q (w 0x54e39988ec826f 0x4dc13f8c771e09 0xebe04181d2826f 0x1292202c4db1f85) (w 0x74221ac7bb1472 0x148e0b98e4512a2 0x70a2e8cea30b69 0x5cc0e846b981fe)) (q (w 0x1bae4c481d28d87 0x3d43e446ed8102 0x92c71d47118a12 0xb0c076804f002e) (w 0x1e7c0e981d1058a 0x386200bc33d12fe 0x347431f47c98c9e 0x5c1fc463f84e6))) (q (q (w 0x73a00bc7c507f6 0x3ae08f815501d6 0x58a06bc0d70389 0x36fa07dc5b101f6) (w 0x33dc4a2418d831a 0x244e50389428ffb 0x2e6a48ac7c50f01 0x1dd44ab87bb1602)) (q (w 0xd8439587230ef2 0x255c3dd8c8e9257 0x1cac39187790eea 0x25f61f48a5e926b) (w 0x254a020c4570081 0xeec44c495384e6 0x113c2258bd49313 0x3a3c172894c9483))))) (q (q (q (q (w 0x81474a494d838e 0x297e0c8857494bb 0x128a542c5651861 0x191c72f4a958fbe) (w 0x28cc5474acf8c4e 0x150c80f85ae95bf 0x17fc8104ae58da2 0x104420a84db1a32)) (q (w 0x2be67bd8d2e95e7 0x2bfe39384c518e1 0x2c06471873b11d9 0x23c2582c30111a5) (w 0x3edc3204b078e72 0x1fa44bf81d0961f 0x38402c82b2962b 0xc1c3eb4059896a))) (q (q (w 0x1c948238d9481c3 0x1f5e55386d10d96 0x2ca6480873911e9 0x8ba583cb0711c5) (w 0x29c0ee42a5854a 0x7761478293000a 0x2d36115831d0d05 0x2a025adc2d311a5)) (q (w 0x2d341ef4b5f9766 0x40e40d7800b051a 0x1c742ba8df30c56 0x1ad47f0846f0c96) (w 0x133c20b8cad1966 0x161c2d785b11a7a 0x1f5c58586c9154e 0xa365538d95160e)))) (q (q (q (w 0x1d925a6c55f0e49 0x8ac0058e1f10a6 0x7640578573062e 0x25dc5308225090e) (w 0x1154339864f0826 0x157c2258bd5169a 0x2a9c2c3844f0b66 0x242a3b2c28d0ac2)) (q (w 0x40f25b3c9390e72 0x46436b8b2907a2 0xc5c058822b000e 0x1dc16d8aa711a6) (w 0x60c35c85728233 0x2b411783dd0016 0x2e0c5b381190602 0x157c2c385610eca))) (q (q (w 0x18b4209897714c2 0x11c422e844b17aa 0x1154339864f1b46 0xa345a68aa7089e) (w 0x104c2258b4d204e 0x20ac0e74119851a 0x6bc0ec82248307 0x13542d98c05096e)) (q (w 0x388c4f085190e3a 0xa3423384170a1e 0x2b821eecaa70232 0x1dcc00588d3005a) (w 0x8946bb8aeb1652 0x2d9c2d98c05035e 0xe8c5e3862d0a1e 0x5b455385190e3a)))))))) (q (q (q (q (q (q (q (w 0x1b5e16c88d28d73 0x12a4257855b0d71 0x105c2878e2307ba 0x2a9c08c828d13c2) (w 0x11bc238846708ba 0x4645c387248233 0x33d208cc28d08ce 0x1c942c3855b0d8e)) (q (w 0x464553828d0fae 0x161c6138ffa851b 0x2a9c08c828d09aa 0xa364fe852c8233) (w 0xf76466873b1189 0x12be44f873b1129 0x1ae6553816d13cd 0x1d96483873b1245))) (q (q (w 0x25b420c84670961 0xf7425786b90eca 0x2a9c2aa8b87080a 0x83c0f485af0a8a) (w 0xf7608c85b3043e 0x19dc2b280d1085d 0x101620884150c9a 0x25da217cb471acd)) (q (w 0x139422584af81a2 0x38446944e5882e 0x15bc159845d0ee6 0x4034070c62d0f5a) (w 0x1c741d183cb1652 0x139420985190a1e 0x2d9c217864f045e 0x3e1402084051ad2)))) (q (q (q (w 0x2a9c63983dd0e4a 0x16cc10f821b0b5e 0x8ac02042b38232 0x2ca41ef8f6501c2) (w 0x46410f821b041e 0xe8c5b38bc70c9e 0x388c0b685190e3a 0x104c20a8d690b66)) (q (w 0x1c9455385af0a1e 0xdc18980588083 0xf2c005822f0136 0x1c743278041162e) (w 0x14642878bc718f6 0x118408c821b0826 0x16bc3928aa7208e 0x2982020c2b30b66))) (q (q (w 0x1042b2844b095e 0x16bc5538725208e 0xacc08c85b3043e 0x156c69e84168083) (w 0xacc02085550abe 0x135c08c40418b5e 0x2a9c2c380408137 0x19453840418136)) (q (w 0x2f1c67c409b8522 0x2c1c26d8b8681c3 0xa8414d838a8233 0xc4e6d988e28567) (w 0x2c1a1eec5991af1 0x16e44754405970e 0x464377442f91d2 0x2c1c2028aa70b32))))) (q (q (q (q (w 0x101602088e48233 0x16ca08cc1191601 0x2d12230c20f0e9e 0x86c2d844af83e6) (w 0x245c7ae44e58b3a 0x114437a46b9841e 0x1c964c188d28ddf 0x1d9635b834917ad)) (q (w 0x16c20b1c11b02c5 0x3d723d6c59d040a 0x190c5f847d7938e 0x19477649078c9a) (w 0x2efc46949238012 0x1804335904292db 0x297c491851092ef 0x1bd41a483df0322))) (q (q (w 0x1ad46bb84f717ae 0x25dc2c389071e16 0x1eb4020864f0c86 0x2b6c33e8aa70232) (w 0x1ad461f49239602 0x25dc5db867292ef 0x25de5538b011246 0x248c4bb8a3d0f6d)) (q (w 0x2c1c55381191602 0x248e2898b028f6f 0x11740b68b150945 0x8ba4bbc56f1c46) (w 0x1c7437a83491dbe 0x1ad4327866b0cde 0x3cc45db8cb311a6 0x161c2d784db09c2)))) (q (q (q (w 0x2a9c08c8b0700ee 0x19e21a4cb010f6e 0x26c14749c78c02 0xa3e2c38aa68137) (w 0x388c22e816d10bd 0x1824117485f8ade 0x32cc33586f50eca 0x1ad42d784db09c2)) (q (w 0xa3c58081191e16 0x23a2304caa7160e 0xdd441588e707c6 0x241c37a84f70c12) (w 0x1ad43648cb30cd6 0x12ec26d84e103d2 0xa3c2d785b11e16 0x2c0408c8041154e))) (q (q (w 0x10141a48b070f6e 0x4663ab8cf28083 0x2382147c08103a1 0x27441c5434996ca) (w 0xf8e0b6895c86eb 0x236a202cd9511c9 0x298c3974609850e 0x1524092852c8ecb)) (q (w 0x241e17986668f6f 0x14c24fec1f317c5 0x39644a14a3d8fee 0x2a9e26c867694e3) (w 0xa1c18289611d51 0x2c0663a878092c3 0x2c1e79785911fed 0x19e2066c0cd1f7d)))))) (q (q (q (q (q (w 0x147c08d4b158bfe 0x104c22781628237 0x8ac116831882c7 0xa4462c8ad48633) (w 0xf1417b8ea8889f 0x9c21b451f84fe 0x2b561b68406886f 0x2192594c81d0e5d)) (q (w 0x1be431787330eae 0x261c047879690cb 0x2a94169479785c6 0x82c4ef4aa585aa) (w 0x2d360c889e893bf 0x2784354c5610d51 0xa9c75a4b659c7a 0x2acc5af4b6796be))) (q (q (w 0x229a559c2a3055a 0x11ac5184b739056 0x8fc7cd4a318c92 0x2e3631687ec96fb) (w 0x2e6611686b70d7d 0x209e34d862d104d 0xb5c33c84ad0bcd 0xf2c605871a895b)) (q (w 0x2ebe1438afc973b 0x27842ca85fd1d85 0x179c22484368b2b 0x17fc11e8b1505ae) (w 0x19d461b8a86886f 0x2c1e10b8b06977f 0x5ea5e0c7e710d5 0x16446344047808e)))) (q (q (q (w 0x2aac32188509787 0x128a428cf6b1766 0x3e0c5df4bcb88ba 0x128625088e2977f) (w 0x403c1ed859d1f71 0x2f9e32189f4979b 0x23ca5f7c8f311da 0x23c43988bf38b0e)) (q (w 0x234c3b18704981b 0xb6c182902717b6 0x844530844b1182 0x14642d98417164a) (w 0x1047018b5109aa 0x1934327862d11d6 0x303438e873711da 0x1c16478873111e6))) (q (q (w 0x9cc46081731345 0x21447081f70422 0x1d8c43b85b31122 0x19bc7308ded11a6) (w 0xb6c4368305062a 0x193c4758bcd1156 0x303e70f8bf0964b 0x23945928407069a)) (q (w 0x1934606871d0e0a 0x23b439888f30e4e 0x27d402088f10e6e 0x2fbc478873111e6) (w 0x1c1647887370e62 0x844460808312ed 0x2c0c206851303ee 0x98c20b88e510ee))))) (q (q (q (q (w 0x12ec27384db1476 0x3c0c7688729055e 0x23cc5e688ab0c86 0x2c9628a889111da) (w 0x136c51d8c0f0e31 0x8bc5928677055e 0x1c141ea886d07b2 0x1cdc39888ed11e6)) (q (w 0xabe393804111e2 0x3cc413981731405 0x84446988c11056 0x170c36985b1086e) (w 0x2edc27c84f70a1e 0x23845e688ab0e46 0xf245f888eb0a2a 0xabc32687170746))) (q (q (w 0x21b41ec822f164a 0x23b4479870507aa 0x10447887370e62 0x2dfc2b24a038e4e) (w 0x280c2d7850f14c2 0x8bc592851517e2 0x1041ea886d07b2 0x1cdc476864d0e4e)) (q (w 0x1cc447982af0e2e 0x1dca501c70511e2 0x11746fe88d302da 0x9646168417018e) (w 0x19e45308b7f162a 0x1c5c5018b5109aa 0x23ac157862d0c9a 0x2384436822f164a)))) (q (q (q (w 0xe8c1e483d507b2 0x1cc447688f30e0a 0x23c439380410e6e 0x14ec0838196818f) (w 0x37f42a7881116ae 0x2d4420a85190a1e 0xabe26a8b971822 0xabc20b90590ac9)) (q (w 0x8741088b9716a2 0x14546128b150c0a 0xabe26a86770cf2 0x23bc6fe86fd07c5) (w 0x23047d585651056 0x84411086d10d9a 0x29842d9860b03d2 0x135433c80c71d46))) (q (q (w 0x195c15880ba87c7 0xf8c6188d951ad6 0x13544758677055e 0x3c4c3cf8348855f) (w 0x1be462c90270f02 0x23cc7388cc917b6 0x2e5c4608fab17f6 0x3c7c6ca84030b06)) (q (w 0xb6c26a89bd0b5e 0xc1446983150616 0x2dcc460434991d6 0x84411080770062) (w 0x251425b88f303d2 0x1b342ec8b1b0b66 0x1154662860b172e 0xc4443684d50ce6))))))) (q (q (q (w 0xf8e06382af0692 0x309c25a82110161 0x30246af85b31822 0x2f6c453453b89aa) (w 0x23047d5882b1f96 0x7dc10882910732 0x16cc6088ded16fe 0x19341ea88ab1122)) (q (w 0x14ec5e689f10b0e 0x21dc1a483e30cda 0x21b4182830b062a 0xabe26a80c7055e) (w 0x121c59c80d10449 0x2c1c8841714c2 0x1b346378dcf0b7e 0x2fc7e586fd11de))) (q (q (w 0x57460281e90626 0x19342d98c110a8a 0x31c47885871b2a 0xabc47184d511d6) (w 0x41243668d488693 0x301c4488557180a 0x7a43ab87bb108a 0x2d442d9854502ba)) (w 0xf8e26a80c711e2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(9,6125540258811087567217190901202984),(11,8782600290678562532121020840796174),(24,10604224575),(25,516155),(26,62569401380916734968578186),(30,954875282531164297),(32,1572993),(33,136905372475521),(35,2139948428184489402374),(41,132505648357576),(42,126033247002113479417102347),(44,586846450401634976841080094856),(52,62678001901639),(53,120959836577949),(57,544755278406032920444406988938),(61,13208386729564038815782),(63,129206509060238),(72,87971601719435),(73,132504104452159),(77,8929278091647650201771),(91,569514684245027216106227630214),(92,1049465168827113642),(93,9150454358653925695640),(94,129206710657163),(95,42041297813760294607140181583862366240),(97,309519165923766788373600247825),(99,2031745),(100,869292046606278735),(102,537329149327595157081480634511),(103,114910240563337),(107,544756790596415182150296567953),(112,9335137998564367212704),(113,62870636630567371377090700),(117,5801462419665033234209012604674067),(124,544757696257681158551681302668),(125,65288635807717673672032392),(132,72846414644858892733243558),(134,103366643605651),(135,8670811983992216232071),(136,1139542662825058485),(137,5132063720527541468421330780381336),(139,111063292403859),(140,38690127525990183119224864),(141,995394484165582994),(150,3172948079714691530758),(152,86445796809556787676307482),(155,76473745659151227903410351),(158,1089988771460898955),(159,959370085461631116),(161,37781330205425513064038426),(162,10604486719),(166,5517293305408403032455648127361038),(167,626472622208523650349258932396),(169,16107184253),(172,106115490054289),(174,14563156031),(177,4239521313466557384883049461858440),(180,66801121396443998319747208),(189,2139948428184489377798),(191,106115422740637),(193,708166385832442608425732661274),(196,12550668351),(198,1058448728715944075),(206,76473413397078220452782240),(208,136347831410803),(209,136355683213429),(210,5132063722038993922395282962063532),(212,15637995687),(214,8855148803289835233310),(216,116560246309013),(219,121508719665298),(221,58337496888945382551404692),(223,1892466),(228,4612231017210392854588),(229,113259361591311),(230,10551681742394114621454),(231,10551816850933027127318),(232,10551816850933027127310),(233,10551816850933027094542),(234,10551816850382935736334),(238,70730646913613845308473515),(239,9003105606939358675099),(255,716158662750707862),(256,113810124972060),(260,869291496448450713),(265,10537345169),(266,869297544769020057),(268,1085473625686122641),(275,222104838832168),(288,1058470171273437386),(307,299606879753503323454850826265),(316,17531121683048928624328710),(326,1292581477406097430),(327,86440483710397902728937489),(334,517290344743235863483545633632387133505593),(338,103915929821352),(341,918831641232777354),(343,1117025214444200129),(345,11585104777371481120794),(358,2361439975203838165016),(360,788223404620783751),(373,1040437628540108969),(376,842269899086971035),(378,33851841631294956146851856),(388,1139516820207960209),(393,136352327991353),(396,1080969475833340078),(415,8929070907372690718783),(418,6937411062853300203674309803769935),(420,9335169526511678865615),(425,83570534375447),(435,711654512695713825),(436,297122838540062315287765139462),(442,10588980570453130428442),(443,136352328261805),(444,1080981022718935184),(446,136351858401432),(451,11585104750433446281258),(452,11585104750433446281242),(453,11585104750433446215706),(454,11585104749883086422042),(456,1139544311555858619),(459,932332544376094855),(471,86441110967250403264217105),(474,1842040971433844776),(480,8671005660219488985288),(494,1139547061408899277),(497,76171477306270668311969857),(499,1765436345381347334),(502,1139516820946149533),(503,911161652310523858267926855728),(514,139104395919438),(519,222656742391880),(530,94909310753730187271462938),(533,13960282272),(535,128658296430691),(538,1445699466153213966),(539,596756922740528242234702028969),(545,8633913992795529773222),(546,118760209195161),(547,1103480874954039442),(551,579420622337149002119384350872),(559,7626800101776549144912080545464376),(560,120960507437201),(562,3911052058430999183366),(566,120960037904523),(569,14094123083),(576,1053944579802652841),(579,1085481323139948679),(584,968387730009702535),(588,1080969473349263407),(591,1504246261309063238),(592,13577884615423382650984),(593,1504246261309063182),(594,1504246261309030414),(595,1504245711217672206),(598,596757225156504630374375481510),(599,86441406191734919298015257),(611,8671010152272834715817),(612,62476251402708055010567876863376916520),(613,76473266012298258220015771),(623,132505379938449),(626,139102717714577),(631,96217938968721),(633,34759827421229969580310534),(638,1058472919917772935),(645,7545972485668694533214476156960818),(646,106115221553305),(648,73148646126795141430788234),(650,106114684625049),(654,134706416558269),(655,106115422871725),(657,21268966442705289623296502712206761998),(661,1540279456911474758),(662,1540279456911474710),(663,1540279456911376406),(664,1540278906820018198),(665,128105521250476),(666,96718788498638895130804256),(667,864778000343957537),(668,623996740321928744308330168472),(670,75264561540098963818348705),(671,105563720744993),(672,109411608748178),(675,842274846889312426),(680,118760746262673),(684,133604823875718),(691,6973707025061889966239),(692,95662813470735),(704,418880949934686236),(712,14832697501),(714,1139543212379840688),(715,711654513233231905),(720,109412398910643651826237482),(721,70729503089362892556976266),(722,129207381516427),(744,1085489020191244448),(749,8892380109248801398926),(750,932341339932188806),(753,1139513522210095258),(758,936862533691826311),(762,1094492918427893899),(764,297139463225581012236298698758),(765,1121502421832769696),(772,6490952961510737668298525853024288),(778,13355992207350704087117),(785,73753441172560931215065235),(798,33853944816841031007174696),(799,495504297567688632768814535452146192965664),(833,932356185352691847),(847,9298240006267967209642),(851,869290946692645017),(852,13490135185),(853,136905372541104),(860,139102717730961),(862,846779546028318867),(863,9335151511563211866284),(865,86440483764441098257408014),(866,139104932995265),(875,93469629595694),(880,69520208330363739588370591),(885,153519073715405641344901890062),(886,153519073715405641344901890065),(887,9187577545777718304952),(888,128655343706227),(896,4722848401019082522671),(899,927847637990105169),(900,114852565058373786924490781),(904,28110587807869520008265734),(914,1058448727910498350),(916,1139543212648112304),(918,14315218372491477352488),(919,233105056022590),(926,213856219643910),(927,8486466158039661658246),(928,599233708111389552671066538156),(929,218254266155014),(930,213308745809960),(931,220457719136328),(932,222652312666118),(933,224851335921670),(934,224853617901608),(935,14228791441),(936,309519165923712737481087778833),(937,3514655),(938,3547451),(939,227057742069822),(940,4612194984015730008106),(942,1121530463204769976),(943,79170139185167),(944,3547409),(945,8633923006042299809964),(946,202868486258750),(947,3449113),(948,8671005660219421343883),(949,3547417),(950,932341891634348167),(952,128655343083563),(954,3383583),(958,869293696008708268),(959,316949525209420400981277098001),(960,237503102533694),(961,216057524879400),(962,3187043),(963,220455571390504),(964,3186983),(965,139104060186811),(966,3186987),(968,218258695880776),(969,32038452888361113923944458),(970,164378196393990),(971,2292107899386178065219758005157919),(972,11585037196439035658266),(973,3481903),(974,198094285300995605387404460046),(975,3547439),(976,113809252556943),(977,3186995),(981,1058449279075877039),(982,139102717730973),(983,3383611),(984,32340979549718945017839630),(985,1523775),(986,932333094467453063),(987,12618117929806504124441),(988,1139543211641364653),(993,316932297167877614730114940942),(994,3547457),(995,3285347),(996,1139543210836074669),(997,3285353),(998,106115288629401),(999,118761014698143),(1000,224306009833544),(1001,47524079486250547640523421628393570336),(1002,136355885244595),(1003,139104395919520),(1006,130307833077937),(1007,3023183),(1008,1117024664621293736),(1009,1139516821147631786),(1010,3481935),(1011,3514703),(1014,1139544861982597307),(1015,120960171851915),(1017,3449175),(1019,3514711),(1021,1139543212648317130),(1022,1135040161367302267),(1023,70729023428980979902242951),(1024,302083665936084429574922018841),(1025,623996742093032377856596467912),(1027,316946806196426614562297086022),(1028,3449191),(1029,3481959),(1034,198463056855046),(1035,117657944973335),(1036,102816283967647),(1037,1117024659587473438),(1038,3481963),(1039,16644964481),(1043,7627097208897392872371151748735037),(1045,117658348617751),(1046,96768768532615),(1047,139104597278781),(1048,792320313167227029267520159773),(1051,14161436786),(1052,3416435),(1053,3449203),(1054,1121502422705234089),(1055,136353804386393),(1057,36573880323514957748928556),(1059,1053957225595887754),(1060,7932816108707785031814),(1061,139103053750487),(1062,120959970566297),(1063,7637672709877576908938),(1064,76473450263543670596026540),(1065,1053958323832209555),(1067,13356510174086020554794),(1068,38690127525986883980230673),(1069,38690127512471687051690022),(1070,1085495067438088337),(1071,42041298016806033553817463300049592334),(1072,38690127525990183387660320),(1073,38690238463189494440624190),(1074,4612208498113751007292),(1075,230906032767038),(1076,4612194984014522073136),(1077,235304079278142),(1078,132504104632497),(1082,8855301932278463569979),(1087,1121502421430042769),(1091,9298023790048297885727),(1099,120960775872665),(1100,96718788444595699669393440),(1104,87421443227783),(1107,38690127512462889884762126),(1108,8965964399368870363290),(1113,120960776151199),(1117,9298244509318174343337),(1125,1135035759562022942),(1130,864786795631353905),(1131,73450877460084016599351430),(1132,9150670534185556746392),(1133,6490834115640004345507510917464096),(1134,103366643679391),(1135,118761417474251),(1151,911196412063923903318952042561),(1155,111225898279994890608189457),(1161,209465556025406),(1162,176480207192126),(1163,118760745984145),(1164,14027448432),(1165,2596428227594975576545057208188945),(1167,8486344543253510054022),(1168,614090802156015478950530842768),(1169,9335137998014611366099),(1170,1139543212648104124),(1171,1121528814205796521),(1172,86745150432775008978067488),(1173,5821678020403366336922085264457753),(1175,9335169523211801649352),(1178,5821678020403366336922635020468256),(1179,37783174906862178767470621),(1182,4612231017210124419128),(1183,10551803340134145040406),(1184,316946806196426601916638249030),(1185,228707009511486),(1187,100957481266335730660638790),(1188,14832836817),(1189,113813011112078),(1190,11142342353119804121105),(1191,14497218760),(1192,2629919),(1193,38690127715139717798682650),(1194,86745150216600577596850208),(1195,3449209),(1196,3088705),(1197,36574286196933771584536624),(1198,38690127512462889884794902),(1199,1504253408134668358),(1200,8892389095555858817184),(1201,3088671),(1202,2140056527769685803014),(1203,869297544769216672),(1204,101716906614955),(1205,9335169527061702738093),(1206,132503232192558),(1207,38689869460746876463071270),(1208,36876702132791713634910270),(1209,129207381934287),(1210,119311240405195),(1211,42041298016806033590751483844115030030),(1212,233104854622267),(1213,316949526463988175018479968273),(1214,4501514496481178279968),(1215,3547423),(1216,37480722275684918531293224),(1217,1058448728514674830),(1218,227057742012475),(1219,11806425149669892284448),(1220,792320315381066004991593152541),(1221,562985691509030944),(1222,932333094467477639),(1223,12886425663),(1224,11142315338119512449038),(1225,1094477525801844870),(1226,1058442681200779430),(1227,34456304550111119189278738),(1228,1035945575999725773),(1229,4612194984016132833342),(1230,309521583996834513706558095408),(1231,72846340956976084891861126),(1232,1062978716488294539),(1233,153519073715405641344901922830),(1234,102266997989522),(1235,139104596893867),(1236,2629947),(1237,106113543618702),(1238,121508920787008),(1239,1139543212648366288),(1240,14765260954),(1241,38688024574639534078345233),(1242,12416393279),(1243,114362699481241),(1244,38690127755702903992107070),(1245,842269349062525062),(1246,132505648357536),(1247,720663361889706070),(1248,716152614698401838),(1249,87420771614766),(1250,96718788228420168709439520),(1251,1121528812326690992),(1252,139101174472872),(1253,1860057022566588478),(1254,38689574123666322028232733),(1255,3416379),(1256,2580767),(1257,76169447916704787734986908),(1258,3099395317540793450536),(1259,4722915955013493080090),(1260,139102718124192),(1261,1040449725382910154),(1262,14832771279),(1263,139102113751193),(1264,16980353224),(1265,9298240007366338158752),(1266,1139531664957218976),(1267,139102114128026),(1268,16979853466),(1269,37783101309046415067316241),(1270,4612194960923368480800),(1271,869298093987979409),(1273,120960171901081),(1274,16980476092),(1275,10671579270),(1276,299616551602750575809202159648),(1277,1139530016965148832),(1278,86441406128682874173603865),(1279,217903743633626957657296551958),(1280,3383639),(1282,1139516820342284448),(1283,3416445),(1284,130304208887976),(1285,869298644482138287),(1286,932347937941610635),(1287,87971198894158),(1288,869298644482203801),(1289,106114953126063),(1290,12483543103),(1291,38689869460746876731506730),(1292,213310893555784),(1293,120956950569102),(1294,788217906391629963),(1295,10603733055),(1296,102815008759955),(1297,1058470170803527855),(1298,1139516821147631770),(1299,316936528740341710701602275345),(1300,102815008776326),(1301,102815008735374),(1302,1058448728581857446),(1303,105562713473087),(1304,1139539912099848367),(1305,932341340804694166),(1306,1085473625686343855),(1307,4722915955013493014554),(1308,3383631),(1310,1932092074401251350),(1311,38688024556625135568863249),(1312,129207180583113),(1313,279798327746256742143903350801),(1314,1085473624679514269),(1315,1139543209829310624),(1316,1094503367077175502),(1317,217903743633626957657296543758),(1318,1058452027854921882),(1319,120960373612683),(1320,1134992872366907451),(1321,8486340029205837258813),(1322,316949525209420400981277065233),(1323,1139539913509134509),(1324,9150670557827942449320),(1325,720663361889624199),(1326,102815008792726),(1327,120959836577951),(1328,132505715417264),(1329,3481969),(1330,76473708761179823231574216),(1331,316949526759176625790363615288),(1332,316950433490448341207379312702),(1333,13892722721),(1334,9335043399330544484504),(1335,3383659),(1336,38690127755702902918201394),(1337,87421577535639),(1338,1040445877024571527),(1339,279798327893830694733579763729),(1340,10551803339584254976022),(1341,23878056036510077672480790),(1342,10335445067),(1343,8892393620597305336007),(1344,1089974476467503274),(1345,34156139369243293977493518),(1346,74962145536684829408034968),(1347,9298244509318241452204),(1348,76171219020309195453202601),(1349,38690127778214854143754296),(1350,623996742093032377854448730280),(1351,1053957775351300234),(1352,968376735967305887),(1353,316949526759176625789826744368),(1354,1661872248267030542),(1355,87421577412742),(1356,932332543839166602),(1357,86441110967258649668608022),(1358,118211661627592),(1359,968387732895285383),(1360,7933032307878446350474),(1361,9298010295746184970396),(1362,1035924683063902376),(1363,1085497266461343889),(1364,14905532195049333653533),(1365,102816753819802),(1366,14765260889),(1367,1932092624492609558),(1368,2039894),(1369,76473745415953549356310701),(1370,1121528813803217103),(1371,70729060331475776753057935),(1372,8633918497494601515146),(1373,869296994677686418),(1374,1918659564040838266886),(1375,32340684347767820887670790),(1376,8634044613675988443274),(1377,91277847263391892178780174),(1378,136354878636147),(1379,10552249212989996220438),(1380,1761394),(1381,933974),(1382,316932297315451575566866841614),(1383,76170997623352613229904026),(1384,117657945956491),(1385,12322888959833724805134),(1386,1121502422705283248),(1387,132504104607790),(1388,936862532081139847),(1389,2039922),(1390,111830250549877308759097394),(1391,70729908868184121032229002),(1392,8633913992245169733770),(1393,21270122547481245141431124632495456282),(1394,66498890040633829566365830),(1395,76171218835662161023672476),(1396,9150639005139001606187),(1397,120960373448863),(1398,16711917785),(1399,132505379938511),(1400,1135036313143730330),(1401,9335169526511544410281),(1402,129207784136843),(1403,129206509420686),(1404,9335137998014074421417),(1405,113643749955255696299327544),(1406,1139543212648317098),(1407,319422685204933056862561189905),(1408,38690127525990183387725856),(1409,1139544862318485724),(1410,132503030800430),(1411,16174522521),(1412,6862972516324592582815),(1413,2040035),(1414,139102315430088),(1415,307042983687456023622700843014),(1416,118211057508499),(1417,1117027414004408500),(1418,1085494517749383337),(1419,120960373448851),(1420,1139528917117419659),(1421,139104060407989),(1422,1139531663749259406),(1423,103915594293390),(1424,96218677321870),(1425,1035924132972388494),(1427,788221204657979531),(1428,199569951375422),(1429,9335169527061367455956),(1430,139104597278829),(1431,3416427),(1432,968384981230633102),(1433,1139544312227004627),(1434,103916332540050),(1435,1103514963975757970),(1436,1085481323139809415),(1437,134706416214162),(1438,9298244509318241714380),(1439,716156463526002822),(1440,87421443301514),(1441,139102985756733),(1442,86441406191725022686732313),(1443,1085497268072218825),(1444,9150688575525389566132),(1445,106113543651478),(1446,139100771582111),(1447,14497210528),(1448,132505916866767),(1449,129206710821018),(1450,16980246688),(1451,1139544860908855483),(1452,1080959577744744497),(1453,96768433111086),(1454,1080943079768596527),(1455,1089974476467544234),(1456,14020088508102268911676),(1457,932336942758183047),(1458,16979796113),(1459,626472622208289437329911087277),(1460,13577366650333239574576),(1461,1040449725315760270),(1462,14832836808),(1463,7084252354570109820987),(1464,121510599155912),(1466,968388282987135177),(1467,8855301946026721869968),(1468,9150670557827942711496),(1469,134704738697416),(1470,1040445325121503367),(1471,14564384972),(1472,7084401006900703273116),(1473,120960239001757),(1474,121510598779033),(1475,16711885004),(1476,995414828620832910),(1477,9335147007963584667855),(1478,1139544859096866925),(1479,133053592002706),(1480,8929066403223441719442),(1481,1089973925570625682),(1482,1094478076094881962),(1483,1810632),(1484,9335174029561348718773),(1485,113643749955257344492765209),(1486,1139540460647653546),(1487,9335151511563212128465),(1488,9335147007963584700620),(1489,9335151511563212128460),(1490,7895922620560634396806),(1491,14228791503),(1492,869298093920878737),(1493,132505044336838),(1494,106115020226720),(1495,9335137998015013806255),(1496,136355885326525),(1497,102816753819818),(1498,9150454358654194024600),(1499,16174973137),(1500,9150688561780017922200),(1501,1117010369090683032),(1502,106113543594126),(1503,76171219020335034714685615),(1504,184176788586558),(1505,1058459725308846237),(1506,14765596832),(1507,139104060383445),(1508,120960843423946),(1509,1504313881341321230),(1511,87421510361227),(1512,139103993176218),(1513,792727003308638254),(1514,129206576603334),(1515,16980541628),(1516,79167991570447),(1517,95667175546895),(1518,304559849242337851056201089046),(1519,14094540954),(1520,6973675491067398676618),(1521,86441406115155582617075737),(1522,120960037953681),(1523,139104396075196),(1524,693282995252667918627511648273),(1525,1859799),(1526,1139539910891790493),(1528,1053963273178300620),(1529,1810556),(1530,96718677547956825762299933),(1531,8117288055794293702795),(1532,1080982672120594589),(1534,103366643826847),(1535,1085497268139204777),(1536,13356005721448725102666),(1537,1121528813870252208),(1538,14564294809),(1539,62480206769714182103696266515259326489),(1540,9298244509318241820880),(1541,134702725243050),(1545,139103993348301),(1546,87971601817742),(1547,299607786669183913019509448718),(1548,792729753027199111),(1551,106113543651470),(1553,114363102478471),(1556,1099002567986659442),(1557,106115490054297),(1558,8486466158589753508040),(1560,15906570445),(1561,130306625142984),(1562,13208413754460270772294),(1566,15772303565),(1568,139104530301141),(1569,9150548945242827260056),(1570,129206912172239),(1571,139104060244156),(1572,139104597401805),(1573,851282595832750218),(1574,98416425255046),(1575,1121528814205984976),(1576,86441110967250403264249873),(1577,129207784300683),(1578,132505916383377),(1579,13758603409),(1580,1053937981860438159),(1581,1761382),(1582,4036605042390522373282267262333939549842276392),(1583,11843386222601269084216),(1584,299615645461891771489036132384),(1585,186368428949510),(1586,279798327893830694183488397329),(1587,1139540462862344379),(1591,133605428256915),(1595,136902151184556),(1599,139102516641946),(1600,1139544860908806301),(1601,788217906391629969),(1604,9298240006267967496396),(1605,130873193419039960562270240),(1606,15680281961188467425322),(1608,6957492958207785945055953966006304),(1609,129206576603271),(1610,87421443252359),(1611,936862535503724682),(1612,86441406115155032525709329),(1613,106115557032093),(1615,76473561092630749182853276),(1616,1020120928945452853645913292880),(1617,72542670448848202592682128),(1618,1751932692720738310),(1620,1085473625619144864),(1622,76473745650166570851860680),(1623,13556752411),(1624,14764564507),(1625,1139547610761756872),(1626,132506923425927),(1629,1139543212648267957),(1630,7627077366491404415415201427030088),(1631,37480832969660159670714408),(1632,9335169527061367455961),(1633,940873120095352198418110701660),(1635,1139543762806513837),(1636,132506990485703),(1638,1085495067505336465),(1639,1094504467595583690),(1641,130305953980587),(1642,74962403921718345767469234),(1644,132506923581645),(1647,96718677547955175890878481),(1649,129207381745803),(1650,1139516821147566234),(1651,76473524199153047258488986),(1652,1103515515208163498),(1653,103366643826845),(1654,1918668573440592896006),(1655,1139543212648243401),(1656,1121502421899878560),(1658,1089992070465749194),(1659,133056679297229),(1660,132505916833952),(1662,1139539912234213546),(1663,132505916858528),(1665,1135039612953878729),(1666,1139543212648112288),(1668,73148646153821141134328012),(1670,139100906021032),(1671,132506923409578),(1672,1139544862318362829),(1673,133055068405939),(1675,1121502421899804825),(1676,1085496718383546573),(1678,11806479192865622065184),(1679,284744042610167870445854998534),(1680,1139539913106481325),(1681,1139547609687875765),(1682,118761148645521),(1683,118757994504337),(1685,11678261311),(1686,1085486271344926873),(1690,13577348635934797389872),(1691,96216797290539),(1692,15906521293),(1693,114912522731674),(1694,126458200187085),(1696,1085497818096500936),(1697,932333094467485841),(1698,8486479672687237652682),(1699,129207180632271),(1700,133055269953741),(1701,134705946730703),(1702,1089992070465708237),(1703,9335169527061300281544),(1705,1040445877025063113),(1706,14020088512500852293692),(1707,1842034374364004401),(1708,4206114382025037512722),(1710,133604220297363),(1711,9298244509318241714379),(1712,76171514199766512648708300),(1714,102266997989527),(1716,1139543212648243404),(1717,113813145264281),(1718,1085497268072095913),(1719,1094477525197996179),(1721,7261726632733512488302100442046562),(1724,9335169527061703000269),(1725,130306356682952),(1726,9335137998015349260457),(1727,936862535436583047),(1728,2535600816705830098665558319235104),(1729,136905439781066),(1730,139104932724896),(1732,1139544311153000629),(1733,1139544312226742453),(1734,120959970574489),(1735,8892375600151817486536),(1736,1139543211708489904),(1737,136903761993935),(1738,139104395919567),(1739,9335151511563211866289),(1741,106115557187752),(1742,106114953126033),(1744,37783396502006285545832488),(1745,111611974123661),(1746,1139547061408235673),(1747,693632412302975005),(1748,96768164479022),(1749,14430134386),(1750,87421443293326),(1751,87421577306235),(1753,136349642924089),(1754,1058448728716075162),(1755,131945757810705),(1756,121509792718909),(1757,114852675792881974466011165),(1758,37783396483989687744757812),(1760,96718677800160054565314592),(1761,1747432393037717551),(1762,121510599188622),(1763,129205167022126),(1764,96718788228419618550841369),(1765,1819489987075645487),(1766,115462278439071),(1768,102816485294234),(1769,120960776306895),(1770,2039910),(1772,1049465718582927530),(1773,65591752850455355970519184),(1774,1139540462862295197),(1775,1058449279075868826),(1776,113809185431598),(1777,386274167704540609199871352857),(1778,932356186829086859),(1779,87421443268750),(1780,1040440927074992270),(1781,1035924132972314758),(1782,139102986346675),(1783,896312544523829383),(1784,79172421034033),(1785,14765605011),(1786,1139544860908757149),(1787,1085463728604979342),(1788,87421711761550),(1789,102815008792718),(1790,14564368538),(1791,936862535235526815),(1792,846779545021571226),(1793,120960172171409),(1794,13872496542763753201720),(1795,1094478076094660755),(1796,14832836761),(1797,139102986313901),(1798,128108541042822),(1799,130304678682797),(1800,869295894964723857),(1801,1040428282691272873),(1802,103366643761299),(1803,136905372696736),(1805,1067481769379864748),(1806,136905037275306),(1807,136355885244596),(1808,968388282986668167),(1809,139102315413658),(1810,1085481323207401670),(1811,181972664418344),(1812,9297870667660967288857),(1815,15975159617400802197518),(1816,118208171499662),(1817,9298023808193931870364),(1818,9298023808193931911324),(1819,940873120095352198417707663405),(1820,118208238706835),(1822,14765203601),(1823,1089973925906169995),(1824,113813010727054),(1825,968361891486351495),(1826,96718788228419618215272465),(1828,8929093429219252453522),(1829,1135039063399309484),(1830,113256610586695),(1831,113810125013131),(1832,129207784562858),(1833,31131758528153741401669642),(1834,5132046387855317505098096957554844),(1835,129206173646957),(1837,1139547611231649980),(1838,1085473625619234989),(1839,76171182131347188388020378),(1840,106115490029721),(1841,9335137971074227364009),(1842,116009148244110),(1843,139101778206877),(1844,891425031574052344718489354278),(1846,1089992620221554834),(1847,1049453076279795854),(1848,9298244509316563935374),(1849,995414278797525149),(1851,1139531665762648237),(1852,1085496717980590253),(1853,1121517268058628256),(1855,1049465171377447046),(1856,1035947225669755014),(1858,15717511525130361974661126),(1859,129207784546474),(1860,927828394320977935),(1861,111225898279992691517685777),(1862,12886327359),(1864,38690127589032329954451478),(1865,15772262554),(1868,8855274911783164182555),(1869,1085496717980573866),(1871,11678236735),(1872,87971601784979),(1873,1085489020795486384),(1874,129756332163184),(1875,1062946274519146513),(1876,846779546095444138),(1878,103366643761311),(1879,1085495067438227601),(1880,12886196287),(1881,9335169527061300076717),(1882,9335169527061367193780),(1883,842272098110234792),(1884,17833574498879822037737478),(1885,1053969871657287846),(1886,1121502422705283232),(1887,8486466157489234174016),(1888,1094480267869478976),(1889,132506722140336),(1890,101716571013289),(1891,9335142475223274987690),(1893,1121528812058255520),(1894,1139539913509036205),(1895,842269349196808334),(1896,1139543212648366256),(1897,126456253702278),(1898,8486335536606225973407),(1899,136903157973152),(1901,136903157612701),(1902,923341288442667156),(1904,788217356300238983),(1905,1080981022584717456),(1906,968383331963191431),(1909,133596501893191),(1911,95668317446207),(1912,126449676312647),(1913,626471413208682846405227020459),(1914,111225640025577860217970735),(1915,213862125977699),(1916,1823983689688825871),(1917,1378133375638200343),(1918,1053955573241077907),(1919,510087820035472765319348699283),(1920,1139544311153205436),(1921,1139543212648169648),(1922,1139516821147680944),(1923,7490215850328657715346),(1924,1139547610761617589),(1925,132505916866772),(1927,1139544862318485692),(1929,995407130697097386),(1930,120960373448861),(1931,13355929156955920621615),(1932,129206240559238),(1933,132505916399761),(1934,129206576603278),(1936,1139516820946280621),(1937,136349643120727),(1939,14765719633),(1940,76473561182725833286451372),(1941,534845713757813220527819587718),(1942,132506722099376),(1943,132504641339545),(1945,128104850071694),(1946,9298280541963685331113),(1947,136902151209113),(1948,747747521831483638900700078094),(1949,842274846687944858),(1950,6936818041062713122950),(1951,14094123101),(1952,1103511113872875695),(1953,918845935957803149),(1954,102265050619931),(1955,10738704538),(1957,990911229463224480),(1958,118211460300960),(1959,7822360836893427728552),(1960,113260301246479),(1961,113259361722383),(1964,626468994619191868047584755868),(1965,1080994218401956011),(1967,1058470171139195019),(1968,15235178663),(1970,837756402579759239),(1972,1139547061408702637),(1974,1139543212648005808),(1975,936862535235256395),(1976,15053101672080754696236),(1978,933990),(1980,19646963250823612227272719),(1981,1085495617529675945),(1982,136903963279520),(1983,139103053684881),(1987,842271545871089778),(1988,76169411027718040785748122),(1989,1121524412400894064),(1990,79169199677487),(1991,936862535503691847),(1992,792320315233275877970132860945),(1993,932341341543014539),(1994,76171292834334577591214234),(1995,16241369211),(1996,842268248410013742),(1997,932341341542989959),(1998,1049431081818857606),(1999,16912728127),(2000,102816485367922),(2001,16912441451),(2003,1121528812259319953),(2005,16174530623),(2008,792325151194808753520040599584),(2009,7600923328665922953231),(2010,9298239962829606625341),(2014,1094478076094881946),(2016,9298244509318241558704),(2018,626472622208528154501192302766),(2019,138554170097787),(2020,869297544232173721),(2021,15704998011),(2022,9335151511563211907253),(2024,1090001416717254861),(2025,1080963428250927248),(2026,708125581043836901280765419537),(2027,1310783),(2028,16912957563),(2029,9335137998015349399721),(2031,16980263114),(2034,8855504605810728960144),(2036,12550783039),(2037,126035128925842303265628252),(2038,16980312272),(2039,614090802930859809133275840656),(2040,8929215042904819138720),(2042,114362900807833),(2043,132505916407961),(2044,100949475365900790123339790),(2046,1135039055748030576),(2047,71335294263840300300902575),(2048,133605428486346),(2049,94905178115550791935975453),(2050,94905289075238411090255901),(2051,2292107900897335353240596280221713),(2052,1085481872358899857),(2053,1135039612953878749),(2055,139103925969053),(2056,299615645461891771488432029721),(2057,932356183070220359),(2058,129207381909651),(2059,9298240006267967496339),(2060,3793251349085214679062460162637838),(2061,8670987641971212140682),(2062,139102315061402),(2064,76473708761179823500034248),(2065,76473708761179823164465352),(2066,94905178327220524782141451),(2068,8486466158036507517062),(2069,990907380635639962),(2070,136903761977547),(2074,13960224925),(2075,1139544856949137563),(2085,76171219020328988810018988),(2087,120960708993171),(2088,990907380568522891),(2089,9335142493367700218065),(2091,1139544312092696783),(2094,15772360919),(2095,119311441715403)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573951 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeec51789130e1d 0x16245cb88ab1ce2 0x23cc37c83e30af6 0x23ac063862d0692) (w 0xd2615788e30936 0x28bc4de81e910c1 0x22ac73884550776 0x1be41f18589172e)) (q (w 0x126c47580c711e6 0xb6c33982af11c6 0xabe26a83490cee 0x2f1c22a86cd2041) (w 0xabc2c38d951982 0xabe26a83490ce6 0x230443b8fd51155 0x7a41088223043a))) (q (q (w 0xf8e5cb85b08693 0x12c229dc07703a1 0xabc476460593ba 0x23bc37e80c714d2) (w 0x1b3436481a311d6 0x2d2438d88f31fd2 0x11bc148822d054e 0x181436686c90af6)) (q (w 0x2af209ec6cd027a 0x1e64025801104de 0x21ac3a9895d03a2 0x68e0198943139e) (w 0x20c437f8adb1b65 0x1fa43f287c50e5e 0x9a41398bd28c0b 0xea44e6838b05b6)))) (q (q (q (w 0x1d4c3aa834911c6 0x23847e5886b0f02 0x19360b681e911d6 0x1436586c70a21) (w 0x126c2884673800e 0x23a2382c007000a 0x1dce478873715f6 0x20463dd8845180d)) (q (w 0x12f626084bd0fa1 0x2e3c015813d1c91 0x3a3455c8c4d0206 0x11dc36886cd0ad6) (w 0x4f601988e10916 0x23b2260c5ab096d 0x357c3f888f31fd6 0x10a42ec852f13c2))) (q (q (w 0x23bc2bd84190952 0x239c36488f10d9a 0x20fc26088eb0da2 0x79c0f1811d1682) (w 0x11dc36486d10ad6 0xb9447644c18916 0x23843cf8991055e 0x313409e8ab90f02)) (q (w 0x1bf436480c70ad6 0x2ac03b86cd11de 0x270c04f8877015e 0x23ac24584770936) (w 0x23cc24c8936827b 0xabc4718e8d1156 0x7a410882050b0e 0x2bc4e1813d03c2))))) (q (q (q (q (w 0x11dc24d84c1013e 0x23bc364848b0ad6 0x82c568413d8d9a 0x4f402f81e703c6) (w 0x313209ec6d10ad6 0x13064c18db50052 0x1fc601988e11dde 0x22ac1d48d8117e5)) (q (w 0x84410288e30626 0x20fc0f488f10066 0x1b2436881e311de 0x25a420449138d9a) (w 0x2cc456849458816 0x2dfc5a8496980ca 0xe8c1ba81d09323 0xcc206840703d2))) (q (q (w 0x4e471f800a9387 0x2c8a4f8c6cf0276 0x280e1428e3f0d9a 0x1b1c66a8bb115d5) (w 0x36542c18d60945f 0x23b43848bf29477 0x29bc45588551476 0x186c2bd8dc5036a)) (q (w 0x16e45ef8aeb08ba 0x238c47486d30e7e 0xe8413481e30422 0x41451788ef0dfa) (w 0x27c479e8c4d0016 0x2bc50184c111d6 0x3902384ca291466 0x1c2457589f1827a)))) (q (q (q (w 0x280c260800b020a 0x1c260578a291466 0x280e3388f330639 0x2462517c4cf1965) (w 0x20a451788f316d2 0x1bf42dc861b14de 0x23a425d88ef0da6 0xabe36382ae9233)) (q (w 0x26744798c41174d 0x20fc18982af11da 0x23a448c86c711e2 0x23ac3ee8a031d76) (w 0xb6c51984c10422 0x36c25c845d0912 0x2b82157c0af03c6 0xa8c13482af15ee))) (q (q (w 0xac41685ed1f36 0x28cc5b1813b0266 0xd2157c005015e 0xac25c80af0322) (w 0xabc00280af0052 0x23bc27c8ba6806b 0x2c343d7838b0dfe 0xea472288f30f76)) (q (w 0x84402088e30286 0x252c45580db10ee 0x238423781811e3a 0xb5c4c1826905b6) (w 0x7a4157816d1f36 0x17b6057803503ca 0x2bc2f6802d15ed 0x1ffc3ee8b1a8bdb)))))) (q (q (q (q (q (w 0x2b8411d8b1d045e 0x1d444714919800a 0x13544d5887711da 0x12ec48c88f3041e) (w 0xb425c8dff0ad6 0xabc00288e115c2 0x2bc01a81e503d2 0xabc0c885ed11d6)) (q (w 0x2bc6f48dea806b 0xabc03285a2855f 0x17b605784b7096a 0x12a42d180611a75) (w 0x17b40578449055e 0x912254c0350e12 0x8a44fb8a1b13e2 0x194149800b15c2))) (q (q (w 0x1c2405784a90972 0x4f450d4245806a 0x9146f584710016 0xd405784a90972) (w 0x2bc1578af6827b 0x2a5a122c13d006a 0xd409e82450512 0xd609e80af00fe)) (q (w 0x7a410583131061 0x3a9c24f413d8082 0x18844c5860505b6 0x244c4748b23083a) (w 0x13043f8887711c2 0x2a3c22e820f11e6 0x79c6d3858711ce 0x379c732857903c6)))) (q (q (q (w 0x238c0c58a1b1c62 0x23940048bbd0082 0x25a45914245806a 0x63c0f181e70416) (w 0x2e92144c2450016 0x2c14486d1031e 0x1b343824245848a 0x322c3fc428991ca)) (q (w 0xc4c34a852f0736 0x14443398a8f107e 0x238c0208007000a 0xa24474841d11ce) (w 0x7a400288e50982 0x20b416d88e7023a 0x15cc3108b328513 0x1bfc2c388ef0aea))) (q (q (w 0xea44c5886111e6 0xa24470898f15c2 0x10447182d905b6 0x82c09d8029105a) (w 0x78c0f38c1f03d2 0xa261228005006a 0x151437f80690a5d 0x1ebc50085b10716)) (q (w 0x271447987bb0b0e 0x22ac47083a90286 0x238c0fc819102da 0x47401a88e50082) (w 0x4ec473828903ae 0x20b416d81331122 0x91401482d904d2 0x21a447941439156))))) (q (q (q (q (w 0x3f5c4c1819d11d6 0x1ccc51b429391da 0xabe0b68daf0766 0x23cc1ea858714d9) (w 0x23b414988e1055e 0x50c50983050e0e 0x20b416c82db04d2 0xd40eb81330052)) (q (w 0x50e4558289048a 0x1b1c41f83130ee5 0x255c47786cf0d9a 0x391443087bf0dfe) (w 0xea44c7804105e6 0x3d620ebc8e311c2 0x75c47686431976 0x75e4558587163a))) (q (q (w 0x36bc4c58d37146d 0xea432681d711e6 0xd447288e1131e 0xa240b68245000e) (w 0x7940f48dad1156 0x238c02084ef10ee 0x23ba0a1c1431356 0x16a422d41d79b16)) (q (w 0x50a0f2c5ab13c2 0x50e45582890322 0x7ec1d4804110c1 0x1b8463b424587e6) (w 0x31c205840d0d92 0x3a8c2d942898082 0x2a40518a968527 0x2abc43542af8286)))) (q (q (q (w 0x23ba254c41d08b7 0x12a447486cd0392 0x161c47983b30df6 0x3f5c47289b10af6) (w 0x31c47881e1023a 0x130477f88e08983 0x31344558035107e 0x78409c88e71682)) (q (w 0x2a4051800b055e 0xd477f44c18286 0x28c00581e1189a 0x32414444ef8152) (w 0x1f944358ad30082 0x23947eb87f50fee 0x1f944bc40c9806a 0x138447984a511da))) (q (q (w 0x16d42c38b970976 0x32429785450b62 0x107427788e10dfe 0x1b1c36488ef11d2) (w 0x47409c88e70982 0x1dc01a88e503c2 0x50c05480a30016 0x141461940c9855e)) (q (w 0x1aac33c87d10dd2 0x12ec75384bf0986 0x372456988ed0e9a 0xb6c17982e705da) (w 0x21ac12287bb0fce 0x19f437f89850da6 0x91647488e70066 0x28042538a7d0a55))))))) (q (q (q (q (q (q (w 0x4f441f87bb1472 0x107412288ef0d8e 0x82c44881e911d2 0xcc10888e30082) (w 0x1bfc48a424591ce 0x1b24477813d827a 0x1dc47282450d9a 0x84447180330082)) (q (w 0x1b2c09e8aca848b 0x10401982450a4a 0x236a09ec21111c6 0x9163ab87bb1522) (w 0x11344768413133d 0x150c16d82f30872 0xe841d1810b07fa 0x2382144c6d1073a))) (q (q (w 0x22ac157813d1522 0x50c04e8877006a 0x332447643fd8192 0x129447984c50e2e) (w 0x15ec20c84391aaa 0x2b942a18a39140e 0xe8c08587bb0f7a 0xff41ce83a10512)) (q (w 0x2c03b824502ba 0x76c0f480a90146 0x4f447088e30082 0x50c04e8877055e) (w 0x23c42928acb1156 0x84410586cb0626 0xd447286d10192 0x41742c38ae4848b)))) (q (q (q (w 0x1bdc47588f309fe 0x149456582450dfa 0x2a4051800b006a 0x76e0a180c903b6) (w 0x161c6b78f9711e5 0x9165478573050e 0x36d4144c6fd11d5 0x914280810b11de)) (q (w 0x195c0618ea4848b 0x16ac2c3858511e6 0x3422061c8eb0af6 0x30c52f85af0912) (w 0x42c1d0827f0596 0x2c4728a8f09f6 0x84447180a90146 0xabc064813d11c2))) (q (q (w 0x22ac0a1809d10ee 0x30e33e81db006a 0x38d45678f6105a5 0x42c2b9858707ca) (w 0xa1c6ef8db50656 0x4f447082110186 0x22ac04e88770192 0x28c054800b055e)) (q (w 0x2a3a061c0350286 0xff66b782870a02 0x123425182cb1d4d 0x42c684845d0742) (w 0x23945478dfd14be 0x27443b8077006a 0x1f9c05480a30016 0x42c575443990d6))))) (q (q (q (q (w 0x5742d484391b6a 0x9141fe88ef0186 0x238c09e88e103b6 0xabc06482110082) (w 0x2a404e800b10ee 0xd445581430146 0xd41028f46806b 0x2caa01ac0350302)) (q (w 0x2a4721409d8c86 0x1bdc34e88628147 0x3262708b968187 0xfdc17382ed0e59) (w 0x108c39e413d87f2 0x76e2a9892e8287 0x2d5c2b987d50735 0x15ca122c5870792))) (q (q (w 0x1d12157c56f1e0e 0x20c21fec3bd077e 0x10e60e38a1f03de 0x13060208eb11285) (w 0x186a261c1ef126d 0x7bc48544e19652 0x1aa45b644ef916e 0x18f22d1cd251c7a)) (q (w 0xa2c5c845ed890a 0x2ec42b94605831a 0x1b1c34586890736 0x19ce1588e1a8c9b) (w 0x193e114864f14b1 0x384a34ac73310d5 0x6747e946ab8602 0x187c3f146e1975a)))) (q (q (q (w 0x1a1c34985bf0fda 0x35a420246878d9a 0x148e01985228dd3 0x3f1237ec3a5044d) (w 0xa7c2f647058b82 0x27846a58b028e0f 0x1d2268c4d115de 0x15e07280e700ae)) (q (w 0x199a072c46f1ebd 0x214c5474709952a 0x59a396c0090326 0x97c4d7403b8076) (w 0x1bfc47047339e06 0x252a3eac8ef0ea3 0x8145e247ed88de 0x236e04089a28fe3))) (q (q (w 0xa1c16a82531305 0x32545148c8284a7 0x10241a089449227 0x5b413489a2922b) (w 0x1cac39190190732 0xe8c49481d09233 0x1c8c80c891902da 0x353a48cc2e30e56)) (q (w 0x35a494c55d0ac2 0x23c25340d781b6 0x23347458872925f 0x263e1718b6892d3) (w 0x164462b821b1ef9 0x123e2478f42933b 0x267e4ec8d931b09 0x27162cc83cf1ced)))))) (q (q (q (q (q (w 0x21ac4f8c3e911c5 0x3ed41fc49f78082 0xeec4384a03921a 0x287e14386269437) (w 0x1032514c4c50949 0x3aea517c2230606 0x17fc70985e70c3e 0x23ba30fcd6d047a)) (q (w 0x8447eb4a339aba 0x29a646989f11477 0x35bc4774a6d9182 0x29b401a88c094df) (w 0x29f6002902894db 0xf243f18f131bd9 0x44412a837a9523 0xa1c20389b518ee))) (q (q (w 0x1afa54ac3c90592 0xd1c7b08a910c56 0x2a543f18ea91426 0x3e7c28f83c90126) (w 0x38542ee4a959d62 0x311a16ccf9b05b2 0x17764a584b50fba 0x15ac633848d1eb5)) (q (w 0x284c1a3839b0bba 0x147c14386bf05ae 0x258c0e645dd8792 0x2b2c415816d1736) (w 0x53c33e86cf1c0e 0x31dc088889111e2 0x2c2038355136a 0x177403b80ad0596)))) (q (q (q (w 0xa1414386bf0d36 0x24c3938a9505b2 0x147c7eb81e90792 0x234c0e38eb11f3e) (w 0x239401988e107e2 0x122425b409394da 0x1ab46cb41118972 0x17760b988da85b3)) (q (w 0x12da46dc4d516a9 0x163c6a649638142 0x29b61c982f0936b 0x3b0a54ac22d1d8d) (w 0x29847854a979ef6 0x2dfc7854a61882e 0x2a5432a4aaf8b0e 0x10c40884ae59eb6))) (q (q (w 0x23c00b4afb815a 0x11a58dc72b0e46 0x314076812b033e 0x11e6288083075e) (w 0x388a062c28911dd 0x3fc20cfc41309ee 0x16c45aa851920a6 0x2c8e08681e6963b)) (q (w 0x2c9610585870b61 0x124007819b02f5 0x3ac0ab8155070a 0x25fc3b583f703a6) (w 0x2f7429687f90f8a 0x4940f9872b0e46 0x74465884a6801f 0x1fe43fa897f0fca))))) (q (q (q (q (w 0x2fc2075c72b0a56 0x244005415589d6 0x33aa0abcea1192a 0x7a45aa419b87a2) (w 0x23140f6887a870b 0x38f41b3c367115e 0xf242c38b4d0a6e 0x35ea0cdc19b03d2)) (q (w 0x2f145eb871f0d5e 0x7a4062819b0b0e 0x165a0cdcfcb070a 0x6441b587631752) (w 0xe644a282a3030e 0x7a4204840b0736 0x1dae0c88c82870b 0x7ac0fb88cb1106))) (q (q (w 0x22dc117836f113a 0xf1c1e283c303d2 0x38a43b5888a8feb 0x22fc50888a503ee) (w 0x1df420687f50df2 0xf1c1e283c303d2 0x1df60488ab88ed7 0x38a444587f58322)) (q (w 0x22fc50888a503ee 0x220a457c3c703d2 0x7ac0fb88cb0fea 0x22dc117836f113a) (w 0x66c0f488af0df2 0x3f2c1e383c50786 0xe8455b8c1e86df 0x7b446587f58322)))) (q (q (q (w 0x22dc117830f1106 0x2342457cfcb0336 0xc3c44581ed0fea 0x22bc37c88bf045e) (w 0xf1c3b5836f081a 0x66c0f483c3078a 0xdbe7e583851f96 0x222c0c889130ef9)) (q (w 0x7e40fd88d1114a 0x2a1c2c1e903de 0x2bc02e80231dfa 0x1dae60a81e118b2) (w 0x7d445282131115 0xe843b588cb03e6 0xe1445f8187079a 0x66c7e581e91222))) (q (q (w 0x61c7a3438586de 0x1dae7e581e9079b 0x232c44e81571105 0x22dc0f781f903f6) (w 0xe1437c890b0ed6 0xe161b7819b03d2 0x34623b5cfab11d9 0x10c020477d882a)) (q (w 0x1fd61418e9a8087 0x4012457c4151741 0xfc454d490b8df6 0x14d639a85349227) (w 0x27f239ac73b1131 0xcc361489987d6 0x125e24b8fd08d87 0x26224feca4f20a1)))))))) (q (q (q (q (q (q (q (w 0x87c2d149898e76 0x20c601988308b47 0x287a508c7391f21 0xfc44d14a4f9c1e) (w 0x1cee39d891a9347 0x1baa376c3f10dd9 0xfac26143f187e2 0x148e0f785228987)) (q (w 0x58a375c22d10a1 0xaa4559416388a6 0x246e2b1892890a3 0x2a4a329cae50ca5) (w 0xfa47d849298e6e 0x10de180843687d3 0x280a302c0090c09 0xa6c31f4a038082))) (q (q (w 0x18fe1e78b668537 0x2fa00bc3eb002d 0x27844bb40bf8e72 0xfcc02083f88e73) (w 0x74c3ba87bb12ef 0x1bdc56e4a9387d6 0x299e39b8a669537 0x30a39dc1f50e75)) (q (w 0x15540ed40c38e62 0xfae1f5879683b7 0x414a3cbc0930fa5 0xa1c56745a78b4e) (w 0x18fe116863e8fa7 0x2ace7e583850735 0x61c44386f909dd 0xe145fe88cb1566)))) (q (q (q (w 0x66e7e5819b06de 0x204170895503a1 0xe167d188ea86df 0x1a62158c2b10cad) (w 0x2b460c44ef8c9a 0x1a660998ee08caf 0x24342f586cd1211 0x3adc48783010dc6)) (q (w 0x28043e2884507ee 0x16ba3fcc52d0ff2 0x15142c387190fba 0x1cac39182d70ff2) (w 0xe842f1819b018a 0xe6c1e483130746 0x193466a84eb070a 0xa408e8525018a))) (q (q (w 0x50406286c703ce 0x15ca3fcc1e70a4a 0x1fe40828cd50e2a 0x314363852503ce) (w 0x2a3a38ac3850736 0x1c5405780a90ab2 0x6441d08285018a 0xe841e7844e815f)) (q (w 0xe14057819117fa 0x82c0f140af8a4a 0x2ff41e780af18b2 0x113e0c883a1070a) (w 0x2c097850115bd 0xe8422782850d32 0x2be05780c50322 0x14b2097c18103fd))))) (q (q (q (q (w 0x2bc7e541ff9922 0x2d5c34381de815f 0x15ba0efc3c90736 0x10442b2444f99a6) (w 0x3b0c5d386550b5e 0x3c143e68263089e 0xa9c504876305fa 0x1ac41e487e318ce)) (q (w 0x77c34486af0d5a 0x161c06283850a4a 0x8841bd444f870a 0x113e2278fca8ab3) (w 0x312007c549001d 0x15a234cc8f10d8e 0x107443b885f05a2 0x23a4117800b14ee))) (q (q (w 0xf3c1c9902111da 0x2c3438f845d0912 0x1b5420b858f1a72 0x64c0ca816d0d9a) (w 0x10442c38bf085a3 0x126c0cd872b05a2 0x19341c286af0d62 0x1a6436a852519aa)) (q (w 0x2bc4608fcb018a 0x15a6775852a85a3 0x15a2356c5870709 0x66c062872b1922) (w 0xb442758699070a 0x15a622788e30d5a 0x20c1fd85270869 0x12ec47682f30e76)))) (q (q (q (w 0x2d942d78f0b10ee 0x238c2b485451e46 0xe140cd872b0e46 0x13e434c86d5089e) (w 0x230435680c505a2 0x11c1fc4435815e 0xbcc3e2897f0ec2 0x128447684bb106a)) (q (w 0x151436d8f0b0b5e 0x3aa023c8770936 0x21dc02380831dd6 0x2d941bf872b0e46) (w 0x13ac7e583850336 0x1ab406282d109f2 0x10d446086d50626 0x238c057844f0d32))) (q (q (w 0x2e2c2d74047889e 0x113c47140eb96a2 0x1514075838485a3 0xfe602388e5018a) (w 0x3352023c04711c9 0xe1406286af09f2 0x10d634c86d50a4a 0x119c0b68c050305)) (q (w 0x14ea0c1c56f0ae6 0x119c4f384b302da 0x14b420c8817180a 0x24d40c184eb0a56) (w 0x60e292872b1922 0x3014233846d192d 0x3ac5d381830626 0x3141fc804718de)))))) (q (q (q (q (q (w 0x113c05783850336 0x10d434c86d51f96 0x23041c2858705a2 0x1b3c4734047815e) (w 0x38da057c0c5008e 0x8742d841838762 0xb4627b8aae8337 0xec60c882111361)) (q (w 0x1cdc45e81731201 0x22121fcc1c71d32 0x2fc221ac8890e6e 0x33e426d850f1ad2) (w 0xf546c4444f96aa 0xbdc58f840a8a4f 0x22f439b88b88a77 0x23f439b89008ad3))) (q (q (w 0x1ab65e08ff88d33 0x3ac450a8b571f3d 0x224c1b089008db7 0x8bc240840c8e2b) (w 0x1cee1408aa48903 0x1d8600380090165 0x7423fccf5111a5 0x261c476485f8ea6)) (q (w 0x22b41dd8902910f 0x1ac46fa48cb94a2 0x64c19786229213 0x188e20e852a865f) (w 0x24362ba8e6d0af1 0x99a487c33d1551 0x99e2a5854d06b6 0x363a2a6cc4b0c51)))) (q (q (q (w 0x23a228bc5171292 0x1cac52146238c46 0x1f5636387d48e57 0x24d62958e4d11d1) (w 0x25561e483d10a6d 0x282676d84e31339 0x2fe2215c6a90855 0x2dea521c74f09ce)) (q (w 0x29462ce84e5178a 0x3d345bf84d71485 0x2ad44a74a4398ae 0x3a2479c84a4929f) (w 0x2b4c3ef86689553 0xf5473047df8bd6 0x2ace41f8772955f 0x195255bc3550f9a))) (q (q (w 0x161c7054acf9862 0x2b7e6ef88d295bb 0xc261848a470869 0x2b961ec8add0815) (w 0xf6187803d00ad 0x4c202bc45302d5 0x2042098c86b0ea6 0x9cc51b416b8a92)) (q (w 0x2c7e70988d29023 0x2ed258ac3111629 0x310457c4b2987b6 0x3ccc4694af98c86) (w 0x24145a288949663 0x2d2639a88ec9667 0x241a5b1c25311a5 0xb8c3334907898a))))) (q (q (q (q (w 0x233c2a4888e96cf 0x1df63be8b7e96d3 0x2c924b3c36d12cd 0xcb40574b25980a) (w 0x92c2e7432d818a 0x2bbc4e34b6d84a2 0x26a43cc49c7882e 0x3c024d4c3a90872)) (q (w 0x16e447c459f8b3e 0xf746b44b7391f6 0x351c52084169717 0x2e465f5862a9483) (w 0x129a5c1c5911705 0x1ccc18b4b9b8fce 0x2b446947339e06 0x2e864c98db4815b))) (q (q (w 0x11925d2c6a9172d 0x3ef2232c05108f6 0xf0c5ca447b8786 0x2ea61328f9c972b) (w 0x238c43b81f51181 0x60452d8c14977b 0x3d942c8897294b7 0x2f06209807f09f2)) (q (w 0x24ca5e6c7650cd1 0x20400b4bdd8c5e 0x11544de408185c2 0x1e02303c6070c16) (w 0x1fdc2964beb8102 0x2b660118ad897df 0xd842a48c5f130d 0x4140808b5297e7)))) (q (q (q (w 0x14053891e97f3 0x8ce1198da0923f 0x234a5fdc6a907c5 0x38cc6ef4c078132) (w 0xb8c08c4c0d9b6a 0x2dde1158b76981f 0x14ca527ca4f0d3d 0x14ce2068bad1952)) (q (w 0x74c0e7807d1949 0x86c521407d8066 0x33fc0648f4c9487 0xfbe3b283ee9823) (w 0x294409f806d1e51 0x16742d98c570e9e 0x4fe6e48eb880db 0x1bb23b2c287149d))) (q (q (w 0x7b414746ed84d2 0x16c45f28b86949f 0x307675e89449837 0x111210cc3c70431) (w 0x2e5c7fb4c218ac6 0x3b2c5cb4c259e5e 0x406a613ce170b0a 0x164c0354c2f81ca)) (q (w 0xa4e14989bc9867 0x1ff22e8c5d10b65 0x31460285571236 0xb6c13483f08ffb) (w 0x25aa61bcf0315fa 0x2a399c7330f92 0x2a4454047c9872e 0x26024b5c2871446))))))) (q (q (q (q (q (q (w 0x334c38f49818906 0x8f418084ac9873 0x8c4c1423d8bfe 0x30140b340298052) (w 0x17fe6c88b02895b 0x16d261dc22113e5 0x9fc54a4b899712 0x3d6c1148aa4987f)) (q (w 0x6a425b4c478caa 0x344c5a941a985ae 0x6a433c4c4b818a 0x31662148e248353) (w 0x2a62fc23f021d 0x189a236d04f08da 0x3fd22ebc6750bae 0x19b405c4c698442))) (q (q (w 0xd842a480be8cdb 0x29962088a6498d7 0x15d2636c1f1075d 0x13c43424c718b0e) (w 0x208c39e87910646 0x197c3208cbf1042 0x13400a829f049e 0x1ec163885b0882)) (q (w 0x1cbc40587810f3e 0x138423f89431072 0xff46aa43238b72 0x13ac2b9873d0af6) (w 0x5b40b8816f002a 0xd8c0e781d30f6e 0x7ac42a897f0fee 0x1e04435845b127a)))) (q (q (q (w 0x1bdc2a288ab0eae 0x2fa00ac7031f3e 0xecc0e443638626 0x13c634e886487fb) (w 0x21ba320c9e11af1 0x16742d8479185c2 0xbcc0fa898a9043 0x31ce01488d29047)) (q (w 0x190c6778bc70ac9 0x8f4368843698eb 0x170c31f837b029e 0x6960d286be886f) (w 0x76405489931449 0xdec1318ec283b3 0x31dc0ef834d0d5e 0x3aa41ca84070a3e))) (q (q (w 0x10445424c798792 0x20fc29746558caa 0x195463381e50832 0x9843578ea90226) (w 0x31e435f834d06f6 0x147c63b88e70f56 0x7343bc87f3080e 0x5b41e4840b03d2)) (q (w 0x1b3c460882b00ee 0xf2434586be8227 0x187c7788a4a839b 0x31dc79181cd1f56) (w 0x7a436788e71122 0x23041e484070816 0x264c3b6802711ca 0xb3c0898a251152))))) (q (q (q (q (w 0x3aa414287ab00ee 0x77a089c3c90a3e 0x9541ca822f0d62 0x76408941cd9e76) (w 0x3aa414281cd05ae 0xf2420584070a3e 0xf24203851f0f9a 0x2e543588ef28227)) (q (w 0xc1417e82f7045e 0x2d5a089c3c90226 0x19543c541cd8b0e 0x3d04182819d0442) (w 0x8bc0e686b70d76 0x16545ab419d85fa 0x6943e68437069a 0x101c09b8b5f050e))) (q (q (w 0x1b4c1e48113033a 0x30fc089819d026e 0x1b9c75a41138226 0xf241518407045a) (w 0x4de54a89a7054e 0x102420588511769 0x2ea0cec22d0792 0xf246338e5b1fca)) (q (w 0x67411185870452 0x2b9205dc1370226 0x1b1446c41378442 0x33d205dc1370176) (w 0x319c08987630c42 0x1b1c5408b570d6a 0x2ec2c38d230792 0xa443108576826f)))) (q (q (q (w 0x2cec68983950012 0x319c6918a81026e 0xf24363858716ae 0x3c1209bc0bb0226) (w 0xf245408b5f1fa6 0x198c34d8b8c833b 0x1dec4ab8a630dba 0x17ac39b82e50ef2)) (q (w 0x21dc47688e903a6 0x23047918bdb11e2 0x8444698e9f1056 0xf24473892103d2) (w 0x2d5a0ecc1370226 0x30dc3b185870d16 0x239426a86d30d0e 0x22444748a4b083a))) (q (q (w 0xf244738f2317b6 0x7a40ec81370176 0x20ac0898e9f11a6 0x79610888c10422) (w 0x79420486eb1769 0x4dc08983c903b2 0xd040ef86d283b3 0x88c2048bb5069a)) (q (w 0x76609b83c903b2 0xa44005810b16a5 0x2ff47568e4f072e 0xd1c35f41df8322) (w 0x1b820f2c763029e 0x7a45358bb511b6 0x1bb446042a38792 0x23b410882e5033a)))))) (q (q (q (q (q (w 0x21dc46983c91242 0x2f5404d8a90833b 0x2f6c52584191756 0x84458a88c1045e) (w 0x44c0ce88db09aa 0x22444738f230176 0x76415186cd0126 0x380a04dc13711ca)) (q (w 0x26e472809b0b0e 0x10245da86eb0dc1 0x4740ef882a833b 0x2ec1e488e50136) (w 0x45c486409b8226 0x11747ef41df8322 0x9ac11342a389d6 0x103c0b8806700aa))) (q (q (w 0x8bc27684f3066e 0x23b43668b1511de 0x12fc262821d1156 0x2fa415184a30976) (w 0x106c20f87670fca 0x305c3bb87790ef6 0x20ac46083af1496 0x2ec0f482111d3e)) (q (w 0x23c44738f2303b2 0x234c0428891026e 0x21dc0ce809b0226 0x15609b81130792) (w 0x10245da834d0399 0x15411181370792 0x41c3458b3a80ab 0x1543e68c2a80cf)))) (q (q (q (w 0x177202ac3c90176 0x21dc47588e104e6 0x26e3d988d31156 0xcc4083810b0ae5) (w 0x2ee05785871bda 0x161c46d844f0fad 0x4de36580548227 0x307c56880230169)) (q (w 0x54c479419d9696 0x23c439888f282a7 0x76609b8040839b 0x9ae3b8881f02a6) (w 0x9ac151c043018d 0xf243678b5e84d7 0x31a1cbc04100aa 0x2d2a21bc0410d8a))) (q (q (w 0x113e6b289a5020e 0x3f4a2bbc2a302a5 0xb64199836d02b2 0x177421a41598082) (w 0x7a410e82230ad2 0x177216cc0410e4e 0xc242b4836d83da 0x41c07e822f0376)) (q (w 0x102455d834104b6 0x56434c881b05b2 0x9ac15b80410e4e 0x5662bb82a305b6) (w 0x10245da8add0f99 0x1b2c40f41bb8082 0xa8c020815900aa 0x4dc0dd41598aee))))) (q (q (q (q (w 0x8442048341089e 0x5662bb804102b2 0xd04199863f0e81 0xd040208333026e) (w 0xb66363881e8377 0x3144470816d0489 0x21dc0f487270692 0x10410888c10446)) (q (w 0xe542fa8290848b 0x2b6c1be8055072e 0x10411081bb0cfa 0x23840b9838c8613) (w 0x9143bb89cf0612 0x3cb445588c111ca 0xb6456d837b04c6 0x87410881bb0cfa))) (q (q (w 0x102c20383410442 0x9ac15b80410e46 0x3dba0acc159063e 0x5642bb41bb8832) (w 0x16cc2cc803c82b3 0xa3a122c0410e9e 0x10d4131c38713a2 0x1b1c40d869907f2)) (q (w 0x1c9c39181e90446 0xf6c1d1831f04d6 0x41c5a583430666 0x5641e48b350206) (w 0x165c13142d98082 0x206c34c83f9086a 0x145416c8cf1048a 0x41c4578b4b045e)))) (q (q (q (w 0xf6459a83330206 0x1c8c0a983c907b6 0xc7c13580410e4e 0x9160ac83430746) (w 0x1a6421a85970bb9 0x1b1c0b0881b0ad2 0x2d2c117830f04ba 0xccc081810701fa)) (q (w 0x1c9c1e483db166a 0x100c16d834304d6 0x914154804107fe 0x734021815302b2) (w 0x98e2c38572848b 0xf2459a810b020e 0x5660ac8041048a 0x12d2122c4d50525))) (q (q (w 0xf243b1429389aa 0xc264e4804085b3 0x152199ccc70ec5 0x101a1c6c0410d9e) (w 0xe5e020840b0ab2 0xfe602082110815 0x268c04d816d1449 0x104476887705ca)) (q (w 0xa8c0ac826b056e 0x5661ea8b988137 0x96e12d8add0635 0x88c6c28f7f1835) (w 0x6640f6809a84d7 0x26e15b8bdb10ee 0x102c12dc25b0811 0xadc04d88ab043a))))))))) (q (q (q (q (q (q (q (q (w 0xc6e02082a304d6 0x2304108825b07f1 0xadc020826b0636 0x5b44f4425b8546) (w 0x267c47280850f62 0x21dc46082e50422 0x2384455826b0136 0xe8c15188eb11da)) (q (w 0x10412d83db0792 0x26e1518153018e 0x16c477189751b05 0x161c5aa826b133e) (w 0x10c0a980410d8e 0x117472b866484b7 0x319457f849d1552 0xadc2e08c2f11ca))) (q (q (w 0xdb413481730136 0x230443b872705ca 0xe22151c8e911c2 0xa8a18dc3ad0642) (w 0x1f943638dd50b8a 0x1b0c3bd8a630f36 0x23045ed81d911c2 0xadc47681531156)) (q (w 0x84410e822303d2 0x224412d80430082 0x32ea0a9c1cd0087 0x54c04d81d98b0e) (w 0xa8e021881e84b7 0xf647b6425b84b6 0x104151822f0616 0x10c0e6825b0136)))) (q (q (q (w 0x1047ed881e84b7 0x54c12d809b0086 0x2be41e487048617 0xa8c1888af31eda) (w 0x10c12d81530616 0x10e04d82b70082 0x3cbc4f080e10fad 0x10402182210c86)) (q (w 0x3fda04dc09b103e 0x26c0e640e18442 0x7c0db81648137 0x364229803f000e) (w 0x11142d885b502d2 0x158c1108f371a2e 0x104021809b06e6 0x194c26a8bf0803f))) (q (q (w 0x28b470f84150b5e 0x319c1c686c11626 0x2d5c1a6839704aa 0x10400f88d3080e) (w 0xe5c731881e8087 0x10400f88d3080e 0xd3438e40438086 0x161c02084070086)) (q (w 0x10c182881e8087 0x10e020801f11a6 0x1afc6cb8651188d 0x234c36486e70e36) (w 0x10402186c5003e 0x26c790822e8137 0x10c362883d02b2 0x26e020801f11a6))))) (q (q (q (q (w 0x8bc02186b717ad 0x234c0208043107a 0x122c0384043803e 0x18a438f81b30196) (w 0x192c16a82b51342 0x10c50282f70502 0x10400f88d30136 0x1c667487188087)) (q (w 0x3a1c12c87130eb9 0x270c13482d31c3a 0xd446088e102e6 0xf5411783c90e46) (w 0x234c02183d918ee 0x31c5858041003e 0x10c1ed88ab00ee 0x20c7fc409b8082))) (q (q (w 0x30846f188908197 0x9a401a88c111c2 0x1b2c473809b05aa 0xf241ed83a30e46) (w 0xf6406383d5045e 0x10400f88d30086 0x26c17e83088137 0x104021801f11a6)) (q (w 0x3e4c3ff800a8137 0x7c46981dd05a6 0x10402183c907b2 0x2ac440f40c78136) (w 0x50c2e940d9886e 0x10bc18d82310e8a 0x31c47782d301d2 0x23a406588e50d8e)))) (q (q (q (w 0x384c4e788090fca 0x9bc3bb87790ef6 0x3264292826904ee 0x5cc06c88911002) (w 0x9ac10888771182 0x10dc476881f19e2 0x22ac12382fd0a2a 0x234c39188eb045e)) (q (w 0xf641d18727003e 0x10402183d507b6 0x10c1e488e10136 0x14cc7e0401f8082) (w 0x7c2bb40418816 0x10e0c78a1c803f 0x8bc04dc34117f9 0xbf417b8a0b0812))) (q (q (w 0xf0c04d8408818f 0x23946ce875e8137 0x6446ce819c8197 0x26e0a380c70136) (w 0x37441298ecf045d 0x217c43540c7850e 0x2bc4c980c481b3 0xf32062c009000e)) (q (w 0x36d44694143843a 0x7c04780d882a7 0x227437c88a481b3 0x59600f8bcc82b3) (w 0x18f205bc0b711a5 0x7cc43741b3853e 0x7d444741cd90e6 0x218a0e6c1cd03fa)))))) (q (q (q (q (q (w 0x1f6c4a3895f08fe 0x1294026808d0e96 0x7c43587e7093e 0x23f461a88f8809b) (w 0x94e17d899483bb 0x3d4212ac37d156d 0x23ba106cf53041a 0x16f4477425b8d66)) (q (w 0xa0633e85c284ef 0x23ba151c69711dd 0x1a4c47742b58d22 0xb5634688ee85a7) (w 0xcd2184c01f07f5 0x7c371430b8cfa 0xcd600f86dc8637 0x23ba1b6c01f0dbd))) (q (q (w 0x19f4281438989f2 0xe5e28088ee871b 0x199a1d6c68f11dd 0x7c33043d9803e) (w 0xfee00f870e87f3 0x1c2a1ffc01f0cc5 0x7c3864435803e 0x122e34488ee886f)) (q (w 0x19a21fbc01f07ed 0x7c453449d803e 0x13e600f87c2894b 0x1702280c67d166d) (w 0x19f458945038cfa 0x14ce33e8b2a8a2b 0x23ba2acc01f100d 0x22bc47745699882)))) (q (q (q (w 0x165600f89408aef 0x32f22dec01f0ead 0x7c3c045c1803e 0x177600f88668b87) (w 0x21aa2fac01f1285 0x7c397461f803e 0x192e00f895c8c7f 0x3422328cccf11dd)) (q (w 0x19f467a46558cfa 0x198e67388ee8cc3 0x353a332c67d19ed 0x19f466046678cfa) (w 0x1a1e00f89848cd3 0x3722344c67d1b05 0xe44477468b803e 0x1a3600f8acc8723))) (q (q (w 0x1472347c67d1c7d 0x7c4b7451d8cfa 0x1a4e33e8eb28d23 0x23ba34bc01f1371) (w 0x7c4e546999d82 0x1ac600f89cc8d5f 0x3ad219fc67d067d 0x19f429e46b38cfa)) (q (w 0x53e33e814e8a7b 0x369235ac01f13ad 0x7c38046c18cfa 0x1b1e00f88608d8b) (w 0x23ba366c67d1a91 0x7c3bf46cf98de 0x1b7600f8a168da7 0x3a4236fc01f10b5))))) (q (q (q (q (w 0x7c51b46e1803e 0x1b9e00f8a268dc7 0x28fa375c01f1365 0x7c52a46ed803e) (w 0x1c1633e8a808e03 0x25ea22fc01f08bd 0x3e54477470b803e 0x1c3e33e8cc68e1b)) (q (w 0x36ea38dc01f1515 0x7c42c4723803e 0x1cbe33e8fc48e4f 0xf7224bc67d092d) (w 0x19f42d343dd8cfa 0x1cc633e8f688b4f 0x23ba39bca4911dd 0x19f45c74741a002))) (q (q (w 0x1d7646b88ee8eaf 0x144200bc01f002d 0x19f45af45118cfa 0x46600f81188ebf) (w 0x10e23b1c67d1675 0x19f404e4439803e 0x148e00f8522813b 0x20c20d1c01f0345)) (q (w 0x7c1f44767803e 0x193632688ee87d3 0x12a209ec01f0279 0x7c38444a9803e) (w 0x138600f84e08e13 0x1812304c01f0c11 0x19f46a646058cfa 0x194e33e86528edb)))) (q (q (q (w 0x23ba22dc01f08b5 0x7c4b440eb81d6 0x1e0633e89b48eff 0x2c723d5c67d1725) (w 0x19f448d47b18cfa 0x1f9600f8a708f87 0x1ab2277c4ef11dd 0x7c1b746ad803e)) (q (w 0x60e00f818286df 0x2432400c67d1529 0x7c09848078cfa 0x206e57c88ee8263) (w 0x23ba293c52711dd 0x7c580481f9212 0x1f7e00f87de9063 0x254a428c01f120d))) (q (q (w 0x7c6614859803e 0xcbe19788ee90b7 0x23ba42fc67d12d5 0x7c5f9459f8b3e) (w 0x218e00f8bea90c3 0x23ba23dc47b11dd 0x7c4084867972a 0x21ae00f8c0e9023)) (q (w 0xfba399c67d0e65 0x19f43fe43ef803e 0x21ce5d088ee8ffb 0x2d9a040c01f0101) (w 0x7c09f488f803e 0x229e33e8d12827f 0x23ba454d05711dd 0x19f45c548af9782))))))) (q (q (q (q (q (q (w 0x236600f89a891af 0x312a483c01f15c5 0x7c19149098cfa 0x5600f80148647) (w 0x69200fc67d0c81 0x19f40f241a58cfa 0x77e33e81de83cb 0x23ba199c67d0665)) (q (w 0x2e9471e407180e2 0x19f643a88fc8c83 0x2a22020c3050081 0x18b41fd48758452) (w 0x18fc2dc8c8c91df 0x246e2f5807a921b 0x23c41fe884b11e5 0x23844558fd70af6))) (q (q (w 0x16a420449218aaa 0xd541d183bb11c6 0x212c479893d0392 0x15142bd86cb11e2) (w 0x16a40c4484b9156 0x57447149419096 0x57601988e100aa 0x3ac41e4883d067d)) (q (w 0x15540ae433f806a 0x3e7c01a8a6882bb 0x154758415d82ba 0xd4777483d9f3e) (w 0xcc4708fd7107a 0x251e6958fd69287 0x3c1416d895b18b5 0x1a6c28a862d069a)))) (q (q (q (w 0x1dac75886db18ce 0x25044a380351f3e 0x23840ae88f11286 0x316a0aec5450066) (w 0x9a4475832d121a 0x14543168c0b1e82 0x243a196cb5718ce 0x17cc2bf857d081e)) (q (w 0x94437b885b09e2 0xc1472e8a868a2b 0x23cc475851511da 0x10d228ac5e906aa) (w 0x19d42f9c3a30c5a 0xe6236dc305146a 0x1a04263831f1b36 0x1b6c3b285b70a06))) (q (q (w 0xcd42f48515050e 0xd5442288551076 0x68449e85bd0bba 0x151419688f30dee) (w 0x23c40ae884b1156 0x24f42ab8db2850f 0xcb6478815d0a8a 0xcb447981db0511)) (q (w 0x36cc05f828711c6 0x7bc19688f30aae 0x1514478828711c6 0x23040ae884b1156) (w 0x238a0f7c6cb006a 0x7dc0fc887717ca 0x23b400f88f2850f 0x234c2a29011065a))))) (q (q (q (q (w 0x23a436588f103de 0x224414385530da2 0x5744258b7f0aae 0xf740f2401f9156) (w 0x79633389c50792 0x1a040b8816f12c9 0x1df4460842f149e 0xcd467c85e90422)) (q (w 0x21143a9883b11da 0x187c2ee897106b6 0x1bdc0d0893d0b7a 0x21dc00681e511e6) (w 0x7c4718be508da 0x155c2a9854f1122 0xdfc455854516fe 0x5740f788d31096))) (q (q (w 0x1b4447486cb11e2 0xc4c1438830801b 0x15542cc85571122 0xea41f9875102ba) (w 0x23cc00688e11156 0x7c2aa832c803f 0x2484143401f96fe 0x2dfc00688ab03d2)) (q (w 0x24820b7c5571122 0x36f20f2c00d0b52 0x10d419a857d06b6 0xecc0d083fd127a) (w 0x1d440ae88ab0a8a 0x1a1c42a884511e2 0x169c47941ef91c2 0x33e42d988ed03de)))) (q (q (q (w 0x15542ab88910a9e 0x1382196c1e5001a 0x37ac475842f04d2 0x12d4218845d08d2) (w 0x1dc5ed86d10222 0xd2446088e50d86 0x2f9419685ad0422 0x187c3a9816f03ca)) (q (w 0x23840ae88ab16fe 0x7c471800d0ea2 0x7e5e48660801b 0x21da088cb4307b1) (w 0x884415416f96ca 0x22420f2c11d1696 0x19a46358497180a 0x34473815d11e2))) (q (q (w 0x36dc4bb432d8b0e 0x188c1d18877189e 0x20ac472871f041e 0x2e1c2b1902d092e) (w 0x7a40f288e3065a 0x143c2b689751362 0x1eec2c3801f0a8a 0x239c30f87f70b7a)) (q (w 0x1c62236c15d001a 0x131e5c384970dca 0xcb228ac00d0b0e 0x301444888ab03f2) (w 0x342c38669092e 0x1ed404b8fee865b 0x8444d58bc50226 0x62c005832d11c6)))))) (q (q (q (q (q (w 0x19a424b8c051056 0x15cc03185150b33 0x7c473852908da 0x11b608e800d0b0e) (w 0x15cc031811d0b31 0x1fdc236852b09d6 0x15140ae88e70c3e 0x18e0068587003e)) (q (w 0x21dc47180c112ed 0x84424f84a70746 0x239438f81e9041e 0x40b424b89fb1056) (w 0x18c5c3855b0ac6 0x1fdc236852b09d6 0x16f430f87bb0fce 0x1174473815d0a8a))) (q (q (w 0x18e0068587003e 0xe3408586211031 0x2e1c57586690a1e 0x1d443fe86651056) (w 0x161c00f80630512 0x5b45634063801a 0x7fc275857315d6 0x238c18981f91256)) (q (w 0x161c473875100aa 0x372060c89111e2 0x25c16d822f006e 0x311477183d907aa) (w 0x12ec5eb8ba311da 0x2d543d8811313f6 0x23040c582110016 0x23842b989fd14f2)))) (q (q (q (w 0x238c296805509d6 0xcb441487530fee 0x224406085bd0c3e 0x123c3168497180a) (w 0x22ac2a287310cd2 0x161c00f88e702ba 0x161c2638063001a 0x1a2c6ab4037801a)) (q (w 0x238447188ed0d62 0x1f445758211189e 0x12a420d88c111d2 0x5b447285b30c96) (w 0x15cc24b876d0912 0x116c2de87bb003e 0x11e429684ed09d6 0x2244143866511d6))) (q (q (w 0x1fdc5c385850ac6 0xdc47986f70c3e 0x34473854502ba 0x2a4469401f9156) (w 0x5b40c584250016 0x26ac5a583b100b6 0x10bc11b8e6880c7 0x300c3c4880f11d2)) (q (w 0x23b43a2878309b6 0xbb417082e706ae 0x24dc5fa82db05e6 0xa1c43b806311c6) (w 0x22ac2c2866508c2 0x177440485bd0f76 0x1b5437b85c30eaa 0x158c448882b024e))))) (q (q (q (q (w 0x7c08e8b870ab6 0x34473803711e6 0x139c476401f82ba 0x3a1426485b310ee) (w 0x69c21a857b0afa 0x10240b683a30356 0xd6c0a482111696 0xc4c09081270296)) (q (w 0x4741aa88f11122 0x15ec33280628153 0x18e20483a31aaa 0x15f467c84c911d9) (w 0xd646aa84350af6 0x82c03188e30776 0x22ac0548c050aba 0x170c3aa88550ede))) (q (q (w 0x211419a825106aa 0x239c0d086f70b7a 0x7c478893d001a 0x15140ae803711e6) (w 0x136c33d4063823a 0xb6c32f862d11da 0x1bdc1dd84c3086a 0x13c447640a98bd2)) (q (w 0x3063328c2511d6 0x3041de83bf0599 0x301405488e30442 0x18c460882b024a) (w 0xcd412888551156 0x68437b85bd108a 0x23c449e800d11ce 0x57401b88f3003e)))) (q (q (q (w 0x84446e40638a8a 0xecc1dd88e111c6 0x82c18940dd8746 0x30460241278422) (w 0x49c455800d01ba 0xdc47988f1127a 0x52600f854502ba 0xacc21181750e21)) (q (w 0xd6c0f7874d0bee 0x238440981491122 0x15fc57587d1081e 0x3746aa84350af6) (w 0x170c3aa88551156 0x116c220893d04a2 0x16f442288f1066a 0x13b4275801f0342))) (q (q (w 0x187c3fb80630a5a 0x57401b88f30dee 0x52600688e70a8a 0x7c47880151121) (w 0x239c01b88f300c6 0x560a488c1001a 0x238c48782210181 0x301423c80a9081e)) (q (w 0x13b40a488c1002a 0x18c22d852d0882 0x68449e833504a2 0x21543fb801f11e2) (w 0x1bdc2de861f108a 0x34473803711e6 0x362a288ab02ba 0x13cc652808903a9)))))))) (q (q (q (q (q (q (w 0x110420f84ed1432 0x1fdc3a9845b0a5a 0x72c51440158c3e 0x309462b88ed10ee) (w 0x239410b87e71182 0x1ea40c18ef6803f 0x1a5c1908365059a 0x7c294841d1536)) (q (w 0x85447288e1002a 0x187c46083f31876 0x177441d885506aa 0x16f4422833504a2) (w 0xc449e869d0dee 0x155c47381470a8a 0x11e400685610b22 0x40942dd4015980a))) (q (q (w 0x7e3c2873d194a 0x20343a2863b0b81 0x7e1d58435003e 0x16ec2e083b909e1) (w 0x1e943e387cb0f0e 0x1a5c2e3801f064e 0x215429484411536 0x170c3aa85dd1076)) (q (w 0x16f4422833504a2 0x24f41ac869d0dee 0x7e094812b0a8a 0x23b447083ab10c9) (w 0x13ac5838f1511d6 0x239c018852b0cca 0x16041da81c880c7 0x7c29684ed0fa2)))) (q (q (q (w 0x5447180630882 0x3014473859108f2 0x340cc85570ac2 0x94430f87f71182) (w 0x1bdc2de8845066a 0x1514018893d0d3a 0x7c40a681d2802b 0x23b443b8bdb0cba)) (q (w 0x10344368d9d05fa 0xe8c1e98c9b086a 0x2244189821d0812 0x21543a98335002a) (w 0x187c1aa875b108a 0x1b5434e893d0b7a 0x1bdc460800d0a8a 0x40ac47240158062))) (q (q (w 0x21dc64c8c6d02da 0x1fdc29684eb133a 0x166c448861f0ea6 0x157c2b188e7102e) (w 0x544788555170e 0x342a286f70062 0x1e040e540159182 0x26745c388c1094a)) (q (w 0x3400a88f30abe 0x20f450a401f8aaa 0x1d4424b8ddc8063 0x21dc0f88031003e) (w 0x2e1c2af899d102e 0x342ce88c10aaa 0x7e448801511e6 0x31fc1c6810b073d))))) (q (q (q (q (w 0x1ac0ed8f150c42 0xa2433483d1030e 0x2f5a031c59d0ea2 0x7a447187b107b6) (w 0x15cc0b6864b1132 0x1d4c3fb87b709d6 0x239c40b80310c3e 0x23c4448859d1182)) (q (w 0x54479801f00c6 0x3ac41b140a9801a 0x169c2d9821d11c6 0x18c478859d0a8a) (w 0x290c43b81f1003e 0x3400a88f30152 0x1b0200fc8911182 0x23cc00f8563042e))) (q (q (w 0xe3200ac00d002a 0x6042b881bd01fe 0x16445c18489092a 0x155c2b08c050aba) (w 0x7e0068015040a 0x18e20b849501f1 0x146c56880cd00e5 0x78403184150a9e)) (q (w 0x16243f885b31bf2 0x7c031c2050302 0x23ca00ac015001a 0x2b6c478401f9aaa) (w 0x239c47487df00e7 0x1bdc1728ac9037e 0x138c47688f310ee 0x3d445cb80c90b0e)))) (q (q (q (w 0x2a625d89dd11ca 0x113c060c5b71851 0x10742f5840d0ab2 0x6fc29388e91b3a) (w 0x15a447380550c5a 0xdc5bf85190a1e 0x239447688f10976 0x16cc35c8be508c2)) (q (w 0x23047018f1b04d6 0x22ac0fc81eb11c6 0x2d94448858703d2 0x2d9403184e48193) (w 0x294438e40cd8192 0x7cc4718c5707b6 0x224406480cd1182 0x3262c381e916ca))) (q (q (w 0x1024602815f1db9 0x7c41ed88910b62 0x161c0f488c1177a 0x2ca2066c0c910ee) (w 0x3b74379834d02be 0x7a41ed819b0e3a 0x3e606683ed0b0e 0x2f140cd8b7b0e39)) (q (w 0x161c0f480f907b6 0x3fe2f58f7481f3 0x1eb42ae89751ccd 0x238c0fe88910b66) (w 0x161c0f480cd01f2 0x3dd2066c0c910ee 0x234c06580f98fbe 0x8bc28686a705b6)))))) (q (q (q (q (q (w 0x239c47889e50f9a 0x155c2b18aaf11da 0x225c07084bb006e 0x238c61d8a0f0b66) (w 0x7b40fd88911182 0x21dc06688ab03ee 0x7a438185870192 0x3f5c07f899a806f)) (q (w 0x32601b88f303d2 0x23aa065ca5f1fb1 0x17ac47486510192 0x23c406585bd1942) (w 0x124c24488ed0ac6 0x151400a88910976 0x1f3c14385b319f2 0x105401b81e91fae))) (q (q (w 0x21dc26e842a819b 0x23040f581ed1122 0x33645581e9019a 0x14e2070c1e902ad) (w 0x1184287803715d6 0x3840f48c1b0b62 0xcdc7ec83ee81ff 0x3fc16d8d9d0136)) (q (w 0x153c47684bb11e2 0x16cc2d88c1b0a0a 0x22442308f1b1c06 0x23cc0f48fd701c2) (w 0x213444840e1806e 0x22ac070887703ee 0x38f443b40cd819a 0x23040f581ed1122)))) (q (q (q (w 0x1614066c8ab019a 0x3b5c2718b9681c3 0x7a407080cd01ff 0x160c271803c8293) (w 0x5241be837b172e 0x3340f4840d175a 0x23a201ec0e10c82 0xb1439184370466)) (q (w 0x16f43cd8855037e 0x26c4708fd912f2 0x23c406e81c905b6 0x3f5c01b88f311da) (w 0x37c03b809f03d2 0x138c15584570aa6 0x2e5c048843d122e 0x22ac066857b03d2))) (q (q (w 0xc5407086411122 0x3fc01e830311a6 0xf606681e901c2 0x114c01f80cf1141) (w 0x158c1b985b502d2 0x29cc60f403f9842 0x21dc0fb88911b5a 0x31a204dc8ab007a)) (q (w 0x21dc0fb88910b0a 0x37e45580cd007a 0x23ac070c65111d1 0x270417280c90fbe) (w 0x2d0409981c900be 0x239447689e302c6 0x277461280dd1d42 0x23cc7eb88e7172e))))) (q (w 0xfc478857b006e 0x5a41b584bb00ee 0x7a404d8445019e 0x224406680df1292) (w 0x22ac01e887703ee 0x7f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,220453289410566),(6,14563901555),(7,304569822880349689890512035865),(9,6125540258811087567217190901202984),(10,1777779),(11,130868618266211813188427790),(15,14020660469653528346684),(20,1058448728514551943),(24,14362591295),(25,516155),(26,1433759),(27,2072609),(29,65289410679054060817121415),(30,869282149727084577),(31,963876433800953889),(32,76171219020313594237935776),(33,96218006151307),(35,128654806835287),(38,20771662175345084618176592982422315026),(41,132505648357576),(42,139102583791803),(43,65289705903537476936605844),(44,586846450401634976841080094856),(49,119307683209368),(51,16443138203),(52,62678001901639),(53,120959836577949),(54,76473413581726353521352849),(56,9335115480016474161266),(57,983154),(61,13208386729564038815782),(62,117578587760862821385158673),(63,129206509060238),(64,15975173127648921772049),(72,87971601719435),(73,639039),(77,869282149727060001),(78,76473708761182572816007283),(81,968370137890807943),(84,995410427218190383),(86,113809051148334),(87,15704932475),(91,569514684244995685410338291758),(92,1049465168827113642),(93,139103925911675),(94,129206710657163),(95,5131994360217860191244143227764768),(96,1098993769745629283),(97,4612231017211466842174),(98,128655411011707),(99,1058448728514576526),(101,1135028065933713531),(102,120959232344097),(103,114910240563337),(107,66498631664601462463430801),(108,36875152363058853505654810),(111,936854836036730913),(112,1062978718232625254),(113,62870636630567371377090700),(114,129207784562827),(117,9335106464570614079602),(124,299615948062277061268774191118),(125,65288635807717673672032392),(132,72846414644858892733243558),(134,103366643605651),(135,8670811983992216232071),(136,111230510447901226903773232),(137,16980517024),(139,111063292403859),(140,4501298322049528627232),(141,995394484165582994),(147,136350247673913),(150,3172948079714691530758),(151,87421711753366),(152,62264992921919872395632666),(155,139104932602043),(158,960738189015429097558074720273),(159,53170438334111096570304130470648160262),(161,12953542813),(162,10604486719),(167,626472622134709627167352127603),(169,1058448728715903022),(170,1053963272909848659),(172,1135035759159369752),(178,4501514517922997321776),(180,66801121396443998319747208),(181,8356949506672030891834229574074393),(183,16979795984),(189,2139948428184489377798),(191,106115422740637),(196,12550668351),(198,1058448728715944075),(205,120960776151197),(206,529900603615079837267882344592),(207,139102651064474),(208,136347831410803),(209,20272897302118196079244914038539501586),(210,626472622134709627167687671923),(212,8892267506061763010702),(214,8855148803289835233310),(216,116560246309013),(217,33853944816841031007215656),(219,121508719665298),(221,936862531476611143),(223,1892466),(228,4612231017210392854588),(229,113259361591311),(230,711652313672458273),(231,10551816850933027127318),(232,10551816850933027127310),(233,10551816850933027094542),(235,1139540460714762354),(236,139104396075189),(237,139103993274583),(238,886437612163849164542370693178),(239,7896116294039060602995),(242,963876433935155223),(255,344402311548263275997368441055444105166870),(256,113810124972060),(260,869291496448450713),(262,927847636915314703),(265,10537345169),(266,869297544769020057),(268,1085473625619013777),(275,222104838832168),(286,8892371099300633370793),(288,1058470171273437386),(290,132505044123808),(297,1085496714558021798),(298,931005871429888224074912694385),(301,134704470073458),(305,16980263066),(307,4464512927989814886425),(309,139104932602001),(315,129208120270962),(316,17531121683048928624328710),(320,15705333875),(324,15704481907),(326,1292581477406097430),(327,86440483710397902728937489),(329,132505044336782),(333,60486364449180741304786930597185806368),(334,517290344743235863483545633632387133505593),(337,124808731189362),(338,103915929821352),(343,8117513250619136376978),(344,1135037413930401981),(346,15235440754),(358,2361439975203838165016),(360,1139543211306016972),(361,15235178610),(362,134705409843314),(364,76473192036149335736828076),(373,1040437628540108969),(376,842269899086971035),(378,33851841631294956146851856),(388,11806208975238511067168),(389,98968060182643),(393,136352327991353),(396,1080969475833340078),(397,1693419987324829752),(401,168800327052468205535967923757864364359718),(407,1099007514245226610),(409,5132046387552089907998960790126707),(410,1693419988130267224),(415,76473745411446100766646335),(418,6937411062853300203674309803769935),(420,10552406893405934174267),(425,83570534375447),(435,864778000343892001),(436,297122838540062315287765139462),(438,1693419988130267192),(439,160950945671124438110993334289),(442,10588980570453130428442),(443,136352328261805),(444,1080981022718935184),(450,16913350779),(451,11585104750433446281258),(452,14295916658),(453,11585104750433446215706),(454,963886882650996851),(456,1139534964834394226),(459,14161174642),(470,134704335839346),(471,86441110967250403264217105),(472,120959232598175),(480,8671005660219488985288),(486,12550668445),(492,1657386792527724592),(494,1139547061341495411),(497,14497153184),(499,1765436345381347334),(500,11806564761258609205280),(501,279798327561762288056119066655),(504,14508844018487257410486286),(507,11806208975238779568160),(508,1657386792527921232),(509,14020088513050138345532),(510,37783396492987538264776733),(511,1657386792527921200),(514,139104395919438),(530,94909310753730187271462938),(533,114359947960465),(535,128658296430691),(538,14020088513050675347516),(540,11806208973589243486237),(545,8633913992795529773222),(546,118760209195161),(547,1103480874954039442),(559,931005871798895159290219675704),(560,120960507437201),(562,3911074576429740081158),(569,14094123083),(573,869297544567668850),(576,579414275919353914632118304928),(579,1085481323139948679),(581,16443400306),(584,968387730009702535),(587,130306490867827),(588,1080969473349263407),(590,1657386792259289136),(592,13577884615423382650984),(593,1504246261309063182),(594,4501284794756294164494),(595,1504245711217672206),(596,36876037923889975262691350),(598,7527100328527640297608),(599,86441406191734919298015257),(606,1837530776011939919),(608,228711304773754),(613,76473266012298258220015771),(616,1139543212648177871),(623,132505379938449),(624,4501487493026295562282),(626,139102717714577),(631,8338874180054748971122),(632,37783396492999086156791868),(636,19647110820264355939139598),(638,1058472919917772935),(640,1103499570611110003),(641,15436898419),(645,7545972485668694533214476156960818),(648,70730056581745549841088627),(651,1085495068377948360),(654,134705007009907),(655,106115422871725),(657,19647221500728248306376718),(659,1139531664957284466),(662,1540279456911474710),(663,1540279456911376406),(664,1540278906820018198),(665,9335169523761758765171),(666,11806479192865622130720),(667,864778000343957537),(668,623996740321928744308330168472),(669,869290946961080462),(670,75264192555660301204463731),(671,105563720744993),(672,109411608748178),(675,842274846889312426),(678,71335294236808805858263178),(680,118760746262673),(691,6973707025061889966239),(692,139104060350578),(699,1139542662825287794),(712,14832697501),(714,34156139369251542462447686),(715,711654513233231905),(719,1139527816330846322),(720,109412398910643651826237482),(721,13892788369),(722,129207381516427),(734,27716960318),(737,28992028734),(744,132505111232672),(747,72846488553457116522037415),(749,8892380109248801398926),(750,28186722366),(753,1139513522210095258),(758,33853944816850376856010792),(761,14020592953043184468084),(762,27918286910),(764,297139463225581012236298698758),(765,1121502421832769696),(767,9335151512113034797232),(770,8670811975195317854323),(771,9150634525730845032608),(772,792352656434416184639904743456),(778,13355992207350704087117),(783,28723593278),(785,12618608822715979284559),(798,33853944816841031007174696),(799,28455157822),(800,1253521),(805,4501284794756294197270),(806,134702725021810),(807,9335169526511208628397),(809,8855504637148823773299),(810,70730277978735121238950003),(811,932341891634372743),(817,76472675608380615521681522),(818,129206979240051),(820,9335169523761758806131),(822,8892398124748231794858),(825,130307833176253),(830,8855301948774091194429),(833,932356185352691847),(835,27716902971),(836,136903761936499),(837,11806208973589042167833),(838,19647258394225192691040270),(839,842269347921617011),(840,4243233078742872473638),(841,9335169523209788039283),(842,1927609368179515454),(843,4501528034770401509438),(844,864753805920100416),(847,9298240006267967209642),(851,869290946692645017),(852,13490135185),(853,1085494515534741673),(854,302091525540458036136190812174),(855,227056869531710),(856,3947895998188437635101),(857,9335169523759611019379),(858,549472143847866394),(860,139102717730961),(862,846779546028318867),(863,9335151511563211866284),(865,10551803340134145040398),(866,481918149437308975),(867,4501298322049797062688),(870,117661637386355),(871,120958829617266),(873,36875152363050607101296657),(875,93469629595694),(878,4243233078743140909098),(879,4501284803553461092390),(880,4501361364196363853846),(881,549472143847800858),(883,23878683284360327426474001),(884,1139543212648136782),(885,2398346971400487747601),(886,2398328957001978265617),(887,9187577545777718304952),(888,128655343706227),(894,14905261979072161218600),(896,36875152363050607101263889),(898,846779546363838579),(899,33853944816850376856051752),(900,34156139261164601313984526),(901,36876406930824644304166929),(902,76171182131333993711485042),(903,1139543209829310579),(904,28110587807869520008265734),(906,9150422813657874776121),(909,4501550546720553156664),(914,1058448727910498350),(915,4501298318750389633041),(916,1139543212648112304),(917,304567404733508494113661730833),(918,1053955575053140115),(919,626472622171607639805522198643),(921,5132063720829809704225343093735539),(922,11806425149670160719904),(923,1053963273379627122),(924,5131969624989615292575822041571342),(925,8671005639326553186472),(926,213856219643910),(927,8486466158039661658246),(928,120960709116018),(929,218254266155014),(930,213308745809960),(931,220457719136328),(932,222652312666118),(933,224851335921670),(934,224853617901608),(935,14228791441),(936,12483256435),(937,3514655),(938,3547451),(939,103915862507635),(940,4612194984015730008106),(942,70729060313450380912541810),(943,846779546699382899),(944,927828394523099279),(945,134702188085363),(946,9298240006267967332527),(947,11806208973589243494429),(948,8671005660219421343883),(952,128655343083563),(953,13873068562588591915064),(954,3383583),(958,1085496718383587543),(959,911196410293036462894704099358),(961,216057524879400),(963,220455571390504),(964,3186983),(965,139104060186811),(966,3186987),(968,5608458752491461664792),(969,32038452888361113923944458),(970,164378196393990),(971,5801279234161443803774831741747232),(972,11585037196439035658266),(973,3481903),(974,198094285300995605387404460046),(975,3547439),(976,113809252556943),(977,3186995),(981,842266599142604915),(983,3383611),(984,1139545410664398963),(985,1523775),(986,932333094467453063),(987,12618117929806504124441),(988,1139543211641364653),(993,1139539912904876147),(994,3547457),(996,7637668203528969142410),(998,106115288629401),(1001,76170997623352613364146330),(1002,16711630971),(1003,139104395919520),(1006,130307833077937),(1007,299615645461887276137289482254),(1008,1117024664621293736),(1009,1139516821147631786),(1010,4501528034769327603762),(1011,3514703),(1014,129206509445262),(1015,120960171851915),(1017,3449175),(1018,1085496717980688557),(1019,3514711),(1020,113261375897615),(1021,1139543212648317130),(1023,70729023428980979902242951),(1024,1139513521673158771),(1025,623996742093032377856596467912),(1027,963881381267652723),(1028,3449191),(1029,3481959),(1032,4501487472134567878682),(1034,198463056855046),(1035,117657944973335),(1037,9335137998013537263730),(1038,3481963),(1039,1139531664151781490),(1040,139102717739165),(1041,4612194960923368349713),(1043,7627097208897392872371151748735037),(1045,117658348617751),(1046,96768768532615),(1047,139104597278781),(1048,4501298322049797128224),(1051,14161436786),(1052,3416435),(1053,3449203),(1055,136353804386393),(1057,36573880323514957748928556),(1059,1053957225595887754),(1060,7932816108707785031814),(1063,7637672709877576908938),(1064,13577312604387052888081),(1065,1053958323832209555),(1067,13356510174086020554794),(1068,4501487471584208085018),(1070,1085495067438088337),(1071,626468692609102397974414483571),(1072,299615645498780756036223762457),(1073,36874635854224789638209553),(1075,869297544567799922),(1076,4612194984014522073136),(1077,36876406755174912585228320),(1078,132504104632497),(1081,71031291772857637833588850),(1082,9298244509315087335593),(1087,1121502421430042769),(1091,11806997106822568337440),(1095,13577312604387119996975),(1099,120960775872665),(1107,116010557792371),(1108,1139539362612633714),(1111,581896201401813011123535929458),(1113,120960776151199),(1117,9298244509318174343337),(1125,1135009371148263485),(1130,864786795631353905),(1131,9335169526511544508531),(1132,264938815628608141921186193434),(1133,139104395845792),(1134,103366643679391),(1135,118761417474251),(1143,14020592917858610806844),(1151,911196412063923903318952042561),(1155,2474614922591174970211668009943066),(1156,7637762792865307517043),(1157,11585118260681968443421),(1158,36876480735830733566230570),(1161,10551893420373096783894),(1162,869298094189404320),(1163,118760745984145),(1164,3793251339715486174726322009661454),(1165,108203325485551235583762470),(1167,1035941726299480203),(1169,9335137998014611366099),(1170,1139543212648104124),(1171,1121528814205796521),(1172,36876702119275415650943024),(1173,5821678020403366336922085264457753),(1175,12322780866295170981919),(1178,12618608887587232473170),(1182,4612231017210124419128),(1183,10551803340134145040406),(1186,869298094256513184),(1188,14832836817),(1189,113813011112078),(1190,11142342353119804121105),(1191,9187564042675350528200),(1192,2629919),(1194,9334903784441547784225),(1195,3449209),(1196,3088705),(1200,8892389095555858817184),(1201,936862535235526801),(1202,2140056527769685803014),(1203,1121502422638174368),(1206,132503232192558),(1208,36876702132791713634910270),(1209,129207381934287),(1210,119311240405195),(1211,11806208975238779502624),(1212,233104854622267),(1214,4501514496481178279968),(1215,3547423),(1216,37480722275687667310362664),(1217,1058448728514674830),(1219,11806425149669892284448),(1220,96718677764131256539545629),(1221,562985691509030944),(1222,932333094467477639),(1223,111225787599529898595065903),(1224,1085488470905446604),(1227,34456304550111119189278738),(1228,1035945575999725773),(1229,4612194984016132833342),(1231,139104932716704),(1233,14508844018487257410519054),(1238,121508920787008),(1239,1139543212648366288),(1240,14765260954),(1243,114362699481241),(1245,842269349062525062),(1246,132505648357536),(1247,720663361889706070),(1251,9187564032779678744752),(1255,3416379),(1256,2580767),(1257,76169447916704787734986908),(1258,3099395317540793450536),(1260,139102718124192),(1261,1040449725382910154),(1262,14832771279),(1263,139102113751193),(1264,16980353224),(1267,139102114128026),(1269,37783101309046415067316241),(1270,4612194960923368480800),(1271,869298093987979409),(1272,12885418031),(1273,120960171901081),(1274,16980476092),(1275,235308374245423),(1276,299616551602750575809202159648),(1277,1139530016965148832),(1279,217903743633626957657296551958),(1280,3383639),(1281,6490995067490967796546843202420768),(1283,3416445),(1284,136899936362641),(1286,932347937941610635),(1288,96718529974004235079254033),(1289,106114953126063),(1293,5756032738067560767504),(1295,1062978719843836079),(1296,102815008759955),(1297,1058470170803527855),(1298,1139516821147631770),(1301,102815008735374),(1302,1058448728581857446),(1303,106115221545105),(1304,1139539912099848367),(1305,111063224967282),(1306,1085473625686343855),(1308,3383631),(1309,12953313343),(1310,1932092074401251350),(1312,129207180583116),(1313,14429692049),(1314,1085473624679514269),(1315,1139543209829310624),(1317,217903743633626957657296543758),(1318,1058452027854921882),(1321,8486340029205837258813),(1323,1139539913509134509),(1324,9150670557827942449320),(1325,87971601817735),(1326,102815008792726),(1328,1085488470704095408),(1329,3481969),(1330,9335169526511208890573),(1331,36876702119275416187813944),(1334,851283145722814619),(1335,842266599142613106),(1338,1040445877024571527),(1339,279798327893830694733579763729),(1341,23878056036510077672480790),(1342,1035945575932190859),(1343,8892393620597305336007),(1345,34156139369243293977493518),(1347,9298244509318241452204),(1350,623996742093032377854448730280),(1351,1053957775351300234),(1353,19647258394216945615552526),(1355,1085484072120484009),(1356,932332543839166602),(1357,13651153631026661179442),(1358,118211661627592),(1359,968387732895285383),(1360,7933032307878446350474),(1361,9298010295746184970396),(1362,1035924683063902376),(1363,1085497266461343889),(1365,102816753819802),(1366,14765260889),(1368,2039894),(1369,113648177664781274600841272),(1370,1121528813803217103),(1371,931005871429888224074912858225),(1372,8633918497494601515146),(1374,1918659564040838266886),(1375,32340684347767820887670790),(1376,8634044613675988443274),(1377,91277847263391892178780174),(1378,136354878636147),(1380,1761394),(1381,933974),(1383,1080994218402054316),(1384,117657945956491),(1385,12322888959833724805134),(1386,1121502422705283248),(1387,132504104607790),(1388,114363102060679),(1389,2039922),(1391,1058449279075696686),(1392,8633913992245169733770),(1395,76171218835662161023672476),(1396,9150639005139001606187),(1397,120960373448863),(1398,16711917785),(1399,132505379938511),(1400,1135036313143730330),(1401,9335169526511544410281),(1402,129207784136843),(1403,129206509420686),(1405,968387733096882311),(1406,1139543212648317098),(1409,1139544862318485724),(1410,132503030800430),(1411,16174522521),(1412,6862972516324592582815),(1414,139102315430088),(1415,307042983687456023622700843014),(1416,118211057508499),(1419,120960373448851),(1420,1139528917117419659),(1421,1072093251404970791923085475871),(1423,1040428282355720238),(1424,96218677321870),(1425,6936818032266620067982),(1426,139101912424601),(1427,788221204657979531),(1430,139104597278829),(1431,3416427),(1432,128104447197230),(1433,5801279235974610861471135504269343),(1436,1085481323139809415),(1438,9298244509318241714380),(1439,716156463526002822),(1440,87421443301514),(1441,139102985756733),(1442,86441406191725022686732313),(1443,1085497268072218825),(1444,11806997106822836772896),(1445,106113543651478),(1446,139100771582111),(1447,14497210528),(1448,132505916866767),(1449,129206710821018),(1450,16980246688),(1452,1080959577744744497),(1453,96768433111086),(1454,1080943079768596527),(1456,14020088508102268911676),(1457,1058448728111824942),(1458,16979796113),(1460,9150296712869919252510),(1461,1040449725315760270),(1462,1612345298024603689),(1463,7084252354570109820987),(1464,121510599155912),(1465,8634112156672665083962),(1466,968388282987135177),(1467,1080969475833340048),(1468,9150670557827942711496),(1470,1040445325121503367),(1471,14564384972),(1472,7084401006900703273116),(1474,121510598779033),(1475,16711885004),(1476,995409880751014030),(1480,129207046324394),(1483,1810632),(1484,9335174029561348718773),(1485,1932087675817869326),(1486,1139540460647653546),(1487,9335151511563212128465),(1489,9335151511563212128460),(1491,14228791503),(1492,128102769434758),(1494,106115020226720),(1495,9335137998015013806255),(1496,136355885326525),(1497,102816753819818),(1498,9150454358654194024600),(1499,16174973137),(1500,9150688561780017922200),(1501,1117010369090683032),(1502,105563720646689),(1503,76171219020335034714685615),(1505,1058459725308846237),(1506,14765596832),(1507,139104060383445),(1509,1504313881341321230),(1511,87421510361227),(1512,139103993176218),(1513,792727003308638254),(1514,129206576603334),(1515,16980541628),(1516,79167991570447),(1517,95667175546895),(1518,9298194903193631940710),(1519,14094540954),(1520,6973675491067398676618),(1521,86441406115155582617075737),(1522,120960037953681),(1523,139104396075196),(1526,1139539910891790493),(1527,1932092624492707862),(1528,1053963273178300620),(1530,96718677547956825762299933),(1531,8117288055794293702795),(1532,129206509035667),(1533,118757994471569),(1535,1085497268139204777),(1536,13356005721448725102666),(1538,14564294809),(1539,79724190687278),(1540,9298244509318241820880),(1542,623992811276126011666770133146),(1544,132505581224096),(1545,139103993348301),(1546,87971601817742),(1547,299607786669183913019509448718),(1548,792729753027199111),(1549,1121517266447630481),(1550,1121502422705201312),(1551,106113543651470),(1553,114363102478471),(1554,16174547097),(1555,16712081568),(1556,1099002567986659442),(1558,8486466158589753508040),(1559,1058470171139063982),(1560,15906570445),(1561,139101778436253),(1562,13208413754460270772294),(1564,9335043406478376927403),(1565,120960172171417),(1566,15772303565),(1569,9150548945242827260056),(1570,129206912172239),(1572,139104597401805),(1574,98416425255046),(1576,86441110967250403264249873),(1577,129207784300683),(1578,132505916383377),(1579,13758603409),(1580,1085494517682487497),(1582,4036605042390522373282267262333939549842276392),(1583,8671010148973494280327),(1584,299615645461891771489036132384),(1585,186368428949510),(1588,114362901078169),(1589,5131994360217860186740543600197657),(1592,16980197530),(1593,1058448726903808046),(1594,76473708761182572614697112),(1595,136902151184556),(1599,139102516641946),(1600,1139544860908806301),(1604,9298240006267967496396),(1609,129206576603271),(1610,87421443252359),(1613,106115557032093),(1615,76473561092630749182853276),(1616,1020120928945452853645913292880),(1617,72542670448848202592682128),(1618,1751932692720738310),(1622,76473745650166570851860680),(1623,13556752411),(1624,14764564507),(1625,1139547610761756872),(1626,132506923425927),(1629,1139543212648267957),(1631,37480832969660159670714408),(1636,132506990485703),(1638,1085495067505336465),(1641,130305953980587),(1644,132506923581645),(1647,96718677547955175890878481),(1649,129207381745803),(1650,1139516821147566234),(1654,1918668573440592896006),(1655,1139543212648243401),(1662,1139539912234213546),(1663,132505916858528),(1665,1135039612953878729),(1666,1139543212648112288),(1670,139100906021032),(1671,132506923409578),(1672,1139544862318362829),(1678,11806479192865622065184),(1679,284744042610167870445854998534),(1680,1139539913106481325),(1681,1139547609687875765),(1683,118757994504337),(1686,1085486271344926873),(1690,13577348635934797389872),(1692,15906521293),(1694,126458200187085),(1696,1085497818096500936),(1697,932333094467485841),(1698,8486479672687237652682),(1701,134705946730703),(1705,1040445877025063113),(1706,14020088512500852293692),(1708,4206114382025037512722),(1716,1139543212648243404),(1717,113813145264281),(1721,7261726632733512488302100442046562),(1726,9335137998015349260457),(1727,936862535436583047),(1728,2535600816705830098665558319235104),(1734,120959970574489),(1736,1139543211708489904),(1738,139104395919567),(1741,106115557187752),(1742,106114953126033),(1745,111611974123661),(1748,96768164479022),(1749,14430134386),(1753,136349642924089),(1756,121509792718909),(1760,96718677800160054565314592),(1761,1747432393037717551),(1762,121510599188622),(1763,129205167022126),(1765,1819489987075645487),(1766,115462278439071),(1768,102816485294234),(1769,120960776306895),(1772,1049465718582927530),(1773,65591752850455355970519184),(1776,113809185431598),(1778,932356186829086859),(1781,1035924132972314758),(1782,139102986346675),(1783,896312544523829383),(1784,79172421034033),(1785,14765605011),(1787,1085463728604979342),(1789,102815008792718),(1790,14564368538),(1792,846779545021571226),(1794,13872496542763753201720),(1796,14832836761),(1798,128108541042822),(1800,869295894964723857),(1802,103366643761299),(1808,968388282986668167),(1809,139102315413658),(1810,1085481323207401670),(1811,181972664418344),(1815,15975159617400802197518),(1817,9298023808193931870364),(1820,118208238706835),(1822,14765203601),(1824,113813010727054),(1829,1135039063399309484),(1832,129207784562858),(1833,31131758528153741401669642),(1834,5132046387855317505098096957554844),(1839,76171182131347188388020378),(1840,106115490029721),(1842,116009148244110),(1843,139101778206877),(1844,891425031574052344718489354278),(1847,1049453076279795854),(1848,9298244509316563935374),(1849,995414278797525149),(1852,1085496717980590253),(1853,1121517268058628256),(1855,1049465171377447046),(1856,1035947225669755014),(1859,129207784546474),(1860,927828394320977935),(1862,12886327359),(1865,15772262554),(1871,11678236735),(1879,1085495067438227601),(1880,12886196287),(1885,1053969871657287846),(1887,8486466157489234174016),(1889,132506722140336),(1890,101716571013289),(1894,1139539913509036205),(1896,1139543212648366256),(1897,126456253702278),(1898,8486335536606225973407),(1899,136903157973152),(1905,1080981022584717456),(1906,968383331963191431),(1914,111225640025577860217970735),(1916,1823983689688825871),(1917,1378133375638200343),(1922,1139516821147680944),(1924,1139547610761617589),(1925,132505916866772),(1927,1139544862318485692),(1930,120960373448861),(1931,13355929156955920621615),(1932,129206240559238),(1934,129206576603278),(1936,1139516820946280621),(1937,136349643120727),(1939,14765719633),(1941,534845713757813220527819587718),(1942,132506722099376),(1946,9298280541963685331113),(1951,14094123101),(1954,102265050619931),(1955,10738704538),(1957,990911229463224480),(1959,7822360836893427728552),(1960,113260301246479),(1961,113259361722383),(1965,1080994218401956011),(1970,837756402579759239),(1974,1139543212648005808),(1975,936862535235256395),(1976,15053101672080754696236),(1978,933990),(1980,19646963250823612227272719),(1987,842271545871089778),(1988,76169411027718040785748122),(1989,1121524412400894064),(1990,79169199677487),(1991,936862535503691847),(1996,842268248410013742),(1999,16912728127),(2000,102816485367922),(2003,1121528812259319953),(2005,16174530623),(2009,7600923328665922953231),(2016,9298244509318241558704),(2019,138554170097787),(2020,869297544232173721),(2021,15704998011),(2022,9335151511563211907253),(2025,1080963428250927248),(2027,1310783),(2028,16912957563),(2038,16980312272),(2046,1135039055748030576),(2047,71335294263840300300902575),(2049,94905178115550791935975453),(2051,2292107900897335353240596280221713),(2052,1085481872358899857),(2053,1135039612953878749),(2055,139103925969053),(2056,299615645461891771488432029721),(2057,932356183070220359),(2058,129207381909651),(2059,9298240006267967496339),(2062,139102315061402),(2065,76473708761179823164465352),(2074,13960224925),(2075,1139544856949137563),(2085,76171219020328988810018988),(2087,120960708993171),(2094,15772360919),(2095,119311441715403)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573951 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149409a80fb137d 0x33c0b4836b007e 0x26c06f8949088a 0xf443b81f71122) (w 0xf645580cd03d2 0x21dc0f4894917f5 0x10ac0f5889103da 0x22440f68877019a)) (q (w 0x230445581e903d6 0x1904448403d807a 0x238c0fd887703f2 0x84c01ec8ab007a) (w 0x9745a08160807f 0x23c204dc20917ee 0x12ec17288e701f2 0x542ab856311ca))) (q (q (w 0x16c461d85b311da 0x26c4608bdb160e 0x102464d86a711a6 0xfc43b803d03d2) (w 0x7140378d8c8137 0x7a404d87cd07ae 0x17ac070406f807a 0x23c4434816511d6)) (q (w 0x12ec17984930196 0x30142ae89750ac6 0x225c2d988ed002a 0x1bc4718bbd160e) (w 0xdc47981e91fae 0x1be01f8877007a 0x1be03785890079 0x26e01e8b41025d)))) (q (q (q (w 0x56c064c5890b61 0x5f40f4806f03c2 0x32204dc09b007a 0x3dd2065c03d03d2) (w 0x239c10a8fd90d5a 0x32c00a855702be 0x1bc01b81e91fae 0x2c1c4768bbd0396)) (q (w 0xfc43b809b1182 0x16ca01fc8e5007a 0x4545d3809b83d2 0x32e01f803d00de) (w 0x2e9c06589b70b21 0xf4037811503d2 0x18c460403f807e 0x224447181f300df))) (q (q (w 0x2ada065c03d007e 0x27bc70883d7037e 0x32c27388ed002a 0x28247eb85bd108a) (w 0x33601e8a4303d2 0x33441584a91ee9 0x542a2803f1fae 0x239c0f484d711ca)) (q (w 0x3f62066c03d1486 0xdc06580cd0286 0x26e04d80cb807a 0x3541548dfb07c1) (w 0x11842d9851b01ae 0x367447181f31182 0xf401b81e90136 0xf42c4803f1122))))) (q (q (q (q (w 0x21dc0f8806e8137 0xfc448803d0136 0x26e0f4803d0192 0x3d1a066c03511a5) (w 0xf40f480cf8302 0x16cc06b80ca81ab 0x7c443b85890b62 0xf41e984090696)) (q (w 0x35446081f311c6 0x26c0f4803f1122 0xfe10d8d26807b 0x1d3c28789491e29) (w 0x3284189409b807e 0x23c447487730bd6 0x6fc7eb85bd108a 0x32e47680151fb2))) (q (q (w 0xc4c1fb89590ee5 0xe8c1ed81bf11c6 0x23b404d80cb0b3e 0xf425d84e70e9e) (w 0x2824109883f1fae 0xfc00a8a430436 0x26c2c485b28137 0x2f145dc409b8436)) (q (w 0xeac1fb40cb93b2 0x35601e88e30626 0x8741ed80cb0e39 0x13ac00788c08197) (w 0x2ec23789731cce 0x32c471831318d6 0x126c04988f1007a 0x3e2c488e71122)))) (q (q (q (w 0x20ac7a3816d0c95 0x8740cd80631182 0x3f642de87bb01aa 0xf4470800f11e6) (w 0x3e2c4849b0126 0x7fc3fb83850c3d 0x814460882b0f6e 0x11bc4718313079a)) (q (w 0x3c54035814309d6 0x239c41f8589001e 0x126c04988f1007a 0x417c6e9400f9122) (w 0x162478a806b09ee 0x3f641d588308177 0x32e470803d11e6 0x15141798b5111d9))) (q (q (w 0x24c01e80bf0232 0x1d4456440d78936 0x238c18980cb01ae 0x24e24d809311e2) (w 0x24c10e8f4b0335 0x26c43b85890176 0x1b44415400f801e 0x23040188a4a8127)) (q (w 0x239c03488e7007a 0x1d0205dc0150a8a 0x5405d8b7f08d6 0x7444bf85c28177) (w 0x2f7c78a816d1f96 0x162401e8b7f1b56 0x10440aa40d7802a 0x35c4738565182e)))))) (q (q (q (q (q (w 0x23c444880bb0e6e 0x230400a858911ca 0x26c43b8063028a 0x20c0374063801e) (w 0x239404d887700c6 0x8140674063801e 0x2ee00a80c880df 0x21da067ce730b61)) (q (w 0x18bc62e40d78136 0xee43b288eb085e 0xd5c469897711c2 0xbcc411830906ba) (w 0x238c448887710c6 0x2ec10e82170436 0x16f431f87bb103a 0x230401e88f30dee))) (q (q (w 0x23b4281806f028a 0x1b1c41481108177 0x1c2447240dd8b7a 0x18b422e846f17b6) (w 0xf4438f806b17da 0xbcc06e87510512 0x16bc43b88e30976 0x2ec2ce84e50336)) (q (w 0x514460803d11da 0x23ca035c01500de 0x16247858f151246 0x543a882890dee) (w 0x31440b6819e8177 0x129430f882b0ea6 0x2d4478588e50396 0x514460803d0b3a)))) (q (q (q (w 0x37604d887700de 0x1b2c02880d502f5 0x31442d784bb0946 0x47c3dd87530fce) (w 0x16f430f882b0246 0x2d4447281cb094a 0x224443b88c1007a 0x85c06e88f30b12)) (q (w 0x1bc0a28199043a 0x1ac05d809b002a 0x16ba035c0150192 0x128a064c589002a) (w 0x21dc0e58c511962 0x1bc0a288c1007a 0x1f9c3a9858911ca 0x51430f809b01ab))) (q (q (w 0x37606484bb00de 0x18b446a883307b1 0xf4438f8bed01aa 0x50c47988ed09ca) (w 0x1d4414486f70176 0x162406484bb01ba 0x1b2400740bb802a 0x542d880c9842e)) (q (w 0x2ec267859100d6 0x5406485b481ab 0x1ae05d80d500d6 0x2e1406740bb95b6) (w 0x3e007821713e6 0x26c0e540c98176 0x5b462880d6819f 0xf44738dab0ae6))))) (q (q (q (q (w 0x162403781451182 0x33c46040d580d6 0x1d12067c0c900de 0x262c1af835905d2) (w 0x329458388ed0196 0x74c0e8812b1056 0xf406a8525019e 0x238403781451182)) (q (w 0x32447280bb11e2 0x187a067c8e30e06 0x33c3a9806f028a 0x3d1a067c8e10df6) (w 0x21dc06ac6d302da 0x1bec067821d0136 0x1bc0a288c1007a 0x33e06488e511c2))) (q (q (w 0x2ed438f86491809 0x8741ed819b201e 0x304c7e540d78b3a 0x1c6439c80d505aa) (w 0x18c60284bb0926 0xf45e285b10b66 0x1ac2ce88e5028a 0x23cc04d81cb10ee)) (q (w 0x1bc46080c9019e 0x24ac38040638176 0x85c448882b075e 0x51401e852500c6) (w 0x26c43b88e511e2 0x238c03788c10192 0x1ac2ce881f01ae 0x18e05d80cf11e6)))) (q (q (q (w 0x18c473806b1591 0x1c0205dc3cd00c7 0x326460803d1056 0x1eec49586090709) (w 0xebc376877511a6 0x2b24473882b0192 0x3c18988e50b12 0x514460803d11e2)) (q (w 0x21dc035806300de 0x224410e88e30136 0x1ac56d80bb042e 0x26e3dd8766801f) (w 0x2a9205dcba902cd 0x74a064c22904fe 0x401c43b40cf851a 0xf400786411156))) (q (q (w 0x193c72a40d58066 0x161c38f81bf15b6 0x356448540d78c86 0x1eec21c80d711e6) (w 0xb6c17382ed139e 0x314429187770eea 0x88443b81cb11c6 0xcc01e8c250c82)) (q (w 0x4a40e3882b0936 0x22ac0b98ac911ce 0x23b206bc8e1001e 0x20ac47080d701aa) (w 0x239c0348ac9038e 0xd474640699592 0x35e1a0840681ab 0x376204835113a5))))))) (q (q (q (q (q (q (w 0x37e4658b6f1221 0x3865b08a070be9 0xfe207cc62f1219 0x162478a40fb8976) (w 0x23f443588f481ff 0x45651e861e8223 0x37e06f88cb11e9 0x2b62097c2e510ed)) (q (w 0x237c259413595de 0x39020a1c4f7174e 0x3364144414588e2 0x170c7a98e2e8293) (w 0x29145d684808297 0xf24020414d8406 0x13d2020c3050816 0x45428380f518c6))) (q (q (w 0x124046841d0952 0x152024c4a50c96 0x1be430f408d8da2 0x161c41b8572822b) (w 0x55e13b8c2e82ab 0x56e144846f1445 0x104c2c38cef1e15 0x57e2c58cac82bb)) (q (w 0x111a0b1c3a92005 0x5a60e081c3042e 0xfda0bac4df0ced 0x4620bdc1cf12a2) (w 0xc220bec2f303ea 0x23ca0c1c1d112a2 0x90464941998dee 0x79a0cdcc8908de)))) (q (q (q (w 0x28ac3a841a7812e 0x37cc0cb41ab80ee 0x15b43d541978aea 0x10b4299854319a6) (w 0xa2423781990826 0x3c9c2ca41bda09e 0x232446688cf0bd6 0x18b432188e5011e)) (q (w 0xb44c188d30996 0x2a7471185430832 0x11ac22e8077037a 0x66436885030d96) (w 0x11bc3a8904f0016 0xa2482e81ab0512 0x140a016c1990b0e 0x260c0058a23047e))) (q (q (w 0x6ac54f8f50837b 0xb458881bd11a6 0x2c14480770ea2 0xb63a8802d1622) (w 0x6640058587209d 0xa43fc41ab8ea2 0x1dc0158af70276 0xa6144802d0356)) (q (w 0x1d42015cded0615 0x161c67140298052 0x66414480290ea2 0xb62b5871e8053) (w 0x73a0d5c2290e75 0x7c446241bd86ea 0x7060e6889510f6 0x32fa0e1c2ff11a5))))) (q (q (q (q (w 0x71614f82e305be 0x2d220e6cbe516fd 0x7564f885bd0f76 0x7ae2e1808f002d) (w 0x1aa471e8db9082d 0x17ac25e84a10a0a 0xa64474874d1252 0xb14161824b11e2)) (q (w 0xcf431f879b14c6 0xc4c47282e303aa 0xc4a0f6c3f310d6 0x21443b83f30c82) (w 0x23b4472886b03da 0x173421f833483db 0x28ec7d541ef8bde 0x7ce51d8e9e83e3))) (q (q (w 0x1afc0d2834d067d 0xf240f8875f04fe 0x1e2a0d2c0351f3e 0x217c0d28f21159e) (w 0xf2400a86d10a06 0x7cc0f880351f3e 0xc2019c03311c2 0xce0f98033006a)) (q (w 0xcc01a8ac90061 0x6241088e9e8063 0x2b2402a40318062 0xc601887b28067) (w 0x3ac201accd30a65 0x2382018c03101aa 0x170a06ac8ab0d86 0xc0433c41898062)))) (q (q (q (w 0x7c616d868c834b 0x1e6c5618f790dbd 0x234a0f9c0310c7e 0xb120fac03110c6) (w 0xc416141f78062 0x7ee01882c083f3 0x25da0fec031058d 0xc40e741ff8062)) (q (w 0x74e01881d2839f 0xfda0e8c03103a1 0xc425242038062 0x84e0188be28413) (w 0x2fd210ac03113f1 0xc449e421d8062 0x90601885bc8467 0x17d2128c0310bb9))) (q (q (w 0xc430f42778062 0xa36018863e850f 0x29da155c0310c95 0xc462842b38062) (w 0xb0e0188dc08583 0x292a162c0311b01 0xc44cd42c78062 0xc06018869085ff)) (q (w 0x1aba184c0310d2d 0xc44b8432d8062 0xd2e018879c867f 0x27aa0e4c0310391) (w 0xc4363434d8062 0xd6e01886dc86a3 0x4a1aec03114cd 0xc438540138062)))))) (q (q (q (q (q (w 0xd96018871a86c7 0x27fa1b5c0311251 0xc405f43738062 0x4660188118817f) (w 0x2842061c0310185 0xc409e43758062 0xdee01884e0827b 0x1a521a4c0310691)) (q (w 0xc43f2437d8062 0xebe01886ac873f 0x280a1b7c03106dd 0xc409843b58062) (w 0xef601888308263 0x21aa1dfc03110c5 0xc414743cd8062 0x5960188164851f))) (q (q (w 0x241a1e9c03118d5 0xc419143d58062 0x36601880d88647 0x13c2026c0310099) (w 0xc40b543d78062 0x52e018814a82d7 0xff207cc03101f1 0xc407043db8062)) (q (w 0xf86018890c81c3 0x33a065c0310195 0xc408840cf8062 0x12601880488223) (w 0x5ea08ac0310229 0xc40be417b8062 0x60e018818282fb 0x7aa0dec0310379)))) (q (q (q (w 0xc40f641eb8062 0x7b63ff84428063 0xcca1f6cecd0fa5 0x25fc0c443338792) (w 0x7fc1c181f887df 0x1d4c3e2879f03a2 0x1b8a1c1c9f70312 0xd4447143f782e6)) (q (w 0x140308dea87f3 0x186053847116d6 0x39021fecdf106a1 0x186053847100c2) (w 0x37942f28b271c81 0x1405380610e7e 0xe140fa406188e2 0x1a12053c8e310ee))) (q (q (w 0x33c46041f5885e 0x239c2a285611056 0xe1410440cf89d6 0x103c0f280a6881f) (w 0x29c15a80e4814f 0xe342c380951182 0x33c2da80090b06 0x51403b80a5007a)) (q (w 0x1fbc5cb89dd00c2 0x27745ba84710af2 0x25623887ef172e 0x2b22053c87515cd) (w 0x16c07287690a06 0x11c414940cf812a 0x29f20a2c09500b6 0x118a207c0951592))))) (q (q (q (q (w 0x3c5c1bd87db0c62 0x23b43b888e10e96 0x2cbc094842f11d6 0x23ca20dc6f104ee) (w 0x6140b684251632 0x1bc40c4875500b6 0x234c0678095032a 0x4420d88e700c2)) (q (w 0xa1c155875303a2 0x11424d840f0de2 0x51403088d302da 0xf404a8195019e) (w 0x11604a818f1182 0x20bc37140cf837e 0x2784280877111c2 0x1844698009161a))) (q (q (w 0x1145b5894b02da 0x33c378805b08e2 0x1b8a0a2c095032a 0x22ac47088f30766) (w 0x1bc40a288d30ee2 0x6540c2816d00c2 0x392030c095019e 0x11425c80610bbe)) (q (w 0x116238809500b6 0x16e02290150015 0x7e2030c1a31275 0xa3204ac2e1010a) (w 0x30b203dc07b1016 0x82c61240cf9c4a 0xee41af874481cb 0x1eec16183510232)))) (q (q (q (w 0x12bc44941458482 0x37da0c2c8f71186 0xde41c640998132 0xe36025879286f3) (w 0xf82207cc9300b5 0x3b4c16b43238646 0xc0216bc303145e 0x2e6c143441b8462)) (q (w 0x161c293441f883a 0x10ae0e581d08847 0xc9c1ab833b0405 0xc444ed8606886f) (w 0x154c2aa851716e2 0x13544de8cff0ba2 0x10fe34d84348623 0x16c2221c5530aa1))) (q (q (w 0x159c4a241cd839a 0xf5e1eb88f2888f 0x113e16d86770931 0x238a229c30711a5) (w 0x5c0c4445783aa 0x14840b3445b85c6 0x13c028837a88db 0x93412581fa88e3)) (q (w 0x11e617d88d283f7 0x234a240c51f11a5 0x17a43bf427f84fe 0xb161d582c4891f) (w 0x742063c0c711a5 0xbdc0d5449588e2 0x127e51188d285ef 0x22aa064c2fb0191)))))))) (q (q (q (q (q (q (q (w 0xbe40d542fb801e 0xbe618381748357 0x7fa034c06911c9 0xe8c0f843079be2) (w 0x129652188e683e3 0x12a6273821b0ba1 0x1bf2257cb6510f1 0x1d2409e8375074e)) (q (w 0x3be43d3413d8e7a 0x1ac45543298652 0x17fc2898e2286eb 0xf747b68729082e) (w 0x7242f684348967 0x1dd450387bb0586 0x262c47944bd8eee 0x9ee3ca827a8987))) (q (q (w 0x131e26889e1081d 0x7fc3de8a07003d 0x17f406f8ec305b6 0x2e5c2c185890b0e) (w 0x40405d44c98af6 0xabc7b2867506ee 0x6bc5c0822507be 0x144c29084e70ae6)) (q (w 0x2c0c65d871f0b5e 0x44c32188d7013a 0xb9c17684bc8177 0x72c43b81d10a46) (w 0x23cc2d7869d09ce 0x37c4558173002a 0x2ec03586ff0cb6 0x183c47884c911c2)))) (q (q (q (w 0x38f46d940bb838e 0x23b41d483fd077a 0x22436141019156 0xbbc1ac87530f26) (w 0x32c14386e305d2 0x5cc06c88ed0986 0x239437f88ab01be 0x402044c5890b0e)) (q (w 0x224157c6ff00d6 0x183c05d88f111c2 0x31640294089837e 0x65c6a590368177) (w 0x161c4ec8dd30aea 0x354a25ec04508de 0x6fa261cb9713ba 0x114261819700d6))) (q (q (w 0x238c0e3808908de 0x134c2584089807a 0x2d9444f44298852 0x12c646982e316b2) (w 0x44c3d88b9f16a9 0x22a45aa44c98b0e 0x2242c3900a8997 0x139c7a28130899f)) (q (w 0x2fc432a850f0b5e 0x22414483dd0da2 0x19040e544cf899e 0x23846d988ab0d86) (w 0xa2414383bd0ea6 0x1ac26780df0112 0x133c08088e0899f 0x1ac2c380890512))))) (q (q (q (q (w 0x37c1eb88f08203 0x40447688eb00d6 0x4060df8089099e 0x24fc19c80ef0345) (w 0x22ac126817302c6 0x1d4c06f83bd06a2 0x133e0c48755050e 0x3652080c10111c5)) (q (w 0xc1a269c101002a 0x3fb41d487bb09ae 0x5445588ed065a 0x134c470800f11d6) (w 0x4060df80890202 0x238400784cf11d5 0x238c04481011f8e 0xea41fb4089807a))) (q (q (w 0xe2c65783fa8203 0x1eec3de87af140e 0x66c022800a865b 0x18dc30b419ba02e) (w 0x394c0f9438b84de 0x1b140bc81770642 0x24e44698ae91022 0x5e628489d482ef)) (q (w 0x7ce137829f0c2d 0x4072124c24900f5 0x2741ef8513035e 0x2f9c2c38b031976) (w 0xf7473c8d690fae 0x27604485030e5e 0x4fc3a4807903a1 0xbd403e8123023e)))) (q (q (q (w 0xfa03ec2270e8a 0xbb41b2888b0a8a 0x12a444541238be2 0xb6c091807d077e) (w 0x2c1c45283610232 0x196c06f83a5074e 0x1d4c12087bb1206 0x2744794123850e)) (q (w 0x31fc6028f0a813b 0xb040b683dd0b0e 0x29946028d94827f 0x21c409f88b109aa) (w 0x224409fcb0716ca 0x6be04482870ea6 0x6ba137cb6510e1 0x6be1d483a306c2))) (q (q (w 0x223403e85f10491 0x196c00788b7116a 0xa1c3a982410f76 0x1d4c09f82b70232) (w 0x3dc41bd413f850e 0x16e4139874d1e2e 0x9ce45b88b50493 0x315444182491101)) (q (w 0xb8416f82730b3a 0x6bc08c813f11a6 0xe8c1d483a5074e 0x2cbc04e865b11e2) (w 0x238404481c70982 0x6be19281a2827f 0xa5c02580111a3d 0x40449f86c302c6)))))) (q (q (q (q (q (w 0x1d5414387531156 0xd7c1ac83510312 0x238409f800f077a 0xc94030413f91e2) (w 0x2c1c45f817302c6 0xd641b0835f114a 0x6243aa8123077a 0x27409f89031266)) (q (w 0x2602030c8f10112 0xfd469a849d0542 0x2762f5835906be 0x27422f869b17ad) (w 0x90442288290746 0x23e4478806111fa 0x12ba091c60f0112 0xef41a8871505e6))) (q (q (w 0x18cc1df8cec827f 0xfd45b28d3510f2 0x20a438a835906be 0x33b2124c13f0482) (w 0x117c17482ef0d42 0x6c12481110232 0x23ec5b9891b03ba 0x23e447e813f0246)) (q (w 0x904422806111e2 0x44604482511012 0xd8444f809d1135 0x1f0c10b88208247) (w 0x19f20eec8b5027f 0x48c0ee813f013a 0xf4c25241238c1e 0x226c0be859d1102)))) (q (q (q (w 0x1f20eec92d116a 0x139444f85f116ba 0x1a6c2a28e0506da 0x22ac2ce871d017e) (w 0x90442287bb03ba 0xea41d182870ea6 0x77608c83a7074a 0x92633e817d04dd)) (q (w 0x167410b8aad017d 0xea409181dd0492 0x1b0a05fc2411052 0xa1c3a98101071a) (w 0x3ee31680fa8247 0x139410d86690b66 0x21bc09188ab0b3a 0x17ac17982e305d2))) (q (q (w 0x904414889f1136 0x7761af836106b2 0x9be45c82f304dd 0x12c008832504f5) (w 0x1b0c0b182bb052e 0xa1c3a98101127e 0x9ba139c1890eaa 0xd440ee8273027e)) (q (w 0x23c430780bf077a 0x2fe088808900c2 0x21c43c783bf046d 0x2d943c18c350036) (w 0x294c45b85b91236 0x224412888090cfa 0x132209fc36106be 0x224409f81dd842e))))) (q (q (q (q (w 0xe9c1d283a906c2 0x6e00d83e6827f 0x246c2dc87830b9a 0x22dc2f5898705de) (w 0x1b210bc67d14a6 0xbb403e406d8436 0x227c0368b5d110a 0x1b60368880846f)) (q (w 0x1a6c2d780fb0e41 0x17ac1ae8e050a8a 0x167411b817d00da 0x211441487bb042e) (w 0x202414387530482 0xe941d483a304a2 0x1b609f8119074e 0x4fc03681dd0491))) (q (q (w 0x6c61a406d8752 0x246c0f982e30f06 0x227444f889b0b72 0x58c0d782728037) (w 0x6243aa826f02e6 0xd441de835f06b2 0xd841af801b001e 0x1b41de835106b2)) (q (w 0x1844788111017e 0x130459782511012 0x6e4798089038e 0xf7a030ca410979) (w 0x7644928b810c9e 0x3ec2d7406d82ba 0xc6c34d85450e32 0x1f044ab8a631c0a)))) (q (q (q (w 0x2fe2f582030f7e 0x1f200dc7510035 0x315444483bf05ce 0x2c1c451868b0b12) (w 0x14d41268273117a 0x1eec32d89011316 0x1bdc14387530482 0x30c23e84a281f7)) (q (w 0x12ec47b862d0106 0x19e4796867510f2 0x152c2f48843007e 0x37c1dc82db0a8a) (w 0xef408c823306da 0x211438187151126 0xb0c34e82870fce 0x6c37b82410f76))) (q (q (w 0x6ca01fc08911f2 0x72421a835f0afe 0x37c45683bd06a2 0x196c381803f160e) (w 0x3ec161869d10aa 0x1bdc12087bb0c1e 0x934383403f8036 0x262c29a81c9086a)) (q (w 0x1a74161803f0756 0x9043dd885501f6 0x183c32d801b0dee 0x9341ab807c807f) (w 0x20e58384ce80fb 0x5dc15b807d1146 0x1d4c3dd8b2f03e6 0x1a1c2dc84c1077a))))))) (q (q (q (q (q (q (w 0x24e41d5898b022a 0x2240e389311202 0x196c00d86f70e06 0x18dc3c3407d807e) (w 0xc9c06f87a5086a 0x1c0c38a835f160e 0x18d430a80c281bf 0xdb41dc85071086)) (q (w 0x3dc06f83bd0466 0x20ec59782c30d02 0xc243dd884510aa 0x2dcc12082510982) (w 0x1a7437b88f911f6 0x2244041863c8187 0xd8421a8485053e 0x72442a824d06b2))) (q (q (w 0x1c0c120898b077a 0xeac34e865b0dee 0x22401f807d0186 0xbea01fc01b038e) (w 0x1f64c586f704e6 0x16e418481ef02f1 0xa7c03e862f125a 0x9341ac8435090a)) (q (w 0x72442288551012 0x904128898b077a 0x23841d5869d0dee 0x6c044803f11e2) (w 0xc840d1401b91c6 0xfe15586b501de 0x1c7203ecaf31035 0x310a041c71f104e)))) (q (q (q (w 0x290c10d874f178a 0x12da061c59d16ca 0x5cc17d40df95de 0x12345d140fb91c2) (w 0x222a088c3ad0e32 0xe8c04141158dce 0x4fe2268b788107 0x26ba09ec0790279)) (q (w 0xc4a09fc643027e 0x4f40b7416396ca 0x2b24473882b0252 0xa1c3a981d10022) (w 0x1eec47088f1038e 0x6c07d82ab0482 0xbe4469413d91e6 0x224007806c82df))) (q (q (w 0xc1a0bbc13d1f96 0x23b444880831c7a 0x23c42c3892b11d2 0x1dd44ab8a630f76) (w 0x1a40e787790ef6 0x22424d8ac911ce 0x5dc00d813d01f6 0x18669e80608107)) (q (w 0x2240418ac911ca 0x3f2c47981c70036 0x200c1494083827a 0x512044c4d51ce2) (w 0x21c77c873d1b96 0x4f612087bb0586 0x4ac5698465094d 0xd640778996828b))))) (q (q (q (q (w 0x23c435a86e30556 0x262c1de824d01f6 0x20c47086fb0756 0x15a4785401b8036) (w 0x134466480ce8107 0x11bc5648643098e 0x6e00d88e2819f 0x6a07dc0690091)) (q (w 0xb54609401b807a 0x2a0a0bbcc3d1892 0x5e6171868d1686 0x5f60e889d10f31) (w 0x2e5a0d1c6cb0035 0x72c0d7c5b10aa2 0x22ac3a986c30692 0x5447288e1050e))) (q (q (w 0x6ce3a8806b80d6 0x6fa0d7c223035d 0x8845a741b38366 0x540e38093039f) (w 0x24fc17d41b38366 0xa1c3a988e10366 0x38240e741b38ea2 0x6fa0eec22113e6)) (q (w 0x340c02941b38366 0x7ce1108c2480a7 0x85e5a78b971cf5 0x8ce0d78aed1835) (w 0x8de2d98bc509d1 0x23ca0d9c03d0365 0x23ac47687710eb2 0x37bc6f54249885e)))) (q (q (q (w 0x11fc231426f8972 0x105c457843a84f7 0xdea14fc7ed15ee 0x6a213dc3e104f6) (w 0x742050c4d90142 0x1d4c077833b0652 0xa1c42c88110556 0xb563008d408543)) (q (w 0x3222173c0cf1fb1 0x11bc31284bd1862 0x1a2482e8ac485d3 0x140c0e3846f05d2) (w 0x1dc10442e98366 0x34f46b5829f1056 0xba456481b3038e 0x20ac4ee8c68853f))) (q (q (w 0x3c56481971a7a 0x65e0e380450366 0xa7c034829f00d5 0xaac0b9837480d7) (w 0x2b2407d88e685d3 0x6cc17488e911ca 0x238414f806b01f7 0x1a4237819680d7)) (q (w 0x2b240308fd880d3 0x1ac47086ff0366 0x18746144061838e 0xa7e0d78876832f) (w 0x10741b9872b0a8a 0x2b2445588e702e6 0x23a4476800f11ca 0x1bfc03481b300c2)))))) (q (q (q (q (q (w 0x3cb2030c06b11c2 0x154422680b1060a 0x103c2c28b971482 0x11465a8f1d17aa) (w 0xfbc1a4406b89aa 0x71c4158c1111ca 0x336447080fb03e6 0x18403581b30a06)) (q (w 0x3ec47042e9838e 0x71c03582e900d2 0x28d4469406980c2 0xba6564882a81f7) (w 0x1a2176c4e72011 0x31d404142f38ea2 0x3f64041c5870c86 0x1f5403081f31592))) (q (q (w 0x2902030c2f300d2 0xbce5a780699a7a 0x7b2030c03d00c1 0x301417441ed8a76) (w 0x2b244558d3d127e 0x1d4c0e38b4f002a 0x1847e581b3050e 0x1b2c48d88f085f3)) (q (w 0x1dc5648ae10462 0x22ac49f86c31056 0x88447488eb11da 0x1d4c0e3804505f2) (w 0x6cc1288809050e 0x3c47080611f96 0xb5c1a481ec8463 0x1b0c03b81cb0606)))) (q (q (q (w 0x3c11888e51156 0x6cc143875311c2 0x72e01e80611f96 0x22ac00a81730541) (w 0x3f2c5a788e111d6 0x21da0f6c00f00c2 0x23b43b88231929a 0x6243cf81ed0446)) (q (w 0x72c46980611f96 0x5cc06c41ed807a 0x3c150c8e51156 0x234c0308fcb11c2) (w 0x72e01e81ed0396 0x16cc62184551811 0xc445a78c270226 0x2e20f6c4d503e6))) (q (q (w 0x42479681a9059e 0x135403081b3060a 0x22ac5ed86c28213 0x88c26a903511c2) (w 0x424143875303da 0x165c0308fcb0396 0x135481a81ed0446 0x72c0f98061038e)) (q (w 0x6a618a85388213 0x3520d9c3050a71 0x6a40d988d31d12 0x7cc0e38c270226) (w 0x42414387530396 0x35600780611f96 0x354470834911c9 0x3f2c08482870ea6))))) (q (q (q (q (w 0x44c0d4406180c2 0x1840f48597184e 0x71c0e581f3001e 0x62c5fc81e080c3) (w 0x2ac2a08af681ab 0x354005898d0f6a 0x33245ea40ab808a 0x42626884c70c86)) (q (w 0x28e71c80a30015 0x6ce223822d1611 0x240c78475100d 0xc1476a840c831f) (w 0x2eb4152840a838f 0xdea0e3c305038e 0x20ec34284eb08e6 0x2b2403441cb84a2))) (q (q (w 0x143c0cb856e80d3 0x301420b8bb9178e 0x26c40c581770662 0x161c21185b1178a) (w 0x122c38c418b8422 0x2f144fd84170926 0x15dc2c38b550b62 0x10e02180a2854b)) (q (w 0x1624551851d0ddd 0x3b5c11b8c1d09d2 0xbdc332869f170e 0x140c10882330086) (w 0x2d3c2af82168087 0x16bc3008c088147 0x85e26a8ab5129e 0x234a121c2b70485)))) (q (q (q (w 0x8ec469423f847e 0x2d615b80b48477 0xa42058c2b70161 0xadc18b4291856e) (w 0xa1614288d2859f 0x234a16bc2fd11a5 0xb2446942cb8596 0xbe659088d28593)) (q (w 0x328a17dc2b710a5 0x376446942fd856e 0xc162ed88d28607 0x234a183ca2d11a5) (w 0x284c46943098d1e 0xc5e76288d28623 0x234a18dc2b71e9d 0x1a0c4694325905a))) (q (q (w 0xcc660c88d28653 0x234a1a4c6bd11a5 0xbc4469435d8a8e 0x43e08788d285e3) (w 0x234a1b0c2b71fa5 0xadc61743659ffe 0xe3662988d286eb 0x1d721dcc2b71571)) (q (w 0x2e446943d3856e 0xf7e1f688d28173 0x234a1f3c96111a5 0x2ebc46943ed943e) (w 0xfd655288d287df 0x1cb21fbcbbf11a5 0xadc18c43fb856e 0x102e35588d28633))))))))) (q (q (q (q (q (q (q (q (w 0x234a206cb7d11a5 0x29b4469440f9462 0x10ee57d88d28847 0x234a223c65711a5) (w 0xadc399423d847a 0x115643988d2889b 0x234a22fc91f11a5 0x303446944658eca)) (q (w 0xcce15b833288e7 0x234a23ec66d11a5 0xadc0ce448b98be 0x94e12988d2833b) (w 0x234a16cc2b705b1 0x32446944939376 0x5360a688d28193 0x234a020c04111a5))) (q (q (w 0x694469415b82b6 0xbae17588d2834b 0x153204cc09911a5 0xbdc46944a5856e) (w 0x55e15b815685ef 0x234a0d9c2b70365 0xadc25840a18142 0x129e4b188d2856f)) (q (w 0x234a137c26f11a5 0x71c46941ab8356 0x10e02188d2838f 0x29a254c5fb11a5) (w 0x29e56b81c7029a 0x16ca0a6c3891ba5 0x191c2eb41c78af6 0x33435c812e895f)))) (q (q (q (w 0x12ec1ed849d11e6 0x22cc2da88290af6 0x3c455800d0d0e 0x844055412f8422) (w 0x62a258c0611182 0x4bc03088c11592 0x23c447688e90bd6 0x62e47080611182)) (q (w 0x30d427583430181 0x188c6ce840901ba 0x151429c8255083a 0x2b240d7864111ce) (w 0x25e44058211001e 0x2114479837d0fee 0x3341b188770482 0x18446088e1025e))) (q (q (w 0x12c4472818b1fb2 0x23a447888ed0bd6 0x23cc2bd83da8183 0x238400687d71166) (w 0x2304108800f1156 0xc6c52c40dd80c2 0x1f4682856916f2 0x23ba097ca470c86)) (q (w 0x11742d986290af6 0x214569841f0976 0x21543f384b111ca 0x3f641d98241050e) (w 0x2b2c0d9812f11e6 0xbb443b80dd019a 0x3c45588e10182 0x23a403088c10422))))) (q (q (q (q (w 0x132447940c191e2 0x34459857b07b6 0x376108800f1156 0x23c406e82110549) (w 0x30447080611182 0x2d8425d81c6825f 0x4bc47983b305fe 0x22ac47088ed0bd6)) (q (w 0x1844608211001e 0x215447588f111d2 0x4be0608fcb0482 0x18446082110225) (w 0x2b240d4819c8227 0x29c212816d03e6 0x4bc0f6811311e6 0x3f2c0c4875501ba))) (q (q (w 0x3c47088f10182 0x29e03088c10422 0x21dc4738085075d 0x334060c8e50d96) (w 0x2304108899f04d6 0x29c3ea88e900c2 0x30402140dd91da 0x230410880ab0466)) (q (w 0x29c3ea88e900c2 0x29c56d80dd11da 0x1844608211184e 0x15ec0704043814e) (w 0x2b6c007800d1166 0x3c45588e10766 0x23ac47680dd11e6 0x18446087d50086)))) (q (q (q (w 0x8440538c27014e 0x22ca021c0611182 0x3c0df800d0b0e 0x29c1ed88f2814f) (w 0x22cc2bd88ab11c2 0x3c02181bf001a 0x1b2447880611182 0x4fc25b400d8086)) (q (w 0x14fa021c4d9013e 0x16ca030c1e91042 0x5344b940a79712 0x15bc1a181968157) (w 0x143c2b4871d193e 0x5dc59284171772 0x161c03785b1178a 0x139c2e840c1801a))) (q (q (w 0x14d41f482db024e 0x2a06ec3ab1316 0x315c29b4113815a 0x1842b18b870382) (w 0x4be10d8a0880c3 0x133423483650ced 0x19bc194413f8c8a 0x114c050414d8c4a)) (q (w 0x5d416a86788143 0x11bc403417589be 0x11bc52080ba8317 0x113205dc6d10cca) (w 0x65e26a88db041e 0x11ac38f85a50949 0xffa0d4c6490b1e 0x3447141b385c6)))))) (q (q (q (q (q (w 0x57e209815e838f 0x21426286130945 0xa1a042c09510a2 0xb445f8409597de) (w 0x86e2c383dd03db 0x6244bf80790929 0x139c22985d080f3 0x95658383668467)) (q (w 0x2302135c3890ae5 0x334152c00d0036 0xb5606688c085a3 0xb42176cb6d007d) (w 0x10540af42d18d92 0xea413983f882bf 0x6c3ea88e111c6 0xce40914273801a))) (q (q (w 0x1ad41de829705de 0x5cc1d4810106a2 0x9ce1398ada8247 0x22ac006860f0036) (w 0xbfe01e82d5001e 0x238c1fc82ef007d 0x5cc56d88e1001a 0xea447688c10036)) (q (w 0x34471800f1156 0xbfc4758fcb11c2 0xbbe01e803f819a 0x68e00681a31181) (w 0x11bc78e814d0e7d 0x53617781a30a06 0xd541e0866b0de9 0x271c29a84131a96)))) (q (q (q (w 0x9a4165862d065a 0x1b2c2378e510c4a 0x23cc1d587d5029a 0x6c24d813f0dd2) (w 0x238c47082ef1182 0x2b6c00a8503001a 0x33400688c10036 0x6c16a413f8d92)) (q (w 0x389a09fc00d027e 0xe1c31a84630642 0x5361c583e10c36 0x3cd40a6826907e9) (w 0x34741d5824d05b6 0x23cc0658755165e 0x62413b80790f76 0x542178687080a))) (q (q (w 0x23ac7e588e111c6 0x2b6c006801b11d2 0x126c00d80a110ee 0x1e609f800d05de) (w 0x28609387671155 0x1e6168807905a9 0x29a09fc6c31119 0xf403c40a789aa)) (q (w 0xf34414809c80f3 0x23c43a8868703aa 0x238c01e88ed13da 0x22420a6c8e1001a) (w 0x6a44738861164a 0x17ac479814d1592 0x23c446088e913da 0x238c470803d11da))))) (q (q (q (q (w 0x183c03c800d0036 0x23cc4ef8312829b 0x23047e589ed079a 0x238c470803d11da) (w 0x53403c800d0036 0x6a625d81ba829b 0x53400780a1014d 0x238400688e3054a)) (q (w 0x394a050c2410f76 0x3a40fc81f704e2 0x2c17083a5074e 0x27c052887707d2) (w 0x1eec3cf80a100ee 0x238c15282410312 0x1e447488e1001a 0x3f2c3a882e6813f))) (q (q (w 0xe8c49288f28143 0x29643b83e919be 0x29402180dd11e5 0x10e24382410f76) (w 0x1354611885716f1 0x121c021877111d6 0x28413b809f165e 0x1e400688e311c2)) (q (w 0x10e01e82a5029a 0x6cc0b284830535 0x20942dd86810db2 0x4c3a68381100a) (w 0x1eec414879f1076 0x9441d283a706be 0x25f41e682410312 0x34471875105c6)))) (q (q (q (w 0x20fc162401391c2 0x65c696812711e6 0x5400988ed137a 0x238c15285c500f2) (w 0x1b4430788e1001a 0x10c03c81570086 0xb6c09385d08027 0x23b435883bd09aa)) (q (w 0x4c7e588eb12fa 0x238400788ab0752 0xa9403c800d11c6 0xdd2009c03d11e2) (w 0x9ca021c0790a06 0x22ac009803d0c1e 0xd5c55e409f801e 0xb7c0458087023e))) (q (q (w 0x5f40de88d905ba 0x27c3b888eb07aa 0xdbc43b85a31122 0x3c45583a902e6) (w 0x238c470803d1182 0x4c3ea8079001a 0x28656d8012813f 0x27843f684290161)) (q (w 0x16e022846f00b6 0x3be44b288410a15 0x1a32052c08b010e 0x117473340a78746) (w 0xb8c358837b1156 0x10bc124877111d6 0x1f5400688e311da 0x10c03c809f0026))))))) (q (q (q (q (q (q (w 0x27b4479404391c2 0x282058c8e111da 0x83c43b40438086 0x28616d82e1048a) (w 0x238445583a906a2 0x1f5403c800d11c6 0x10c04f801300de 0x4e01e80130d92)) (q (w 0x12846aa86b911e5 0x20a442a857b0752 0x1a1c15788ab0bd6 0x3c00a88e911e2) (w 0x238c47088c111da 0x10e006801b0026 0xea440585b905d9 0x1eec09181730872))) (q (q (w 0x23a434388ab051a 0x238c47088c1001e 0x23b402187d5001a 0x190440b4043819a) (w 0x1f540b980490262 0x2b2400d88ab11ce 0x2384460800f11ca 0x10c00dc013001a)) (q (w 0x23a2021c0cd11d2 0x49c05f401b8036 0x1f542c380c111e2 0x2b240c480b11f96) (w 0x23a4343801b0f8a 0x22ac1d487350f76 0x3447188e1001e 0x2d200dc04311da)))) (q (q (q (w 0x305452d857500be 0x10e10285890302 0xea44be8751037d 0x2384476800f1156) (w 0xfc00d800d11c6 0x2d14047813e8037 0x83c48b83e2807f 0x157c5cb84608093)) (q (w 0x6a024c0490ab6 0xb0417a401b807a 0x25fc14b824d0672 0x4041de83510d6a) (w 0x22ac0b983a90312 0x196c00988e111ca 0x1e615287d50036 0x27e0e3801b160e))) (q (q (w 0x1f5400982a111c1 0xa9404f801b160e 0x71c0078078813f 0x4c0068b3280f3) (w 0xe0c09787908163 0x1d4c047803f168a 0x4bc43e403f93ee 0x61401f8797077e)) (q (w 0x344fb87530162 0x1e415287d50026 0x23040d188e7013e 0xfe0668013807a) (w 0x22aa03cc3590389 0x3c18986870136 0x39400688e311c2 0x26e01e80130036))))) (q (q (q (q (w 0x21dc10784e70b69 0x22ac1d4835105c2 0x238c470803d002a 0x26c3ea8013001a) (w 0xfe01f80630036 0xef4065806d1f95 0x4c00d80e50626 0x238c00788ab0752)) (q (w 0x6fa006c8e1001a 0x3601e800d007e 0x36006803f15b5 0x15ac015401386fe) (w 0x33943f181070037 0xcc006403f801a 0x54c23a870c8067 0x2d6c178823b08aa))) (q (q (w 0x1204433822f05ae 0x44a031c00d1b8e 0x117c237826f1466 0x127c281800d1b8e) (w 0x1eaa036c00d08de 0x2c5a00dc00d0036 0x6c70a810b0e2e 0x1d8c35f401b801a)) (q (w 0x194c2b585328137 0x10c4056843b0972 0x1afc0a7800b0d76 0xa1413f83930326) (w 0x3e4474409f801a 0x2fe14480b191e6 0x2a3a060c1370019 0x37441d08309114e)))) (q (q (q (w 0x2c447640cb801a 0x23b413480be8163 0xcac00640bf91d6 0x3a67d0800c81bb) (w 0x3207cc3c30019 0xa0c00641018796 0x47e145800c8227 0x32091cdc70019)) (q (w 0x65400641279f0e 0x4de0c9800c825f 0x3209fc1870019 0xe54006414d8322) (w 0x5961e3800c82af 0x320b9c3990019 0xe6c006417d873a 0x6161e8800c8303))) (q (q (w 0x9f20c3c3a10019 0x4c19341918026 0x65613f800c8327 0x320cbc2850019) (w 0xf1400641a38792 0x6ee1c7800c8367 0x320dec3cf0019 0x2aac00641c58726)) (q (w 0x8ee510800c838f 0x32122c2fb0019 0x293400642499466 0x9be690800c849b) (w 0x32138cd230019 0xe4400642738cc6 0x9fe58b800c84fb 0x32141ca6f0019)))))) (q (q (q (q (q (w 0x397c0064285860e 0xa5e6cd800c8517 0x3214dc3090019 0x4c13c42a199ca) (w 0xa96782800c84f3 0x32157ce010019 0x4c77d42c18d26 0xb46392800c858b)) (q (w 0x3216acf990019 0x2ecc00642d79e12 0x2f605e800c85cf 0x32086c10d0019) (w 0x178c0064117822e 0xbbe1a4800c85db 0x3217ac35d0019 0xbc400642fb8fc6))) (q (q (w 0xbfe367800c85e3 0x32183cd0d0019 0x3e24006410f821e 0x5fe0bf800c8613) (w 0x3218dc3b90019 0x1c14006432187a6 0xca656f800c864f 0x320c6c18d0019)) (q (w 0x2bac006415382a6 0xcb61ef800c8657 0x3219cc8dd0019 0x2f0c0064343973a) (w 0xd5e5a6800c8693 0x321aec3e70019 0xfb4006435f8c9a 0xd961f7800c86c7)))) (q (q (q (w 0x321b3c3f70019 0xfec006437596c6 0xdfe240800c86fb 0x321c0c6050019) (w 0x194c0064383881e 0xe2e827800c870f 0x321c7cdcd0019 0x108c006439194ae)) (q (w 0xe56591800c8727 0x321ccc7ab0019 0xec4006439b8fea 0xe8648c800c873b) (w 0x321d2c4ef0019 0x255400643a79002 0xcbe197800c8753 0x321d5cc810019))) (q (q (w 0x11ec00642198432 0xec6433800c875f 0x321d9cfc90019 0x115400643b9944a) (w 0xf0e00989648783 0x321e2c4650019 0x1ee400643c788e6 0xf2e639800c8793)) (q (w 0x3202ac0550019 0x31400643338666 0xf3e245800c818b 0x321e8c9670019) (w 0x77c00643d39ba2 0xb6616c800c83bf 0x321eac4930019 0x3fc00640c98192))))) (q (q (q (q (w 0xf6e506800c81ff 0x321efca5d0019 0x23400640418082 0x56e0ad800c811b) (w 0x321f1cb110019 0x30cc00643e79456 0x36063800c87d3 0x292063c013086d)) (q (w 0x164c61c40138026 0x8ba052c18507d2 0xff447642f985f2 0xfb66f083e991c6) (w 0xa2407780f103e9 0x3c616a82f881df 0xe5c1d241f587a6 0x23aa16ac3d5024e))) (q (q (w 0xa3440e88f30b42 0xe965828446872f 0x11dc5828d910ae9 0x48c08083dd045e) (w 0x68433f43ef832e 0x105a1fac42f11e6 0x2b45778b391332 0xe2412d8c2887ef)) (q (w 0x2b241d283f7045e 0x1fdc1c28286874b 0x6e40da80e687f7 0xf1a0dacccd07ca) (w 0x137c069858d06ba 0x9fc5ad8257036a 0x1d84085896d045e 0x34194839907a6)))) (q (q (q (w 0x1f140ff88e281a7 0x2e425581a4836b 0x25b411782f90af2 0x32c1e981870216) (w 0x8ba0d2c0c90732 0x2b5c1fc41b98202 0x2bc1d1839305b6 0x12da13fc173030e)) (q (w 0xfdc57782cb1d02 0x279c6ca8dfd138e 0x123432a42f98d96 0x180c6c886751be6) (w 0x1b2c176822f160a 0x105a1aec18115b6 0x2dc300816f092e 0xd740038f3506ce))) (q (q (w 0x1444547810b09f6 0x32456d86cb0536 0x107420d8098816f 0x23a447588e50016) (w 0x5be46082890262 0xfbc23b81170a21 0x53a1aec3dd032e 0xf5c476436781ba)) (q (w 0x2c605888ea8727 0x3c21ebc3a302f9 0xa0c1e9800b015a 0xf2c173816081e3) (w 0x140c1e241618246 0x3ea173cadb0182 0x2b5c79a8c77052e 0xfde2dc8d7281f7)))))))) (q (q (q (q (q (q (w 0x6f611781bd05dd 0xe8c0e4820911a1 0x1dc478811d021a 0x2e5c21384b70a86) (w 0x98c82f857b13ba 0x56c27f83e30716 0x4361ea8ac50a06 0x98c42a857b003d)) (q (w 0xe8c45382410ae6 0x23c41e98327030e 0x7e281815b021a 0x2b1482f84310285) (w 0x23b2086c0ad04c6 0x23ac30c835b17ba 0x434044828d103a 0xe64720826908ba))) (q (q (w 0x56c00f8007015a 0xf5200fc50300da 0x2a5a086c1231582 0x98c2c18e4b0386) (w 0x13fc1c5822f0166 0x347438363065a 0x434065839907a6 0x7c2818ac50536)) (q (w 0x161c01a8574821b 0x8bc1888330806b 0x20ec01a83f48287 0x144412884eb09ee) (w 0xe640918289151e 0xa6c00f810d000e 0x2e9c6bf8416803f 0x9ae2c1826a821b)))) (q (q (q (w 0xb5469e80ad0219 0x1b407885bf1592 0xe32078c26b008a 0x3fa05ec0bd056a) (w 0x25b41e383c50546 0x945ad83110552 0xf4c0aa80bd0782 0x48c00681530652)) (q (w 0x2f60cb82d4804b 0x2f407fc837030d 0x55600f80250b7e 0x5542bc805f03e9) (w 0x16fc05e82830016 0x24d205ec01f004a 0x16bc14385450fee 0x11dc0dd8489015e))) (q (q (w 0x13ac2c3857504e6 0xebc0a14155951e 0x15d442385ae84e7 0xc9401d883e8507) (w 0xa1c3fb89350a8a 0x3844d6403b91ce 0xb6c4758351076a 0x15ec12087bb0076)) (q (w 0x47475f85308077 0xb2422c802f06a2 0x2edc59e8cc905b6 0x71c01d8673151a) (w 0x2e5c0db83090456 0x151414185890b0a 0xe8c14387f7126a 0x1c1358181015e))))) (q (q (q (q (w 0x140aa8a8f09d6 0x3c456488e7004a 0x7c05e819504e6 0x2f40028a8f106e) (w 0xee00f80f1004a 0x20ac5b481590411 0x8841d940e191ce 0x23a447f88e282b3)) (q (w 0x6de120882911da 0x9ce5db904b1e15 0x5641398385036d 0x24d42a2854901c2) (w 0x23c41658c0707f6 0x13ac135803b00ee 0x140aa8195151e 0x2b244738025017a))) (q (q (w 0x2a3c07f801f01e2 0x3c401280bd000a 0x2e4796401f803e 0xee0dd814e804b) (w 0x398205cc1630405 0x9646d440bd81f2 0xc2a070ca87151a 0x8ba06bc75701ae)) (q (w 0x2e41fe40f187a6 0xfa205cc2410f76 0x2e447140ff8746 0x7fa0aac8ed0173) (w 0x3c45588f30776 0x58e16d815991c6 0x1c7c04f8497070d 0x27e0e281230b0e)))) (q (q (q (w 0x27c058c2890161 0x27e0918269003e 0x6de0568431096d 0x6dc0ffc13707a9) (w 0x7c04f84d5158a 0xe1c00a8c30813f 0x6de05885870e3e 0x38416d8ad702b1)) (q (w 0x9043dd81d100ee 0x38646082870ea6 0x5b40db8ac50436 0x7c0e2819504d2) (w 0x27e0918289013e 0xdd478c80230a85 0x36c274831d0892 0x2b140ed85af0b62))) (q (q (w 0x18ac0368365007e 0x140c1b182ad1d0e 0x2b143be85ae83b7 0x76c1e2847d0cde) (w 0xd8c178856b0ada 0x76e09b85030c56 0xf74562899103d9 0xbec0b983a302aa)) (q (w 0xa2409b85870056 0x55600f809f03b6 0x7b6478839311d5 0xa640f6421b8746) (w 0x86c0db804b04f2 0x74415580ef0022 0x20ec143875302da 0x27c0ed828904a2)))))) (q (q (q (q (q (w 0x12e460801f02aa 0x55402580c901c1 0x7c0b681db0512 0x95c5ad404b813e) (w 0x2ddc1f2409f84ba 0x34f47ad871e81c3 0x5560e28ac90b0e 0x8bc0a18163088d)) (q (w 0x4341c48c2904b6 0x2b2469e83d5015a 0x1f140ca85bf026e 0x5540ab80af0312) (w 0x43600f804b00da 0x65409b83a507a9 0x12c00f810d02ae 0x892086c06d0b7e))) (q (q (w 0x3ac602844b094e 0x22a42c384cb082e 0xc42075c5770066 0x1f140ac41438762) (w 0x50c1c281558312 0xbc469e82db01d6 0x12c00f813f1592 0x9fa075c06d021a)) (q (w 0x3ac012896d01d2 0x3ae025806d021a 0x4c41558b651055 0xdcc34c8904821b) (w 0x3014415831302f6 0xf6425d85af0a8a 0x50e47381b5106a 0x19e0b9806717ad)))) (q (q (q (w 0x20d44648d35119d 0x19c1d181b50286 0x5dc47680710c5a 0x5b40198ac90b0e) (w 0xbc416d80eb0096 0x238a038c01f0246 0x20ac0a1c31302f6 0x58c10f816082c7)) (q (w 0x2ddc1a7810f0042 0x43e1d182a907ca 0x5860d581c3045d 0x10ac3ba87bb02b1) (w 0x5cc074816102c7 0x2b2416d8123021e 0x1c400580631182 0x4fc097813705e2))) (q (q (w 0x48c025801f02da 0x376c2d9406381d6 0xd8c2b5866f0b5e 0x2b5c687813f0c56) (w 0x1c609182f108a6 0x7600e802105a1 0x12b441581431181 0xf2c1a783a3003a)) (q (w 0xb4c005822f02e6 0x2b5c582807105ea 0x4bc09b82f11a1e 0x324091801f02da) (w 0x8602580631592 0x2fc2031c10d1181 0x2f5c38f83ad1a72 0x161c097813f17c2))))) (q (q (q (q (w 0x3a4057806281d3 0x1904415406382da 0xe14086c1310556 0x84564806302da) (w 0x230400f804b01d6 0x8cc12a81c0803f 0xf400f402183d2 0x11f401280d2803f)) (q (w 0x54c1b182a115ae 0x7c09182e705ee 0x3ec05840258a06 0x9a4025c1950182) (w 0x14f2031c025003e 0x10042b98b5b1c1a 0x28c00388a70806 0xe641e9818702fa))) (q (q (w 0x9400f80630196 0x12a012c01f15b6 0x12e00f82690246 0x18e00f807105cd) (w 0x88441582ab1181 0x5b400f80a30d96 0x9428180630512 0x12a414b83268147)) (q (w 0x12e025801f07a2 0x88c060c1311181 0xa240b680a30096 0x96012850300c6) (w 0x960128adb003d 0x18ac1b1801b0789 0x374a00dc12302a6 0x2fc025c15f0b0e)))) (q (q (q (w 0x18e3658d3d170e 0x5f2051c5030036 0x6c14480a301fe 0x7c01286410a06) (w 0x1dc05f81f48147 0xa24143875303a6 0x6c69e8b870096 0x1b2c051882b0a06)) (q (w 0x239a051c8c1003e 0x2fe2a28555126a 0x32c13485870161 0x2a3c27580bf0506) (w 0xa6c14482870fee 0x7c05185030036 0x85c17c81a48037 0x34a051c01f00da))) (q (q (w 0x54c1b18afd08fa 0x28c06485030246 0x14f43008b9681a7 0x2fc0c081c71e16) (w 0x13ec085822f0fee 0x1444582828709d6 0x34c14480b7151e 0x32461386cb0146)) (q (w 0x6e00f829b0036 0x18e00f806d00c5 0x18c5e982db02a9 0x1b2c69e8b870096) (w 0x9400f806d02b6 0x12e00d81370a06 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,220453289410566),(6,129202952192046),(7,157),(9,503638508551674704136989820968048816963599),(10,1777779),(11,130868618266211813188427790),(13,8486213927317631516704),(14,129201811284014),(15,136354878177326),(16,1085473073916133409),(18,1035934027770871840),(20,118205755318287),(21,1139531664017473651),(22,1139540461721452699),(24,614090803521155576604651806752),(25,16980123762),(26,76473708630562237414850675),(27,2072609),(29,5132063720527541229725601855004787),(30,33),(31,1139522319108358259),(32,1085496166010060846),(33,927828944950001711),(34,1695883),(35,128654806835287),(36,16711409809),(37,72544035611483648878297120),(38,2535603292888804274679759885295634),(41,9298244509318174671055),(42,16980295873),(43,65289705903537476936605844),(44,586846450401634976841080094856),(45,76473229100785262769782831),(48,1139547607808589857),(51,139100838772891),(52,1058472370833580146),(53,1085496716705669278),(55,1302685),(56,8892389113695854354478),(57,983154),(60,307045703770550168085833588783),(61,4501523526773130453030),(62,9335169526511544115314),(63,129206509060238),(64,15975173127648921772049),(65,76473708761182572412862578),(66,7464753769368126177029977337618449),(68,76171477306278366437564558),(70,16980435137),(72,87971601719435),(73,127004197453847),(74,549487538889965590),(76,1085458779393286190),(77,626470204061502298493289644147),(78,7464233779847732975262144062267449),(79,93469830881326),(80,8892262976066406457391),(82,139102046740637),(83,57124143269719434202447886),(84,995410427218190383),(85,1058466873208332402),(86,113809051148334),(87,15704932475),(88,9298240005718479364138),(90,7600707155339020124207),(92,76473708540444061485989920),(93,1085496718316396659),(94,12953493657),(96,7600770206282484547610),(97,1139547059394945169),(98,15704678523),(99,96725355269305459695362066),(101,8634004061488132546606),(102,1302574),(103,9335137998015282405490),(106,1058459722624262291),(107,869293146185547891),(108,4501361364196363853850),(110,12148170899),(111,1085484072321990798),(112,623994322433409538252004884624),(113,62870636630567371377090700),(114,16174538905),(116,76473192094691731503800434),(119,13651644583309427793939),(120,94569409872026),(124,12953559221),(128,16980091061),(132,139104396075215),(134,64685132119576842663616538),(136,626470204061646431275632189554),(137,15772000427),(138,5111523784331150422737993079275552),(139,13557530771),(140,549474892425592864),(141,995394484165582994),(143,15771984011),(145,15771983918),(147,98415552807026),(150,3172948079714691530758),(151,1269899),(154,1085484072321605767),(155,1269907),(158,20771662187712092303682546291626336262),(159,1286299),(162,454634856566621551944209781992469311930382),(164,1085491768768553075),(165,7600707143788107522090),(166,1302683),(167,626472622134709627167352127603),(169,129204562903086),(171,12013887643),(172,1441290432108953632),(174,139104396075209),(177,623984046563740080992891953178),(178,12953559197),(180,606657117106701645274896547980),(181,1020135437826175645975857856537),(183,2687558338937861533384722658993896779168350234),(186,9187564045424397779089),(188,5131994357497149804220033083375630),(190,12617859226),(191,12953313437),(192,12617924762),(193,19647110820264355939172366),(194,16980091037),(195,11946770586),(196,3539066),(197,8670933598773535981683),(198,129204562944139),(199,1058463570847686771),(200,1342130966025822218),(201,168228769128466),(202,11611234350),(203,11476754478),(204,16912441459),(205,1135039063265132751),(206,529900603615012280524558434351),(207,139102651064474),(208,136347831410803),(209,16980123837),(211,716157013214765191),(212,932323193627697223),(214,8855148803289835233310),(215,14497095825),(216,116560246309013),(217,12953559213),(220,139100905898152),(221,12685041835),(222,1139509673046728750),(223,1892466),(224,864778000075456545),(225,97318121644078),(226,12684976283),(227,12416622746),(228,563016481593065532),(229,46548145578689995953553450),(230,990910128474816657),(231,118761148915865),(232,1288047087694594062),(234,72542633276076947644211232),(235,1139540460714762354),(236,139104396075189),(238,13893116057),(239,963881383549460595),(242,963876433935155223),(245,36875152376570203150221343),(246,9298276037814301646908),(247,113652235457531251960594505),(248,57128275416953138807308302),(249,16174817433),(250,93468824289326),(251,1360113478899384334),(252,1360113478899417102),(253,1360118426701742121),(254,1360112928808026126),(255,94018647146542),(256,113810124972060),(257,1441187618913452064),(260,549456748805799950),(262,927847636915314703),(265,10551929440923711389721),(266,36574286084320138514333728),(267,9298280541963685773519),(268,132504104444049),(270,11806479192865420607517),(275,222104838832168),(280,11142482000992471957535),(283,8855428060561995464848),(285,10671562899),(286,8892371099300633321518),(287,127004801294382),(288,3383418),(289,126455112851503),(290,128657021624367),(292,13557194866),(294,129205569691802),(296,3440762),(297,1085496714423746606),(305,16980263066),(307,4464512927989814886425),(309,14295449714),(311,139103993299117),(312,139104932823221),(315,3407994),(317,6693497261335202253766673851301898),(318,139103389261938),(320,15705333875),(322,129204428783662),(323,3506298),(324,15704481907),(325,9298240006267967193242),(326,3473530),(327,10551749296938616569873),(328,1053936882281431087),(329,132505044336782),(333,84671724412974),(334,517290344743235863483545633632387133505593),(335,14497095696),(336,139101174317210),(338,139101174431920),(341,549456748805832726),(343,103364831731866),(344,1135037413930401981),(345,34155069322960886986653713),(346,15235440754),(347,9335133400945018658840),(352,1139547060938580083),(353,11806479223652350337056),(354,168229104672791),(355,26599578080260235488075790),(356,97318256042030),(357,97318255845422),(358,2361439975203838165016),(359,7084346956007787855919),(363,139104932954293),(364,9335106449724656681007),(372,86871620075543),(373,1040437628204556334),(374,139100369076378),(376,96768433020974),(377,1058472370632253600),(378,101716369686574),(382,72542670448844903520796719),(383,14765154418),(384,517972787932479526),(385,1049465718582886446),(386,8892380109248801128494),(387,16980091048),(388,9298023803246062305434),(389,98968060182643),(392,106114953125934),(393,136352327991353),(395,101716235460654),(396,1080969475833339951),(397,1053940179675463727),(400,8633769856713981050927),(401,2515320882982958146418694599032870),(403,103366173999219),(404,129205233991726),(405,14765670559),(407,134156190376050),(409,76473450475217250927140911),(410,1693419988130267224),(412,12617777311),(415,4501550553319300980824),(417,139104060088490),(418,6937411062853300203674309803769935),(420,129206509437085),(421,24181431311148993462222862),(422,4612194984014454849553),(424,549474892694028320),(425,83570534375447),(427,16979853471),(430,344406966280499192520565433533942140395566),(431,16442933362),(432,1080963428250681391),(433,129758144512046),(435,5132063720527541265754398873772147),(436,297122838540062315287765139462),(437,4501550551669362262064),(438,1693419988130267192),(439,19647258389713345988214801),(443,136352328261805),(444,72543445333714079042371699),(445,549497984988561450),(446,128656686080047),(447,12953428014),(448,1058433333942378611),(449,139103993176110),(450,16913350779),(452,14295916658),(455,14094516383),(456,139103993348269),(458,846764151456030862),(459,9298212922540211912746),(460,93468824322163),(461,132506923581613),(462,14765531295),(463,549502933931802674),(464,440743832623805448186019176462),(467,139099832139891),(468,1139514620178006049),(469,139104597278877),(470,134704335839346),(476,139101174382746),(478,549474892694093856),(479,4501298313801580666897),(481,234215219377815558),(482,1135039063265132590),(484,139104395952301),(485,129202750808110),(486,4501514496480909844512),(487,1058472915756965934),(488,136902151151776),(489,12148097178),(490,94018043166766),(491,11409768509),(492,1657386792527724592),(493,113810192195723),(495,10671595670),(496,4501523527323087593514),(497,14430060691),(499,10671538318),(501,279798327561762288056119066655),(502,594273787852341395136788676640),(503,42041866001029035683755456120258191406),(504,14508844018487257410486286),(506,916151800548456154388126130258),(507,59488064575352934304170806822050816103),(511,1657386792527921200),(514,139104395919438),(517,1085494515199189038),(518,1040445324785672238),(527,4501469472580807770126),(535,128658296430691),(538,14020088513050675347516),(543,14020628946655629901884),(545,118210990448785),(546,118760209195161),(551,8707800057076181770287),(553,132503030603822),(555,8855301913583276122144),(557,36876406755166664637276174),(566,74054676404203765445607560),(568,549497984988176395),(572,132503030833198),(583,911196413060111146336152584222),(584,968387730009702535),(588,1080969473349263407),(590,1657386792259289136),(598,7527100328527640297608),(599,72846451641924333822361767),(601,76473708761182569862742131),(608,228711304773754),(609,127008425763018),(636,19647110820264355939139598),(638,1058472919917772935),(640,1103499570611110003),(641,15436898419),(645,7545972485668694533214476156960818),(648,70730056581745549841088627),(662,1540279456911474710),(663,1540279456911376406),(665,9335169523761758765171),(670,75264192555660301204463731),(671,105563720744993),(692,139104060350578),(719,1139527816330846322),(761,14020592953043184468084),(764,297139463225581012236298698758),(785,12618608822715979284559),(800,1253521),(818,129206979240051),(838,19647258394225192691040270),(857,9335169523759611019379),(870,117661637386355),(875,93469629595694),(880,4501361364196363853846),(884,1139543212648136782),(885,2398346971400487747601),(886,2398328957001978265617),(903,1139543209829310579),(904,28110587807869520008265734),(915,4501298318750389633041),(916,1139543212648112304),(929,218254266155014),(930,213308745809960),(931,220457719136328),(932,222652312666118),(935,14228791441),(937,3514655),(944,927828394523099279),(954,3383583),(964,3186983),(966,3186987),(973,3481903),(975,3547439),(976,113809252556943),(977,3186995),(994,3547457),(996,7637668203528969142410),(998,106115288629401),(1003,139104395919520),(1006,130307833077937),(1007,299615645461887276137289482254),(1008,1117024664621293736),(1011,3514703),(1017,3449175),(1021,1139543212648317130),(1027,963881381267652723),(1028,3449191),(1029,3481959),(1034,198463056855046),(1035,117657944973335),(1038,3481963),(1039,1139531664151781490),(1045,117658348617751),(1052,3416435),(1053,3449203),(1055,136353804386393),(1060,7932816108707785031814),(1063,7637672709877576908938),(1064,13577312604387052888081),(1070,1085495067438088337),(1078,132504104632497),(1087,1121502421430042769),(1091,11806997106822568337440),(1095,13577312604387119996975),(1107,116010557792371),(1108,1139539362612633714),(1117,9298244509318174343337),(1133,139104395845792),(1156,7637762792865307517043),(1161,10551893420373096783894),(1162,869298094189404320),(1165,108203325485551235583762470),(1170,1139543212648104124),(1171,1121528814205796521),(1173,5821678020403366336922085264457753),(1175,12322780866295170981919),(1190,11142342353119804121105),(1195,3449209),(1206,132503232192558),(1214,4501514496481178279968),(1215,3547423),(1219,11806425149669892284448),(1220,96718677764131256539545629),(1223,111225787599529898595065903),(1233,14508844018487257410519054),(1251,9187564032779678744752),(1260,139102718124192),(1262,14832771279),(1274,16980476092),(1275,235308374245423),(1280,3383639),(1293,5756032738067560767504),(1308,3383631),(1324,9150670557827942449320),(1328,1085488470704095408),(1330,9335169526511208890573),(1338,1040445877024571527),(1341,23878056036510077672480790),(1343,8892393620597305336007),(1351,1053957775351300234),(1353,19647258394216945615552526),(1356,932332543839166602),(1357,13651153631026661179442),(1360,7933032307878446350474),(1363,1085497266461343889),(1368,2039894),(1369,113648177664781274600841272),(1370,1121528813803217103),(1375,32340684347767820887670790),(1378,136354878636147),(1380,1761394),(1384,117657945956491),(1385,12322888959833724805134),(1386,1121502422705283248),(1387,132504104607790),(1389,2039922),(1400,1135036313143730330),(1402,129207784136843),(1406,1139543212648317098),(1409,1139544862318485724),(1410,132503030800430),(1415,307042983687456023622700843014),(1421,1072093251404970791923085475871),(1423,1040428282355720238),(1430,139104597278829),(1431,3416427),(1432,128104447197230),(1439,716156463526002822),(1443,1085497268072218825),(1445,106113543651478),(1449,129206710821018),(1453,96768433111086),(1456,14020088508102268911676),(1458,16979796113),(1471,14564384972),(1475,16711885004),(1480,129207046324394),(1483,1810632),(1484,9335174029561348718773),(1491,14228791503),(1496,136355885326525),(1499,16174973137),(1501,1117010369090683032),(1509,1504313881341321230),(1511,87421510361227),(1512,139103993176218),(1513,792727003308638254),(1514,129206576603334),(1516,79167991570447),(1532,129206509035667),(1535,1085497268139204777),(1536,13356005721448725102666),(1538,14564294809),(1539,79724190687278),(1551,106113543651470),(1554,16174547097),(1562,13208413754460270772294),(1570,129206912172239),(1574,98416425255046),(1584,299615645461891771489036132384),(1588,114362901078169),(1592,16980197530),(1594,76473708761182572614697112),(1609,129206576603271),(1610,87421443252359),(1625,1139547610761756872),(1636,132506990485703),(1641,130305953980587),(1644,132506923581645),(1662,1139539912234213546),(1665,1135039612953878729),(1672,1139544862318362829),(1697,932333094467485841),(1698,8486479672687237652682),(1701,134705946730703),(1721,7261726632733512488302100442046562),(1726,9335137998015349260457),(1738,139104395919567),(1745,111611974123661),(1749,14430134386),(1753,136349642924089),(1761,1747432393037717551),(1762,121510599188622),(1765,1819489987075645487),(1776,113809185431598),(1794,13872496542763753201720),(1800,869295894964723857),(1808,968388282986668167),(1817,9298023808193931870364),(1820,118208238706835),(1824,113813010727054),(1832,129207784562858),(1833,31131758528153741401669642),(1842,116009148244110),(1844,891425031574052344718489354278),(1847,1049453076279795854),(1855,1049465171377447046),(1859,129207784546474),(1860,927828394320977935),(1865,15772262554),(1879,1085495067438227601),(1885,1053969871657287846),(1896,1139543212648366256),(1905,1080981022584717456),(1906,968383331963191431),(1914,111225640025577860217970735),(1916,1823983689688825871),(1925,132505916866772),(1927,1139544862318485692),(1934,129206576603278),(1937,136349643120727),(1941,534845713757813220527819587718),(1946,9298280541963685331113),(1951,14094123101),(1960,113260301246479),(1974,1139543212648005808),(1975,936862535235256395),(1989,1121524412400894064),(1990,79169199677487),(1991,936862535503691847),(2003,1121528812259319953),(2009,7600923328665922953231),(2016,9298244509318241558704),(2022,9335151511563211907253),(2038,16980312272),(2046,1135039055748030576),(2056,299615645461891771488432029721),(2057,932356183070220359),(2058,129207381909651),(2065,76473708761179823164465352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573951 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x114418e83170de9 0x16c438980db09d2 0x2e1c15680670b5e 0xd8c1e28bd30ad6) (w 0x4dc091862b1d0e 0x5b4365810c80c7 0x12c03182891182 0x6c2818025003e)) (q (w 0x85c55a8d94804b 0x1c436588e702de 0x5b409b812f004a 0x2b6c281801f0036) (w 0x22aa00dc03d003e 0x2acc476401f843a 0x6e066801a804b 0x161c13184fb0a65))) (q (q (w 0x74400882aa8097 0x2a008c2870ea6 0x7b2031c137025e 0x54c0c083a3011a) (w 0x2cc430640678036 0x2b425b85e708a2 0x1442036c23f0866 0x1c60cb801b0da2)) (q (w 0x7b40a980af0171 0x23b403381530746 0x6c0df803d0302 0x8ac3f08eba80cf) (w 0x8fc21980ad14ea 0x48c00d83d50616 0x374091803a8147 0xee0ca80670146)))) (q (q (q (w 0x45c476845d072d 0x48c13480b78512 0x2fe5cb85728173 0x6ec051803b0171) (w 0x65404d403b80ce 0x6541b381230376 0x144204dc1230376 0xec04d86d1016e)) (q (w 0x9a409181970376 0x6c0df801b00ce 0xf4c1bf822e8077 0x26e01d801b05d6) (w 0x28e471882b1525 0x12b4112801513b1 0x27c0e1876119fa 0x6140de8b1f062e))) (q (q (w 0xca4006809b0036 0xe6408180fd07a6 0x59a05bc0670076 0xbd404f80a3002a) (w 0xa1416d82a9063a 0xf141d188c10bc2 0x3403b8de10da2 0xe6408180fd0652)) (q (w 0xaa42f08b5a813f 0xf141e98329045e 0x28e00d803b016e 0x2cc05181c3163d) (w 0xe6400380b7013e 0x19c00d800d0536 0xfb2006c09b0076 0xec0be81f50746))))) (q (q (q (q (w 0x19e00682890136 0x32a04dc3a701e1 0xf400680670076 0x12da006c01b037e) (w 0x10cc05685e7060a 0x29fc2f3403b847e 0x19c42ec84b680cf 0x390423382b100ce)) (q (w 0x48c00d82cb0592 0x1b34158867680cf 0xa04368806709aa 0x60400d800d0246) (w 0x6c11e822f05da 0x65400681230502 0x8bc01d83d501ba 0x654006801b047a))) (q (q (w 0x22ea033c1230502 0x48c038409f960a 0x2e5c00a8f0a80e3 0xfbc03884fb1a06) (w 0x654006801b151e 0x6040918067032e 0x6c368835c8147 0x19c0918195001a)) (q (w 0x8bc06e8070815b 0x19c05180ad013e 0x48c0ca800d0036 0x25b4257825280cf) (w 0x3420583d3045e 0x3f02038c0670036 0x5f41e9896d0606 0x6c006840b0136)))) (q (q (q (w 0x6c0df807100ce 0x6c03681fe801b 0x19e0918281001a 0x6c368810d1181) (w 0x55c057806702da 0x19e01e8123001a 0x8fc01d80990181 0x5b400d813707aa)) (q (w 0xa040068157015e 0x8201dc0670246 0x19c01d81e90082 0x8600d81bf0246) (w 0x3400d840d00c5 0x18c006403b8042 0x14cc29084ac8083 0x8dc30e82250e32))) (q (q (w 0x1b442c383790ade 0xc7418b825f0bce 0x4fc04683a70706 0xf3c00682f1026e) (w 0x1b5c013801d0796 0x10400d8021047e 0x3e4188401d8076 0x222a031c2a901c2)) (q (w 0x1bdc7fe891d0566 0x18a422e88c1021a 0xc9c11686650cb2 0xf3c00e86d100c6) (w 0x6c09f82f10082 0xec010800d02da 0x106206800a803b 0x43475d848f118d)))))) (q (q (q (q (q (w 0x1b4436b8027180e 0x904414800b047e 0x4bc17882db0082 0x340b6801b026e) (w 0x7600e82890042 0x9e3218343045d 0x11e401381631181 0xbc416d8ad708a6)) (q (w 0x74205800d02da 0x9e01d801b0042 0x5b417884530181 0xa24010801d001a) (w 0x6fc01e803b004e 0x33400d86c90036 0x6b411888ec801b 0x6e146879b0296))) (q (q (w 0xa9c1488621022d 0x240d1800d0d66 0xee402a830b0d96 0x74281819a803b) (w 0x7413480b10043 0x110c5cb81cc804f 0x6a01dc223158a 0x9c01d801b8332)) (q (w 0x9e0068269003a 0x8400d822310fd 0x9a40068113045e 0x740588027003a) (w 0x140c145401b84d2 0x2d84479401d8542 0x21544758f3f11da 0x9141d182890482)))) (q (q (q (w 0x7415083270732 0x3200dc00d0036 0xb8c346401d88ae 0x7456288e30052) (w 0x3413483a3006e 0xc4471401d91da 0x334c3594021801a 0xc2c453811716a6)) (q (w 0x7600d801d0302 0x53a013c3a308ad 0xa2401386b3054e 0x6c006801d006e) (w 0x66401e8020803b 0x2c400d85030336 0x238a00ec01d04d2 0x12ec7f640218036))) (q (q (w 0x17ac41a849d004f 0x544788f51002e 0x140c00e8e5111d2 0x2304006802105c6) (w 0xf5c0ea403791da 0xdc144803b91c6 0xf400e801b001a 0x6c01d800c806f)) (q (w 0xf401b8199003a 0xde134817c803b 0x5c03b807f11c9 0x84171818903d6) (w 0x72a01dc8c1001a 0x5f4155826901e6 0x10bc475801301de 0x1c0c00e86d5002e))))) (q (q (q (q (w 0x6c26088390312 0x25f41e6833d0746 0xec006802105c6 0x1dc1d040139182) (w 0xa24006890900fe 0x239c09587488077 0x3b41db86cb044e 0xfc4455833d02e2)) (q (w 0x2941f5868d1346 0x91c01d88e51ea2 0x741348113045e 0x4c01082e30512) (w 0x9c569403b801a 0x3d4458d87e91562 0x5401d8e5111ca 0xa2400e850311d2))) (q (q (w 0x34009802105c6 0x1b2c40340139182 0x4c476401d88de 0x116c0cd8f508027) (w 0x2304281802191c6 0x6a47a840278332 0x300415f830100ee 0x2c4475845b131e)) (q (w 0x23a447988e3085e 0x90441484c1165e 0x23b401388c10512 0xf400d800d0026) (w 0x3db400482908027 0x68c387886d0616 0x12ca00dc2a10772 0xe8c471835105b6)))) (q (q (q (w 0x4c00d86430d66 0x1e41014027801a 0x11fc35983a306a2 0x1c0c1f0837b0c5a) (w 0x5a01dc2410f76 0x1a02020c2bf0572 0x4b435087a5018e 0x6420e8abf0006)) (q (w 0x217410488e501de 0x9043dd82db0576 0x20443b82511076 0x17a42e988eb04ea) (w 0x62402085cf0be2 0x23a4146880b085e 0x1dc26c84b680c7 0x18c0f5801711ca))) (q (q (w 0xec02085d30832 0x23c4475808110ee 0x202c0c488e9085e 0x238c460800d051a) (w 0x34009801b004e 0x7ac16d8728804f 0x23043748cb311c6 0xee0068cd90c86)) (q (w 0xdec11a847f161d 0xa343cd81fd07c2 0x39a4210881480c7 0xb7403182b90602) (w 0x7ac076847105be 0x101406c86e1011e 0x23a400a842f11d6 0x202c36a87030cb6))))))) (q (q (q (q (q (q (w 0xec47188c1051a 0x140c006801b004e 0x99402c40278026 0x1364553822f0077) (w 0x5f202cc21910ba 0x132031c6270be6 0x17a42e486790976 0x5c4455404d8c1e)) (q (w 0x544203812d02ca 0x3b41b6833506aa 0x9044228235009a 0x2bc40fe88e501da) (w 0x23c4292820903a2 0xa1c3a988f30342 0x2f62026c28d0f36 0x13403b8f5100b2))) (q (q (w 0x90442a806304d2 0x23a443688f30342 0x140c1cd8027001a 0x1364608013158a) (w 0x1444978b5311c9 0x64202cce530b96 0x164027c1fd009e 0x64c1cf868109d6)) (q (w 0xb746e1878d0f46 0x8240e8801701da 0x1d4c0c488e30c1e 0xa343cd82870fce) (w 0x3d4202cc2511076 0x164031c07700fe 0x9043dd82c300b3 0x23cc47188f10342)))) (q (q (q (w 0x3402688e91182 0x1214388404d804e 0xf0c19d81c9086a 0x64180406781ee) (w 0x7442388067046a 0x215414387530412 0x7bc128883b0d02 0x904422828d1016)) (q (w 0x1dc0448f5080cf 0x23c40d088eb00ce 0x23041fa88f3085e 0x134128883b11d2) (w 0x1360138013001a 0x1bd431683a3087d 0x21b41b88bff080e 0xb6c273867880db))) (q (q (w 0xefc43b8189002e 0x21dc7d38f5111c6 0x3e2c03688e3077e 0x230432d839b045e) (w 0x602038c24110aa 0xcec10188e30366 0x1a8c340831f058a 0x9043dd82951ca6)) (q (w 0xc3d282511076 0x5c4714003846a 0x3e2c79a806d05b6 0x1b6479865b045e) (w 0x64220824f0bf1 0x1e6180807b03ee 0x11c403c800300d9 0x196c10481d101de))))) (q (q (q (q (w 0x62400a88f30daa 0x90442a82870ea6 0x94441d828d0f36 0xe475842f11d2) (w 0x3d445ec84d907ed 0x23ac001806d80ee 0x54146880b00e2 0x13447488c111e6)) (q (w 0x4c281800d004e 0x7c44714003807a 0x190c25982690d66 0x9e281800d15fa) (w 0x1ca425d82db0695 0x9a4117892708ba 0x190c37487fb1966 0x9c1cd800d15fa))) (q (q (w 0x23cc00d81091ea2 0x1bdc2818149001a 0xf400980030512 0x36c710820c8007) (w 0xb6c1b0840903f2 0x9a407c8055054a 0x18ec13382cc8027 0x7ec283829d0c72)) (q (w 0x17ac54d8e05067e 0xf4200dc8f10342 0x4c479801b0446 0x3744a6800b10ee) (w 0x604134811f063e 0xfcc07c83d3038e 0x21544228829066e 0x20ec146879b0482)))) (q (q (q (w 0xffa009c8ed04a2 0x1adc31686f50bd2 0x1c0c04e88f105ae 0x18c22d401b86aa) (w 0x2304476801311c6 0x4e006800311d2 0x8b416c83471f99 0x9c01b80b0804f)) (q (w 0x3dbc1bd403781f2 0xdac15f84190976 0xa34405891b186a 0x3e3c180404d80ee) (w 0x300402084bb08ba 0x2e6447980b1131e 0x1dc7a8804d11e2 0x25f422d82e30746))) (q (q (w 0x10bc475803711c6 0x4c47488c111da 0xa340c48829103a 0x4e001800d0482) (w 0xde146879b03f1 0x1c618a8bd903f1 0x3e40be8ad504d2 0x238c031801680f7)) (q (w 0x1e6c0c488c100f6 0x2b5203dc00d051a 0x104c1a4408981f2 0x107c473408f938e) (w 0x336404788e50d96 0x394c0b880511156 0x13c4748503001a 0x183c10481d101da)))))) (q (q (q (q (q (w 0xa343cd82870ea6 0xb743c68063001a 0xb6c04488e31b86 0x4c001833700f6) (w 0x101a027c00d1182 0x5f40e3826900e2 0xcdc02c805181f2 0x34146879b1182)) (q (w 0x101a038c8f30342 0x16403dc0f9038e 0x13c0d0807105b6 0x4c001833711e6) (w 0x13e00688e91182 0x1dc7a88cc901bd 0xb6c35d81f9124a 0x190c7b68f0f04d2))) (q (q (w 0x1e6c027810115fa 0xc281800d051a 0xc54044404f8026 0x9b40778e5280b3) (w 0xdc0fb820904ea 0x94441d828d0f36 0xa34405806c80e3 0x394a036c8eb1182)) (q (w 0x22403c88e305ba 0xb6c32d83370daa 0xfd40d0806680f3 0x3bc238807911e2) (w 0x1b410481d100e2 0xa1c3a9833711e6 0x94441d828d0f36 0x23ac21788c111d2)))) (q (q (q (w 0x186c020830080cf 0x12d425b845d0832 0x3d445ec88e309b2 0xcdc038805100ee) (w 0xa3440e879b0312 0x23ac21788c111d2 0x394c00c85d28083 0x74407784710e92)) (q (w 0x202c14387530412 0x66128883b051a 0xaf415d83230ba5 0x238c16e8dcb0032) (w 0x1c0c02082db00f6 0x230421788eb00ce 0x13c146880b11d2 0xc19b800d0026))) (q (q (w 0x474068802e8027 0xfc41b0842d0072 0x47c20384170016 0x67c06e891504d2) (w 0x1541dc82a1038e 0x665e88101001a 0xbb2017c1c70549 0xe60808f0f068e)) (q (w 0xa2402a80290031 0x1062c382708033 0x23c477a862d13e9 0x20d447681010082) (w 0x18c0064041802e 0x6402088e2809f 0x6637b88f3001a 0xb6c171802f11c5))))) (q (q (q (q (w 0xe4476804f0032 0x1bdc47488c111e6 0x8ac12180130512 0xe01e800d0006) (w 0x16426c8e6f0c15 0x74443b80771d5e 0xa1c4728753051e 0x5b400688c101b2)) (q (w 0x4e0cc822b0006 0x86426c803b154d 0x21b447288771d5e 0xa3c0e88077045e) (w 0xe6c001816d01b2 0xa1c3a980130a06 0x4e0cc88c1001a 0x140c06c819b11c9))) (q (q (w 0x34009800302da 0x3c72009c8c10332 0x1d4c26c81d100ee 0xefc4fb88e510ee) (w 0x3446088e301b2 0x66009800302da 0x64460802111d9 0x6640098503001a)) (q (w 0x4dc2378aa08027 0x714016401995ea 0x8657e86430ff6 0x6402a402d8a06) (w 0xda200cc5030006 0x91c4738129024a 0x6c478822f0d96 0xf344be833d013a)))) (q (q (q (w 0x21c00c88e305c6 0x20a40e8839100ee 0xaac00888e50ea6 0x140c06c82870482) (w 0x2304381860f02da 0x23b400688e9002a 0x660018013005a 0x6e02a803f1721)) (q (w 0x6c134894d053d 0xa40e8877b0f36 0x3400a816d00aa 0x10418583a08037) (w 0x3447682e311d2 0x2f6426b8f1c8053 0x238c01480771ea2 0x23b400c81370036))) (q (q (w 0x3400988c1005a 0x12d410640138006 0xd0c204856b0fba 0xc2c1a0802b01ae) (w 0x1dc199810702ae 0x13428540198346 0x25f417182c5067a 0x20ec12087bb130e)) (q (w 0x3654476401b84a2 0x5421788e30036 0x36447288eb11d2 0x3bc77c88410f4e) (w 0x744128883b0556 0x6244bf800302da 0x23040098289001a 0x9a413d401b8e06)))))))) (q (q (q (q (q (q (q (w 0x640d18027064e 0x23ac474842f0036 0x3bc3a187d901b2 0x21c128883b0556) (w 0x440c4897f03a2 0xc0b6800d1182 0x174a008c0130512 0xaec1ec845d2026)) (q (w 0x2c43178c01057e 0x2024120882911da 0xa2413b8b2f04a2 0x1dc47588e9085e) (w 0x13646b9401991e6 0x239403b80110032 0xa3c06c81d110ee 0x202421788c111d2))) (q (q (w 0xa240c4825112fe 0x34001801302da 0x21dc5b280928007 0x2344718209077e) (w 0x3446082890006 0x4e22d88e28023 0x23045ec84d91fd9 0x3400a80111ea2)) (q (w 0xf345b28db28033 0x6447686c9001a 0x445ec808d11c6 0xc00682891182) (w 0x6627e805a8023 0x6e6be81b91ed9 0xa013cd4b1659 0x40c840298d92)))) (q (q (q (w 0x1d143c4878d0472 0xfc412583590532 0x653d84f91526 0x18b42d78ee30a65) (w 0x161c5b2887710a2 0x20d43688001102e 0x171447682e3002e 0x23447180150c1e)) (q (w 0xae00688e511e2 0x12cc76885d50041 0x1714006800105b6 0x140458140018c1e) (w 0x5b4131804b0b0e 0x11b2010c6430306 0x3c2c1178b0304ba 0x841aa81d90b0e))) (q (q (w 0x6c16082db002a 0x1b44000811d102e 0x23947a8802b0582 0x23447188c1001a) (w 0xa447880030022 0x2a4013888e8003 0x16c64984bb174e 0xb8c22d8017106a)) (q (w 0x23447188c1001a 0x5e00180010022 0x4400b810911d9 0x1dc00c40178002) (w 0x340088001002e 0x1bdc00940018006 0x1f3417e401191e6 0x205c0f281af088a))))) (q (q (q (q (w 0x93400a800d0da2 0x4406c86e102da 0x239447986f711da 0xefc43b4011801a) (w 0x7cc10f88e30027 0x1b843688817184a 0x3447288f30dee 0xb941a640118022)) (q (w 0x116c47181af10ee 0x239437b8015001a 0x4447988eb11da 0x15d425d8bca802f) (w 0x1f9c6818b970b5e 0x5c06c828702da 0x344728f510022 0x1bdc46080150006))) (q (q (w 0x822008c00111e6 0x6bc0e78bd9102e 0x3c455898911c6 0x3447681890f8a) (w 0x447986f71182 0x5400180110da2 0x5c05d8052802f 0xc00080150022)) (q (w 0x3b420e81448003 0x601e80008007 0x78c0f080230169 0x5609d81a68023) (w 0x3405a8c4d03cd 0x6603b8036802f 0x6200dc269014d 0xe8c0be839504d2)))) (q (q (q (w 0xc2c11682908033 0x2122010c31b0732 0x41c0800d016a 0x3400b831a804f) (w 0x6600c83508053 0xae00083810015 0x238c0108f8d0031 0x341448001008a)) (q (w 0xbe081831a805b 0x78a01cc05d0731 0x11bc1f1403b812e 0xe601c8020807f) (w 0xac013820f1c71 0x83c0f040278002 0x1067328105016a 0x8ac5a3831901c5))) (q (q (w 0x44c3108075158a 0x78462681870612 0x3a4c10780490e9e 0xe3c05f841304c6) (w 0x9c0c7802b0082 0x2472024c001001a 0x3eca025c911022a 0x12c37b80370032)) (q (w 0xe8c1348621089e 0x440c081870b56 0xe3c1958049002e 0x34015804104c6) (w 0x3c0008027031e 0x661078d42802f 0x14f2013c5872029 0x2b145ea81c71cfe)))))) (q (q (q (q (q (w 0x130c4ee81e10612 0x40545fc810b03be 0xac0008b5308de 0x5c015803f004e) (w 0x1946384017801e 0x2a013c00b0732 0x222a01bc001179e 0xfe39383bd1436)) (q (w 0x1b2c189804191c6 0x3400b8289006e 0x79a013c00f004e 0x401381410072) (w 0x782013c00d002e 0x4004820f005e 0x9c0048029001a 0xb2004c0170002))) (q (q (w 0x40048019002e 0xd40cc803e8013 0x2dfc2a184f711c6 0x3b9400a84911d26) (w 0x34002802107be 0x4ec36580070732 0x2436583130002 0x5e107803a802b)) (q (w 0x52c37b826311e5 0x32ca00cc49906f2 0x9e0ae86431d26 0x238c0cc8f8d0295) (w 0x5c0068019004e 0x1c1cc8269002a 0x1c00e80010012 0x1400680210012)))) (q (q (q (w 0x98a00cc009000e 0x1404131401d86f2 0x7432185870e32 0x2400b8007002a) (w 0x664020401d8002 0x44102801d0626 0x6400b8005001a 0x1c0c580010012)) (q (w 0x3401080150012 0x160048007000a 0x4cc003c02b0071 0x82c0f1823b03c2) (w 0x16002800d0002 0x2fa004c08511d9 0x98403a80e709c6 0xc3c43f8e111776))) (q (q (w 0x8bc082817f0702 0x38e412682af01f2 0x2d2c60f80230056 0x67200ac0010422) (w 0xac71c801501aa 0x307c0118211001a 0xe200ac0011696 0x3460f8b4b0272)) (q (w 0xba00cc0150002 0x5400c814115a2 0x2d2c60f8023001a 0x8ec00340158002) (w 0x2d2c60f8023002a 0x12003c001001a 0x40a68007007a 0x239400488768003))))) (q (q (q (q (w 0x1e7c4fb87e711d6 0x1612088290312 0x2b22003c00115b5 0x40df40098002) (w 0xb8c7a884f8802b 0x3184467401991da 0x3c8c00c88cd1192 0x30a00cc31311c6)) (q (w 0x14fc0e083a90b3e 0xc34112401d8002 0x3c2c0eb859d045e 0x15a41838a590fae) (w 0x64321807d18ea 0x24473882b003a 0x1c000800d002a 0xb840ba88768033))) (q (q (w 0x7a010c00d05b6 0x1dd43dd88f3001e 0x400683531226 0x2304471801911ca) (w 0x156c2c185ae803f 0x23b443b802109ce 0x1eec0ac82e305c2 0x36cc00689130eea)) (q (w 0x239400c800105d2 0xf446088e3003e 0x23941c286e08033 0x24ac039401f801a) (w 0x1b8448988910b0e 0x239400f8001001a 0x20ac473801911c6 0x66460803d0012)))) (q (q (q (w 0x7e0a68dab04c5 0x6040c380770035 0x78200dc00d03ce 0x5e10780170282) (w 0xd143f584bf0e8d 0x1a9409084f510ee 0x8542978623002e 0xeec51c8a01065e)) (q (w 0x2edc479816b06be 0x318421e88ed0106 0x239c41f8417083a 0x5347498ac904d6) (w 0x23c4448803d001a 0x6fc474800f1156 0x1c18988e50002 0x11a010c8e30032))) (q (q (w 0x239c00b80050222 0x7c2c38c7104c6 0x841be88e30002 0xe1400c814d001a) (w 0xdf44718017000a 0x640a6800d0042 0xf9a002c0011592 0x104423b8ad100be)) (q (w 0x161c6388f0b0aca 0x40a6826b003e 0x5c1c2803e803f 0x14037801f1592) (w 0xdf401e80070626 0x238c00c8001029a 0x92002c00d0042 0xc4c44387bf12ae))))))) (q (q (q (q (q (q (w 0x5400688e3000e 0x5406780198012 0xeaa00fc001000a 0x61409f881f02d2) (w 0x12dc06882251b46 0xf2453082ff0896 0x9f42c38d450aca 0x236c2df80091b2a)) (q (w 0x400f88a914ca 0x640038015000a 0x64030801c8033 0x76649800a8033) (w 0x40443d0829311d9 0x23a4478883f10ee 0x1bb423782491122 0x3400080050626))) (q (q (w 0x1c004882b002a 0x3d409e402191c6 0x82415580950116 0x23c441f88f3070a) (w 0x24473882b0042 0x1c4718019001a 0x2a6200cc03d1182 0x114237807f0492)) (q (w 0x1f22010c001029a 0xc82012c14d008a 0x340a680450922 0x4d419040278002) (w 0x534022802504fa 0x9c41f8c60804b 0xc4c00c800d11da 0x54474801f11c6)))) (q (q (q (w 0x9e002800711e2 0x400680c50049 0x940508118804b 0x3400f85bf004e) (w 0x5400383130032 0x6200fc8e3000a 0x802010c0050042 0x1c9c1de88770776)) (q (w 0x7c01088f3070a 0x34003831311c6 0x1601e8019000a 0x6600280010065) (w 0x23a441f841d058d 0x23047a888e51122 0x5400488e7000e 0x2e9c649401f801a))) (q (q (w 0x92415a800b188a 0x114035846f0336 0x6400f83850002 0x37140d7400b800a) (w 0x5b403b8bd90ae6 0x14b4109820909d6 0x2b24473882b107e 0x94414387f30ea6)) (q (w 0x1c46088910016 0x14000800d003e 0x2ec419780168017 0xe741798339033a) (w 0x6fc108800d029a 0xc8200bc0050002 0x2d2c60f8ad10046 0x5c0028001001a))))) (q (q (q (q (w 0x240058007029a 0xb3c52c4005807a 0x4006864300fa 0x2e00a800516ca) (w 0x161c00080690155 0x13143ef4017802a 0x23a443b88ed11ca 0xadc00b8e8911e2)) (q (w 0x9bc00a88e30016 0x2d94564858711ce 0x140a38001001a 0xe24622400b800e) (w 0xdbc3f48002802f 0x190443b80810dd6 0x3d4447288ab0776 0x34479800f11d2))) (q (q (w 0x2e9c00e4003800a 0x11bc0228249002e 0x238c00488e70006 0x183c000800b002a) (w 0x5e2001c03d1182 0x342f58ef50c22 0xeb407480be8013 0x30142b08d112046)) (q (w 0x20d400488ed1e16 0x2f6447888e90102 0x9f400388eb10ee 0x2bc000800d0b0e) (w 0x542df800516ca 0xc1c288e30006 0x190400240039182 0x3400180128013)))) (q (q (q (w 0xf446088e30012 0x261ed884e8007 0x49c0028b3f0035 0x81c0a680910002) (w 0x2e1718005192a 0x14001820b06ad 0x3400588ec801f 0x3caa005c00311c6)) (q (w 0x38cc0d8822906ee 0x446028133031a 0xce4021826b03c2 0x4006814d1d26) (w 0x2c00180050416 0xc072800f000e 0xe140184007800a 0x400688e315b6))) (q (q (w 0x39400a8007001e 0x8ec00480050006 0xf400280030416 0x131417287de8007) (w 0x21dc47688f111d2 0x7cc56d800d11ca 0x43208ac911ce 0x12003c003000a)) (q (w 0x1a004c00303ba 0x3a240048001037e 0x1400686410012 0x31a460280568003) (w 0x2e5c08d81b30f9a 0x8841ce83390b0a 0x8ec001817f017a 0x50002)))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h27 h55 h91 h95 h109 h111 h112 h119 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u59 := (R u123 Z3018 123)
  have good : Claims4 f s2573951 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3765,(R u1 Z8 1),(R u1 Z8 1)⟩,Z805,Z1644,Z2690⟩,⟨⟨Z308,Z3912,Z308,Z308⟩,Z1053,(R u34 Z1916 34),(R Z2934 u59 59)⟩,⟨⟨(R u65 Z443 65),Z4063,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1215,(R u109 Z2109 109),(R u63 Z3139 63)⟩,⟨(R u109 Z648 109),Z1452,(R (R Z2351 u45 45) u48 48),Z3488⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u112 Z822 112),Z1765,Z2736⟩,⟨⟨Z336,Z3937,Z336,Z336⟩,(R u18 Z1094 18),(R Z1981 u55 55),Z2969⟩,⟨⟨Z516,Z4119,Z516,Z516⟩,Z1242,(R u98 Z2163 98),(R Z3229 u128 128)⟩,⟨Z681,(R (R Z1499 u95 95) u125 125),(R u63 Z2399 63),Z3546⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3848,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z964 u81 81) u91 91),(R u34 Z1802 34),(R Z2779 u50 50)⟩,⟨⟨Z363,(R (R Z3964 u27 27) u91 91),Z363,Z363⟩,(R Z1151 u55 55),Z2017,(R Z3015 u114 114)⟩,⟨⟨(R Z562 u91 91),Z4164,(R Z562 u91 91),(R Z562 u91 91)⟩,(R u82 Z1316 82),(R u123 Z2216 123),Z3319⟩,⟨Z721,Z1521,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3617⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3880,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1010 82),Z1868,(R Z2880 u55 55)⟩,⟨⟨Z402,(R (R Z4034 u27 27) u91 91),Z402,Z402⟩,Z1190,(R u112 Z2054 112),(R Z3094 u59 59)⟩,⟨Z612,Z1413,(R u112 Z2267 112),Z3399⟩,⟨(R (R Z773 u95 95) u111 111),Z1548,(R u123 Z2635 123),Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3787,(R u65 Z28 65),(R u65 Z28 65)⟩,Z809,(R (R Z1655 u95 95) u128 128),(R Z2696 u114 114)⟩,⟨⟨Z315,Z3916,Z315,Z315⟩,Z1065,(R u98 Z1932 98),(R u123 Z2941 123)⟩,⟨⟨(R u65 Z450 65),Z4073,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1222,(R u34 Z2122 34),Z3198⟩,⟨Z656,Z1470,(R u112 (R u109 Z2359 109) 112),Z3495⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z906 82),Z1778,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z343,Z3943,Z343,Z343⟩,(R u82 Z1113 82),Z1985,(R Z2989 u50 50)⟩,⟨⟨Z525,Z4123,Z525,Z525⟩,(R (R Z1259 u17 17) u27 27),Z2185,(R u63 Z3239 63)⟩,⟨Z693,Z1503,(R u112 Z2474 112),Z3581⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3860,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z971 18),(R u98 Z1826 98),Z2787⟩,⟨⟨Z379,Z3975,Z379,Z379⟩,Z1156,Z2030,(R u127 (R u123 Z3049 123) 127)⟩,⟨Z568,(R u82 Z1325 82),Z2233,Z3325⟩,⟨Z736,Z1530,Z2604,Z3632⟩⟩,⟨⟨⟨Z261,Z3884,Z261,Z261⟩,Z1023,Z1881,(R Z2884 u55 55)⟩,⟨⟨Z406,(R (R Z4044 u27 27) u91 91),Z406,Z406⟩,Z1197,Z2060,(R u123 Z3105 123)⟩,⟨Z616,(R Z1418 u27 27),(R u109 Z2309 109),Z3436⟩,⟨Z777,(R u63 Z1562 63),Z2647,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3797,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u112 Z813 112),(R u98 Z1735 98),Z2709⟩,⟨⟨Z328,(R (R Z3923 u27 27) u91 91),Z328,Z328⟩,(R Z1072 u81 81),(R u98 Z1942 98),(R u123 Z2952 123)⟩,⟨⟨Z471,Z4078,Z471,Z471⟩,Z1226,(R u98 Z2148 98),Z3202⟩,⟨(R u109 Z660 109),Z1479,(R u109 Z2364 109),Z3517⟩⟩,⟨⟨⟨Z146,Z3830,Z146,Z146⟩,Z917,Z1790,Z2756⟩,⟨⟨Z347,Z3949,Z347,Z347⟩,(R u82 Z1120 82),(R (R Z2005 u111 111) u119 119),Z2998⟩,⟨⟨Z542,Z4156,Z542,Z542⟩,(R (R Z1282 u81 81) u91 91),(R Z2196 u59 59),(R u63 Z3265 63)⟩,⟨Z704,Z1509,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3591⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3866,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z985 18),(R u98 Z1837 98),Z2799⟩,⟨⟨Z387,Z3980,Z387,Z387⟩,(R Z1176 u95 95),Z2043,(R u127 (R u123 Z3061 123) 127)⟩,⟨Z575,(R u82 Z1332 82),Z2253,Z3335⟩,⟨Z748,Z1536,(R (R Z2619 u55 55) u59 59),Z3641⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3896,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1037,(R u109 Z1893 109),Z2904⟩,⟨⟨(R u1 Z421 1),(R (R Z4048 u27 27) u91 91),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1201,Z2074,Z3112⟩,⟨Z620,Z1438,(R (R u109 Z2324 109) u111 111),Z3452⟩,⟨Z782,(R u63 Z1573 63),Z2656,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3803,(R u1 Z103 1),(R u1 Z103 1)⟩,Z817,Z1746,(R Z2724 u55 55)⟩,⟨⟨Z332,Z3929,Z332,Z332⟩,(R u18 Z1081 18),(R u98 Z1950 98),(R Z2963 u125 125)⟩,⟨⟨(R Z509 u66 66),Z4111,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1230,(R u98 Z2157 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z671,(R (R Z1495 u95 95) u125 125),(R u112 Z2369 112),Z3538⟩⟩,⟨⟨⟨Z174,Z3835,Z174,Z174⟩,(R (R Z941 u17 17) u27 27),(R Z1795 u97 97),Z2767⟩,⟨⟨Z351,Z3957,Z351,Z351⟩,Z1130,(R (R Z2010 u111 111) u119 119),Z3007⟩,⟨⟨Z551,Z4160,Z551,Z551⟩,(R u18 Z1290 18),(R u123 Z2204 123),(R u63 Z3271 63)⟩,⟨Z717,Z1515,Z2499,Z3613⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3875,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1000 82),(R u98 Z1841 98),(R Z2805 u114 114)⟩,⟨⟨Z398,Z4030,Z398,Z398⟩,(R (R Z1181 u95 95) u119 119),Z2047,Z3086⟩,⟨Z591,Z1407,Z2258,Z3363⟩,⟨Z752,Z1541,(R u123 Z2628 123),Z3665⟩⟩,⟨⟨⟨Z302,Z3902,Z302,Z302⟩,(R Z1044 u17 17),Z1905,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4059,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1211,(R u109 Z2096 109),(R u63 Z3126 63)⟩,⟨Z632,(R Z1443 u91 91),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3463⟩,⟨Z789,Z1630,(R Z2673 u50 50),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3771,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z806,Z1646,Z2691⟩,⟨⟨Z309,Z3913,Z309,Z309⟩,Z1058,(R u34 Z1917 34),(R Z2935 u59 59)⟩,⟨⟨(R u65 Z446 65),Z4064,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1216,(R Z2114 u97 97),Z3177⟩,⟨(R u109 Z651 109),Z1455,(R u112 (R u109 Z2356 109) 112),Z3489⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u112 Z823 112),Z1766,Z2745⟩,⟨⟨Z340,Z3938,Z340,Z340⟩,(R u82 Z1103 82),(R Z1982 u55 55),Z2972⟩,⟨⟨Z517,Z4120,Z517,Z517⟩,Z1245,Z2166,(R u63 Z3232 63)⟩,⟨Z690,Z1500,(R u63 Z2401 63),Z3553⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3854,(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R Z965 u81 81) u91 91),(R u34 Z1810 34),Z2781⟩,⟨⟨Z375,Z3965,Z375,Z375⟩,(R Z1153 u55 55),Z2018,(R Z3016 u114 114)⟩,⟨⟨(R Z563 u91 91),Z4165,(R Z563 u91 91),(R Z563 u91 91)⟩,(R u82 Z1319 82),(R Z2218 u111 111),Z3321⟩,⟨Z722,Z1527,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3618⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3881,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1011 82),(R (R Z1874 u33 33) u45 45),(R Z2881 u55 55)⟩,⟨⟨Z403,(R (R Z4035 u27 27) u91 91),Z403,Z403⟩,Z1191,(R u112 Z2055 112),(R Z3096 u59 59)⟩,⟨Z613,Z1414,(R u112 Z2268 112),Z3424⟩,⟨(R (R Z774 u95 95) u111 111),Z1551,Z2636,Z3683⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3789,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u112 Z810 112),(R (R Z1656 u95 95) u128 128),(R Z2697 u114 114)⟩,⟨⟨Z317,Z3917,Z317,Z317⟩,Z1069,(R u98 Z1936 98),(R u123 Z2942 123)⟩,⟨⟨(R u65 Z452 65),Z4074,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1223,(R u34 Z2125 34),Z3199⟩,⟨(R u109 Z657 109),Z1471,(R u109 Z2361 109),Z3496⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3827,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z907 82),Z1779,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z344,(R (R Z3944 u27 27) u91 91),Z344,Z344⟩,(R u82 Z1114 82),Z1988,(R Z2991 u50 50)⟩,⟨⟨Z530,Z4153,Z530,Z530⟩,Z1267,(R Z2191 u59 59),(R u63 Z3240 63)⟩,⟨Z694,Z1504,(R u112 Z2476 112),Z3582⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3861,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z972 18),(R u98 Z1827 98),Z2788⟩,⟨⟨Z381,Z3976,Z381,Z381⟩,Z1158,(R u112 Z2039 112),(R u127 (R u123 Z3050 123) 127)⟩,⟨Z571,(R u82 Z1328 82),Z2239,Z3327⟩,⟨Z745,Z1533,Z2610,Z3635⟩⟩,⟨⟨⟨Z262,Z3885,Z262,Z262⟩,Z1026,(R u109 Z1886 109),Z2897⟩,⟨⟨(R u1 Z411 1),(R (R Z4045 u27 27) u91 91),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1198,Z2064,(R u123 Z3106 123)⟩,⟨Z617,Z1432,(R u109 Z2311 109),Z3439⟩,⟨Z778,(R u63 Z1563 63),Z2652,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3799,(R u1 Z100 1),(R u1 Z100 1)⟩,Z814,(R u98 Z1736 98),Z2710⟩,⟨⟨Z329,Z3924,Z329,Z329⟩,(R Z1074 u81 81),(R u98 Z1943 98),(R u123 Z2953 123)⟩,⟨⟨Z472,Z4108,Z472,Z472⟩,Z1227,(R u98 Z2151 98),Z3221⟩,⟨(R u109 Z663 109),Z1481,(R u109 Z2365 109),Z3521⟩⟩,⟨⟨⟨Z158,Z3831,Z158,Z158⟩,Z924,Z1791,Z2757⟩,⟨⟨Z348,Z3950,Z348,Z348⟩,(R u82 Z1121 82),(R Z2007 u119 119),Z3001⟩,⟨⟨Z543,Z4157,Z543,Z543⟩,(R (R Z1283 u81 81) u91 91),Z2198,(R u63 Z3266 63)⟩,⟨Z712,Z1510,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3594⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3868,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z997 82),(R u98 Z1838 98),(R Z2800 u114 114)⟩,⟨⟨Z388,(R (R Z4017 u27 27) u91 91),Z388,Z388⟩,(R (R Z1177 u95 95) u119 119),Z2044,(R u123 (R Z3068 u91 91) 123)⟩,⟨Z587,Z1337,(R u112 Z2254 112),Z3337⟩,⟨Z749,Z1538,(R (R Z2620 u55 55) u59 59),Z3651⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3897,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1038,Z1894,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),(R (R Z4049 u27 27) u91 91),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1202,Z2080,Z3113⟩,⟨Z621,Z1439,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3458⟩,⟨Z783,Z1606,Z2664,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3805,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u112 Z818 112),Z1751,(R Z2726 u55 55)⟩,⟨⟨Z333,Z3934,Z333,Z333⟩,(R u18 Z1083 18),Z1958,Z2965⟩,⟨⟨(R Z510 u66 66),Z4112,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1231,(R u98 Z2158 98),(R (R Z3225 u125 125) u128 128)⟩,⟨Z677,(R (R Z1496 u95 95) u125 125),(R u112 Z2370 112),Z3540⟩⟩,⟨⟨⟨Z176,Z3837,Z176,Z176⟩,Z949,(R Z1796 u97 97),Z2768⟩,⟨⟨Z354,Z3958,Z354,Z354⟩,Z1132,Z2011,Z3010⟩,⟨⟨Z556,Z4161,Z556,Z556⟩,(R u18 Z1293 18),(R u123 Z2206 123),(R u63 Z3273 63)⟩,⟨Z718,Z1516,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3614⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3876,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1007 82),Z1850,Z2859⟩,⟨⟨Z399,Z4031,Z399,Z399⟩,Z1182,(R u112 Z2051 112),Z3091⟩,⟨Z595,Z1410,(R u112 Z2261 112),Z3392⟩,⟨Z755,Z1542,(R u123 Z2629 123),Z3670⟩⟩,⟨⟨⟨Z304,Z3903,Z304,Z304⟩,(R Z1046 u17 17),(R u34 Z1906 34),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z437 65),Z4060,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1212,(R u109 Z2097 109),(R u63 Z3128 63)⟩,⟨(R Z643 u45 45),(R Z1444 u91 91),Z2329,Z3464⟩,⟨Z791,Z1631,Z2678,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3774,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u112 Z807 112),Z1649,Z2692⟩,⟨⟨Z310,Z3914,Z310,Z310⟩,Z1063,(R u34 Z1922 34),(R Z2938 u59 59)⟩,⟨⟨(R u65 Z447 65),Z4067,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1217,Z2117,Z3196⟩,⟨(R u109 Z653 109),Z1457,(R u112 (R u109 Z2357 109) 112),Z3491⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,(R u65 Z126 65),(R u65 Z126 65)⟩,Z824,(R Z1768 u33 33),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z341,Z3939,Z341,Z341⟩,(R u82 Z1107 82),(R Z1983 u55 55),Z2977⟩,⟨⟨Z519,Z4121,Z519,Z519⟩,Z1254,Z2170,(R u63 Z3235 63)⟩,⟨Z691,Z1501,(R u63 Z2402 63),Z3559⟩⟩,⟨⟨⟨Z194,Z3858,Z194,Z194⟩,(R (R Z967 u81 81) u91 91),(R u34 Z1811 34),Z2782⟩,⟨⟨Z377,Z3966,Z377,Z377⟩,(R Z1154 u55 55),Z2021,(R Z3017 u114 114)⟩,⟨⟨(R Z564 u91 91),Z4166,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u82 Z1322 82),Z2223,Z3323⟩,⟨Z723,Z1528,Z2594,Z3619⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3882,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1012 82),(R (R Z1877 u33 33) u45 45),(R Z2882 u55 55)⟩,⟨⟨Z404,(R (R Z4038 u27 27) u91 91),Z404,Z404⟩,Z1192,Z2056,(R u123 Z3100 123)⟩,⟨Z614,(R Z1415 u27 27),Z2273,Z3433⟩,⟨(R (R Z775 u95 95) u111 111),Z1552,(R u123 Z2640 123),Z3684⟩⟩⟩,⟨⟨⟨⟨Z88,Z3793,Z88,Z88⟩,Z811,(R (R Z1657 u95 95) u128 128),(R Z2699 u114 114)⟩,⟨⟨Z318,Z3918,Z318,Z318⟩,(R Z1070 u81 81),(R u98 Z1937 98),Z2946⟩,⟨⟨Z455,Z4075,Z455,Z455⟩,Z1224,(R u34 Z2131 34),Z3200⟩,⟨Z658,Z1473,(R u109 Z2362 109),Z3498⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3828,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z910 82),Z1781,Z2753⟩,⟨⟨Z345,Z3945,Z345,Z345⟩,(R u82 Z1115 82),Z1991,Z2992⟩,⟨⟨(R Z536 u27 27),Z4154,(R Z536 u27 27),(R Z536 u27 27)⟩,Z1268,(R Z2193 u59 59),(R u63 Z3246 63)⟩,⟨Z695,Z1506,(R u112 Z2479 112),Z3586⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3862,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z981 18),(R u98 Z1828 98),Z2793⟩,⟨⟨Z383,Z3977,Z383,Z383⟩,Z1161,Z2040,(R u127 (R u123 Z3055 123) 127)⟩,⟨Z573,(R u82 Z1329 82),Z2243,Z3328⟩,⟨Z746,Z1534,(R (R Z2615 u55 55) u59 59),Z3637⟩⟩,⟨⟨⟨Z287,Z3886,Z287,Z287⟩,Z1027,(R u109 Z1887 109),Z2898⟩,⟨⟨(R u1 Z417 1),(R (R Z4046 u27 27) u91 91),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1199,Z2067,(R u123 Z3107 123)⟩,⟨Z618,Z1433,(R u109 Z2320 109),Z3445⟩,⟨Z779,(R u63 Z1568 63),Z2654,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3800,(R u1 Z101 1),(R u1 Z101 1)⟩,Z815,(R u98 Z1739 98),(R Z2721 u55 55)⟩,⟨⟨Z330,Z3925,Z330,Z330⟩,Z1076,(R u98 Z1944 98),(R u123 Z2954 123)⟩,⟨⟨Z498,Z4109,Z498,Z498⟩,Z1228,(R u98 Z2152 98),Z3222⟩,⟨(R u109 Z664 109),Z1490,(R u112 Z2367 112),Z3524⟩⟩,⟨⟨⟨Z159,Z3832,Z159,Z159⟩,Z936,(R Z1793 u97 97),Z2761⟩,⟨⟨Z349,Z3955,Z349,Z349⟩,Z1126,(R (R Z2008 u111 111) u119 119),Z3003⟩,⟨⟨Z545,Z4158,Z545,Z545⟩,(R (R Z1285 u81 81) u91 91),(R u123 Z2199 123),(R u63 Z3268 63)⟩,⟨Z713,Z1513,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3596⟩⟩,⟨⟨⟨Z218,Z3873,Z218,Z218⟩,(R u82 Z998 82),(R u98 Z1839 98),(R Z2802 u114 114)⟩,⟨⟨Z389,Z4019,Z389,Z389⟩,(R (R Z1179 u95 95) u119 119),(R u112 Z2045 112),Z3071⟩,⟨Z588,Z1394,(R u112 Z2255 112),Z3339⟩,⟨Z750,Z1539,(R u123 Z2622 123),Z3658⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3900,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1039,(R u109 Z1898 109),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4050,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1205,(R (R Z2089 u33 33) u45 45),(R Z3123 u128 128)⟩,⟨Z626,Z1440,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3460⟩,⟨Z785,Z1617,Z2665,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3806,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u112 Z819 112),Z1763,Z2732⟩,⟨⟨Z334,Z3935,Z334,Z334⟩,(R u18 Z1087 18),Z1959,Z2966⟩,⟨⟨Z512,Z4113,Z512,Z512⟩,Z1234,(R u98 Z2160 98),(R (R Z3226 u125 125) u128 128)⟩,⟨Z678,(R (R Z1497 u95 95) u125 125),(R u112 Z2371 112),Z3542⟩⟩,⟨⟨⟨Z186,Z3839,Z186,Z186⟩,Z950,Z1799,(R Z2776 u50 50)⟩,⟨⟨Z356,Z3959,Z356,Z356⟩,Z1135,Z2014,(R Z3012 u114 114)⟩,⟨⟨(R Z559 u91 91),Z4162,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u18 Z1299 18),(R u123 Z2210 123),Z3317⟩,⟨Z719,Z1519,Z2525,Z3615⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3877,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1008 82),Z1852,Z2871⟩,⟨⟨Z400,Z4032,Z400,Z400⟩,Z1184,(R u112 Z2052 112),(R Z3092 u59 59)⟩,⟨Z598,Z1411,(R u112 Z2262 112),Z3395⟩,⟨Z761,Z1545,Z2630,Z3671⟩⟩,⟨⟨⟨Z305,Z3906,Z305,Z305⟩,(R Z1048 u17 17),(R u34 Z1910 34),Z2912⟩,⟨⟨(R u65 Z440 65),Z4061,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1213,(R u109 Z2102 109),(R u63 Z3135 63)⟩,⟨Z646,(R Z1445 u91 91),Z2348,Z3465⟩,⟨Z794,Z1632,Z2679,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,Z808,(R (R Z1654 u95 95) u128 128),(R Z2695 u114 114)⟩,⟨⟨Z314,Z3915,Z314,Z314⟩,Z1064,Z1929,(R u123 Z2940 123)⟩,⟨⟨(R u65 Z449 65),Z4068,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1218,(R u34 Z2119 34),Z3197⟩,⟨(R u109 Z654 109),Z1469,(R u112 (R u109 Z2358 109) 112),Z3493⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1777,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z342,Z3940,Z342,Z342⟩,(R u82 Z1109 82),(R Z1984 u55 55),Z2978⟩,⟨⟨Z521,Z4122,Z521,Z521⟩,(R (R Z1256 u17 17) u27 27),Z2179,(R u63 Z3236 63)⟩,⟨Z692,Z1502,(R u112 Z2472 112),Z3560⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3859,(R u1 Z199 1),(R u1 Z199 1)⟩,Z970,Z1824,Z2783⟩,⟨⟨Z378,Z3969,Z378,Z378⟩,(R Z1155 u55 55),Z2027,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z565,Z4167,Z565,Z565⟩,(R u82 Z1323 82),Z2231,Z3324⟩,⟨Z724,Z1529,Z2597,Z3620⟩⟩,⟨⟨⟨Z249,Z3883,Z249,Z249⟩,Z1021,(R u109 Z1880 109),(R Z2883 u55 55)⟩,⟨⟨Z405,(R (R Z4039 u27 27) u91 91),Z405,Z405⟩,Z1196,(R u112 Z2057 112),(R u123 Z3101 123)⟩,⟨Z615,(R Z1416 u27 27),(R u109 Z2307 109),Z3434⟩,⟨(R (R Z776 u95 95) u111 111),(R u63 Z1557 63),(R Z2643 u119 119),Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3794,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u112 Z812 112),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2700⟩,⟨⟨Z320,Z3919,Z320,Z320⟩,(R Z1071 u81 81),(R u98 Z1938 98),Z2948⟩,⟨⟨Z460,Z4077,Z460,Z460⟩,Z1225,(R u98 Z2145 98),Z3201⟩,⟨(R u109 Z659 109),Z1478,(R u109 Z2363 109),Z3500⟩⟩,⟨⟨⟨Z139,Z3829,Z139,Z139⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1789,Z2755⟩,⟨⟨Z346,Z3946,Z346,Z346⟩,(R u82 Z1119 82),Z1997,Z2997⟩,⟨⟨Z539,Z4155,Z539,Z539⟩,Z1280,(R Z2195 u59 59),(R u63 (R (R Z3247 u55 55) u59 59) 63)⟩,⟨Z700,Z1508,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3589⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3864,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z983 18),(R u98 Z1836 98),Z2794⟩,⟨⟨Z386,Z3979,Z386,Z386⟩,Z1167,(R u112 Z2042 112),(R u127 (R u123 Z3056 123) 127)⟩,⟨Z574,(R u82 Z1331 82),(R u112 Z2250 112),Z3333⟩,⟨Z747,Z1535,(R (R Z2616 u55 55) u59 59),Z3639⟩⟩,⟨⟨⟨Z293,Z3895,Z293,Z293⟩,Z1032,(R u109 Z1892 109),Z2901⟩,⟨⟨(R u1 Z420 1),(R (R Z4047 u27 27) u91 91),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1200,Z2068,Z3111⟩,⟨Z619,Z1437,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3451⟩,⟨Z780,(R u63 Z1569 63),Z2655,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3801,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u112 Z816 112),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2722 u55 55)⟩,⟨⟨Z331,Z3928,Z331,Z331⟩,(R u18 Z1077 18),(R u98 Z1948 98),Z2958⟩,⟨⟨(R Z507 u66 66),Z4110,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1229,(R u98 Z2154 98),Z3223⟩,⟨Z665,(R Z1494 u95 95),(R u112 Z2368 112),Z3536⟩⟩,⟨⟨⟨Z173,Z3833,Z173,Z173⟩,(R (R Z938 u17 17) u27 27),(R Z1794 u97 97),Z2762⟩,⟨⟨Z350,Z3956,Z350,Z350⟩,Z1129,(R (R Z2009 u111 111) u119 119),Z3004⟩,⟨⟨Z547,Z4159,Z547,Z547⟩,Z1288,Z2200,(R u63 Z3269 63)⟩,⟨Z716,Z1514,Z2488,Z3601⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3874,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z999 82),(R u98 Z1840 98),(R Z2804 u114 114)⟩,⟨⟨Z395,Z4028,Z395,Z395⟩,(R (R Z1180 u95 95) u119 119),(R u112 Z2046 112),Z3085⟩,⟨Z590,Z1406,(R u112 Z2256 112),Z3341⟩,⟨Z751,Z1540,Z2624,Z3661⟩⟩,⟨⟨⟨Z300,(R (R Z3901 u27 27) u91 91),Z300,Z300⟩,Z1043,(R Z1901 u97 97),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4053,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1210,(R u109 Z2091 109),(R u63 Z3125 63)⟩,⟨Z630,(R Z1442 u91 91),(R (R u109 Z2327 109) u125 125),Z3462⟩,⟨Z788,Z1629,(R Z2670 u50 50),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3809,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u112 Z821 112),Z1764,Z2733⟩,⟨⟨Z335,Z3936,Z335,Z335⟩,(R u18 Z1089 18),(R Z1979 u55 55),Z2968⟩,⟨⟨Z513,Z4118,Z513,Z513⟩,Z1235,(R u98 Z2161 98),(R (R Z3227 u125 125) u128 128)⟩,⟨Z679,(R Z1498 u125 125),Z2374,Z3543⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3841,(R Z190 u66 66),(R Z190 u66 66)⟩,Z962,(R u34 Z1801 34),(R Z2778 u50 50)⟩,⟨⟨Z357,Z3960,Z357,Z357⟩,Z1141,Z2015,(R Z3013 u114 114)⟩,⟨⟨(R Z561 u91 91),Z4163,(R Z561 u91 91),(R Z561 u91 91)⟩,(R u18 Z1306 18),(R u123 Z2212 123),Z3318⟩,⟨Z720,Z1520,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3616⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3879,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1009 82),Z1855,Z2872⟩,⟨⟨Z401,Z4033,Z401,Z401⟩,Z1187,Z2053,(R Z3093 u59 59)⟩,⟨Z607,Z1412,(R u112 Z2266 112),Z3397⟩,⟨(R Z771 u95 95),Z1547,(R u123 Z2634 123),Z3680⟩⟩,⟨⟨⟨Z307,Z3907,Z307,Z307⟩,Z1051,(R u34 Z1911 34),(R Z2933 u59 59)⟩,⟨⟨(R u65 Z441 65),Z4062,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1214,(R u109 Z2103 109),(R u63 Z3137 63)⟩,⟨Z647,Z1447,Z2349,Z3467⟩,⟨Z804,Z1643,Z2680,Z3763⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
