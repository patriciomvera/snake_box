import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2435288 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 6241853525) (lf 141838208024582) (lf 141838208024582)) (node (lf 50031738740763) (lf 1013430876934635680) (lf 50031738740763) (lf 50031738740763)) (node (lf 8560118009301034123400) (lf 3359031) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115557138589) (lf 119859250413626) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 10403045515) (lf 15101272277) (lf 10403045515) (lf 10403045515)) (node (lf 121506840682651) (lf 16980484301) (lf 121506840682651) (lf 121506840682651)) (node (lf 11812520078) (lf 3260741) (lf 11812520078) (lf 11812520078)) (lf 14228750536)) (node (node (lf 12013723795) (lf 1810525) (lf 12013723795) (lf 12013723795)) (node (lf 53328528793625) (lf 206715971502136) (lf 53328528793625) (lf 53328528793625)) (node (lf 12685090997) (lf 3252619) (lf 12685090997) (lf 12685090997)) (lf 1679563)) (node (node (lf 10268893319) (lf 139103322218709) (lf 10268893319) (lf 10268893319)) (node (lf 864779649745649816) (lf 3547567) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1414163272302936090) (lf 1523770) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 13624729743))) (node (node (node (lf 1006706695) (lf 16443416787) (lf 1006706695) (lf 1006706695)) (node (lf 102814874558611) (lf 860233) (lf 102814874558611) (lf 102814874558611)) (node (lf 1417387) (lf 3391803) (lf 1417387) (lf 1417387)) (node (lf 9298010295745849426076) (lf 123158187999296) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 1171471) (lf 14564270233) (lf 1171471) (lf 1171471)) (node (lf 1288047087694594070) (lf 15839592656) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 12953460909) (lf 3244381) (lf 12953460909) (lf 12953460909)) (lf 5436416009)) (node (node (lf 14161436819) (lf 68725718605909) (lf 14161436819) (lf 14161436819)) (node (lf 53330676293661) (lf 1711436585663037532) (lf 53330676293661) (lf 53330676293661)) (node (lf 16443220149) (lf 3506553) (lf 16443220149) (lf 16443220149)) (lf 7315497035)) (node (node (lf 84628054252200188107210772) (lf 139103053717661) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1482921) (lf 3490073) (lf 1482921) (lf 1482921)) (node (lf 103366643761306) (lf 85772107743256) (lf 103366643761306) (lf 103366643761306)) (lf 13557612686))) (node (node (node (lf 10134610055) (lf 14832803989) (lf 10134610055) (lf 10134610055)) (node (lf 102815008776339) (lf 1933482) (lf 102815008776339) (lf 102815008776339)) (node (lf 7315234859) (lf 3375425) (lf 7315234859) (lf 7315234859)) (node (lf 106115490054320) (lf 138553498501216) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 10671480967) (lf 1558296054712647754) (lf 10671480967) (lf 10671480967)) (node (lf 87971601793174) (lf 7852417075) (lf 87971601793174) (lf 87971601793174)) (node (lf 12953460905) (lf 3440993) (lf 12953460905) (lf 12953460905)) (lf 14564270279)) (node (node (lf 954862087250813074) (lf 68725987057741) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 123705863954589) (lf 139104597410012) (lf 123705863954589) (lf 123705863954589)) (node (lf 1515577) (lf 3391869) (lf 1515577) (lf 1515577)) (lf 14832738507)) (node (node (lf 7969822186296669536392) (lf 1843297) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 335911) (lf 3440927) (lf 335911) (lf 335911)) (node (lf 35738222026781) (lf 123155503644696) (lf 35738222026781) (lf 35738222026781)) (lf 15101206729))) (node (node (node (lf 13356032135) (lf 1777753) (lf 13356032135) (lf 13356032135)) (node (lf 8043492070650799079562) (lf 200118431744044) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685025453) (lf 3522881) (lf 12685025453) (lf 12685025453)) (lf 178126521466952)) (node (node (lf 1812111379) (lf 120410684874907) (lf 1812111379) (lf 1812111379)) (node (lf 1318945) (lf 958549) (lf 1318945) (lf 1318945)) (node (lf 1482805) (lf 3309933) (lf 1482805) (lf 1482805)) (lf 15638077641)) (node (node (lf 87421443301523) (lf 123709890977997) (lf 87421443301523) (lf 87421443301523)) (node (lf 106113677893785) (lf 3187075) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288703129) (lf 3383707) (lf 106115288703129) (lf 106115288703129)) (lf 15906611405)) (node (node (lf 50029859676187) (lf 123709823844560) (lf 50029859676187) (lf 50029859676187)) (node (lf 15637749927) (lf 3195173) (lf 15637749927) (lf 15637749927)) (node (lf 68723839311917) (lf 123155772080156) (lf 68723839311917) (lf 68723839311917)) (lf 1728595)))) (node (node (node (node (lf 1138823) (lf 6241820693) (lf 1138823) (lf 1138823)) (node (lf 87421711769747) (lf 7047241767) (lf 87421711769747) (lf 87421711769747)) (node (lf 1400875) (lf 3424567) (lf 1400875) (lf 1400875)) (node (lf 139101174472885) (lf 123157785346106) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 11476885643) (lf 14564368537) (lf 11476885643) (lf 11476885643)) (node (lf 8117288054694580748428) (lf 16980484269) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11409866894) (lf 3293509) (lf 11409866894) (lf 11409866894)) (lf 1646791)) (node (node (lf 14161207443) (lf 53332555817037) (lf 14161207443) (lf 14161207443)) (node (lf 53330676293663) (lf 206715971371064) (lf 53330676293663) (lf 53330676293663)) (node (lf 12416622741) (lf 3375481) (lf 12416622741) (lf 12416622741)) (lf 1794251)) (node (node (lf 10671546515) (lf 123709890928797) (lf 10671546515) (lf 10671546515)) (node (lf 1008911880453062808) (lf 3178773) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1414162721943142426) (lf 1572928) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 13960298694))) (node (node (node (lf 2617319431) (lf 14832836821) (lf 2617319431) (lf 2617319431)) (node (lf 120407060603027) (lf 860201) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550758539) (lf 3440955) (lf 12550758539) (lf 12550758539)) (node (lf 1441187618913452064) (lf 138551351017536) (lf 1441187618913452064) (lf 1441187618913452064))) (node (node (lf 10671480971) (lf 123709622493337) (lf 10671480971) (lf 10671480971)) (node (lf 1288047087694594062) (lf 15839592624) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 1450157) (lf 3318163) (lf 1450157) (lf 1450157)) (lf 7047159881)) (node (node (lf 10182981059645553156114) (lf 68725718605901) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 53330676293657) (lf 1711436585663037500) (lf 53330676293657) (lf 53330676293657)) (node (lf 170428060811302) (lf 3187075) (lf 170428060811302) (lf 170428060811302)) (lf 6241787981)) (node (node (lf 84628054252200188107210760) (lf 139103053652125) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1482925) (lf 3522841) (lf 1482925) (lf 1482925)) (node (lf 102816283967642) (lf 102264782405656) (lf 102816283967642) (lf 102816283967642)) (lf 1712209))) (node (node (node (lf 11208351879) (lf 1728711) (lf 11208351879) (lf 11208351879)) (node (lf 120407194820755) (lf 15839346858) (lf 120407194820755) (lf 120407194820755)) (node (lf 7315365933) (lf 3408193) (lf 7315365933) (lf 7315365933)) (lf 106115490054304)) (node (node (lf 10671480967) (lf 1558296054712647706) (lf 10671480967) (lf 10671480967)) (node (lf 87971601793166) (lf 203417436569650) (lf 87971601793166) (lf 87971601793166)) (node (lf 483379) (lf 3490145) (lf 483379) (lf 483379)) (lf 15638012103)) (node (node (lf 954862087519248530) (lf 68725987057693) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106113677910169) (lf 139104597409980) (lf 106113677910169) (lf 106113677910169)) (node (lf 532537) (lf 3416479) (lf 532537) (lf 532537)) (lf 15906480331)) (node (node (lf 7969822190145161576584) (lf 1585320401323098144) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 319495) (lf 3490079) (lf 319495) (lf 319495)) (node (lf 68723839311931) (lf 138548666662936) (lf 68723839311931) (lf 68723839311931)) (lf 1712329))) (node (node (node (lf 109962438189190) (lf 6510288981) (lf 109962438189190) (lf 109962438189190)) (node (lf 8043618171440365453450) (lf 2072813) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11879669903) (lf 3547567) (lf 11879669903) (lf 11879669903)) (lf 1679561)) (node (node (lf 3422724115) (lf 120960977617098) (lf 3422724115) (lf 3422724115)) (node (lf 35736342749213) (lf 16913440948) (lf 35736342749213) (lf 35736342749213)) (node (lf 7852171315) (lf 3342701) (lf 7852171315) (lf 7852171315)) (lf 14027399305)) (node (node (lf 10268893331) (lf 123709890977949) (lf 10268893331) (lf 10268893331)) (node (lf 123705863938201) (lf 3350935) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115288604825) (lf 1245208) (lf 106115288604825) (lf 106115288604825)) (lf 14027415751)) (node (node (lf 32437673615379) (lf 123709823844512) (lf 32437673615379) (lf 32437673615379)) (node (lf 15637815465) (lf 3326245) (lf 15637815465) (lf 15637815465)) (node (lf 68723839311901) (lf 138548935098396) (lf 68723839311901) (lf 68723839311901)) (lf 14698586323)))) (node (node (node (node (lf 1204359) (lf 7852433429) (lf 1204359) (lf 1204359)) (node (lf 87421711769739) (lf 860199) (lf 87421711769739) (lf 87421711769739)) (node (lf 163830185680906) (lf 3506487) (lf 163830185680906) (lf 163830185680906)) (node (lf 106115557073053) (lf 138550948364346) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 13624369291) (lf 15101272265) (lf 13624369291) (lf 13624369291)) (node (lf 8117414157133615939724) (lf 15906709681) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1450033) (lf 3342661) (lf 1450033) (lf 1450033)) (lf 1630343)) (node (node (lf 12013756563) (lf 68725987057755) (lf 12013756563) (lf 12013756563)) (node (lf 35736342732825) (lf 206715166064696) (lf 35736342732825) (lf 35736342732825)) (node (lf 16443187381) (lf 3424633) (lf 16443187381) (lf 16443187381)) (lf 14698504331)) (node (node (lf 10671546503) (lf 139103322218701) (lf 10671546503) (lf 10671546503)) (node (lf 160532187676712) (lf 3277077) (lf 160532187676712) (lf 160532187676712)) (node (lf 103366643826858) (lf 1835104) (lf 103366643826858) (lf 103366643826858)) (lf 13960298638))) (node (node (node (lf 2617368583) (lf 16443449557) (lf 2617368583) (lf 2617368583)) (node (lf 102814874558603) (lf 15638003880) (lf 102814874558603) (lf 102814874558603)) (node (lf 1532075) (lf 3506491) (lf 1532075) (lf 1532075)) (node (lf 1441187618913386528) (lf 123159932829786) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 10671480971) (lf 123709622395033) (lf 10671480971) (lf 10671480971)) (node (lf 1288047087694561294) (lf 15839396016) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 1450153) (lf 3375457) (lf 1450153) (lf 1450153)) (lf 7047028745)) (node (node (lf 99516339658901) (lf 68725718605853) (lf 99516339658901) (lf 99516339658901)) (node (lf 88521357631641) (lf 1711436585662906428) (lf 88521357631641) (lf 88521357631641)) (node (lf 170428060811286) (lf 3219847) (lf 170428060811286) (lf 170428060811286)) (lf 7315529805)) (node (node (lf 7969714099905612644488) (lf 8265136760400524181660) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12081004712) (lf 3359007) (lf 12081004712) (lf 12081004712)) (node (lf 1548349) (lf 105563317338136) (lf 1548349) (lf 1548349)) (lf 15101206733))) (node (node (node (lf 13355835527) (lf 1630359) (lf 13355835527) (lf 13355835527)) (node (lf 102815008776331) (lf 1654954) (lf 102815008776331) (lf 102815008776331)) (node (lf 11879686315) (lf 3440961) (lf 11879686315) (lf 11879686315)) (lf 106115489988768)) (node (node (lf 1171591) (lf 1558296054712582170) (lf 1171591) (lf 1171591)) (node (lf 87971601760398) (lf 2007157) (lf 87971601760398) (lf 87971601760398)) (node (lf 417811) (lf 3514795) (lf 417811) (lf 417811)) (lf 13490512009)) (node (node (lf 1237015) (lf 105180088500219139439820828) (lf 1237015) (lf 1237015)) (node (lf 123705863954585) (lf 139104060407996) (lf 123705863954585) (lf 123705863954585)) (node (lf 466969) (lf 3441021) (lf 466969) (lf 466969)) (lf 14832771277)) (node (node (lf 1269787) (lf 1585320401323032608) (lf 1269787) (lf 1269787)) (node (lf 11275657350) (lf 3522847) (lf 11275657350) (lf 11275657350)) (node (lf 68723570860061) (lf 102265050841116) (lf 68723570860061) (lf 68723570860061)) (lf 1843409))) (node (node (node (lf 1812062219) (lf 6510288969) (lf 1812062219) (lf 1812062219)) (node (lf 1286173) (lf 1941709) (lf 1286173) (lf 1286173)) (node (lf 11812552870) (lf 3178821) (lf 11812552870) (lf 11812552870)) (lf 1745097)) (node (node (lf 10134659219) (lf 120960977551514) (lf 10134659219) (lf 10134659219)) (node (lf 53328528793629) (lf 16443408564) (lf 53328528793629) (lf 53328528793629)) (node (lf 12685058227) (lf 3285391) (lf 12685058227) (lf 12685058227)) (lf 15638143177)) (node (node (lf 87421443301511) (lf 139103053766869) (lf 87421443301511) (lf 87421443301511)) (node (lf 123708011454621) (lf 3449251) (lf 123708011454621) (lf 123708011454621)) (node (lf 1414163272303001642) (lf 1277980) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 14027415695)) (node (node (lf 32437673615371) (lf 123709823778976) (lf 32437673615371) (lf 32437673615371)) (node (lf 12416524425) (lf 3326251) (lf 12416524425) (lf 12416524425)) (node (lf 106115557187741) (lf 123155906297886) (lf 106115557187741) (lf 106115557187741)) (lf 14698569875)))) (node (node (node (node (lf 9799024774) (lf 14832804051) (lf 9799024774) (lf 9799024774)) (node (lf 120407194837147) (lf 1908841) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550774955) (lf 3359035) (lf 12550774955) (lf 12550774955)) (node (lf 139101174472861) (lf 119859653066816) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 112710479093899) (lf 15101272217) (lf 112710479093899) (lf 112710479093899)) (node (lf 1302559) (lf 15906513073) (lf 1302559) (lf 1302559)) (node (lf 167129056116776) (lf 3359067) (lf 167129056116776) (lf 167129056116776)) (lf 7047094345)) (node (node (lf 14161240211) (lf 53332555816989) (lf 14161240211) (lf 14161240211)) (node (lf 53328528777241) (lf 2072701) (lf 53328528777241) (lf 53328528777241)) (node (lf 12685058197) (lf 3449251) (lf 12685058197) (lf 12685058197)) (lf 1663115)) (node (node (lf 1253401) (lf 123709890863261) (lf 1253401) (lf 1253401)) (node (lf 1417385) (lf 3375385) (lf 1417385) (lf 1417385)) (node (lf 103366643826842) (lf 2064508) (lf 103366643826842) (lf 103366643826842)) (lf 13960265870))) (node (node (node (lf 13355786375) (lf 16443482325) (lf 13355786375) (lf 13355786375)) (node (lf 120407060603019) (lf 1933514) (lf 120407060603019) (lf 120407060603019)) (node (lf 1400971) (lf 3350935) (lf 1400971) (lf 1400971)) (node (lf 1441187618644951072) (lf 138553095848026) (lf 1441187618644951072) (lf 1441187618644951072))) (node (node (lf 1171595) (lf 1794139) (lf 1171595) (lf 1171595)) (node (lf 720663361889681550) (lf 15570960560) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1581233) (lf 3408225) (lf 1581233) (lf 1581233)) (lf 14027399367)) (node (node (lf 117108525703317) (lf 68725987057749) (lf 117108525703317) (lf 117108525703317)) (node (lf 106113677910173) (lf 1711436585126035516) (lf 106113677910173) (lf 106113677910173)) (node (lf 170428060712982) (lf 3375485) (lf 170428060712982) (lf 170428060712982)) (lf 7315628109)) (node (node (lf 7969822190145161576596) (lf 9298154428528259072156) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1368103) (lf 3408159) (lf 1368103) (lf 1368103)) (node (lf 35738222026797) (lf 119856968712216) (lf 35738222026797) (lf 35738222026797)) (lf 1712333))) (node (node (node (lf 11208417415) (lf 118761350283414) (lf 11208417415) (lf 11208417415)) (node (lf 120407194820747) (lf 1941613) (lf 120407194820747) (lf 120407194820747)) (node (lf 12684992683) (lf 3506497) (lf 12684992683) (lf 12684992683)) (lf 106115221553312)) (node (node (lf 1302671) (lf 121510733439131) (lf 1302671) (lf 1302671)) (node (lf 87421510402190) (lf 1024117) (lf 87421510402190) (lf 87421510402190)) (node (lf 12081062034) (lf 3539297) (lf 12081062034) (lf 12081062034)) (lf 14564335817)) (node (node (lf 2080579607) (lf 123709890978005) (lf 2080579607) (lf 2080579607)) (node (lf 123708011454623) (lf 3162371) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362543129) (lf 3539325) (lf 4362543129) (lf 4362543129)) (lf 14027432077)) (node (node (lf 32437673631771) (lf 1585320401054597152) (lf 32437673631771) (lf 32437673631771)) (node (lf 11879653543) (lf 3178789) (lf 11879653543) (lf 11879653543)) (node (lf 68723839311925) (lf 119857237147676) (lf 68723839311925) (lf 68723839311925)) (lf 15101206729))) (node (node (node (lf 5033517067) (lf 6510288921) (lf 5033517067) (lf 5033517067)) (node (lf 103914654638235) (lf 1941677) (lf 103914654638235) (lf 103914654638235)) (node (lf 11812552846) (lf 3227973) (lf 11812552846) (lf 11812552846)) (lf 1745101)) (node (node (lf 10403111059) (lf 120410617757850) (lf 10403111059) (lf 10403111059)) (node (lf 35736342749209) (lf 206715971502168) (lf 35736342749209) (lf 35736342749209)) (node (lf 16443154611) (lf 3359091) (lf 16443154611) (lf 16443154611)) (lf 1663051)) (node (node (lf 10671562903) (lf 139103053766861) (lf 10671562903) (lf 10671562903)) (node (lf 123708011454617) (lf 3514795) (lf 123708011454617) (lf 123708011454617)) (node (lf 1414163272303001626) (lf 1294366) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 14027382927)) (node (node (lf 50029859659787) (lf 123709555343520) (lf 50029859659787) (lf 50029859659787)) (node (lf 15637749897) (lf 3211569) (lf 15637749897) (lf 15637749897)) (node (lf 139100906021045) (lf 105565599039546) (lf 139100906021045) (lf 139100906021045)) (lf 119860996235410)))))
set_option maxRecDepth 65536 in
private def p2435288 : Prog := (q (q (q (q (q (q (q (q (w 0xbb21c9c1b70341 0x20405442ed86b2 0xc661708318872b 0xc541cbc3470689) (w 0xe6e04083828733 0xcc2114c2290341 0xd0a1a2c345068e 0xd64183434386b2)) (q (w 0xc021a3c32d060f 0x70c11d43438686 0xb8617082f4873b 0x3d217ac10d0245) (w 0xe7e08f812301ee 0x2aa02ec05d0169 0x30c1b243a18102 0xe8e0a9814a8187))) (q (q (w 0x6821d2c1b30519 0x2b21d3c1af03de 0xc421d4c0c100ae 0xa6c15443ab860e) (w 0xca41a0831e875b 0xa3a12ac2550332 0xd4c197431f8536 0x7d413f432986a2)) (q (w 0xd0602f80b4865f 0xcca1d7c0370165 0x4c40cb4333866a 0x7de0fb827e8763) (w 0xc4a16ec2dd0605 0x1a181c35106a6 0x1a047c08b011e 0xc9a046c089011a)))) (q (q (q (w 0xcb6196832786b2 0xe02184c3530611 0x1a046c08d011e 0xb6c192408f810a) (w 0x68216dc2fb0332 0x99413082fb83e2 0xbea192c27b04fe 0x7b413e42fb84b2)) (q (w 0x8b411581a104ca 0x9840d04325864a 0x88c114426184ca 0x8a60f681a08447) (w 0x25e0498097000d 0xb0a180c3590601 0xb7417843b38732 0xede0948194876b))) (q (q (w 0xd4212fc25f0341 0xb7c179435186a6 0xbce0a9838885bf 0x254016c02d0165) (w 0xee601b811e86a7 0x2da1ddc15b01d9 0x2da1dec0950056 0x4bc0c843bf806e)) (q (w 0xf0e04980068783 0xf160b9817106f5 0xa321d3c3a7055d 0xf1e15682ab0372) (w 0xf260db81bd055d 0xde41c8824d0719 0xcfe1ac833e86f3 0xd6602f80cd0161))))) (q (q (q (q (w 0xf2e16683030315 0xb5a08ac11501d9 0xae4161434b8696 0xf3610f82c28573) (w 0xb5e16c82d70001 0x3a409881890321 0x4f409b40e981ce 0xb660f981a08313)) (q (w 0x84c0fd81d903c6 0xb320fdc23f047a 0x5541e643cf856e 0xf46183834e879b) (w 0x7a21e9c0330169 0x7ec14743d58386 0xa6c14841fb8386 0x3bc081812287af))) (q (q (w 0xf6e086811e87b3 0x97a1eec29b05a1 0x16c10b425d84ba 0x68c12e425f8446) (w 0x47a11dc1e90476 0x47a08bc1170232 0x84c11d43df81ee 0x52415e421383d2)) (q (w 0x57a11dc2d505a2 0x83c16a43e18266 0x9fc12b82fa87c7 0x7d413c42fb84f6) (w 0x176019805c87cb 0x4060da81b30201 0x68212cc2590341 0x3ec14643e78416)))) (q (q (q (w 0x6821f4c2a9055a 0x6821f5c221044a 0x95c12c43ed840e 0x8a60f8822884b3) (w 0x7b60f881ed07d9 0x664000834b0639 0x9fc0ea827a8003 0xb6e16d80e4863b)) (q (w 0xd2e13e81b704f5 0x1a106c20d05a1 0x78a168c0210026 0xed405643ed8386) (w 0xecc0c543ef829a 0x8b411581a08767 0x49414382ae845b 0x4fc0a4816487e3))) (q (q (w 0xfce03b80a8827f 0x792091c3df0245 0x9ca012c0250042 0x6a119c233065a) (w 0xc0c16740fd81fa 0xc9606f83248607 0x560f2801503c5 0x6420f1c3230331)) (q (w 0xa1c155432382da 0x1060208006865b 0x3921efc3d10599 0xbe407242f785ee) (w 0x666190819881cb 0xbaa174c33505d1 0xd3407242eb8636 0x66619e819881cb)))))) (q (q (q (q (q (w 0xbf20f1c32b03c5 0x3e41d242f9861e 0x5c60b8818a85fb 0xa26144828b05b5) (w 0x4c407642498492 0xc3e04a800685b7 0x29401e814700a1 0x26a01ec0b10146)) (q (w 0x5441914051800a 0xa640f183388147 0x1a0a3c113014b 0x5611c8025002a) (w 0x49a012c0d50681 0x8f206ac0e505fe 0x52416a40e580ea 0x9a413581a0824f))) (q (q (w 0x78e1dd81968293 0xaa2106c20b0419 0xaaa11cc1b3035e 0x5a20dcc2ad0372) (w 0xeb20c4c16b0312 0x1a0dbc1b7037a 0x9f202dc06100b6 0x88413d42698452)) (q (w 0xa74147426b84d2 0x82c0ea839285ff 0xc8614e82a88637 0x632191c1730315) (w 0x5bc17b418d82e6 0xbde114832082df 0x392190c1d50341 0xa8c16940e58482)))) (q (q (q (w 0x83c104839c8657 0x7060e082fe8413 0xe7411e80470029 0xd1413940158386) (w 0x7460e883e685ff 0x6820f7c1ef05b1 0x6de14d81b7041a 0x8360cf82a10475)) (q (w 0xfba11dc2b70765 0x76415442a180ae 0x43c14942d98342 0xcd6086816a8527) (w 0x682181c3030319 0x5aa131c26704c6 0x5ae0b4813d827a 0x64a19cc03703cd))) (q (q (w 0x3d20c0c18102b2 0x1140b2419381f2 0x81c190404582d2 0x2c20b2c23f047a) (w 0x6bc0b2432180c6 0x52a0b2c1e903ca 0xadc16441af8266 0xd061e28360867b)) (q (w 0x74e14881d30529 0x47214fc29f0521 0x114168c11f05a2 0x81c0ff404582d2) (w 0xbfc16141ff846e 0x8de1f182bc840f 0x41e083811702d1 0x8dc15d42bd81da))))) (q (q (q (q (w 0x914123837a846f 0xb0e10f83688577 0x91e1c1824706e9 0xc8217fc29b0555) (w 0x24419043458106 0xddc129838e8643 0xc7413742bb8576 0x43414a431d84f6)) (q (w 0x66c0ce826e869b 0xda615d8378833b 0x4821bcc19d0695 0x3b2008c011002e) (w 0x9b2095c12d0256 0x5240ea826104ba 0x42414f41d5841e 0xa6c09383dc8213))) (q (q (w 0xb4c0ea82d4824f 0x83e0e181e483ab 0x66e0cd822d03ed 0x3e607d80f90241) (w 0x59c0b4810b0081 0x30e061835e8083 0x59e13e82210451 0x7fa0b4c3eb04fd)) (q (w 0x30c1b141f7808e 0x60606c81808187 0x3b200bc0170169 0xc02841ff81f2) (w 0x9b60e1816480a3 0x26214fc2a7051d 0x8dc1954099807e 0x99c1f542378546)))) (q (q (q (w 0xcae099814c85ab 0x1de040807706ed 0xdd2063c0c706b5 0x3041b2407980f2) (w 0x23e04780b28727 0xb5a059c28b01a9 0x6cc154407d80fa 0x20c05740d587d2)) (q (w 0x4c0c940af80b2 0xe84014811e8027 0x2bc02e808e8327 0xad41ee408f806e) (w 0xf240ec81a0815f 0x1ec03e41d9855a 0x1f614d82ac80f7 0x9e20ecc20b03b1))) (q (q (w 0x7d415742798432 0x5140a082d28517 0x51601a81208283 0x51a07fc0ff00e1) (w 0x51e16482cd039a 0x1b2064c0c906b9 0xd720e6c20b0422 0x78a05ec35f017a)) (q (w 0x3041ad41e385b6 0x31e063835c856b 0xdaa16dc21f06e5 0xad41af439d843e) (w 0x91e1238380856b 0xdde1f9839506ed 0xeda016c0850059 0x3ac11b4185830a))))))) (q (q (q (q (q (q (w 0xe04126837481d7 0x8b6116827e846f 0x8ae13d822b04d1 0x9d2126c24504e5) (w 0xa6c06a4269828e 0x6c40da807081ab 0x32e065835a836b 0xfaa064c0c906c5)) (q (w 0xf9411283e9053a 0xd0e1a1832a8743 0xf2a062c0c506b9 0xd6a0bdc17b056e) (w 0x2ec1ae40c5818a 0xdc41c9837c8177 0x32c1b242b5856a 0x56e0ad83b08197))) (q (q (w 0x6060c0818503c5 0xd8a0c2c29b0371 0x3141b141b98196 0xd6a0f1c227018b) (w 0x5b4022435d80ae 0x1160c7818b024a 0xf3a05dc0bb06bd 0x47a0afc15f07a2)) (q (w 0x1e2009c11d0026 0x203cc0a9072a 0x3b201cc2030072 0x42c08381238246) (w 0x44c0888160820f 0x80e132820c8227 0x4a03bc07706c1 0x1e41c0420d854a)))) (q (q (q (w 0xa6c0ea407986ee 0x8fe0e1823e83ab 0x66c132c2630455 0x14e10880528337) (w 0x112024c049026d 0x4fc1694045821a 0x36c0cd413782fe 0x4fe1f583e481b7)) (q (w 0x7420bfc1d904f9 0x66e0f281e70362 0xf1a0d8c15306fd 0xa52073c0e70546) (w 0xf720e8c1c7021e 0x7cc0f7825d0412 0x1f407d83ac83b3 0x796068834a81f7))) (q (q (w 0x43408f80f705e9 0x7be086829081ef 0x2d20f9c0d3032d 0x82601b83af007e) (w 0xbda05dc0bb06c5 0x7d41d0419f833e 0xac04a81068547 0x41e0aa8206812b)) (q (w 0x652152c0dd04f5 0xdd208bc129022e 0x904129823d011a 0x15c1b7408d845e) (w 0x6560a983228253 0xa7a117c1730605 0xc6c16c41db83b6 0x3241b2420b8416))))) (q (q (q (q (w 0x8f60e782548193 0xf5a0d1c1a304c1 0x7d40f3807d0236 0x50c03641a38346) (w 0x28c1f0407380e6 0xb7417783090656 0x67c1f540a385e2 0x67e05f835a8287)) (q (w 0x58212ac1a90071 0x36c1ad426187be 0xcba05fc363017e 0x7a20dec28d037a) (w 0x71c14941e9806a 0x10c01f823e838f 0x254085813c807f 0x33c02840418082))) (q (q (w 0x10e03280b5016e 0x10a04ac12f07b5 0x21c1ac40438066 0x42e0bf832e816f) (w 0x41414c82f90675 0x4f606f822a820b 0x7520bfc19b04fd 0x4bc0f9419b830a)) (q (w 0x48417e81e683ab 0x1f60cd807c83e7 0x66e0e181a503d1 0x1f20f4c1f3055d) (w 0x72408241f382da 0x8bc11a8111003e 0x7e0c68311064e 0x6a082c0df0459)))) (q (q (q (w 0x85c03881b5001e 0x6e05180a8801f 0x4340b580f70579 0x28e065836c80e3) (w 0x32207bc19f06bd 0x20e05c80b10106 0xce2088c03105e9 0x641ed81ef054e)) (q (w 0xefa018c0310222 0xc4187406380c6 0xc400340918122 0x5ea088c09100c6) (w 0xc4020417b82a6 0xc60488111077a 0xc015810f073d 0xc44180832a8057))) (q (q (w 0x2461a382748083 0xb2a087c0df06b9 0x44615b83cf047a 0x8840d081d70079) (w 0x21c12d81e504fa 0x2e40c0408781a2 0x3740b382a4833f 0x99c0f8816882cf)) (q (w 0x37606e816704c6 0x59e18983510595 0x39e075811901cd 0x54c16083990315) (w 0x1bc07e81cc81d7 0x4bc03e406f8422 0x4660a9818a81fb 0xd8a0d0c301035d)))))) (q (q (q (q (q (w 0x7b413f41b581ee 0x60206fc0df027a 0x95403540d981b2 0x7ca0c0c1cb00d2) (w 0x54c0c78119024a 0x52405780ea8393 0x1f40c2828702da 0xf1a03ec29b0556)) (q (w 0x84a057c2ff01f2 0xca416440f98386 0x3a0a4c245049a 0xed4054400f83f2) (w 0x89c0614185829a 0x10602081708397 0x2fe06180bf0175 0xbc0018023073d))) (q (q (w 0xe01781c502ca 0x53415c81350001 0x2412180388003 0x1a413982770352) (w 0xc14174833300d6 0xa840a68185003a 0x60200ec0570182 0x9cc13b800900fe)) (q (w 0xccc03580a90752 0x15c06082e905be 0x90c15882328013 0xb9416b819900fe) (w 0xec102804b05c6 0x1ac03481ad0016 0x2005c13b0182 0x1fc0068243034e)))) (q (q (q (w 0x2a41d4827304ee 0xb9c17582ed066e 0xf34162814f0016 0x740048349060a) (w 0x610f80c100ae 0x8240168017000d 0x19c05c80c7006e 0xdc09781208013)) (q (w 0x19c13880090372 0x260338271056a 0x2d4003812f0021 0x2e401680370412) (w 0x9c40cf82b48017 0xdc08b400b8016 0x31c0ad815901da 0x75405c800b017a))) (q (q (w 0x2e00580bd018e 0x17400380590105 0x30c05c802d001b 0x2c00480a30192) (w 0xa0c159400984e2 0xe8c1ec81628023 0xf841d58118802f 0x544077814a803b)) (q (w 0x5b40818191023a 0xc1418683e102c6 0x41c1b540238266 0x49c1c2402f873a) (w 0x8fa01cc241048a 0x57a01dc1fd0116 0xdcc0408133048a 0x5b40be818706d6))))) (q (q (q (q (w 0x88416a803c8097 0x82c09881bc807b 0xcbc135810b044a 0x17605c805983ea) (w 0x17602e800b06c9 0x19603280b907a5 0x30a033c05d0185 0x19402e80b904fe)) (q (w 0x19402e81b480d3 0x19402e81ca80d7 0x19402e81b500d2 0x30c13280ba80d3) (w 0x19402e80b9036a 0x8a203fc0690376 0x1840368069009e 0x1fc05c806b044e))) (q (q (w 0x13c029827a809f 0x184113807300da 0x1fc00280b900d6 0x1602e80650186) (w 0x19c12d80b90455 0x17405d805d036a 0x96c043827a809f 0x18602e80c480a7)) (q (w 0x2e4058805f00a6 0x6e2029c005012e 0x13c029805d016e 0x13c029805d0192) (w 0x14e02e80c8809f 0x1400380b90689 0x19404280b080cb 0x1740dc805f0172)))) (q (q (q (w 0x1741b1405380a6 0x1ae05c816880d3 0x89c04280270079 0x99c1a28281000e) (w 0x78a013c0050172 0x2e413f803d80ba 0x1b4013806a80db 0x2e40168064804f)) (q (w 0x11c0ef8216805b 0x9405880210136 0xb401e806100be 0x14c02780b9004e) (w 0x2ea012c0670043 0x1740da802781b6 0x3da010c0250042 0x1a4033805d004e))) (q (q (w 0xc841a98006804b 0x1405c8021004a 0x860b9823a800b 0x2fa012c39b0719) (w 0x5cc00e4027814e 0x6341cc82be805b 0xab41548125050e 0xfc415f403d856e)) (q (w 0xd5418c8397031a 0xf414b82cb06ae 0x5201ec2b702e6 0x8d2023c1d904ba) (w 0x13e1c08077048e 0x504026800f0461 0xdac076805b0072 0x27403e8001025a)))))))) (q (q (q (q (q (q (w 0x7241888327009e 0x4241c083830362 0xa6c0db81bf038e 0x618f81c30382) (w 0x58c18383110391 0x1ec0b7400f80ee 0x57409c80f101e6 0xc1c07683a302c6)) (q (w 0x1f4188812d0602 0x4099800f0392 0x42418f81030386 0xc1c00b400187ae) (w 0x394167400f8602 0xc4c183835102c2 0xcb416040178622 0xa5c13a8331072e))) (q (q (w 0x87410d82c9028e 0xb02026c245040e 0x1341aa83970166 0xccc134404d824a) (w 0x63c189831706a2 0x5e410d821d009a 0x6c41e5820702ee 0x1a026c2b7048a)) (q (w 0xee001803b0336 0xec046817b06e9 0x1341c081c30336 0xd9a01dc001070a) (w 0xa140d0404f8002 0x54c0ca80eb0622 0x13c0b98053856e 0x4940c9403b8076)))) (q (q (q (w 0xd5c081801f05c2 0x5cc15b83cf04c2 0xe44012802c803f 0x96000803b0706) (w 0x40c00b82f30645 0x70c1478295052e 0xe0c1c88173004a 0xf92000c0010076)) (q (w 0x410181b70346 0x961ae832a802f 0x62a00bc01706cd 0x4041d2402d82ce) (w 0x95c12c83a705fa 0x541f682950236 0xee0fa81c3041e 0xf940408241003d))) (q (q (w 0xf401d821906de 0x7e0a8815703ea 0x27408980810221 0xb040d580e1014a) (w 0x9ec1838351072e 0xc541208201039e 0xb410c83110626 0x7c01083230796)) (q (w 0x5cc15b8271014e 0x13e13c803c803f 0xd44166824103ea 0x5cc15b818d0626) (w 0x84407f828c80b7 0x1e4137819d00aa 0xb2c1ab82e10076 0xabc10c8297053a))))) (q (q (q (q (w 0xb1c01e82ad009e 0x4940a88173056e 0xd8400f805b03ea 0xf9201dc001002e) (w 0x841e582190482 0x5cc00f80db0076 0x5c00082b706c2 0x93c144400186c6)) (q (w 0x60138000802f 0xadc0aa83430799 0x1da00fc36f071e 0x241b2402181b2) (w 0x7ec0108128804f 0x1d40fd402180ea 0x7c0c380fc8077 0x204010807701b2))) (q (q (w 0x3a407a401f8076 0x7ec0cd80f9013e 0x65c1e080290242 0x12c0944021825e) (w 0xee02b836901b2 0x9d401d829b015d 0xf0401081e903d6 0xc2c16e81af02a2)) (q (w 0x48408180ef02c6 0xccc0558029023e 0x4cc00d802305be 0x2c1b2801f025e) (w 0x1ba005c36106ca 0x37c10b8379034a 0x4f411382fb063a 0xd74087832501b6)))) (q (q (q (w 0x1da00dc00b00aa 0xa2a00fc00b01ba 0x5412c81b3025e 0x5600581f507da) (w 0x6741f482970679 0xbbc1a881a3070a 0x4fc06e824100f2 0x70400d800b03ea)) (q (w 0x4141ae401b802a 0xf02010c00b03ea 0xf84012816d02a2 0xbbc178830905ba) (w 0x7d408280210152 0x5400d801f0016 0x2e1af80050382 0x56049803f0161))) (q (q (w 0xf4c019821507a9 0x560018015000e 0x6e104802b000d 0x11c14d823907d9) (w 0x54005401f83b2 0x54021801a802b 0xdc0ff40158016 0x3f4097818305fe)) (q (w 0x242010c00b01ce 0x40c0f4815d03d6 0x5d409783b9006e 0xb6c161813304a6) (w 0x5406780d3073a 0x94c15b802e804b 0xf0a017c38506ea 0xe00181fb0336)))))) (q (q (q (q (q (w 0x8c003807500c5 0xbc199812f0056 0x9ca011c0030086 0x9400180230576) (w 0x2c06980cf0042 0x441604003802a 0x4609982b7035e 0xeba001c00306c9)) (q (w 0x16200ac01b00a2 0x9c001401b81ae 0xd7a001c00b0036 0x512000c0030002) (w 0xc1b1400b8032 0x6e066808e8033 0xe7408a803904e5 0xccc03e801b025a))) (q (q (w 0x7c1c081c9062e 0x8603a83be8037 0x54071823500be 0xe0c1c0801b048e) (w 0xc44193801f0006 0x6fc1eb80190392 0x560008005063e 0x3c00dc0550041)) (q (w 0xc0400a81330656 0x140a981c90622 0x160008019006e 0x72007c0d50671) (w 0xdec1e280410036 0x141b3401582a6 0x25c0ed800a800b 0xe04136820f07aa)))) (q (q (q (w 0x6401b8003009a 0x42005c0050002 0xc54180833f072e 0x1400581950622) (w 0x161b2801902a6 0x2e400640098012 0x241c4802b0196 0xe0008003000a)) (q (w 0x400181f5001d 0x260bf827c800b 0x3441a08237079d 0x63c18983510012) (w 0xdc10781e9024a 0x2e0a9838503ea 0x260fa80370011 0x14c00a400d81a2))) (q (q (w 0x64005800d0682 0x160018001000a 0x400280b90011 0x70c1a640018006) (w 0x43400040038002 0x260448000800b 0x2005c3350001 0x7bc000400d826e)) (q (w 0x460228000801f 0x200ac1890001 0x5ac0004019812a 0x7601880008037) (w 0xa4000c0710001 0x7e05480ad00ea 0x3b409181dd01f5 0x1414d831f001a))))) (q (q (q (q (w 0x640ee82ae801b 0x94400b4019825e 0xd441cb82c90582 0xc4c18a817902ee) (w 0xadc0a98011005a 0x200bc38f070e 0x7e403a821703c2 0x860df8231046a)) (q (w 0x540f0804904bd 0x14000800b0036 0x69415381e68003 0x2ac00382d10052) (w 0xda400080750012 0x15c1b982230042 0xbb4193801f00aa 0xe2c0a980110622))) (q (q (w 0x82000c00503a6 0xb84193801f00aa 0xb2410c8357069e 0x415b82450292) (w 0xa5c1068019002e 0x340e88291052a 0xd7c00180050212 0xb0412582488003)) (q (w 0x5dc1a883970592 0xb4189831502f2 0x6417983890022 0xadc14a8297041a) (w 0x42400683910522 0xc0008005071a 0xa2a000c01d00ce 0x1400d812b0026)))) (q (w 0x6940f340078002 0x26410b4009806a 0xe7c0fb80a103c2 0x5a400481430546) (w 0x74c00781f5041a 0x1c0e88001052a 0xe8003000a 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2435288 : (runProg 5 (evenMask 217) (s2435288,get4 s2435288 0) p2435288).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  intro h8 h55 h59 h61 h72 h87 h95 h103 h107 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u111 := (R u127 (R u107 (R u103 Z2425 103) 107) 127)
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have u27 := (R (R (R Z3901 u8 8) u72 72) u91 91)
  have u51 := (R (R (R Z3912 u8 8) u72 72) u115 115)
  have u57 := (R (R (R Z3915 u8 8) u72 72) u121 121)
  have u60 := (R (R (R Z3916 u8 8) u72 72) u124 124)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have u56 := (R u63 (R u55 (R u51 Z2811 51) 55) 63)
  have u53 := (R u63 (R u55 (R u51 Z2817 51) 55) 63)
  have u117 := (R (R (R Z3913 u8 8) u53 53) u72 72)
  have u120 := (R (R (R Z3914 u8 8) u56 56) u72 72)
  have good : Claims4 f s2435288 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u34 Z2128 34),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z634,(R Z2487 u128 128),Z634,Z634⟩,⟨Z1021,Z3572,Z1021,Z1021⟩,⟨Z1538,Z4055,Z1538,Z1538⟩⟩,⟨⟨(R u65 Z231 65),(R u107 Z2250 107),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z701,(R u120 Z2793 120),Z701,Z701⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z3637,(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨⟨(R u65 Z446 65),Z2329,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z784,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z784,Z784⟩,⟨(R u82 Z1325 82),Z3854,(R u82 Z1325 82),(R u82 Z1325 82)⟩,(R u117 (R u103 Z1881 103) 117)⟩,⟨⟨(R u107 Z547 107),Z2367,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z824 u72 72),Z3339,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z3902 u8 8) u72 72),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,(R u103 Z1997 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u98 Z2151 98),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z650,(R u60 (R u51 Z2655 51) 60),Z650,Z650⟩,⟨(R u117 (R u87 Z1053 87) 117),Z3591,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1551,Z4070,Z1551,Z1551⟩⟩,⟨⟨Z300,(R u107 Z2258 107),Z300,Z300⟩,⟨(R (R Z747 u31 31) u47 47),(R (R u120 (R Z2906 u119 119) 120) u128 128),(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨(R u87 Z1210 87),Z3745,(R u87 Z1210 87),(R u87 Z1210 87)⟩,(R u34 Z1812 34)⟩,⟨⟨(R u65 Z452 65),Z2335,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z793,(R (R Z3198 u61 61) u64 64),Z793,Z793⟩,⟨(R u82 Z1332 82),Z3863,(R u82 Z1332 82),(R u82 Z1332 82)⟩,(R u34 Z1911 34)⟩,⟨⟨Z588,Z2374,Z588,Z588⟩,⟨(R u82 Z907 82),Z3437,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3918,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R (R (R u103 Z2010 103) u111 111) u119 119)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z2161 98),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z656,(R (R (R u117 (R Z2748 u113 113) 117) u119 119) u125 125),Z656,Z656⟩,⟨(R u18 Z1083 18),Z3614,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R Z1654 u95 95) u128 128),Z4140,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z2297 u47 47) u61 61),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z773 u95 95) u111 111),(R u57 Z2922 57),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u120 Z1226 120),Z3760,(R u120 Z1226 120),(R u120 Z1226 120)⟩,(R u98 Z1827 98)⟩,⟨⟨(R Z509 u66 66),Z2343,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z807,(R (R Z3224 u125 125) u128 128),Z807,Z807⟩,⟨Z1394,Z3874,Z1394,Z1394⟩,(R u98 Z1936 98)⟩,⟨⟨Z615,Z2435,Z615,Z615⟩,⟨(R u51 (R u27 Z926 27) 51),Z3463,(R u51 (R u27 Z926 27) 51),(R u51 (R u27 Z926 27) 51)⟩,⟨Z1503,Z3931,Z1503,Z1503⟩,(R u103 Z2042 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2223,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z666,(R (R (R Z2776 u50 50) u53 53) u56 56),Z666,Z666⟩,⟨(R u82 Z1113 82),Z3619,(R u82 Z1113 82),(R u82 Z1113 82)⟩,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨⟨(R u1 Z411 1),Z2320,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z777,(R u60 (R u57 Z2968 57) 60),Z777,Z777⟩,⟨Z1288,Z3816,Z1288,Z1288⟩,(R u98 Z1837 98)⟩,⟨⟨Z539,Z2357,Z539,Z539⟩,⟨Z815,Z3318,Z815,Z815⟩,⟨Z1432,Z3881,Z1432,Z1432⟩,(R u98 Z1948 98)⟩,⟨⟨Z622,(R (R Z2482 u111 111) u128 128),Z622,Z622⟩,⟨(R u82 Z1000 82),Z3489,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1515,Z3952,Z1515,Z1515⟩,Z2064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 Z2135 34),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z645,(R u51 Z2598 51),Z645,Z645⟩,⟨Z1023,Z3575,Z1023,Z1023⟩,⟨Z1539,Z4056,Z1539,Z1539⟩⟩,⟨⟨(R u65 Z237 65),(R u107 Z2253 107),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z719,(R u120 Z2794 120),Z719,Z719⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z3639,(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,(R u107 (R u103 Z1777 103) 107)⟩,⟨⟨(R u65 Z447 65),Z2331,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z787,(R (R u60 (R Z3094 u59 59) 60) u64 64),Z787,Z787⟩,⟨(R u82 Z1328 82),Z3858,(R u82 Z1328 82),(R u82 Z1328 82)⟩,(R u117 (R u103 Z1892 103) 117)⟩,⟨⟨(R u107 Z551 107),Z2368,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z829 u72 72),Z3412,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z3903 u8 8) u72 72),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,(R (R (R u103 Z2005 103) u111 111) u119 119)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u98 Z2154 98),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z651,(R u60 (R u51 Z2656 51) 60),Z651,Z651⟩,⟨(R u87 Z1063 87),Z3593,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R (R Z1629 u31 31) u64 64),Z4078,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩⟩,⟨⟨(R u87 Z340 87),Z2262,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R u120 (R Z2907 u119 119) 120) u128 128),(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,⟨(R u120 (R u87 Z1212 87) 120),Z3756,(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,(R u34 Z1813 34)⟩,⟨⟨(R Z484 u2 2),Z2337,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨Z796,(R (R Z3199 u61 61) u64 64),Z796,Z796⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z3866,(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R u27 Z1363 27) u31 31) u59 59)⟩,(R u34 Z1916 34)⟩,⟨⟨Z590,Z2375,Z590,Z590⟩,⟨(R u82 Z910 82),Z3439,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3924,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2011⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u123 (R u107 Z2210 107) 123),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z657,(R (R (R u117 Z2750 117) u119 119) u125 125),Z657,Z657⟩,⟨(R u18 Z1094 18),Z3615,(R u18 Z1094 18),(R u18 Z1094 18)⟩,(R (R Z1655 u95 95) u128 128)⟩,⟨⟨(R u103 Z344 103),(R (R Z2299 u47 47) u61 61),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R (R u57 Z2934 57) u59 59) u61 61),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3762,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R u98 Z1828 98)⟩,⟨⟨(R Z510 u66 66),Z2345,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z809,(R (R Z3225 u125 125) u128 128),Z809,Z809⟩,⟨(R u60 (R u27 Z1401 27) 60),Z3875,(R u60 (R u27 Z1401 27) 60),(R u60 (R u27 Z1401 27) 60)⟩,(R u98 Z1937 98)⟩,⟨⟨Z616,(R (R Z2458 u47 47) u64 64),Z616,Z616⟩,⟨(R u51 (R u27 Z937 27) 51),Z3465,(R u51 (R u27 Z937 27) 51),(R u51 (R u27 Z937 27) 51)⟩,⟨Z1504,Z3939,Z1504,Z1504⟩,(R u120 (R u103 Z2043 103) 120)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R u60 Z2235 60),(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨Z669,(R u120 (R u117 Z2781 117) 120),Z669,Z669⟩,⟨(R u87 Z1158 87),Z3620,(R u87 Z1158 87),(R u87 Z1158 87)⟩,(R u98 Z1735 98)⟩,⟨⟨(R u1 Z414 1),(R (R Z2323 u111 111) u125 125),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z780,(R (R (R Z3013 u114 114) u121 121) u124 124),Z780,Z780⟩,⟨(R u18 Z1297 18),Z3817,(R u18 Z1297 18),(R u18 Z1297 18)⟩,(R u98 Z1838 98)⟩,⟨⟨(R u107 Z542 107),Z2359,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z816,Z3328,Z816,Z816⟩,⟨Z1437,(R (R Z3895 u8 8) u72 72),Z1437,Z1437⟩,(R u103 Z1985 103)⟩,⟨⟨Z630,(R (R Z2484 u111 111) u128 128),Z630,Z630⟩,⟨(R u82 Z1009 82),Z3496,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1516,Z3960,Z1516,Z1516⟩,(R u107 Z2091 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 Z2137 34),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z646,(R u55 (R u51 Z2601 51) 55),Z646,Z646⟩,⟨(R (R (R Z1046 u17 17) u23 23) u53 53),Z3578,(R (R (R Z1046 u17 17) u23 23) u53 53),(R (R (R Z1046 u17 17) u23 23) u53 53)⟩,⟨Z1540,Z4064,Z1540,Z1540⟩⟩,⟨⟨(R u65 Z238 65),(R u107 Z2254 107),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z721,(R u120 Z2898 120),Z721,Z721⟩,⟨Z1182,Z3641,Z1182,Z1182⟩,(R u107 (R u103 Z1790 103) 107)⟩,⟨⟨(R u65 Z449 65),Z2332,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z789,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z789,Z789⟩,⟨(R u82 Z1329 82),Z3860,(R u82 Z1329 82),(R u82 Z1329 82)⟩,(R u103 Z1893 103)⟩,⟨⟨(R u107 Z556 107),Z2369,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3417,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z3909 u8 8) u72 72),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R (R (R u103 Z2008 103) u111 111) u119 119)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u98 Z2157 98),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z652,(R (R (R Z2697 u114 114) u115 115) u124 124),Z652,Z652⟩,⟨(R u117 (R u87 Z1064 87) 117),Z3595,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R (R Z1630 u31 31) u64 64),Z4124,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩⟩,⟨⟨(R u103 Z341 103),Z2267,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R Z749 u31 31) u47 47),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,⟨(R u120 (R u87 Z1215 87) 120),Z3758,(R u120 (R u87 Z1215 87) 120),(R u120 (R u87 Z1215 87) 120)⟩,(R u34 Z1815 34)⟩,⟨⟨Z497,Z2339,Z497,Z497⟩,⟨Z804,(R (R Z3200 u61 61) u64 64),Z804,Z804⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),Z3868,(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R (R u27 Z1364 27) u31 31) u59 59)⟩,(R u34 Z1917 34)⟩,⟨⟨Z613,Z2377,Z613,Z613⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z3460,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1500,Z3925,Z1500,Z1500⟩,(R u103 Z2039 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u123 (R u107 Z2216 107) 123),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z658,(R (R (R u117 (R Z2752 u113 113) 117) u119 119) u125 125),Z658,Z658⟩,⟨(R u82 Z1103 82),Z3616,(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R (R Z1656 u95 95) u128 128)⟩,⟨⟨(R u103 (R u87 Z345 87) 103),(R (R Z2300 u47 47) u61 61),(R u103 (R u87 Z345 87) 103),(R u103 (R u87 Z345 87) 103)⟩,⟨(R (R Z775 u95 95) u111 111),Z2965,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z3763,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,(R u98 Z1829 98)⟩,⟨⟨Z512,Z2351,Z512,Z512⟩,⟨Z810,(R (R Z3227 u125 125) u128 128),Z810,Z810⟩,⟨(R u60 (R u27 Z1404 27) 60),Z3876,(R u60 (R u27 Z1404 27) 60),(R u60 (R u27 Z1404 27) 60)⟩,(R u98 Z1942 98)⟩,⟨⟨Z618,(R (R Z2459 u47 47) u64 64),Z618,Z618⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),Z3467,(R (R (R Z967 u81 81) u91 91) u115 115),(R (R (R Z967 u81 81) u91 91) u115 115)⟩,⟨Z1510,Z3945,Z1510,Z1510⟩,(R u120 (R u103 Z2045 103) 120)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u60 Z2240 60),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z671,(R u120 (R u117 Z2782 117) 120),Z671,Z671⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z3632,(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,(R u98 Z1736 98)⟩,⟨⟨(R u65 Z434 65),(R (R Z2326 u111 111) u125 125),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z781,(R (R (R Z3015 u114 114) u121 121) u124 124),Z781,Z781⟩,⟨(R u82 Z1319 82),Z3823,(R u82 Z1319 82),(R u82 Z1319 82)⟩,(R u98 Z1839 98)⟩,⟨⟨Z543,Z2361,Z543,Z543⟩,⟨Z819,Z3333,Z819,Z819⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z3896 u8 8) u72 72),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,(R u103 Z1988 103)⟩,⟨⟨Z632,(R (R Z2485 u111 111) u128 128),Z632,Z632⟩,⟨(R u82 Z1010 82),Z3525,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1529,Z3972,Z1529,Z1529⟩,(R u107 Z2103 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z2148 98),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z648,Z2647,Z648,Z648⟩,⟨(R u87 Z1051 87),Z3589,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1542,Z4069,Z1542,Z1542⟩⟩,⟨⟨Z282,(R u107 Z2256 107),Z282,Z282⟩,⟨Z724,(R u120 Z2901 120),Z724,Z724⟩,⟨(R (R (R Z1205 u8 8) u23 23) u56 56),Z3733,(R (R (R Z1205 u8 8) u23 23) u56 56),(R (R (R Z1205 u8 8) u23 23) u56 56)⟩,(R u34 Z1811 34)⟩,⟨⟨(R u65 Z450 65),Z2333,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z790,Z3177,Z790,Z790⟩,⟨(R u82 Z1331 82),Z3861,(R u82 Z1331 82),(R u82 Z1331 82)⟩,(R u117 (R u103 Z1894 103) 117)⟩,⟨⟨Z565,Z2370,Z565,Z565⟩,⟨(R u82 Z906 82),Z3432,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3917 u8 8) u72 72),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R (R (R u103 Z2009 103) u111 111) u119 119)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z2160 98),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z653,(R (R (R u117 (R Z2747 u113 113) 117) u119 119) u125 125),Z653,Z653⟩,⟨(R u117 (R u87 Z1065 87) 117),Z3613,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R (R Z1631 u31 31) u64 64),Z4132,(R (R Z1631 u31 31) u64 64),(R (R Z1631 u31 31) u64 64)⟩⟩,⟨⟨(R u103 (R u87 Z342 87) 103),Z2276,(R u103 (R u87 Z342 87) 103),(R u103 (R u87 Z342 87) 103)⟩,⟨(R Z771 u95 95),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R Z771 u95 95),(R Z771 u95 95)⟩,⟨(R u120 (R u87 Z1217 87) 120),Z3759,(R u120 (R u87 Z1217 87) 120),(R u120 (R u87 Z1217 87) 120)⟩,(R u98 Z1826 98)⟩,⟨⟨Z498,Z2341,Z498,Z498⟩,⟨Z806,(R (R Z3201 u61 61) u64 64),Z806,Z806⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),Z3873,(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R (R u27 Z1366 27) u31 31) u59 59)⟩,(R u34 Z1922 34)⟩,⟨⟨Z614,Z2380,Z614,Z614⟩,⟨Z917,Z3462,Z917,Z917⟩,⟨Z1502,Z3930,Z1502,Z1502⟩,(R u120 (R u103 Z2040 103) 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u107 Z2218 107) u111 111),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z659,Z2753,Z659,Z659⟩,⟨(R u82 Z1107 82),Z3618,(R u82 Z1107 82),(R u82 Z1107 82)⟩,(R (R Z1657 u95 95) u128 128)⟩,⟨⟨(R u103 (R u87 Z346 87) 103),Z2309,(R u103 (R u87 Z346 87) 103),(R u103 (R u87 Z346 87) 103)⟩,⟨(R (R Z776 u95 95) u111 111),(R u60 (R u57 Z2966 57) 60),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R (R (R Z1285 u81 81) u91 91) u121 121),Z3764,(R (R (R Z1285 u81 81) u91 91) u121 121),(R (R (R Z1285 u81 81) u91 91) u121 121)⟩,(R u98 Z1836 98)⟩,⟨⟨(R u27 Z518 27),Z2356,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z813,Z3317,Z813,Z813⟩,⟨(R u60 Z1413 60),Z3879,(R u60 Z1413 60),(R u60 Z1413 60)⟩,(R u98 Z1944 98)⟩,⟨⟨Z621,(R (R Z2460 u47 47) u64 64),Z621,Z621⟩,⟨(R u82 Z997 82),Z3488,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1513,Z3951,Z1513,Z1513⟩,(R u120 Z2054 120)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u60 Z2242 60),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z700,(R u120 (R u117 Z2783 117) 120),Z700,Z700⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z3635,(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,(R u98 Z1739 98)⟩,⟨⟨(R u65 Z443 65),(R (R Z2328 u111 111) u125 125),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z783,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z783,Z783⟩,⟨(R u82 Z1323 82),Z3833,(R u82 Z1323 82),(R u82 Z1323 82)⟩,Z1852⟩,⟨⟨(R u107 Z545 107),Z2363,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z822,Z3337,Z822,Z822⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z3897 u8 8) u72 72),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R u103 Z1991 103)⟩,⟨⟨Z633,(R (R Z2486 u111 111) u128 128),Z633,Z633⟩,⟨(R u82 Z1012 82),Z3546,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1533,Z4050,Z1533,Z1533⟩,(R (R Z2115 u97 97) u121 121)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2435288 ok2435288)
