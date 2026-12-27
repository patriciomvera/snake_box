import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1305387 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10603487262) (lf 155655) (lf 155655)) (lf 129205167022219) (lf 63227757764691) (lf 8389566517)) (node (node (lf 43432789794827) (lf 126456320278586) (lf 43432789794827) (lf 43432789794827)) (lf 1466535) (lf 51133398278171) (lf 3244301)) (node (node (lf 48930482233367) (lf 16913309820) (lf 48930482233367) (lf 48930482233367)) (lf 1876169) (lf 1695903) (lf 3408215)) (node (lf 18144022470673) (lf 7315497035) (lf 13355992207901063725098) (lf 3441021))) (node (node (node (lf 2617434119) (lf 138549069316126) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 8929188018558074372242) (lf 8255332459)) (node (node (lf 96217938911367) (lf 15704342595) (lf 96217938911367) (lf 96217938911367)) (lf 102816351084699) (lf 14698569883) (lf 3195173)) (node (lf 50031738707979) (lf 127008023060679) (lf 1859683) (lf 3440993)) (node (lf 15100813457) (lf 43435743043599) (lf 110016824881924623227781164) (lf 13087408144))) (node (node (node (lf 1138699) (lf 1335397) (lf 1138699) (lf 1138699)) (lf 96218744414351) (lf 16443416725) (lf 139104664527069)) (node (node (lf 1204243) (lf 138552290541646) (lf 1204243) (lf 1204243)) (lf 103916399599773) (lf 53332555702301) (lf 3162419)) (node (lf 8043618172539944263826) (lf 7047159881) (lf 1941733) (lf 3457387)) (node (lf 1368103) (lf 62127843434573) (lf 13577380161132188991568) (lf 12482723864))) (node (node (node (lf 13624500363) (lf 123156980039726) (lf 13624500363) (lf 13624500363)) (lf 11879686289) (lf 5973401625) (lf 8657969249)) (node (node (lf 46731190542357) (lf 133055537627226) (lf 46731190542357) (lf 46731190542357)) (lf 1597507) (lf 139103053652125) (lf 3211591)) (node (lf 34636696870935) (lf 58829040082955) (lf 1908841) (lf 3506547)) (node (lf 58826892337163) (lf 132506252353743) (lf 13651140117479000129586) (lf 10940022812)))) (node (node (node (node (lf 1335431) (lf 10603749406) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 50033618214931) (lf 134706416615636)) (node (node (lf 87420906365067) (lf 138550948364346) (lf 87420906365067) (lf 87420906365067)) (lf 11946737814) (lf 67626072694811) (lf 3424537)) (node (node (lf 10330573015638421454856) (lf 138553901154406) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1026937276964864194) (lf 53332555735073) (lf 3539287)) (node (lf 53328528793617) (lf 100344827939109294114947084) (lf 130307900137643) (lf 3383707))) (node (node (node (lf 11208302727) (lf 12483584058) (lf 11208302727) (lf 11208302727)) (lf 8707709976289488486540) (lf 7852433491) (lf 8255266875)) (node (node (lf 1187857) (lf 16241279043) (lf 1187857) (lf 1187857)) (lf 103366643761306) (lf 53332555817045) (lf 3211559)) (node (lf 102814874558611) (lf 127008023044231) (lf 106994141370980030466244642) (lf 3539297)) (node (lf 352291) (lf 1504246261309030414) (lf 139104127639725) (lf 123154966773776))) (node (node (node (lf 2885902347) (lf 15704342563) (lf 2885902347) (lf 2885902347)) (lf 96768768655502) (lf 1540279456911474758) (lf 139104597409980)) (node (node (lf 5570256915) (lf 15369683030) (lf 5570256915) (lf 5570256915)) (lf 16980091053) (lf 123709890978005) (lf 3506491)) (node (lf 85837127537679366701088780) (lf 15638012103) (lf 57731273252903) (lf 3244397)) (node (lf 15503581351) (lf 44535523123217) (lf 13577380161131920359472) (lf 14362001432))) (node (node (node (lf 9887797121270329483274) (lf 128654538260526) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1080961229026328720) (lf 6510288921) (lf 3227907)) (node (node (lf 17044108140563) (lf 126458870415456) (lf 17044108140563) (lf 17044108140563)) (lf 811075) (lf 9298167940976811278492) (lf 3457357)) (node (lf 10551816850933027127318) (lf 58829979607051) (lf 7047274537) (lf 3408249)) (node (lf 58827831861259) (lf 132505178579089) (lf 134706483716275) (lf 13087506460)))) (node (node (node (node (lf 1597579) (lf 119857371365406) (lf 1597579) (lf 1597579)) (lf 4094042157) (lf 102158438020455122562727954) (lf 206716776906856)) (node (node (lf 96216999387271) (lf 14630469699) (lf 96216999387271) (lf 96216999387271)) (lf 32439015923739) (lf 12765696388745191309338) (lf 3522845)) (node (node (lf 50029859676187) (lf 133057014022256) (lf 50029859676187) (lf 50029859676187)) (lf 56630687899719) (lf 12987084341976316379168) (lf 3473755)) (node (lf 53328528744465) (lf 14832771277) (lf 129207784521898) (lf 3506559))) (node (node (node (lf 11208417415) (lf 13825064995) (lf 11208417415) (lf 11208417415)) (lf 26941189316623) (lf 7852499029) (lf 68727732084829)) (node (node (lf 97316511015053) (lf 119860592590926) (lf 97316511015053) (lf 97316511015053)) (lf 68723570860077) (lf 68725718605909) (lf 3244331)) (node (lf 120409073885339) (lf 8486466157489704943750) (lf 8929278099347788546210) (lf 3359079)) (node (lf 1400995) (lf 114912858267791) (lf 139104127393965) (lf 131951059927056))) (node (node (node (lf 10403029131) (lf 16241680498) (lf 10403029131) (lf 10403029131)) (lf 62125695688721) (lf 14430134471) (lf 1056831)) (node (node (lf 10403111059) (lf 133055269191766) (lf 10403111059) (lf 10403111059)) (lf 4228341807) (lf 139103053766861) (lf 3547567)) (node (lf 8117414157133615939732) (lf 15638143177) (lf 1612345848116068390) (lf 3408241)) (node (lf 3288670247) (lf 62128917192781) (lf 132506990543024) (lf 1875992))) (node (node (node (lf 95118293082253) (lf 12482797626) (lf 95118293082253) (lf 95118293082253)) (lf 11289920812058490978322) (lf 1008925627905638600) (lf 3350935)) (node (node (lf 47830433718279) (lf 138553498501216) (lf 47830433718279) (lf 47830433718279)) (lf 1859779) (lf 1843415) (lf 3457359)) (node (lf 10805829787) (lf 129206375243915) (lf 132506789404873) (lf 3506553)) (node (lf 96218878664843) (lf 8855446076609906966728) (lf 134156727894194) (lf 123155772080156)))) (node (node (node (node (lf 1105927) (lf 126454441230366) (lf 1105927) (lf 1105927)) (lf 11611234445) (lf 133605361377491) (lf 8389615731)) (node (node (lf 113811198713999) (lf 1876035) (lf 113811198713999) (lf 113811198713999)) (lf 94905178124558541550600218) (lf 14832853147) (lf 3473695)) (node (lf 32437673615371) (lf 56630687883271) (lf 15101304993) (lf 3342685)) (node (lf 15100813471) (lf 15906480269) (lf 68727060930637) (lf 86871082516496))) (node (node (node (lf 22541666230281) (lf 14631067738) (lf 22541666230281) (lf 22541666230281)) (lf 11142112670088899641358) (lf 14295916693) (lf 114852675792889672658419804)) (node (node (lf 7674566190327676371080) (lf 126457662455886) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11658617006051033448476) (lf 68725718605853) (lf 3457327)) (node (lf 120409073901723) (lf 7047028807) (lf 893029) (lf 3539303)) (node (lf 10773348927599370633250) (lf 13893165199) (lf 1974385) (lf 10603446296))) (node (node (node (lf 11476787339) (lf 13087653934) (lf 11476787339) (lf 11476787339)) (lf 97318524526737) (lf 53332287348809) (lf 8658067569)) (node (node (lf 14161240211) (lf 15369715802) (lf 14161240211) (lf 14161240211)) (lf 1548449) (lf 139103322218701) (lf 3260741)) (node (lf 1302559) (lf 1663051) (lf 127558852821190) (lf 3506545)) (node (lf 7046766601) (lf 62128917192721) (lf 67627817787475) (lf 16241279000))) (node (node (node (lf 25840603766799) (lf 119859250413626) (lf 25840603766799) (lf 25840603766799)) (lf 133603213598867) (lf 123159866671304) (lf 3547567)) (node (node (lf 14429642899) (lf 16107044965) (lf 14429642899) (lf 14429642899)) (lf 1679555) (lf 1794255) (lf 3162451)) (node (lf 10671546511) (lf 8634004080183119200394) (lf 1925227) (lf 3309947)) (node (lf 129204227498123) (lf 8855446076609906933904) (lf 2007157) (lf 128653330300956))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10940039198) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 6862972516324592599178) (lf 63228026200147) (lf 112434676543674628493180980)) (node (node (lf 25840603750407) (lf 128655343566906) (lf 25840603750407) (lf 25840603750407)) (lf 1466519) (lf 67626206978123) (lf 3326221)) (node (node (lf 48929945346057) (lf 128658296356966) (lf 48929945346057) (lf 48929945346057)) (lf 1745101) (lf 1008926177661403294) (lf 3424599)) (node (lf 53328528793629) (lf 6241787981) (lf 13355992207350703931434) (lf 3473789))) (node (node (node (lf 4764917767) (lf 11677319203) (lf 4764917767) (lf 4764917767)) (lf 12684992653) (lf 1744981) (lf 8255332443)) (node (node (lf 113811198697607) (lf 15705071722) (lf 113811198697607) (lf 113811198697607)) (lf 846779546229620890) (lf 14698504347) (lf 3260709)) (node (lf 85232590957988797898440714) (lf 127007083520135) (lf 63229100089443) (lf 3473761)) (node (lf 1008894837821505680) (lf 1504246261309063238) (lf 139104396091627) (lf 113259361976336))) (node (node (node (lf 1812062219) (lf 1876131) (lf 1812062219) (lf 1812062219)) (lf 792729753094504590) (lf 1761367) (lf 139104664395965)) (node (node (lf 1812127763) (lf 119861129461846) (lf 1812127763) (lf 1812127763)) (lf 139100906021037) (lf 68725987057693) (lf 3309875)) (node (lf 8043618172539944263818) (lf 99135754527527676485877768) (lf 2007269) (lf 3506539)) (node (lf 10846892702916925472774) (lf 44535523155985) (lf 13577380161132188991536) (lf 548888))) (node (node (node (lf 7453250302387237781643) (lf 11677769774) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 16174686381) (lf 6510288981) (lf 3162371)) (node (node (lf 10182981059645553156114) (lf 138553095848026) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 581699) (lf 9298167940976811344076) (lf 3342663)) (node (lf 34636696870927) (lf 58829979639883) (lf 7584161895) (lf 3309941)) (node (lf 32438747488267) (lf 132505178595473) (lf 13651140117478999998514) (lf 95667980976156)))) (node (node (node (node (lf 1597575) (lf 13087522846) (lf 1597575) (lf 1597575)) (lf 3288703019) (lf 63227757748243) (lf 138554908639444)) (node (node (lf 96216999387275) (lf 13825065027) (lf 96216999387275) (lf 96216999387275)) (lf 1531963) (lf 12765696388745191374922) (lf 3522841)) (node (node (lf 1269787) (lf 131957099724906) (lf 1269787) (lf 1269787)) (lf 1630279) (lf 12987084341976316444752) (lf 3359067)) (node (lf 18143888220177) (lf 14027432139) (lf 129758144512202) (lf 3408255))) (node (node (node (lf 10134610055) (lf 1597475) (lf 10134610055) (lf 10134610055)) (lf 1433647) (lf 5704933397) (lf 8255135803)) (node (node (lf 26940249612303) (lf 16241942642) (lf 26940249612303) (lf 26940249612303)) (lf 102816283967642) (lf 53332555817037) (lf 3260711)) (node (lf 120407060603027) (lf 7896134315035445444742) (lf 133606435250403) (lf 3162467)) (node (lf 417827) (lf 1504245711217672206) (lf 130307900154029) (lf 15369109520))) (node (node (node (lf 5033385995) (lf 15704809578) (lf 5033385995) (lf 5033385995)) (lf 96218677297294) (lf 1540279456911474710) (lf 139104597278908)) (node (node (lf 5570453523) (lf 126458199326806) (lf 5570453523) (lf 5570453523)) (lf 16980091037) (lf 139103322218715) (lf 3522875)) (node (lf 121506840682651) (lf 13490512009) (lf 56631493189671) (lf 3309933)) (node (lf 127005338427527) (lf 62128917192783) (lf 132507057660081) (lf 14630469656))) (node (node (node (lf 9887797121271134814221) (lf 131953073193006) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1466419) (lf 5973286937) (lf 3260675)) (node (node (lf 47830433718291) (lf 128657893703776) (lf 47830433718291) (lf 47830433718291)) (lf 1630403) (lf 9298154428528259072156) (lf 3359055)) (node (lf 10551816850933027127310) (lf 99740291233316286277107722) (lf 7584161865) (lf 3424633)) (node (lf 90067113590792198824411146) (lf 132506252353737) (lf 134706483585203) (lf 113260167282716)))) (node (node (node (node (lf 1335443) (lf 123155906297886) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 133605092925651) (lf 206716776906840)) (node (node (lf 113809185431687) (lf 14631329882) (lf 113809185431687) (lf 113809185431687)) (lf 94902964506261946789871642) (lf 12765696388194831515674) (lf 3359007)) (node (node (lf 50031738724379) (lf 138554572243056) (lf 50031738724379) (lf 50031738724379)) (lf 56630687948871) (lf 12987084341976047943712) (lf 3490139)) (node (lf 10805829789) (lf 15906513101) (lf 1941613) (lf 3539327))) (node (node (node (lf 13355901063) (lf 13825761358) (lf 13355901063) (lf 13355901063)) (lf 34637904994319) (lf 14564368595) (lf 68727329366109)) (node (node (lf 114909770817679) (lf 123159127523406) (lf 114909770817679) (lf 114909770817679)) (lf 68723570860061) (lf 51133398294557) (lf 3309867)) (node (lf 102815008776339) (lf 1646665) (lf 1876069) (lf 3424615)) (node (lf 1466531) (lf 14027448463) (lf 8855504637150434525356) (lf 133050571571216))) (node (node (node (lf 11476770955) (lf 16912769148) (lf 11476770955) (lf 11476770955)) (lf 62125695672337) (lf 972895731106496662) (lf 1007679)) (node (node (lf 12013723795) (lf 138552827412566) (lf 12013723795) (lf 12013723795)) (lf 4228341791) (lf 139103053766813) (lf 3178821)) (node (lf 8117414157133615939724) (lf 14564270217) (lf 1612345298024710182) (lf 3441009)) (node (lf 2751782921) (lf 53331750395921) (lf 132506722107568) (lf 15435874328))) (node (node (node (lf 918828891648401546) (lf 13087752250) (lf 918828891648401546) (lf 918828891648401546)) (lf 12550824083) (lf 123159866687700) (lf 3449251)) (node (node (lf 47830836371475) (lf 15436914790) (lf 47830836371475) (lf 47830836371475)) (lf 696393) (lf 1843407) (lf 3490127)) (node (lf 10805829783) (lf 129206509461643) (lf 131957033582820) (lf 3539321)) (node (lf 129204361732267) (lf 8265082710607389065360) (lf 134156727763122) (lf 10469810204)))) (node (node (node (node (lf 1006706695) (lf 128653464518686) (lf 1006706695) (lf 1006706695)) (lf 15906218155) (lf 133605092909203) (lf 8389615723)) (node (node (lf 96217938911371) (lf 1597541) (lf 96217938911371) (lf 96217938911371)) (lf 94905178124557991190806554) (lf 121510733439179) (lf 3490079)) (node (lf 50029859659787) (lf 98531217785703672605851654) (lf 15101272225) (lf 3318163)) (node (lf 10805813393) (lf 1695823) (lf 68727060930605) (lf 10939924496))) (node (node (node (lf 40133852274697) (lf 15033172003) (lf 40133852274697) (lf 40133852274697)) (lf 11142112669538808283150) (lf 14832836821) (lf 114852675792889672658419772)) (node (node (lf 7674638247921714299016) (lf 128656685744206) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685107373) (lf 68725987057749) (lf 3522863)) (node (lf 120409073868947) (lf 4899528713) (lf 958565) (lf 3211625)) (node (lf 1417379) (lf 936862535504150670) (lf 62129722695729) (lf 286744))) (node (node (node (lf 13624270987) (lf 113261375242286) (lf 13624270987) (lf 13624270987)) (lf 132503030849709) (lf 6510288983) (lf 8658067553)) (node (node (lf 14161436819) (lf 126458467762266) (lf 14161436819) (lf 14161436819)) (lf 12685025441) (lf 123709890863261) (lf 3293509)) (node (lf 34636831121435) (lf 50033081294923) (lf 127558852821158) (lf 3359091)) (node (lf 1400875) (lf 101553901350691461164236816) (lf 64329148555347) (lf 16912449560))) (node (node (node (lf 43432789811215) (lf 123157785346106) (lf 43432789811215) (lf 43432789811215)) (lf 1089973376418857106) (lf 1794139) (lf 3383707)) (node (node (lf 10671546503) (lf 16108003440) (lf 10671546503) (lf 10671546503)) (lf 1745091) (lf 1794207) (lf 3277139)) (node (lf 720663361889681550) (lf 1679437) (lf 59930564976683) (lf 3375485)) (node (lf 102816082649227) (lf 8855446076609772716176) (lf 8389566579) (lf 131951865233436))))) (node (node (node (node (node (lf 1138823) (lf 95668115193886) (lf 1138823) (lf 1138823)) (lf 8633859947400709554314) (lf 63227623530515) (lf 139104664576213)) (node (node (lf 43432789794823) (lf 131953878499386) (lf 43432789794823) (lf 43432789794823)) (lf 1368215) (lf 51133398212635) (lf 3522833)) (node (node (lf 84628054144109948558278664) (lf 131956831289446) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1876173) (lf 1843297) (lf 3473751)) (node (lf 18144022437905) (lf 7315529805) (lf 130307900334283) (lf 3506557))) (node (node (node (lf 4765048839) (lf 11678277678) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 5973385299) (lf 8255332411)) (node (node (lf 7600770206283894702214) (lf 16107044931) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 103366643826858) (lf 990912328639266970) (lf 3309861)) (node (lf 87421711769739) (lf 127008023109831) (lf 106993846205060452603936802) (lf 3490145)) (node (lf 1335331) (lf 12322785372643846045710) (lf 132507057873069) (lf 117657408552976))) (node (node (node (lf 2885804043) (lf 15435874339) (lf 2885804043) (lf 2885804043)) (lf 96768768688294) (lf 48934106587159) (lf 139104127525053)) (node (node (lf 3422740499) (lf 123159664394326) (lf 3422740499) (lf 3422740499)) (lf 139100906021021) (lf 105181121517887267174711324) (lf 3359035)) (node (lf 1286173) (lf 14027399367) (lf 1892455) (lf 3539307)) (node (lf 10847144904496058220550) (lf 53331750412361) (lf 13577312604388730732592) (lf 1597464))) (node (node (node (lf 15944059559947) (lf 15369355310) (lf 15944059559947) (lf 15944059559947)) (lf 132503030833297) (lf 5973385241) (lf 3187075)) (node (node (lf 14228299922) (lf 15033213024) (lf 14228299922) (lf 14228299922)) (lf 614467) (lf 8265136760400524181660) (lf 3424585)) (node (lf 34636696838159) (lf 50033081278475) (lf 62129454243881) (lf 3252619)) (node (lf 58827831894059) (lf 132506252353741) (lf 13651140116928103333938) (lf 102265050841116)))) (node (node (node (node (lf 1204363) (lf 113260301500446) (lf 1204363) (lf 1204363)) (lf 4094009387) (lf 63228026183699) (lf 7852597337)) (node (node (lf 113809185431691) (lf 13826023502) (lf 113809185431691) (lf 113809185431691)) (lf 33539064487979) (lf 12765561280206010400794) (lf 3244315)) (node (node (lf 17044376608787) (lf 133056611369066) (lf 17044376608787) (lf 17044376608787)) (lf 47834058006599) (lf 12986944727638820388896) (lf 3391835)) (node (lf 53328528777241) (lf 14832738507) (lf 129758144512170) (lf 3441023))) (node (node (node (lf 11208351879) (lf 1335363) (lf 11208351879) (lf 11208351879)) (lf 34637904994347) (lf 6241853525) (lf 114248065300118170422165562)) (node (node (lf 44531361882121) (lf 16913031292) (lf 44531361882121) (lf 44531361882121)) (lf 1548349) (lf 68725987057755) (lf 3309863)) (node (lf 102814874558603) (lf 8486430125394151096454) (lf 8634112179769926238370) (lf 3309923)) (node (lf 811043) (lf 14027448523) (lf 139104396091597) (lf 126453501706256))) (node (node (node (lf 80396297311661228071944203) (lf 16107044899) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 1450033) (lf 1540279456911376406) (lf 139104060407996)) (node (node (lf 10134659219) (lf 128657222615126) (lf 10134659219) (lf 10134659219)) (lf 139100905906333) (lf 139103053766869) (lf 3277117)) (node (lf 121508719763613) (lf 14564335817) (lf 1612345848116297798) (lf 3285391)) (node (lf 15503515783) (lf 53331750412305) (lf 132506990739664) (lf 15033171992))) (node (node (node (lf 86321394720907) (lf 133052584837166) (lf 86321394720907) (lf 86321394720907)) (lf 63225878437907) (lf 123709622509781) (lf 3293443)) (node (node (lf 17044108140551) (lf 131956428636256) (lf 17044108140551) (lf 17044108140551)) (lf 1663171) (lf 9298167940976408625308) (lf 3408207)) (node (lf 10551816850933027094542) (lf 129206509478091) (lf 7584161833) (lf 3449251)) (node (lf 90068884478223274941366282) (lf 123709085524113) (lf 133605898215603) (lf 117658213859356)))) (node (node (node (node (lf 1597587) (lf 10604027934) (lf 1597587) (lf 1597587)) (lf 11879686315) (lf 133605361361107) (lf 206716776808536)) (node (node (lf 96217938927759) (lf 15033172035) (lf 96217938927759) (lf 96217938927759)) (lf 94905178124558541550665770) (lf 14832853203) (lf 3408159)) (node (node (lf 32437673615379) (lf 138554706460786) (lf 32437673615379) (lf 32437673615379)) (lf 47834057990151) (lf 15101305049) (lf 3539291)) (node (lf 123705863954589) (lf 15906611405) (lf 68727060930667) (lf 9663873040))) (node (node (node (lf 13356032135) (lf 14362632278) (lf 13356032135) (lf 13356032135)) (lf 11142112670088899674150) (lf 14832804051) (lf 68727329366077)) (node (node (lf 114910844559501) (lf 13825253454) (lf 114910844559501) (lf 114910844559501)) (lf 68723570810909) (lf 68725718605901) (lf 3326251)) (node (lf 102815008776331) (lf 5436416071) (lf 827491) (lf 3457383)) (node (lf 1859747) (lf 13893198023) (lf 9298226494919463764140) (lf 138548129792016))) (node (node (node (lf 13624254603) (lf 102266258800686) (lf 13624254603) (lf 13624254603)) (lf 11215841098488869093392) (lf 1777753) (lf 210015311839294)) (node (node (lf 14161207443) (lf 123159932829786) (lf 14161207443) (lf 14161207443)) (lf 4228243487) (lf 139103322218709) (lf 3195205)) (node (lf 8117414155484147122316) (lf 15638012041) (lf 128108608643239) (lf 3457393)) (node (lf 7046766631) (lf 62128917192777) (lf 1085497268139327664) (lf 15704342552))) (node (node (node (lf 1171471) (lf 113262180548666) (lf 1171471) (lf 1171471)) (lf 16308986035) (lf 119311374647496) (lf 3482023)) (node (node (lf 47830836371463) (lf 15704342629) (lf 47830836371463) (lf 47830836371463)) (lf 696397) (lf 1843359) (lf 3539279)) (node (lf 10805829775) (lf 129207314768011) (lf 128108541542600) (lf 3187075)) (node (lf 102815948431499) (lf 8855378520966094717072) (lf 1099011914909499570) (lf 15369207836)))) (node (node (node (node (lf 1543626759) (lf 131951999451166) (lf 1543626759) (lf 1543626759)) (lf 12685025453) (lf 133605361344659) (lf 8389615707)) (node (node (lf 113810124955787) (lf 1876163) (lf 113810124955787) (lf 113810124955787)) (lf 103916399648939) (lf 121510733439131) (lf 3522847)) (node (lf 50031738740763) (lf 98531217821732469624815622) (lf 15101206689) (lf 3375457)) (node (lf 123705863938193) (lf 44535523139655) (lf 110016382146554406048989228) (lf 95667175669776))) (node (node (node (lf 9664798854) (lf 15033720928) (lf 9664798854) (lf 9664798854)) (lf 97318524510351) (lf 16443449557) (lf 114852675792889672658288700)) (node (node (lf 7674638256168252850316) (lf 131955220676686) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685107357) (lf 53332555767837) (lf 3211569)) (node (lf 120409073868939) (lf 5973352521) (lf 1876195) (lf 3359083)) (node (lf 1876141) (lf 1712209) (lf 62129722499121) (lf 1335320))) (node (node (node (lf 11476885643) (lf 117659421818926) (lf 11476885643) (lf 11476885643)) (lf 11879702673) (lf 53332287348761) (lf 1056881)) (node (node (lf 7748434236364146507923) (lf 128657491050586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450145) (lf 139103322218653) (lf 3342661)) (node (lf 18144022421519) (lf 58829174317131) (lf 127558852591782) (lf 3391859)) (node (lf 32438747504683) (lf 132505178595533) (lf 64329148424243) (lf 86871887822876))) (node (node (node (lf 43433863553039) (lf 12483076154) (lf 43433863553039) (lf 43433863553039)) (lf 4094074931) (lf 51133398278219) (lf 3457291)) (node (node (lf 14429642887) (lf 16241279077) (lf 14429642887) (lf 14429642887)) (lf 1679561) (lf 1761487) (lf 3342675)) (node (lf 1318945) (lf 5436448843) (lf 13355992207901063921738) (lf 3391869)) (node (lf 129205167055019) (lf 1728595) (lf 7852679221) (lf 133051376877596))))) (node (node (node (node (node (lf 1204359) (lf 102265185058846) (lf 1204359) (lf 1204359)) (lf 8633913990596238000266) (lf 63228026216531) (lf 138554908754148)) (node (node (lf 43433863667727) (lf 133053390143546) (lf 43433863667727) (lf 43433863667727)) (lf 12013854871) (lf 67626206978075) (lf 3293461)) (node (node (lf 10330573015638421454868) (lf 133056342933606) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1876181) (lf 53332555800657) (lf 3490135)) (node (lf 53328528793625) (lf 7315628109) (lf 130307900334251) (lf 3359103))) (node (node (node (lf 9597689991) (lf 12482723875) (lf 9597689991) (lf 9597689991)) (lf 15906218125) (lf 6241820755) (lf 8255266907)) (node (node (lf 7600842271574514024582) (lf 16107724912) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 103366643826842) (lf 1810525) (lf 3326245)) (node (lf 102815008792731) (lf 127007486173319) (lf 106994141352965631956762658) (lf 3514795)) (node (lf 319523) (lf 1504246261309063182) (lf 139104127639757) (lf 119856431841296))) (node (node (node (lf 5033287691) (lf 15436374118) (lf 5033287691) (lf 5033287691)) (lf 96768768688270) (lf 47834326425623) (lf 139104597410012)) (node (node (lf 5570224147) (lf 14362124374) (lf 5570224147) (lf 5570224147)) (lf 12684992669) (lf 105181121531399715324264476) (lf 3391803)) (node (lf 33537319477275) (lf 14564270279) (lf 57731273482311) (lf 3178861)) (node (lf 11745419399) (lf 62127843434569) (lf 13577380161132188794928) (lf 13825064984))) (node (node (node (lf 42333143965709) (lf 126455514972206) (lf 42333143965709) (lf 42333143965709)) (lf 16174686353) (lf 6510288969) (lf 3195139)) (node (node (lf 1237015) (lf 15369764960) (lf 1237015) (lf 1237015)) (lf 680003) (lf 9298167940976811344028) (lf 3342667)) (node (lf 10551681742394114621454) (lf 58829174300683) (lf 7047274569) (lf 3375481)) (node (lf 58827026554891) (lf 123709085556881) (lf 134706483716307) (lf 10469531676)))) (node (node (node (node (lf 1335435) (lf 117658348077086) (lf 1335435) (lf 1335435)) (lf 7315234859) (lf 102158438002440724053245970) (lf 1693423836420964440)) (node (node (lf 87420906365063) (lf 14362894422) (lf 87420906365063) (lf 87420906365063)) (lf 33539064422427) (lf 12765696388745191374874) (lf 3391773)) (node (node (lf 32437673631771) (lf 138554169589866) (lf 32437673631771) (lf 32437673631771)) (lf 56630151028807) (lf 12987084341976316444704) (lf 3440987)) (node (lf 53328528777233) (lf 15906480331) (lf 129758144315562) (lf 3473791))) (node (node (node (lf 13355835527) (lf 1597603) (lf 13355835527) (lf 13355835527)) (lf 34637904994343) (lf 7852466261) (lf 2072701)) (node (node (lf 82209907429036952849072136) (lf 117661569302606) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 68723570860085) (lf 53332555816989) (lf 3162411)) (node (lf 120407060603019) (lf 8486466154191170060422) (lf 8929260084949279064226) (lf 3342691)) (node (lf 1368227) (lf 114912858300559) (lf 139104396091565) (lf 128652524994576))) (node (node (node (lf 9597722763) (lf 16107462768) (lf 9597722763) (lf 9597722763)) (lf 62125695688745) (lf 1540278906820018198) (lf 1056891)) (node (node (lf 14161191059) (lf 131955757547606) (lf 14161191059) (lf 14161191059)) (lf 1135011022429847708) (lf 121510733455517) (lf 3350935)) (node (lf 8117288054694580748428) (lf 15638077641) (lf 1612345848116297766) (lf 3375473)) (node (lf 1035923583015338118) (lf 62127843434513) (lf 132506990739632) (lf 827416))) (node (node (node (lf 95118293049483) (lf 138550143057966) (lf 95118293049483) (lf 95118293049483)) (lf 11289668610479358230546) (lf 123709622509769) (lf 3326211)) (node (node (lf 47830836387863) (lf 133055940280416) (lf 47830836387863) (lf 47830836387863)) (lf 1728707) (lf 1843419) (lf 3440975)) (node (lf 10551816850382935736334) (lf 129207314784459) (lf 108807456308923179341512744) (lf 3473785)) (node (lf 102816082665643) (lf 132506252353681) (lf 134156727894226) (lf 119857237147676)))) (node (node (node (node (lf 873787397950750854) (lf 15369224222) (lf 873787397950750854) (lf 873787397950750854)) (lf 12684992683) (lf 133604958691475) (lf 1693423836420964440)) (node (node (lf 113810124972175) (lf 15033983072) (lf 113810124972175) (lf 113810124972175)) (lf 94905178124558541550665754) (lf 14832853195) (lf 3440927)) (node (lf 50029859659795) (lf 56630151012359) (lf 15101305041) (lf 3244381)) (node (lf 10805829777) (lf 14832738445) (lf 62129722712141) (lf 85771570872336))) (node (node (node (lf 13745036271623) (lf 14630469667) (lf 13745036271623) (lf 13745036271623)) (lf 11142112670088899674126) (lf 16443416787) (lf 68726792364093)) (node (node (lf 6493974569610265067656) (lf 15369617486) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 68723570745373) (lf 51133398229021) (lf 3359023)) (node (lf 120407194820747) (lf 5973286983) (lf 860261) (lf 3506535)) (node (lf 434217) (lf 13893197967) (lf 9298240007367613317292) (lf 10469212184))) (node (node (node (lf 10403045515) (lf 11677491246) (lf 10403045515) (lf 10403045515)) (lf 11879702701) (lf 5973401685) (lf 1056893)) (node (node (lf 12013756563) (lf 14630559834) (lf 12013756563) (lf 12013756563)) (lf 1548465) (lf 123709890928797) (lf 3227973)) (node (lf 8117414157133615890572) (lf 8560262142083443769480) (lf 127008828350631) (lf 3482023)) (node (lf 7046832169) (lf 53331750363153) (lf 1990771) (lf 16107044888))) (node (node (node (lf 43431850270727) (lf 117660227125306) (lf 43431850270727) (lf 43431850270727)) (lf 16308920467) (lf 123159866687688) (lf 3514795)) (node (node (lf 10671546515) (lf 15705350250) (lf 10671546515) (lf 10671546515)) (lf 11953940565911115726914) (lf 1794263) (lf 3244369)) (node (lf 10671579287) (lf 8043708269824413548682) (lf 131957033566408) (lf 3219847)) (node (lf 129205167038635) (lf 8855446076609906966672) (lf 133605831098546) (lf 126454307012636)))) (node (node (node (node (lf 4764852231) (lf 133051511095326) (lf 4764852231) (lf 4764852231)) (lf 11879686285) (lf 8043744303020015894674) (lf 8389615675)) (node (node (lf 113811198697611) (lf 15436636262) (lf 113811198697611) (lf 113811198697611)) (lf 103916399583387) (lf 14698569931) (lf 3178789)) (node (lf 50031738707987) (lf 127007486189767) (lf 1013430876934635680) (lf 3408225)) (node (lf 15100813469) (lf 44535523139599) (lf 110016824868412175078228012) (lf 102264245534736))) (node (node (node (lf 13422895238) (lf 1876003) (lf 13422895238) (lf 13422895238)) (lf 97318524477583) (lf 16443482325) (lf 114852675792889672121417788)) (node (node (lf 7674638256168252833928) (lf 133054732320846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16980091067) (lf 68725987057741) (lf 3326257)) (node (lf 8043492070650799079562) (lf 7047094345) (lf 1908965) (lf 3391851)) (node (lf 15302230178) (lf 53331750412365) (lf 62129454063665) (lf 11677319192))) (node (node (node (lf 13624369291) (lf 119858445107246) (lf 13624369291) (lf 13624369291)) (lf 16174686383) (lf 5973401673) (lf 1056865)) (node (node (lf 15944596496403) (lf 131956025983066) (lf 15944596496403) (lf 15944596496403)) (lf 12617908384) (lf 139103053717661) (lf 3162439)) (node (lf 17044242358287) (lf 58829979623499) (lf 127008761233574) (lf 3424627)) (node (lf 58827026571307) (lf 132505178595529) (lf 13651140117479000129618) (lf 10469269532))) (node (node (node (lf 25840603750411) (lf 15369453626) (lf 25840603750411) (lf 25840603750411)) (lf 7852171315) (lf 67626206978131) (lf 3490059)) (node (node (lf 963857191810515078) (lf 16242221170) (lf 963857191810515078) (lf 963857191810515078)) (lf 1745097) (lf 1761439) (lf 3359063)) (node (lf 18144022470681) (lf 6241755211) (lf 13355992207901063921706) (lf 3416479)) (node (lf 129204361715851) (lf 50033618231379) (lf 8389566549) (lf 138548935098396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x245e3d4825110c1 0xe8a48cc5390b3d 0xd34184491b8796 0x247e03c8236923b) (w 0x1a4a490c7890e61 0x158c47449238f12 0x249e23487d2924b 0x24a647684690fad)) (q (w 0xa9a493c92711d1 0x1db43b5492b8216 0x24be3b68752925b 0x14ac2ac49318ed6) (w 0x1ade3c486b69267 0x1c8249ac56310cd 0x144c49bc76b0eda 0x183a49dc6131273))) (q (q (w 0x248c38e493d8ac6 0x19ec3c38654927f 0x250e3c487669283 0x2516339876b0c25) (w 0x1e1a4a3c7890e39 0x252e38e89498f12 0x253e289894d8caa 0x15344a8c9210ecd)) (q (w 0x1b124a9c563127a 0x19d439a46c58f12 0x25264a4876692ab 0x1d9c30849578caa) (w 0x256e3c4874e92b3 0x19542e4895d8f0e 0x258633c869c92bf 0x167c36b87650e91)))) (q (q (q (w 0x179c2c5496385ee 0x1ade35b874e92cb 0xa924b3c10b0551 0x12bc3fd496984ea) (w 0x1e4432a496b91be 0x1a6c315867712db 0x195433c879292df 0x1d5c34c49718d3a)) (q (w 0xc2c22449738d72 0x25de0e0828892eb 0x25e61ec81910a25 0x25ee313862910f1) (w 0x8da4bec11d02d5 0x2014403897f83ca 0x6cc13c80169303 0x1b063ba86c09307))) (q (q (w 0x9c60dc82710d3e 0x195c30082af0c75 0x93c2b685c2930b 0x261e4ad8730849f) (w 0x2626123805b0b1d 0x24aa4c5c97302d5 0x86c324492b855a 0x168c2e6498d842e)) (q (w 0x26461658152931f 0x1c7a4c9c1c90ab5 0x5a4cac77d0efe 0x1dea4cbc88f106a) (w 0x1c9c39249998cf6 0x26763ab86f09337 0x14424cfc7270de5 0x4bc00b49a1927e))))) (q (q (q (q (w 0x4b400b412f8256 0x1e2438549a38252 0x22224d3c71d134b 0x1b224d4c8790c3a) (w 0x1dfc36349ab8cee 0x1c4a4d6c6950d8f 0x20e400b49ab9356 0x26943bd48399126)) (q (w 0x214c4568016935f 0x20f444b8016915b 0x21cc41480169363 0xbdc33886dc9053) (w 0x1e3432a49b38d4e 0x136426a8308936b 0x26e611082de936f 0x9124ddc2c90c9a))) (q (q (w 0x19d435c49bd8392 0x50c00681408d73 0x50e42180168283 0x9ac14b48438612) (w 0x14d429c857c937f 0x15042a186469383 0x27163b687029387 0x272622689c78d2e)) (q (w 0x1d9c4e5c7890dfd 0x273e3ab878e939b 0x1bba35dc6790d75 0x27461d4844d138a) (w 0xb244e9c25705bd 0x1346268830893ab 0x1df24ebc9cb0e39 0x19dc34d49d98efe)))) (q (q (q (w 0x19dc392851093b7 0x277612b81be8cef 0x18f24efc9c902cd 0x20d40df49e18c32) (w 0x1b4c17b48359192 0x15042a1864893c7 0x240442981be93cb 0x279e16482de90a7)) (q (w 0x19c60dc86710d4d 0x17c2353c0570495 0x17415249e98a86 0x26c42d49eb854e) (w 0x4cc41c409d813a 0x163a4f6c139026a 0x266437549ef83fa 0x27c6295858c9333))) (q (q (w 0x27ce12f81c90491 0x1c744fac7890dd5 0x1c324fcc3a913ef 0x27f638089fb8efe) (w 0x195c41049ff891e 0x280e4ce86989403 0x197c4094a058752 0x6fc4ee89e6940f)) (q (w 0x20f447388f110c2 0x15444aa8704907b 0x98c16f49dd889a 0x5b2504c2c913cf) (w 0x18ac46e4a0b9392 0x21724bdc97b1106 0x2152506c8051416 0x201a507c80505a6)))))) (q (q (q (q (q (w 0x283e50782d505a2 0x274640789d11019 0x92a508c1c90ab9 0x9d44034a138392) (w 0x186430f881f142b 0xbc42af4a179042 0x86c1224a1985d6 0x286e1f0825b0ba2)) (q (w 0x22ba50ec5630aa1 0x1c0c378844d0752 0x1a5c34c86730cea 0xaa24e8c9d102da) (w 0x5a353c1fb0d4e 0x5a50fc82510b2 0x206a419c88d1066 0x23aa510c81f0a46))) (q (q (w 0x150c2f74a238a46 0x7ec1234a258a7a 0x73e0d781ce944f 0x17442e7834f0ae9) (w 0x1a6c39387909453 0x28b64b8816c9457 0x28be32e865f11d9 0x28c61a683510ba5)) (q (w 0x14c233ac6750ea9 0x28ce008805f0b1e 0x235251ac45b10b9 0x28de3f888f10972) (w 0x28e610b82250b1d 0x28ee2a083930b6d 0x185251ec7890e79 0x79414c4a3f9262)))) (q (q (q (w 0x1adc2e14a418566 0x1d7e3b6875e9487 0x18523adc7890eb5 0x19cc3c04a458ece) (w 0x16d2339c76b0c7a 0x27643b44a478a82 0x292e3ba86629493 0x79c0dc80030d3e)) (q (w 0x1dfc3ae41df83be 0x29363ad87668ebb 0x17ec4104a4f8bc2 0x1994331800294a3) (w 0x3ec07b80168cc7 0x25164a287808ccb 0x19ee33d873d0afd 0x178a39ec9d90ea1))) (q (q (w 0xf7c18447518bf6 0x19e633c86ca87bf 0x14be0da853d0a5d 0x1632362c6c50ef5) (w 0xfca365c1db0b26 0x294e2e785d1069e 0x295602c805b0b21 0x185252bc9370c29)) (q (w 0x256c3754a598ac6 0x296e2fc864692b7 0x191a52eca3f0b91 0x13342684a5f8b46) (w 0x129c2fc864a89a3 0x298e3ab874094c3 0x299610b821d048d 0x1cfa533c1e50b01))))) (q (q (q (q (w 0x17e4324473f8efe 0x192a535c59314d3 0x1adc11b4a6d857e 0x29be2c985cc8d6f) (w 0x1be2538c43f0c99 0x29ce36986f98eea 0x230253ac5f90c25 0x158430a4a778bf6)) (q (w 0x29ee12685c694f3 0x1d3a53ec5950c7d 0x16542e34a7f9396 0x2a0e3b687329503) (w 0x1baa521ca430471 0x15d42e649439286 0x2a1e21a8308950b 0x1842544c4610c25))) (q (q (w 0x298c2c04a8b8bf2 0x28ec11289b8951b 0x73e0e782889373 0x1ef63e287bd002d) (w 0x1b4a3e2c7530b91 0x28ee17b80031496 0x38406f803b006e 0xde0c581070212)) (q (w 0x13aa01dc6430c15 0xc2206fc2bf057a 0x14842f84a4b87d6 0x2a4613a8288951f) (w 0xaa2549c2750555 0x26cc0dc4a958576 0x2a5e21e86469367 0x13a2296c53d0a59)))) (q (q (q (w 0x144a273c4e70606 0x18ac42f44e987b2 0x4de09a813710aa 0x6fa3acc7270eb1) (w 0x2a6613a82ab03ee 0x217a54dc43f0bdd 0x2a7e3158a9d89de 0x143a550c2011525)) (q (w 0x21ba551c64f08ba 0xe5c05d4aa58c96 0x271c22543978722 0x3f400b4aa782d2) (w 0x24fc2874aa981f2 0x5a2556c1691557 0x9d42fb4aaf81de 0x2ace3bf86949563))) (q (q (w 0x252632a89490c25 0x25342874ab58bf6 0x2ae64fd878a956f 0x42255dc6550916) (w 0xd9451d40398072 0x14ac2f74abd86b6 0x2abc4d68298957f 0x17ac30449ad821e)) (q (w 0x16d61ca85b49583 0xa462c182910bc9 0x17bc2b085f90c1d 0x27dc2854ac38ab2) (w 0x15f2562c3cb074e 0x144a563c61b0b2a 0x5a2564c44d13ae 0x1c32565c11d05a6))))))) (q (q (q (q (q (q (w 0xffc51d4ab39566 0x113422480f3159b 0x2b362048acc959f 0x154c2a685650385) (w 0x19540b0848e8acb 0x1cd43ab878f0e22 0x10b438d86ad0aca 0x2b3c0018abd0cda)) (q (w 0xd9418980f5159a 0x15842e9442d86b6 0x292e1f28a4a8acb 0x189c1b181110921) (w 0x173411085b4959f 0x1d5c38845b58ba6 0x122c3a0c74115a3 0x24fc2894ad38b06))) (q (q (w 0xf3456ac16b127f 0x43c0b44ad780f6 0x24e430a4ad985a6 0x158c56dc4691273) (w 0x3bc22e89c895bb 0x6043db4adf955e 0x9c01f4ae18f2a 0x1242571c0bf017a)) (q (w 0x143a572c61d095a 0x5aa573c48f134e 0x2152515c6551456 0x1d643924ae984ea) (w 0x2bb613a85f095d7 0x1874436841910bd 0x16a43054aef8c32 0x156c14085f695e3)))) (q (q (q (w 0xcac17f8349083e 0x16942bb4af38a56 0x2b442494af5837e 0x1704315811d0eaa) (w 0x218454c83cb10aa 0x107c27f84f1100a 0x2164432882507fa 0x2bc40df4ad190be)) (q (w 0x21ac32e8ad10bde 0x158457a82ff0ae2 0x14ac43288250ab2 0x2a6442a4ad18b26) (w 0x1e243858ae5023a 0x12b430e86390ef6 0x17e4302886f0cbe 0x20142f788610612))) (q (q (w 0x13fc22884f10642 0x216c42f8ad115e6 0xdd41b8805f0b26 0x16442c6835906e6) (w 0x14ac42c8865104a 0x27dc1d14ad1801a 0xa9c42a4af18a26 0x2e42e583f095e7)) (q (w 0x168c43740b7816e 0x2bde256886e87e3 0x195c1f8c3f110d5 0x1d41dd4af98cba) (w 0x14045648a0d077a 0x13cc43084fd10ba 0x158c3ac85c0941b 0xf8c289886b0e4a))))) (q (q (q (q (w 0x219c04683bb077a 0x5b23acc4f310c2 0x1d457dc44b138e 0xef41e983bb159a) (w 0x2bf649f816887a7 0x158c57fc3cb0b81 0x187443785a310d6 0x1c9c3a787910caa)) (q (w 0x164c349869b0f12 0x2c0e2578ab69603 0x1f8a4e4c9c902d1 0x61c0c68805024a) (w 0x140c09787e2960b 0x216441281590306 0x158c1f8412f8a0a 0x1cdc32a854d0c3a))) (q (q (w 0x1b40314b078f22 0x12bc3ce80750fc6 0x161c55b8ad702d6 0x17bc315811d1602) (w 0x2a6421e8855141e 0x2014432882508a6 0x218427b885f09fe 0x115427e885b09e2)) (q (w 0x4740b480e708a6 0x283c580880510aa 0x13c443084ff1542 0x13f442d84f710be) (w 0x2c260c387be80c7 0x2164433832d00c6 0x218427f880509fa 0x7e40df406389e2)))) (q (q (q (w 0x2c2e432882515a2 0xbdc38e83c50a25 0x1e1c25586dd0f12 0x19bc32a8ab70d9e) (w 0x215450780030c56 0x1efc13a80ed01d2 0x114c22a843d0be6 0x218c411885701ce)) (q (w 0x216c27f88050846 0x218427b885f09fa 0x2c040b44b0d89e2 0x2c3e234850e9603) (w 0x1e1439387bf0e4a 0x1814156886f0c7a 0x17cc15284af0bf2 0x283c4d182750fc6))) (q (q (w 0x20945868b010ca6 0x217c27f880510b2 0x216c278886109ee 0x1efa4d1c10b09fa) (w 0x1744d18b05960a 0x13c4430832d00c6 0x219c020885909fa 0xc641e940639616)) (q (w 0xf5c28943198622 0x12ac3c482f70e3a 0x1b7432a8ab70f0e 0x3cc001866f0d9e) (w 0x218c411885701ea 0xc6457e43d38c56 0x1d643ce83d3141a 0x164c431882310ae)))))) (q (q (q (q (q (w 0x13cc43088670082 0x217c2808805023a 0x28d4584831989f2 0x13cc4028a0f10c2) (w 0x215442e84230a02 0xf2c43543d39542 0x21bc38e85a30a26 0x2adc3c384ad0f12)) (q (w 0x65c0bd49a38caa 0x159c2a640898112 0x1c6c3968529157a 0x3ac0018a0d8cda) (w 0x1cdc3df831301e2 0x144c57887250e4e 0x39c044879d079a 0x104431882310ae))) (q (q (w 0x2bdc28740eb8626 0x1e24435871d0b46 0x113456486ff0796 0x15e423d850301d6) (w 0x141442e885b0626 0x2adc30f886e81d7 0x283c266c4a7099a 0x3ac42f84fb094a)) (q (w 0x2bde42a8423146a 0x15342a985690385 0x1cb43568529161b 0x3cc001866d0e36) (w 0x1a74399816901ea 0x1e4c3c686d10eda 0x20145078655023a 0x13bc27a8a9f10be)))) (q (q (q (w 0x208c42b8af710c2 0x1042bc85d710c6 0x217442d831310aa 0x1e740c887be95ef) (w 0xfc05b4b118112 0x6343ce87e300da 0x2c440bc87bf0322 0x14140be847b0a06)) (q (w 0x2de0c187e280db 0x13ec2528805099e 0x5e6181806d10be 0x5740018a0d0755) (w 0x133e18980f501e6 0x2af41d183830921 0x117c2048085159a 0x133c226844f02de))) (q (q (w 0x1c3438187330de2 0x1dfc3b687570d3a 0x1e2c3c6878f0da2 0x283c32a811d0f26) (w 0x13d454f885f100a 0x2bdc0bc886109de 0x21541e9885b0626 0x218c41188571542)) (q (w 0x10421185790bae 0x18c42e8859065e 0xc620bccb0b10ce 0x17cc13a8855141e) (w 0x12b430e86390bf2 0x168c393886f0f0a 0x1d6428983fb0e4a 0x140421183030b26))))) (q (q (q (q (w 0x13cc43084f910be 0x218451a8b05077a 0x15c42e84f30776 0x1c9c39b8b0c8633) (w 0x1bf420884490e0e 0x19bc38d86cf0d5a 0x3d407980030cda 0x283c4e4882310ae)) (q (w 0x2014281847b027a 0x216c189810b0082 0x159c55e43d390ba 0x153422684910042) (w 0x1cdc37f870b0aa6 0x1c7420487270f12 0x12bc2878ae70e4a 0x49409b885f0fc6))) (q (q (w 0x141451a83d309f6 0x42c431882310ae 0x49642e885b0626 0x4de1528a39037d) (w 0x1c6c35643d384ea 0xc0ea81c30cda 0x3d407985530a9a 0x1a6c3b68acb0e66)) (q (w 0x2c1c32a87270f1a 0xf4c42a8a0f0c56 0x13bc27a885f100a 0x208c42b812510c2) (w 0x108c2eb8865104a 0x1742c885210082 0x219c42e885b0626 0xfbc3ce41259616)))) (q (q (q (w 0x21ac22a807b0a3e 0x133c2b1844d02de 0x1c1c3b687330a9a 0x1c9c3c6869b0de6) (w 0x18ac583865509ae 0x201442a8a0f0282 0x13bc27a83d310be 0x4940be8b0510c2)) (q (w 0x148418c885b0626 0x5e4085805d0b22 0x215c031885d065e 0x219443188251046) (w 0x108c2bc85d710b2 0x2be458588670082 0x4745848b0080c7 0x2014507886101ce))) (q (q (w 0x2be427f84f108a6 0x1b4075412590aa 0x219c2118303146a 0x5543f1406d95f2) (w 0x18e431d84b9055a 0x1e1c3c4877b01d7 0x218427a8a0f0caa 0x1874550812500da)) (q (w 0x110421f886f15f2 0xcb42fc843d0c0a 0x217c56885ef10ce 0x15402f858510b6) (w 0x18c1b9837500c2 0x1562c985d710b2 0x260c2fb85870555 0x1b64b88aca80c7)))))))) (q (q (q (q (q (q (q (w 0x18ac4d141258c56 0x217c26684a48283 0x1e2c32a41798282 0x130c30f8ab683ab) (w 0x260c10d82028633 0x114a197c5f70b22 0xf4e27e8aa9065a 0xfee25689450c71)) (q (w 0x4bc18c44cd8c3a 0x201442a8a0f0fc6 0x13ec252813b0256 0x28d4266885f09f2) (w 0x1184383844c8257 0x39c58387bf0e4e 0x9dc03180dd141e 0x18e4128859002e))) (q (q (w 0xc4c03180d1039d 0x13bc27a885b10be 0x2174095886109e6 0x110421f886f07a6) (w 0x17cc2fc843d0c0a 0x14ac4338af904ee 0x5c2c9832f0a42 0x18e412885900aa)) (q (w 0x47431c89af15c9 0x217c4028861095a 0x187c27c850109e6 0x4ae13b801681bb) (w 0x21642c285f7104a 0x49202ac05500c6 0x18e4028855141e 0x21bc097c2c50fc5)))) (q (q (q (w 0x2a9418cc4ad095e 0xaf409f432f895a 0x9d42c382a50556 0xf4e00380051562) (w 0x18e43be877f03a9 0x133e2568ab6899b 0x18c356c0ef0f7d 0x217c1e98b09100a)) (q (w 0x129c1974063900a 0x21740318860865f 0x13f427c850109e6 0x13fc584880480c7) (w 0x502385c4f110c2 0x217c1e98855141e 0xf4e23487be8283 0x216c02a870b0282))) (q (q (w 0x13c443084f709fe 0x1df43bf878a8283 0x9d42c381368e17 0x1b7417b41379562) (w 0x18141fd886e8eb3 0x16940df43fb8bf2 0x15342b1886b0efb 0xfc23c2c865104a)) (q (w 0x143c28984ad0796 0xe8c284849087e3 0x159c0bd8abd0216 0x6443ce8615011e) (w 0x64431882310ae 0x10241f887bf02fa 0x1c1438886ef0892 0x1d5c3b6871d0ece))))) (q (q (q (q (w 0x1cc439a87330f12 0xfec2f785210f0a 0x199409b88550c56 0x2194412885f0a06) (w 0x14211859310b2 0x141442d885d0626 0xfee3b3861287e3 0x1814437861f1291)) (q (w 0x2b7c3df45098bf2 0x215440281790216 0x4dc58484fb141e 0x20941f884fb100a) (w 0x216c42e831310ca 0x2de05b850e82f3 0x18ea0bcca3502f1 0x209409b43f18ef6))) (q (q (w 0x1ab4226413790ca 0x1e343b687030ccb 0x2154507862b0caa 0x1efa09bc805026e) (w 0x217c09b878588c2 0x5e443084ef09ea 0x216c0a0885d0626 0x18e433805500c6)) (q (w 0xddc06e8ab110a9 0x17e41ac830310b2 0x142206ec60510de 0x17bc5588855141e) (w 0x13bc27d8861146a 0x16142f780dd09ee 0x154002859300c6 0x156401a855a80c7)))) (q (q (q (w 0x18a06ec52b15ea 0x209402a80dd15f2 0x273c39a405590ca 0x21ac2b1854d0caa) (w 0x37630e84ce80c7 0x158c2a689510c29 0x18ac5078654826f 0x1e1c4a3850a8283)) (q (w 0x17044c3854c82f3 0x1c1a267c5630796 0x2140b745098e4e 0x1c2c31f458581ea) (w 0x8044c1470b8caa 0x261e25c87e2928f 0xa6c4d1c6790f25 0x187407549c98caa))) (q (q (w 0x24f449885c081d7 0x273e433886b0ac6 0x273a506c2b3052d 0x142a4e7c86b0796) (w 0x215254fc5c115d6 0x2a8615682b3054a 0x5f412680bd0f39 0x6fa055c0750156)) (q (w 0xc242d58aa5904a 0x156432885900aa 0x80a554c8651549 0x283a57ac059128e) (w 0x255c49e4af78332 0x2c0613a8a0e92af 0x1442582c60b0be5 0x29fc22449a7934e)))))) (q (q (q (q (q (w 0x19841e583130b82 0x51c0a887e294ff 0x51e0be82ad0216 0x144c2e380ab0751) (w 0x1db438e874f0dde 0x112437f87030f12 0x257432a40ab8796 0x1cac3ba86d292bb)) (q (w 0x17fc29486d385ee 0x170449e854d078e 0x1c9c3a787670e6e 0x112437f87070f12) (w 0x123a585c3130ac6 0x1c8c32a851102b6 0x1d543ab878f0e22 0x12b457785630b82))) (q (q (w 0xc241e585a710de 0x104c402885b10be 0x219427f84fd09ee 0x1541fe859310b2) (w 0x56e435866110ce 0x21944128a99141d 0x60c0a787e28eab 0x28d455b414f82fa)) (q (w 0x3640678755029e 0x107c40284ad0c3a 0x216427c850110be 0x56c435866100aa) (w 0x21bc1cc83950606 0x28d4055414f8b4e 0xe640a7885b0626 0x1541fe85930726)))) (q (q (q (w 0x2174435866110ce 0x5f416f414f82b6 0x2b9c4b38a0e9533 0x86c1128a99156e) (w 0x12b430e85b70442 0x21ac33088650c5e 0x2bbe15f8a0e92cf 0x259c43785a9037d)) (q (w 0x158c53f885b0a02 0xc2420a885f146a 0x20940ad885d029e 0xff42c9885910ca) (w 0x53e435886700aa 0x14840adc5630a99 0x1ccc07585f90be2 0x1e343c4876d0ef6))) (q (q (w 0x18743aa86550f0e 0x21bc06c80db019e 0x169c1ca8399083e 0x1542c988590606) (w 0x13bc42f84f510d6 0x2174279885b0626 0x219c0a7886109e2 0x1c0c49785c08eab)) (q (w 0xc4c58584490782 0x208c42b87850ac6 0x216c2c9857910c6 0x21ac278885d09e6) (w 0xf041e386d2925f 0x1d3c58385c10a52 0x1bfc38387890e4e 0x15e4431882310ae))))) (q (q (q (q (w 0x11221e3c5630b26 0x192c57783c70f0a 0x10dc21a892f10de 0x21943aa83090846) (w 0x1541fe85d710b2 0x13d4277885f10d6 0x2174279885b0626 0x219c0a7886109e2)) (q (w 0x2714225414f95f2 0xeac0af8492878f 0x113c07a80f3157a 0x1d5c38687030de2) (w 0x1e343c7877f0eda 0x169455447558f16 0xd642c8414f829e 0x157c01982888f17))) (q (q (w 0x1b5e36b82f68067 0x1cf62e0873d0c71 0xd400b83730655 0x15dc2c885590ab6) (w 0xd4195492f8436 0x15844b3c5590ab6 0x2c1e2bb896694ff 0x3aa585c5770ab1)) (q (w 0x33c43785f10bf2 0xe541cc80d901b6 0x2194184841f0b4e 0x14ac02a859310b2) (w 0xa62067c47b029e 0x76c42a862b023a 0x20145778591128e 0x216428083b5064e)))) (q (q (q (w 0x1702075c2ad0a56 0x216c4b383cb0ac2 0x17c42db864b01d6 0x105c21b8435125e) (w 0x1dec36480cf0606 0x1c1c3c487270e9e 0x217451a84490dfe 0x164c42c882508a2)) (q (w 0xc2c435805507fa 0x21940a7852b1616 0x13e4055885a819f 0x28d418483930732) (w 0x217c20c841510ba 0xff42c98859019e 0x2c2c185886b00aa 0x2ae432814f0a56))) (q (q (w 0x2c1a02ac45100a9 0x2c2c42c805509e6 0x2184432814f0a56 0x2194412877d0156) (w 0x47414d405595f2 0x114a067c8550157 0x6743ce40eb8616 0xed608e8490829f)) (q (w 0xef41e7814f0a3d 0x11344eb850a829f 0x283c13a8b048833 0x1df636d82f68e0f) (w 0x1974497ca570a15 0x1952582c3cb0ac6 0x14842f74b078c3a 0x24f42a685f9161b))))))) (q (q (q (q (q (q (w 0x1e243b687670e66 0x158c32e87870f1a 0x2c4e30585ee9623 0x2c563c387891489) (w 0x84c3e24b17960e 0x1dac2cf876d0f8b 0x1dd430789cf0e8e 0x14a42f7872b0bf2)) (q (w 0x218c41188570a42 0x158c32e85790bae 0x167e43583cb10ce 0x1c7428584a70c8d) (w 0x254c39885f90f12 0x219c2b1865d0a9a 0x296a3a3c86b0796 0x1d9c285893d094e))) (q (q (w 0x21524e7c65d0e3a 0x2c0a52dc62b057e 0x167c3a34b038c56 0x9522cfc85b0626) (w 0x153c0c4859b03a2 0x1ccc28885c10b92 0x1e243b6871d0e9e 0x2c1258cc7870f1a)) (q (w 0x2c762568b1b87a6 0x118c109c21312c5 0x273c2e085c908ce 0x197443188570e9e) (w 0x183a58fc86f0ac6 0x129c2fc850b126e 0xafc590c64d0c92 0x18ac42a886f0ac6)))) (q (q (q (w 0x2c7c3c487870caa 0x197443385790796 0x2c8e1bd83d310d6 0x2c8c57783d31641) (w 0x217c1e58b1d10de 0x13f427b886110b6 0x158c32e84f109fe 0x2c5a58ec86710d6)) (q (w 0x140438385630cba 0x18bc2568b0510b6 0x2bd2591c86710ca 0x1e742f9898d0126) (w 0xef41ec85f90776 0xc2c3b389cf127a 0x20943c38b110f12 0x273e2c7865d10b2))) (q (q (w 0x2bd62f9829d0c91 0x2c9625384e1016d 0x2da593c1830a1d 0x2c9432682c50632) (w 0x183c3b5876d0e42 0x215205bcaf50bf2 0x163c4e780b70282 0x1974280836d100a)) (q (w 0x2c8c437859f0ac6 0x21ac1bd8867146a 0x2c1a05bcb1d10ba 0x1cd43ab878f0e0e) (w 0x18bc58985210a9a 0x21520a0c86710ca 0x18ac2fb858d053a 0x2c444a986550a42))))) (q (q (q (q (w 0x296c32a459f8cba 0x1cd43ab878f139f 0x1c6c39685290a9a 0x117c22b82f70db6) (w 0x19342fc8aef0b3e 0x50443789b70c8e 0x13cc27a885b0626 0x208c42b80b710c2)) (q (w 0xdec2bc85d710c6 0x219c43585630cba 0x21641848b1d10ba 0x142a05bc05510ca) (w 0x1e2438e8b1f0c66 0x153426789530e62 0x28d429083130796 0x13e4430858b10b6))) (q (q (w 0x2dc42f84ef06de 0x19742b18b1d10ba 0x219c02a857910d6 0x219442c830906f6) (w 0x5060bc8654816f 0x5e61d389f70a21 0x99c3ce459f80f6 0x1e4438386548db7)) (q (w 0x12b428887250e4e 0x197c432862f0c3a 0x44409788548e0f 0x120c1d3412f823a) (w 0x1e4437885110caa 0x1e2439387570e3a 0x5ac349869b0d32 0x21bc3268aef025e)))) (q (q (q (w 0x20140c4807b0e0e 0x2af2349c65f09fe 0x159c010840907fe 0x15342a983a30892) (w 0x1e2439b86eb0dfe 0x1064392871d0e4e 0x1a6e189865f0a16 0x1f8c37fc2cb0c99)) (q (w 0x12bc398c86f0e0f 0x217451a869b095a 0x21843ce85210d26 0xe441f4885b0b16) (w 0xef41ee838b1496 0x218c4118857150a 0x2164184886700aa 0xbda349c0b710ca))) (q (q (w 0x27e42894a5b94e6 0x1e740c4807b13f3 0xfa422d865f0626 0x218442d8805077a) (w 0x13e427d8a8510ba 0x1a4c42f84f709de 0x21644328309016e 0x1c4a05bc86700aa)) (q (w 0x268c32a46938e4e 0x268e4ab886a8e27 0x219a031c06310cd 0x250c49e49a39346) (w 0x1841bb49439236 0x18f2539c58d0b16 0x1e042878ae5028e 0x12b430e87210e1e)))))) (q (q (q (q (q (w 0x1c4e3898296828f 0x2c46433815b10d5 0x2c14267863312a5 0x13543234b1d8626) (w 0x21bc43086051647 0xea2592c6570cbe 0xef43ce86f100f6 0x1e3c54283ef0eae)) (q (w 0x21bc30e8b0700c6 0x217c4028b011646 0x2c9443284ef09ea 0x2c743a3886e9653) (w 0x17bc2908b2510d6 0x21ba3a3c8670626 0x129c2568b2b8c8e 0x208c42b869b165b))) (q (q (w 0x21945144b2f90c6 0x2cc413281be9663 0x1d1c598ca8507e6 0xc4c5948861146a) (w 0xc0c432882510b6 0x14842f9885d10ce 0x18ac57447478bde 0x137c3f18183156e)) (q (w 0x2c5c4378647094e 0x2c94433886b0ac6 0x187413a80ce95d3 0xa4c42a40cf84d6) (w 0x192457a82ad025e 0x1c9c36480cf10de 0x76c0c485130e4a 0xeb41f1858f0f3a)))) (q (q (q (w 0x28d45748a85077a 0x217c4028b0110c2 0x1d1c27c850109e6 0x2c9443285f304d6) (w 0x254a067c055016e 0x216c189886b0f0a 0x98c0df429390ce 0x15342b085cf0d93)) (q (w 0xea437987270e6e 0xfbc1de879d00f6 0xc4c2908293150a 0x13d442d8a73100a) (w 0x219441284ef09e6 0x162a149c86710b2 0x2c744a1852106b2 0x2cc443547478626))) (q (q (w 0x2194412885b0e8e 0xa4c4308a3510ce 0x33c2fc860510de 0x2dc1818b2510ba) (w 0x2c40ab474780aa 0xeec3ce87e305be 0xf640be8183055a 0x18f41ac830b077a)) (q (w 0x51c4a9850b0a1e 0x1db429087210f02 0x24f4580876b0bee 0x2014433886b1346) (w 0x6fa058c4ad0c3a 0x183c2b085cf042a 0x163c39287270ee2 0x2a141de83ad0a16))))) (q (q (q (q (w 0x140442f84ad0162 0x218451a874709f2 0x110421f886f0526 0x217406785f90c0a) (w 0x2c941818865104a 0xbda058c055016e 0x1b3c2e086dd0b32 0xcdc3c486bf0e9e)) (q (w 0x18c58287871632 0x215c30e84ad160e 0xf2c433856310c6 0x39c22940cf90d6) (w 0x2c440b481478616 0x1c9c36887370d3a 0x60c28887250e52 0x4bc253843b0fc6))) (q (q (w 0x21bc324864709be 0x108c43583cb019e 0x252c28840cf964a 0x273a149c4ad160e) (w 0x144439287270f22 0x21bc3248647094e 0x2a141de8b090526 0x21942f98b01019e)) (q (w 0x21aa067c805164a 0xcde25688671636 0x2a141f982671451 0x33c302886f066e) (w 0x216c42f8a730a42 0x13fc27e84f710c2 0x2dc18180b109e2 0x2c602a885910ca)))) (q (q (q (w 0x2de32a8ab9091d 0x33e09382bd054d 0x191a19bc4a70a15 0xc4c1d1469d936e) (w 0x1b7627783768d7f 0x80a095c3270255 0x1b7214ec29d042e 0xc0c279806110b2)) (q (w 0x1c963268b128dbb 0x219436e8309071a 0x1b76030829d10b2 0x27c429585f70b16) (w 0x1d1e41280550162 0x259c51a85610c1d 0x1d9c27b878590b2 0xddc48d86eb0f12))) (q (q (w 0x21ac1ac885910b6 0x4ac4328b0b0616 0x216443288251616 0xef4289412b80c2) (w 0x8543908a990ba2 0x1e143b581bf0eda 0x21941bb84f7146a 0x2094030829d10b2)) (q (w 0x17e443083030256 0x1742375c5f70bde 0x4ac37583ad0d92 0x27c443288250606) (w 0x162c2f785f70bf2 0x218405880550a56 0xa74392412b8e8e 0x20944f885f700c2))))))))) (q (q (q (q (q (q (q (q (w 0x21640958309071a 0x154295858b10ca 0x1b742fb412b8162 0x197c430429d904a) (w 0x162c095829d075b 0x154058852b13e2 0x4ae16c82a48163 0x1e7214ecb150ca9)) (q (w 0x5ac03d86c98342 0x123c386877f0d2a 0x21bc30e87e30222 0x1ec0b546dd82fa) (w 0x1c3615f864c8dd7 0x1c9603d8a0502d5 0x17b4580850114e5 0x1d1e058805510b2))) (q (q (w 0x124a3b5c0e712ed 0x117c0b080f3085a 0x1c143888449089e 0x21ac58887350eae) (w 0xff4431882310ae 0x58643383130ca6 0x1cdc227876b0aa5 0x1bcc3ab87270e0a)) (q (w 0x1ec3ce442d8de2 0xef41f783a90de3 0x5842168a850de7 0x13d442d88050626) (w 0x1d1c2f8852109e6 0x217c43383fd00aa 0x219442c8309086e 0x13cc53941618162)))) (q (q (q (w 0x2c442c80550bda 0x11241a0854c885b 0x1e343b687030e66 0x20141898b070eaa) (w 0x187427984f510b6 0x17c4290869d10de 0x108c21b8161085a 0x218c41188570612)) (q (w 0xff402a885910ca 0x217c433885d0162 0xd06178852e82c3 0x9ea216c1b50a59) (w 0xbbc20f427b8366 0x14b62a18608883f 0xcc2297c1b50a61 0xbac195433185d6))) (q (q (w 0x80e0d882028657 0x812103c1b1040d 0xbb41bb42058362 0x1086177842086ef) (w 0x181a175c2eb0659 0x150c305432d8a86 0x16ce2a085b28a63 0x15ca1bcc2ed06f1)) (q (w 0x14fc2bb45738a7e 0x16de2a085b68aef 0x2b022bac53f0ae9 0x10fc01d45ed8a86) (w 0x7b60d481ec8077 0x15ba303c65d1279 0x14ec301456f8a6e 0x182630f89848c07))))) (q (q (q (q (w 0xdaa18ec2e30639 0x6ac137436b85ca 0x70e0d381c284df 0x16722d0c5390b41) (w 0xb9c208459d8a72 0x103e173840e8823 0x7120f5c1a903d5 0xb8c18d41c5834e)) (q (w 0x149e0d685268637 0x14a2292c1ad0a49 0x19844bc4529835a 0x93e32e824e8c17) (w 0x9c2274c66109d1 0x187c52042718356 0x1cce3308ac48e07 0x28ca39aca0f1301))) (q (q (w 0x6a40ef4737836a 0x1d1e1728abc83bf 0x2b323aac2d31359 0x1984267476b85ce) (w 0x1e1e3308a9e899f 0x6fa3c4c65f15b9 0x197c59040098012 0x1a6e22d869a8f1b)) (q (w 0xa336c66d0005 0x199c001466f8cde 0x19a633480028ccf 0x132001c66b0005) (w 0x19fc026466b8cfa 0x19f634f81b8809b 0x6e233fc6a10371 0x1a940dc469f8d46)))) (q (q (q (w 0x1a8636a82f68373 0xd0a17bc6d905ed 0x1ba41c443438dca 0x18b63bc862c8713) (w 0x1952351c7930ca9 0x1dfc34746558f1e 0x1a263b686888d1f 0x19aa1a1c76d0685)) (q (w 0x1d5c1c4466b8eae 0x136393804c8713 0x1a2a342c6d10d09 0x1b44348468b8da2) (w 0x1a963ba872a8d23 0x1aba368c7750dbd 0x1ddc33346af8eea 0x19fe3bb867e8ccf))) (q (q (w 0x19a2350c7770d41 0x1d9436b46698eca 0x1aae3a686aa8dab 0x1a7a001c74d0005) (w 0x1d3417b469f8e9a 0x1a1e38d868685ef 0x1df2336c71b0cd9 0x1b3c34146d78e36)) (q (w 0x1ad636786b48d07 0x5a337c6cf0cdd 0x6d400b41af835e 0x6960d28016836b) (w 0x5a0d8c1b1002d 0x6ec00b41b38366 0x1b3e41680168377 0x5a36cc841002d)))))) (q (q (q (q (q (w 0x211c00b46df9006 0x1ba642880168dcb 0x5a38dc84f002d 0x212c00b47278fc2) (w 0x5e3cd80168e57 0x6fa007c00f037d 0x20bc0df40138026 0x149e1748526837f)) (q (w 0x14a2292c2e90a49 0x14d4293452985d2 0x149629a85248a4f 0x50a294c5350a51) (w 0xbc42164143913a 0x14be29e852e8e9b 0xea2f6c4370bd9 0xbc40da403b8a86))) (q (q (w 0x69641581a4836b 0x1b62170c2e10d9d 0x22740df46cf9136 0x1b6640586de837f) (w 0x1ba236fc89f0dc9 0x229c38d46e59156 0x1c6e3f487268dd3 0x5a393c8a30e55)) (q (w 0xb4438140178f42 0x1cae02e87368e07 0x2b5a39bc17f0ea9 0x196c06e47558312) (w 0x1d5e0c38ade81bb 0x22149c65b0525 0x195c0b047658a82 0x1a744378413082a)))) (q (q (q (w 0x1540588309086e 0x1b5a0b0c86510b2 0x11243b6c45f08ae 0x113c0af83aa8eeb) (w 0x27ec4e2899d0926 0x57e0ea89b50caa 0x73a3bbc2bf054d 0x107c00380d501b6)) (q (w 0xc0c05884f10ef3 0x157a0b0c4ef02c2 0xca420f477d839a 0x4a3bfc0db0366) (w 0x17c4298864d042e 0xc0c1c6841f01b6 0x13c427984ef06ee 0x14ac4f8858b00c2))) (q (q (w 0x219402a80b102c2 0x1afe1b186be82c3 0x28323c7c9fb0dd9 0x67c3f147918226) (w 0x1e6e06d85f08f27 0x1e8600780090365 0x17423cdc79b083d 0x15a44d947e1872a)) (q (w 0x17410247e98ace 0x20964db85309007 0x20ae153805d027d 0xaac15382170409) (w 0x123a416c00d01b2 0x1dec4fd863d1256 0x171a417c94103aa 0xa3c2c0484192ba))))) (q (q (q (q (w 0x2b3c5598aae908f 0x5aa425c7bf0222 0x1b0a427c07b1566 0x197443546c38cda) (w 0x29b4437485187ca 0x21ac2d68a849137 0x229e21a8a9a913f 0x24ae2f884370bed)) (q (w 0x1ec364c6c90a3d 0x1afc1d5843d077a 0x19541fe899d0bde 0x229c4958b0102be) (w 0x189c1898363100a 0x136c56787e2927b 0x2014279885b094e 0x250e277885f09ea))) (q (q (w 0x283c2fb882d083d 0xcfc307494b9602 0x204042876b067a 0x17bc35f83ab0bf2) (w 0x19541fe8767133a 0xdec4a5815f1282 0x218c432893d0612 0x201442c842d1046)) (q (w 0x216c189836309ea 0x219c278885d09e6 0x21a4277885f0c4e 0x195c437493d82c2) (w 0xa5a4bbc60512a7 0x4bc42a84931356 0x21bc32582ad057e 0x17bc1fe86510cae)))) (q (q (q (w 0x229c495826b12ee 0x216421688650612 0x216c1b184f5100a 0x13bc42f862709e6) (w 0x25e649e816110d2 0x219432e889f1625 0x280c0b5489f8606 0x4444c2c3ab1303)) (q (w 0x67c3ce87e300f6 0x227a4d6c17d0342 0x21440b08859085a 0xc0c3bc893d12f2) (w 0x1de627884ef12f2 0x291a428c11f03d5 0x227e2e685d30442 0x2b1c49eca630ca9))) (q (q (w 0x198a4bcc86910d6 0x1b5c4f186b310a2 0xc54186820f070e 0x160c2458493008a) (w 0x1a4c1d383a30afa 0x19544b6899d14c6 0x189c411885710c6 0x8942d946b386c6)) (q (w 0x18fc4d7849090a3 0x273e15984b90226 0xe8c506c30b1615 0x25b44bc899f0a42) (w 0xc3451d4a3390ca 0xb1c16f4a41862a 0x124c25a876a948f 0x1d045634a998922))))))) (q (q (q (q (q (q (w 0x229c3f18521159e 0x2a6e1b184a709ae 0xc3404081631531 0x58e1d183a7062a) (w 0x58c1de83cf0d91 0x2b1c3a1899f0d26 0x218c580892b0a42 0x2a6c31383631046)) (q (w 0x12e44254163900a 0x53c28f87e302fa 0x2a6c0b18a33077a 0x2194184877910d6) (w 0x2014278885d10b2 0x13cc42d836309ea 0x21a4277885f0c4e 0x27ec0ea416382c2))) (q (q (w 0x17cc5678b010d93 0x135c21a843f0fc6 0x212e3138805094e 0x42c15e89870921) (w 0x160c0ed82ab054a 0x261e31389fb0e7e 0xfbc378c6f1074d 0x1ec0b34a33877a)) (q (w 0x1e740738a998222 0x67c0d082890fc6 0x227c28f855502fa 0x261c34a86ed1466) (w 0x283c580892b0a42 0x18bc4348363100a 0x2a7e25c8ace9537 0x267c519851f0f26)))) (q (q (q (w 0x2a6c0ea896d13f6 0xc243bc81631096 0x13d4402885910ca 0x189c279885b06c6) (w 0x58443484ef10be 0x15f41fe8b0c82c7 0x7544fd873f0926 0x2c8c577812f0b26)) (q (w 0x21bc4db86050c96 0x2164432830902c6 0x216c1b184f5100a 0x13bc42f862709e6) (w 0x12420b1c16110d2 0x47414b886f0c6e 0x9d42c988551646 0x1b1c4fd873f0afa))) (q (q (w 0x14841358b0103aa 0x10cc21e85ef0be6 0x217c1b1862702c6 0x13d4277885b100a) (w 0x219442c830909e6 0x15f20b1c16110d2 0x9d455046378a42 0x21542c0863f03b6)) (q (w 0x26944e78a630ef6 0x250c3f1884b8e22 0xd8c31384a709b6 0x2b3a54dc4f310b6) (w 0xd8c31384b91096 0x17042908a7e9097 0x27d439f874f158e 0x147a53fc5950dda))))) (q (q (q (q (w 0x1ec3ce83e7033a 0x1f8c0a78a7f074e 0x21642ca8a9b1096 0x201427881630ef2) (w 0x13cc42d836309ea 0x107a0a7c16110d2 0x209414485f301aa 0x2a622dac5b50aaa)) (q (w 0x1efc3f1879d01de 0x147c0be819f0342 0x14844c386950b6a 0x2164580894b141e) (w 0x18bc23d877910ca 0x21a41b1880510ba 0x1b244a145b582c2 0x1b24567477990d2))) (q (q (w 0x147c3c986270972 0x21ac1f285b50ef2 0x13d442d8805029e 0x58c18184f109e6) (w 0x53e0b088690c4e 0x11d22dac5310be5 0x53c0b184758606 0x1de61fe8974829f)) (q (w 0x287a3c9c5f915d9 0xff42f948258012 0x53e278814e9097 0x200a4a1c30d0ed5) (w 0x193415382a50b62 0x26041d3480389b2 0x25d603d83cf1297 0x2c045078aef1005)))) (q (q (q (w 0xef41f386f09007 0x11d627884748de3 0x444557498182c6 0x67c3df87e3130f) (w 0x260428f4a9982fa 0x276c42e84d91532 0x13c44b6899f0de2 0x53c43788030c4e)) (q (w 0x20140b0886906c6 0x58c279885b09ea 0x15f41358a8e829f 0x1a54363873f052e) (w 0x21543f1817f155e 0x58e15682bf0596 0x21a443585950e15 0x1a5c23083c689b3))) (q (q (w 0x1bc639f857c878f 0x2102385c5f91291 0x53c54e48038b2a 0x21061948a1e829f) (w 0x254a4c0c0ef154d 0x58c3df4a8f89aa 0x216c4028363025e 0x13c427984f510ba)) (q (w 0x164c328864f10d2 0x2a3c32581610d3a 0xc2432b886f12ee 0x2a740a7885910ca) (w 0x21644db895282c3 0x2a920b1c14f10ca 0x21ac2d6864d0592 0x219432b865d10de)))))) (q (q (q (q (q (w 0x53e0b1814f02c2 0x5864b689db02d1 0x122a0b1c40d0e8d 0x164c31c469d8f1e) (w 0x123c4fe844a92a7 0x188c203846101de 0x2a3e3bd863c92ef 0xd8c31c89990745)) (q (w 0x29cc43449998b2a 0x18e429085930b2a 0x26943af877b0bbe 0x101c088848f0e1e) (w 0x13cc27a885d100a 0x135c3f184a709e2 0x17ec264885f0c46 0x1354437814f10da))) (q (q (w 0x21ac42c88650612 0x2a862c98a729537 0x1dec2ef86390a42 0x123c38789a50ebe) (w 0x15843084ab98c46 0x2ae4387889f125a 0x20142038111091e 0x13c427984f510ba)) (q (w 0x129c2fd8a9b0a2e 0x135c3f184d510de 0xc24264885f0c46 0x53c436885910ca) (w 0xd8c37886ec8993 0x21a429185950d7e 0x188c42c885b14e6 0x28344cc44d790be)))) (q (q (q (w 0x219442c88690a5e 0x21ac43685fb0c46 0x1bb64ce83aa8d7f 0x18f43c885dd091d) (w 0x17044ad83a28bbb 0x54c05a82de8de3 0x9ac2f140b5857a 0x188c0ea882f0eba)) (q (w 0x147c05a83f48e1f 0x44442a87e3033e 0x2ae4402810b023a 0x132442c84f309ea) (w 0x21b42fd840708f6 0x1e2c3784791829e 0x29cc2c985b70436 0x219c1a085630626))) (q (q (w 0x20be42d886b10b2 0x4b409482611049 0x219415e80b505be 0x1cb41858774816b) (w 0x177c29085251616 0x7544b6875d0a12 0x2d450747758a8a 0xef41fa882f0eea)) (q (w 0x67c28f84f309ea 0x1e4425c84b50fc6 0x218c432886f0bf6 0x188c23d84c910ae) (w 0x53c43684070af2 0x1e464bb87be8eeb 0x192c3f1844102a1 0x2096085812f0222))))) (q (q (q (q (w 0x20be43289bb1549 0x193416f859314f5 0x117c224495b857e 0x3cc07a83a10e8e) (w 0x14244ed816102d6 0x7544fd849312da 0x26664e3816688bf 0x3bc03d89c78896)) (q (w 0x6843df879d08c2 0x5f40cf87e30222 0x13d442d8805105e 0x101c264877509e6) (w 0x287a3bac14f10da 0x162a506c0fb01ee 0x13c442e4a7b8b26 0x16da3bac7751537))) (q (q (w 0x12e435f4aa58436 0x2d426b87e310ce 0x20bc507886f1372 0x14bc435847b10da) (w 0xfd442d83bd10b2 0xfd65858866816b 0x1acc0af85230616 0x20142038363016a)) (q (w 0x13d41de885d10b6 0x108c28f84f109e6 0x188c26488650612 0x53c297886910da) (w 0x124a05ac77510b2 0x1c0408886bf93f6 0x3bc0cf844b0fc6 0x2014203846106c6)))) (q (q (q (w 0x13cc27a885d10b6 0x21b431187bf09e2 0x2a644024abd829e 0x25b44ed8ac18332) (w 0x2b3608887e2958b 0x1dd44348abd0169 0x1dd64b38866816b 0x101c54c80ef078d)) (q (w 0xf1e3df8199100a 0x181c29085610ee9 0x1d743b385df0c1e 0x112c2fd87011396) (w 0x201441780ef10de 0x21b442c84f309ea 0x6ba3bac85d029e 0x13243ba4a99805a))) (q (q (w 0x1efc22a886b0c46 0xc24236885d080e 0x53c436885910ca 0xe9c02184928eeb) (w 0x25b4284844a957b 0x1dd405a4ad781de 0x25dc25c889a8eeb 0x226e0cc88050222)) (q (w 0x2bda339c6730c25 0xf1c0cf87e31136 0x10f442e87bf0eea 0x219418480b508da) (w 0x53c43684c910b2 0xc541868746816b 0x59c3798a33022e 0x1c243828961133a)))))))) (q (q (q (q (q (q (w 0x118407781850896 0x217441188630f7e 0xfbc3ce807b09e2 0x2bea379c4f5100a) (w 0x1dd623080ef030a 0x219418484230de5 0x101c279885b10b2 0x1324278885d0a3e)) (q (w 0x2d605a814f10da 0x112c2fd89cb07f5 0x201441780ef10de 0x2174203845509ea) (w 0x1efc264814f10da 0x2164432830908da 0x4444e340b5816a 0x20143ce80ef00f6))) (q (q (w 0x67c0cc81a10fc6 0xfee3df846102fa 0x11b620384f310b6 0x13262ce86d70e95) (w 0x2a6a2cec07b1455 0x2d40a7886d08da 0x11b6417886e816b 0x1bce189807b13bd)) (q (w 0x2194185831307e9 0x226e03d877487eb 0x28cc4e3ca030dd5 0x2aba4efc3ef0f3a) (w 0x2d454e4a2b830a 0xfee20383fa816b 0x1f8c402810f0dd5 0x6840cf81990f3a)))) (q (q (q (w 0x14841fa4a3382fa 0x2b7e2fd886e95bb 0x26ce2cd85991365 0x2ba613182bb05bd) (w 0x17024aec95d0b81 0x44c2ee4af58b2a 0x4443c845dd8972 0x2d425384db0fc6)) (q (w 0x123a26dc14f10da 0xb7a3c8c1110972 0x1e443f182bd04d2 0x17ec2ef87610d26) (w 0x20bc507886f03ee 0x2caa3b0c8050c46 0x1d8257bc5f90bf6 0x1d862c5858f0a42))) (q (q (w 0xe943788a7f1269 0x14bc2ca836307ea 0x20bc437876110d2 0x21b442e840710b2) (w 0x21ac402879d00f6 0x2b741d443a590b6 0x25b43af899f0bbe 0x1ec57b83a5136a)) (q (w 0xe2c1c983e50f3a 0x136c28f83bd07ce 0x13d442e8805080e 0x188c42d80b509e2) (w 0x21721c9c14f10da 0x21b442d84f107f6 0xe4e42f8393029e 0x6743ce889b0f7d))))) (q (q (q (q (w 0x18bc25c86dc833b 0x12cc24743a58fc6 0x4440ea845f13f6 0x2d21f2c19d0fc6) (w 0x191a1c9c39308ea 0x15442843e78a5a 0x18142538b2d0c96 0xfee42c88650612)) (q (w 0x21ac1e5886d0282 0xc54022876a88bf 0x1acc2c1891b074e 0xf2c411886306c6) (w 0x25b44cf81d50e7e 0x21a4295878488eb 0x1b5c396852708ea 0x183c285856b0952))) (q (q (w 0x26d44b6892d1336 0x21b442b886310ba 0x11d62a2885b0796 0xf2c578814715f9) (w 0x191c32685e7025e 0x28f4290857d0b26 0x144c185871d1616 0x13fc4028b0915e2)) (q (w 0xd8c43583cb10ca 0x51e42f89a3094e 0x1bf418e82f3081d 0x10c064866f0dc6) (w 0x246c2458491003e 0x1ccc38e89f5134a 0x215c1b181470a16 0x21ac1e5886d1046)))) (q (q (q (w 0x110c4d1854510be 0x2c2c1b88840828f 0x2c4295841b0b16 0x11d40a3886900aa) (w 0x21ac43688651346 0x216c42f845f06f6 0x192c16587e2828f 0x266c28584a7095e)) (q (w 0xbce43583cb12da 0x4bc23ac4ff1009 0xe342c544db8922 0x51c2fc82f28d67) (w 0x1c1a0a3c85f10b6 0x1632179c4a7095e 0x179c18c82cd0406 0x12bc596864d0fc6))) (q (q (w 0xef459746dd894e 0x14ac2f38867150a 0x2c402a88650a42 0x112408f8a408dc7) (w 0x17bc13583fd052e 0xc240f485211256 0x215415685810afa 0xcbc32585930b5a)) (q (w 0x129c2558431165a 0x215c431886510b2 0x1c1e1b185f91046 0x160c2be820f0b41) (w 0x1b5429087490ec3 0xffc1e283bf0bde 0x1c1c245850b07fa 0x27144fd873f1336)))))) (q (q (q (q (q (w 0x26d40ea896d0cf2 0x215c43183630d46 0x1c1e2fc85b910de 0x1b8c52f86b314e5) (w 0x17e4383886900aa 0x216c42c885d1292 0x1ace436886f10be 0x1f8c25385ad0dfd)) (q (w 0x164c31b4707895e 0x18142098b2d0bde 0x219442c87070612 0x1e1613385d48c6f) (w 0xc2429086050bdd 0x1e142c985ad0afa 0xff41de83cd0f3a 0x158431b848b0a16))) (q (q (w 0x27ec39f899b0c1e 0x26d40ea896d125a 0x18de1b1886510b2 0x1814428c2cb0c95) (w 0x12bc3f187070612 0x1c1e4328859094e 0x174444dc21d1551 0x191c3248391126b)) (q (w 0x269426d4a418b5a 0x24d226dc50b0e3a 0x2aa226dc4db077a 0x136c324493584c6) (w 0x2b7652d840e94ff 0x142c06483c5077e 0x1a4c4cd848b0922 0x29fc2c9857d0e86)))) (q (q (q (w 0x18de31b886c94ff 0x1b742f383710b15 0xe4452f4371965a 0x1b7629585e7150a) (w 0xd641c684db0c99 0xc241b886dd0b16 0x21a402a80b10826 0x21b443288590c6e)) (q (w 0x14841b18a7e86e3 0x104c05885ef10d2 0x1c1c52083090846 0x1acc22183710bf2) (w 0x218c4328859028e 0x21bc42f885b10ae 0xc64326414790da 0x14ac1fa4319894e))) (q (q (w 0xff4224831310ce 0x210458543718162 0x21944f8852b0402 0x136e058841b00aa) (w 0x219c2b182bf0f19 0x272c1b8885d09b6 0x21ac1e5850b0e3a 0x7dc554463780aa)) (q (w 0x1c1e02a858d0d67 0x179c36e8a8714bd 0x2c418c86370e0e 0x189c42a886900aa) (w 0x219442c81470c56 0x21b4437885f10b6 0x124061866e828f 0x18de1b185810926))))) (q (q (q (q (w 0x3143a38abd0cdd 0x164c31b85250bca 0x1d643f1872d0dfe 0x12ac25484af0dae) (w 0xc4c1868315094e 0x266c224844b0a16 0x1d7c4fd873f133e 0x26d40ea896d138a)) (q (w 0x215c431886b0796 0x101c311885b1046 0x1d62420c85d0f1b 0xc3418a84ab0c6e) (w 0x1cfc224844b0916 0x26d40ea89c513f6 0xc24434842306c6 0x21642c985ad0b46))) (q (q (w 0x208c42b886310ca 0x216c311840705e6 0xd8c55d4a4190c2 0x122c1ce850a94ff) (w 0x27144fd899b0892 0x2aee4da81d512da 0x217420388411482 0x2106311885b10c2)) (q (w 0x246c520c01f0639 0xa6248dc3cb074e 0x6e442a82ad0416 0x17e42fe832f0c96) (w 0x129c311882310c6 0x2af423e85de957b 0x246c1b184850a4a 0x1a8436b86e10e5a)))) (q (q (q (w 0x171c2b1856d0ad6 0x12ac42b88630b82 0x1a8c33c83cb0952 0x25b44cf89b50ebe) (w 0x121631189410e9e 0x110c24285930dfd 0x246e25787e3094e 0xf1402280851475)) (q (w 0x156418583a30756 0x10342ed860f0ac2 0x219c23a88250926 0x15f42c083090a46) (w 0x218c43285930b5a 0xd8c311882310ae 0x21642eb85790a5e 0x267c17985a310d2))) (w 0x25b449689fb0e7e 0x129c31189b503aa 0x246c43584a90956 0x216420885b10c2)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,15302230151),(7,15302230155),(9,15302230163),(11,657604719695413264),(25,1040455770683261063),(27,381132868086438622483239765877504878977034),(28,84628054184646193696653329),(29,16443482301),(38,129660024460957366941220875),(42,8966185102140568354862),(49,4868347809887468245886067957809198),(54,316949525652142273593780461590),(66,23112492604183042396170985746247406709757379592238),(68,716157013214765195),(78,716150965162065966),(85,777463220266303735857462722591),(88,8966176081197418266670),(90,8301953677456122576942),(91,38690127647603317721776154),(103,102816283877533),(110,4612122917624927993888),(111,8154442781860312883387),(117,972895731106103367),(146,38688983814345163366719510),(149,102816283967649),(151,76471531743561523539468315),(155,4722875446258964299846),(160,38690127670121866017243198),(161,125903880405126),(163,2431075264836535417483963581583311472557539374),(167,1094498417932353582),(173,1612350795918622790),(175,21270122611861683782390315890889965599),(176,38690127512462889884794902),(177,19109680905699008494701080303833989126),(188,316941969902744246100085178382),(206,37388066919385940514488470534510460959),(210,80273610948643),(215,873790146729820294),(216,873792345753075846),(217,873796743799586950),(218,124804368777350),(220,14905419600110310195234),(221,873793445264703622),(223,1597612),(225,1324083581899038726),(226,1324114368224616454),(231,1035925782508257414),(234,228707009511486),(239,2170465435547780508135207559380998),(245,10994520702001000833034),(246,10994736874783114616842),(257,837765199746654346),(258,1053937981860438154),(259,1053944578930204810),(265,2515288693821595292415957181939761),(295,1657386792527454249),(311,1378133375302656018),(312,34458075442046894512341010),(317,133053390676114),(328,61484137339421011177485882729360220187),(329,4612122917624391122976),(334,576527829492760638),(368,80273610948675),(373,1035941177416278150),(377,76473265737507753926811694),(379,14794739153262386675778),(396,626468993401625645455355109422),(397,12027736546106405347334),(398,12027736550504451858438),(405,963883583378350214),(406,16913441010),(407,73751374862455614747664430),(408,1035945575865442438),(411,12987503193784427675728),(416,16242229475),(417,127243279833567804797796360),(437,12175328519691929477130),(440,56829426039621091550916966627974701102),(443,981897982156300426),(444,1053955576194228362),(452,128452353245149422426865676),(457,68010121061590514520817710),(459,8154384215269987958920),(466,306283044203607160299738321110609634377759),(470,123156980310062),(474,104576584816600607206367263),(483,557125611891943915798946889774),(489,95664021905454),(495,72846193301957053192437954),(498,1379376203744954147411018081895274112225505372108677709855),(499,1139543762471190740),(504,124524082349806706056069180),(506,594279530545272062152991629358),(509,42041764586504533289760104654456971310),(519,12470512451469814947858),(520,12470512453668838203410),(524,316941969902780279295553617942),(527,981902380739747986),(528,1089988771796639890),(534,128658297348290),(559,189339000892804069013171243813656345017623070739251246),(566,990887586271559726),(578,23111934979370856366448691064743766860052770045998),(612,2271899778577775247328590166507564),(614,38690238463189494440624190),(615,34156139364757839647727686),(616,9335079443522806939842),(619,21559669431598707717911546604307116395486924898350),(620,39881586388236554587768927427320315950),(621,4929219815939128162056535067181102),(627,1135030266232520860),(628,12987016787981636993041),(644,3514711),(658,194620672491619),(659,194621209362531),(660,194621209395299),(662,16443654356),(663,133056612294850),(664,16913440980),(690,132505111232617),(695,13282160193960348811304),(697,16108036326),(698,15638249672),(699,16108036296),(706,86441406191733268956790791),(718,316949525209420400981277098001),(719,2596388617443280864051897781444625),(720,13429788193594314162220),(729,1080994218401956012),(730,1135040710988939442),(731,1135039063399170220),(750,4237612590691432268234321509552880140293726237),(758,16443400371),(769,13724936101522781667380),(771,1693417239149863000),(772,1711436585125765173),(773,12987016787981636935697),(790,122106083127613260057755706),(795,37363672510123208625650048770565069033314208374790),(810,233105056022590),(817,14351864145614343323654),(818,103369577440353046023749663),(819,14499438098204019736582),(820,14647012050793696149510),(821,128451098641342737766514699),(822,14942159955973048975366),(823,15089733908562725388294),(824,15089887040847405711394),(825,38690238463189493366849596),(826,3481969),(827,15827882929327587328032),(828,3547451),(829,15237560103419438186538),(830,14315123789751604543522),(831,14499591230488700059682),(833,3350797),(834,3547409),(835,3318037),(836,3449113),(837,3547417),(839,3416349),(840,3547421),(841,3514715),(845,140212952509290287729458251585342568677410),(846,12359868019123581239370),(847,14794739135668052885538),(848,14499591248083033849922),(849,237503102533694),(850,3187043),(851,846779546028261515),(853,3285287),(854,783674167005536279),(855,3186987),(857,1058448728447606830),(858,3350827),(859,13613976375965979590670),(860,3481903),(861,3547439),(863,15385134046661587845146),(864,3186995),(865,11326598117525976858630),(866,3121467),(867,3416379),(868,190773858353214),(869,129207783759915),(871,80273610948709),(872,3187015),(873,13097638698481107927106),(874,14647165200672710262850),(875,14942313105852063088706),(876,711649014735487006),(877,1085464828652666896),(878,42041764588990086066403133253375074504),(879,1035908187906162790),(881,2709868612873859474765908725367481148153389102),(882,1089951383434608754),(884,1080944184179867760),(885,86441110967250403264249873),(886,1914073277308387342),(888,316946806196426601916638249030),(889,2089306092920087586909012038434833),(892,3187027),(895,139104060407965),(897,94905289007684416478355482),(899,73450914529226845351952430),(901,1103452285637951550),(902,139104060407995),(903,3793127546316131452175313281892414),(905,38690127512478284926828570),(909,702641815480746012),(914,198094285153421644000561152017),(915,1053922586415644778),(917,8929287106547042967691),(920,8707854090374763364380),(921,34155733486843123370377230),(922,747772005199160331514836926478),(923,302083665936084429574922018841),(926,2596457951153752811171401891020880),(927,3416427),(928,2974043),(931,2028466290842674116885172300431366),(934,15705358563),(936,13651153631576416993330),(938,316941969755165780562046828561),(939,29319661174409643805589529),(940,15052993570294320398402),(941,3383667),(942,3416435),(943,3449203),(944,7383693401798852567705304695406666),(946,15906209927),(949,2028466291749516060052333485178886),(950,14942313108601580388418),(954,26297162121886493921386510),(955,139100771729562),(956,1540347084392824919),(958,127008761233543),(959,571994192429384540482069487754),(962,1085497268139327633),(963,34156139369260889183813712),(964,4169428084751660744729),(965,129207784259659),(966,2821370972917518276009222572489448064975093806),(967,2842959),(968,104576695632173038821433373),(969,133605830910069),(973,73753441132045579415355603),(976,1026927379682263186),(990,80273610948632),(994,126941933934985621245919277),(1008,1085489020191482032),(1012,2129908054257763068531062230843426),(1025,316950433490434827108150132784),(1042,5131994387722878266622235912691739),(1044,837749804301860922),(1045,539798683541831705747122258066),(1046,8634026588833729331347),(1047,1139531663682043950),(1049,927821796849270862),(1050,14362706006),(1052,981864992377716826),(1054,1008894285783498798),(1057,64080595611984007657504902),(1059,896305464665092210984210620443),(1061,134156727500883),(1063,104877229716373498178519057),(1064,139104597278877),(1065,16912842876),(1101,103915728519214),(1103,9298244509318241714380),(1107,133605831188693),(1110,1134987379708313724),(1163,8264925050529462878257),(1164,13429788191944845393964),(1166,8412692695292954902722),(1167,91276186993368266130579473),(1168,3383655),(1169,3383583),(1170,1035951067181686880),(1171,126458870415449),(1172,131956428636249),(1173,133605831123122),(1174,3449209),(1175,4722834910563380428880),(1176,3088753),(1177,1094503917638443206),(1178,132503030841390),(1179,3088737),(1180,4722834910563111927840),(1181,4722888953758640373792),(1182,199569951375422),(1183,10589007612393806233632),(1184,227057742069822),(1185,16617195862012035674647215093927985158),(1186,209465555976280),(1187,73450914385104509913620614),(1188,576527830298067006),(1189,198094285300995596590237564942),(1190,194072393236542),(1191,38690127670119666456969248),(1192,3088743),(1193,114856697196610189892943964),(1194,3481959),(1195,38690127755701804816072766),(1196,226507986206824),(1197,911200341589540161153097670736),(1198,38690127742188257221935166),(1199,38690127742186056587919408),(1200,3547423),(1201,2515288693821595292415957181939756),(1202,9039999100585275711690),(1203,70126220951341723301773506),(1204,133603280773290),(1205,8855419025868775497821),(1206,235304079278142),(1207,1292603467906924603),(1208,157788509519934),(1209,2482463),(1210,279798327893830694733579763729),(1211,34760011924705548257411097),(1212,39881586388236554587768930726660522030),(1213,128657491705979),(1214,86441553689123015767613454),(1215,91277847263391892245962766),(1216,217903744076348815426325790745),(1217,8965991420966902775942),(1218,195616893917576365164294520846),(1219,708129208743646459652649230361),(1220,8707921645472109117579),(1221,11179006149439151882254),(1222,139104596893867),(1223,1139543212648366288),(1224,9335043381186522202252),(1225,127558852821167),(1226,3121505),(1227,963850593868234838),(1228,12654610566797003505678),(1229,3514721),(1230,3481935),(1231,3514703),(1232,10589007612394074669088),(1233,4868347809887468245895964770418734),(1234,3383643),(1235,12802616901239220863008),(1236,1135026965348048954),(1237,2842939),(1238,37388066919365992943280890228953694239),(1239,3121499),(1240,1008886590141939808),(1241,20771479616325677961960456857401491490),(1242,230906032767038),(1243,9335079445721964413122),(1244,1135039063399211168),(1245,139102986281120),(1246,127005405601962),(1247,94907281323600021660590106),(1248,1630370142498889802),(1249,16980418780),(1250,3449175),(1251,101250452257529610654400529),(1252,38690127512477734566969370),(1253,3383639),(1254,3088727),(1255,316950433490412300313517580317),(1256,35561027454840503578290198560683245582),(1257,103365838479520),(1258,139099966382240),(1259,2892119),(1260,3416445),(1261,3514655),(1262,31435871735624143372337174),(1263,328069590488620563713504306838738380775450),(1264,114852675792886374056296508),(1265,14315123807345938333762),(1266,16980418748),(1267,132503769030816),(1268,133606032556210),(1269,103366643826827),(1270,842260551895662682),(1271,1062978718233223343),(1272,1094504467595583658),(1273,132506654728334),(1274,3383631),(1275,2892111),(1276,316941969755170293510140329998),(1277,3416411),(1278,2842967),(1279,12655015924302934065178),(1280,138549069357086),(1281,2744607),(1282,1292577078822617102),(1283,123155906568222),(1284,139104395567264),(1285,217903743633626957657296519182),(1286,783713756471443502),(1287,102266259619903),(1288,127558852591791),(1289,127005338452110),(1290,1094473126345392158),(1291,1135005522992259102),(1292,15503745190),(1293,8892344067255361183910),(1294,1612350795918393382),(1295,783706608773414958),(1296,8929278060856559296542),(1297,8634085096041432768608),(1298,16309330130),(1299,842269899086741643),(1300,1085497268005273776),(1301,86441406115155032525709329),(1302,38690127512462889884762126),(1303,16107962497),(1304,132505715417264),(1305,708169710968782900759177420846),(1306,963865984279191598),(1307,9298167939323382202461),(1308,129206173802669),(1309,2028448957264014187361744988487686),(1310,3383659),(1311,202868486111320),(1312,12027736550504451858447),(1313,2596428236361126641819263000952846),(1314,226507986108504),(1315,96768634388637),(1316,3121529),(1317,8892357587952331268290),(1318,3088755),(1319,13909394534510933852210),(1320,1134993975368638494),(1321,72846488503903778604712080),(1322,129207784038539),(1323,194072393089112),(1324,1693423836219629656),(1325,12507342888122402275394),(1326,4722875446808048959536),(1327,1139544862318485724),(1328,139100838338653),(1329,3481963),(1330,103915594293390),(1331,109412288167125514036142127),(1332,139104060145781),(1333,139100838338669),(1334,139104597278907),(1335,132506722107501),(1336,1139545411738575036),(1337,71335294344911141176180930),(1338,206724628742232),(1339,1135020363647705166),(1340,206723823435864),(1341,129207784521837),(1342,940873120095352196768440483900),(1343,316949526242573209536849109054),(1344,111225898334040836727767088),(1345,3449191),(1346,8892393619499203035336),(1347,8412710709141372993730),(1348,1693423836420825113),(1349,206724628742248),(1350,15680281961188467228714),(1351,124524082349806706055938108),(1352,133603213492374),(1353,133603213525146),(1354,102815948423322),(1355,1139540462862541013),(1356,873790146729861258),(1357,123706735771694),(1358,123706735804462),(1359,104576695564619044209549341),(1360,71032730812578762887544941),(1361,106390010462029247152390169),(1362,1135039063399170219),(1363,217903744076348815426325790742),(1364,11678351406),(1365,10589007612394074734624),(1366,2596388617443575935372793657638934),(1367,86441406115155582617075737),(1368,133605831098555),(1369,2842911),(1370,4722929499900994060350),(1371,38690127670121866017095712),(1372,21468236359950846040889271164084994269358857011226),(1373,21270122626718475743171330347197128766),(1375,1099011915513651410),(1376,708169710968782907357924933678),(1377,931004360309561246478112915544),(1378,4563973012619284313184678518964270),(1379,13356005721448725102666),(1380,316941969755201819257287737366),(1381,10551947470165694996502),(1382,6420169549223660085275),(1383,104576031414278396255133725),(1384,601709892007776654921781264430),(1385,302089711967283698051882500138),(1386,2596388616234354967852985130106894),(1387,316949525541574411788604399641),(1388,10551803340134145040406),(1389,4722834910562574663705),(1390,2312442308819152052944432278290450),(1391,1135002771461660718),(1392,702640708921843736),(1393,7674746351356409421964),(1394,12765709902292852490266),(1395,2596450515956845183492593700569114),(1396,132503701921952),(1397,3023201),(1398,134156727894203),(1399,1139514621251797055),(1400,316941969755170293510409076768),(1401,6936777508116310212654),(1402,111225898334040836727963728),(1403,8707854090374294167598),(1404,1067482315981070382),(1405,217903744076348815426325757966),(1406,2596388616234354967852985130106902),(1407,111225898279994892219064399),(1408,1094473127419953215),(1409,316941969865886777402829570077),(1412,783679664563691551),(1413,8855477612254001168582),(1415,12987084341976315985945),(1416,108207716328588270105051182),(1417,9298253513218558951634),(1423,560824556441028557127091021211822902050862),(1427,106390194929469984315007005),(1430,73753182643374838283722798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1305387,get4 s1305387 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1305387 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x252223ac3cb0281 0x1b543a487610bb6 0x1cfc1b18a7f0806 0x17422d6c62303aa) (w 0x1d862d1874984ce 0xf343ce85ad10d2 0x142c1de83c5077e 0x215c431896d1336)) (q (w 0x188c23a886b10de 0xf3436d85d09083 0x214420491b877a 0x216437885b10c2) (w 0x21a41b185230af9 0x51a420c5930b46 0x21642f8861010a 0xe9c1d185231481))) (q (q (w 0x168c43483630afa 0xbcc2c9848510d6 0x7544b6873f133e 0x141c35086e10c46) (w 0x119c42b88630956 0xc220a3c46308b6 0x1934179c4df09c2 0x60c3f182cb09bf)) (q (w 0x2102283c86510b2 0x137c3f148418c46 0x219442c8111025e 0x29061fe848a89bf) (w 0xff42c583590915 0x21255ec0b10a56 0x25b2042c86107a6 0xc0c23c4b058c46)))) (q (q (q (w 0x266c582845f160f 0x218422a83cb0a16 0x2964433445f90d6 0x10cc23884db161b) (w 0x189c42a88690162 0x2c14436845f0c56 0x142c390899b125a 0x21ac1e5845510de)) (q (w 0x1e34242443390c2 0x216c435886108aa 0x2cb421e83e688bf 0x21842eb845f0b26) (w 0x2c1c1fd443d894e 0x2184219843d10da 0x142a1fdc86f10b6 0x10ce582899b1236))) (q (q (w 0x2aa221ec43b152d 0x2af4542445f8b5e 0x994554447190ca 0x117c21e8478890b) (w 0x217c04283fb10de 0xa461488492810b 0x142c1e283bf0b59 0x16b62b6861087f7)) (q (w 0x178430885630a49 0x1cb42d681b904fa 0x27842cd85990dae 0x276423384630c72) (w 0x75423a875f125a 0x18e22cdc5fb136a 0x17ec2cd85ad8b2a 0x166e0ea89d9095a))))) (q (q (q (q (w 0x11ec282839b0109 0x218c42b88230b36 0x5f41e985128f1b 0x2c1e1e98474952f) (w 0xb7a0a3c14710dd 0x164c2e3824d0596 0x195433a85d707ce 0x266c54b878d05fe)) (q (w 0x1f8c25383cb160a 0x166c4378b07095e 0x166e43188571046 0x1e3619085710ab1) (w 0x10ce43785a30865 0x183c31c856114dd 0x26d449684330bf6 0x142c1de81d513b2))) (q (q (w 0xfea219cb051336 0xf4c2198869156a 0x215c4318b051336 0xb7a1fdc59b10d6) (w 0x1f8c165843384ce 0x5f40c8818d0f3a 0xfec256814694df 0xf340cd879c828f)) (q (w 0x1e34042817d0a26 0x168c420852f10ce 0x11ec282839b10b2 0x2c144cd886f0bae) (w 0x2a5e17f83e69083 0x29bc58ac91b0a25 0x21bc4208b178f7e 0x21a2420cb051336)))) (q (q (q (w 0x215c2c985a30c6e 0x5f458a46379046 0x1d6431b8a97010a 0x112c2248315061a) (w 0x1cfc420885d080e 0x75428486931336 0xe6c42b8863160a 0x129c2eb847b0a0a)) (q (w 0x12bc3f184a90956 0x21ac1fd84ad10de 0x29ca042c1470b36 0x14ac3c6414785fa) (w 0x166e064840e87f7 0x18de2e8834f0b9d 0x122a1fdc3fb00a9 0x2af22cdcae50b36))) (q (q (w 0x11ec42c852b028e 0x210613385d28f1b 0x14a41ce854d0ac2 0x1e7437d872d0b36) (w 0xefc1e682f70dae 0x18e428585ff077a 0x2a0c4fd89d91336 0xccc4da81d512da)) (q (w 0xfec02a886f10ce 0x215c43185790b46 0xfee2c9844310da 0x21bc2cdca6f0f7d) (w 0x2b74214863914df 0x142c06483c5077e 0x27ec4ec899b0922 0x29fc0ea896d156e)))))) (q (q (q (q (q (w 0x164c1fd886906c6 0xfee221885710c6 0x266c28583bd08e1 0xfec0ea896d13f6) (w 0x21ac042886d07a6 0x99c31b4471960e 0x266c28583cd0f3a 0x21ac1fd847112da)) (q (w 0x11c604283d3160e 0x10a430785610f09 0xefc1e68add0f3a 0x142c06483bd078a) (w 0x24b44fd899b0922 0x29fc4da81d512da 0xfec238886906c6 0x21442b88630886))) (q (q (w 0xfee583886b07a6 0xeaa238c52b1625 0x1d1c33184910086 0x14a422685530042) (w 0xefc36b89e30e5a 0x27ec4cf899b0a16 0x7544b689c51506 0x2aec1ff8409136a)) (q (w 0x11c443387858626 0x168c02a82ff0666 0x215c43188650af2 0x21ac042886d1046) (w 0x217455d83fd160e 0xeaa54bc3d307f6 0x2af618a844d003a 0x1241e283bf0ed6)))) (q (q (q (w 0x266c24885810a16 0x27144fd873f133e 0xd8c4da81d512da 0x218c2c98a9710d2) (w 0xfec42e8abb1046 0x14ac4334a9787a6 0xbf41998a730f0a 0x218c42c85790162)) (q (w 0x11ec1cd882310ae 0x1e1655d83fd10da 0xeac2c183130a4d 0x2af433180430092) (w 0xefc36b89e30e5a 0x266c248850b078a 0x27144fd873f133e 0xd8c4da81d512da))) (q (q (w 0xffc54b878510d2 0xfec42e8abb0812 0x214411885710c6 0x14ac2c5404987a6) (w 0x181420985ee810b 0x1e162fc885087f7 0x1f8c253886f1292 0xf4c02484ad095e)) (q (w 0x21461668aa88093 0xeaa54bc5a91551 0x1d6433783670102 0x2c2428983c5077e) (w 0x21a427d880501ea 0x208c42b88630b46 0x74c00d81c29577 0x159c1a183a90aa2))))) (q (q (q (q (w 0x218c35582f7078a 0x104200dca8310ae 0x12fc00d86fb156a 0x267c42f8abb10de) (w 0x31c213896d1336 0x26d44e28449089a 0xdfc1d143438626 0x12141f946ab8706)) (q (w 0xbfc18185cd0b9e 0x17e4307856107ce 0x1b6c2ea43e78c8e 0x19ba242c3bd079a) (w 0xea41d18047003a 0x112406384850db7 0x21741898a35089a 0x159c3ac88571046))) (q (q (w 0x21bc2fd860f0ac2 0x1bec20885d707ce 0x31c1a186ab0036 0x267c224844d084e) (w 0x26d44b689c5125a 0xe6c42b88630626 0x217425380490a0a 0x180c4a4401b946a)) (q (w 0x1d8c30a856f036e 0x24b435086d70e76 0x1de449941b7936a 0xbfc2b8889f08e2) (w 0x31c208434385fa 0xe74242c449089a 0xd0c02a88690afa 0x219c432886d0a4e)))) (q (q (q (w 0x1be455a83bd0b26 0x12ec36b89e30e5a 0xf141df845f10de 0x2174024885710c6) (w 0x26d44e2801b146a 0x20121a1c1d50e7e 0x15be079856789f6 0x1b6a301c4311291)) (q (w 0xc34224844d0816 0x131438b87190daa 0x266c2cd85128817 0x29e42ac459b92da) (w 0x1c6629088670d57 0x1bf20aec15d0acd 0x113406384110db6 0x5bc2b3473b8892))) (q (q (w 0x14ac434857d0742 0x111c2088ac30192 0x24b4351896107fa 0x217c0ea873f136a) (w 0x24ca208c30b10da 0x15f22b3c0550ae2 0x19bc2b3886906ce 0x149c208844b0ade)) (q (w 0x1d644f1872d0df2 0xc2c18683150dae 0x215c431886d0e76 0x2714433885f1046) (w 0x267c0ea873f136a 0x12ec55a859312da 0xd0c2cd886f097e 0x6c51a885d0092))))))) (q (q (q (q (q (q (w 0x159c2be88688687 0x149c242830b073a 0x1b5c4f1872d0df2 0x219c42b8863078a) (w 0x1cea2cdc86d0b26 0x19ba3b1c3c5061a 0x21443483670ade 0x112c0ae83a706b2)) (q (w 0x144c4a486330822 0x149c24283151236 0x278c0db872d0df2 0x16e443186d70eb2) (w 0x217c436899b10ce 0x27144b6899f0ec6 0x6de42b8823136a 0x12fc437870b0c8d))) (q (q (w 0x21ba0dbc4a7036e 0x6dc2eb83e7156a 0x129c02485050736 0x24b400d8a3510ba) (w 0x1cc200dc343136a 0xd0c00d84bd0976 0x85c554401b894e 0x6de2d1864d13e2)) (q (w 0xbda1a1ca5b0909 0xff437d80b10666 0x215c4318449090a 0x105405842f790da) (w 0x104643288590612 0x21ba242c323143d 0xf9c3b8899b162e 0x14141cd886f0b46)))) (q (q (q (w 0x183a2b7ca35094e 0x24ca323c5c10c66 0x2ad443682f70616 0xbde43389b5138a) (w 0x82c0dc860903d5 0x149c4bc857f06ce 0x21a42ca85c7156a 0x1cfc411886305ee)) (q (w 0x195433a81d513b2 0x1ac42b1872d10d6 0x15b42b586d50dae 0x12fc25d86470ac2) (w 0x26d4496885710c6 0x21ac1e586550cea 0xbde0c687be8417 0x208c42b88630816))) (q (q (w 0x129c54b8af68817 0x1aaa304c86f1292 0x21b439d852b0616 0x271441188570c12) (w 0x25b44cf89b5125a 0x6c105886b0796 0x1826024885d146a 0x15f40ae85db0895)) (q (w 0x102c1c3837f074e 0x26d44e2885f1292 0x144c4cf81d50e7e 0x102e1e5896d1336) (w 0x131636a87170989 0x191e42b886305ee 0x148422583fd0bdd 0xdfc1d3857d02ba))))) (q (q (q (q (w 0x25242fc8647070e 0x21a4205886d0ec6 0x208c42b88670c12 0x75439f89b5138a) (w 0x25b44cd8513133e 0x6c105886b0796 0x12442f885d146a 0x11242ed873a82bb)) (q (w 0x1514189860700c6 0x124411885702ba 0x27141e58a3510ba 0x25b44cf89b5125a) (w 0x28d4301801b10d6 0x57658485128037 0x12442f84f70035 0x17241c382128037))) (q (q (w 0x29ba105c5630b82 0x11d44358ab7156a 0xdbc20842138036 0x24cc2b38571010a) (w 0x16405c879c86ff 0x287c1e6817d00a6 0xd14191850b0a1e 0x271402a87210696)) (q (w 0x126c22480850b22 0xc2c29583fd083a 0x17fc2cd87488173 0x21ac42e80491292) (w 0x26d44e2821308ea 0xefc1de81d50e7e 0x266c28583cd0f3a 0xd0a1a5c01b12da)))) (q (q (q (w 0xd2c18989490bfe 0x2174024885710c6 0xf144da89c50426 0x25b44cd850b077e) (w 0x21ac55b8a6f0036 0x217c27b801b08ea 0xbfc058401b8092 0x2a4a024c86508e2)) (q (w 0x17ec2d6421380c2 0xd2e17b87e28687 0x246a00dc3d30035 0x18642b7440b8b46) (w 0x6c436862110d2 0x15be359858e88e3 0x1c8449683e7092e 0x168c20584710a16))) (q (q (w 0x21bc51a85050736 0x21a431288550c32 0xf9e00d886d0c42 0x24b422585d90c25) (w 0x144c38e87211396 0x1efc1e580ef030e 0x28d442e83e710d6 0x13ec402801b10da)) (q (w 0x154100848487cf 0x102e29580850b22 0xdbc1ba84850821 0x187c20e88550816) (w 0xdfc0db886f0092 0x86c17e85b6836f 0x14ac042859100aa 0x287c191877c8817)))))) (q (q (q (q (q (w 0xdbc1ba841108e3 0x14ac024841d0816 0x104600d83e7036e 0x24ca242c5f90be1) (w 0x9dc238459b8ac2 0x17425244718a56 0x11c40028ad106ea 0x176629580b10bee)) (q (w 0x11242e0830b0b35 0x1c7439189cb0cea 0x60c4c887e28b37 0x14c2cd851302fa) (w 0x16442c985a90406 0xff424f84a1010a 0x14ac27d88050bb2 0x14ac55840538796))) (q (q (w 0x164c2cd815c8bb3 0x17641fe849f010a 0xf2c02984fb100a 0x6c0db886b0822) (w 0x14e1f38a3510ba 0x2e404285670815 0x28d442e80490936 0xd242ad415d894e)) (q (w 0xdd423841b78abe 0x17dc2f78641010a 0x14ac42c886509a2 0x21ac1e587868693) (w 0x24cc1bf85930ac2 0xd2424d80b9010a 0x217402984a702ba 0x812029c3e7146a)))) (q (q (q (w 0x128c32682ab0586 0x5a205cc379071e 0x2a443b980e712c2 0x4ec50f81cd0c26) (w 0x17e405c84a50216 0x201413a8b090be6 0x186c437839b09f6 0x14c434862910aa)) (q (w 0x2e600d8a3507ce 0x2e409e82130949 0x14c434862910aa 0x2aa205cc01b07ce) (w 0x4f613a82a70586 0x57632585eb054d 0xf9c05c84a10279 0x18a442a861b10de))) (q (q (w 0x2e600d805310d2 0xa9a09ec2750be5 0x84e13a85f30c86 0x18a442a83e70932) (w 0x21a430d886f0172 0x1dda1a4c01b00a6 0xd2424e837f84ea 0x18a443788550172)) (q (w 0x6c02988690c36 0x226c31b405387ce 0xf2c43585a30c9a 0x20417a836a8173) (w 0x42c0b5873b0dce 0x25844fa89cb0db6 0x1ca438e80f3094a 0x2bc42898ac906b2))))) (q (q (q (q (w 0xd2605c8b0908f6 0x21a405884fb100a 0x215430f862910de 0xc4c2eb882310ae) (w 0xd24298436b90ce 0x10b42bc80b105fe 0x216413a8ab10be6 0xc4c2eb882310ae)) (q (w 0xf9c029836b10ce 0x201400d885d146a 0x10a4303434989f6 0x272c496873b0892) (w 0x142c38e872113ea 0xa9a1b5c3130796 0x17cc276803b0262 0x2c413a82fd05fe))) (q (q (w 0x186c30f886910aa 0x24d431b403b90de 0x104631488690b46 0x215201dc5050075) (w 0xec26884110426 0x129c1b5886b0932 0x215c43288590692 0x11ec51a801b1046)) (q (w 0x14c43383e70bae 0x130c593403b90ba 0x4c409c87e3100a 0x144c1de85cc8427) (w 0x2c442a68b090ac2 0xaac2f885210b0e 0x201443382750a62 0x21a442a821309f6)))) (q (q (q (w 0x1054437861b0c3e 0x1c84382895507ce 0xec1fe8449138a 0x219c1898a350036) (w 0x297a109c85d00a6 0x17021a4c5a312ca 0xf2c2b1852114f6 0x219c1a4886b1622)) (q (w 0x215415f815c8693 0x12841a488690c52 0x25541f38213093e 0xff422487050cea) (w 0xc4c51a801b0076 0x125442e805310ce 0x1a6c433403b8076 0x576371870680a7))) (q (q (w 0x1c841d184830a15 0x112438289c5133a 0x148429580528427 0x218c42c8a730632) (w 0x217c1cd882310ae 0x2c417e80b9152e 0x179c0a3870680a7 0x2e642c85a314be)) (q (w 0x29cc20f85a90025 0x14ac1fa82fd05fe 0xf2c109831310ce 0x14c1fe80b910d6) (w 0x21741cd886510b2 0x21b43158855146a 0x21a430e886f0c46 0x6c01d885f0c4e)))))))) (q (q (q (q (q (q (q (w 0x2141c68a7280a7 0x17a432440b98a56 0x29cc1628127054e 0x51e17e82ff09ca) (w 0xe6c42c85a302ba 0x15620aec85f0a0a 0x251c2c388670646 0xaa415385610ac6)) (q (w 0x164c32281270f0e 0xbf417f814709ca 0x142c38e89cb06e2 0x140c0ae886b0796) (w 0x21bc4348053094e 0x1874313885510da 0xec42f862b0c46 0xe6c42c885d146a))) (q (q (w 0x24ba01dc01b0a0a 0xf2c1e980538ac6 0xd444c7414790d6 0xf2c029415d869a) (w 0xea109c86b10ce 0x28fc105434989ee 0x14e2b180530952 0x1bc4294835b0da5)) (q (w 0x82e1e58563099e 0x1f12029c3d300a5 0xd3658889191506 0x21642958a9714e5) (w 0x14c433436b85fa 0x1c32029c33306d6 0x15438643718b46 0x21ac1e5805310de)))) (q (q (q (w 0xe6c42b886306e2 0x1874437862b10aa 0x188c436862710d2 0x14e00d834910be) (w 0x1c1c20986dd0611 0x168c43288590162 0xfd609682a887cf 0x14a41a644118402)) (q (w 0x82c36b872d0e96 0x158c233846306f6 0x104c43382130612 0x219442c80b109b6) (w 0x215430e885710c6 0x21b431388690c56 0x82e43583cb0c46 0x1232109c2c50821))) (q (q (w 0x248c4d2816b0742 0x219c1e5837b163e 0x104c05c886b0612 0x82c28384df07fa) (w 0x2164058805507ce 0x18ac42a839b10ca 0x1874437862310da 0xd2442f862710d2)) (q (w 0x201402984a70036 0x15ba01dc03b09fe 0xbf42d1821306ee 0xdac43384a7028e) (w 0x21bc1cd862310da 0x141417e84e50c3a 0x21a4029803b05fe 0x217c31588550c4e))))) (q (q (q (q (w 0x218200dc01b0692 0x14e00d803b89de 0x1560ca819d1009 0x51e22a8ad70f7d) (w 0x1d1c18980f5089d 0x178c249852504da 0x27143af89fb0bbe 0x1b5c39689b503aa)) (q (w 0x47455c84b50962 0xe4c40282fd0666 0x215c431885909ea 0x17ec2bc839b1046) (w 0x217442f840710de 0x21b4029801b10c2 0x47427a8804832b 0x217c20383630926))) (q (q (w 0x21a40ea89fb00a6 0x217400d8861032a 0x18a0cac85510da 0x4a031c8670626) (w 0x124539841f0b4a 0xbf443288590a56 0x1154332419d85fe 0x2184519851e8417)) (q (w 0x16143b542138036 0x1244247835b06ca 0x82c10984a704db 0x7544b089c513f6) (w 0x219c18986a3136a 0x13d4402811d033a 0x21741cd882310c6 0x14c42f833310aa)))) (q (q (q (w 0xbfc43288591496 0x6c4308195029e 0xd261fe8b128427 0x15c408e842d0926) (w 0x27ec27a889f100a 0x84c434836303aa 0x215443288591496 0x6540a782ff05fa)) (q (w 0x14c42f801b10c2 0x1241ac8a408427 0xd6c3b6434d8816 0x2c4c1fe84490916) (w 0xc4c29085290e5a 0x15e41a6886700c6 0x217442b886310ca 0x6540a782ff0bae))) (q (q (w 0x14c42f801b10c2 0x7544fd89b5138a 0x211c248436b8426 0x21a426c83630b2a) (w 0x217c42a886f06d6 0x75439f89fb00a6 0x107a1b5c21310d6 0x1241bdc377001a)) (q (w 0x15e429480630816 0xbf42eb885d0736 0x1b5c396821305fe 0x12d442b88630962) (w 0x14c42f886f06d6 0x21840ca814f0666 0x14841a440498036 0xd8c56384930693)))))) (q (q (q (q (q (w 0x1244028869023a 0x7544fd873f09ea 0x14c42f821310d6 0x21540ca814f05fe) (w 0x21bc00d886110ca 0x656253870e8093 0xe92109c4ef0725 0x101c00d886100aa)) (q (w 0x3d43a3405590ba 0x1540ca851e86d7 0x101c10983eb028e 0x13d4277880510be) (w 0x21bc1cd886d0bf6 0x6c430804910ba 0x51e189844880ab 0x1ec0cac0ef1459))) (q (q (w 0xff413a85b48727 0xdaa1d2c85d0892 0x123c227848b022e 0x18344a985cc86d7) (w 0x2c4c290854d0ac2 0xe9422b836b07fa 0x82c560851f094e 0x271454189fb13b2)) (q (w 0x1a8c4da81d512c2 0x218c43288670626 0x12442e886f1046 0x53c1f5833305fe) (w 0x217c27a880500aa 0xdae00d886109de 0xdac2b8819d113d 0x53c17e83eb09de)))) (q (q (q (w 0x6c430839b00aa 0x67622a8ab480ab 0x219a1b5c0db1059 0xd2456343a59266) (w 0x75439f836314fe 0x17ec203870e8693 0x156426b886687cf 0xef41a783451372)) (q (w 0x177c0ce85210a3e 0x21ac43785fb080e 0xbf442f89b50ebe 0x14843a38ac6833b) (w 0x15641ff840910d2 0x3bc433844b1266 0x82c3df8313062a 0x218c22a834706a2))) (q (q (w 0x21a2214c3331046 0xea41b18313074a 0xd143ce807b074e 0xd161de83ed069e) (w 0x67443684290a3e 0x26d44e2885d10de 0x25b44cf81d50e7e 0xe6c109805510d6)) (q (w 0x13bc42f84f5100a 0x170a0cec01b10c2 0x18c2b185211542 0xd24434834d10ce) (w 0xf9c16f886d049a 0x21640ce84a701be 0x12442e886f10ca 0x195433a81d513f6))))) (q (q (q (q (w 0x13bc42f805510d6 0x218410982ff05fa 0x217c560839b0036 0x2184351896109de) (w 0x2a72024c85d0036 0x218443780490c3a 0x7dc15440498036 0x1702031c2bb00ab)) (q (w 0x84e1e0819d8b32 0x6c43084f10091 0xd2631289408093 0x11541a6c6ad0895) (w 0x1374566848e874b 0x2c14349882f094e 0x101c27a88050092 0x217c31184f110ba))) (q (q (w 0x21b400d886109de 0xf040be83e48783 0x201442f84070c46 0x13c427a84ef10ba) (w 0x2184411886310da 0x24cc58643c18036 0x21ac4da892d0782 0x24b4545864887cb)) (q (w 0x172413487530b52 0xf9e06f82df049a 0x219c18a85210a99 0x1e343a3858b0ac2) (w 0x10241ac85a3131e 0x123c248886907fe 0x13743f18111159e 0xe6c4118863094e)))) (q (q (q (w 0x2014278885d0666 0xfac277885f09ea 0x1c642be43ed829e 0x21a4189859306c6) (w 0xd440ae820b0b9a 0xfb428f8455068e 0x2a0c49689fb0e7e 0x21744da81d5138a)) (q (w 0x217c27a880509e2 0xf040a783eb09de 0xfae024801b10c2 0x18ac42a8ae91551) (w 0x2184277885f07d6 0xd140a743eb8036 0x46c040816e868b 0x21a42be85970ed6))) (q (q (w 0xc541f287190e8e 0xffc20484470626 0xd1c1a883a50416 0xccc411886308aa) (w 0x201442e83c1029e 0x2714277885f09ea 0x75439f89b5125a 0xfac435896d13b6)) (q (w 0xe9600d886109e2 0x13743f1811104d9 0xd141d2851f094e 0x25b44fd899d13b6) (w 0x208c43181d50caa 0xf040a783330092 0x13d440284f110ba 0x6c43084ef10be))))))) (q (q (q (q (q (q (w 0x27d43a7895a84db 0x12121a2c3bd068a 0x9d42a686070a42 0x1c144e589550ece) (w 0x219c2b183130416 0x11541a383511266 0xd1428f420b829e 0x17c413c841e868b)) (q (w 0x2e429586410bde 0x1e741e783e684f3 0x98455443a590d6 0x158c06f82df074a) (w 0x82c1a2827910ce 0x18ac313885510d2 0x217c1f5886b04da 0x13d4277885d100a))) (q (q (w 0x1241cd885909e2 0xf040a782ff05fa 0x2b14024c01b10c2 0x13bc42f84f110ba) (w 0xe9a06fc01b10c2 0x24b4561420b9406 0x2abc43386970a56 0xff4244830b0626)) (q (w 0x5f41e0844b089a 0x118431388690092 0x2b340b4426d81de 0x9b43848961033e) (w 0x13d440287bf01de 0x6c430805310be 0x2a6c06f804902fa 0x2a9200dc01b10c2)))) (q (q (q (w 0x1262c58591072a 0x18fa029c67712d9 0x130c1598511132a 0x9b613d828881bf) (w 0x9e621d83911239 0x9ee2d48a390c99 0x2be057810302d9 0x40e2d482c30c99)) (q (w 0xd164da875f0bbd 0xa221d2c5610ab1 0xff422943c184e6 0x16a4166864c87cb) (w 0xbfc18180b487cf 0x7a4206866e87d7 0xc643ac88550522 0x215c43184ab0952))) (q (q (w 0x15f42c985831046 0x100c0b141e98c46 0x12bc1f387e282c7 0x101c0a34291894e) (w 0xfb620e85f6828f 0x2bd2201c275054d 0xff409e44298796 0x16bc324445790aa)) (q (w 0x120e3cd85ee88e3 0x80a242c2b30bb9 0x23450f448d8436 0x16a4324408d8126) (w 0x169413285d08127 0x127657585c68937 0x112c22480230635 0x127e49b850e8637))))) (q (q (q (q (w 0x1392251c2c91551 0x12240b444cf85fe 0x1a4c24844898896 0xf741ef44d792da) (w 0x57421e830887bb 0x64c16f415d8b46 0x10f62fc85f287bf 0x2ada26cc38d150d)) (q (w 0x13f44368a350c46 0x6c42d84f910be 0x29d4315845689b7 0x6c42d84f910be) (w 0x272c4968ab7069a 0x2174287871d0e42 0x13f426d8501100a 0x13f451a801b10b6))) (q (q (w 0xd36430801b10b6 0x42c097811d15e5 0x2014584834c88af 0x218400d885b0a02) (w 0x17045758512869b 0x137e22d851289b7 0x21bc25684f910bd 0x6c42d8861069a)) (q (w 0x2154139845689db 0x25c402816b12fa 0xdcc101409780ea 0xa4418c858b0b1a) (w 0x13f442e43198b46 0x2c2a22bc01b10b6 0x232283c55906a2 0x1b4418d408d812e)))) (q (q (q (w 0xce430a409793c6 0x272c4968449012e 0x215c431871d0e42 0xc6e2a284a90956) (w 0x14943ae87850bbd 0x278c04b86a50e02 0x21ac18d851307aa 0x129c00d885710c6)) (q (w 0x1f8c31184a90956 0x101c430834d095e 0x15e442f886d08ae 0x1bfa18dc54509da) (w 0x1f8c253831b0b46 0x217c430834d095e 0x46c337431b89da 0x140424988050186))) (q (q (w 0x1d6404683bb06b2 0xf543ce80230616 0x13a42258449077a 0x276c28486930a26) (w 0x21ac4a0896d0e3a 0x218c18d83410632 0x6c42d882310ae 0x188c25484ab09da)) (q (w 0x115c2038861069a 0x25a046c85f10da 0x1c74284851307aa 0x218c435894112da) (w 0x193218cc01b10ae 0x1f8c253885108be 0x151418c831b895e 0x188c25484ab09da)))))) (q (q (q (q (q (w 0x115c2038861069a 0x19ba19cc85f10da 0x3143ac81e906d2 0x11242f280230622) (w 0x1a4c39f875d0896 0x148c4b681d50a12 0x234434833910ce 0x13b4411885710c6)) (q (w 0x21841a684a90956 0x21b422b84070c46 0x115c2218a3510be 0x6c42d84f910c2) (w 0x217c1488aa88047 0x236430834d09da 0x11435285270b05 0x3d41ea876b13c6))) (q (q (w 0x1cfc0b0816b0a26 0x11f424089db1336 0x21ac18c896d03aa 0x175c411885710c6) (w 0xd3425484ab0046 0x2174434862710c2 0x216c280880509fa 0x117c2e640458036)) (q (w 0x151418d8044818b 0x116430834d09da 0x21520f4c5f91345 0x17c4156812f137e) (w 0x4be253864b065e 0x7a430785610189 0x144c1de812f0bf2 0x7544cd892d0d8e)))) (q (q (q (w 0x114216896d136a 0x216c42c8501100a 0xd3401184ed0036 0x234434862710c2) (w 0x13f451a402390be 0x6c42d88610046 0x11618185b28047 0xf642748aeb0b91)) (q (w 0x216c27c8022811b 0x101c22540238036 0x4be2038448818b 0x8c276817d105d) (w 0xa9a011c34d094e 0x101c57d41e99306 0x27f4227429181de 0x26ac14c43118916))) (q (q (w 0xc6e4968a588633 0x6c42d84f30045 0x8e251864c8037 0xb7a19cc6790531) (w 0x195c236434d8946 0x6c1d685150a36 0xeee1108648875b 0x53c379857110cd)) (q (w 0x21b407784610222 0xf1c3df879d0fc6 0x21ac0be81a1033e 0x2174279885b0cba) (w 0x217c27a880509e2 0x6c32f886109de 0x128c49a82de87ab 0x21ac32b886f07aa))))) (q (q (q (q (w 0x1f8a1eac01b0cba 0xb7c4ef82cb0302 0xfbc2e588250f3a 0x219442c851f1496) (w 0xd8c27a8805075a 0x21bc0118af910d2 0x217c32e886b0cae 0x2184279885b09de)) (q (w 0x1572216c01b0cbe 0xd5c433803d0052 0x21b41858313029e 0x14740d083c7135a) (w 0x2be44348363085a 0x195c43783ad0046 0x13c442e84f310b6 0x13bc42f84f5100a))) (q (q (w 0xf5400d865f10c2 0x6044278ace8047 0x1f8c434879d0222 0x145c26e898f1082) (w 0x217c1ea8023094e 0x13d4277885b100a 0x2184437886b09e6 0x6c32f86570cba)) (q (w 0x8e580886c8037 0xa61ec849d09d1 0x1f8c15e84fb141d 0x53e25684c310be) (w 0x177c2f0840504dd 0x19f439786c10a4a 0x1e721d6c9b30ce2 0x182c1e3caa904c2)))) (q (q (q (w 0xb1c55443d58f7e 0x10b64a289e0880b 0x7aa227c6510bf6 0x25a1b0c57f06c2) (w 0x140442e8b011096 0xf2c1e8885b09fa 0x18042ff89b30b8e 0x158c2b6856b0bf2)) (q (w 0x19d449686150c26 0x1c7439187211396 0x1944411885710c6 0x16ec30a40978036) (w 0x12fc31f44578c7e 0x26cc36687590572 0x17fc104869f0ce2 0x2aa42b6856b0c02))) (q (q (w 0x276449686150c26 0x13a4169871f0e42 0x66c0c9879d100a 0x208c42b8863028a) (w 0x5f400d86530ca2 0x18042ff89b28573 0x15b42b583ac88bf 0x181c15b82b50566)) (q (w 0x27841a186390c1e 0x1d6c32986510bf6 0x24b438f89d90e3a 0x15b430a43ad8e42) (w 0xd84434446d8ca2 0x19c1c483590816 0x44c247406784aa 0x17ec04b886c84ab))))))))) (q (q (q (q (q (q (q (q (w 0x1944390892d0c26 0xf641e340978036 0x93404b850b06c3 0xe2600d865105be) (w 0x25c4ec892d08ad 0x194c328871f0e42 0xbdc28743c78036 0xab420287e3078e)) (q (w 0xbde00d86510712 0xb7c126809707a9 0x21ac00d82f7029e 0x149c033414f87a6) (w 0x1cbc3ac86bd0d5e 0x19c433f867d10ce 0x158c2b585bf0bfe 0x184c43681d70b76))) (q (q (w 0xacc1d682b50c2a 0x1f8c51e892d0422 0x1c743918721012e 0x218c28783c70572) (w 0x194c328882310ae 0x5f4437886b0036 0x19e4378861029e 0x19c26182b90fc5)) (q (w 0x21bc430814f10d6 0x19e43087bf08d2 0xaaa04bc1fb0551 0x27d41d4414f83fa) (w 0xae6295859083af 0x18fa17bc25d0491 0x15b44d943898566 0x186c53e43c78ad6)))) (q (q (q (w 0xed631583b487a7 0xaa21c2c3850b41 0x12bc57343d58262 0xe9629083a48817) (w 0x91a22bc0910491 0x101c4ff449d84b6 0x3bc505412f825e 0x16341c7837689db)) (q (w 0x27dc1d345178b22 0x11cc17f84768a4b 0x11de1308a4688e7 0x159e30a89510aa1) (w 0x15be05f835515c5 0x19ca2c2c60d0c71 0x35c15245878ca6 0x4440b545998552))) (q (q (w 0x16d60c787dc8b37 0xf4a2dfc2b30fb9 0x172e15987030d8a 0x1ada12dc25b1451) (w 0x6ca2ecca8103ca 0x24b430841b381a6 0x6c40d7824a8bb7 0x1644246858a8bbb)) (q (w 0x19241ca84e4891b 0x1abc33e45e78c96 0x180e3ae85e28bd3 0x1826016802f0abd) (w 0x18ea322c273039d 0x11a421646479492 0x16c4326442d8bf6 0x19ce114800e8ccb))))) (q (q (q (q (w 0x1a6e33386a90389 0xe3e2c6838f0b21 0x1a7e03e80870f31 0x1a7c40680790f45) (w 0x1aae18983a88d3f 0x136a356c3cf0b91 0x28b226dc6610796 0x149428946af810e)) (q (w 0x1faa358c6610796 0x1ace43a880d021e 0x221440e810f0ff5 0x1af6261850e8d6f) (w 0xeaa360c5a50b19 0x1b1645e89050626 0x1242366c66115fd 0x194c32884af134e))) (q (q (w 0xb540ac80228da7 0x3c00486e48047 0x95c00446dd91fe 0x1b9612b86dc8dc7) (w 0x81a373c2570f41 0x20a2378c245042e 0x1be643f800f0012 0x194c248878f074d)) (q (w 0x6c40d782448dff 0x1c060df800f0012 0x91c12280571531 0x1c1e2038ae68e0b) (w 0x1c1237cc0130df1 0x4c38047098b32 0x1c2638482a88e03 0x205c387c70103de)))) (q (q (q (w 0x3c36c47199016 0x205c00988170012 0x192421f852c8e63 0x18423b1c64d0e93) (w 0x2884528876d949e 0x19441358275103e 0x191c30847778ca6 0x207a323c6530ca2)) (q (w 0x1de62fc8a510be2 0x1ddc15282ad0c8e 0x158c40d88210b2a 0x91414082a28eef) (w 0x17c449585308efb 0xd8c1e686d28f0b 0x184a3c6c1130da7 0x85c153478f893e))) (q (q (w 0xd8c0bc479b8556 0xcaa0bcc651079a 0x19dc3b847c5836e 0x16a43a481028cef) (w 0x29c429647498586 0x20b62d7825a904b 0xaa2417c5a90b19 0xcb2423c1ef14ca)) (q (w 0xf6445e4825904a 0x12bc3ff484f879a 0x4cc4d84851895a 0x28a244dc87b026a) (w 0x102a48cc1bd0b4a 0x1eda205c6530ca2 0x11a43e5491b88d2 0x1b4e3698868923b)))))) (q (q (q (q (q (w 0x27e2497ca4b0ba5 0x102a4a2c651079a 0x1efc43084690226 0x251e168885f0fc6) (w 0x25460c883d90f11 0x1f9233dc67b0e39 0x149a4a9c87b095e 0xe8a4adc6710e5e)) (q (w 0x26c00b43a386c6 0x1c424b2c0a1012a 0x1b4c43046ed8dda 0x1e7442f885b0fc6) (w 0x194c34e83aa8da7 0x25e60fa82a88d3b 0x21443f784c311c5 0x265653b88be9323))) (q (q (w 0x268e3da85fb0f65 0x1e3a4d3c5fb11c1 0x11a42fd89ab8ca2 0x21b425c844e935b) (w 0x1242227c7e310de 0xaa2376c6530dda 0x1daa4dcc2df042a 0x16ca4efc36506b6)) (q (w 0x17e442545b3872a 0xbf417f84ea93c3 0x27de4c88a3689d7 0x147a4fec461101d) (w 0x16cc32544eb89d6 0xafc16f45b38c92 0x13bc278841e93ff 0x11a40c880289417)))) (q (q (q (w 0xac01882489467 0x26dc26884e48063 0x28d621f82f30722 0x187c40d81f7100d) (w 0x88438c4a378c36 0xbf41fc4a3f844a 0x116c49d43f787ee 0xc0c1f943f9901e)) (q (w 0x86c11082449483 0x29261e58510948f 0xf52527c5630b85 0xe4427243d5858a) (w 0x192451a864c94b7 0x18da52fc2c9146b 0x28e2537c5af04c6 0x29bc52f4a7186b2))) (q (q (w 0x297e2d788171016 0x250212ac62b04a9 0x1cfc2bf4a6f8c42 0x29ee1b1849094ef) (w 0x25724dec1db1379 0x15fa4aec6590b2a 0x12b44084a7d83ca 0x2a1e16487309503)) (q (w 0xd1c4994a8b85be 0x13e420f434786a2 0x10742988482952f 0x2142d38b13152e) (w 0x14ac40b830306da 0x2a5e10d873086db 0x14ac54cc0850b22 0x8940aa87dc9543))))) (q (q (q (q (w 0x164c2db89cf044e 0x1b624e7c8210c3a 0x24ac550837304ee 0xc9c18f836d0612) (w 0x14ac40b880b064a 0x174410e8730863f 0x1dfc58985770c9a 0x2e41bb83030716)) (q (w 0xca44b38589102e 0x18413b86d90646 0xc96295880b063e 0x42c14a81550b7d) (w 0x283c0ea89c90d8e 0x1cc410c821703e6 0x18144108a170cae 0x229c20a85ef0882))) (q (q (w 0xc8c192836f0612 0x202c40382770db2 0x1840ed852b102e 0x107a14ac27504d6) (w 0x1b62192c32b000e 0xc92193c3290836 0x1b62192c30906de 0xbf41918a73083a)) (q (w 0x17dc4958327064a 0x202c2c48061052a 0xa5618f852b102e 0xdec20e83750db1) (w 0xc9e2d48730864b 0xc8419183251626 0x163418f881705fe 0xc862958295071e)))) (q (q (q (w 0xc8e00384f70655 0x1d944b386c10aed 0xdd419186d90652 0xa54190858d063e) (w 0x2852191c52b1016 0x163439886c1139e 0xe3c184892b114e 0x195c295880b102e)) (q (w 0xfec2f784411042 0x1402f832b0826 0xc24191881106ee 0xd6414a838f0642) (w 0xc7c29588171016 0x195214ac52b1532 0x7e4398431f8c3e 0xc8621b853083f3))) (q (q (w 0x36c191c1cd0db1 0x36c19085f081b7 0x14ac2af862f03f2 0x9dc19140db852a) (w 0x129c32643218abe 0x25b4349848b064b 0x2141ac881d0cba 0xff45078217152e)) (q (w 0x204431580db1042 0x7cc19085f7083a 0x1cc40fb880703f2 0x1742195c2950a56) (w 0xcac191436d94be 0x17dc06d882106da 0x2a5c39882150642 0xa54295855f03f2))))))) (q (q (q (q (q (q (w 0x36c193858c81b7 0x94452141f98a56 0xdcc05d87990d3e 0x15841908a0f14aa) (w 0xa542af81c11266 0x36c2c685930b22 0x72413a88050a56 0xd3c1aa85310be2)) (q (w 0x24cc2af857705fe 0x208440e8659052a 0xe3c2db82270442 0x14ac06d858d03f2) (w 0x7e4360873083f3 0x23c206dc52b01b6 0x135a0fcc6570cbe 0x1f0214ac2d10226))) (q (q (w 0x95c398432188c2 0x13c44fe87b88647 0x1f32193c2d309ea 0x1f22195c45b08c2) (w 0x1ee21a7c8c508d2 0xd3c27f881308d2 0xc9e16983270656 0xd3a1b7c3590dd9)) (q (w 0x13fc1a743738656 0xd8c487432b8656 0x1f1c22e88ae869f 0x10de3a785c086f7) (w 0x203c26bc4f11025 0x1f522dfc46108d2 0x23ba376c8eb08ba 0x9123b2c7d908ba)))) (q (q (q (w 0x16fc3dc477f80b2 0x273e16387308b7f 0x9224c4c1ff1311 0xe64039477f8efe) (w 0x5440ab864d00a2 0x546131873080a3 0x55e38081ef0ef9 0x25a1ccc09b144d)) (q (w 0xc4c5644097826a 0x5ec16d83988efb 0xa9a04bc135012e 0xe6616c81710502) (w 0x17dc257812f1155 0x1c6c419831305de 0x1b7c0d781b5132e 0x27b4099889b0a02))) (q (q (w 0xa04195810b024e 0x13fc1cc817b0392 0xa2c32984f5012e 0x1d6403f866e812f) (w 0xcae1e58ad4825f 0x13621ccc2f10a5d 0x4c3d044d985de 0xf4e32c83d28a5f)) (q (w 0x1caa3d0c1bd1059 0x5fc4c3472b8a7a 0x226e3308a48905b 0x2a9a4c3c62914f9) (w 0x289458949ed8ca6 0x28561738adc93fb 0x10a21a1c6210685 0x19642e544298cc2))))) (q (q (q (q (w 0x161e32885868b97 0x255a3c6c18f0f19 0x195c55a49578cba 0x1cf632c873c944f) (w 0x29fa23ac66108e9 0x187c06f4a438c4e 0x26ce29c89b281bf 0x2b4a014c6610051)) (q (w 0x14dc1e34a498c4e 0x117e29c845e878f 0x28ca3f4c5370fd1 0x18ac14a4a338cbe) (w 0x12163118484852b 0xdda522c65d1489 0x29562c5858d00c2 0x1e42297c1bf0a5d))) (q (q (w 0x196410947918c3a 0x25f6169897c8427 0x96a1a1c65d0685 0x1864513425b837a) (w 0x37e32d80de944f 0x2572216c6570859 0x19642ec495d8c36 0xf3403e83a88bb3)) (q (w 0x12c3614a5f8626 0x30c078827f04de 0x17942ef848f0916 0x194c2918407018a) (w 0x9be43f86f881e3 0xea213fc4070815 0x124203bc077062a 0x44c38345e593be)))) (q (q (q (w 0x1b0e19386530ca2 0x14fc11287011551 0xb4416f85d30ba2 0x266c28746f9877a) (w 0x21fe280885a8e0f 0x6643ce8861079a 0x29ce16886f9032e 0x1ed253ec5af0e01)) (q (w 0x1faa53fc8c1079a 0x81a54bc797079a 0x86c3804a998436 0x29cc0ba853f048e) (w 0x1be41de85d30ba2 0x9143bf8a988df3 0x153c2f88a2094e7 0x185429887671242))) (q (q (w 0x1d34140857505fe 0x29cc0e081c91032 0xa2c50783270ca2 0x1c0254cc2d30ac2) (w 0x174c54c85a5102e 0xef41458a0f0ba2 0x174453e82d30df2 0xa2c37c8a0f102e)) (q (w 0x154237cc3bd05a6 0x14a253ec9210626 0x1b6c0a385530e5e 0x1c744fa89cb1242) (w 0x51e328850b0832 0x236a20cc2850491 0x23a43d687f70f1a 0xfcc2e946db9206)))))) (q (q (q (q (q (w 0x1c0418083050a7e 0x7c420c84f50112 0x150452a4089848e 0x14f420cc30503e3) (w 0x81e10387011543 0x91c0de821b1451 0x81a552c2490392 0x224552820789f6)) (q (w 0x2c2044c28b048e 0xff43b5886d0666 0x1b0c03b835b06ca 0x2694369849115ce) (w 0x1c7408984af13ea 0x144c42f879d0fc6 0x13ec0be81970326 0x194427a817b10c2))) (q (q (w 0x218c41183270ca6 0x2c627f82d110ba 0x251c22789e10b0d 0xb1c43789f70696) (w 0xa0c156800f0946 0x5cc430885f05be 0x219419384f509f6 0x1792227c2d1141a)) (q (w 0x128e3298113095e 0x1be4044844f0161 0x113e55287008113 0xb44044885b116e) (w 0xa2c02e82068113 0x81e0448247154a 0x164c2d780df10dd 0x18542b085ce81bf)))) (q (q (q (w 0x1796390892d0b0f 0x2aa4112834b0a26 0x1be4193865105be 0xb44430817105a2) (w 0x64c20282de8d87 0x101427a86c2880b 0x2261688089040e 0x1792103c92d14f1)) (q (w 0x2aa41a5851301be 0x1f8c37c83270ca2 0x140404440df85a2 0x14fc2a085ce8113) (w 0x18dc0e485748bcb 0x85c11282450b9e 0x1794361c7010aeb 0x230418989088da7))) (q (q (w 0x21960ba82de90c7 0x2182044c0890da6 0x22420284f501be 0xff42fa408985a2) (w 0x184c2248a210bf2 0x24b44e28a830aa6 0x1bbc3a681c10502 0x28a41d485a514e6)) (q (w 0xc9c32885450626 0x1c0455280750df2 0x22450782d3102e 0x2cc2e840df8516) (w 0x85c10d80a505be 0x10160e482450efe 0x2a9440680df1032 0x283c16988170e02))))) (q (q (q (q (w 0x157a06fc28b0112 0x9dc2e883990762 0x91414481f30436 0x105c2fa43b18392) (w 0xfe42fc8a51103e 0x19441f083dd1026 0x174a1eec015102e 0xa040be83dd1532)) (q (w 0x8943a68a7305be 0xec451487a10b4a 0x203c06f809f0db2 0x205c3808aa50df2) (w 0xa2c0448a0f05a6 0x204c3bc893a81bf 0xb7c140817d09e2 0x1694112874d14e6))) (q (q (w 0xc9c3288a290f42 0x205c38080df0df2 0xa2c1698089141e 0x2a9406f84fd080a) (w 0x283c16988170e02 0x204a06fc28b0112 0x266c28e83dd8a26 0x5f42b086150ee2)) (q (w 0x86c16f85cf0ba2 0x37c0e38245042e 0x1c0437c83270ca2 0x22450782d3102e) (w 0x266c1ee40df8516 0x185405287711436 0x17440be85610166 0x85c10d82df0b9e)))) (q (q (q (w 0xac14282450efe 0x19443808aa501be 0x283c40b86f9064e 0x22604482d30516) (w 0x2c206fc1c91451 0x1c12058c85b079e 0x6dc2bb43dd80ba 0x13bc40841b78ab6)) (q (w 0xe9c30583631026 0x1d9c3b889f51336 0x20342b083cf0c2a 0x1e6440e87b91036) (w 0x24405080a31422 0xe6413b81b1005e 0x6dc29e870103e6 0xc9c16986510512))) (q (q (w 0x1dfc1228a190112 0x204a202c24900ea 0x129c28c817d1356 0x1654410864d05be) (w 0x184c3b38a3d0afe 0x194c32885f30bf2 0xb4c044881d064e 0x86c29083991036)) (q (w 0x1cc40db81f3042e 0x6cc0d880f701aa 0x1dfc0ed84050056 0xb4c50c8249048a) (w 0x7cc38041b38112 0x1016122853d0e9a 0x1c0439880a10285 0x203c27b8810882f)))))))) (q (q (q (q (q (w 0xea41d3831306c6 0xf3c30a876713ea 0x206440d880d0ac6 0x2840518799103a) (w 0xc9c16986510122 0x1d9a224c0750112 0x18541e7831303ae 0x25942b18833132e)) (q (w 0x1ba436f850109fe 0x105c0f984490db2 0x22419382d30ca2 0x3542fb41d780ea) (w 0x9240eb82770512 0x6cc202877f048a 0x112c20086a081ab 0x3e40e1880f0d52))) (q (q (w 0x42436c81d30676 0xc9c16880e70056 0x9416988151012 0x9ac53485e0804b) (w 0xb7c0be80250512 0x15fc1c085951042 0x28f43ad854f0b06 0x1d9c34589cb1242)) (q (w 0x158c09b86150ee6 0x206440f8a211036 0x194c328881d0f72 0x2194044832705a6) (w 0x6cc0f982170436 0x9140ed82490efe 0x13d4473402581aa 0x23cc04a87ab12a2)))) (q (q (q (w 0x1c0439887d111f6 0x6cc04482d3004a 0x19443be40258492 0x204c0d0879881ab) (w 0x6ce1e583cf026f 0x8a20e1c3cb09ad 0x273c038881b03e6 0x63441087dd0b2a)) (q (w 0x182c28987991516 0x17042c984f11026 0x1944189880f0386 0x266c3b78675064e) (w 0x1d9c49085510ee2 0x22440e85630382 0x1cc43dc81c91032 0x206a038c2d3004a))) (q (q (w 0x91c2ca81c383e6 0x1e6454580991042 0x22440e83270c16 0x13cc40941d385a6) (w 0x1dbc33a85c103a6 0x1cc43dc87711336 0x158c30a8071101a 0x72440c8089103a)) (q (w 0xb4c1938651004a 0x91c10c80bc83a7 0x204c30587990132 0x20340e983bd09e6) (w 0x266c3dc873100e2 0xc9c32886150ee2 0x2064044881d0ac6 0x1c616980250392))))) (q (q (q (q (w 0x29920e9c5631211 0x1ef4380895112ca 0x75e37486df0286 0x26c123805d02f5) (w 0x29920ebc2df03ae 0x239c4d887010136 0x26e0eb84f505be 0x23144598a7d1489)) (q (w 0x13d4476892511d2 0x13fc0e08089064e 0x940e480710a02 0xb24163885083af) (w 0x1ffa114c8351186 0x63425682c9058e 0x22dc3e388b10e02 0x142c28982290626))) (q (q (w 0x1dc4490899b0aa2 0x19442b18615148a 0x29c4399422985be 0x1d404a89f70db6) (w 0x1c0453282c9058e 0x72419388f31172 0xc9c1148505004a 0x9428084ff0382)) (q (w 0xb7c03884fb03ae 0x1ec43c681468453 0xb1c04a89f70ff6 0x1c041898a650592) (w 0x22f448288cf11be 0x8a442688a511f6 0x70419384fb05be 0x13fc04d80c10a02)))) (q (q (q (w 0x71c0e48071050a 0x75c2828089004a 0x75e32885668183 0x25405e822305bd) (w 0x23b41e687b10453 0x23ec45e801309ea 0x13d4459433b877a 0xc4c27a88c48703)) (q (w 0x8a400943818702 0xf2c1ec88b70f46 0xcec2b181d70702 0x71c0e083270136) (w 0x72428084ff077a 0x1c40608025050a 0xf2c47442298112 0x8a419d88b909ea))) (q (q (w 0x30414285010136 0x7240e3808900e2 0x14044594071804a 0x6643d483cf0137) (w 0x1e8a060c071032e 0xf2c1ec82298a02 0x30603881970182 0x23b43d88501109d)) (w 0x65c0cc80890182 0xc180e2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,15302230151),(7,15302230155),(9,15302230163),(11,657604719695413264),(13,11677450286),(17,806239998461861919),(18,792729752825225275),(20,34156139337730741036646417),(24,96768768532615),(25,1040455770683261063),(27,381132868086438622483239765877504878977034),(28,84628054184646193696653329),(29,120408200970286),(34,1080994218402029740),(36,9298240006267967611082),(38,129660024460957366941220875),(40,626464157735231702525732356240),(41,38690127670121865480224800),(42,1058449279075852442),(49,129205167038618),(51,1135039062526509102),(54,316949525652142273593780461590),(56,792729752422572091),(59,12322816898391328563207),(66,1094504467595583690),(68,132502962823227),(70,316946806048821128525536034833),(73,1139544861915447469),(75,463042471359269038271310643263),(77,123155973406798),(78,716150965162065966),(85,777463220266303735857462722591),(87,389328223314742833213184844507342098800654),(88,280421584277046073666729448666544021553169),(90,8301953677456122576942),(91,38690127647603317721776154),(92,601710194387062244390360170690),(96,6494042131297162747963),(98,12618090910408166268950),(103,102816283877533),(106,2089328376143321542761969745133590),(109,1094503917570736158),(110,4612122917624927993888),(111,8892393618396201476263),(117,972895731106103367),(120,2268352339660451890939053325606752926706107787283620184089),(129,1139539913106481325),(146,38688983814345163366719510),(149,102816283967649),(151,136126905203972540194209550650157849239558),(155,725166407867940880),(158,134156727763131),(160,38690127670121866017243198),(161,125903880405126),(163,649855191938862792915369711252383739257743136037345181714),(167,1058448728716075162),(168,132503030710302),(171,8412562077157650981018),(173,1612350795918622790),(174,76473450479740094625972418),(175,21270122611861683782390315890889965599),(176,38690127512462889884794902),(177,2332724719933924086383570313297926),(188,2170458015767001613512579800506382),(202,316949525504568306160629915662),(206,111225898334040836526440525),(210,80273610948643),(215,873790146729820294),(216,873792345753075846),(217,5940563222603443593246),(218,124804368777350),(219,131956899332262),(220,14905419600110310195234),(221,873793445264703622),(223,1597612),(225,6457139642552726405150),(226,1324114368224616454),(231,1035925782508257414),(233,1135033558256984169),(234,228707009511486),(235,3837386686476415655974),(239,2170465435547780508135207559380998),(244,73449401725068866288173190),(245,10994520702001000833034),(246,10994736874783114616842),(248,8671001163217602461900),(252,16913268865),(257,837765199746654346),(258,1053937981860438154),(259,231462835060824),(261,1292577078822649870),(265,13577366650333038239821),(276,87420838723600),(295,1657386792527454249),(298,12765561280206010277917),(301,1085497268004839597),(310,1089973375546343570),(311,12483657786),(312,34458075442046894512341010),(316,1026942225639678146),(317,1139539913106604205),(319,2332717292293872877564855278870554),(328,2332702436106670082195404007612430),(329,4612122917624391122976),(330,38689020838445948128845853),(334,576527829492760638),(348,1094503917571096746),(368,80273610948675),(373,1035941177416278150),(377,9335079443521531822237),(379,96218408689806),(392,302085178237183203214067548182),(396,104878816136379232241926170),(397,1896085819451301976),(398,12027736550504451858438),(399,1909596619138383931),(400,102260554784826),(401,97318524403742),(402,139104060145757),(403,5973205051),(405,21269940085030833509478918593427226638),(406,16913441010),(407,73751374862455614747664430),(408,1035945575865442438),(411,12987503193784427675728),(412,130870721258093759498108954),(416,16242229475),(417,14020088509202183315548),(418,38690127755702903992107070),(419,1094503917571219657),(420,1860057022566219835),(421,783712103579369505),(422,1139507474426232878),(423,9298212923638247186507),(432,6530931090557260931118),(437,1053958323832209555),(438,76473450484215103997853726),(439,502631464601378772352898383886),(440,1139543212648267963),(441,15034138713),(443,981897982156300426),(444,1053955576194228362),(445,963883576465236046),(447,139104529899674),(450,13429788193594314203180),(452,940873120095352194018654511133),(455,129207784546474),(457,2596450512934050888474925373530129),(459,8154384215269987958920),(460,16242262243),(465,12322906976431257542726),(466,127006881423459),(470,480499473612556158816159750003381940535325),(472,4888632705346607625054349121708175),(474,12765561280205473407007),(477,1139544858761240749),(480,102815478497427),(483,309519165997612314212440637474),(489,14020088508102268911676),(490,1139531114798727325),(494,7158129430351393734795),(495,103365905473693),(498,972895730300797011),(499,1139539913106366621),(501,1013427025824710702),(502,1094498968963268755),(504,124524082349806706056069180),(506,846779545692643467),(507,1080987069898670224),(508,529886094106906489267329171486),(509,1139544311555875029),(513,133603280773274),(517,240187873930756292923244126234),(519,12470512451469814947858),(520,1058449279075721355),(524,1058471821681836238),(527,981902380739747986),(528,1089988771796639890),(532,111225787599529900205940815),(534,4612203985717023965209),(537,132503768924305),(539,15200693639618629533776),(542,133604757094517),(551,1085492866334449806),(555,792729752825897095),(559,309520375071023889232731373602),(566,1693415588204372009),(568,1139544862318100653),(569,15034163414),(570,36876406899306595483246654),(571,95118494507153),(577,9003105606939157643476),(578,63145348290971402350547984298977746973),(580,56830297893512553917997585407232172054),(582,8670987639222433071242),(589,1085496716772614289),(590,1085463729074946190),(591,13909421545661794025504),(593,31606088076585382235863095978405133510770486910982),(610,2515266406971510306941989988876316),(612,2271899778577775247328590166507564),(614,38690238463189494440624190),(615,8265136760399987286172),(616,9335079443522806939842),(619,118208103972894),(620,1026942225236975816),(621,34156139369260888915304480),(623,12987084341975980834848),(627,1135030266232520860),(628,12987016787981636993041),(629,623989789920938289459811844252),(630,217903743633626957657296543758),(643,8855477612254001307846),(644,3514711),(651,8670987648019868237962),(658,1589814654229102606),(659,194621209362531),(660,194621209395299),(662,16443654356),(663,15302287532),(664,16913440980),(690,132505111232617),(695,8597119583838905966732),(697,16108036326),(698,1085471425857708205),(699,16108036296),(706,940873120095352194019527196761),(707,13873037040693963391064),(716,103366643761299),(717,86441553689108172293513230),(718,316949525209420400981277098001),(719,2596388617443280864051897781444625),(720,13429788193594314162220),(726,940873120095352198418110701660),(729,9335151511563211866284),(730,5829873742162616893457),(731,1135039063399170220),(735,10603929630),(741,309519165923766777377276010522),(748,2535581007247054731934273276076046),(749,231455788531816),(750,7158124910807975280774),(754,16175112368),(755,76473561110659443088392348),(756,11031603344631304355874),(758,16443400371),(769,15385134060407697850418),(771,1693417239149863000),(772,127008760782983),(773,12987016787981636935697),(790,122106083127613260057755706),(795,132506990485680),(802,8486344542704291176582),(803,4612208495364770619452),(810,233105056022590),(817,14351864145614343323654),(818,1139531665762648237),(819,14499438098204019736582),(820,14647012050793696149510),(821,128451098641342737766514699),(822,14942159955973048975366),(823,15089733908562725388294),(824,15089887040847405711394),(825,71335035919334231241752715),(826,3481969),(827,13909421545661793959968),(828,3547451),(829,13023950814574291992618),(830,14315123789751604543522),(831,14499591230488700059682),(833,3350797),(834,3547409),(835,3318037),(836,3449113),(837,3547417),(839,3416349),(840,3547421),(841,3514715),(845,252559716766156402435941285894),(846,227808473316528056540720521230),(847,927828394320977935),(849,237503102533694),(850,3187043),(851,846779546028261515),(853,12322888959833724805134),(854,111225898279992691517685777),(855,316949525209420409227681456150),(856,34155733468823776722681870),(857,7600896314770914394139),(858,3350827),(859,8855274911783164182555),(860,3481903),(861,3547439),(862,106390195055573522660458525),(863,15385134046661587845146),(864,1085496717980573866),(865,1085492867206873263),(866,827016490278240978391219650574),(867,3416379),(868,190773858353214),(869,129207783759915),(870,13577312604388730871887),(871,80273610948709),(872,3187015),(874,14647165200672710262850),(875,14942313105852063088706),(876,711649014735487006),(878,133052450881650),(879,1035908187906162790),(881,125356205269127),(882,1089968428347965554),(883,8412589094357435801746),(884,1080944184179867760),(885,86441110967250403264249873),(886,1053965465221275735),(888,70729134154481968390389898),(889,2089306092920087586909012038434833),(895,227808473242741080245412249614),(896,125356138160300),(897,94905289007684416478355482),(898,7158129430352400441490),(899,15827882929327587393568),(900,7158183480145401471146),(901,1103452285637951550),(902,139104060407995),(903,8412589099305909223599),(905,38690127512478284926828570),(908,6936818041613878280222),(909,702641815480746012),(914,198094285153421644000561152017),(915,1053922586415644778),(917,1090000867430719627),(920,11544018974),(922,747772005199160331514836926478),(923,302083665936084429574922018841),(925,3813882065134267505692918882532686877061300258),(926,309521886338996906153726410832),(927,3416427),(928,2974043),(931,2028466290842674116885172300431366),(932,1139543762403811501),(934,15705358563),(936,13651153631576416993330),(938,316941969755165780562046828561),(939,29319661174409643805589529),(940,15052993570294320398402),(941,3383667),(942,3416435),(943,3449203),(944,1139543212648169617),(945,139104463192252),(946,1089994262777110615),(949,2028466291749516060052333485178886),(950,38690127755702904394891314),(954,26297162121886493921386510),(955,41875428510677525799012610155645231134),(959,96768768655499),(962,138554774405298),(963,34156139369260889183813712),(964,4169428084751660744729),(965,129207784259659),(966,264948488215860274010175807505),(967,4722888953758908874784),(968,12765709898993713274909),(969,133605830910069),(973,102816283992218),(976,1139543212312354989),(990,80273610948632),(994,69823804974949734867583110),(1008,1085489020191482032),(1012,259998541189180248672323338274),(1025,316950433490434827108150132784),(1042,134706416681148),(1044,837749804301860922),(1045,539798683541831705747122258066),(1046,86441553801714655652192281),(1047,1139539913509019818),(1049,927821796849270862),(1050,14362706006),(1052,981864992377716826),(1054,1008894285783498798),(1056,132506722107537),(1057,64080595611984007657504902),(1059,842269349196808334),(1061,134156727500883),(1063,1080977166776803345),(1064,1134992874514653275),(1065,16912842876),(1073,9298194954321929101383),(1087,95668182564910),(1101,12987016787981905813536),(1103,9298244509318241714380),(1107,133605831188693),(1110,1134987379708313724),(1163,8264925050529462878257),(1164,1085496718249033901),(1165,85768417255452),(1166,119853277724761),(1167,91276186993368266130579473),(1168,3383655),(1169,3383583),(1170,1035951067181686880),(1171,126458870415449),(1172,131956428636249),(1173,133605831123122),(1174,3449209),(1175,72846340947976033335263408),(1176,3088753),(1177,1094503917638443206),(1178,132503030841390),(1179,3088737),(1180,4722834910563111927840),(1181,4722888953758640373792),(1182,199569951375422),(1183,10589007612393806233632),(1184,227057742069822),(1185,16617195862012035674647215093927985158),(1186,240186966904296145429062623246),(1188,576527830298067006),(1189,198094285300995596590237564942),(1190,194072393236542),(1191,38690127670119666456969248),(1192,508963389251461137),(1193,8264979100320718872634),(1194,3481959),(1195,4501528033671225475134),(1196,226507986206824),(1197,282281160255261575416230772770),(1198,4612194984016132833342),(1199,38690127742186056587919408),(1200,3547423),(1201,2515288693821595292415957181939756),(1203,70126220951341723301773506),(1204,133603280773290),(1205,8855419025868775497821),(1206,235304079278142),(1207,1292603467906924603),(1208,157788509519934),(1209,2482463),(1210,279798327893830694733579763729),(1211,34760011924705548257411097),(1212,846779545893945483),(1213,128657491705979),(1214,10551947470165694996494),(1215,91277847263391892245962766),(1216,217903744076348815426325790745),(1217,8965991420966902775942),(1218,195616893917576365164294520846),(1219,13355929156955920621615),(1220,1062978716488294539),(1221,11179006149439151882254),(1222,139104596893867),(1223,1139543212648366288),(1224,1135026963334570077),(1225,127558852821167),(1226,1135040160829710414),(1227,963850593868234838),(1228,12654610566797003505678),(1229,3514721),(1230,3481935),(1231,3514703),(1232,10589007612394074669088),(1233,1135040156668960784),(1234,3383643),(1235,1089990964980654170),(1236,1135026965348048954),(1237,4280081524847911886880),(1238,37783175050993860524376089),(1239,3121499),(1240,1008886590141939808),(1241,2535581007851665260734022372622370),(1242,230906032767038),(1243,9335079445721964413122),(1244,846779545893994650),(1245,139102986281120),(1246,127005405601835),(1247,94907281323600021660590106),(1248,1630370142498889802),(1249,16980418780),(1250,3449175),(1251,101250452257529610654400529),(1252,38690127512477734566969370),(1253,3383639),(1254,3088727),(1255,103914453311518),(1256,35561027454840503578290198560683245582),(1257,103365838479520),(1258,139099966382240),(1259,2892119),(1260,3416445),(1261,3514655),(1262,31435871735624143372337174),(1263,2028466291749516073564784185065478),(1264,133602609111123),(1265,14315123807345938333762),(1266,16980418748),(1267,132503769030816),(1268,133606032556210),(1269,103366643826827),(1270,304559849242337851056201089046),(1271,1062978718233223343),(1272,1094504467595583658),(1273,132506654728334),(1274,3383631),(1275,1135030266030686301),(1276,316941969755170293510140329998),(1277,3416411),(1278,1135040711928479954),(1279,139100771713184),(1280,138549069357086),(1281,2744607),(1282,1292577078822617102),(1283,123155906568222),(1284,139104395567264),(1285,123709286932626),(1287,102266259619903),(1288,127558852591791),(1289,127005338452110),(1290,282280555275775397087943393298),(1291,1135005522992259102),(1292,15503745190),(1294,1612350795918393382),(1295,783706608773414958),(1296,8929278060856559296542),(1297,8634085096041432768608),(1298,16309330130),(1299,68727194976318),(1300,1085497268005273776),(1301,86441406115155032525709329),(1302,38690127512462889884762126),(1303,16107962497),(1304,132505715417264),(1305,4169450602747650056209),(1306,76473265980763713637466300),(1307,6383343651909593423902),(1308,129206173802669),(1309,2028448957264014187361744988487686),(1310,3383659),(1311,8744598960287524306974),(1312,8265100726655300206736),(1313,38689574245281106435366974),(1315,130303873360038),(1316,32342381650910976496189482),(1317,8892357587952331268290),(1318,3088755),(1319,13577380161132188983344),(1320,1134993975368638494),(1321,72846488503903778604712080),(1322,8707921672962785788108),(1323,194072393089112),(1324,1693423836219629656),(1325,8265136760400524222620),(1326,4722875446808048959536),(1327,100949106403997718168330257),(1328,139100838338653),(1329,3481963),(1330,103915594293390),(1331,109412288167125514036142127),(1332,139104060145781),(1333,139100838338669),(1334,139104597278907),(1335,1860057022566588478),(1337,8744810635517526139046),(1338,206724628742232),(1339,15385134056009114599466),(1341,104576584884155152513753114),(1343,9298086833846011830353),(1344,8043492053604476100638),(1345,3449191),(1346,8892393619499203035336),(1347,139100905783326),(1348,1693423836420825113),(1350,15680281961188467228714),(1351,124524082349806706055938108),(1352,133603213492374),(1353,133603213525146),(1354,102815948423322),(1355,7600761199081552486428),(1357,123706735771694),(1358,123706735804462),(1359,104576695564619044209549341),(1360,129207985979598),(1361,106390010462029247152390169),(1362,1085464278965002382),(1364,11678351406),(1365,10589007612394074734624),(1366,2596388617443575935372793657638934),(1367,86441406115155582617075737),(1368,133605831098555),(1369,2842911),(1371,38690127670121866017095712),(1374,103375480398456633684475911),(1375,1099011915513651410),(1379,13356005721448725102666),(1380,316941969755201819257287737366),(1381,10551947470165694996502),(1383,104576031414278396255133725),(1386,2596388616234354967852985130106894),(1388,10551803340134145040406),(1389,4722834910562574663705),(1391,1135002771461660718),(1392,702640708921843736),(1393,7674746351356409421964),(1395,2596450515956845183492593700569114),(1396,132503701921952),(1398,134156727894203),(1399,1139514621251797055),(1406,2596388616234354967852985130106902),(1409,316941969865886777402829570077),(1410,1927611016977014846),(1415,12987084341976315985945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1305387 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fc4678313028d 0x704193878d095e 0x72448288a5109a 0x102427f88ce828f) (w 0x237c089840b028e 0x5f419388bd09f6 0x1fec28087b111da 0x64c0cc80250112)) (q (w 0x51e0608071032e 0x23140ebc31303ad 0xc9c49288e91166 0x44c251840a8677) (w 0x1eb403b84fb11b6 0x158c2b588451172 0x27d40cb86150a6e 0x1c84496871d134a))) (q (q (w 0x140427f833b0a26 0x7040e48199028e 0x5f43288327004a 0x232a1c0c0c100e2) (w 0xcec1c087c90f12 0x940e481c109fe 0x304038819902fa 0x24e219dc501028e)) (q (w 0x1fc21c0c3270ca2 0xcec3db87f70f12 0x6640c980c1028e 0x1c40be80250392) (w 0x158c0be83808183 0x6cc01281c91032 0x304044881d00e2 0x30440684d705a6)))) (q (q (q (w 0x75c407414785a6 0x704193880d028e 0x940e488190ac6 0xb4c04480c1103a) (w 0x20420ebc4f3028f 0xcee3ee84af09f2 0x13a428787990336 0x194430a87711336)) (q (w 0x158c0be832705a6 0x206403881d71026 0x30440e80250392 0x960a382d30112) (w 0x1c614584f5141d 0x940448067004a 0x2c2060c62f05a2 0x14040b8817302ea))) (q (q (w 0x65c3ce808910d6 0x94168828b141e 0x94060886f069a 0x184101402585a2) (w 0x1922044c58d0b16 0x21bc2fc859305ae 0x1c84496861308be 0x142c39186750b8e)) (q (w 0x1944012824d064e 0x15ac16888571046 0xb4455440b18ada 0x88419280668183) (w 0xd8405880c1043a 0x16e416880250a0a 0x2c403888608163 0x24d4435407185a2))))) (q (q (q (q (w 0x1c6168802500e2 0x93432883610b91 0x2c603882d1004a 0x24b419386510c29) (w 0x1c443080b10ea6 0x283c27a82d110d6 0xb4401289350516 0x974114879880e3)) (q (w 0x9416983d90796 0x13d43d440b180e2 0x26e27a809a8183 0x97405880c1079e) (w 0x22ca060c071004a 0x20320a3c7a9079e 0x9743cc83cf09e6 0xb4c05880c11026))) (q (q (w 0x1c2058c071004a 0x30616980250646 0x5ce2c6838f0b6d 0x17720ebc563120d) (w 0x6fc371800f0026 0x4c36f420384ae 0x8a612b86e3001e 0x934193865114b9)) (q (w 0x8a2058c0b1004a 0x1f142af422991e6 0x2c27f899685a3 0x156c29e852e85a7) (w 0x158c11481c90512 0x1c412b80b10ac2 0xc961428323804a 0xc9e46885fb11a5)))) (q (q (q (w 0x158c03882290049 0x3c0da40b18162 0xc9405881b70a7a 0xc8c07b80fb04ae) (w 0x1c401285b90182 0x23ec37186e88163 0x23ec007801304be 0x160a060c25f04ae)) (q (w 0x304012422986c6 0x1ba2012c0b100e2 0xb6438c40718026 0x2c6012880704be) (w 0x24ea060c49f0c29 0x16bc1b643238bf2 0x17945748700864b 0x34409f434d84be))) (q (q (w 0x201c058834c86c3 0xb640ab40b1804a 0x18520abc25f0bca 0x15841de84a70cee) (w 0x8642e785d102aa 0x1c04142824514e6 0x97c2f2865105b2 0x11740be80cd01a2)) (q (w 0x943e080f910ee 0x8660f98244819b 0x97c2f28701050a 0x3440ab80cd069b) (w 0x72406a8880819b 0x2cc1f1824910ea 0x3560be8025077a 0xa141a6c34d14e5)))))) (q (q (q (q (q (w 0x3340d180d50ba2 0x21dc12f887b08ba 0x34407c81570f82 0x1742066c02501ce) (w 0x113a06ac25f069a 0x97c2f283e1014a 0xa1406a434d8342 0xc40ab80cd069a)) (q (w 0x336068800d04be 0x3560b383630415 0x97c2f286c305bd 0x1dfc0f7882882af) (w 0x943808285048a 0x82e12f80310bca 0x82a1a6c355007d 0x2b6a066c157019a))) (q (q (w 0x19ea105c651079a 0x19444a285130a8e 0x68a1aac3cd0ca6 0xa921b6c3e307c2) (w 0xe3e12283818502 0xaec38043e184be 0x10163288a568803 0x97c2f2840107c1)) (q (w 0xf840f7870087c3 0x68a1f0c25f0bca 0x2772205c09909e6 0x1f04189832101de) (w 0x13dc43b4321804a 0x9444085610642 0x2cc28e81a28643 0x9443a83210ba6)))) (q (q (q (w 0x148c3c288868643 0x2a7c3888a630afa 0x21d4190887906c6 0x70432987e50816) (w 0x9444188891102 0x18042f443218e9a 0x15a41aa893b03d6 0x29410583cd0082)) (q (w 0x21f4413865110ea 0x11a4012879f00ea 0x17ec2f8888686ab 0x21e2205c8890bf2) (w 0x102c4d584ad09f2 0x67c43d846906aa 0x220c3a683210336 0x96c44485930b4a))) (q (q (w 0x1f041048aa50f42 0x72444087010502 0x17941158025038e 0x2c40ab817d04be) (w 0x86c12d40b187c2 0x97c2f287010762 0x91401280a31052 0x28e12f877f0492)) (q (w 0x1e7c105851d10f5 0x173c2e885610166 0x21d438087c10436 0x5f42f280250146) (w 0x9141f080cd02ae 0x28e12f80b10492 0x2c60a882d51551 0x1b62066c0d1054d))))) (q (q (q (q (w 0x26b20abca1f05aa 0x217c430886f065e 0x82e196886d0f7e 0x294423484ad1355) (w 0x20843dc88111026 0x283c10582d5103e 0x168c3b1420b8146 0x14f400443218416)) (q (w 0x4a40ab83710f0a 0xa9415381f70296 0xaf4208832104ea 0xcb60be80a3141e) (w 0x7dc1008013027d 0x9d43c2853d0256 0x4ae19680a3141e 0x2c605182630161))) (q (q (w 0x24007801302ad 0x55c095806282af 0x17940518a0f0416 0x296a095c17d0162) (w 0xc84100c5d10c0a 0x2bbc2d1864906e2 0x283c058832d0256 0x4fa095c17d0146)) (q (w 0x1b042cc89f10e56 0x7dc48c85a500c6 0x28c50782d902ae 0x4ac0cf80b10bca) (w 0x4ac57481568257 0x2c40518a0f0bca 0x2aa416a87308257 0x28c5078ae902af)))) (q (q (q (w 0x55e05181568643 0xa9442e89770045 0x16bc43784b909e2 0x292c08885d10436) (w 0x19440cf83eb0fc6 0xb5442f8859037a 0x1dc42568706865b 0x15842d7861510de)) (q (w 0xcbe32885d30ba2 0xd562fd80230549 0x173c10d85af10de 0x1c8449686150ac2) (w 0xcbc1de85131276 0x1944196886108d2 0x1efc42f82d902fa 0x2c40518a0f05aa))) (q (q (w 0x4fa196c1570642 0xa9c152836b03ea 0xdae13a8784865f 0x17421b8c7410b05) (w 0xdb42e943b18a3a 0x18441b18561101a 0x1e044d2892d0922 0x207c52886390ef6)) (q (w 0x2a54152810b04ea 0x86c2d788210972 0x67c3ee83b10b26 0x2c450786530ca2) (w 0x28c0ab832105b2 0xcb4408812b1036 0x9d419785f28257 0xff40858ae6865f))))))) (q (q (q (q (q (q (w 0x82c13a85f3054e 0x19444d585f908e2 0x5f40518a0f0ca6 0x16bc326420b8642) (w 0x129c256882106db 0x204c23488110416 0x55c196812b0f72 0x21ba095c32105b2)) (q (w 0xfe2105c82105aa 0x13dc25083bd087a 0x86c13a86510ba2 0xcb613a82a7054a) (w 0x130c3cc819b0fb9 0x294449d89ab079a 0x1ee423486510416 0xb640ab832d103e))) (q (q (w 0x2c4190817d0256 0x11c21d8c0a3141e 0x20321f0c5af104a 0xcb41f083b109f2) (w 0x283c095817d0162 0x28c0ab832105b2 0xec610d82a4865b 0x204c1fcc4ef0255)) (q (w 0x26aa196c2d5065a 0x1f8c26184a1087a 0x11a413a82a70262 0xef42e8440b8f7e) (w 0x102c43685fb1276 0x2c450786510416 0xc8416c812b02fa 0x1efc1fc886108d2)))) (q (q (q (w 0x26aa058c0a3065a 0x11c4205c4a70bf2 0x218423480b10c9a 0xc8416c817d07f2) (w 0x28c19687bf02ae 0x11a426189aa8163 0x1f8c2fd803b07f3 0xa9410581310046)) (q (w 0x2c410d85af152a 0x55c19688050f7e 0xc840be812b05b2 0x2a6a01dc0a3141e) (w 0x201425c811112ee 0x67c3f1820b153a 0xa9c06c8a0a8147 0x2c643680230be6))) (q (q (w 0xfac29888050146 0x283c55482bb0ca2 0x217c2038a9a8147 0x9ac01185e309de) (w 0x8544028653054a 0x2aa450782bb05be 0x2a6a011c7670eb6 0x28c011861308c2)) (q (w 0x25da011c7bf0ca2 0xd0a051c1110972 0x2aa2095c5df08fa 0xc8616f81578576) (w 0x2aa416b821506a9 0x17ec05843218642 0x8c2fc832105b2 0x283c105880507d6))))) (q (q (q (q (w 0xb6438740238ca2 0x8f410140b185ba 0x1002105c2df054a 0x14f4058820b05ae) (w 0x2c613a836b05e2 0x2402105c53d0e01 0x1b7211ec8ff0bf6 0x3c00988ad0bf6)) (q (w 0x2a5211ec23d0012 0xe04121432183de 0x292196c0570487 0x68412281c709e6) (w 0x90c190832d05be 0x8f412b82bb03de 0x1c121aac0230162 0x90c05280070016))) (q (q (w 0x6840f78321065a 0xaec011825705be 0x4ac563424389e6 0x1da451e875b13b2) (w 0x158c29186110ece 0x240446c88f311ee 0x194c32888fb11fe 0xc860fe858c8257)) (q (w 0x4ae1a085410256 0x3c12e80a50405 0xec09587010012 0xd5401180b109e6) (w 0x4c0da40b18486 0x4ae29e8009001e 0x6da058c4ef0161 0xec058832d8392)))) (q (q (q (w 0x8e121812b0046 0x2442058c013035d 0x4fa121c9130bf6 0xd562cc82a900be) (w 0xaac15482c10a5d 0xfae15d87308703 0x105e32986510ed9 0x146440984690181)) (q (w 0x105c2fc864b094e 0x1d8c11082df02fa 0x20642b187771442 0x1ee43288399036e) (w 0x25a440f803b103a 0xaec152828104d6 0x30601288070e62 0x134408840d0cc5))) (q (q (w 0xad43ee806b0262 0x278c3ac86830ce2 0x8cc1c18551066a 0x109c128822f045a) (w 0x18e412785c30b82 0x1d6c4ec86750bc6 0x1da43b787711242 0x191c30880190ece)) (q (w 0x17c4108a510db2 0x16442c985a906b2 0x15142b183410b1a 0x194440a88011012) (w 0x82401288070ca6 0x28fc402810b103e 0x14840db858d1032 0x184c3b3875b0bc2)))))) (q (q (q (q (q (w 0x3043a48a510b7e 0xaa42cc826b0502 0x20743298651054a 0xaec4b4881f0076) (w 0x13601288070e62 0x204425a835f1491 0xa9c29083fd0942 0x9d457685f30eb2)) (q (w 0x17fc300881f0ce2 0x20244c6882114a2 0x76c10488151002 0x9440381f71036) (w 0x1854236856b0bf2 0xec40e86510c26 0x9440382bb0b7e 0x204425c87dc80d7))) (q (q (w 0xa9c36c813b0252 0x20640db8281039a 0xdac40f8a210686 0x20842ca857f0a42) (w 0x76c01d881d0ca6 0xaec0fb881b03ea 0x1d9c51e8025100e 0x134035876913b2)) (q (w 0x143c40940c18e62 0x30438684a70a32 0x1dc44cd82df02fa 0x85410d85bf00d6) (w 0x1cc415d8651009a 0x2c3a026c025100e 0x25a43a4406b8ca2 0x312060c2bb03ee)))) (q (q (q (w 0x137409f40c588c2 0x1d8c022852c8277 0xca42ae40458b66 0x52c09f41f58e9a) (w 0x8be10e877e845b 0x11602282210ec5 0x18f2119c2510f31 0x1dec1afc48f13c2)) (q (w 0x18744b689410d26 0x1126189880c887b 0x2a3a227c3130e75 0x206a23ec61d1282) (w 0x267c1d5449f81b6 0x4c3de44a1960a 0x1f4400487d1001e 0x3c00487268947))) (q (q (w 0x25f226bc8f70026 0x6c22a3c07b12de 0x1e122a8c0130012 0x13f445845678256) (w 0x24419456989ee 0x16de45b8013001e 0x1f41b185250a19 0x6c01288548a1b)) (q (w 0x16e608787ee8a4b 0x14322dfc16b12fa 0x21e43cf8875095e 0x143644187e510f6) (w 0x170e459836311a9 0x16e214cc6290531 0xafc15245b9823a 0x178e15f86488bbf))))) (q (q (q (q (w 0x220a2f4c5e50e01 0x14a2fac6250c42 0x12bc41c46398cbe 0x4c004871b1362) (w 0x244d8463d801e 0x1e52323c00f0026 0x253a33bc18f031a 0x4743ee467b8cbe)) (q (w 0x4443f246838226 0x201c07788768d43 0x61c3d446c18f82 0x25cc4be46c3830a) (w 0x5a369c025046e 0x239c3234017801e 0x4c00486de8c8f 0x1b7236cc8f3001e))) (q (q (w 0x118414846db8026 0x1b8e03c86d28523 0x141443a83cd0a19 0x63e3f2879f031e) (w 0x14360f281890dc5 0xc7a1f1c3e30ba5 0xb7a18fc0250cb2 0x943894197832e)) (q (w 0x1be60fb882e8ddf 0x132382c1f712d1 0x13c339470785aa 0xd8c481404f80b2) (w 0x19ce1d483a70626 0x16da387c595130d 0x1c4e01288750576 0x68438cc25d05bd)))) (q (q (q (w 0x7bc12b838e8e67 0x1c1c42d87130b6e 0x1c4e012887509ea 0xbc417782fb13f9) (w 0x1d0613082de8e77 0xc6631583190921 0x54a3b4c1c9148d 0x1e40b54153894e)) (q (w 0x794371476d823a 0x1dbe03c880e8dc7 0x6723bbc1fd0e11 0x12ec3ac419d87a2) (w 0xdd42c843d1897e 0x17ec300895a86eb 0x12fe2c2850a8977 0x258a20ac4150611))) (q (q (w 0x16ec2bf4387870e 0x16ee531857e8b0b 0xb423bcc61b1005 0x130c3f646098c12) (w 0x1e06043816a8efb 0xc7a3c6c10f0fd9 0x16ee30f85950b76 0x107a19cc3390d45)) (q (w 0xd7a3e2c5f71256 0x20d21afc9d913f6 0x299416747e3858e 0x193431b82f29007) (w 0xee42af482f8b5e 0x2acc56748458492 0x134631b84d090ab 0x1e2242cc3731291)))))))) (q (q (q (q (q (q (q (w 0x12bc02948658796 0x20d2456c0250c56 0x15bc2ea49198592 0xf8e13383e28adf) (w 0x19b249cc4670a15 0x1742336c08300fe 0x19b40dc49458b46 0x12b408e835e8cdb)) (q (w 0x9408e89bf0c3e 0xd8c1da49478c3e 0x854110858e92b7 0x259606f824492c7) (w 0x25f2220c4410a59 0x9dc1f6496f810e 0x18ac1b18a6687db 0x1f8c3a08834931b))) (q (q (w 0x1ff42fd87fe932f 0x186c30e88dc935b 0x277630c88e0937f 0x20421fac1fb07e9) (w 0x3743d349e181ba 0x3c0d782889417 0x14bc0df80130012 0xf3411e893a835f)) (q (w 0x4ac2db845b06d6 0x286e22d850e941b 0x48e334868d0245 0x5b4346c9730475) (w 0x287e10d82a892e7 0x18741af4a21844a 0x8c4124801a86bf 0x8c612680750382)))) (q (q (q (w 0x1e434f84f90f4d 0x144c1eb83d0947f 0x11fc4f643d18a1e 0x277630e89dc88ff) (w 0x27b630d86191219 0x130c3ee84fb0fdd 0xf145644a4590a2 0x137a22cc30d08b2)) (q (w 0x29fc26f4a49952e 0x137e50d8a490986 0x213c3d183cb0f61 0x238c3118914909f) (w 0x4445564a1b93ba 0x101c30186949493 0x52c15346038b36 0xf344584a4b829a))) (q (q (w 0x295e2878513095a 0x48a23ec4ad08f9 0x11340648043003e 0x272c557816d0896) (w 0x3bc394871d12c2 0x3bc043816c8087 0x6fc00785508193 0x1a4c222848e8247)) (q (w 0x4c007813e888b 0x188c313890c8aa3 0x2976311881e94b7 0x299e4f582c3001d) (w 0x10941be8083025d 0x123c248859b081a 0x2adc4fd833d12c2 0x12bc0ea80530d46))))) (q (q (q (q (w 0xec2097c6230222 0x11140b043b18586 0x2922206cab712da 0x12042254445895e) (w 0x25b455b81610a12 0x17e4253878e9493 0x1a8a538c6490c9a 0x188445f4a798c46)) (q (w 0x27ac1024a7d9176 0x12641534a8b854a 0x23fc36d4a8f8c9a 0x4ac091858c952f) (w 0x15616180549533 0x22ea50fc2c3143d 0xdb254dc8b10c4e 0x16241024a9d8586))) (q (q (w 0x17b450f84a500c2 0x4c432582a70c9a 0x1861ea84d3058a 0x16264a48a61156d) (w 0x14bc13a8a1f0ec5 0x270a50fc9e5054e 0x2986182830709ca 0x162254fc2c3143d)) (q (w 0x2444485845b0c42 0x244c25688de954f 0x1ed425687a6955b 0x2a065408820956b) (w 0x15e05d8057027d 0x2ee3fd811111bd 0x215255cc8d70989 0x242c043816b095e)))) (q (q (q (w 0x1fec40e80bb11be 0x17441f484e49577 0x12bc42a859a87d3 0x48c2a882aa90ab) (w 0x1346268864c9583 0x16bc54e843f07d1 0x2282132c26508e2 0xfa617388911486)) (q (w 0x100a561c4a70a21 0x25842cd4ac58216 0x76c010823a9593 0x30c08d82a90cde) (w 0xefc0b587590216 0x1aec4b0846308ce 0x29e455b8639145a 0x1fcc3ef87fd0c46))) (q (q (w 0x1032010c0870fce 0x2782061c11d0c56 0x140427c882108b6 0x1bbe13586ee93c3) (w 0x183a566c61f11c5 0x28ea568c53b0a6e 0x276c2cd4117822e 0xa941d881229477)) (q (w 0x11fe243847e95a7 0x1dac33780f30895 0x17e4307833f0eb2 0x129c25584a90c96) (w 0x2adc4a7892d138a 0x272c24440f3936a 0x121e394871d12c2 0x11fe243847f0a1d)))))) (q (q (q (q (q (w 0x3d40b5811b01e5 0x3d63518a2d12c2 0x14c4fd837d0921 0x23821bec4ab03aa) (w 0x121e52d88dd0c42 0x12260028007027d 0x25e2254c52f1581 0x10444c142c18582)) (q (w 0x4c00b44ab854e 0x138433240178012 0x12bc061460f859a 0x25e63158acc8ccb) (w 0x14ba560c9331171 0x2612566c5d11442 0x26c256bc2e305ca 0xf6a56dc12d0252))) (q (q (w 0x20421edc6d50dee 0x22c237bc4f90a02 0x2b7637b880d09f6 0x6ea572c621103d) (w 0x2a2c3a68133039a 0x2a443c282a713d6 0x6d2545c2750e76 0x1f14575c74d039a)) (q (w 0x2a4415389eb0266 0x24e2577c4fb04ea 0x58c24743c5878a 0x272c22741638922) (w 0x18c4309444f93ea 0x238c313890e9273 0x165445e49bf937e 0x4ac28b4af19176)))) (q (q (q (w 0x13ec2808123001e 0x2bd6313881a95e7 0x3c00480130e35 0x2bde18988808e37) (w 0x1c6007800900e1 0x237257cc5f90125 0x22257dc90f095a 0x123257fc58d042e)) (q (w 0x1236178801105da 0x2bfc2c5838d0c99 0x2c1e112858c9603 0x1932580cb0114a9) (w 0x162c57f8b09892e 0x2ae0f280aa95ff 0x259e24182ff12cd 0xed2585c4af159d))) (q (q (w 0x173a1b8c1e506e2 0xda42494b0d844a 0x2c021b4c6270236 0x8540914aff95fe) (w 0x2c3e53d881a9603 0x2c46137862909ad 0x17d444386291219 0xafc4f2852e8beb)) (q (w 0x234431088cc9627 0x2c5e27b88c4962b 0x243a58cc2c907c1 0xaec0914b1b8c42) (w 0x1c5258ec2a70556 0x2b2658581831592 0x2c7e1b1811112e9 0x2c8629780130f89))))) (q (q (q (q (w 0x1e8a591c45b1291 0x16fa592c80d0eda 0x20443f780870306 0x1eba593c8791162) (w 0x1e7a594c90314be 0x22ea52fc88114be 0xb240954b2b8c52 0x2cbe2fc8b22965b)) (q (w 0x2cc625789a10b35 0x2cce40d8629100d 0x2cd60c181890f2d 0x2a3e4f28ad3151d) (w 0x2882119c2331039 0xafc2f1864b0932 0x2ce629787c4966f 0x2c8627d84ff1641))) (q (q (w 0x220a381c10f0e05 0x166c5934b3b8c3e 0x18a430d8888967b 0x198432d8912967f) (w 0x21d44bf88ba9683 0x22140f2890a9687 0x15242ae8902968b 0x171c2e4857b0ac2)) (q (w 0xe9c1d4830b168a 0x8e45a182370382 0x19543a786bb133a 0x20822bdc9410d46) (w 0x227a5a1c88912fa 0xc04182853f07e6 0x2c860958b20913f 0x20d25a2c52f0acd)))) (q (q (q (w 0x19325a3c4a909ee 0x16d43cc4ac39586 0x21c40345b5966a 0x25e44d44b3590ea) (w 0x26a60c18ad892f3 0x2cf62df8b3d0fc9 0x2d26403862b1021 0x4ac57985410111)) (q (w 0x9bc30f88529697 0x189430f8914969b 0x222430c8886969f 0x18743d34b4f969e) (w 0x145c20c812296a3 0x2d443da44198256 0x168c5968afe96a3 0x2d4e0c087f095ff))) (q (q (w 0x2323c6c78d10ed 0x20743cc880f08b6 0x29a4591408d8466 0x16ca534c7310442) (w 0x2d245344b2f965e 0x1bda5aac50109f2 0x1d0257ac50115ea 0x140419d4b578576)) (q (w 0x140452e86f68677 0x30c350840c94bb 0x203c38389e08187 0x221a350c4fd0a02) (w 0x1f024f0c6230c56 0x23825acc7cb024a 0x2d6e4f088790c4a 0x2d764f28a9d0a5d))))))) (q (q (q (q (q (q (w 0x1f2c3e0896f0f71 0x26342db4b5f8f8e 0x168c2d784d704de 0x1f025b0c64d0b26) (w 0x1f025b1c7cb0c56 0xdec37687cb131a 0x19544a78a6308ba 0x188c3ec46ed92f6)) (q (w 0x117423f4b658f96 0x292622e80ef1492 0x233c32685af1069 0x182e287860b094e) (w 0x25f40b58ac510ed 0x1e4305872912c2 0x4ac59c460b8f4a 0xb7c1308ac58026))) (q (q (w 0x109c55c4b398336 0x144c28783d70706 0x1dd40b689230e3a 0x3bc3838a3f0f4e) (w 0x2441c43d79122 0x98451fc013001e 0x23641eb819b05be 0xf5e0a287071492)) (q (w 0x230c1658b390c15 0x188c2c4460b9192 0xf5c461860b11a2 0xdcc16587070c5e) (w 0x3040d743d78a0a 0x11fc5b187d501ce 0x1e5403c80f50c4e 0x1f3c1b982cb1672)))) (q (q (q (w 0x1f2c3e187d10f76 0x3ca23fc5050f92 0x2d9407a807f0106 0x1f243e187cb08fe) (w 0xdcc1eb87cf0f76 0x13f427c87070a0a 0x36c57a40f38596 0xf642b1894f1032)) (q (w 0x1174383881d011a 0x1e643dc84fd101e 0x5441928730811b 0x13e459c808d01b7) (w 0x3cc27e82cb102e 0x23452e8588811b 0x3cc40787b908ba 0x23616584fd0e0e))) (q (q (w 0x61c3ca82610945 0x30457a40f38312 0x203c534873116aa 0x2340be82df01e6) (w 0x23627e87070596 0x22043fb866511b5 0x10ac034814881eb 0x1a0437d840f05ea)) (q (w 0xe03f86690006 0x24cc46f856301e9 0x25ec30a8561131e 0x24b418583bd16b6) (w 0x1a5c3ab8afd02c2 0x1fbc43c89a9021e 0x30a034cb591492 0x1edc3e58b63095e))))) (q (q (q (q (w 0x21da034c06901de 0x1a43f688c31606 0x2b4a034c50506e6 0x584538848704ea) (w 0x287c085850514c2 0x3d631385888187 0x233217ac7cb0faa 0xbd407788c301ea)) (q (w 0xafc25480c10186 0x1414530837300d2 0x13e404684fd0e0e 0x9d42a882a680d3) (w 0x2bd452e83eb0e0a 0xcec22e8ab71692 0x1c1c034880f0f72 0x13e40468a6109fa))) (q (q (w 0x60c3db40698a0a 0x6343ee40c3830e 0x1a4061c0c30f72 0x23ec0384069811a) (w 0x135c2d18a7080e3 0x3d624688a2811b 0x21d4359862902c1 0x3241e5893e85eb)) (q (w 0x15842b18ac0864b 0xc2c49688bf0c2a 0x5843ab86970c4a 0x1fac35988bb1352) (w 0x3bc383832510ea 0xf2c0878ad48677 0x1f5c3e387c1010e 0x1e343c043d78f6e)))) (q (q (q (w 0x1c457f8b1087b3 0x128c07783250d5e 0xafc16489190b6e 0xfae282822b06e6) (w 0x1c1c45e82f50675 0x17e455f42f581de 0x2a24488890b120a 0x189431483fd0626)) (q (w 0x16244c08757125a 0x32444286b70d2e 0x1c1c1eb82f5064a 0x16bc43984d085eb) (w 0x2c4431481bd04c6 0x3d4268433b8af2 0x2340de82630b5e 0x8ac17a85890676))) (q (q (w 0x29f42c4408d8e0e 0x136c2b187d281eb 0x2a9c0db80f5064a 0x2d7408183990b26) (w 0xa0429782750c9a 0x279450f8a8f0932 0x14141b98503011a 0x2522046c70707d6)) (q (w 0x30413a85f9162a 0x3d641a8a8f166e 0xf2c32685af119d 0x1c742878513094e) (w 0x3d43c6816b1246 0x2344578835010e 0x1414281837307d6 0x161411a408d8e0e)))))) (q (q (q (q (q (w 0x28f449685210c2e 0x76c2fc81c10d76 0x1c7439083fd0bee 0x25a41978a910e52) (w 0x39c2878ae704ea 0x4bc22284af117e 0x2a6c3f588bb0ad2 0x22d445e88311116)) (q (w 0x3d627b87070456 0x3d4043832b1575 0x68a07ac4f70e0e 0x1f1a11acae904ca) (w 0x2cc448e426588d2 0x24a413280870796 0x42c11a80f51236 0x1c1c50f84a90182))) (q (q (w 0x141404684f714c2 0x166c3b6800281eb 0x2b9c39489610d22 0x4bc07480ed0a1e) (w 0x18ac1048445095e 0x1fac35985b70ad2 0x21d445a88311116 0x2cf2001c4430e0e)) (q (w 0xf2c4b5412f8e0e 0x248c38e850f0a26 0xf5c0018087025e 0x1f1a11ac4f70e0e) (w 0xdb431e40038006 0x248c38e850f094e 0x8d40018087025e 0xe28284f714c2)))) (q (q (q (w 0x11a43ea87610f29 0x226c1de83cd1252 0x24742578b0b1662 0x1a5449189fb0e3a) (w 0x246c1328087025e 0x1c1c28280f50006 0x20e2001c08d09ee 0x21c20c872710aa)) (q (w 0x1c6c009800f0012 0x1c1c00182c90b6e 0x141404684f714c2 0x9d4572881a8007) (w 0x1cc41648a8f0182 0x143c49b8a88811b 0x193432484a70bf2 0x16240468b330b52))) (q (q (w 0xb242828503101e 0x2363dc84690e62 0x206c07ac62714f5 0xb2450f80c10216) (w 0x2d242c4412f8e62 0x143c38e89a5025e 0x23427b8811095e 0x203439882c908d2)) (q (w 0x1c1c00187dd0f72 0x2cac59140038186 0x16dc457887507ce 0x8d6427893a825f) (w 0x26ec17acb111645 0x17e411a819b132e 0x1c2195c2cb0c96 0x265c1f384a3064a))))) (q (q (q (q (w 0xdcc11a832b0336 0x192c2fc812f0a0a 0xbd441a412f8596 0x17e409785af0b46) (w 0x134c030864d0c96 0x1c1c282822b0a06 0x2a6c2c440618596 0x4be27b85b70182)) (q (w 0x8d64dd819b109d 0x1934569852f16ba 0x1c742878513094e 0x4bc043816b1246) (w 0xb2c50f810b13ca 0xa0c2f68452825f 0xc2c326864b15a6 0xf2c44d83a9094e))) (q (q (w 0x52c57442f593ca 0x48c152432b953a 0xbd4494832b0a5e 0x1a64491899d0e3a) (w 0x1154132808702d6 0x279450f810b025e 0x8d2097c2cb0a0a 0x8d62878513094e)) (q (w 0x20ba17ac19b0e81 0x248c38e823504c6 0x47417a869f02d6 0x22342db88750ad2) (w 0xcae1658707116e 0xcee3cf896f0f4d 0x8e42b681a70d35 0x237a0d3c2510b92)))) (q (q (q (w 0x69a1b6c88512de 0xb9419d836d0f12 0xe9c07480ed0096 0x19d45af816d02d6) (w 0x1c8c35d896113ea 0x8d442787290e3a 0x21c165870705ea 0x69e46c8a3e8097)) (q (w 0x144c394896112de 0x12c13780710796 0x12e030832b09ee 0xbd42d7826314a5) (w 0x2d8211ac2cb0c1e 0x1cfc38e850f094e 0x69c4be86951246 0x21c025823504de))) (q (q (w 0x13dc16585050656 0x11a45af404b80c2 0x9ec23487d48657 0x226c1ac8363094e) (w 0x8d44278929074e 0x994165850505ea 0xdb623484a28677 0x248c4ce871d0676)) (q (w 0x2474043832b0d32 0x13dc097804b04ca 0x12e001870700c2 0x8d4110884f1585) (w 0x1e52030c2cb0a0a 0x144413283cd08d2 0x3cc16f412f8a1e 0xc165804b02fa))))))))) (q (q (q (q (q (q (q (q (w 0x192424f88248097 0x1e242c983631032 0x207442780290d62 0x204434f87990466) (w 0x13dc17a823508d2 0xb2c383808d0e62 0x203428287b90006 0x98439840298096)) (q (w 0x5f40c882df0f32 0x12c3dc8029011b 0x2ba001c0030596 0xa014c9610d0a) (w 0x25ec2bd400380d2 0xe9c4b4835912c6 0x8844278649104a 0x27d428282f5046a))) (q (q (w 0x8dc0ed82cb0e3a 0x12e39486bb049a 0x135c13784110a2d 0x69c4a086270c56) (w 0x8dc0ed804b0256 0xb2c39486bb0e3a 0xc8c324404b849a 0x8d4034c221109e)) (q (w 0x2be165850505ea 0x135c13784110831 0x69c4a086270c56 0x64c16f8373015e) (w 0x13fc27d85050596 0x21da057c71d0a02 0x9ea191c7ed115a 0x21cc44085a90172)))) (q (q (q (w 0x250431589e112f6 0x27d41d383590d56 0x140427f84fb0646 0x2bbc02282de8647) (w 0x287c060817702e2 0x1c7427f83230657 0x1932191c2c9015e 0x98c1f082018402)) (q (w 0xcee16485af08e2 0x164c2d483b10dd9 0x17e42ae86490502 0x236c30a86130ac2) (w 0xc2c19188c30d56 0x27d428084ff0752 0xb24390892d0e3a 0x141427d80af0676))) (q (q (w 0xf5e13081968647 0x1414191833b109d 0xf5c057850109f6 0x13fc28283730592) (w 0x135c53786dc8647 0xf865798b210026 0x189c3cf80c10f5d 0xcec4278941115a)) (q (w 0x1f43d387970a0a 0xf84164832307ae 0x141438e80af14c2 0xb7a057c50109f6) (w 0xf5c280819300c2 0x213c28940618592 0x18428283730676 0x13fc27d82c907ae))))) (q (q (q (q (w 0x296c2c440618a02 0x1c6c5798b210596 0x143c25384af1386 0x128c0d3883508ba) (w 0x13fc27d80af00c2 0x88453a8648815f 0xc8e164819305be 0x22b454d80c110e9)) (q (w 0x141419d884f1282 0x1c8449683230fd6 0xb2403083d70e3a 0x2bc2db8add06f6) (w 0x140427f84fb02b2 0x8d403482de80c3 0xf5c28085050326 0x2be44d540698592))) (q (q (w 0x141443c8953031e 0x1a419d832b004a 0x13fc27d850506e6 0x1a616483d70a02) (w 0x279429781230bbd 0x9bc0c7c2bf015f 0x186030802500d2 0x1e9c3cf862b1281)) (q (w 0x12e38e804b00fa 0x1a63e481910f49 0x9a442783371375 0x5e3d5801684d3) (w 0x9a411a84a30322 0x141411583730096 0x12e0be82cb05be 0x9bc5a5862b165d)))) (q (q (q (w 0x9841338997034e 0x13fc27d822b0096 0x5f416582df0a02 0x49c50f404b80c2) (w 0x64417a87a2846b 0x8d402587c70b6e 0x12e03085010596 0x19dc3db81910f2d)) (q (w 0x128c0c6871a84d3 0xcae16483d68647 0xcde53082690646 0x18427d85050096) (w 0xbd40c8879e8097 0xb2c11a826f0f82 0x9427d8505066e 0xe00180610096))) (q (q (w 0x12e15c821b0109 0x18639882f50f31 0x214a042c2f504dd 0xf3455a84ad05ea) (w 0x8d623d85130a1e 0x13f4350876d0f49 0x13f443a4337964a 0x16dc27e88348677)) (q (w 0x230427e88d286f7 0x248c38e850f095a 0x253411a4337866e 0xcee19d887687c3) (w 0xf841bd82f5066e 0x1e5219bc47b12f2 0x2abc1f5c4a305ea 0x1e7a215c11d0eda)))))) (q (q (q (q (q (w 0x1b0417a816d00f2 0x1a844b8842b04de 0x141419b84430a06 0x1f6a19bc47b12f2) (w 0xbd41b6442b88d2 0xdb44a6812e86db 0xdcc27e842b095a 0x11ec4bc8505066e)) (q (w 0x27dc4bc8ab6866f 0x1f0222ec47b0a0a 0x132431f447f88d2 0xd8c29d842f03ba) (w 0x1dec19e83cb05ca 0xa541be847d0672 0x1a0c159894100a6 0x10ac27e826508fe))) (q (q (w 0x27dc4bc83731236 0x77622e847b0a0a 0x15a44574337866e 0x69c17a87a6885f) (w 0x20d417a87a488fb 0x21da246c47d09ee 0x25e427b88d30c3e 0x10bc24683cd129e)) (q (w 0x1f6c0648820895f 0x209c43880428993 0x132430f88070f82 0x1ca44b0871d1282) (w 0xbd434f816c8ad3 0x2b743e385b701de 0x51439489610ad2 0xbd449c8a7e8ad3)))) (q (q (q (w 0x1abc34b8b4d125a 0x1841f580ef0192 0x15a42878513079a 0x28b22b4c337095e) (w 0x3bc17a861f0d3e 0x23043e385b710ea 0xcdc257856915ba 0xf443008670895f)) (q (w 0x1a2438e86130072 0x5b434b8923125a 0x230c077820900f2 0x224446b81a708fa) (w 0x1a8447188370f96 0xcdc25784f909fa 0xdcc27b891c87a3 0xf6440744af8a0a))) (q (q (w 0xf662178b2709ee 0x27dc27b877d11a5 0x13f446145698a0a 0x1ca44b083d909f2) (w 0x1f021ecc5690a1e 0x250430f88070192 0x1ca44b0871d0992 0x1f1c3598aae8af7)) (q (w 0x1fbc07789a88b0b 0x161427c87cb10f2 0x1ca44b0857b15ba 0x1eda2bdc4af07b2) (w 0x13242618a450192 0x243c24d89128b13 0x130c30f87e48937 0x25b459f8b4d0936))))) (q (q (q (q (w 0xef41e5858913b6 0x1fac26188c08937 0x137c24dc49b0bdb 0x144c28789f709f2) (w 0x12bc1e883d90af6 0x1ee219bc505066e 0x5f416f80f3011a 0x29fa079c337011b)) (q (w 0xcde289850f095a 0xf343d384f70f49 0x13a455643d1885e 0x143c42784f9156a) (w 0x12b4215460b8a26 0x1794566460f825e 0x28343d581ae8c2f 0xa9c141861704c6))) (q (q (w 0x110c26f85030262 0xef4282860b07a2 0x99c03843d18a26 0xb7c2db83250c2f) (w 0xbd41f58061091a 0x185a192c0a90336 0x210448943eb84c2 0x185430985610c62)) (q (w 0x1a5c4ed892d12da 0x15a42f683cb0b12 0x143c1de83d1064a 0xf4607984af0a26) (w 0x230219bc60f066d 0x143c42884ad046a 0x16641a68056846b 0x288410d82270912)))) (q (q (q (w 0x21042f285d10952 0x144449483eb077a 0xdb413288511136 0xf4423d8337046a) (w 0x174a02bc0f30a0a 0x182c34b8263040e 0x3bc17a807902da 0x1f2c0d3847d1186)) (q (w 0x143c4fb8513077a 0x234a103c50506e6 0x81c25687db1492 0x13f435083730a1e) (w 0x15e282805709f2 0x16dc27b80c91069 0x81e0d387310946 0x42c098816b1021))) (q (q (w 0x132430d87d4844f 0x2c5450b8a7d0192 0x289c470423592da 0x9d411a84f711c6) (w 0x89c11ac2a700c6 0x25844cd84af040e 0x89e07980570e52 0x39c58288ff035d)) (q (w 0x1cc4095816d06d6 0xf4658288be869b 0x18c13a8a5b1281 0xf3431c43eb854e) (w 0x1e644068a810c3a 0xfac085816b1042 0x266c113847b069a 0x15c394871d12c2))))))) (q (q (q (q (q (q (w 0x207a113c69f01e6 0x42c0b58821144e 0x81c10a89690552 0x2c3a246c2df095e) (w 0x5ac1e88a1b0b1e 0x854085896906aa 0xd3442883eb0442 0x68c16f848d08f6)) (q (w 0x266c282869f044e 0x1ca438e89a512c2 0xd32113c0f300ae 0x18419285b7010e) (w 0x25844cd836d05ea 0x2a407980570e52 0x3bc2174061844e 0x5ac0b480870f8e))) (q (q (w 0x25b451b89688153 0x2a44108a27103e 0x12bc10382350216 0x15c39489611336) (w 0x9d401040a981e6 0x166c08587eb054e 0x108c298402182d6 0xf44582813d081e)) (q (w 0x3a433786fd07fa 0x222c13284450f22 0x1fac46087c71062 0x84043807f0106) (w 0x372010c44310a2 0x208403fc7b908d2 0x2a423d85030042 0x25844cd850500c2)))) (q (q (q (w 0x15c394871d134a 0x764336402181e6 0x5b4084810d0c02 0x2abc54486150086) (w 0x69c461820901de 0x20dc3e5889111ae 0x1ca4345896111c6 0x2a22021c721125a)) (q (w 0x4ac1bd836b047a 0x296c4b640618946 0x20e153806304ea 0x1ed2054c16b0216) (w 0x42628283731416 0x234c46785ad1199 0x17e42aa83e3081a 0xcbc54889bf0e9a))) (q (q (w 0x14144fb870506d6 0x43450d896c821b 0x20c085816901ce 0x2a403c810905ea) (w 0x1a841b9804300c2 0x841cd84f909fa 0x266c4b089d9125a 0x15c394871f0e42)) (q (w 0x3cc14585050456 0x126c2874021811a 0x15ec25783d90a26 0x27dc2bd850e8087) (w 0x15e28281a7058e 0x128c13780ef00d9 0x11744bc82c70fc6 0x81a02bc37300ae))))) (q (q (q (q (w 0x2aac4b7406192e2 0x16dc2348061095a 0x214c251826f169a 0xf62036c2c7139e) (w 0x12bc021857b09be 0x1a82021c06d03ba 0x10c27c84fd00ae 0x13e403040438a0a)) (q (w 0x186421689f7095a 0x128c095836b152e 0x10c15e82bb10a6 0x10e01082ad0a0a) (w 0x273c16381870945 0x8601080430186 0x10e13283cb1251 0x15e282850f0a22))) (q (q (w 0x1860c481910f71 0x1843cc81870f29 0xb1c1e6847c80c3 0x140427d81a71162) (w 0x13fc2828373129e 0x214c16383e080db 0x37428283731182 0x140427d897900da)) (q (w 0x1b627f850506e6 0x85411e8a1b10b1 0x33c16f82a904ea 0x141403682bd024e) (w 0x840c984ff09f6 0x20e50d8ab680db 0x1b44fb8373156d 0x13ec4bc84ff0a0a)))) (q (q (q (w 0x1f43d3408d8042 0x5dc54540a99162 0x14f415d8705163a 0x23413a836b0ace) (w 0x13fc11583730106 0x13ec282806d13ee 0x6343f5406d8042 0x2d1436d40838f8e)) (q (w 0x214c44f808d944e 0x140413382631696 0x3ce27f822b06e6 0x16dc03884ad08e9) (w 0x1f6a084c1a710a6 0x2ad40c887cb095a 0x14141b9884f0282 0xb7c079810907ae))) (q (q (w 0x13ec4bc817d0a02 0x3ce27f850506e6 0x214a086ca27152d 0xef40a0408d811a) (w 0xb1c11289f70ba2 0x13ec4bc85e5011a 0x3cc27f850506e6 0x1f5c0c687fa811b)) (q (w 0xb1c4fb808308ea 0x3cc16b808d0212 0x13ec282897906e6 0x1b4010850109fe) (w 0x4ac1b5810c8107 0x49c154408d90a6 0x2341eb821504d2 0x1fd2046c17d05be)))))) (q (q (q (q (q (w 0x3ce19184a3031a 0x234084c2bd0576 0x13fc282808306e6 0x220a010c06d0042) (w 0x1f44b381790a56 0x21d4439879f14be 0x21e427f88770a02 0x1b638384fb004a)) (q (w 0x18fc2e783c71109 0xf5c13082ad044a 0x18042b0888700da 0x9bc2fc85fb0bfe) (w 0x27644968a890c2a 0x1c7438f872113ea 0x21dc43c84ad00d6 0x22243e0882710e2))) (q (q (w 0xdcc27d8653004a 0x8438384ff0a0a 0x26ac1b5823c80d7 0x69c429812b095a) (w 0x64c09389b880db 0x5c451085868107 0xe9a046cae904c6 0x2a624888b10152)) (q (w 0x1fac458827f117d 0xeb4470410d915e 0x1fbc471883711be 0xd8c59488cc8283) (w 0x101429b810d0282 0xd644b18399036e 0xa0408580a905ca 0x8544b482a50552)))) (q (q (q (w 0x14144fb806d0ca6 0x213c38e89a513ea 0x43644881408153 0x1e8c45e89511171) (w 0x1f433941418f8e 0x5044d589a3064e 0x6dc2028537021a 0x18c14082750732)) (q (w 0x2a416f8171054e 0x27d4496808d109e 0x27dc287871d0e42 0x13ec03683d70106) (w 0x13fc28283730a02 0x18e03580210e0e 0x1ac03182bb00d9 0x13fc282837309f6))) (q (q (w 0x9ba031c0210e0e 0x1f943cf8085058e 0x1ae3e0818d0322 0x1eac02c808f1085) (w 0x5ec1808305060e 0xaa414182730a5e 0x3cc0c88127019e 0x1660be84a3037e)) (q (w 0x1641eb808304d1 0x94031806b0212 0x18fa010c0210e0e 0x8202cc8c115e2) (w 0x2cfc59d40038006 0x18e16381a68043 0x26d2035c31309d9 0x168c044406d8636))))) (q (q (q (q (w 0x22615d8704810b 0x2452015c02b1521 0x243a046c9ed1636 0x265a010cb3f0042) (w 0x247452b408f8336 0x4bc19b8ab511c6 0x33e5a188e28153 0x3ce444811d11c5)) (q (w 0x138a084c74d0f09 0x1bc0aa410d8722 0x66c23b406f858e 0x9d40448566824f) (w 0x244c5138910825f 0x22240f2890e82d3 0x5e629f855882ef 0x5ee2978009039d))) (q (q (w 0x3c0df80090161 0x6461dd85b28163 0x22c2049c2c90125 0x1e7a0dfc8750c56) (w 0x73e440888512a2 0xb242d488250125 0x250431984368127 0xf2c2b1895708ea)) (q (w 0x7763a6836a83b3 0x44443c42078e0a 0x8d62b1895e844f 0x214a132c5950999) (w 0x8da13fca970c32 0x1fd438d42379316 0x73e0e787c085eb 0xc061318b0d05bd)))) (q (q (q (w 0x1ba42b180250539 0x185218dc6df1052 0x279a191c3bd0aca 0x13cc3894325858e) (w 0xb0609682c0864f 0xa6a14bc025052d 0x44169429b804a 0xcbe012897e85a7)) (q (w 0x291214cc0250531 0xb1c04143378c5e 0xd2601283488107 0x672066c0d30199) (w 0x197452740d38cb2 0xd3632f83c4833b 0x28a21aac61f0711 0x1c1c011436d8bca))) (q (q (w 0xdee01285d88047 0x12ea1c4c18d07f1 0x942df43ad835a 0xc6601283188777) (w 0x2aa1c3c539070d 0x18ac1b840ab8c4e 0xf160c08b1e86e3 0x24ea1e8c0251391)) (q (w 0x9419c43d78cbe 0xf6601284848673 0x180a1f0c1bd105d 0x61401443e38c46) (w 0xfae32f84be8053 0x3c20b1c62302c5 0x5416940f1804a 0xeb629d83ac85a7)))))))) (q (q (q (q (q (q (w 0x2aa064c2d50191 0x19643bc40ab804a 0x101616a86ae87f3 0x251a166c2cd07c1) (w 0xbfc52043e18cb6 0x3ec07b81b0881b 0x233c1218a88881f 0x27940bd42438fae)) (q (w 0x19e414b417b857e 0x10be2ca88ea885b 0x1f3221bc9250539 0x112440c444581de) (w 0x117626584828893 0x11de3cf862b0f4d 0x1cda23ec0ef15b1 0x44c3ff44858566))) (q (q (w 0x21e425c87e4891b 0xa7451381d28937 0x1e9c0c287ca83a7 0x6143cb44bb9022) (w 0x132657087b8897f 0x137e40e817f0ff5 0x12fe264817f097d 0xeea29bc31311b5)) (q (w 0x15965ad896d13b6 0xdea2bdc3cf0d55 0xaec2b3437b879e 0x161e08985ca8acf) (w 0x162646684610fa9 0x25a416f8215015d 0x11744e140af857e 0x181a22ec543060e)))) (q (q (q (w 0x26620cec19d1262 0x116c43d45ad8222 0x74c0eb45b390ee 0x11f43fd41d3853a) (w 0x14920ebc7d7103a 0x27641aa415782ae 0x18ec25c89ac86ab 0x16fe31d89a70c7e)) (q (w 0x2304431807b09d9 0x234c41087b50fb6 0x4ac19645cb88c2 0x2d4c40945d984ae) (w 0x5a22dac5b50f52 0x97c2f4416983a6 0x11f440c41d39552 0x232c44087d30fee))) (q (q (w 0x233c0eb88848bd3 0x180e16389d283af 0x72416f877f0de1 0x137c3eb45d98bb2) (w 0x1ab42ed87528c17 0x44406a45db8ac6 0x183e48d87f081ab 0x1b6230bc2c70c8d)) (q (w 0x9441bd46318c06 0xacc087829686f7 0x204425c8586852f 0x2074403881b0fba) (w 0x18ce08e859c8b0f 0x191a31dc10b1529 0x1c0c486463d864a 0x712332c7fd110e))))) (q (q (q (q (w 0x19fc13886a90002 0x14e44c341c58356 0x9f40e881c50a6a 0x2ac14c823b0422) (w 0x1ae40e2c1e5065e 0x1a5434c86c70e7e 0x1344ab4211823a 0x136a138c81d1032)) (q (w 0x1e84380427d8ac6 0x14b40c8429984be 0xcbe13580aa8323 0x20643cc85db1019) (w 0x1e62296c233103a 0x12fc26487dd0316 0x20d422d8646897f 0x9bc3128a968993))) (q (q (w 0x21ec31288ee8a73 0x16b62d680c48bb7 0x21c012821112dd 0xb7c05780448423) (w 0xb243a04045857e 0x48a334c26f0c4b 0x9140a1866d83de 0x50e13982810efe)) (q (w 0x22c2338c1b102e5 0x20e233bc875024a 0xdd233fc8290c56 0x104c2f941ff83fe) (w 0x1d341f685f486eb 0x6ac1e8882687db 0x169412d41ab8352 0x104e08784c484b7)))) (q (q (q (w 0x35e06b80d90bed 0x20321d7c3af06ed 0x2044540881b01ea 0x1a0645384e2898b) (w 0xdd2336c66d0495 0x106c2fb43758c0a 0xf41ab468584ee 0x14fc2a085cc8d23)) (q (w 0x5e60bc85068d37 0x20343f5829710e9 0x141e1318122852f 0x229c4fe84d90091) (w 0xdee03e837a89b3 0x21b2338c1bb0ce1 0x6d433846a195be 0x197432b89128ce3))) (q (q (w 0x230407a88e28d53 0x123447146ab921e 0x1abe53985d0891b 0x1d404382f70a49) (w 0x2034521881a85ef 0x47424746db9022 0x436206810c8dbb 0x1e8a376c40d09c5)) (q (w 0x203445d88b10a1a 0x1b0c409450d9166 0xf4a030c0610f9a 0x1dec2c080f5051e) (w 0x25b44a08a630d26 0x165432c8025063e 0x237c4ad881c851f 0x94377843c8d87)))))) (q (q (q (q (q (w 0x7c629e81f0887b 0xbfe17e82ff09c5 0x1a02377cab301e9 0x1a0605c852b072a) (w 0x1bc61e689a10dd5 0x27ec4be839f0769 0x1a8c0ea829312c2 0xe443f04293804a)) (q (w 0x131408f8a148df7 0x27ec2128467077e 0x75436d80dd00a6 0x20541458979004a) (w 0x66c37640dd901a 0x72416f86fb0d5e 0x175c25380dc877f 0xc945a240dd9026))) (q (q (w 0x3740be881709ce 0x37627f84f10886 0x25f4292807513e5 0x3d438a896112de) (w 0x47414588b311d6 0x1034059832488cf 0x1abc12484e3168a 0x97c0e485e50df6)) (q (w 0x129c23380030a4a 0x74a206c4e70516 0x5f431e83250006 0x2a12206c4e7081a) (w 0xc141c8c391072a 0x10343a688a709c6 0x143400d440d85fe 0x94126826704be)))) (q (q (q (w 0x13c420680dc88cf 0x9403f40dd8cae 0x5f4219806080ff 0x204c273807f139e) (w 0x5ba03fc4ff09e2 0xc2c1d0845301ce 0xed41ad87e90a9a 0x2a0c15782b10a42)) (q (w 0x10d4453896113f6 0x7544da843d0846 0x23a41c884e30d46 0x239c44a883b1166) (w 0xa2c4bc8025094e 0x74a206c11d05fe 0x108e001852504b6 0x374340828b081a))) (q (q (w 0x1fe32b807f09e2 0xc292825f077d 0x139c145806309ce 0xe44271406391aa) (w 0xbfc031874d114e 0x1a04211406391b2 0x235432d806301bb 0x18e14584f100fe)) (q (w 0x9425386c90d55 0x3740fc828b12f2 0x208408e88f103f2 0x13c403188e309fe) (w 0xd8c14740638516 0xacc089843c80ff 0xa3e36e86da81bb 0x9dc0e486e70489))))) (q (q (q (q (w 0x261c2dd852503b6 0x17bc2f985210e9a 0x13fc40686dd07fa 0x22f445d84cd0bf2) (w 0x27ec14588b715e2 0x9432b81d50e7e 0x1fe03f86c28567 0xf440b7808703d9)) (q (w 0x1d6406580c70d6a 0xd941ad82b1142a 0xed436e83e108c6 0x206c23a834d023a) (w 0x1fc47588f51216 0x266c15983e909fe 0x25b44b0867913f6 0x175c22186a303aa))) (q (q (w 0x195c1458979004a 0x1fe03184a709e2 0x11d4132860d12b9 0x237427888d50796) (w 0x129c03f88b111be 0x195c1458979004a 0x249c23a407f80c6 0x61c3eb41ed91d2)) (q (w 0x23b445e881d0526 0x56c18b866e84cb 0x118c06985210eb2 0x7641a6856309b2) (w 0x20344048801102e 0x47c40988151032 0x266c2538121023a 0x2a0c4a0874f12da)))) (q (q (q (w 0x34e0128657136a 0x20343e3818700ad 0x118c409411f9166 0x7440b782711366) (w 0x17042e480e70c6a 0xe741d0830f08a6 0x158c0ad854f0616 0x124290811f03da)) (q (w 0xabc1fe82e706b2 0x6ac21e848f0922 0x129c27f826501a6 0x27ec351896105fe) (w 0x1d3c4b6899b03aa 0x1a044da8a831282 0x18c32b807f09e2 0x126012828b12f2))) (w 0x5f40cd86f10f59 0x23a400185250c62 0x69c28b004a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8590729263),(4,15302230151),(7,15302230155),(9,15302230163),(11,11543904272),(13,11677450286),(16,138554170097787),(17,1135030813706141759),(18,516155),(20,8782503735888970096005641551355918),(21,1094477524929470599),(24,96768768532615),(25,1040455770683261063),(27,381132868086438622483239765877504878977034),(28,84628054184646193696653329),(29,16174530623),(33,8855446074953323716689),(34,1139542662825074848),(36,343045005639630267544795933912731721883707),(37,1094503917571096749),(38,10603716638),(39,8707890126871854178443),(40,626464157735231702525732356240),(41,38690127670121865480224800),(42,1139539910891774106),(43,106394327491054646451732512),(44,63143441561285572801942744025963020348),(48,123155906691105),(49,41875611089512437483223254212376281147),(51,1135039062526509102),(52,963849491604750369),(53,2089306092920087722017550950932494),(54,4722915984153504317502),(55,8117346601489736564875),(56,16107536496),(59,12322816898391328563207),(63,343045005903309020637003205540155736694843),(65,102815948333213),(66,76473450479738993033724076),(68,133606434889901),(70,138554707361915),(71,117658281451606),(73,139104463184045),(75,463042471359269038271310643263),(77,10671095886),(78,716150965162065966),(81,37783175023969511833575449),(84,871585958027251672001020698656),(85,94904624852840169098043423),(87,139104529899680),(88,15302230183),(90,8301953677456122576942),(91,38690127647603317721776154),(92,601710194387062244390360170690),(93,8855419025868774957083),(96,139103993028781),(97,86871888371745),(98,12618090910408098652182),(100,86441406191725022686732313),(102,103366643605651),(103,708177872841491411418101317646),(105,38219848527319411045546657256399167514),(106,2170443156859309796560849583915022),(107,133605830647955),(109,139104395444254),(110,601677549331157989900134342685),(111,8892393618396201476263),(117,972895731106103367),(120,276898478962457506218146157910980581873304173252198425),(121,9298140900131283918875),(122,12765628834750780792858),(129,1139539913106481325),(132,1135040712465498290),(134,76170591772482038329360528),(139,136128068440738034159215693611858126782470),(145,15302230187),(146,38688983814345163366719510),(147,11611119761),(149,1859756),(151,138554774479035),(155,725166407867940880),(157,626465670110198494160244326538),(158,134156727763131),(160,8855473096554242121806),(161,842271548421562502),(163,8265069165717538734161),(167,1058448728716075162),(168,132503030710302),(169,6936696433977169379421),(171,12685000750),(174,76473450479740094625972418),(175,21270122611861683782390315890889965599),(176,38690127512462889884794902),(177,57491443542417847953778846112267059206),(180,623994928667391397286040502334),(185,9298240006267967209642),(187,9298212957725321977899),(188,1080990919330308294),(189,9335088432027343880342),(199,16980074668),(200,76473487395749538381136049),(202,316949525504568306160629915662),(203,103365905473681),(206,4280153591239049674800),(210,80273610948643),(211,14631141466),(215,15302230166),(216,873792345753075846),(217,5940563222603443593246),(218,124804368777350),(219,131956899332262),(220,14905419600110310195234),(221,873793445264703622),(223,981897980947685454),(225,6457139642552726405150),(226,33069976172687890742095584227013125315264543670286),(231,8855473085559125844026),(233,16174645294),(234,228707009511486),(235,708174245916458614943048925216),(236,2596457951153642085664914972205118),(238,1135040712465498299),(239,2170465435547780508135207559380998),(244,73449401725068866288173190),(245,10994520702001000833034),(248,1058471821144867020),(250,8634121186418619629703),(252,16913268865),(255,1058470171944280203),(256,42041805158762564721035489333506080924),(257,125356205269134),(258,1053937981860438154),(259,9298253514315520237741),(261,124806382346412),(264,2312459644815663563120083462258719),(265,13577366650333038239821),(268,1058442681200779430),(275,8043618117555973234715),(276,109412288162616967747461162),(278,66801195039290811095335050),(279,851276548451647627),(280,34088149114895),(281,8855148803289835233310),(282,38690127742185506832105520),(283,153519073715405641344901922830),(286,138554706854005),(289,113648325292791357617733744),(295,1657386792527454249),(298,12765561280206010277917),(301,1085496718249025709),(308,85771571437601),(310,1089973375546343570),(311,12483657786),(316,1026942225639678146),(317,1139539913106604205),(318,34156139364757289287933984),(319,138554706854011),(327,3858347459866877254632533302364568387829874747),(328,284753715308046405637148712974),(330,38689020838445948128845853),(331,6369186703063690575630513719590962),(332,1139543212312789167),(333,11585104749883086422042),(334,576527829492760638),(348,1094503917571096746),(352,102815948316811),(358,9335137975471669878941),(360,8523413693231168536710),(361,13087531094),(368,80273610948675),(373,1035941177416278150),(377,9335079443521531822237),(378,11544002588),(379,6862936472677991571471),(383,1135030266232520905),(384,132506721820832),(392,302085178237183203214067548182),(396,27808651491857247890653210),(397,4868347813514909859593998165819480),(398,12027736550504451858438),(399,233104854622267),(400,1062978719843836079),(401,13873037007705393004625),(402,132502762291357),(403,15100133439),(405,139099832049809),(406,131956899332271),(407,94907281256061970101428255),(408,1035945575865442438),(411,702630267856855070),(412,4722915955013493014554),(413,102260353384506),(416,16242229475),(417,14020088509202183315548),(418,38690127755702903992107070),(419,1094503917571219657),(420,227057742012475),(421,783712103579369505),(422,1585320401323024457),(423,9298212923638247186507),(426,126035239624317294332043293),(431,8458366497383761163934009743867930),(432,8043492070650799120522),(436,12765628834200420605963),(437,138554774405307),(438,132506990723248),(439,502631464601378772352898383886),(440,264948790484262715057731133471),(441,15034138713),(442,1139544310817661106),(443,981897982156300426),(444,1053955576194228362),(445,37783101309046414865981457),(446,316949525873633816765106749466),(447,139104529899674),(448,1026923530787463322),(450,13429788193594314203180),(451,307042076882487431396084695084),(452,4612208489314704924697),(455,846779546095444138),(456,8892366596801457397960),(457,2596450512934050888474925373530129),(459,8154384215269987958920),(460,16242262243),(465,12322906976431257542726),(466,127006881423459),(470,4612212995665527406632),(471,8043721780623295242378),(472,1139541010403442861),(474,12765561280205473407007),(477,86446239585456102966550542),(480,102815478497427),(482,279806791001833873330267201553),(483,309519165997612314212440637474),(489,14020088508102268911676),(490,1139531114798727325),(491,522470888995160096),(492,7708172398800220013494626989596701),(493,2271877492634163252125911457742864),(494,7158129430351393734795),(495,103365905473693),(497,19276138641317083673341247239772938254),(498,972895730300797011),(499,1139539913106366621),(501,7708187196958725023771121939087440),(502,8634112174819372064891),(504,124524082349806706056069180),(506,846779546028187787),(507,1080987069898670224),(508,4612194984014522073136),(509,1139544311555875029),(512,1026924631440097455),(513,133603280773274),(514,38690127589032329954451478),(517,9039899944967549214752),(519,873792346625597578),(520,1058449279075721355),(521,168796671229219737063168262052864283893787),(522,73450656243290664481652930),(523,4280162596238945411122),(524,1058465773025329290),(527,981902380739747986),(528,1089988771796639890),(529,8892389115896756437089),(532,111225787599529900205940815),(533,138546787393625),(534,15975429839976319565850),(535,8634085101539662078048),(537,132503768924305),(539,569520122640089329840415244350),(544,16443654293),(546,1008859098927849495),(548,8486430102296889712670),(551,562165413741641321675455296180960576946210),(555,792729752825897095),(556,38689205287875036433350678),(558,9335147001915733975254),(559,309520375071023889232731373602),(563,4888640138126327736814152119337019),(566,1693415588204372009),(568,1139544862318100653),(569,15034163414),(570,36876406899306595483246654),(571,981886983012835344),(574,86441406101644783734988825),(575,102261091672122),(577,9003105606939157643476),(578,309521885268842519209911230489),(579,133056612221051),(580,981871590655615111),(582,9298140883638609731611),(589,8043618171438351753274),(590,1085463729074946190),(591,1094501713648107550),(592,316947410032034517435277623310),(593,1409048),(596,8412697185146203521180),(597,601709890642780653209114591366),(599,6510297177),(605,981871589849776161),(607,86871888756769),(612,123159665016921),(614,38690238463189494440624190),(615,8265136760399987286172),(616,626470506366924344422225641648),(619,15704883306),(621,34156139369260888915304480),(623,8855148809891132743705),(627,1135030266232520860),(628,12987016787981636993041),(629,623989789920938289459811844252),(630,217903743633626957657296543758),(643,132506453418155),(644,3514711),(651,8670987648019868237962),(658,12483674158),(659,194621209362531),(660,194621209395299),(662,4868347819559981706543211492007966),(663,15302287532),(664,16913440980),(667,8486484108109022879815),(668,133053390618747),(675,316940156034318402448647249937),(680,8412697176898926772379),(690,40213568898348148663264755358831468558),(691,1135040709445247154),(692,1134992874514653270),(695,72846488431829688939323532),(697,16108036326),(698,1085471425857708205),(699,16108036296),(701,100949475365900790123339790),(706,47524079486250547640230682703738175519),(707,4868357726708106529163214493966366),(708,128657222615129),(716,103366643761299),(717,86441553689108172293513230),(718,316949525209420400981277098001),(719,2596388617443280864051897781444625),(720,13429788193594314162220),(726,2332702435802409345830400544653326),(729,1008923976758140986),(730,1008893188419747873),(731,13825835086),(732,981870484633411611),(733,4612194984015730008106),(735,63143441566232495411131400889186484284),(737,8265123242997524987979),(741,343042845502130521737953731707443093962777),(748,8855491124699466162336),(749,1089994267609227360),(750,7158124910807975280774),(751,139100771729578),(753,139104597409979),(754,16175112368),(755,76473561110659443088392348),(756,708171223601909578370112077856),(758,9298086840441269624910),(762,133056611958907),(769,96218878574749),(771,1693417239149863000),(772,8523413693231168536719),(773,1080950782457413665),(775,123155772022812),(779,123157987172448),(786,139099832058001),(790,122106083127613260057755706),(793,2596450514142976708104398022369297),(795,132506990485680),(796,4501442453731889627168),(797,102815948423195),(802,8486344542704291176582),(803,15033794656),(810,233105056022590),(817,14351864145614343323654),(818,6369275849254661976053983750774815),(819,14499438098204019736582),(820,1139512971044724794),(821,128451098641342737766514699),(822,1026923531123081358),(824,76171182131329593450250374),(825,827014676888993628745944915982),(826,3481969),(827,4422075381112023058971743431680022),(828,3547451),(829,4501442451532866371616),(830,14315123789751604543522),(831,8043618165941666365563),(832,5111768930012228948697653322563778),(833,711654509138894875),(834,133605831139475),(835,3318037),(836,3449113),(837,3547417),(838,10588710347327521734670),(839,3416349),(840,70125667467947571359645830),(841,3514715),(845,16175112400),(846,227808473316528056540720521230),(847,927828394320977935),(848,1135040158682226734),(849,237503102533694),(850,3187043),(851,846779546028261515),(852,16913399937),(854,111225898279992691517685777),(855,72846414644858892733243558),(856,34155733468823776722681870),(857,7600896314770914394139),(858,3350827),(859,8855274911783164182555),(860,3481903),(861,3547439),(862,106390195055573522660458525),(863,15385134046661587845146),(864,963872585442344983),(866,827016490278240978391219650574),(867,3416379),(868,190773858353214),(869,129207783759915),(870,13577312604388730871887),(871,80273610948709),(872,3187015),(873,225322920576877649162462814222),(874,14647165200672710262850),(875,14942313105852063088706),(876,15436447846),(878,104576584816600607743238175),(879,1035908187906162790),(881,264946673646399610962649014289),(882,1089968428347965554),(884,1080944184179867760),(885,86441110967250403264249873),(887,10588913034053053702170),(889,2089306092920087586909012038434833),(891,13892272158),(892,1139539913509134509),(893,132505983885488),(895,227808473242741080245412249614),(896,125356138160300),(898,1094503914685292717),(899,10603716655),(900,7158183480145401471146),(901,1103452285637951550),(902,139104060407995),(903,109412398870107956040917039),(908,103365838373009),(914,198094285153421644000561152017),(915,1053922586415644778),(917,1090000867430719627),(920,11544018974),(921,123707676024977),(922,747772005199160331514836926478),(923,302083665936084429574922018841),(925,16913424579),(926,309521886338996906153726410832),(927,3416427),(931,2028466290842674116885172300431366),(932,1139543762403811501),(934,15705358563),(936,13651153631576416993330),(938,316941969755165780562046828561),(941,3383667),(942,3416435),(943,3449203),(945,139104463192252),(946,1089994262777110615),(948,130307631472813),(949,2028466291749516060052333485178886),(951,7895918079570966880271),(954,26297162121886493921386510),(955,8670843516337842946223),(959,96768768655499),(962,138554774405298),(963,34156139369260889183813712),(964,4169428084751660744729),(965,129207784259659),(967,4722888953758908874784),(968,12765709898993713274909),(969,133605830910069),(973,102816283992218),(976,1139543212312354989),(990,80273610948632),(994,8966135553199758000274),(1025,9298010295745513750670),(1042,134706416681148),(1044,837749804301860922),(1045,539798683541831705747122258066),(1046,86441553801714655652192281),(1049,927821796849270862),(1050,14362706006),(1054,1008894285783498798),(1058,8523413689380864647334),(1059,842269349196808334),(1061,134156727500883),(1063,1080977169931051089),(1065,16912842876),(1073,9298194954321929101383),(1074,4169428084751593635865),(1087,95668182564910),(1107,133605831188693),(1163,8264925050529462878257),(1167,91276186993368266130579473),(1168,3383655),(1169,3383583),(1170,1035951067181686880),(1172,131956428636249),(1173,133605831123122),(1174,3449209),(1175,72846340947976033335263408),(1178,132503030841390),(1182,199569951375422),(1184,227057742069822),(1185,16617195862012035674647215093927985158),(1186,1139543212648169648),(1188,576527830298067006),(1189,198094285300995596590237564942),(1191,38690127670119666456969248),(1192,508963389251461137),(1194,3481959),(1196,226507986206824),(1200,3547423),(1201,129206173704365),(1202,8892393618396201476266),(1204,133603280773290),(1206,235304079278142),(1207,86441553765684210439553055),(1208,157788509519934),(1209,153518771299465282552003215374),(1210,279798327893830694733579763729),(1211,34760011924705548257411097),(1212,138553096355963),(1213,128657491705979),(1214,10551947470165694996494),(1216,217903744076348815426325790745),(1217,8965991420966902775942),(1218,195616893917576365164294520846),(1220,1062978716488294539),(1222,109411771653779054783848495),(1224,1135026963334570077),(1225,127558852821167),(1226,1135040160829710414),(1229,3514721),(1230,3481935),(1231,3514703),(1234,3383643),(1239,3121499),(1240,1008886590141939808),(1242,230906032767038),(1243,9335079445721964413122),(1245,139102986281120),(1246,127005405601835),(1247,138554170359931),(1248,1630370142498889802),(1249,16980418780),(1250,3449175),(1251,101250452257529610654400529),(1253,3383639),(1254,3088727),(1256,35561027454840503578290198560683245582),(1258,139099966382240),(1259,2892119),(1260,3416445),(1261,3514655),(1262,133055537717371),(1263,2028466291749516073564784185065478),(1265,14315123807345938333762),(1266,16980418748),(1268,133606032556210),(1269,103366643826827),(1270,133056611459195),(1271,1062978718233223343),(1272,1094504467595583658),(1274,3383631),(1275,1135030266030686301),(1276,316941969755170293510140329998),(1277,3416411),(1278,1135040711928479954),(1279,139100771713184),(1280,138549069357086),(1281,2744607),(1282,1292577078822617102),(1283,123155906568222),(1284,139104395567264),(1287,102266259619903),(1288,127558852591791),(1289,127005338452110),(1290,282280555275775397087943393298),(1292,15503745190),(1293,138554707230843),(1294,1612350795918393382),(1296,130304678666394),(1297,8634085096041432768608),(1298,16309330130),(1299,68727194976318),(1301,86441406115155032525709329),(1302,38690127512462889884762126),(1303,16107962497),(1304,132505715417264),(1305,4169450602747650056209),(1306,76473265980763713637466300),(1308,129206173802669),(1309,129660651740331165289259022),(1310,3383659),(1313,38689574245281106435366974),(1315,130303873360038),(1317,995398333932773533),(1318,3088755),(1320,1134993975368638494),(1322,8707921672962785788108),(1324,1693423836219629656),(1328,1139536614840287388),(1329,3481963),(1330,103915594293390),(1331,1139536062601117835),(1333,139100838338669),(1334,139104597278907),(1339,15385134056009114599466),(1340,1945625415486496830),(1345,3449191),(1346,8892393619499203035336),(1347,139100905783326),(1348,1693423836420825113),(1350,15680281961188467228714),(1351,1139531114865975474),(1352,133603213492374),(1353,133603213525146),(1355,16241754226),(1356,129758144528556),(1357,1053962173397557326),(1359,139100771688602),(1360,129207985979598),(1361,106390010462029247152390169),(1362,1085464278965002382),(1364,11678351406),(1368,133605831098555),(1370,9298140877039728304144),(1371,38690127670121866017095712),(1374,103375480398456633684475911),(1378,1094500068408082604),(1379,13356005721448725102666),(1380,264948488215860273458540945422),(1381,10551947470165694996502),(1383,104576031414278396255133725),(1384,206716776783960),(1387,23878757080335574443966478),(1388,10551803340134145040406),(1389,8264983604474263158880),(1390,6040436766),(1393,7674746351356409421964),(1396,132503701921952),(1397,1053967118582825098),(1398,134156727894203),(1400,8855491110951476633678),(1403,8486339991271142645818),(1405,9298212975316300472413),(1408,15302271147),(1410,1927611016977014846),(1411,1058470169930997930),(1412,1139540462795317436),(1413,104576031436796394391986205),(1417,139100771737772),(1419,123159999938646),(1420,139104463233197),(1422,125356876382362),(1424,133605965004959),(1430,16980402365),(1434,7600896314764337471503),(1440,138554572284001),(1442,138554774421676),(1443,8412557565310478286934),(1444,981886983952359454),(1446,138550948757627),(1447,138554706968699),(1448,1135026962529476624),(1451,102815948341393),(1453,133055538217083),(1457,119859250683928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1305387 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x184208fc4f10d01 0x14a42a781d108be 0x172423189e30d4a 0xf2c0ec86cd069a) (w 0x2a0c10984f111aa 0x26d44cd874f0ece 0x175c253896d1282 0x15e41458979004a)) (q (w 0x22c441b88d71122 0x1fc08f88db0ac6 0x12403188df0cae 0x10a418583a48093) (w 0x28f433a83a30afa 0xf2c3bd878313ea 0x1fe1b183d30b2a 0x47e1e989af01e9))) (q (q (w 0x148433c832f0be1 0xd8c07a83710e2a 0x61c3ed4121823a 0x20845a083cb00a6) (w 0x244c27884ff11e2 0x129c03180491182 0x1261458979004a 0x11e2031c42f11d9)) (q (w 0x12421d851505fe 0x56e1b18ac68093 0x6ae46a896f1025 0x23ac2e183b51025) (w 0x25ec012828e83a3 0x31c56c41ed8516 0x22d43f5880d142a 0xe7c1dd881a818f)))) (q (q (q (w 0xcf421280c701ea 0x1244288850f06fa 0x276c4cd81d103da 0x940ea896d13f6) (w 0x7b6341828b12f6 0x25ec01286c903a1 0x11442ac41d18516 0x84e29e853f144a)) (q (w 0x1392132c5a30c6d 0x2e4295839507f6 0x2e42d4864684e3 0xbf426740b98092) (w 0x20341e5881c851f 0x9ac21687288527 0x28d41ba8511055a 0xe4454284e5077a))) (q (q (w 0x141414784a70b46 0xf2c1dd881c855f 0x124421280c7073e 0xcf44fd89db091e) (w 0x14c0ea896d06fa 0x18ac34182af156e 0x942eb84a70886 0x31e024850504e2)) (q (w 0x39c1f2862b0db9 0x944b681250d26 0x48440942af8c56 0x48647588d51166) (w 0x197445e42b18cbe 0xb9e32e890a8567 0xa187c65d11bd 0x48609083178562))))) (q (q (q (q (w 0x191a197c65f1165 0xbd40d384d71592 0x119c13181510d3e 0xcf601286fb04ce) (w 0x23aa1a6c65d1039 0xa2c29281e50cbe 0xdf613185d486e3 0x7b21cfc65d1209)) (q (w 0x13920f6c1d10186 0x31a19ec605067a 0x1c6403040c78186 0x28bc02b83a182fa) (w 0x7444a0871d0747 0xa2c4bd82cb004a 0x98c09543a5945e 0x9962d1826514aa))) (q (q (w 0x14bc5238a350d5d 0xdd43a681c9165a 0x97c37d84e5114e 0xdd6278828f14c2) (w 0xdd4292833d0241 0x12427f828b094e 0x197c001412189e2 0x28d21bac8d5067b)) (q (w 0x168c5428a55165a 0x298409082710722 0x486278828f0092 0x25840e482f70775) (w 0x13fc51781ec876b 0x110c25385d709e2 0x236c1da87a683db 0x16e403687550e52)))) (q (q (q (w 0x204425780c300ae 0x7b445888d511be 0x28bc27f8025094e 0x15e145897b09e2) (w 0x149400181d111a9 0x13fc14584a700ae 0xbda02bc4f1145e 0xbac3d4859b006a)) (q (w 0x1a8c157859d12c2 0x1fc440987cd02fe 0x28bc14580251166 0x129c06386830c56) (w 0x9c4517828f14c2 0x124278812100ae 0x1e245b1403589fe 0x236c0c183cb00a6))) (q (q (w 0x23543f788df1022 0x15c13880351162 0x942538121145e 0x13fc27880490516) (w 0x17941668700806b 0xc0e8405784be 0x13fc27884a7018f 0xd414580570a4a)) (q (w 0x18436941218092 0xbcc31b824d04ce 0xac404385430c82 0x4841978a0706e2) (w 0x149427f84f1094e 0x12401a828b00ae 0x7c413282f28243 0x4841ba418389c2)))))) (q (q (q (q (q (w 0xa2c02b85250306 0x15e01a84f10092 0x13c427f84a70749 0x4860248057006a) (w 0x129c09080c70a49 0x15c51784ff0516 0x66c38c40c789e2 0x204c31987a88243)) (q (w 0x18ac51780251166 0x12416581210742 0x7b6295832c8337 0x4840cd884f00a5) (w 0xb2c01284a70742 0x14e3158a2f0092 0x25bc0b7810100d9 0x2e406986a312c2))) (q (q (w 0x204c3e6811d010e 0x149400188b311da 0x129c31580c700a6 0xd427f828b004a) (w 0x2e62788057145e 0x199c37087890639 0xea408c811501da 0x1e9c03d86eb02da)) (q (w 0x1c74090896113ea 0x61c19985250e52 0xbcc00183cb0a16 0x237c40884af0f96) (w 0x20dc46c88b111aa 0x15c51780b91122 0x13c427f80350596 0xa2c01284a70886)))) (q (q (q (w 0x11bc4db40358092 0xa3c138839080af 0x31e0f8815c8173 0x1454069c28f08f1) (w 0xdf2080c0350876 0x137432341158b5e 0xc2413c8351022a 0x40426e84e111ce)) (q (w 0x40602480350876 0x742069c43b01a5 0x4042788a2f09fe 0x138405c4101894e) (w 0x9c421b40b982ba 0x28bc3158455004a 0x13c447380b911da 0x45602480350202))) (q (q (w 0x4541798347086d 0x239c05c8a2f11da 0x1154012810109e2 0x4063158049006a) (w 0x40428280d30069 0x190418b852481a7 0x13fc51885cd04be 0x404282828b094e)) (q (w 0x2794179835104f2 0xd406980490596 0x13fc1d28524822b 0x34c08a8a2f0006) (w 0x1414024828b094e 0x14c29241158202 0x31c51784ff0006 0x141408a80d309c2))))) (q (q (q (q (w 0xd4024828b0202 0x20440c38ab680a7 0x129c4bd87cb09fe 0x197c22a828b004a) (w 0xd446c805711aa 0x236a063c0530092 0x1c84496827114b2 0x129c45883cb0a16)) (q (w 0x1e1a069c8d50cbe 0x236c2b1860714d6 0x34c16582f3068e 0xf2c2858721125a) (w 0x197c06380b911be 0x2364458805711aa 0x115402484a700a6 0x13c42724035806a))) (q (q (w 0x2592024c2f905f6 0x14940ed83a304be 0x19e438e80030536 0x3d438a89a50cbe) (w 0x137444b858b1146 0x12439d86410c86 0xb4c135880b023a 0x22342fb85ef0cfe)) (q (w 0x4400a82ed1126 0xbc400582ef113a 0x129c221828b006a 0xd62988aec8017) (w 0x2032024c4f109cd 0x14ba029c7eb0f22 0x53452582a903de 0xf342cf40578296)))) (q (q (q (w 0x1e7c43d83630173 0x15c43a8883100e 0x5f4253810d0d36 0x31e1fa81e880af) (w 0x5aa069c1cb08ad 0xff407540f58dde 0x73407e8a9081d7 0x17409481b08203)) (q (w 0x180a086c9690806 0x7e45a2812700ae 0x97c27884ff0bca 0xc43d40578016) (w 0x12402b852509e2 0x15e00588890cae 0x2d14192814b0805 0x4560ee82bd0426))) (q (q (w 0x21e202bc04900ae 0x1240058057022a 0x1dec1f5842880af 0x1d0c51e899b0e9e) (w 0x15fa08ac3cb0b2a 0x46646088bb15e2 0x52e19481cb0abd 0x260c09481b10549)) (q (w 0x31e1fa80c7029b 0x432031c06311e1 0x4b40a6415d8202 0x536160800e825b) (w 0x1ad4414804103d5 0x27f40a5872f0836 0x1484293820d114e 0x1fc08a8ac70b02))))))) (q (q (q (q (q (q (w 0x221443d83630b2a 0x129c43a88831112 0x1fe11585450bae 0xca40e585770ab9) (w 0x13c403f82bd018e 0x21ec001852480ff 0xaf408641158d52 0x13c417f807f022a)) (q (w 0x12400589bf00ae 0xbfc03f81150202 0x26fc024800b09e2 0x15dc0fa407f80ae) (w 0xaf406381cb0296 0x31c001885e818f 0x21e427882ff11aa 0x12400586a900fe))) (q (q (w 0x62405c404980ae 0x10a4278887a80ff 0x158c24587110cea 0x2224442888106c6) (w 0xd425388751106 0xff402b89bf0016 0x1243a688a713fa 0xf2c3c9873c806b)) (q (w 0x16542b184f111aa 0x21e446e88df11b6 0x129c01a88b111c6 0x1d3402b89bf0016) (w 0x108c43d40358092 0x222432b84f10d02 0x1e22024c0350016 0x13fc40387c1030e)))) (q (q (q (w 0x1a0443d88810796 0xd4024888509e2 0x27ba024c00b10ea 0x4f202bc395071a) (w 0x12205cc435087e 0x22ca01ac035025e 0x189c3e540498282 0x20ac2ef40c78faa)) (q (w 0x106c2f58101857e 0xe341ca858a822b 0x25a2097c3fb09ca 0x1c1202ec40300ba) (w 0x29845a341418586 0x13c401a81410886 0xb2c090414189fe 0x1c744d28b0b0fca))) (q (q (w 0x1f0423f81870a1e 0xc03f85250f3e 0x13fc43d88070cbe 0x21d4253836309e2) (w 0x97c3d0820a8297 0x62443288848313 0x21d409782711102 0xc29287c1030e)) (q (w 0x21ec27f88070cbe 0x21e40a5888309e2 0x73a097c00b006a 0x60c16581ed0242) (w 0x197c0018525025e 0x52c44184f110f6 0x4be01a800b10f2 0x1d342ab847908a5))))) (q (q (q (q (w 0x45407c86850782 0x9d42f3828f0202 0x2ba05cc2bf0172 0x13c427f80b91496) (w 0x2be0978275006a 0x57408680fd02f5 0x2bc04481fd0282 0x4bc13a82bf0bbe)) (q (w 0x2ac44394035806a 0x2c01a82f105de 0xd611786a68017 0x322057ca3b12d9) (w 0x3bc06a40b9830a 0x3f6089831881f3 0xc92086c3310d21 0x121443a4115833e))) (q (q (w 0x23043f5880d0f8e 0x22c42038052825f 0x2332029c8af1182 0x1fda0a0c3630ce6) (w 0x14c43183130f22 0x1e92029c4070886 0x1ec0b6414b8ede 0xb440f9839882bb)) (q (w 0x34e12c80d3048a 0x5aa0bdc2570431 0x4c41c04183821e 0x6260c387d88263) (w 0x5ba0cdc3c70c7d 0x341ee41cb93b6 0x74600188ee839f 0x27e20eec353007d)))) (q (q (q (w 0xe2c1d741e98796 0x1c1c128891e83d7 0x284c48341f582b2 0x5b422680750626) (w 0x1ca438e89611396 0x1af409887fc8417 0x1f643b280ef0416 0x207c0fe88ef11fe)) (q (w 0x13dc27d88bf11a2 0x27744f68b4f09f2 0x1414329864f0c5e 0x130425e86d68263) (w 0x3bc10584591546 0x207c3fe87d90eca 0x13ec1ea862d11a2 0x22a447e847b09ee))) (q (q (w 0x245428286530c9e 0x7f42bc828b0262 0x1cac24c83768263 0x1be402a89ef00ae) (w 0x284a02bc5a90206 0x15c4f78341076e 0x2a5c0fe85a90df2 0x88424c864c80af)) (q (w 0x2a5c16187090552 0x15e02b84871156 0x15e02b81ef152d 0x207c47781890261) (w 0x13e427d84ef117e 0x15e02b8a1b011a 0x9142c681c90681 0x17d454b81f30b52)))))) (q (q (q (q (q (w 0x2c22046c057169e 0x2a5c2d48963043a 0x17d45ad8b4f011a 0x13bc0e8405780ae) (w 0x23602b886d0c9e 0x23424385a9152d 0x1a740b28310811b 0x273454441318ca6)) (q (w 0x11320b2c0c50bf6 0x17ec544418993ae 0x188c20380b683a3 0x4b609684aa8417) (w 0x23a2019c1cd0065 0x83618583130aba 0x2fa109c4070925 0x20b205fc21d0446))) (q (q (w 0xe341bb421992c2 0x1ec502815c843b 0x1b8c409422f8ca2 0xe9a12cc7a911d6) (w 0x27144ce844b13be 0x1a5c34c8315061a 0x1ec328816d045e 0x9964e383a6845f)) (q (w 0x9c6122802d0149 0x22fa13cc1a113fd 0x1acc25c80dd0416 0x23040df88750fd6) (w 0x22c416482bb058e 0x13bc0d082df0b6e 0x13cc27888af064e 0xabe27982b309ea)))) (q (q (q (w 0x13cc15782610b6d 0x15402f821c855f 0x153a02ac9630206 0x2584490816f0462) (w 0x181c0ce87730ece 0x148429588b90ac6 0x17e09e8ab10bf2 0x67623080ef0895)) (q (w 0x1f1a06ec4b901b9 0x181c45c421d89e6 0x4f455885f90a56 0x2a6c49688bf027b) (w 0x58434b83fd080e 0x22c4088882d1302 0xac6077867708c2 0x107c0aa810b00bd))) (q (q (w 0x169c003807301ca 0x104409686050b26 0xb14081864b0c9a 0x188c46088bf09ba) (w 0xc9c4468a9b0c3a 0x13d440684ef1162 0x16202fc4f309e2 0x100c09e82ad058a)) (q (w 0x120445f82b3117a 0x42c0ce80c507fa 0x584284892d13b2 0x17c4b689b503aa) (w 0x3bc33b82b10fd6 0x1e8c10e818508c2 0x22c419388bd055e 0x13d440688af09de))))) (q (q (q (q (w 0x16627982b309e2 0xd7a02fc2030491 0x1b1c14b826b051a 0x12e44068875023a) (w 0x129c24740738fd6 0xec4153864d0216 0xd3c24940c58586 0x3163cd810b018a)) (q (w 0x129c38382e7016d 0x8a4487864d10d2 0x86c062871114c6 0xaec15281db03de) (w 0x1e6c085805909ea 0x11205bc52104ea 0xb0c1d8864d0a32 0x5bc22383aa818b))) (q (q (w 0x1d0c0438961133e 0x7bc114886f0e8a 0x42c15d82a503b6 0x243c01183630f36) (w 0x13d4278882111a6 0x2dc062852100b2 0x31447140b784ea 0x1f12062c27509de)) (q (w 0x1e6c06280b701ae 0x2de27884ef04ea 0x31616183b10ec5 0xf143da81a116ad) (w 0x1ffc01184f51042 0x4a40628913121e 0x40e3cd805909ea 0x752094c4f50045)))) (q (q (q (w 0x124c4fd81290d52 0x243c48a8363080e 0x42c02c84f111a6 0x4ec32641298f36) (w 0x4a41618a670762 0x6f427a84ef0206 0x238a081c79b016e 0x2dc2778103018a)) (q (w 0x12ec187859c818b 0x217c38382790f4e 0xa843b182210e12 0x224c16180590216) (w 0x2a7c27784f51022 0x26ea081c0c5016e 0x25b2094c4dd033e 0x42c0b589db0cba))) (q (q (w 0x19344dd8a2102fa 0x4b638380870586 0x164096865d0169 0x13cc2b9810d0b62) (w 0xe640db851d0a36 0x12240d084f10502 0x11428c864d1442 0xb0c09484f509de)) (q (w 0x1c1c04383e2816b 0x21ac46787fb1222 0x16427a84f1016a 0x17e40be812904d6) (w 0x2d6022851914da 0x2d41a6852d1009 0x12241408143036e 0x19342fc82211442)))))))) (q (q (q (q (q (q (q (w 0x11428c81a114da 0x13d427784f30252 0xb0c06280b70732 0x5041d340b58206) (w 0x124c1b48116816f 0xc344fd84b50962 0x57c0ea8a43062a 0x1b040b240c586c6)) (q (w 0x40e32880250f82 0xdba086c1f3160d 0x1d408888810626 0x29943f2849b13e2) (w 0x7cc16382251472 0x134203888704de 0x21dc27a8a0f064e 0x2224277887909e2))) (q (q (w 0x2bdc0984117804a 0x28e424d89f106b2 0x21e40f982c7044a 0xc9c026826f004a) (w 0x13c443b84f5141e 0x45c012888909de 0x45c0818886822f 0x21e4278887709ea)) (q (w 0x40e012888909de 0x1e441d480771285 0x1a5434c89fb133a 0x1bfc0b3835b06ca) (w 0x209c3f2849b0222 0x1ec012887910fa 0x67c301826e822f 0x45e1e78116825b)))) (q (q (q (w 0xab4081811f1105 0x44401d8885064e 0x126c02688790fca 0x222427a8a0f025a) (w 0x45a081c4ef004a 0x1ccc25f879f0d82 0x13427788890206 0x21dc01d8885064e)) (q (w 0x13d4507812d09e2 0x94c1c34103804a 0x123c35685c10966 0xd94508876b0ac2) (w 0x2204185830d06b6 0x15ec1d48077074e 0x1a644fd8675133a 0x194406a81670d2a))) (q (q (w 0x21f441388710ca6 0x1ec1e78111004a 0x13c436040778302 0x684334411789ea) (w 0x18bc08b80770f3e 0x21e409687e50206 0x13bc507888510ee 0xc9c026802509e2)) (q (w 0x53a03bc4f50076 0x2754022852f0aa2 0x12a2081c2bf13ca 0x2d208bc2bf13ca) (w 0x146432681170b52 0xec32984ef0206 0x40e03b82bf09ea 0x4a41fa84190089))))) (q (q (q (q (w 0x13bc2798103033e 0x1dc15f84f50076 0x40e03b84f50046 0x45e27a87071552) (w 0x21bc08b80c10169 0xec38386530206 0x8a05ac07709ea 0x13d403b80b50c5e)) (q (w 0x31420388fe8047 0xb8420380c480ef 0x5cc39381a50d9e 0x4c0078009152e) (w 0x20d43178ac50246 0x187403886590256 0x120c03b40b5834e 0x20fc44c81f111ee))) (q (q (w 0x150c18283070a66 0x1cc432c861d016a 0x1c40d388350256 0x14ec29a834480ef) (w 0x6a40d68582816b 0x2d417180c48183 0x1cfc060840702be 0x2d630e836303aa)) (q (w 0x1e5c3db80ef02b9 0x58a060c17d0342 0x289c07689fb08d6 0x444311816103aa) (w 0x1672062c4b902fe 0x157446541038302 0x1ab40e085610a92 0xc2c03d82510472)))) (q (q (q (w 0x25f40c287c8822f 0xaf4384411f90ee 0x27bc2c985c7049a 0x45c00d811f03fa) (w 0xe9c1ac8363119a 0x223c03d83cf0752 0x47e15e8120822f 0x486407814b02d5)) (q (w 0x2314096c4f5101d 0x1fb43e4818d02fe 0x2a3432a4131811e 0x4c403488c48277) (w 0x1a40c2812c80d3 0x1a609887a50f92 0xfc203fc36300fd 0x186c2ca86591282))) (q (q (w 0x13542b8892e825b 0x25044ac4131936e 0x189c1b1813a827b 0x13bc0cf813e8277) (w 0x50603d8264827f 0x13320a1cb0105bd 0x2ba0a5c6190bf6 0x299409140af8c46)) (q (w 0x21ac12e8719048e 0x23ec03d80870f62 0x1620a7c05900ea 0x53c0d087b100f6) (w 0x8a20a7c4f5103a 0x1a94331852703ce 0x2ec24841558c9e 0x57e25384cb11be)))))) (q (q (q (q (q (w 0x8a42be81e10709 0x1dac36b890b0e96 0x124448883830a56 0x2ec29085ad07fe) (w 0x112c277817911be 0x24144fd873f138a 0xc4c1ce86950d2e 0x5b41858315066a)) (q (w 0x22943fd84df09da 0x194432788f9109a 0x53c27988bd02b2 0x58e23080ef0cae) (w 0x57a0b2c12900e1 0x147c1ce869513f6 0x137c0b184ed02da 0x194432780ef08c2))) (q (q (w 0x53c27988bd02b2 0x1f5c1de86a902ca 0x57c27a881c82bf 0x57e47684f1119e) (w 0x16820b1c52b0a2d 0x58c485857d03c2 0x104032866b03b6 0x1a94331874b0a4e)) (q (w 0x1b5c18a839d120a 0x1bcc39f891113c6 0x16b41ff840909da 0x1dd423086950d32) (w 0xf2437583c301de 0x16446f80bb119e 0x229427784f309e2 0x195c3fd88f9109a)))) (q (q (q (w 0x5f40a786510c9e 0x1ec40cc881d033e 0x23b40af87d70342 0x38421381488083) (w 0xad415b867c8293 0x10940568104829f 0x84a056c0e10292 0x12e43fc40e18d26)) (q (w 0x161c4104105921e 0x7e458c8a2e8293 0x58e2d7836c82bf 0xe3a0b2c65912d9) (w 0x5ce12b81ef0576 0x15f44504179802e 0x69a0c6c2e505d2 0x2a5a0d2ca970c46))) (q (q (w 0x146415f82df00aa 0x13cc50d848716b6 0x154046870c80ab 0x6a02acb5b1436) (w 0xb0c54b408d8006 0x193c04688ab0eee 0x121c50d8b5b0ca6 0x21b20d4c05511de)) (q (w 0x193c2cc80030dca 0xafc0d4805511de 0x2320d4ca1b16b6 0x194c32781a903fa) (w 0x154477848716b6 0x121c04981ae80ab 0x286c02a862311b2 0x23602d81ea80ab))))) (q (q (q (q (w 0x6a650d82bf16b5 0x2d6c152828300a9 0x7dc0d240558352 0x1562438b5b00aa) (w 0x204c462806b0f99 0x288c474406b91d2 0x235410588c4834b 0x289c47841a991de)) (q (w 0xdcc383800311de 0xec00d41ad83f2 0x9d40d6806780ce 0x129c07841e182e6) (w 0x1d6c536885f10ba 0x13e427e89cb134a 0x105c42d87670bf2 0x148c2b184db0c2a))) (q (q (w 0x21ac434886708d2 0x208c43688570f7e 0x77a078c01b10c2 0x93c308857f0bfa) (w 0x1d9c53180ed01d2 0x250432a81610e9e 0x23ac0d289250c42 0x239447787cd11da)) (q (w 0x1c1c00188951026 0x42c0be81b701e2 0x57c2c980450732 0xa043b18749153e) (w 0x2c640b982bb04d6 0x3ac25040ed84ea 0x11ac23287470ea2 0x2524074875f08aa)))) (q (q (q (w 0x17ec2028019136a 0x1f3445988d51362 0x239441d88ef11e2 0x1c1c001869f1026) (w 0x49c030805503f2 0x3144a4860f029a 0x1f3445988d50bf6 0x239441d88ef11e2)) (q (w 0x19c38380031026 0x78427e84f700aa 0x6f4139827504d6 0x660fc828302e6) (w 0x101c0e88a4d0ea1 0x23c43e688d5118a 0x31602a81f911de 0xc1a586a10f1d))) (q (q (w 0x20c1b989f7018a 0x7e400c84ff09f6 0x660b9827504d6 0x1d2454f81710089) (w 0x9d400c80ed1632 0x2312022cb130033 0xc8447b408381de 0x1d9c3ad85e10a46)) (q (w 0x11a44798aa90c26 0x14fc2a0855b0006 0x9fc323823d0946 0xa042978a970256) (w 0x6413a826b03f2 0x97c2f24019808a 0xe2408f87f4808b 0x23ec4a8806d02f2))))))) (q (q (q (q (q (q (w 0x2aa44c988f3008a 0x11a411e890104fe 0x2bb42f1865f0006 0x14fc2a088e70fa2) (w 0x31629e8543037a 0x1c0409182d70549 0xcf455440eb82e6 0x148c53b40ed8c8e)) (q (w 0x81c47488ef03aa 0x27da078c8f10c36 0x6b401984f715b6 0x23c42eb814b0732) (w 0xc0fb88eb01e2 0x2c740a181710e0e 0x3b415d82a503b6 0xce00c80c501d6))) (q (q (w 0x1e14290893d0afd 0x18c30d803311de 0x23ac38381db11e2 0x2c740a181710006) (w 0x3b415d82a503ee 0xce00c80c501d6 0x1d4229808312e5 0x19141cb81c10aae)) (q (w 0xfc06c80d71522 0xd840d1848908f2 0x292c14784e50202 0x19243b1864d0c0a) (w 0x86c0ed89eb151e 0x1f34383817d042a 0x2c740a181711026 0x3ac07682bb054a)))) (q (q (q (w 0x58201fc019018a 0x1e142aa8a9101ce 0x23bc2fd813c80c7 0x173c1b6856100c6) (w 0xfc47880330c36 0x42c001881311d6 0x5f40fb82150436 0xa940a181710e0e)) (q (w 0x2c7407580ed0576 0x7e2019c019018a 0xce019865f007e 0x11a4324840b0c99) (w 0x6c43087bf00ce 0x50c0be81710066 0x3b415d82a50436 0x640628b1d01d6))) (q (q (w 0x13dc27e800a8033 0x17e432f878e8017 0xe844ea8b208067 0x2c1b9803302fa) (w 0x192432684a7104a 0x1254241403393ca 0x190c09588a70bde 0xb5c380403f8592)) (q (w 0xfc29c847480c7 0x11447d826f004a 0xb2403189c3094e 0x13e445b84f70992) (w 0xb24165806314c2 0x18a019c0190066 0x128a01fc5410592 0x97403880171466))))) (q (q (q (q (w 0x1504380824d04be 0x253a022c0330b26 0x18e4428929004a 0x2584033c97d0f71) (w 0x1a8c234847f095e 0x1f02041c65f0cf6 0x94440879f12a2 0x197c2fa80630106)) (q (w 0x1904072806e818b 0x213c06285f11256 0x4400681cf013e 0x16a43a6817d0b5e) (w 0x91c0ba81a300ea 0x27e4ea82570436 0x22143cf899b09d1 0x252430980250ee2))) (q (q (w 0x54179864b0bf2 0x11cc1b983570636 0x13f41d983b912f6 0x68c04f80a509f2) (w 0x5f42a0865f007a 0x5d42d785a90ae6 0x275412b821b048e 0x11fc13e8874802b)) (q (w 0x25ea04fc881110a 0x10c420940c587da 0x184c4be816b067e 0xe0c149818d15a2) (w 0x2584021829d156e 0x1a8c041873f125a 0x197c06281d5136a 0x20ca021c09f004a)))) (q (q (q (w 0x1b7c3de86e910ca 0x5404c808b0086 0x71c123807502ea 0x16a410d817d0502) (w 0x95c52385af0ed2 0x164c01f804513aa 0x5631780190066 0x30c04a88030e31)) (q (w 0x16da019c17d04d2 0x61c23a87310a02 0x180c25684a308d2 0x214c137802502fa) (w 0xcc30181d300e2 0x11ec4bc852502fa 0x128c2348ab6807f 0x9bc42984ad004a))) (q (q (w 0xfc0fc847b12f2 0x10e00c8525002a 0x27a022c01908fd 0x163c2c987690b4a) (w 0x1244441835903e6 0x2212041c1111616 0x724440825b0f12 0x1fc44181f3048a)) (q (w 0x1f94093879f079a 0x13f440387c10106 0x95c43b833b09fe 0x6e434380e280ff) (w 0x41c2ff86010812 0x1b04544819d0072 0x514093879f0f82 0x1a2c413887d0412)))))) (q (q (q (q (q (w 0x1c8449689cb0e52 0x1c744d2807f0886 0xfc44484ad0a1e 0x564292847b12f2) (w 0xa040a7835e8073 0x221402f866308da 0xec03a801f008e 0x1b04416844d02ce)) (q (w 0x21c443e81bd0f82 0x4440ac8443104e 0x12442038409110e 0xe43f281110f22) (w 0x272c39489610e3e 0x269403f8721125a 0x12b4022850f0e3a 0x25e401f80431112))) (q (q (w 0x149400a81f908f6 0x7cc084401f8032 0x17c12381c90502 0x221201cc257037a) (w 0xb7c18082ad0336 0x18042b0803902ea 0x2a2430a88870bfe 0x7c40387c103a2)) (q (w 0x26944ec892d00fe 0x143c38e871f0e42 0x21c441384ad008a 0x11ec4bc81f91112) (w 0x10c12b8015007e 0x18e200fc0190a4a 0x91406f8095109e 0x264410b822514ca)))) (q (q (q (w 0x95c0de860305be 0x264455b40458a02 0x13fc1b980450326 0x5400c897903f2) (w 0x1f641a187d4808b 0x11a4494877b095a 0x37c0b489410856 0x72410d81f30072)) (q (w 0x25e40fc805f048e 0x6f400a801908f6 0x276c033404784ae 0x7e455b896d08d2) (w 0x11400a801912f2 0x94023807508f6 0x144c191891280cf 0x10ac496871d09d2))) (q (q (w 0x49c34b8923156a 0x19c25689f7019e 0x95c00a81f90032 0x11c03a847b008a) (w 0xfc021801f004a 0x7e00c8525002a 0x85c16f817d156d 0x95c0e48245095e)) (q (w 0x237c257806c807f 0x236c12b8a4706da 0x52c3c288e0808b 0x37c12d85930e9a) (w 0xa04257806d11be 0x236c4718257037a 0x9401f8045007e 0x143a01fc97910f2))))) (q (q (q (q (w 0x1b040c383130312 0x21dc40388750f82 0x14843c240459102 0xd2455b855300ae) (w 0x1c7449080250626 0x5743d640478a1e 0x20642f480ef024e 0x1ca44b080470fa6)) (q (w 0xca023c0250a1e 0x2ada019c17d0c06 0x15e12281f30042 0x1f1c4ca884b0339) (w 0x1e3c02385f915ba 0x272c02b81c10502 0x95c22d850f0e3a 0x13dc27c84fb0066))) (q (q (w 0x6400a81f9007e 0x12bc55b4047804a 0x9402388d30c3e 0x7e401f84f70066) (w 0x112023c019002a 0x13e427d80470b66 0x540fc803f09ee 0x49c0eb40458032)) (q (w 0xbc08c81e9014a 0x15842ae85cf0616 0x258451e892d0c2a 0x143c394871d0e42) (w 0x7cc2908021095e 0x91403a860903b6 0x1da40e4805f0efe 0x13ec27c84f7008a)))) (q (q (q (w 0x95c0de81f9007e 0xfe00c80150066 0x14c4252830306f1 0x9dc14485f301a2) (w 0x17444274045883a 0x24b43908513077a 0xbc50885610c2a 0x114069402f8122)) (q (w 0x294093899109ee 0x1da4253802f0376 0x5d40f98a190efe 0x95c122821705be) (w 0xbe0de81c900be 0x174429085bb11bd 0x2114471887915f6 0xcc01784f90766))) (q (q (w 0x76c0de805f0ed2 0x95c257824503e6 0x1054252402f8392 0x262402d83570b56) (w 0x2941fb803d039e 0x1b1201ec4fb037a 0x11635881d71406 0xa4c1ce84ed0fad)) (q (w 0x27c1eb80250796 0x1141ac858f0b26 0x9dc20e85f30bf2 0x22c2b485ed0ce2) (w 0x12bc239803d024e 0x1d427d84a70066 0x96c2b9834105e2 0x7cc12281c70662))))))))) (q (q (q (q (q (q (q (q (w 0xbc27b82570e9a 0x6400a81f9007e 0x7a40128af6807b 0x18c4a785690bda) (w 0xdb4027884f058e 0x8403a81bd03f2 0x1bc21c8420808f 0xb7c14081a30f0a)) (q (w 0x16c2528047044a 0x44006877f039e 0x13dc253803304ae 0x3600c801509f6) (w 0x209c440844f10ed 0x7a4012843105c6 0x18c4a783d70e3a 0x175c42780490a26))) (q (q (w 0xc4523826d06da 0x340528007038e 0x13dc01982570042 0x13ec01e84af00ea) (w 0x540fc803f005e 0x7fc138400d8032 0x13ec12b800d03e6 0xd64022400d807a)) (q (w 0x13dc01e845b0b22 0xfc4c885690bda 0x6400a801f0066 0x25409380750456) (w 0x7cc12281c904b6 0x5f441e401184ae 0x25544b0831f02d6 0x145a018c0250e72)))) (q (q (q (w 0x28742908313162e 0x43c2b180310a9e 0x22cc3f888e911da 0x96c008887b1026) (w 0x7cc12281c10392 0x1d412b822b0032 0x460458095024e 0x7e2018c17f0f99)) (q (w 0xf64b68a2f0f42 0x17440738a2f02c1 0xb7c13580b30512 0x9140ed82170536) (w 0x1b1c01e87690392 0xc40b5869513b6 0x1fc40128629021e 0x6443d881311d6))) (q (q (w 0x254093807504ae 0x844b6403d8022 0x25e4008800c8043 0x840f9896d048e) (w 0x6400a81f904ae 0x25b2008c22b003e 0x7e400884f912f2 0x276c008c019002a)) (q (w 0x1ffc0c188208043 0x3bc0b640459112 0x1bdc46187cb008f 0x2a2024c4f909fa) (w 0x13e0fc89f7024e 0x17c123821b01bd 0x95c0de800d109e 0x7e402784af0a26))))) (q (q (q (q (w 0x7c01f80111336 0x5400c80330456 0xcdc27687b6801b 0x1142f683130986) (w 0x3409385690bd2 0x12402784fb09ee 0x12bc008899b0066 0x5401f81f9005e)) (q (w 0x8ac00f80190042 0x2d3c06f8168801b 0x17c12380390436 0xbc257800d00ea) (w 0x5400f81f9007e 0x95c0de822b0032 0x213c3c487c0801b 0x220401d8127110a))) (q (q (w 0xbc27d84f90fca 0x222401f88790986 0x6400a801f0066 0x3432880250456) (w 0x204c0188182801b 0x5941b989db09fe 0x187c0e48925053a 0x23c43f8824500ea)) (q (w 0xb24163821714ca 0x6443d802504ae 0x4600688ed145e 0xdcc005864b11e1) (w 0x18542ed861f0bf2 0x276c496896d0c22 0x2e43d80250d2e 0x198c232846b13c5)))) (q (q (q (w 0x20409d8597053a 0x22cc46a88eb12f6 0x13f427b81db03e6 0x2314074801d048e) (w 0x60c23e8ad900ea 0x9441d88e5112a 0x18ac036401d90f6 0x13fc27d837311aa)) (q (w 0x134c1f34021804a 0x18a447888d511d6 0x2352017c61f0c56 0x13f427b88b30c66) (w 0x1ea4017829d06e6 0x204c00e87f1024e 0x23a4492800b0042 0x5f43e6887b004a))) (q (q (w 0x25f2005c25705be 0x18a4012801d92e2 0x13dc0ca88c48043 0x18a401088d50063) (w 0x5d40f9881311d6 0x72402f824500ea 0x4416f817d0016 0x6f451788ed0f9a)) (q (w 0x3443d802504ae 0x1114516400b8032 0x4600c887b004a 0x16d2010c2571549) (w 0x1342019c17d0c06 0x7e401cc2c90b5e 0xf40198011007f 0x13e427b8813118a)))))) (q (q (q (q (q (w 0x225c12b81bd09f6 0x2c0108075001a 0x16bc10084708023 0x7e40af82c9059a) (w 0xf61b1894a8067 0x7cc45983a111d6 0x9141de83b3042e 0x95c0de80df0ba2)) (q (w 0x2c0108075004a 0x3443d811d02b2 0x5f400e40458032 0x94022822505be) (w 0x8403a801910f6 0x2c008803311aa 0x7612b800d112e 0xc04022c5610539))) (q (q (w 0x204c27f817506e6 0x6443d8025003a 0x2c00880330042 0x4612b800d112e) (w 0x18ac478803911a9 0x21ec00580110c3e 0x6f412b800d112e 0x36323800b8032)) (q (w 0x16da008c4fd1189 0x69c36c84f903b2 0xcb42648b4d10a6 0x940958015003e) (w 0x1c4330801904de 0x34005822b03a6 0x13dc02181a6802b 0x34005822b002a)))) (q (q (q (w 0x22cc07780108017 0x1fc2006c96f1596 0x3740d44011824e 0x23543f880250226) (w 0x25e4001887b11e2 0x2c29281f913ee 0x1bec1f940158032 0x16bc31b85d10c9a)) (q (w 0x14040cb83df002a 0x7613184ff09f6 0x7e4098a070005 0x7416482c70029) (w 0x2c07684fb09fe 0x15840e0820c803b 0x1f435683a90472 0x22cc48b87a9028e))) (q (q (w 0x49c19580148043 0x267c33a80210c8e 0x1a8c4b686550d76 0x235447680250c56) (w 0x28bc001887b118a 0x13fc27d8501003a 0x5600c800b0a4a 0x16a432684970095)) (q (w 0x18a447888eb0592 0x1ac35185db0c3e 0x22cc43d850306e6 0x2354315896c803b) (w 0x276c4b0801d09ee 0x21ec3f8817f0306 0x8645980870f9a 0x2c141ac804b11dd))))) (q (q (q (q (w 0x96408e89db12ea 0xc43d488d50356 0x1840a3823511d2 0x84093802f122e) (w 0x21ec50788b3010e 0x42010c5250f9a 0x3bc092806102fe 0x13e427e88d5118a)) (q (w 0x1f3443d8a0f0042 0x28bc00188ed01da 0x2c2928015003e 0xfc00e40118032) (w 0x3244b080ed04c6 0x239c44b8011141e 0x21c27b88c50f9a 0x5400f84f91166))) (q (q (w 0x7600c800b0a4a 0x5fc21986170fe1 0x5400f817d00c2 0x1f3400880190a4a) (w 0xcc4b640218016 0x344ed864704c6 0x283c00e88d50c56 0x442928015003e)) (q (w 0x1f3400c887b112e 0x149419e80210016 0xea2005c00b0032 0x21fc026400d879e) (w 0x1944001809a8023 0x132008c04d0022 0xa8414440158a02 0x4cc2ee81c70496)))) (q (q (q (w 0x440128875111a 0x16da00ec015009a 0x21d4008801d108e 0xa8a00ec025002a) (w 0x22dc11f82410802 0x5401288750022 0x20cc09982730512 0x5443a801d0142)) (q (w 0x76008804d004a 0x27404b8035035d 0x8ac026801d000a 0x5443a88b70022) (w 0x7ec125401d804a 0x20cc04e802510ea 0x8ac00e80fb01ee 0x7e00a804d0022))) (q (q (w 0x7ec00f82870555 0x3ec07b8833026a 0x4400a8875003a 0x2a008c025009a) (w 0x56401d801580b2 0x1e402340118022 0x1f743cb87b70fda 0x7e32e8070803b)) (q (w 0x28bc35481a10c4a 0xbe32b88528043 0x2452018c1830039 0xc436040338cae) (w 0x1cc45f403182da 0x4bc2c289770d2a 0x1e8c0c086570f8e 0x22bc0df801107de))))))) (q (q (q (q (q (q (w 0x203443a811d09e2 0x1fac46084b909ea 0x2c27984ef1162 0x195c1aa8694806b) (w 0x89416f817d0b0a 0x12e401a85d10b26 0x13d440680111182 0x22bc27788b110ea)) (q (w 0x13cc08a87eb09e2 0x4c432640118016 0x4416481630b5e 0x2c27988b7111a) (w 0x4600584f30b6e 0x13cc00882630b6d 0xa42008c0150016 0x1f6c47188d300f2))) (q (q (w 0x2c642db40358f6a 0x4400c84f3002a 0x6427985b68073 0x28c3e3403b8022) (w 0x22bc00a81150fd6 0x13d440688bf09e2 0xe446084ef1162 0xec008801909e6)) (q (w 0x25a410d85d08073 0x2ba413182bb0a3a 0xe400a80190076 0xb401540118022) (w 0x127c1fc8820802b 0xb609589e88057 0xee10b80398246 0x2ac201fc2751526)))) (q (q (q (w 0x10e0d881b505de 0x100a023c969019a 0x13bc005403f807e 0x2742027c4870093) (w 0x159a02bc31300f6 0x135a02cc04f057e 0x13c02c896903de 0x50c09f88ea80bf)) (q (w 0x193c066840f0006 0x17420188a311ee 0x5aa001c04f12d2 0x50c043817d0d1a) (w 0x1860ed86530022 0x704201810b11ee 0x6c4b480031522 0x13c02c865300be))) (q (q (w 0x19e27f87c480c7 0x4cc02181cd0e9a 0x2a44031881b0272 0x6c02e84030006) (w 0x1644b4805f0ca6 0x1740234003809e 0x13c02c89688087 0x662778018808f)) (q (w 0xb43364059937e 0x540028285040a 0x8b200ac047009e 0x86c0a1870d0032) (w 0x1c0028015037a 0x11c14f805901f6 0x85c15f8852800b 0x186c02780050806))))) (q (q (q (q (w 0x10a002c0470006 0x13c02380050076 0x25a416181a6800b 0x13c0f78038800f) (w 0x54030801a802b 0x204446c8007053e 0xc31386530032 0xfc0858a910382)) (q (w 0xe02c804f000a 0x4d40998aeb00cd 0x2a4401f80030272 0x25ea001c04f000a) (w 0x11f2001c0030092 0x14f422e400582fe 0x563138228800f 0x8da00cc65703a1))) (q (q (w 0x182c0eb402d85aa 0xee03481208073 0x16b201fc6a90485 0x197411a404381de) (w 0x7625f801c808f 0x16fa027c0250a8d 0x187406e40598cae 0x17e0c580ac80bb)) (q (w 0x1122030c28b0ac9 0xb5401a405380a6 0x18e3548168806b 0x1d42033c0250389) (w 0x1974036406b8c32 0xee383803a80db 0x24d2021c17f0085 0x1c1c00e406f84be)))) (q (q (q (w 0x16602a8058803b 0x14a012c02500c1 0x474033405388f6 0x206c313881080c3) (w 0xb7c131802e80cf 0x172c46940738d52 0x68432b87db0ca2 0x10203cc17d0332)) (q (w 0x197435b407f8cba 0x19743d8408182b2 0x24616c864c8107 0x1cc200ac54b0029) (w 0x147416e85d10b4a 0x174a04ac00b0332 0x13450082dd008a 0x13c440784610a3a))) (q (q (w 0x12404a80670f72 0x66406d800b0332 0x19c38540458016 0x13416485a90c96) (w 0x2a1c32640678e62 0x118428c804900ce 0x1141a684f1101e 0x19e00581990f72)) (q (w 0x15b42b5845f1291 0x202440085c70d5a 0x208430e86550cea 0x56c0e14095809a) (w 0x724290812b048a 0x75439f881d065a 0x4402488110c3a 0x25e1a6824d009a)))))) (q (q (q (q (q (w 0x11242bd82311439 0x8cc40280971032 0x19544ce8955012a 0x118403388210c3a) (w 0x20740d984f1101e 0x1343dc8045069a 0x441cd8811026e 0x6840cc80490a0a)) (q (w 0x3043f640458016 0x13601184f1033e 0x1e9c46d80ef00ad 0x15e1cd88c30f96) (w 0x1e943cb82190d45 0x132033cb510f2a 0x1a8c2ce89610222 0x25e011809582fa))) (q (q (w 0x230c3e583930f4d 0x5f42cd804c8133 0x254033404d8046 0x5f402480110132) (w 0x13c402281a1033e 0x2d12033c00b0046 0x26fc4bc8aa10112 0x441cd806700aa)) (q (w 0x72435740678092 0xe6c3b480788113 0x97c2e884f10022 0x19c354800b0a3a) (w 0x256017806680f3 0x25a4444407980f2 0xd44878033131a 0xd639f865711c6)))) (q (q (q (w 0x1a540b5863b0061 0x86c2d28225006a 0x25413185d10b26 0x147403c801b010e) (w 0x5f4024801109e2 0x2c0d0819f0332 0x19c3548651008a 0x1ffc02188d28063)) (q (w 0x19e32b80358fb6 0x1ed203cc65711c5 0x1dd43d740958cae 0x83c1c2409b8faa) (w 0x1d2c29385830afa 0xf0c02f86d70e5a 0x17e328864f0282 0x17c1b3835d006d))) (q (q (w 0x235c44888370cba 0x21e201bc46101de 0xdc08585b906fe 0x1a5c347873f0d12) (w 0x5b418683130d2a 0x1184077877509da 0x1fbc3d388dd11c2 0x12400888c30f96)) (q (w 0x2c0d0819f02fa 0x1944018862f008a 0x27632789c0806f 0x12dc04e805f07b5) (w 0x1a3c1b18acf01aa 0x1a2434a873f13f6 0x19440888ad70d2e 0x27615f896880bf))))) (q (q (q (q (w 0x78c00d806f0111 0x19ac0ed809d1106 0x8bc1e1876b00ca 0x1ebc486890313be) (w 0xc5402f884911ea 0x13b41ff830d0626 0x4423080ef033a 0x1974328862f02fa)) (q (w 0x44434b89c50d32 0x6c03789bc80bf 0x1f4c03281550cd6 0xc54204876b13c6) (w 0x12dc25983c90626 0x2b3c0a089850926 0x1f543e7879506c6 0x1a64327805f0f76))) (q (q (w 0x2b5c34a873f13f6 0x5f400886510222 0xa64055801a80bf 0x15143a68ab110ee) (w 0x1b4400080cb063a 0xf241fe89e3142a 0x261424984b70966 0x23341b18acf0282)) (q (w 0x17c3d288c711a2 0x193c282811115ae 0x14644e1851d0ca2 0x13434a89fb0d8e) (w 0x5f40d08031006e 0x6008800b008a 0x46c38b84c701e9 0xc341e1876b0daa)))) (q (q (q (w 0xffc276822f157a 0x1dd423080ef06c6 0x1fb43cb87b70ff2 0x43f387df0fe6) (w 0x1a5c34c89c5133a 0x5f42828011009a 0x11400581a1033e 0xdc32880310c5e)) (q (w 0x10407c890a8003 0x43eb87fb119e 0x5f42828011006e 0x1974022800b033e) (w 0x1184077822e8003 0x20c3eb88f9109a 0x9ec54c40378cba 0xdc2d18aa10a32))) (q (q (w 0x441cd83a706b2 0x2c0d0817d0092 0x193202fc031008a 0x25142d182db0a32) (w 0x2c28283bd00fe 0x166c06040658062 0x4402f86f512c2 0x114005819f02fa)) (q (w 0x2a6202fc0650ca2 0x168c28c864d0592 0x2512037c8c9119e 0x15c28e89f10a0e) (w 0x237c47084610b46 0x1bc02f88d90f96 0x124008800100ca 0x2c0d0819902fa)))))))) (q (q (q (q (w 0x19743288031008a 0x10401e890a8003 0x13c4000403d8176 0x13c446740018016) (w 0x2c024830f00be 0x2a8454c40418cba 0xe6c04980410b46 0x175c01880490022)) (q (w 0x10c25140418002 0x10e41a81a705ea 0x67c02484f11632 0x175c01880450016) (w 0x14dc46140018002 0xc3a02bc0b70752 0x19740208001007a 0x5f402485050022))) (q (q (w 0x1944022800b033e 0x2c28c80908003 0x124562403d8062 0x2c28c89c309e2) (w 0x106018803d0b52 0x10402a80970f65 0x12402689db160a 0x401180450342)) (q (w 0x16a40d380110016 0xf60188049007a 0x24b454480c712d9 0x1f2a020c69713b6) (w 0x5f40b6804d01de 0x25ec4b6405f8046 0x276c02085f914da 0x114024801100be)))) (q (q (w 0xc400585190046 0x25c2020c03d0002 0x230c466804d0c4e 0x11402480110082) (w 0x2c000802309e2 0x10c54b4001807a 0x11dc0778160807b 0x13c401181790f4a)) (w 0x1e54043879d02fa 0x1e9c0cf87970222 0x114008800100f6 0x10600581a10092)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1318926),(1,15704932475),(2,10551929455767118389273),(3,1139544311757283542),(4,15302230151),(5,224),(6,12322933991431280402446),(7,15302230155),(8,78),(9,15302230163),(10,896300931008729160543122047015),(11,11543904272),(12,1693422187086274585),(13,11677450286),(14,86446092020564046375149596),(15,16107536513),(16,16107315329),(17,1843263),(18,599228871227253694528621895694),(20,8782503735888970096005641551355918),(21,5111768928800609404471177875161118),(22,14508844018487257410519054),(23,16912842881),(24,2064545),(25,138554706501746),(26,623986463087123701789205192718),(27,4868134870598930473116870627295263),(28,86447051503473952019415152),(29,86446092020557445413068826),(30,73148055830966091160739854),(31,13873086583592695021680),(32,1319040),(34,1318942),(35,4501514517373241507888),(36,219),(37,1094503917571096749),(39,38688983890906357032017937),(40,626464157735231702525732356240),(41,57494222554432415304895321982657814599),(42,16242131067),(43,827014676889565655717609332750),(44,940910601112730732725827108924),(46,8965694149300729634845),(48,492781045625923436017268661065435272437774),(49,76171255940843676023586878),(51,623986463087146219787342045198),(52,14362001441),(53,1666400589322010674),(54,549501283859103806),(56,16107536496),(57,138551082877057),(59,4868318111418661510194231224426558),(60,138553095888986),(63,131950053163089),(64,8855274910681839951899),(65,131951060066320),(66,76473450479738993033724076),(70,119860794843279),(71,117658281451606),(73,139104463184045),(74,138548129832976),(76,36225803677359560435927575795417219103),(77,579399463626165697181223477262),(87,316947410031957933149250625550),(88,15302230183),(90,2596457949037800486361735711146015),(92,86441406191725022619574289),(95,7674696810111240904840),(112,129661795677186954883579930),(121,9298140900131283918875),(126,27808651491857247890653213),(129,316949525209420400431387066385),(130,9298212941231439978587),(134,1058470169931014317),(139,275400804713820530400598173837128175149968681121079313),(147,11611119761),(148,139103321825437),(149,1859756),(150,4612208498113751007292),(160,198094285300995596590237564945),(161,125356943433888),(164,5111761502069281994995005567393822),(168,132503030710302),(169,6936696433977169379421),(171,12685000750),(177,1139543212312363181),(187,9298212957725321977899),(189,129204361732262),(199,16980074668),(200,76473487395749538381136049),(211,14631141466),(229,15827585655463867498510),(233,16174645294),(234,228707009511486),(238,14563745926),(246,1094506666618839215),(250,11142342353119804121105),(264,2312459644815663563120083462258719),(275,8043618117555973234715),(281,8855148803289835233310),(286,138554706854005),(295,1657386792527454249),(298,12765561280206010277917),(311,12483657786),(330,38689020838445948128845853),(334,576527829492760638),(348,1094503917571096746),(371,131957099864170),(378,11544002588),(384,132506721820832),(391,131956026122330),(399,233104854622267),(402,132502762291357),(412,4722915955013493014554),(416,16242229475),(422,131951999590430),(437,138554774405307),(438,132506990723248),(443,981897982156300426),(445,37783101309046414865981457),(463,131956831428710),(470,4612212995665527406632),(477,86446239585456102966550542),(489,14020088508102268911676),(492,7708172398800220013494626989596701),(524,1058465773025329290),(537,132503768924305),(544,16443654293),(571,981886983012835344),(582,9298140883638609731611),(589,8043618171438351753274),(590,1085463729074946190),(591,1094501713648107550),(593,1409048),(605,981871589849776161),(607,86871888756769),(619,15704883306),(629,623989789920938289459811844252),(658,12483674158),(663,15302287532),(695,72846488431829688939323532),(698,1085471425857708205),(701,100949475365900790123339790),(708,128657222615129),(717,86441553689108172293513230),(718,316949525209420400981277098001),(732,981870484633411611),(748,8855491124699466162336),(769,96218878574749),(786,139099832058001),(810,233105056022590),(818,6369275849254661976053983750774815),(826,3481969),(845,16175112400),(847,927828394320977935),(852,16913399937),(860,3481903),(863,15385134046661587845146),(867,3416379),(869,129207783759915),(881,264946673646399610962649014289),(896,125356138160300),(903,109412398870107956040917039),(908,103365838373009),(914,198094285153421644000561152017),(920,11544018974),(922,747772005199160331514836926478),(923,302083665936084429574922018841),(927,3416427),(934,15705358563),(942,3416435),(945,139104463192252),(962,138554774405298),(965,129207784259659),(968,12765709898993713274909),(1050,14362706006),(1065,16912842876),(1174,3449209),(1188,576527830298067006),(1204,133603280773290),(1206,235304079278142),(1210,279798327893830694733579763729),(1212,138553096355963),(1213,128657491705979),(1222,109411771653779054783848495),(1230,3481935),(1231,3514703),(1242,230906032767038),(1245,139102986281120),(1258,139099966382240),(1260,3416445),(1261,3514655),(1266,16980418748),(1277,3416411),(1280,138549069357086),(1284,139104395567264),(1299,68727194976318),(1301,86441406115155032525709329),(1302,38690127512462889884762126),(1308,129206173802669),(1320,1134993975368638494),(1330,103915594293390),(1340,1945625415486496830),(1348,1693423836420825113),(1355,16241754226),(1360,129207985979598),(1378,1094500068408082604),(1393,7674746351356409421964),(1396,132503701921952),(1434,7600896314764337471503),(1444,981886983952359454),(1451,102815948341393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1305387 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1c0412481c902c5 0x1eac020808304be 0x1d4043807b0f3a 0x68402280310002) (w 0x74a000c00b0022 0x404a80831412 0x8453281d28063 0x1ec00d80310e32)) (q (w 0x1d40008011010e 0x13d439840318ca2 0x10cc05e82230083 0x2c01083ef04ce) (w 0x1f400b40438002 0xc4021801103a6 0x127400d404580ea 0x254039807d042e))) (q (q (w 0x400880451412 0x1d401880430ca2 0x6c4ea801e808b 0x11404186a900fa) (w 0x4432880310086 0x1cc2018c0750002 0x4427a801700f6 0x299416f40438016)) (q (w 0x6c021804584ae 0x4008839b0d3e 0x2c01184f500ea 0x136230806c8087) (w 0x1f4455088f30006 0x1c441a81c90502 0x114124870103a6 0x441cd822b04ba)))) (q (q (q (w 0x8c27880750092 0xe00080430016 0x12e451c83590529 0x1f740a48b351042) (w 0x49c5ab862505be 0x10c1cd873104c2 0x6c04388110002 0x12400880230006)) (q (w 0xc6005803109ea 0x10cc05e82230e61 0x21c01883ef04ce 0x8c02180030036) (w 0x2c008807509ea 0x3fc14440038002 0x4c05880090a5e 0xfbc004c4f10d36))) (q (q (w 0x4e00584f50016 0x4c11182250add 0x2c1f782670866 0x8942e840138002) (w 0x3f2018c26305be 0x1ffc487817706c6 0x195c44440438cae 0x98c2ba82de80bf)) (q (w 0x19c50040658002 0x195c246406780f2 0x12c082804280db 0x504108803306b2) (w 0x17c500806700da 0x151425f809500f2 0x28e42c4829c8067 0x1952021c35906c6))))) (q (q (q (q (w 0x264408404b933a 0xcc02583a70086 0xc041b684bf0ac2 0x55c27884f50046) (w 0x89401883bd00ca 0x98c4bc82df055a 0x441928a0915d2 0x400180490016)) (q (w 0xce16780318026 0x214c137805d0079 0xb7c0d3815105ea 0xc400180490066) (w 0x2c27a84f10002 0x1cc41b5803c8067 0xc02480330256 0x2c27a84f10062))) (q (q (w 0x102019c031005e 0x102021c62b0e6e 0xab416f824d0dc6 0x21426b81e50086) (w 0x62c095822b04de 0x10c27888348087 0x69c17a84a3031e 0x1240058033002e)) (q (w 0x401881d30026 0xb2c01783388067 0x6143714043855a 0x10c16f824d0946) (w 0x74c0f284f50e62 0x69c3158013002e 0x4024800b0066 0x2a8400740438062)))) (q (q (q (w 0x441cd800f8832 0x102025c0310092 0x12c26b8043023a 0x12400581a704de) (w 0xef401440418062 0x2453c89490e62 0x2a5c11e84f50046 0x9341b584a30c3a)) (q (w 0x63c16f8853005e 0x69c0958041057a 0x4c0188033002e 0xc00080490016) (w 0x13d401180768013 0xe6c0c7885309e2 0x24024800b0022 0x5e203806a8027))) (q (q (w 0x207c3d98a2b0fb1 0x5c00c87ca8053 0x1ed45158820802f 0xec01480170fb6) (w 0x25b43ae892d13b6 0x42c13581d5136a 0x8c15482a50036 0x1d8c35484f109ea)) (q (w 0x25a4110825700aa 0x2d5c15d814305be 0x24024800b037a 0x92009c0130002) (w 0x21dc034880f022e 0x5e46187a5119e 0x5c20387910039 0x1ae44ce896d13b6)))))) (q (q (q (q (q (w 0xc27a86550cea 0x195c27881d513f6 0x4c31789790012 0x2c01180110092) (w 0x122c08581528033 0x163c04d401d8926 0x88410f801d06b2 0x6f416382df0286)) (q (w 0x101c05a801900ee 0x7544fd80010736 0x26744b689db002e 0x25e432a86750d72) (w 0x13d401186570c5e 0x24009800b09e2 0x6600880490006 0x13c400c84bb0131))) (q (q (w 0x195c005802309ea 0x124009862f12f2 0x294454440198022 0x26d449680190f72) (w 0x26744b689db002e 0x25e432a86750d72 0x13d401186570c5e 0x24009800b09e2)) (q (w 0x6600880490006 0x207c3d980b90fb1 0x26744ed80170032 0x19544b686750d72) (w 0x8c27a84f10006 0x25e400486570016 0x4402480130c5e 0x25e432b8a2c8033)))) (q (q (q (w 0x4740e5401d8c5e 0x12ec0c2879f12da 0x25e432b80ef003a 0x14ac365401d8c5e) (w 0x1f543e985c703ea 0xdec02386750d72 0x1f041e78251063e 0x195c00e87950fae)) (q (w 0x13a00ec62f12f2 0x230c3d2887700d2 0xa62bd88da804b 0x13c4001801d0049) (w 0x195c005802309ea 0x4402480130012 0xac40c401d8032 0x207411983cf008e))) (q (q (w 0x4400c801d0f32 0x2c01184f50012 0x124009862f12f2 0xe6c30180768033) (w 0x13c400480490022 0x4005802309ea 0x201c02e87dc803b 0x1762012c6571022)) (q (w 0x4009800903da 0x1e9c01488de8057 0x6043cf40299186 0x276c014859b00ba) (w 0x25e432a896d133a 0x15ec3fb402f8c5e 0x1fb4018c7fb0f2e 0xac32a802f133a))))) (q (q (q (q (w 0x13c40018011004a 0x25e4004865709ea 0x7402480130c5e 0x2c01180190036) (w 0x340298906804b 0x2ba006c39b0af6 0x3440e89110302 0x1e7c1ec87b2801b)) (q (w 0xa400b8031001a 0x19d435c899d13b6 0x25b436389fb13b2 0x18bc4bc81d50caa) (w 0x7240bd8076801b 0x74012800d0bb2 0x441cd80190036 0x4c00180010092))) (q (q (w 0x2c01184f509e2 0x1622006c0090cae 0x43402c80630b2a 0x7544ec82ad0682) (w 0x5e31789790cae 0x2341bb82fd15c5 0x5c3c2874d1472 0xa044b689db0072)) (q (w 0x114122808b0392 0x741678223042e 0x441cd825d0e32 0x2c01184f509e2) (w 0x18bc4bc80090cae 0x400680490026 0x9c02d80a6802f 0xe9c1de80bf017a)))) (q (q (q (w 0xb7c1118a3906b2 0x13aa00cc39b04c2 0x2f4571802703ba 0x15c11183bd017e) (w 0x1dc130801905be 0x2400180490736 0x2c01184f509e2 0x5c000800d0c5e)) (q (w 0x49c03b401d8022 0x2402480110736 0x2c01184f509e2 0x1743fc4025801a) (w 0x1c3a013c8dd1106 0x4b4127849b075a 0xab4013859507a6 0x98400c803905be))) (q (q (w 0x742a280770412 0x276433a899d13b6 0x75432a896d0e7e 0x13d427880030736) (w 0x2432b800b0046 0x34024862f12f2 0x4c00b85250002 0x162200ec0250022)) (q (w 0xab42fd8a27025a 0xfc16f81490cca 0x24b403b82610032 0x19544da86c7133a) (w 0x1494012801d03aa 0x195c4bc800d002e 0x124008839b0c5e 0x4c00480030002))))))) (q (q (q (q (q (w 0x2c01184f509e2 0x208401a8914801b 0x3427a800311c6 0x5e00584f10092) (w 0x95200ec093001d 0x75420384a713f6 0x220c3fc88cd1376 0x135c173890d11ba)) (q (w 0x41cd8017003a 0x4401180130012 0x2c278804900aa 0x13540c882de803b) (w 0x1afa012c9bb0592 0x7542dc840706c6 0x1cc413781a7106a 0x5c012801f152e))) (q (q (w 0x4c00480010022 0x12402a802309ea 0x742bc800b09e2 0x18400a823a803b) (w 0x111c249401583ca 0x21dc3f2811102de 0x263200ac363002a 0x201c40e87350b7a)) (q (w 0xd8c1d383ab002a 0x143e540158456 0x230c40888790fde 0x240018049002a) (w 0x175c27a84f10026 0x1cfc4fd86c7003a 0x19544ce86b903aa 0x8c008896d13b6)))) (q (q (q (w 0x143ea40158016 0x206c44187f9119a 0x25ec4b689db002a 0x12400984f50046) (w 0x1fea002c00b09e2 0x2040a081810cba 0xd3403f82e706c6 0x56010830f0106)) (q (w 0x402486251589 0x7e00584f1000e 0x12428280150009 0x8c27a80130012) (w 0xe7a002c0110016 0x164c2e385c50a92 0x1ae42c782b90472 0x1a641ac81db0cea))) (q (q (w 0x5ac4ba8725005a 0x89a00ac251079e 0x1fc01b40258b72 0x233c442862b12da) (w 0x5ac00a89db11be 0xc2828181004a 0x8c27880130012 0x124002801d0016)) (q (w 0x76c3c540158022 0x1fdc0fa83a70a56 0x195402386b9133a 0x19741e782510c56) (w 0x543f787fb0fca 0x4c00480030092 0x74008800b0046 0x11c40c4015800a))))) (q (q (q (q (w 0x207424f8233079e 0x3cc08140259692 0x4400a8024804f 0x13d400980090092) (w 0x15e400e800b0046 0x12fc1dd4015800a 0x1e7c23b896d13b6 0x12400a87990106)) (q (w 0x13d400980090006 0x2b1200ac00b0046 0xc4b6899f0032 0x2c01184f509e2) (w 0xe6c0248aa10456 0x400480210022 0x9600f89788033 0x7400280150032))) (q (q (w 0x152002c0130092 0x560098049004a 0x244c469804d0fb5 0x24015801f1212) (w 0x2c006802309e2 0xf43984019802a 0x12400c801713aa 0x6c27a84f10006)) (q (w 0x40058023000a 0x1ffc01387b48007 0x5e35489791042 0x5c4ea80071589) (w 0x1400d8003003a 0x2400080490022 0x8c27a84f10026 0x1102001c00d0016)))) (q (q (w 0x27943258051158a 0x13c416584dd0252 0x16740c287da800b 0x25e441087b501e6) (w 0x12400880050d52 0x13d400980090002 0x2c001800d0046 0xd8c0708a968003)) (q (w 0x135c08e801f12da 0x1cc413781a710a6 0x49c0478015001e 0x3400180010042) (w 0xe6c27884f50046 0x24024800b0022 0x26 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h55 h59 h60 h91 h92 h96 h111 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u96 (R u92 (R u91 Z1421 91) 92) 96)
  have u84 := (R u96 (R u92 (R u91 Z1425 91) 92) 96)
  have u76 := (R u96 (R u92 (R u91 Z1426 91) 92) 96)
  have u124 := (R u96 (R u92 (R u91 Z1427 91) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u95 := (R u127 (R u111 Z3262 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1305387 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3961,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1069,Z2067,(R u60 Z2978 60)⟩,⟨⟨Z315,Z4059,Z315,Z315⟩,(R u92 (R u91 Z1369 91) 92),Z2283,Z3375⟩,⟨⟨Z572,Z4152,Z572,Z572⟩,(R u98 Z1737 98),(R u127 (R u111 Z2428 111) 127),Z3718⟩,⟨Z779,(R u34 Z1911 34),(R Z2724 u55 55),Z3876⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3980,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1115 82),Z2114,(R u63 Z3135 63)⟩,⟨⟨Z343,Z4093,Z343,Z343⟩,Z1490,(R u111 Z2315 111),Z3489⟩,⟨Z638,Z1780,Z2488,Z3760⟩,⟨(R u96 Z823 96),Z1971,Z2779,Z3905⟩⟩,⟨⟨⟨Z194,Z4003,Z194,Z194⟩,Z1167,(R u98 Z2163 98),Z3220⟩,⟨⟨Z406,Z4113,Z406,Z406⟩,Z1534,Z2344,Z3553⟩,⟨Z667,(R u34 Z1813 34),(R u98 (R u82 Z2586 82) 98),Z3806⟩,⟨Z917,Z2014,(R Z2880 u55 55),(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4025,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u96 Z1222 96),(R u60 Z2233 60),(R u63 Z3272 63)⟩,⟨⟨Z472,Z4130,Z472,Z472⟩,Z1659,Z2375,Z3644⟩,⟨Z736,Z1862,Z2647,Z3840⟩,⟨Z1033,Z2045,(R Z2934 u59 59),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3967,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,Z2077,(R (R Z3015 u90 90) u124 124)⟩,⟨⟨Z328,Z4064,Z328,Z328⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2295,Z3434⟩,⟨⟨(R Z590 u28 28),Z4157,(R Z590 u28 28),(R Z590 u28 28)⟩,(R u98 (R Z1745 u66 66) 98),Z2450,Z3724⟩,⟨Z786,Z1929,Z2736,Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3986,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1126,(R u34 Z2125 34),(R u63 Z3139 63)⟩,⟨⟨Z353,Z4097,Z353,Z353⟩,(R (R Z1497 u95 95) u125 125),Z2330,Z3500⟩,⟨Z650,Z1792,Z2513,Z3764⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1983 u47 47) u55 55),Z2788,Z3909⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4007,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4117,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u96 Z1541 96),Z2356,Z3595⟩,⟨Z693,(R u98 Z1828 98),Z2604,Z3813⟩,⟨(R u91 Z961 91),Z2018,(R Z2884 u55 55),(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4029,(R Z270 u2 2),(R Z270 u2 2)⟩,(R Z1231 u84 84),(R u60 Z2242 60),Z3321⟩,⟨⟨Z513,Z4135,Z513,Z513⟩,(R u34 (R u1 Z1669 1) 34),Z2379,Z3675⟩,⟨(R Z747 u47 47),Z1872,(R u60 Z2656 60),Z3859⟩,⟨Z1043,Z2053,Z2947,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3971,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1087 18),Z2089,(R u60 (R (R Z3093 u28 28) u59 59) 60)⟩,⟨⟨Z332,Z4083,Z332,Z332⟩,Z1464,(R Z2300 u47 47),Z3458⟩,⟨⟨Z622,Z4162,Z622,Z622⟩,Z1754,(R Z2459 u47 47),Z3738⟩,⟨Z795,(R u98 Z1942 98),(R (R Z2752 u119 119) u125 125),Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3993,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1135,(R u34 Z2134 34),Z3183⟩,⟨⟨Z382,Z4104,Z382,Z382⟩,Z1509,Z2335,Z3521⟩,⟨Z654,Z1798,Z2539,Z3784⟩,⟨(R u82 (R u65 Z862 65) 82),Z1991,Z2799,Z3914⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4012,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1192,(R u111 Z2207 111),(R u63 Z3236 63)⟩,⟨⟨(R u65 Z443 65),Z4121,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u63 Z1568 63),Z2363,Z3620⟩,⟨Z720,(R u98 Z1839 98),(R (R Z2619 u55 55) u59 59),Z3827⟩,⟨(R u18 Z971 18),Z2025,(R (R Z2909 u119 119) u128 128),(R Z3933 u76 76)⟩⟩,⟨⟨⟨Z287,Z4051,Z287,Z287⟩,(R Z1259 u27 27),(R Z2270 u124 124),Z3328⟩,⟨⟨Z521,Z4140,Z521,Z521⟩,(R u98 (R u65 Z1695 65) 98),(R u127 (R u111 Z2414 111) 127),Z3684⟩,⟨(R u111 Z754 111),Z1888,Z2679,Z3863⟩,⟨Z1052,Z2058,(R (R Z2960 u123 123) u125 125),Z3952⟩⟩⟩,⟨⟨⟨⟨Z88,Z3975,Z88,Z88⟩,(R u82 Z1108 82),Z2102,(R u63 Z3125 63)⟩,⟨⟨Z336,Z4088,Z336,Z336⟩,Z1471,(R u111 Z2306 111),Z3464⟩,⟨Z632,Z1766,(R u111 Z2465 111),Z3749⟩,⟨(R u96 Z813 96),(R u98 Z1950 98),Z2767,Z3897⟩⟩,⟨⟨⟨Z158,Z3998,Z158,Z158⟩,(R Z1154 u55 55),(R u98 Z2152 98),Z3198⟩,⟨⟨Z401,Z4108,Z401,Z401⟩,(R Z1521 u32 32),Z2339,Z3540⟩,⟨Z660,(R u34 Z1802 34),(R u34 (R u18 Z2560 18) 34),Z3792⟩,⟨(R u18 (R Z900 u2 2) 18),(R u111 Z2002 111),Z2859,(R Z3919 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4021,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1211,Z2228,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z450 65),Z4126,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 (R u92 Z1644 92) 96),Z2369,Z3637⟩,⟨Z724,Z1852,(R (R Z2641 u119 119) u123 123),Z3831⟩,⟨(R u18 Z986 18),Z2031,Z2918,(R Z3937 u76 76)⟩⟩,⟨⟨⟨Z308,Z4055,Z308,Z308⟩,Z1280,(R (R Z2275 u76 76) u124 124),Z3339⟩,⟨⟨(R u91 Z554 91),Z4145,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u98 Z1731 98),(R u127 (R u111 Z2422 111) 127),Z3697⟩,⟨(R u111 Z768 111),Z1901,Z2700,Z3871⟩,⟨Z1059,Z2062,Z2965,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3962,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1070,Z2070,Z2990⟩,⟨⟨Z317,Z4060,Z317,Z317⟩,(R u92 (R u91 Z1370 91) 92),Z2284,Z3380⟩,⟨⟨Z574,Z4153,Z574,Z574⟩,(R u98 Z1739 98),(R u111 Z2430 111),Z3719⟩,⟨Z781,(R u34 Z1916 34),(R Z2726 u55 55),Z3877⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3981,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1119 82),Z2117,(R u63 Z3136 63)⟩,⟨⟨Z345,Z4094,Z345,Z345⟩,(R Z1494 u95 95),(R u111 Z2317 111),Z3493⟩,⟨Z643,Z1782,Z2499,Z3761⟩,⟨(R Z825 u76 76),(R (R Z1979 u47 47) u55 55),Z2781,Z3906⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4004,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1176 u95 95),Z2170,Z3222⟩,⟨⟨(R u1 Z417 1),Z4114,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1535,Z2345,Z3560⟩,⟨Z668,Z1824,(R u98 (R u82 Z2587 82) 98),Z3808⟩,⟨(R Z938 u27 27),Z2015,(R Z2881 u55 55),(R Z3926 u76 76)⟩⟩,⟨⟨⟨Z244,Z4026,Z244,Z244⟩,(R u96 Z1223 96),(R u60 Z2235 60),Z3317⟩,⟨⟨(R Z484 u2 2),Z4132,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u34 (R u1 Z1663 1) 34),Z2376,Z3651⟩,⟨Z738,Z1866,(R u60 Z2652 60),Z3848⟩,⟨Z1037,Z2047,(R Z2935 u59 59),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3968,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1077 18),Z2080,(R (R Z3017 u90 90) u124 124)⟩,⟨⟨Z329,Z4079,Z329,Z329⟩,Z1447,(R Z2297 u47 47),Z3439⟩,⟨⟨Z618,Z4158,Z618,Z618⟩,Z1746,(R Z2456 u47 47),Z3733⟩,⟨Z788,(R u98 Z1932 98),(R (R Z2747 u119 119) u125 125),Z3882⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3990,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1129,(R u34 Z2126 34),(R u63 Z3140 63)⟩,⟨⟨Z361,Z4098,Z361,Z361⟩,(R (R Z1499 u95 95) u125 125),Z2331,Z3503⟩,⟨Z651,Z1794,Z2525,Z3765⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1984 u47 47) u55 55),Z2789,Z3911⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4008,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4118,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u96 Z1542 96),Z2358,Z3596⟩,⟨Z701,(R u98 Z1829 98),Z2610,Z3816⟩,⟨Z962,Z2019,Z2901,(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4030,(R Z273 u2 2),(R Z273 u2 2)⟩,Z1235,(R u60 Z2243 60),Z3323⟩,⟨⟨Z516,Z4136,Z516,Z516⟩,(R u98 (R u65 Z1689 65) 98),Z2380,Z3680⟩,⟨(R Z748 u47 47),Z1877,(R u60 Z2664 60),Z3860⟩,⟨Z1044,Z2054,Z2948,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3972,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1089 18),Z2093,(R u60 (R (R Z3094 u28 28) u59 59) 60)⟩,⟨⟨Z333,Z4084,Z333,Z333⟩,Z1468,(R Z2302 u47 47),Z3460⟩,⟨⟨Z628,Z4164,Z628,Z628⟩,Z1763,(R Z2460 u47 47),Z3739⟩,⟨(R u96 Z806 96),(R u98 Z1943 98),Z2753,Z3886⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3994,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1137,(R u98 Z2145 98),Z3194⟩,⟨⟨Z388,Z4105,Z388,Z388⟩,Z1510,Z2336,Z3524⟩,⟨Z656,Z1799,Z2541,Z3787⟩,⟨(R u82 (R u65 Z864 65) 82),(R u111 Z1993 111),Z2802,Z3915⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4016,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1198,(R Z2220 u123 123),(R u63 Z3240 63)⟩,⟨⟨(R u65 Z446 65),Z4123,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u63 Z1569 63),Z2365,Z3632⟩,⟨Z721,(R u98 Z1840 98),(R (R Z2620 u55 55) u59 59),Z3828⟩,⟨(R u18 Z973 18),Z2026,(R (R Z2910 u119 119) u128 128),(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4052,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u91 Z1273 91),(R (R Z2272 u76 76) u124 124),Z3333⟩,⟨⟨Z525,Z4142,Z525,Z525⟩,(R u34 Z1720 34),(R u127 (R u111 Z2416 111) 127),Z3686⟩,⟨(R u111 Z757 111),Z1894,(R (R Z2695 u84 84) u124 124),Z3864⟩,⟨Z1053,Z2059,(R (R Z2961 u123 123) u125 125),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3976,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1109 82),Z2106,(R u63 Z3126 63)⟩,⟨⟨Z340,Z4089,Z340,Z340⟩,Z1473,Z2307,Z3465⟩,⟨Z633,Z1769,(R u111 Z2468 111),Z3756⟩,⟨(R u96 Z817 96),Z1958,Z2768,Z3899⟩⟩,⟨⟨⟨Z159,Z3999,Z159,Z159⟩,(R Z1155 u55 55),(R u98 Z2154 98),Z3199⟩,⟨⟨Z402,Z4109,Z402,Z402⟩,(R u96 Z1528 96),Z2341,Z3543⟩,⟨Z663,(R u34 Z1803 34),(R u34 (R u18 Z2561 18) 34),Z3794⟩,⟨(R u82 Z902 82),(R Z2007 u119 119),Z2872,(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4022,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1212,(R u60 Z2229 60),(R u63 Z3267 63)⟩,⟨⟨(R u65 Z452 65),Z4127,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u96 Z1646 96),Z2370,Z3639⟩,⟨Z727,Z1854,(R (R Z2642 u119 119) u123 123),Z3833⟩,⟨Z1023,Z2037,Z2920,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z309,Z4056,Z309,Z309⟩,(R Z1286 u90 90),Z2276,Z3341⟩,⟨⟨(R u91 Z555 91),Z4146,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u98 Z1732 98),(R u127 (R u111 Z2424 111) 127),Z3703⟩,⟨(R Z771 u95 95),Z1905,Z2710,Z3873⟩,⟨Z1063,Z2063,(R u60 Z2966 60),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3963,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1072,Z2074,Z2997⟩,⟨⟨Z318,Z4061,Z318,Z318⟩,(R u92 (R u91 Z1375 91) 92),Z2285,Z3399⟩,⟨⟨Z587,Z4154,Z587,Z587⟩,(R u98 Z1740 98),Z2435,Z3721⟩,⟨Z782,(R u34 Z1917 34),Z2732,Z3878⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3982,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1120 82),(R u34 Z2119 34),(R u63 Z3137 63)⟩,⟨⟨Z348,Z4095,Z348,Z348⟩,(R (R Z1495 u95 95) u125 125),(R Z2327 u125 125),Z3495⟩,⟨Z646,Z1789,Z2511,Z3762⟩,⟨Z830,(R Z1981 u55 55),Z2783,Z3907⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4005,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1177 u95 95) u119 119),Z2174,Z3223⟩,⟨⟨(R u1 Z420 1),Z4115,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1536,Z2354,Z3589⟩,⟨Z671,(R u98 Z1826 98),Z2594,Z3809⟩,⟨(R Z941 u27 27),Z2016,(R Z2882 u55 55),(R Z3927 u76 76)⟩⟩,⟨⟨⟨Z249,Z4027,Z249,Z249⟩,Z1224,(R u60 Z2239 60),Z3318⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u90 90),Z4133,(R (R (R Z509 u66 66) u76 76) u90 90),(R (R (R Z509 u66 66) u76 76) u90 90)⟩,(R u34 (R u1 Z1666 1) 34),Z2377,Z3654⟩,⟨Z741,Z1867,Z2654,Z3854⟩,⟨Z1038,Z2051,(R Z2938 u59 59),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3969,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1081 18),Z2083,(R u60 Z3085 60)⟩,⟨⟨Z330,Z4080,Z330,Z330⟩,Z1452,(R Z2298 u47 47),Z3445⟩,⟨⟨Z619,Z4159,Z619,Z619⟩,Z1751,(R Z2457 u47 47),Z3735⟩,⟨Z790,(R u98 Z1936 98),(R (R Z2748 u119 119) u125 125),Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3991,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1131,(R u34 Z2128 34),Z3149⟩,⟨⟨Z366,Z4102,Z366,Z366⟩,Z1500,Z2332,Z3505⟩,⟨Z652,Z1795,Z2537,Z3773⟩,⟨(R u18 (R u1 Z840 1) 18),(R u111 Z1986 111),Z2793,Z3912⟩⟩,⟨⟨⟨Z218,Z4009,Z218,Z218⟩,Z1182,(R (R Z2195 u47 47) u59 59),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4119,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1546,Z2361,Z3602⟩,⟨Z713,(R u98 Z1836 98),(R (R Z2615 u55 55) u59 59),Z3823⟩,⟨(R u91 Z963 91),Z2020,(R (R Z2906 u119 119) u128 128),(R Z3931 u76 76)⟩⟩,⟨⟨⟨Z275,Z4031,Z275,Z275⟩,Z1254,Z2250,Z3325⟩,⟨⟨Z517,Z4137,Z517,Z517⟩,(R u98 (R u65 Z1692 65) 98),Z2381,Z3682⟩,⟨(R Z749 u47 47),Z1881,(R u60 Z2665 60),Z3861⟩,⟨Z1046,Z2055,Z2958,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3973,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1103 82),Z2096,(R u60 (R (R Z3096 u28 28) u59 59) 60)⟩,⟨⟨Z334,Z4085,Z334,Z334⟩,Z1469,(R u111 Z2303 111),Z3462⟩,⟨⟨Z630,Z4166,Z630,Z630⟩,Z1764,(R u111 Z2462 111),Z3741⟩,⟨Z807,(R u98 Z1948 98),Z2755,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3996,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1151 u55 55),(R u98 Z2148 98),Z3195⟩,⟨⟨Z395,Z4106,Z395,Z395⟩,Z1519,Z2337,Z3525⟩,⟨Z658,(R u34 Z1800 34),(R u34 (R u18 Z2551 18) 34),Z3789⟩,⟨(R u82 (R u65 Z866 65) 82),(R u111 Z1995 111),Z2804,Z3917⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4018,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1203 u32 32),Z2223,(R u63 (R (R (R Z3247 u47 47) u55 55) u59 59) 63)⟩,⟨⟨(R u65 Z447 65),Z4124,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u63 Z1573 63),Z2367,Z3633⟩,⟨Z722,(R u98 Z1841 98),Z2624,Z3829⟩,⟨(R u18 Z974 18),Z2028,(R Z2911 u128 128),(R Z3935 u76 76)⟩⟩,⟨⟨⟨Z300,Z4053,Z300,Z300⟩,(R u91 Z1274 91),(R (R Z2273 u76 76) u124 124),Z3335⟩,⟨⟨Z530,Z4143,Z530,Z530⟩,(R u34 Z1723 34),(R u127 (R u111 Z2418 111) 127),Z3688⟩,⟨(R u111 Z759 111),Z1898,(R (R Z2697 u84 84) u124 124),Z3866⟩,⟨Z1057,Z2060,(R Z2962 u123 123),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3977,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1113 82),Z2109,(R u63 Z3127 63)⟩,⟨⟨Z341,Z4090,Z341,Z341⟩,Z1478,Z2309,Z3467⟩,⟨Z634,Z1770,(R u111 Z2470 111),Z3758⟩,⟨Z818,Z1959,Z2776,Z3900⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z4000,(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,Z1158,(R u98 Z2157 98),Z3200⟩,⟨⟨Z403,Z4110,Z403,Z403⟩,(R u96 Z1529 96),Z2342,Z3546⟩,⟨Z664,(R u34 Z1810 34),(R u98 (R u82 Z2577 82) 98),Z3801⟩,⟨(R u82 Z912 82),Z2011,Z2875,(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4023,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u96 Z1216 96),Z2230,(R u63 (R u60 Z3269 60) 63)⟩,⟨⟨Z455,Z4128,Z455,Z455⟩,(R u96 (R u92 Z1649 92) 96),Z2371,Z3641⟩,⟨Z729,Z1855,(R (R Z2645 u119 119) u123 123),Z3835⟩,⟨Z1025,Z2040,Z2922,Z3940⟩⟩,⟨⟨⟨Z310,Z4057,Z310,Z310⟩,(R u18 Z1293 18),Z2281,Z3366⟩,⟨⟨(R u91 Z558 91),Z4147,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u98 Z1735 98),(R u127 (R u111 Z2425 111) 127),Z3706⟩,⟨Z777,(R u34 Z1906 34),(R Z2721 u55 55),Z3874⟩,⟨Z1064,Z2064,(R u60 Z2969 60),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3965,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1074,Z2076,(R (R Z3013 u90 90) u124 124)⟩,⟨⟨Z320,Z4062,Z320,Z320⟩,(R u91 Z1381 91),Z2286,Z3418⟩,⟨⟨(R Z588 u28 28),Z4155,(R Z588 u28 28),(R Z588 u28 28)⟩,(R u98 Z1742 98),Z2446,Z3722⟩,⟨Z784,(R u34 Z1922 34),Z2733,Z3880⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3985,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1121 82),(R u34 Z2122 34),(R u63 Z3138 63)⟩,⟨⟨Z352,Z4096,Z352,Z352⟩,(R (R Z1496 u95 95) u125 125),Z2329,Z3496⟩,⟨Z647,Z1791,Z2512,Z3763⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1982 u47 47) u55 55),Z2787,Z3908⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4006,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1179 u95 95) u119 119),Z2185,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4116,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 Z1540 96),Z2355,Z3591⟩,⟨Z674,(R u98 Z1827 98),Z2597,Z3810⟩,⟨(R u91 Z960 91),Z2017,(R Z2883 u55 55),(R Z3928 u76 76)⟩⟩,⟨⟨⟨Z262,Z4028,Z262,Z262⟩,(R u96 Z1228 96),(R u60 Z2240 60),Z3319⟩,⟨⟨Z512,Z4134,Z512,Z512⟩,(R u34 (R u1 Z1668 1) 34),Z2378,Z3670⟩,⟨(R Z746 u47 47),Z1868,(R u60 Z2655 60),Z3858⟩,⟨Z1039,Z2052,Z2946,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3970,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1083 18),Z2088,(R u60 (R Z3092 u59 59) 60)⟩,⟨⟨Z331,Z4082,Z331,Z331⟩,Z1455,(R Z2299 u47 47),Z3452⟩,⟨⟨Z621,Z4161,Z621,Z621⟩,Z1752,(R Z2458 u47 47),Z3737⟩,⟨Z792,(R u98 Z1937 98),(R (R Z2750 u119 119) u125 125),Z3884⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3992,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1134,(R u34 Z2131 34),Z3177⟩,⟨⟨Z378,Z4103,Z378,Z378⟩,Z1507,Z2333,Z3517⟩,⟨Z653,Z1796,Z2538,Z3774⟩,⟨(R u82 (R u65 Z859 65) 82),Z1988,Z2794,Z3913⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4010,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1189,(R (R Z2196 u47 47) u59 59),(R u63 Z3232 63)⟩,⟨⟨(R u65 Z441 65),Z4120,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1551 u90 90),Z2362,Z3613⟩,⟨Z719,(R u98 Z1837 98),(R (R Z2616 u55 55) u59 59),Z3826⟩,⟨(R Z966 u84 84),Z2021,(R (R Z2907 u119 119) u128 128),(R Z3932 u76 76)⟩⟩,⟨⟨⟨Z281,Z4033,Z281,Z281⟩,(R Z1256 u27 27),Z2254,Z3327⟩,⟨⟨Z519,Z4138,Z519,Z519⟩,(R u98 (R u65 Z1694 65) 98),(R u127 (R u111 Z2411 111) 127),Z3683⟩,⟨(R Z750 u47 47),Z1886,Z2670,Z3862⟩,⟨Z1051,Z2057,(R (R Z2959 u123 123) u125 125),Z3951⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3974,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1107 82),Z2100,(R u60 (R Z3097 u28 28) 60)⟩,⟨⟨Z335,Z4086,Z335,Z335⟩,Z1470,(R u111 Z2304 111),Z3463⟩,⟨Z631,Z1765,(R u111 Z2463 111),Z3745⟩,⟨(R u96 Z811 96),(R u98 Z1949 98),Z2756,Z3896⟩⟩,⟨⟨⟨Z146,Z3997,Z146,Z146⟩,(R Z1153 u55 55),(R u98 Z2151 98),Z3197⟩,⟨⟨Z400,Z4107,Z400,Z400⟩,Z1520,Z2338,Z3536⟩,⟨Z659,(R u34 Z1801 34),(R u34 (R u18 Z2557 18) 34),Z3791⟩,⟨(R u18 Z891 18),(R u111 Z1999 111),Z2805,(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4020,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1210 96),(R u60 Z2226 60),(R u63 (R u60 Z3265 60) 63)⟩,⟨⟨(R u65 Z449 65),Z4125,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 (R u92 Z1643 92) 96),Z2368,Z3635⟩,⟨Z723,Z1850,Z2636,Z3830⟩,⟨(R u18 Z983 18),Z2029,Z2912,(R Z3936 u76 76)⟩⟩,⟨⟨⟨Z307,Z4054,Z307,Z307⟩,(R u91 Z1277 91),(R (R Z2274 u76 76) u124 124),Z3337⟩,⟨⟨(R u91 Z550 91),Z4144,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u34 (R Z1729 u2 2) 34),(R u127 (R u111 Z2420 111) 127),Z3691⟩,⟨(R u111 Z763 111),Z1900,(R (R Z2699 u84 84) u124 124),Z3868⟩,⟨Z1058,Z2061,(R (R Z2964 u123 123) u125 125),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3978,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1114 82),Z2112,(R u63 Z3128 63)⟩,⟨⟨Z342,Z4092,Z342,Z342⟩,Z1481,(R u111 Z2313 111),Z3488⟩,⟨Z637,Z1778,(R Z2487 u128 128),Z3759⟩,⟨(R u96 Z819 96),Z1962,Z2778,Z3902⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z4002,(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,Z1161,(R u98 Z2160 98),Z3201⟩,⟨⟨Z405,Z4111,Z405,Z405⟩,(R u96 Z1530 96),Z2343,Z3551⟩,⟨Z666,(R u34 Z1811 34),(R u98 (R u82 Z2583 82) 98),Z3803⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),Z2013,Z2878,(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4024,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1217 96),(R u60 Z2231 60),(R u63 (R u60 Z3270 60) 63)⟩,⟨⟨Z460,Z4129,Z460,Z460⟩,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2374,Z3642⟩,⟨Z735,Z1860,(R (R Z2646 u119 119) u123 123),Z3837⟩,⟨Z1027,Z2043,(R Z2933 u59 59),Z3941⟩⟩,⟨⟨⟨Z314,Z4058,Z314,Z314⟩,(R u18 Z1297 18),Z2282,Z3368⟩,⟨⟨(R Z560 u76 76),Z4148,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u98 Z1736 98),(R u127 (R u111 Z2427 111) 127),Z3716⟩,⟨Z778,(R u34 Z1910 34),(R Z2722 u55 55),Z3875⟩,⟨Z1065,Z2065,(R u60 Z2977 60),Z3960⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
