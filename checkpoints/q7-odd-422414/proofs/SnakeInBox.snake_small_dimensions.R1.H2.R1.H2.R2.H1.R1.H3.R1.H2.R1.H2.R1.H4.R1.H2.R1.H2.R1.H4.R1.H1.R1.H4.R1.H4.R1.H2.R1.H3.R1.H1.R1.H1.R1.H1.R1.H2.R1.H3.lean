import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 7084346957107568115856) (lf 68725718605853) (lf 3449251)) (node (lf 7674638256168252833928) (lf 136902151184553) (lf 1630362445917470794) (lf 16912449566)) (node (lf 53330676293663) (lf 106115489988768) (lf 68727597867061) (lf 12885540928)) (node (lf 8560118009301034123400) (lf 53331750412305) (lf 3162411) (lf 8560118009301034123400))) (node (node (lf 10134610055) (lf 8929043885775664726162) (lf 1859683) (lf 100065222246416)) (node (lf 10268893331) (lf 103366643761306) (lf 68727060930605) (lf 16644333688)) (node (lf 105563922071696) (lf 1876181) (lf 1693419988130267192) (lf 16241942642)) (node (lf 4094009387) (lf 16309182611) (lf 3342661) (lf 4094009387))) (node (node (lf 5033517067) (lf 1499191) (lf 2007269) (lf 10201284632)) (node (lf 7969822190145161560200) (lf 103916399599773) (lf 62129454063665) (lf 136351119769646)) (node (lf 1876137) (lf 15638143177) (lf 1711436585663037500) (lf 15435874400)) (node (lf 3288719399) (lf 14564352151) (lf 3440993) (lf 3288719399))) (node (node (lf 918828892453707914) (lf 66524816023593) (lf 66527500754985) (lf 11677319198)) (node (lf 121508719730837) (lf 483359) (lf 1666395641519685682) (lf 138550679928886)) (node (lf 6715398561535624495238) (lf 100344827939109294114947084) (lf 3514795) (lf 6715398561535624495238)) (node (lf 62126769446929) (lf 16711885013) (lf 3375473) (lf 62126769446929)))) (node (node (node (lf 1597575) (lf 92484965266054652776169490) (lf 68725987057693) (lf 3219847)) (node (lf 10403111059) (lf 9150449853405433594024) (lf 130307900334251) (lf 12215148598)) (node (lf 35736342732817) (lf 1630403) (lf 139104664576213) (lf 126456722931776)) (node (lf 129204361732267) (lf 62128917192777) (lf 3244349) (lf 129204361732267))) (node (node (lf 13355901063) (lf 7852236853) (lf 106994141370980030466244642) (lf 9664315408)) (node (lf 12282159251) (lf 68723839311925) (lf 132507057873069) (lf 105564793733166)) (node (lf 417827) (lf 15503794375) (lf 136905641238713) (lf 15704342606)) (node (lf 11879686315) (lf 6241853525) (lf 3457357) (lf 11879686315))) (node (node (lf 13624254603) (lf 101717107957911) (lf 1612345848116297766) (lf 131951596797976)) (node (lf 50031738740763) (lf 139101174472885) (lf 1657386792259289136) (lf 12214362166)) (node (lf 1026919682631073954) (lf 50033081294923) (lf 139104664527037) (lf 15436914790)) (node (lf 96768768688294) (lf 1728711) (lf 3162467) (lf 96768768688294))) (node (node (lf 96216999387275) (lf 101717107974297) (lf 132506789404873) (lf 548894)) (node (lf 8117414155484147122316) (lf 11732417493144888000542) (lf 134706483585203) (lf 12482887738)) (node (lf 3825606697) (lf 14832771277) (lf 3326221) (lf 3825606697)) (node (lf 132503030849709) (lf 16711884953) (lf 3482023) (lf 132503030849709)))) (node (node (node (lf 1335443) (lf 102816485367955) (lf 121510263619740) (lf 3473789)) (node (lf 14161240211) (lf 9150449853405299277976) (lf 129758144315562) (lf 1597603)) (node (lf 53328528744465) (lf 11953940565911115726914) (lf 139104933028021) (lf 136352327729216)) (node (lf 102816082649227) (lf 114912656949392) (lf 3375425) (lf 102816082649227))) (node (node (lf 110510650499207) (lf 16443154611) (lf 8929278099347788546210) (lf 85772107743256)) (node (lf 88520954929301) (lf 68723570745373) (lf 139104396091597) (lf 11677679662)) (node (lf 1466531) (lf 5973352521) (lf 136905574121656) (lf 1876058)) (node (lf 12685025453) (lf 14295916693) (lf 3490127) (lf 12685025453))) (node (node (lf 11476885643) (lf 101167352135846) (lf 127558852821158) (lf 102265050841116)) (node (lf 85772310036618) (lf 9298010295745849426076) (lf 132506990739664) (lf 12214599734)) (node (lf 96218610196615) (lf 58829979639883) (lf 139104597278908) (lf 16644874360)) (node (lf 1450033) (lf 118761350283414) (lf 3457383) (lf 1450033))) (node (node (lf 95667176464522) (lf 136902151184567) (lf 136905372803273) (lf 786462)) (node (lf 18144022470681) (lf 11806208974138999439392) (lf 134156727763122) (lf 15369453626)) (node (lf 12416524455) (lf 15906480269) (lf 3359007) (lf 12416524455)) (node (lf 106114751783057) (lf 1558296054712647754) (lf 3391859) (lf 106114751783057)))) (node (node (node (lf 4765048839) (lf 133603213631667) (lf 1585320401323098144) (lf 85771570872336)) (node (lf 954862087250813074) (lf 102816351084699) (lf 68727060930667) (lf 1876131)) (node (lf 106113677893777) (lf 1679561) (lf 9298276040562678857908) (lf 1597536)) (node (lf 6862972516324592599178) (lf 63228026200147) (lf 3522881) (lf 6862972516324592599178))) (node (node (lf 900812294652502150) (lf 12685058197) (lf 958565) (lf 100065759117336)) (node (lf 7969714099905612644488) (lf 106115557187741) (lf 9298226494919463764140) (lf 126455514972206)) (node (lf 1417379) (lf 15638012103) (lf 2072701) (lf 16241279066)) (node (lf 15906218125) (lf 14832803989) (lf 3490139) (lf 15906218125))) (node (node (lf 9887797121270329483274) (lf 1515577) (lf 1908841) (lf 15369207836)) (node (lf 121506572230797) (lf 532527) (lf 1085497268139327664) (lf 128655075131446)) (node (lf 100617059360903) (lf 112163810721930) (lf 3187075) (lf 136355548954736)) (node (lf 62125695688721) (lf 66526963769417) (lf 3457387) (lf 62125695688721))) (node (node (lf 82209907429036952849072140) (lf 106115288703129) (lf 8855486620552901755048) (lf 15704342558)) (node (lf 35736342749209) (lf 106115288670369) (lf 68727597867123) (lf 133053390143546)) (node (lf 11879653513) (lf 1504246261309030414) (lf 3260709) (lf 11879653513)) (node (lf 132504104607917) (lf 1810525) (lf 3252619) (lf 132504104607917))))) (node (node (node (node (lf 1138823) (lf 8855234388183685070992) (lf 68725987057749) (lf 3473785)) (node (lf 5570256915) (lf 136902151184537) (lf 1630362445917470762) (lf 11677319203)) (node (lf 18143888220177) (lf 106115221553312) (lf 139104933028083) (lf 12885639232)) (node (lf 1400875) (lf 62127843434513) (lf 3326251) (lf 1400875))) (node (node (lf 11208351879) (lf 8929061900174174208146) (lf 63229100089443) (lf 102264245534736)) (node (lf 100615582834823) (lf 102816283967642) (lf 110016382146554406048989228) (lf 16912769148)) (node (lf 105563922038928) (lf 1026937276964864194) (lf 1693419988130136120) (lf 16644595832)) (node (lf 4094042157) (lf 1089987672217763986) (lf 3375433) (lf 4094042157))) (node (node (lf 80396297311661228071944203) (lf 3825655859) (lf 1892455) (lf 15369175064)) (node (lf 1269787) (lf 139100906021037) (lf 1657386792527921232) (lf 138550143057966)) (node (lf 1482925) (lf 14564270217) (lf 1711436585662906428) (lf 15704342624)) (node (lf 3288719375) (lf 1777863) (lf 3473761) (lf 3288719375))) (node (node (lf 1171471) (lf 66524816023577) (lf 66528037642313) (lf 12214255646)) (node (lf 6936696433977169445004) (lf 450607) (lf 1666395090623021106) (lf 105565599039546)) (node (lf 8486285992611741450374) (lf 14027432139) (lf 3547567) (lf 8486285992611741450374)) (node (lf 91880723694654925561987088) (lf 14564368537) (lf 3408241) (lf 91880723694654925561987088)))) (node (node (node (lf 1204363) (lf 102816619602099) (lf 139103053717661) (lf 3375485)) (node (lf 12013723795) (lf 9150449853405433594008) (lf 129758144512202) (lf 12482723875)) (node (lf 53328528777233) (lf 1663171) (lf 139104664576181) (lf 128655746220096)) (node (lf 102815948431499) (lf 62128917192721) (lf 3277117) (lf 102815948431499))) (node (node (lf 13356032135) (lf 12416622771) (lf 133606435250403) (lf 9664462864)) (node (lf 12282159239) (lf 68723839311917) (lf 139104127639757) (lf 11677491246)) (node (lf 811043) (lf 15503777927) (lf 136905641107641) (lf 16107044942)) (node (lf 12684992683) (lf 14564368595) (lf 3359055) (lf 12684992683))) (node (node (lf 10403045515) (lf 101717107859607) (lf 1612345848116068390) (lf 10469228572)) (node (lf 85231410240267290920763402) (lf 106115557073053) (lf 132507057856721) (lf 13087719478)) (node (lf 1368103) (lf 58829174317131) (lf 139104664395965) (lf 15705350250)) (node (lf 96768768688270) (lf 1728663) (lf 3342691) (lf 96768768688270))) (node (node (lf 96216999387271) (lf 136901614297269) (lf 132506789404841) (lf 1597470)) (node (lf 2214846491) (lf 1581121) (lf 133605898215603) (lf 12482986042)) (node (lf 7046832169) (lf 15906513101) (lf 3522833) (lf 7046832169)) (node (lf 106114751783081) (lf 136903762026649) (lf 3506545) (lf 106114751783081)))) (node (node (node (lf 1597587) (lf 133603213615283) (lf 138553297895580) (lf 3506557)) (node (lf 14161436819) (lf 1531963) (lf 1062978719843958954) (lf 1335374)) (node (lf 53330676293657) (lf 1646787) (lf 9298276040563618513076) (lf 138551351017536)) (node (lf 129205167055019) (lf 131955422757008) (lf 3440961) (lf 129205167055019))) (node (node (lf 92919001391241) (lf 12685090997) (lf 827491) (lf 10200793112)) (node (lf 88520954929289) (lf 95507501207548606221221916) (lf 139104396091565) (lf 11677728814)) (node (lf 1859747) (lf 99135754527527676485877768) (lf 136905573990584) (lf 15435874394)) (node (lf 15906250925) (lf 14832836821) (lf 3359067) (lf 15906250925))) (node (node (lf 13624369291) (lf 101167352135830) (lf 1044962122311188646) (lf 105563585773596)) (node (lf 1286173) (lf 9298023808193998979228) (lf 132506990739632) (lf 12214640694)) (node (lf 127005338443943) (lf 50033081278475) (lf 139104060407996) (lf 16913309820)) (node (lf 62125695688745) (lf 1777753) (lf 3506535) (lf 62125695688745))) (node (node (lf 95667176464518) (lf 101717107875993) (lf 136905372803241) (lf 827422)) (node (lf 35736342749213) (lf 106115557171377) (lf 1099011914909499570) (lf 126456320278586)) (node (lf 11342766217) (lf 44535523139655) (lf 3178789) (lf 11342766217)) (node (lf 132504104607919) (lf 1558296054712647706) (lf 3424627) (lf 132504104607919)))) (node (node (node (lf 9597689991) (lf 133602945163411) (lf 1585320401323032608) (lf 9663922192)) (node (lf 954862087519248530) (lf 846779546229620890) (lf 62129722712109) (lf 15704809578)) (node (lf 106113677861009) (lf 1745097) (lf 2039929) (lf 1876163)) (node (lf 8633859947400709554314) (lf 63227623530515) (lf 3547567) (lf 8633859947400709554314))) (node (node (lf 1138699) (lf 16443220149) (lf 1876195) (lf 102264782405656)) (node (lf 7969822190145161576596) (lf 139101174472891) (lf 9298240007367613317292) (lf 128654538260526)) (node (lf 1482915) (lf 13490512009) (lf 68727329366109) (lf 16643981402)) (node (lf 8707709976289488486540) (lf 16443416725) (lf 3318163) (lf 8707709976289488486540))) (node (node (lf 9887797121271134814221) (lf 66524279136281) (lf 66528037642343) (lf 138548935098396)) (node (lf 121508719730843) (lf 532511) (lf 1990771) (lf 131953610063926)) (node (lf 127005875364007) (lf 1679437) (lf 3227907) (lf 127005875364007)) (node (lf 62126769446957) (lf 53332287234073) (lf 3506539) (lf 62126769446957))) (node (node (lf 114909770817679) (lf 136902151184565) (lf 9150634525732254580904) (lf 16107044894)) (node (lf 53328528793625) (lf 869298094524989600) (lf 68727329415253) (lf 136351925076026)) (node (lf 15637815465) (lf 1712209) (lf 3309861) (lf 15637815465)) (node (lf 106114751733905) (lf 68725987057755) (lf 3375481) (lf 106114751733905))))) (node (node (node (node (lf 1204359) (lf 8855301943827363070096) (lf 53332555767837) (lf 3506553)) (node (lf 10134659219) (lf 136901614182553) (lf 1630362445917274154) (lf 11678277678)) (node (lf 35736342732825) (lf 614467) (lf 136905641320661) (lf 12885688384)) (node (lf 90067113590792198824411146) (lf 62128917192781) (lf 3211569) (lf 90067113590792198824411146))) (node (node (lf 13355835527) (lf 1482805) (lf 106993846205060452603936802) (lf 105562780467216)) (node (lf 10268893319) (lf 1548349) (lf 139104396091627) (lf 100067235512366)) (node (lf 319523) (lf 1630279) (lf 1693419987324829752) (lf 16913031292)) (node (lf 7315267629) (lf 5973385299) (lf 3457353) (lf 7315267629))) (node (node (lf 9597722763) (lf 3691405351) (lf 57731273482311) (lf 126454038577176)) (node (lf 50029859676187) (lf 139100906021021) (lf 1657386792527921200) (lf 102266795671606)) (node (lf 1876141) (lf 15638012041) (lf 1711436585126035516) (lf 16107044960)) (node (lf 97318524510375) (lf 1777815) (lf 3490145) (lf 97318524510375))) (node (node (lf 43431850270727) (lf 66524279021593) (lf 66528037642281) (lf 12482723870)) (node (lf 8117414157133615939732) (lf 450591) (lf 134706483716307) (lf 12482797626)) (node (lf 8486322021408760414342) (lf 14832738507) (lf 3383707) (lf 8486322021408760414342)) (node (lf 106114751783085) (lf 16711885001) (lf 3441009) (lf 106114751783085)))) (node (node (node (lf 1335435) (lf 100617462112403) (lf 139103053652125) (lf 3391869)) (node (lf 14161207443) (lf 9150418326558640242840) (lf 129758144512170) (lf 12483584058)) (node (lf 53330676293661) (lf 1728707) (lf 134706483601589) (lf 131954281152576)) (node (lf 129205167038635) (lf 132505178579089) (lf 3244351) (lf 129205167038635))) (node (node (lf 7305658333200028598407) (lf 12685058227) (lf 8634112179769926238370) (lf 15369109520)) (node (lf 819738705199775878) (lf 68723839311901) (lf 139104127639725) (lf 13087653934)) (node (lf 1368227) (lf 1035937878814244998) (lf 136904835801273) (lf 16912449614)) (node (lf 11611234445) (lf 14832804051) (lf 3408207) (lf 11611234445))) (node (node (lf 11476787339) (lf 100617327796375) (lf 127008828350631) (lf 95667980976156)) (node (lf 102814874558611) (lf 139101174472877) (lf 132507057856689) (lf 12214452278)) (node (lf 88858040197222780681601030) (lf 58829979623499) (lf 139104597410012) (lf 16108003440)) (node (lf 96768768655502) (lf 14161600663) (lf 3359079) (lf 96768768655502))) (node (node (lf 783705509597364358) (lf 106115288719529) (lf 136904835915977) (lf 639006)) (node (lf 10551681742394114621454) (lf 4362543153) (lf 134156727894226) (lf 12483035194)) (node (lf 7046897705) (lf 15906611405) (lf 3244315) (lf 7046897705)) (node (lf 97318524493969) (lf 136903761928345) (lf 3539313) (lf 97318524493969)))) (node (node (node (lf 873787397950750854) (lf 133602810945683) (lf 138553297830044) (lf 3539325)) (node (lf 7748434236364146507923) (lf 103916399648939) (lf 129207784521898) (lf 1335386)) (node (lf 53330676293649) (lf 1679555) (lf 9150688575524852891828) (lf 1597518)) (node (lf 129204361715851) (lf 131955422724240) (lf 3473729) (lf 129204361715851))) (node (node (lf 110512261243017) (lf 12416622741) (lf 860261) (lf 10939990040)) (node (lf 119307817394327) (lf 106115557187765) (lf 139104127393965) (lf 11677769774)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 136904768684216) (lf 15704342618)) (node (lf 12684992653) (lf 16443449557) (lf 3391835) (lf 12684992653))) (node (node (lf 13624500363) (lf 101167352037526) (lf 127558852591782) (lf 10469720092)) (node (lf 85837127663781805736230924) (lf 532539) (lf 132506990543024) (lf 15369420854)) (node (lf 100616656707719) (lf 99739700883462732043010058) (lf 1139544861982818492) (lf 136354877866086)) (node (lf 35737416622097) (lf 66526963769429) (lf 3359083) (lf 35737416622097))) (node (node (lf 1187857) (lf 136901614297257) (lf 136904835670185) (lf 1875998)) (node (lf 53328528793629) (lf 106115557171361) (lf 133605831098546) (lf 128655343566906)) (node (lf 15637749927) (lf 1504246261309063238) (lf 3195173) (lf 15637749927)) (node (lf 132503030849681) (lf 1558296054712582170) (lf 3473779) (lf 132503030849681)))) (node (node (node (lf 11208302727) (lf 133603213598867) (lf 1585320401054597152) (lf 10939924496)) (node (lf 1237015) (lf 103366643826858) (lf 68726792478765) (lf 16107462768)) (node (lf 88521156264080) (lf 1745101) (lf 66528306077785) (lf 15705071722)) (node (lf 8633913990596238000266) (lf 63228026183699) (lf 3178821) (lf 8633913990596238000266))) (node (node (lf 1812062219) (lf 16443154581) (lf 1908965) (lf 105563317338136)) (node (lf 7969822186296669536392) (lf 103916399665309) (lf 1974385) (lf 131953073193006)) (node (lf 1417385) (lf 14564335817) (lf 68727329366077) (lf 16912449626)) (node (lf 1433647) (lf 1777875) (lf 3375457) (lf 1433647))) (node (node (lf 95118293082253) (lf 66524816023605) (lf 62129454243913) (lf 286750)) (node (lf 121506840682645) (lf 483383) (lf 1666395641519816786) (lf 133053121708086)) (node (lf 127005338427527) (lf 7315497035) (lf 3350935) (lf 127005338427527)) (node (lf 62126769446953) (lf 66526963769369) (lf 3244397) (lf 62126769446953))) (node (node (lf 7674638247921714299016) (lf 136901614280857) (lf 9150666052578913616040) (lf 16241279006)) (node (lf 35736342749201) (lf 106115490054320) (lf 68727329415221) (lf 138550948364346)) (node (lf 12416524425) (lf 44535523123217) (lf 3326245) (lf 12416524425)) (node (lf 132504104607913) (lf 53332555816989) (lf 3408249) (lf 132504104607913))))) (node (node (node (node (lf 1335431) (lf 1466419) (lf 68725987057741) (lf 3187075)) (node (lf 12013707411) (lf 7084382990303170461848) (lf 1630361895557480490) (lf 12214255651)) (node (lf 53328528777241) (lf 811075) (lf 136905641320629) (lf 15369502784)) (node (lf 102816082665643) (lf 62127843418129) (lf 3162419) (lf 102816082665643))) (node (node (lf 11208417415) (lf 4094107701) (lf 106994141352965631956762658) (lf 13087408144)) (node (lf 12282175639) (lf 68723570860061) (lf 132507057873101) (lf 102266258800686)) (node (lf 352291) (lf 56630151028807) (lf 136905641238745) (lf 737358)) (node (lf 4094009357) (lf 6241820755) (lf 3162443) (lf 4094009357))) (node (node (lf 11476770955) (lf 101717107957927) (lf 1612345848116297798) (lf 128653061865496)) (node (lf 50031738724379) (lf 106115557138589) (lf 1657386792527724592) (lf 105565330604086)) (node (lf 1876149) (lf 1663051) (lf 139104664527069) (lf 16912449632)) (node (lf 792729753094504590) (lf 14564253847) (lf 3514795) (lf 792729753094504590))) (node (node (lf 43432789811215) (lf 106115288719541) (lf 136905372803303) (lf 12885426206)) (node (lf 8117414157133615939724) (lf 385055) (lf 134706483716275) (lf 13087752250)) (node (lf 1384489) (lf 15906480331) (lf 3490059) (lf 1384489)) (node (lf 97318524526737) (lf 14564270233) (lf 3457393) (lf 97318524526737)))) (node (node (node (lf 1597579) (lf 133602945179827) (lf 138553297895628) (lf 3416479)) (node (lf 12013756563) (lf 9150449853405433495704) (lf 1062978719843958954) (lf 12886237248)) (node (lf 35736342700049) (lf 1859779) (lf 139104933028053) (lf 133053792796736)) (node (lf 129204227498123) (lf 132505178546321) (lf 3350935) (lf 129204227498123))) (node (node (lf 40133852274697) (lf 12148170901) (lf 8929260084949279064226) (lf 131951059927056)) (node (lf 1253401) (lf 68723570810909) (lf 130307900154029) (lf 11677581358)) (node (lf 1400995) (lf 5436416071) (lf 136905574121688) (lf 786522)) (node (lf 15906218155) (lf 16443416787) (lf 3440975) (lf 15906218155))) (node (node (lf 13624270987) (lf 828762948696850582) (lf 127558852821190) (lf 100066027552796)) (node (lf 102814874558603) (lf 139101174472861) (lf 132507057660081) (lf 12214550582)) (node (lf 100617059377319) (lf 58829040082955) (lf 139104597409980) (lf 16242221170)) (node (lf 96218677297294) (lf 1630359) (lf 3408231) (lf 96218677297294))) (node (node (lf 79174434898054) (lf 106115288719513) (lf 136904835915945) (lf 737310)) (node (lf 1318945) (lf 35738221944865) (lf 134156727894194) (lf 12483076154)) (node (lf 11879653543) (lf 14832738445) (lf 3522845) (lf 11879653543)) (node (lf 132503030849705) (lf 1117012018828214424) (lf 3359091) (lf 132503030849705)))) (node (node (node (lf 1105927) (lf 102816619585683) (lf 1585320401323098192) (lf 3383707)) (node (lf 29139004497941) (lf 103916399648923) (lf 1941613) (lf 1335392)) (node (lf 106113677893785) (lf 1745091) (lf 9298262528114529304756) (lf 1597530)) (node (lf 129205167022219) (lf 1728595) (lf 3506497) (lf 129205167022219))) (node (node (lf 900812294115631238) (lf 16443187381) (lf 893029) (lf 95667712540696)) (node (lf 119309428072601) (lf 106115557187757) (lf 8855504637150434525356) (lf 15369355310)) (node (lf 1384611) (lf 14564270279) (lf 1121530463204868280) (lf 16107044954)) (node (lf 15906349229) (lf 16443482325) (lf 3473755) (lf 15906349229))) (node (node (lf 42333143965709) (lf 100617260679318) (lf 127008761233574) (lf 10469769244)) (node (lf 121506840682651) (lf 532535) (lf 132506722107568) (lf 126456051843126)) (node (lf 127005875314855) (lf 129206375243915) (lf 3162371) (lf 131957099724906)) (node (lf 62126769446959) (lf 53332287332377) (lf 3441003) (lf 62126769446959))) (node (node (lf 26939175854089) (lf 136901614297241) (lf 9150666052579048063176) (lf 15435874334)) (node (lf 18144022437905) (lf 106115557105825) (lf 2007157) (lf 131953878499386)) (node (lf 12416589993) (lf 1504246261309063182) (lf 3227941) (lf 12416589993)) (node (lf 106114751766673) (lf 1558295504352788506) (lf 3506547) (lf 106114751766673)))) (node (node (node (lf 13355786375) (lf 6863008549520194945170) (lf 12986944727638820388896) (lf 95667175669776)) (node (lf 100615582834835) (lf 103366643826842) (lf 68727060930637) (lf 16241680498)) (node (lf 105563922071704) (lf 1876173) (lf 1693419988130267224) (lf 16107724912)) (node (lf 1417261) (lf 16309199059) (lf 3293509) (lf 1417261))) (node (node (lf 2885902347) (lf 9002857885867424759956) (lf 1941733) (lf 13087473688)) (node (lf 7969822190145161576584) (lf 139100906021045) (lf 62129722695729) (lf 133052584837166)) (node (lf 1482921) (lf 15638077641) (lf 1711436585663037532) (lf 1876064)) (node (lf 3288719403) (lf 14564352199) (lf 3408225) (lf 3288719403))) (node (node (lf 918828891648401546) (lf 66524279119897) (lf 66527500755017) (lf 1335326)) (node (lf 121508719763613) (lf 483375) (lf 1666395641519816754) (lf 136351656640566)) (node (lf 127005875298439) (lf 6241787981) (lf 3482023) (lf 127005875298439)) (node (lf 62125695639569) (lf 66526426767385) (lf 3285391) (lf 62125695639569))) (node (node (lf 7674638256168252850316) (lf 106115288604825) (lf 1925227) (lf 16643981342)) (node (lf 53328528793617) (lf 106115490054304) (lf 68727597867093) (lf 13087801408)) (node (lf 15637881001) (lf 62128917192783) (lf 3211559) (lf 15637881001)) (node (lf 132504104607889) (lf 68725718605901) (lf 3424633) (lf 132504104607889))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6e0ec81e10d51 0x1d6c30f81d70c49 0x1d7619e83228eb7 0x15c22e6c6170b99) (w 0xf7432245718c2e 0x19223afc45b0c8b 0x19263ac874507ba 0x16623a2c04d00d9)) (q (w 0x19143a045638ac6 0x18042ff45998eaa 0x17fc30085e48c8b 0x1d5629084c90e83) (w 0xc8a3b0c42b089d 0xb5c35243e787ce 0x18042e0476385b2 0x1d9620e85ff8bfe))) (q (q (w 0x116c28f47678a46 0x15c62b885bc8ed3 0x4d42cf85bb0af5 0x157c2e8476b8622) (w 0x1db60b882528ba3 0x1dbe185830f0915 0x1d723b8c17508f9 0x185c2f0477386c6)) (q (w 0x1dde0c981ce8eeb 0x1de6051815904a9 0x1dee33081930cc9 0x1df61c581110839) (w 0x1b1e36382e50ccd 0x3f608080fd0c55 0x18ae16c82d50d4d 0x1dfe098821d0029)))) (q (q (q (w 0x14622c3c6070b0d 0x11942624781846e 0x13c24841d383a6 0x8ac10f47838396) (w 0x6ac0d7854e8f0b 0x1e260ad84508f0f 0x16fa3c5c2790291 0x106c3c6c60d0c1e)) (q (w 0x1e462b2860a8f1f 0x1e4e33382cf0d01 0xc0a3cac5c70b89 0x171c2d8479783fa) (w 0x3b42b8841a8b63 0x15c616e866481db 0x1e6606680cf0029 0x16f43cdc6170b65))) (q (q (w 0x1c5c34a80148f3b 0x1c5e3cd860a8d2b 0x1c9635187250029 0x1a3e37f868f0029) (w 0x1a5e34b87190029 0x1a36373868d0029 0xf9a38cc27f0f15 0x56c0e443e787c6)) (q (w 0x1a6634c80148f17 0x1e7e21f84410a99 0x1e8616a82e10ccd 0x1e8e36586890029) (w 0xb343d2c1e50601 0x1ea6307860c8f4f 0x5223d5c3e90a65 0x171420d47ad82ea))))) (q (q (q (q (w 0x7ac0a445618ac2 0x1b5434486a5056a 0x1c62344c1b10d8a 0xadc15d87530d46) (w 0x1ec60f281488f5f 0x1ece3a986a30d86 0x1ece3d981eb0d85 0xa723dac59d0621)) (q (w 0x153a3dbc12f0262 0x1c643dcc43f0882 0x1a8c0a447b78f6e 0x9fc3db86a38ea6) (w 0x15742be47b784f2 0x12c0e7455d826a 0x23c12380150afb 0x1eee0c382a1053a))) (q (q (w 0x14ca3dec2d70cc5 0x7ac3d847bf8a06 0xbf40d4829c8f63 0x141c3d647c1856e) (w 0x4b429985350882 0xa7c028829c8f5b 0x1f160c984908f87 0x107a3e3c1f305f9)) (q (w 0x140c277441f8f1a 0x1f2e215848c8f93 0x16f43e6c6170b55 0x16d23e8c3790f9f) (w 0x7e418045b58c1e 0x4b409882508fa7 0x1f5e11682508fab 0x1f6633082e10d4d)))) (q (q (q (w 0x1f6417382df0cc9 0x56c3eb87b08fb7 0x56c22a47b18faa 0x1f5e0ad81ce8fab) (w 0x1f7633382d90cc1 0x1f7416d82e70d51 0xc2418784568fbb 0x1f8622d844a8fbf)) (q (w 0x15f60c8857d0541 0x1f8e34286ad0029 0x1a4e38a86930029 0x1c5633e84230cf1) (w 0x13b23f2c22f0135 0x58a3f3c43b0882 0xcfc23d4163825a 0x7323f4c4d509a6))) (q (q (w 0x1fb60a787eb83d6 0xad43f7c20b0539 0x10f422085308fe3 0x27c10b82528fe7) (w 0xcf41a084d68feb 0x157e2af85e6867b 0x124421847f78992 0x1cba3fcc00f00a6)) (q (w 0x195e32b87470802 0x1d1e0d581b70921 0xa2a3fdc6170ba9 0xa32145c28f027e) (w 0x17ca147c13d0286 0x1dd42ea45f38c02 0x1ff630b85ee8c03 0x1ffe26186010905)))))) (q (q (q (q (q (w 0x1782100c1770401 0x1e442f748018ffa 0x131c30084848bdf 0x1e4621f84b88c03) (w 0x200e1158233053d 0x155a402c7a90bf9 0xf7429148078c0e 0x202e27c867e9013)) (q (w 0x203626f87fd0bf5 0x17c62f8860f0b9d 0x2405c80b0d01 0x120a2abc5590aae) (w 0x178a2acc5650baa 0x7cc26b45d58f52 0x202612d8808901f 0x10be099843b085d))) (q (q (w 0x204602880530929 0x204e026804f0929 0x19ea2d5c7750b55 0x17a42ec477583e6) (w 0x6ac0d881ca902b 0x20660b781ca902f 0xbf240dc4f70a9d 0xedc2a9481d84da)) (q (w 0x167430385a6903f 0x15421aac31106aa 0x12642a245a78576 0x208e2a987129043) (w 0x58a412c499098d 0x5ec23d48278eda 0xc8a414c4d109aa 0xa421a1c3b50686)))) (q (q (q (w 0xeb4191482b827a 0x14d411b8516905b 0x108c385482f8a5e 0x14cc0bf84789063) (w 0x6540e748338a5e 0x20de4138256906b 0x18d631f86350029 0x18fe18182330601)) (q (w 0x15962b2860b0a89 0xc4400088070b39 0x152c11d8518900f 0x4de09b80149073) (w 0xc0417f81770519 0x20f610c82569077 0xa8241fc2190545 0x10ec2164841856e))) (q (q (w 0x104c18e8414885b 0x10561c5841c8827 0x522421c5c70bd5 0x95c119818d02e2) (w 0x86414f82a304a6 0x211e1db84ec908b 0x2126297817f0a65 0x52425c5510d85)) (q (w 0x13d2426c0a90156 0x834129484f8432 0xd241a9880690a3 0xd4e21584ec8693) (w 0x153411981b70291 0x12e2403c5331092 0x15942d944b986da 0x134a429c3f10acb))))) (q (q (q (q (w 0x1264240485583fa 0x7c19d803890af 0x216608b82fe803f 0x216e1a880c507e9) (w 0x135c26881b30971 0x217e2f485b690bb 0x176624383f10bb2 0x8ec14e486186a2)) (q (w 0x1d9429248638462 0x219622d876587ba 0x20403f801b0071 0x1fe1fd83f48037) (w 0x106240cc819039d 0x1712433c3f30f3a 0x77426248439086 0x21ae10c84ee90d3))) (q (q (w 0x117622e83890985 0x1462434c46510d1 0x12a423e486d895a 0x1434282814910df) (w 0x524299886e90e3 0x13bc1d5820f048e 0x5d4191887109da 0x179c42f83f690df)) (q (w 0xdfc35384c30192 0xf2c33086b3108a 0x1ac435b8685072e 0x8c4436814887ef) (w 0x1af41fb84ed09ea 0x21bc18d846908da 0x115c22c817502c2 0x1ab435b8685089e)))) (q (q (q (w 0x1f721fbc4970856 0x193415088458572 0x1fc06480c50d4e 0x14fc30586170b66) (w 0x13dc28486c307f6 0x198427686b30646 0x1ac41fb83c90652 0xd5c02984970d5e)) (q (w 0x1adc24a848d068e 0x1982064c42b0d5a 0x217e35283f785ca 0x20cc11584a90291) (w 0x13c41f085331092 0xdfc261486d8a0a 0x21c607d866090df 0xd4e282835310d9))) (q (q (w 0x1f6c41fc197107d 0x29c1f183d090db 0x21b442f43e38c6e 0x55c235845090db) (w 0x143428481490976 0x10ac06484ed031e 0x32618e86b70d0a 0x1062439c2190fb5)) (q (w 0x171c31b85c507ba 0x1b0c2a180a70c26 0xed428482a507a2 0x13c414e83fd09ee) (w 0x1f6c3cc82190c9a 0x1acc35886ad0d0a 0x1e6443883e28f33 0x1b04196886d00a2))))))) (q (q (q (q (q (q (w 0x1adc34286b306a6 0x32642f80c90d5a 0x12543bf81af0331 0xcb41e8435389ea) (w 0x86c27883b5109a 0xd4c21583f70d4a 0x1a1435680c9002a 0xc7435680c906b2)) (q (w 0x1b0c162864c8193 0xfec42583fb07fa 0xa8c42280d086a7 0x213c10c8489053a) (w 0x9521f1c0050006 0x1e660aa83f784e6 0x21621a9c3f906a5 0xf8c3ed48458572))) (q (q (w 0xb9435240c98192 0x32633080c907c7 0xd622d0c5a10621 0x65c3bf484b8d5a) (w 0x87c005819890db 0x1c6638c830290e3 0x105a3a0c7410985 0xc0a43ac4c31086)) (q (w 0x7f417e487784b2 0xa6014825490f3 0x131a43dc2750a69 0x21cc42f487d86fe) (w 0xa04040875a90e7 0x141c29a814902fa 0x116422d81d10d82 0x130c26380ef07a6)))) (q (q (q (w 0x1abc1bf841b082e 0x183430785bf0bc6 0x21cc27884f70a7e 0xdac24b868507f6) (w 0x1ae435e8371095e 0xc8c25586c3094e 0x5f635b86ad0192 0x94c2f1c02702c5)) (q (w 0x4fc2f1475b84a2 0x1aca2f1c25104a6 0x21d20bec6b102fa 0x21b4438487f86fe) (w 0x113c228802b02ae 0x8c40a4851908de 0x10ac27684f5092a 0xd9c25584af02fa))) (q (q (w 0x1adc34280c90646 0x1e7420d40c98d5a 0x21c61cf832282fb 0x181c2ce4881894e) (w 0xfca2cec3110b92 0x16cc075c41b01d6 0x182c30786170b7e 0x170c07545b38c1a)) (q (w 0x130c2f385e90b6e 0x13dc41986c108b6 0x1b0c1fd85b30a7e 0x1ac4191837f0956) (w 0xe7c1de86610d5e 0xe5c24b86ad0d6e 0x3ae35e86b90192 0x16ce3ee82bb0fb5))))) (q (q (q (q (w 0x1aca2e4c45b088d 0x7fc38c40eb81d6 0x3ec354861f0c6e 0x1a14077810101fe) (w 0x220407545e78d6e 0x3ae06486b70d5a 0x11bc22881710a69 0xc8c25781488c1b)) (q (w 0x14cc307c3af0a0e 0x21fa30bc42b0c1a 0xf2422786af08b2 0x11bc0ab84508e33) (w 0x141c10784ee90ff 0xeb440385509107 0x12ac28183230756 0x52425788708757))) (q (q (w 0x183a403c4ef0456 0xf4c075842b0c1a 0x1a1435b86ad0192 0x10ac24b87188c1f) (w 0x1b0c1fd86bd01d6 0x1adc35680c90756 0x201c30b43ab8d0a 0xeac1e9860f0c1a)) (q (w 0x1ab406480eb0856 0x1ac435986850d6e 0x130c2ea853e8757 0x113c3b884568c1f) (w 0x185c1e480c88c2f 0x1adc075842b0756 0xeae233852e81d7 0x1ab435b888101d5)))) (q (q (q (w 0x9c412a40c98192 0x1c66281854c81d7 0x1eb23b8c3470921 0x94c12887c1078a) (w 0x1f6c3ee821904e2 0x201e33082e50d4a 0x13c2438c17508f1 0x94a440c507041e)) (q (w 0x65c278884d0f02 0xc42426c7db0432 0x111c2dd83270b3e 0x13b409a84210af6) (w 0x13dc27f850102d2 0x17ac3b485250992 0x17142e386050ba6 0x116c43a84170942))) (q (q (w 0x8c428c431186fe 0x94a2bdc4ed09ea 0x8642cfc0a704de 0x1f6c3ee82e50d4a) (w 0xfec18883dd0c6e 0x1b0435a86830d56 0x17fc28f45bb8cc2 0xfe427b8417110b)) (q (w 0x18da443c5530a9e 0xf7410c859f8b3e 0x1f7417288870d4a 0x16ec36185b30fb6) (w 0x198435786b106fe 0x1b0422d835b0d66 0x32440386b90d7a 0x16ee35b86ad0646)))))) (q (q (q (q (q (w 0x221e1bb87cf0835 0xe0407f888980ce 0x14e442683e29117 0x198435686b70d0a) (w 0x1b0c2d9855287c7 0xd8c1b4849107c6 0xc8c06488071052 0xf8e2dd86b70d5a)) (q (w 0x187a2ddc7d10839 0x40407f86a903fe 0x16e62e385b88fa3 0x1d8a426c49f10e9) (w 0xd623b1c62b0432 0x2236246848b00aa 0x116c188837f1099 0x1f4409e87e88623))) (q (q (w 0x13c22f3c6b70bce 0x167c35247d190e6 0xc443ee82e507ba 0x1ad434186ab0d7a) (w 0xc461fd86b90cc2 0x150c13682a505f9 0x7fc35286130fd2 0x17143ee82e50b8e)) (q (w 0x179c1bd83910836 0x1b0c1fd83111052 0x1f4427b850909ce 0x198435786b1111a) (w 0xc7440386c10d66 0x32435686b707c6 0xc4615c829e83ff 0x6621f1c17f05f9)))) (q (q (q (w 0x212a2cfc2950356 0x122c3e5831d00aa 0x17160ff80c90856 0x6a417e87630d51) (w 0x1a1423785290292 0x5822f3c2310d6e 0xf0c00a860d0436 0x179c22784510056)) (q (w 0x167c27685530af6 0x1a143e584f500aa 0x1ab42e2832306ca 0x324215848b0d6e) (w 0x9b412941ff83fe 0x94c01382508b3f 0xa8c02983588b8b 0x9c429945e78922))) (q (q (w 0x10be187842e8d0b 0x10b2043c0870fc9 0x4c4111442d8266 0x58609681608447) (w 0x145a28ac4410a29 0x4cc21845178882 0x88609882208863 0x6621d1c30d0745)) (q (w 0x4bc0ce4199825e 0x66e097819a833b 0x5921acc30b06b1 0xc241964165825a) (w 0x144e2208512865b 0x1e0210fc131043d 0x110428c46ad8882 0x12de21f84b68a33))))) (q (q (q (q (w 0x11da3b1c30b0ee5 0x10f423c4477887a 0x11f621e847c88f3 0x11ea25dc43f0975) (w 0x4c43c2447b887a 0xd0e22083428ee7 0x8223c0c3b71071 0x4940a641298252)) (q (w 0x53621b84a2824b 0x109a093c1270309 0x4ac21241858256 0x109609584288413) (w 0x1eda213c0a30f31 0xbcc3d844298f5e 0x1e1609987f88947 0x1eea182c3050691))) (q (q (w 0x156c00043498272 0x10e2b380428003 0x4d22adc5730269 0x15dc09a45678aea) (w 0x4d62bc81348ae7 0xcca174c58d05d1 0x168c19945758b4a 0xd862d483608667)) (q (w 0xd822bac5e90ae9 0x171c02143618bd2 0x15ae2cd856a8087 0x16022b7c59b0add) (w 0x18242b345778c0e 0x62fc80008acf 0x4d22b9c5f90ae5 0x163c2b441358bbe)))) (q (q (q (w 0x15e62c785828ad3 0x52096c12d0029 0x4cc00a413b8276 0x4be09780148267) (w 0x52098c1310029 0x197c00a41398272 0x160e34f80148b03 0x522c6c69d0029)) (q (w 0x1a6c00a458f8d42 0x5630e80148b37 0x522003c0070291 0x440a4400d801a) (w 0x52634881488023 0x8220c2c3070309 0xc1c2124209860e 0x6162198184860f))) (q (q (w 0xc1a104c4330411 0x1c6c34c43078866 0x10b6187842c884b 0x1e02218c43b0861) (w 0xc3c09944338882 0x52638d81488267 0x160a2c0c66b0b01 0x1c7c2c645838e42)) (q (w 0x163e391858e8b1b 0x522cdc71d0b35 0x1443c240158c4e 0x16962da85ac8b47) (w 0x1aa42d4c2710d49 0x1c09845ad85ba 0xdb426a45b5801a 0xcc6198876a8b8f)))))))) (q (q (q (q (q (q (q (w 0x3422efc0510335 0x66a2f4c29f00a2 0x17e6151829f0356 0x20a2303c3c104a5) (w 0xeb442346098962 0x13bc1d784f48c3b 0x189e38b83f4875f 0xa9c20080c70a8a)) (q (w 0xeae28283aa8cbf 0x216a348c2cb0601 0x1ab412946998802 0x17542a0469b89e2) (w 0x1f8a34fc4c70d3b 0x1a860068011000e 0x20f412981570521 0x1c5e233885c8d53))) (q (q (w 0x1f8a38ec2bb0aa5 0x1f8a390c0a90156 0x17cc2d747238656 0x1e0613786368b5f) (w 0xdda182c39d0609 0x173a2d7c4df0b5e 0x125c29f45cf8f52 0x12641a888528f0b)) (q (w 0x16a617285a88f33 0x1adc13d82810d41 0x1a9c31585ac8f5f 0x18ae0d784ba8b5b) (w 0x96417e47b1892a 0x8c09647b783a2 0x1f4604487e28f77 0x1daa3f2c4f90d85)))) (q (q (q (w 0x80a3fcc4a1093e 0x201e18182ff0362 0xc0224ec49d0ed5 0x130a41cc1f9056e) (w 0x13dc29948478932 0x213613885349097 0x214e062840107e5 0x1a9415c826f10b1)) (q (w 0x223e17287dd0fb6 0x185a350c6b70d41 0x1f2c21581970e46 0x7fc1d080c90d6e) (w 0x102c20683228e47 0xfde0ab83f68817 0x119426481690a41 0x224624c853e8f97))) (q (q (w 0x113a0a6c5dd0299 0xcfc26945dd8652 0x10ac245489389aa 0x225e1cf84ec912b) (w 0x142c27748998a12 0x22760b786a09137 0x150c44fc78d0831 0x224627c88909143)) (q (w 0x12ea451c0870179 0x125406481af0632 0x1142452c42b112a 0xa8219cc4570672) (w 0x1ab42f148a78576 0xd9444645e38a32 0xa82446c42b112a 0x22ae0cb88a9819e))))) (q (q (q (q (w 0x1254245818d0975 0xadc0c682a0915b 0x22c610c8250915f 0x2fc06080850135) (w 0x22ce204841a8137 0x122c24a836d0c55 0x22d627b85308c57 0xbf245bc5ab098d)) (q (w 0x1e342a248b984e2 0xa9c45ec41b1177 0xac0b048bf8812 0x1072460c451089e) (w 0xf8419148c387a6 0x11b42ee48c587ca 0xecc1b4875c8bbb 0x231e28b85328ebb))) (q (q (w 0x14d2464c4ab0645 0x102445e42838506 0x14441358530917b 0x12b416185529197) (w 0x144415f8550919b 0x186030807c919f 0xa74150808f0441 0x156c2bb81268443)) (q (w 0x234e22c844e91a3 0x2a446ac21704ad 0x2366135853291af 0x21ea46dc23b0a2d) (w 0x4fc28b48dd88de 0xdec2b048df88f2 0xe6418248e18c26 0x55c10586a0860b)))) (q (q (q (w 0x634390825504a6 0xf1c12a48e3832e 0xfd2229c15708a6 0x113a3cec4190f3a) (w 0xefc0ff48e58786 0x23621dfc761066e 0x63414e48e78a0e 0x183446048e98432)) (q (w 0x23b61de84ec91d7 0xa7a477c8430835 0xef40ff48f18432 0x211e1bf884683ff) (w 0x23ce283821309e1 0x153a183c59d060d 0xadc17e459d8966 0x23de10c875a91eb))) (q (q (w 0x161247cc1af0331 0x119c0b148fb8ace 0x42c20d48fd88e6 0x8ec14f48ff8716) (w 0x240e42184c69203 0x47418149058836 0x242627c8542920f 0x10422ffc5ff0831)) (q (w 0x7742ae490b8636 0x9c417f41db83b6 0xe7c28284ec83bb 0x864413883c921b) (w 0x243e0fe86a0904f 0xa8a488c4f709e1 0x86434d4913843a 0x20b61b2882c8d37)))))) (q (q (q (q (q (w 0x245626188430839 0x118c442c8850839 0xc7425b49178712 0x246e42184c89233) (w 0xa7a48ec38b082a 0x1444299491f8efe 0x248e25888c49243 0x176a492c75d0a5d)) (q (w 0x7e448745b18b62 0x249e0d9854e921f 0x78a494c1d105f9 0x16141bc857500ee) (w 0x13f43fc8567064e 0x1a0c35586b509f6 0x157c26184c9034a 0x69615c87da80ef))) (q (q (w 0x13ee20488bb0831 0x1a8427ec2b50fb5 0xbfc0bd81b10aeb 0xad4350492b8606) (w 0x1dc35c492d91ea 0x1f6c496816708de 0x150c2de87cd05d6 0x1ea40d2864d0812)) (q (w 0x74417e82a50b7e 0x10742e1855f0992 0x11641bf892b01de 0x1dc0ff86be80ef) (w 0x157c42386bb0682 0xdfc077841d0b86 0x14b449584590d5e 0x21cc35f407787a6)))) (q (q (q (w 0x1aec39186be83ff 0x15142a1849909f2 0x102420c85bf0f52 0xa940d2864d05a2) (w 0x5fc18182fd01de 0x11f409f813d02f6 0x1b0c35e86c108ee 0x1dc1a083d30d66)) (q (w 0x1de35986c30d7a 0x14c423bc3b50a2d 0x1f6c43987c08e47 0xb9412886a49257) (w 0x1052497c66110e6 0x14c2481c38b1206 0x102445049318476 0x3bc0d2864d1267))) (q (q (w 0x21cc1284935854a 0x228249bc2dd0d4a 0x1a9a450c4090216 0x228432682b9126e) (w 0x1a840b781fb0c3e 0x227249bc3030362 0x94a44ec92f1256 0x198417286a5078a)) (q (w 0x5bc49749398462 0x227417e493b8d42 0x14c41da89390a2e 0x24d449b8516913b) (w 0x1b0c44e82a51262 0x14c41da84f707a6 0x24c6138885e913b 0x227603b86b3113a))))) (q (q (q (q (w 0x119427f82b10ed5 0x14fc2a283850712 0x157c3d484c7098a 0x89420c85c30b7e) (w 0x7dc32686a10812 0x240c30f81fb0232 0x74434186ab0d6a 0xacc2a1438581de)) (q (w 0x4d43fc858b0806 0x191429187cb04be 0x16fc2e0855f0f52 0xe2c20a82e10b86) (w 0x45c30f86370cc2 0x1aac35a80d30232 0x245c25082eb0d06 0x4a212fc0ef09f2))) (q (q (w 0x137426f839b0486 0x156c2e585870412 0x1194094c7f90aba 0x1da429182af054e) (w 0x1ea432285430a3e 0x16f42df85c10ffa 0x97c32684090832 0x1aac35a84f9122e)) (q (w 0x128424c80ef0d06 0x24bc0b782028413 0x18da12fc1191256 0x1fe430f82650236) (w 0x140427f83890716 0x116c3b485250992 0x157c32283bf0d72 0x102420c85c30b82)))) (q (q (q (w 0x82435f825f0c9a 0x3bc1c284990d76 0x1ad417e82ff03a2 0xf4c35e86830d56) (w 0x187c0fd857484bf 0x69427c864d1142 0xe6e0d882a50d7e 0xe6c0d884fd1275)) (q (w 0xe6e35983d30d82 0x1122201c37f0d5d 0x24bc277814b0842 0x1ae422d84fd90e6) (w 0x151424c86bb077e 0x16f42df85cd0f52 0x13e420486bf0832 0x69449a864d09ee))) (q (q (w 0xa941cd830301de 0xf4c35986bd04be 0x7dc30f425f8d82 0x18dc133877d0d42) (w 0x5dc172888f0d4a 0x9b4352439b8cc2 0xb2c35386a105ba 0x120a1dfc2330572)) (q (w 0xd3c09345758306 0x100c263434f8906 0x118c28084ff0ff2 0x1914292852308ca) (w 0x1ad42e185c10abe 0xe6c2c3c6830d56 0x74435e825907a6 0x100c20b439b8602))))))) (q (q (q (q (q (q (w 0x193420485870d4f 0xf4c18081d10736 0x14921cdc6bd04b2 0x19142c38545097e) (w 0x1dae2df85c10f52 0xefc32684090d4e 0x15121dfc259054a 0x162c2d082b3080e)) (q (w 0x67c09a855d0ff2 0x1194231850109fe 0x9b429285230d42 0x1a943d4864504ce) (w 0xb8417285bf0b82 0x46430f8661082a 0x1a0c35586b501a6 0x4d6077825905d6))) (q (q (w 0x16140f180750239 0x161c2a281a30ace 0x118c28084ff0ff2 0x1914292852308ca) (w 0x1a9c2df85c10f52 0x2dc09a864d0812 0x97c12c83bf0736 0x1ad403b889d0d82)) (q (w 0x1b0c35e86830d56 0x1de1e986b305d6 0x2de28084ff0ff1 0xa9c23284630251) (w 0x147c3b482b1055e 0x150c448853f0a46 0x1ea42de87fd09f2 0x4a62e086450b7e)))) (q (q (q (w 0x82627c82090a7d 0x97e23282650a49 0xd1c452834f0d75 0x15e0f1805706c2) (w 0xb9407d87810d49 0x13e449786be84cb 0x5ec0b785370d82 0x6c43ed82b50d42)) (q (w 0xd3e27b82ff0606 0xd861c484630991 0x16fc3d4834f0a85 0xd3e35382ff054a) (w 0x1b021c4c3fb0d61 0x150c28e84f70a66 0x16fc2af87a90992 0x187c1c5841b0b86))) (q (q (w 0x1a8432681fb01ea 0x19843ed82b50572 0xa9418181b103a2 0x1af417f8389069e) (w 0xe6e20184c8869f 0x170c2af853508b2 0xefe0e880ef0832 0x94c01381970fa1)) (q (w 0x24bc35d829d053e 0xe1435f849910e6 0x1a941df86c10412 0x1ea433087db05ca) (w 0xbf407784190b7e 0x1acc03b834f0d7a 0x13f435c43858d86 0x2dc497846302ae))))) (q (q (q (q (w 0xb9449686a502ce 0x1aac35a86610fb6 0x82435f84f70d06 0x151427b85330d82) (w 0xe1415282f7126a 0x16f42df85cd0f52 0xd3c07786bd0832 0x82636186b300ee)) (q (w 0xe162e1855f0735 0xe141cdc4030835 0x744077853508b2 0x1fe41578542870b) (w 0x132426384650a3a 0x170c2df855f0f52 0x193430f838b0836 0xf7431b88590236))) (q (q (w 0xe1436083d507b2 0x1aac35a82fd03a2 0x150a1c2c0ef0d06 0x1e541cd43bf9096) (w 0xa9407783bf0c26 0x2dc2a2439b870a 0x59c2df87a90a86 0x1f6c1c5892d0836)) (q (w 0xf7431b811b0c3e 0xbdc1cd86c107b2 0x1ad41048385054a 0x3bc35e86830d56) (w 0x1b0c3598077069e 0x1de35986c30712 0x148c30f80b71205 0x19140fb825f06c2)))) (q (q (q (w 0x170435086370abe 0x1064133826f0b86 0x1ad417282650d4a 0x74412c86830d56) (w 0x24c4360866102ee 0xadc3d742098602 0x994330434f8b5a 0xd3c360876b0832)) (q (w 0xe2412c8209054a 0x9bc42f42098d7a 0x1b041ee863704cb 0x15a104c2091262) (w 0x16842c28577030a 0x159c2ad86b90b96 0x118c26084ff0aba 0x1afc0b584bf08b6))) (q (q (w 0x4a415785250a46 0x1fec32281a3054e 0x170c2e085870c9a 0x10643b581350b7a) (w 0x1af434186ab0d6a 0x3bc12c82eb0d86 0x1dc10489310d82 0x1b0202bc6c30d66)) (q (w 0x4d41a7c6610b52 0x1af402b84090c9a 0x1b0c35980770412 0x15c1ee834e80af) (w 0x1acc03b82650c6e 0x1de215861680af 0x4d6013808d0259 0x1b7a104c1910541)))))) (q (q (q (q (q (w 0x11943fc434f87ba 0xd44367438588c6 0x4400687a28713 0x234a1cdc0070daa) (w 0x1ac0e643bf8842 0xf66116855087ab 0x1b82201c15308a1 0x101e1fc84010aa2)) (q (w 0x1254246836706b1 0x12fe3e7837688cb 0xc0a1cdc6d50735 0x1a42260c1fb04fe) (w 0x87414f44fd83ee 0x161616382fe8a6f 0x1ec22c3c17502c9 0x13ba2c5c8950856))) (q (q (w 0x14fa2d4c2130a0e 0x54c0e445ad8a3a 0xadc15a839a8d07 0xa84047829c8d23) (w 0x30c03f86ce811f 0x1b3a353c79b068e 0x16f4355c41b07f6 0x8c0e446a78d4e)) (q (w 0x7440ec86a50396 0x18c1bb86cc8d4b 0x1b561b688288d6b 0x1dae36d83830c41) (w 0x20823c0c10b0c95 0x20ca20fc38b083e 0x131a3d7c82f11be 0x8409847b1892e)))) (q (q (q (w 0x7a43f447cb8116 0x17c426f47cf827a 0x8060d882008be3 0x4c21b1c3630721) (w 0x56c12a47d18116 0x4bc09681ce9053 0x115c0ba8160905f 0x1fdc2fa4161889e)) (q (w 0x125447c848a8fef 0x21ce19483229097 0x15442a7836d0821 0x13dc34e84c4911f) (w 0x1a7629a853308b2 0x156a44ec7f30ea1 0x7e447a455b8aee 0x8c01284568aef))) (q (q (w 0x20164028540914b 0x1252469c50310d5 0x13221b3c48d06ce 0xdfc48a48df8706) (w 0xb9c171866291f3 0x12fe25f841c922b 0x12a4246491786fe 0x243648683229257)) (q (w 0x6dc150805306b1 0x6341b38495091a 0x14cc11585b50ee6 0x23b4297843d1092) (w 0x13bc276830d0126 0x23b61bf83768ee7 0x5f61fe817d07e9 0x160a0ffc2e703fd))))) (q (q (q (q (w 0x160e3a7800d000e 0x24b60f581e5000d 0x24be0f581e50b69 0x1a32498c2e50da1) (w 0x24d6378800d000e 0xdda2b8c5710cc5 0x7222d2c3f50b4a 0x34003812f025a)) (q (w 0x19d400649378292 0x24ee33a80069273 0x24e649d89390b01 0x4249dc39b05ca) (w 0xe6c172893b0cea 0x8c025806e9277 0x61c15081cb0392 0x72402587ba927b))) (q (q (w 0x46c49e47bb8396 0x9bc49d82b70602 0x99249ec27f04f2 0x99649e826f122a) (w 0x1b1617282e10d89 0x15c249ec0111269 0x9bc132893f8d8a 0x25061a8817c84cb)) (q (w 0x24b400680110b01 0x7941cd82e50cea 0x99413f827904de 0x217e48a885e84cb) (w 0x1eea132c26f04ca 0x4449b4943811e 0x250e4a182a0926f 0x19d449b8945830e)))) (q (q (q (w 0xb6c3de49478cd6 0xe8a363c6c70f7b 0xe0c3aa4949875a 0x229433b866d08b6) (w 0x252e2d583768eab 0x25361c18351104a 0x24e633a80111271 0x17dc08a83fb0ac1)) (q (w 0x108426f86710cde 0x19b41c184f90eaa 0x153c1db85148ac3 0x1a044a7c5530eab) (w 0x73c33e856112a3 0xa740ac82070432 0x19fc33582590692 0x79c0f4861b0cf6))) (q (q (w 0x7440d481b10366 0xc1a2b0c9390cca 0x202c27f83870932 0x148426484c5065e) (w 0x19142af844b0892 0x16442c985950b9a 0xb04325810905e2 0x19a429c8947054a)) (q (w 0x19dc22d814b0ce6 0x24e40c381c902b6 0xd22183c1e10cfe 0x189c41043878586) (w 0xc7434d459186a2 0x19e424685e7085e 0x24433784010b22 0x6dc32582a30186))))))))) (q (q (q (q (q (q (q (q (w 0x16044a382a50582 0xc1c30d80690cda 0x56c0ac81cb0cd6 0x1a0449c81870392) (w 0x1fa40db8946860f 0x5641c383070cf6 0x7240ad824b048e 0x19d433582590ac2)) (q (w 0xc1e3328939030e 0x202c2b0c80d0a41 0x81c10c867d0e2a 0x201429045938cfe) (w 0x202c277867c8b2b 0xa942ca85e789ee 0x1a0424c8593053a 0x164e33f845b0cf2))) (q (q (w 0x1f743d083070ccd 0x1b1c139827704d2 0x44347430784ca 0x61c0c880070d37) (w 0x123441848058e0e 0x1eec21781b309be 0x116c29085fb0ffa 0x16d410382a10886)) (q (w 0x1c3c37f8707011e 0x2036402829d0432 0xe0c26f84590fed 0x1894380842108aa) (w 0x7440f388a5004a 0x1eec0e783870fef 0x1c4412c880d0e12 0x91c10382a104ee)))) (q (q (q (w 0x1bfc383808f0b6a 0x201414e82190e1e 0x1b8c3ee826904e6 0xc1c16d86c70f42) (w 0x249c0e4438784ca 0x91c2da838709ee 0x1bfc383829d011e 0x1b1c1348273100a)) (q (w 0xc1c16d86e30fba 0x1a6a1c3c2650f42 0x1a6e3838007001a 0x1c34418c1e90f75) (w 0xb0c1c3808f0542 0x1e8437188050dfe 0xc1c16d869b0fba 0x994363826904e6))) (q (q (w 0x73c3fb8348870f 0x1c3440687090f76 0x91c38784f91062 0xa7415082070432) (w 0x9dc38886ff04b2 0x1f743d086e3100a 0x1b1c13482730d36 0xb6c13283870e26)) (q (w 0x1b8c402808f060e 0x9a413987dd0f42 0xc1c16d82650d8e 0x126422d85948fef) (w 0x20343e7870c901b 0x1c24388870709f2 0xebc356492785b6 0x249c38786ad89de))))) (q (q (q (q (w 0x1c4c12c847f085a 0x189c2a1447f85b6 0x13c4313c40109ee 0xd1c21780910e06) (w 0x1c2c3e2848d0f76 0x91c15180c308fe 0xb6c38986ff02b6 0xb040db86530392)) (q (w 0xe1c3fb82a50362 0xb6c37188050d36 0x9a413b8273060e 0x9943d087dd0d8e) (w 0x135c1b5879084cb 0xfec2c8427789a6 0xd441c0817c860f 0x17fc29140c7818e))) (q (q (w 0x8ac1238288870f 0xd44443428982e2 0xd1c2d7447f8702 0x16be24684910842) (w 0x13c23fbc2330539 0x5c40e448878122 0x1d54466492782ee 0x11223aac2c3095a)) (q (w 0x207c28a48cd8b9a 0x254e1fe847e903f 0x12324aac4b30f9d 0x205c1504957895a) (w 0x8ac3fb4959830e 0x5dc0b881c68fef 0x207e40f851292b7 0x25761c0838b0e55)))) (q (q (q (w 0x196e1fd83fd0cb5 0x240a477c8ef0991 0x41c31b495f83b2 0xf7432049618c9a) (w 0xe042dd46418e76 0x25961c5886492c7 0x15642de49678222 0x24d416e839a8ab3)) (q (w 0xe6c16e86f0926b 0x172c0c242dd8022 0xd441ba49698aba 0x25ae1bf817c86eb) (w 0x1a4b6c15904ad 0x10724b7c27b0502 0xb8c36749718702 0x1954204873c92e7))) (q (q (w 0x140c2a746558cb6 0x25d621186d68cb7 0x117c1bc87cd0665 0xbfa017c37d005e) (w 0xdb425b4333856a 0x15442a7819306fb 0x25de11b845f8fee 0x1a2617f86890605)) (q (w 0x1b1a4bcc63904ca 0x24e24bdc2650606 0x7ac0f283338666 0x217c319826512f6) (w 0xb944bc497b8d8e 0x6f414986c712f6 0x42c4a9497990be 0x1e8c172858092a7)))))) (q (q (q (q (q (w 0x3941b7805e8f47 0x64c23240e581c6 0x25ee0c9849486df 0x18061a883830c01) (w 0xb5e36782d70e05 0x195a4bec4970f89 0x24c433846558caa 0x1b6c172867a8caf)) (q (w 0x41c40583869263 0x19fc325867d07ba 0x260618086c692ff 0xb941cb88530d9d) (w 0x1b7427b877f09e2 0x1e6c3d489090a86 0xf7420c85bd0b7e 0xa940058013000a))) (q (q (w 0x1b84204897901e2 0xae4172864f0576 0xc0a4c1c6c71302 0x260c36849858502) (w 0x24ec4c282e50dbe 0x1b1c4c082b7056a 0x203422886769307 0x19e421882771262)) (q (w 0x19f440589270326 0x198c33f825b0d02 0x120a4c3c17f02e2 0x182c3fd84510842) (w 0x126440685410cee 0x13dc1d084f0901b 0x19e413b8931101a 0x1a0449381830326)))) (q (q (q (w 0x5c4331867f04b6 0x260c4c3877f02fe 0xaec15a893b130a 0x260415286c7056e) (w 0x2c002885f12f2 0x203636383030026 0x39229bc8870a6d 0x19e2072c00b019a)) (q (w 0x14fc1a3888792fa 0x19bc20083f51122 0x1ea42fd879b0186 0x19c24bec8030bfa) (w 0x394325897d1012 0x19fc29b867d1016 0x7c413d8237046a 0x1a0410882b503ca))) (q (q (w 0x7cc498897905fe 0x7940f5893b056a 0x217c363880d0cc6 0x153c1be855081cb) (w 0xbfc0c982370423 0x1b3211ac2b5011e 0x1b6436784990c02 0x1b8404781830326)) (q (w 0xad449881d105ca 0x8d407282e50c42 0x7940f981eb1276 0x217c363880d03e2) (w 0x6f4149868881cb 0x8d617286c710be 0x126436883dd1205 0x25e43fb81930db2))))) (q (q (q (q (w 0x18840e8827b0dbe 0x1b1c0f9893103e2 0x117c370437d90be 0x7cc31080f706fa) (w 0xb944bc885f03e2 0xad411a82370286 0x1b1c15a83010d8e 0xe1426986da81ef)) (q (w 0x19142a28525092e 0x14042df85c10f52 0x10241c3841909fe 0x1b4c34386c907ba) (w 0x7240c98276846b 0x1b7c11a86d086fb 0x193c4c2817f01e2 0xc0415282b90d22))) (q (q (w 0xb94363897904b2 0x217c0de82930d12 0xc0211ac2e50d8e 0x1b1c11a86e10576) (w 0x7ac49d423585ca 0x217c07b823503ca 0x25dc17f40f78d8e 0x4444814235856a)) (q (w 0x1264338845f87ba 0x186c0e889790cf2 0x8d4340893103e2 0xbfc13d867f03e6) (w 0x7940f5893b056a 0x180607b86c710be 0x8ac300877b0539 0x3dc0de829305fe)))) (q (q (q (w 0x7940f5893b056a 0xf52300c6c710be 0x644097893902a2 0x4b2344c66b030e) (w 0x72c0e4806b00d2 0x1a0a344c66b0d12 0x107c33b86790ef6 0x6f41ee840912ca)) (q (w 0xa9414986710206 0x40e33f868104b2 0x24c408186890c35 0x26140b8817f06fa) (w 0xaec15a89390c96 0xc0418182b70572 0x1b1c07280f70c02 0x131a072c85f12f2))) (q (q (w 0x19e2081c825110e 0x9c0e6441f8922 0xdac1a146018042 0x14d426985310302) (w 0x60613a8473029e 0x6040e481af1271 0x1f420c0c66b099e 0x95412883438c02)) (q (w 0x7bc0f48938899f 0x1dee1b484108db7 0x251a404c3b70816 0x6dc0d9813d0286) (w 0x13c4313866e901b 0x1eec048864b0d02 0x6c416082c30186 0x86414e82a3054a))))))) (q (q (q (q (q (q (w 0xfec33846278cd6 0x21c2443c6810a8a 0x259629885330682 0xed418d88710a69) (w 0xcc2438c9650a2e 0x68c0b4822706be 0x13142a0853f0986 0xcc62248676844f)) (q (w 0xe4e1c983190729 0x224c1cac6db0fb9 0x16fc3d4853f092e 0x19c417583fb0836) (w 0x9d436d894692f3 0x1b1c3ee82a50cca 0x25f617582f105aa 0x1a041e885030745))) (q (q (w 0x19bc18d84f712f2 0x13403780050042 0x7444938171039a 0x8dc30d81d50cc2) (w 0x1e8433249798a56 0x24e40db89471303 0xdac1c8833512f2 0xe4c1bd852909a6)) (q (w 0x75433081d105d6 0x18ca0eac2370c36 0x19c43b383dd04ca 0xc741c8436b86f6) (w 0xdae27b836a92f3 0x134c2a986db0401 0x260e13a86c68403 0xe4c10084b31272)))) (q (q (q (w 0x19ba100c529046e 0x804340898787f6 0x165c3ca841b07f2 0xbac1c9837b12fa) (w 0xdac33f82370ce2 0x7561b5867f03aa 0x8ec4318051053d 0x56c2be42018462)) (q (w 0x6bc0d981c886d7 0x165e1bf841a8727 0xbf24bec4e7085d 0x20242a949898576) (w 0x119c26948098a9e 0x7a40fc87dc9317 0x1d1a4c6c4b31126 0xb344c0498f868e))) (q (q (w 0x19ac4c688090586 0x153a404c4b30cea 0x1b1a4c0c511057e 0xecc299827b04d6) (w 0x102c32580d30822 0x19d433584d708e2 0x2604467836d0a22 0x19ac2658924931b)) (q (w 0x9ec36349258cea 0x133428885311196 0x233c4c08925131a 0xa044c149258a22) (w 0x13624c1c4730a6a 0x1d7423981771246 0x134226cc66b0cea 0x1d7426c85310a8e))))) (q (q (q (q (w 0x11cc33a866b1306 0x260e140898889b3 0x19d433589230a99 0x19d43358922931b) (w 0x134c0c084d69323 0x1ef43ee81ef029e 0x9520c0c2eb08e6 0x7f44c447bd878a)) (q (w 0x263429581810cce 0xe3c0ea418189b2 0x134c26b84b10646 0x199c31986710226) (w 0x964140828502ee 0x60442485350a1e 0x19ac492893908e6 0x21ec2b841818cea))) (q (q (w 0x1e820eac18108e6 0x24e4288853304f6 0x7560c0866503aa 0x1f6c3d082c90f8d) (w 0x13661f4811c850b 0x11cc29682851271 0x24960ea81810cca 0x13424c6c2330a61)) (q (w 0x19ac33a875d1322 0x1f6a3aec92503aa 0x248c26949918db6 0x60433a866b1322) (w 0x15524c8c92503aa 0x26444918511131a 0x19ac0ea89250eba 0x99c14241d58cea)))) (q (q (q (w 0x66a142c6650ae2 0xa7414f8051101e 0x217a2aac54f094a 0x1d76105822b0f8e) (w 0x19b4407c3510cdd 0x16f43fd84851247 0xd441fa498d882e 0x1e6c336866f1323)) (q (w 0x199c08984190b7a 0x26324c9c0c307f2 0xf744c9855506f6 0xa7414f81830ce2) (w 0xfe431981d50cfe 0x129433c84970aa2 0xe3c19141d58a9e 0x75615f81d48aab))) (q (q (w 0x192c13f81070c65 0x8cc3c982cd1272 0x199c29c83030602 0x87c005884a931b) (w 0x1142425c15702a6 0x212c228499388de 0x6bc436893908d6 0x19ac44a84950b16)) (q (w 0x3a4325484b8856 0x12ec32f81b9036e 0x15c20dcc681092e 0xcac2c0465f8436) (w 0x1dfa32fc0550cbe 0x154335865f0656 0x26561d085808cbf 0x197c27a89978656)))))) (q (q (q (q (q (w 0x230232fc42b00aa 0x6e4332880d0432 0x123449c892b08fa 0xd9c19183af0c3a) (w 0x6e6215866b0cea 0x11440ab815310bd 0x6e409e84bb08d6 0x2264276850d0776)) (q (w 0x19bc1ac8053073e 0x12341b383290646 0x19d433583470cbe 0x143442541b98856) (w 0xebc1cf889909da 0x94a18ec42b063a 0x11f4460820f0d5a 0x5fc12a439f827e))) (q (q (w 0x13bc10f815708a2 0xf341cf85191272 0xc8c25384ab0af6 0x2c0ca8197063a) (w 0x6bc33a866b0006 0x10ac0dc8495112a 0xc74464857a873f 0x19d4335832b132e)) (q (w 0xe7c0dc88950856 0x21b40cc41b98652 0x11bc228802b02a6 0x6e4215866b1272) (w 0x6340c487da8057 0xc8c1b3802b063b 0x141c28286750cd6 0xca421584f50372)))) (q (q (q (w 0x265c276402b932e 0x13b2015c42b0056 0x14d2194c42b0792 0xcdc2368339048e) (w 0xd9c19485050646 0x83c43f8939031e 0x6e401586750cd6 0x203449c43298856)) (q (w 0xcdc236860d11d6 0x21b424683670646 0x19ac2828507043e 0x2c001842b0cea) (w 0x1dcc19481b90056 0x6e60dc842b0652 0xca60ca81970fb5 0x19d4335836710e5))) (q (q (w 0xca421581b9075e 0x11a4191402b8056 0xc642c541b9894e 0x141c28581b908fa) (w 0x24e410784ef075e 0x6540c7889502c2 0x19d4335800300aa 0x1d84215845702ea)) (q (w 0x5742c0418f8056 0x13b427781990126 0x662194c5070b52 0x24c109858102ba) (w 0x217a0ccc4ed09de 0x14342bd813504a6 0x8dc335850b0cea 0x50c19481990462))))) (q (q (q (q (w 0x10ac0158457031e 0x4d40ae8994826b 0x664286850b0af6 0x115c33a81430652) (w 0x4d60c7802b0856 0x13520c7c3a109e9 0xc7449c41999012 0x10ac22b8175026a)) (q (w 0x15c209ac02b0ec2 0x142c277820f0426 0x115c0ba84ad1272 0x4d4246802b0ec2) (w 0x203410f431d8856 0x217a194c14302b6 0xca41cfc7db0432 0x11f418d851909de))) (q (q (w 0xac3b0845702ea 0xc741b384bb0286 0xc762158135091a 0x19ac18e846d1219) (w 0xd9c01587610cea 0x225a18ec42b026a 0x24ac0dc89390a1a 0x5d433a866b063a)) (q (w 0x1234015876108ae 0xeba18ec42b026a 0x24ac0dc8939042a 0x115c0ba86750cd6) (w 0x4d4246802b0ec2 0x1da0dcc31d0856 0xc8a03bc31b0a0a 0x12b403b857b08da)))) (q (q (q (w 0x24c10a84ed1272 0x115c0ba86750cd6 0xd9c246802b0ec2 0x6e418e842b026a) (w 0x24e4256851880ef 0x50c28584ba842b 0xebc191846d042a 0xd9c0dc807709de)) (q (w 0x115c0ba8135091a 0x19ac215802b0ec2 0x204c0e5402b8cea 0x1f4203bc1590b02) (w 0x73412a825100d6 0x10243c78542826b 0x85613888f48373 0x2ea18ec27104a1))) (q (q (w 0xa4c49f432984ca 0x8ec0d88938879b 0x9c429982ff0606 0x19c41ee863288d3) (w 0xf4c234867f094f 0xc0a234c3cd05c2 0x11a4282c1eb04da 0x942234c7a1079a)) (q (w 0x2a42c0450d8462 0x17be2f785408b17 0xbf22e7c5cf0891 0x23ba32fc1e5059a) (w 0x7440f8861b0716 0x1d863e382fd0cf6 0x24da3b9c5970cd9 0x19ec23984d5036e)))))))) (q (q (q (q (q (q (q (w 0x1e5420d837b0ee6 0xbdc11d85430c26 0x3bc1fd8761054a 0x202622c84f70cea) (w 0x4d4425c04d0391 0x47449c814f0fda 0x19ac17b8793059a 0x79449c41358d02)) (q (w 0x144409a82fd03d6 0x9c433888090d02 0xf7433f8685109a 0x19bc31983d30ce2) (w 0x249416687c6826b 0x94404582228f27 0x53c49c422384aa 0x4d43d048098446))) (q (q (w 0xf3417082d508d2 0xca209ac2930fb6 0x79449c8239014e 0x99417f830303d6) (w 0x62403b423987a6 0x13ac33c8939125e 0x19bc1d180c7041e 0x94c12a80930cda)) (q (w 0xc6c01a833b07a2 0x19c433a866b04ca 0x46c30d80ef07a6 0x8e405981170c96) (w 0x15c416a86670fb6 0xd609a82e10526 0x9540a78159006d 0x46c13280b3006a)))) (q (q (q (w 0xb5433387db0472 0xb841498571026a 0x1de19683d0806b 0x564043831b0762) (w 0x95412980bd02b6 0x238426a409387a6 0xb4420481b70a86 0x1e4c152823b0d02)) (q (w 0x13dc32581f30f8e 0x197c0dc86808167 0x13dc152823b1272 0xd40538092817b) (w 0x4d41328239022e 0xb5417086670ae2 0x22ca01ac2930fb6 0x45c30d864b0716))) (q (q (w 0x952049c0ef0236 0x24e40b780c7814e 0xbfc18182cb058e 0xb1c49c413584de) (w 0x6543c141b98596 0xca642581cc8473 0x24e202fc37100bd 0x24e219dc1fd03f2)) (q (w 0x7321b8c28104f6 0x9da1d1c17b02ea 0x54c49b43b188e6 0x19c2234c43b085a) (w 0x3f607e861b022a 0x1b12218c30f0861 0x2444a440f781ee 0x12e621f84b88ae3))))) (q (q (q (q (w 0x16d2335c30d1059 0x5144aa45b58022 0x1e0e055896c8d8b 0x168a16ec2dd1269) (w 0x50c3aa45a38876 0x15ee3f3857a8eab 0x259211ac1430469 0x4f41d8482d8fe6)) (q (w 0x1fe621b87f88763 0x2da1c2c4350709 0xc9c01740b7886e 0x2ce29480b2805f) (w 0x1c6038800300e5 0x122c246805506b1 0x1ce0a485b480ab 0x1f3a1acc21d0a6d))) (q (q (w 0x8b43ae4435828a 0xbe1ef802e8a6f 0x1faa1efc19311c5 0x64403987a302a2) (w 0x1b1c42f82a112b2 0x1d7614788f48b6b 0x13ba3e7c6f11279 0x1daa1d7c3af0a32)) (q (w 0x1a823b5c1f103e6 0x135421e81b7126e 0x18fc13687eb89ae 0xf3416f83030602) (w 0x1e5420c42df86f6 0x99c16482fc9097 0xa9e15384fa90db 0xa9a439c1af0339)))) (q (q (q (w 0xca443942a7806a 0x99c17e48738392 0x19d40dc887f926e 0x225e00984ce912b) (w 0x46430d83810cd9 0xb7c07782a70c96 0x1a041bd84d5092e 0x99c49b42df85c2)) (q (w 0xc643c848b384da 0xb8416f86708f23 0x21cc0a7893685bf 0xb7c25984a5050a) (w 0xa4c3ed867509aa 0x1e841bd83cd05c2 0xbf4116825285bf 0x152460c8b3126e))) (q (q (w 0x238e18f88c9887e 0x6bc40b88b90fd1 0x56c3f681cb028a 0x99c35048eb839a) (w 0x10fc26948ef84da 0x1ec26a490d887a 0x6bc0378301124b 0x56c0e483290356)) (q (w 0x19c42f38766926b 0x21cc180824701de 0x1b1425481b7085a 0x19fc16f80350fd2) (w 0x9b433a88b304b2 0xb841e687a10fb6 0x22cc47589350526 0xa4c3ed82e10cea)))))) (q (q (q (q (q (w 0x19c22f3c3cd0f42 0x14943028795083a 0xc0426980ef08b2 0x5640e481ab035e) (w 0x19fc16f80350bce 0xb8433a88b304b2 0xa4c1e687a10fb6 0x21ce03d806e8bcf)) (q (w 0x6dc0d5878b0869 0x56c0a787e88f17 0xca403781cc926b 0x25260108254927b) (w 0x24d40e6807b127a 0x160249ec67509aa 0x7341948949112e 0xf343ed85e7112f))) (q (q (w 0x11ea4aac29305c2 0x22fc33847918f22 0x24dc32582850d02 0x125c4aa814f112a) (w 0xbf4077878b127a 0xb7c1e685e70606 0x1f6c17086750f42 0x1d8c24742858526)) (q (w 0x1a1422483eb0e2a 0x19dc21780bd08b2 0x1ec325811d09a6 0x6dc0d5814b02b6) (w 0x88c09e88eb0596 0xa4c3ed86751012 0x10742de85cd05fa 0xb7c01a82e10ce2)))) (q (q (q (w 0xa14138830301de 0x162a05ec7a1079a 0x11240e58715032a 0x52c08e867700f6) (w 0x9c05a845908ce 0x2304342853104a2 0x50c11d822d058e 0x16f42e680bd027e)) (q (w 0xb7c01a8671083a 0xa4c3ed82e10cea 0x9c418180ef05fa 0x2d63d083cd050a) (w 0x1a0432582a70ce1 0x1e4c24b81b7112a 0xb8426b84d508e6 0x3bc17e82930fb6))) (q (q (w 0xf3414282710606 0x1ec26c40bd8f42 0x24e405988eb0d0a 0x2f433884730372) (w 0xb8414987db05fa 0xa14138830301de 0x1a02059c7a1079a 0x125c27b85030a82)) (q (w 0x13ca153c4d30a62 0x52c22484210782 0x8b447388c104a2 0x2cc33b81430476) (w 0xa9c22c847308ce 0x16f42df85cd0f52 0x2f405a8671083a 0xc0c17e80ef054a))))) (q (q (q (q (w 0x1f6c33a828504e2 0xb8414982df0f42 0x1602059c3cd006a 0x95412889490116) (w 0x192c4998670816b 0x20b427b814f0372 0xa4c3ed889702b6 0x3bc17e82a50166)) (q (w 0x1e841e682710606 0x140c34082e1006a 0x9c444b815b105a 0xb8414987db0f42) (w 0x208205ec3cd0166 0x20b2142c5bf0f52 0xa4c3ed42a782b6 0x21c4166893885bf))) (q (q (w 0xa9c0ad814f0476 0x22e444e82df112e 0xb8405e87a104e2 0x2f61e6851b0166) (w 0x9521e0c3c109d9 0x1443dd43eb854e 0x114419c847c89b3 0x1e543be86708673)) (q (w 0x18cc22c85250c0a 0x1f5430d867b0cfe 0x86c097802500d6 0x10ec45981890862) (w 0x964132826d0672 0xd4170825504ae 0x1f7c3d080bd0166 0x73419481c9079a)))) (q (q (q (w 0x179e054812e89e7 0x72419484f30042 0x13ce1e687df039a 0x22cc12a87cb04a1) (w 0xc3c21d842d0312 0x1d8e19481c9039a 0x18cc33b89670ce1 0x1ac30d867b0cfe)) (q (w 0x160405e80b305c2 0x1e4e132825905c2 0x86c12b808d09e9 0x73417088970f26) (w 0x1e8427987630652 0x842c5408d879a 0x137a3b1c2e1079a 0x95c3c9c2071036))) (q (q (w 0x120c24c86810ec6 0x14942fd87fb0ffa 0x19f438a867908b6 0xb8433d867f0cee) (w 0x2f405983cd006a 0x6240d581af04b2 0x60c0e6832909e6 0x99c49c808d0392)) (q (w 0x1e841e682e104da 0x7341e682e1016a 0xdfc338408d8652 0x19e40c481ba816b) (w 0x192c24c81b900ba 0x186c4c681070d02 0x125c338877d083a 0xb5401a80b50986))))))) (q (q (q (q (q (w 0x18143ca86030abe 0x19ec05e867f08b6 0x18cc0ad86770166 0x1e84133893904ca) (w 0xb841e6808d029e 0x116c01a85250cda 0x2cc33d80bd0cfe 0xf34046815b0cee)) (q (w 0x21dc3d0830305c2 0xb2449c42d58f42 0x2dc340865f05fa 0x1494193816904b2) (w 0x157c32287e10992 0x16f42e185c10b9a 0xd420e888511f2 0x19a4077814f0296))) (q (q (w 0x2f433f845b0cba 0xf34046815b0cee 0x2cc33d82d5016a 0x19b433882e10f42) (w 0x15fc092408d85c2 0xa4c04687da8167 0x2f647782fe811b 0x1e72092c4670a61)) (q (w 0x7c430d416987fa 0x234170838b0f42 0xa4e170867105be 0xbfa16ac20d04a1) (w 0xff4077864b0372 0x99c01a8417083a 0xb7c0f581e51272 0x1e841e682e1011a)))) (q (q (q (w 0x7141ab848e89e7 0x126421782510cf2 0x1a042838231118a 0x19fc4658531109a) (w 0x11643ea867708b6 0x240c2af84970992 0x3c3be81110b86 0x2a405385810c66)) (q (w 0xa4c0e880350156 0x99c0f8861b0cea 0xb7c0f581e51272 0xf343d082e1011a) (w 0x116c298867e891f 0x13cc337450788b2 0x141c26485eb0f2a 0x20a412986770462))) (q (q (w 0x24e4133829303a2 0x23416f81eb03ca 0x13ce1e687a105c2 0x94441a820f0861) (w 0x116c33b815b08a2 0x132422c884d0cfe 0x170c4b1855f00c6 0xc941e3877d0222)) (q (w 0x29c24785810c66 0xd427980ab0152 0x7c430d829303a2 0x7ac0f2893904ce) (w 0xf34170808d05be 0xb8433686710f42 0xa4e0538632806b 0xf3624683670975))))) (w 0x24b40068011105d 0x123e0f281eb0292 0x1c00680110b1d 0x4bb8ea2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,515043509127709532471063355532),(15,109412682498185),(20,896317493198766215),(21,133606435250206),(23,36573806428446221117038606),(26,925755),(33,129660024460957366941220875),(42,129758144512204),(43,1135039060446134318),(47,1067447679351627914),(48,4219246330294658328979492876402824),(56,11678122127),(57,1026919683100868776),(59,8486475166888049688710),(63,12765709902292852490266),(67,116560246309013),(70,1441851),(71,103366643761299),(73,871568124268244830591187165214),(77,534854176828936409132123234440),(89,14462490573459618586630),(90,62127843434526),(91,2535600817311215543840439949131810),(94,58337607596431973335433262),(99,101167352037529),(100,8966185102140568354862),(114,12550848672),(117,1121502422369616022),(118,240188175866838093827227697166),(123,12215123999),(126,9664208929),(129,7464426918443425000065441177403422),(146,1121530463808970936),(147,10994520702001000833034),(148,480499473734255572127530993747382554083357),(150,873790146729820294),(151,873792345753075846),(152,873796743799586950),(153,124804368777350),(154,7121267459155163291678),(155,873791246241448070),(156,873793445264703622),(157,873797843311214726),(164,107214464712872),(166,14610325769466728251436),(176,8523413684433464967302),(177,1035923583082487942),(178,1035927981128999046),(180,29319808829433623911571482),(190,29319808793404826892607514),(192,9335174030107950284830),(194,194621209362531),(199,133605830836371),(204,9335137998561414062110),(205,1053937981860438154),(206,1053944578930204810),(210,106115557081245),(220,869298643206905886),(233,13577348635934796931113),(234,42041784871398479021154815372195725342),(237,123616834470152191827386402),(238,1121502422705299616),(255,98417968562207),(256,134702725243019),(260,846779546028163211),(264,9335151511563211866284),(266,9187347846252058771629),(271,837769598330101906),(272,8929070911221921120426),(273,8929061902373466046630),(275,34714767393885933500583382057903757640672481845282),(282,76473413397078220452782240),(284,1062978716488294539),(303,13872496541112807530521),(306,1515673),(315,9298244509318241452204),(321,1121523865061171353),(322,13023964328121953124412),(324,1116998273120755879),(325,1116998273120780440),(327,1116994424628682904),(329,100615447625752),(339,75264635363083714307678375),(362,828762948898177171),(363,12886392922),(366,837769598330044584),(367,1425467),(372,14610109568643578052638),(386,2332724719933924086383570313297926),(387,309519165923789312969746645018),(392,869297544366366874),(398,1121502422369714342),(404,96768768655499),(406,126457260597382),(408,13208904641871515795486),(409,58337570707446325763637278),(412,9150666051479267508390),(413,1085473625149415454),(414,132505715417264),(417,7158142941701373878410),(420,480377561656164984347566645382),(423,9150404769024406110233),(425,73751374862455614747664430),(426,2028463814962558657141726528421898),(428,1099011912359174291),(432,13577348635934058946608),(433,114912589840528),(435,129207784546474),(437,8523242541600378052747),(439,1058470169796796554),(440,1121502422503882782),(442,12322906976431257542726),(446,623994626140594960057253593254),(450,2535600816102142132265419658395682),(451,36574286124867380446691360),(452,819713961355730998),(457,130303873360038),(458,1085473075393601566),(461,819754099772031030),(463,16308920494),(465,128104850071694),(469,9187573055923462799573),(471,9298276039463032750258),(472,9298280541963685331113),(479,127006881423459),(480,1099011914909556887),(486,9298240006267967209642),(490,792729752825897095),(492,1139544860908757171),(495,71032915140395815497195566),(497,1049444828667314345),(499,1026940025743884441),(501,75264635363083714307678358),(507,1040432130579177622),(513,1044962122311000233),(515,73751411791970360027955229),(517,9335079443521531822237),(521,16913244316),(522,12987016787981636993041),(527,1062960574143217694),(530,125903880405126),(531,100616656593031),(532,7121285487298574753916),(534,15705358563),(535,16242229475),(536,16242262243),(537,136355885326525),(538,9150670557827942441133),(553,70126220951343371092680873),(558,13577312604388663763017),(559,36574175493945280184918033),(562,129207784259722),(564,70730536080009972552138919),(571,1135041812513890484),(572,1080992019110232232),(573,1117020816129196200),(574,1117024664621220008),(575,264948488252807814147404341262),(583,8412584591307564245134),(590,170159296362377242199287870806293202927650),(593,69823878667341090608521391),(595,83571004612638),(603,1080994218401956012),(604,1135037413930541228),(605,1116991675178483832),(607,29319698112943136232964110),(608,869287647553724561),(615,58639691477384140665700490),(620,7158129430351393734795),(637,37782916796574629366071325),(638,869289846577012881),(642,869295345141883040),(646,1103483076057931942),(649,1135043461982863540),(650,1117027414004367540),(651,1135041812513849524),(652,1135043461982617780),(667,1085473625619210419),(682,72846193301957052991029393),(683,14351864145614343323654),(684,1589830049271136298),(685,11031603344631304355874),(686,15089887040847405711394),(687,3481969),(688,36574286205938771480215602),(689,3547457),(690,1562817797422809148),(691,14499591230488700059682),(692,3350797),(693,3547409),(695,3547421),(696,133055739748507),(697,14647165183078376472610),(698,1630397080600928354),(699,1085473625619234989),(700,3350827),(701,9298276039463033012434),(702,846779546028261515),(704,80273610948638),(705,8929034874177625145458),(706,869295895300276381),(707,1049465169229701254),(709,824241754198818846),(710,1080944184179867760),(711,1116972981198831736),(712,309519165923766794971609792538),(713,343045836670818756239423834386959838937118),(714,37783396497499936803749944),(715,12987016787981905813536),(716,1117019161626460249),(717,1053922586415644778),(718,1139544862318100653),(719,869295345343209622),(720,15052993570294320398402),(721,1090000867430719627),(722,27808651518889292021841934),(723,1139544860908855483),(724,1121529913046163637),(725,3023183),(726,114852565094403134571905113),(727,4787230549663885844985537347600398),(728,2974031),(729,16980091054),(730,4624854911611349652216429111558286),(732,3514715),(733,29319698112943135964528654),(738,101167352135815),(739,1085489020191482032),(740,13208413754460270772294),(742,3383655),(743,1715928639545819174),(744,3481959),(746,3121521),(748,32342381650910976496189482),(750,136904701657289),(751,1053937981860438171),(753,623996742240588306150480822446),(755,7158160953349493571718),(756,6936818042713121456274),(759,1670904189016703036),(760,1616856045618741298),(761,3449203),(764,8633918497494601515146),(767,1697910392007360544),(768,96768768532615),(771,977397129965658290),(772,626472622171585122908373622984),(774,1121523315976634537),(775,37783212016548400826384464),(779,74962256293719262832951494),(782,133605831188693),(787,601695383127058353546542530590),(789,9298240006267967611082),(794,684627416971264024),(799,106115020226720),(800,1116976276981891161),(802,3449209),(804,1117024659184681049),(810,16912711773),(811,1491040),(813,1139547611231781052),(815,1139516820946280621),(821,1026942225236975816),(833,1040428282691272873),(834,1121530462130938039),(836,56523923687580200839815198),(838,837749804301860922),(839,864771402066083904),(840,7121294495598012334134),(841,80273610948686),(842,80273610948698),(843,80273610948704),(844,104576695564619044209549341),(845,864790096045736000),(846,616559428347343398083389521968),(847,37783212016548399215509552),(848,810743601982406702),(849,1135006073687965820),(850,55012397293498764422946833),(851,502658667793710523371558977568),(852,41210997066852412905024768521708699798),(853,106392187303933482755342368),(854,9298276039463032791218),(858,12323244774990612611126),(866,9335169526511208620205),(867,1573046),(874,614091105752709613889171071176),(877,1085466478122491934),(906,1089999759597133854),(907,623997044324487282064988283088),(908,1139547611231781084),(910,1139540462862344379),(912,824254399454986286),(913,76171514204269013099806900),(914,1134987379708313724),(928,1697919189174255696),(930,783720353071489158),(931,129206173802669),(938,9335169527061300076717),(941,8486331036855090659496),(942,74960522101592658407694488),(943,69518842983037269615321177),(944,3914970574576588225931615683215390),(946,36573843403003012200005657),(947,36574286124865180886564896),(948,13872496542763753201752),(949,58337386208482034704834614),(950,824256599686439062),(951,15839617219),(952,129758144053323),(953,12987016787981905428510),(954,869292046606532638),(955,1058448728514674830),(956,828762948495417479),(957,121510263660700),(959,8965991420966902775942),(960,702614870398582801),(961,100617260753031),(962,1711498158918238300),(963,139104596893867),(964,1044962122311065775),(965,74962292998031483535220909),(966,3121505),(967,1715924790516776992),(968,623996741945458426917663637672),(969,111834973429807373859315810),(970,3514721),(971,1085473625417785504),(972,309519165923766794971811274812),(973,3383643),(975,16980418780),(976,1572923),(977,100065357152390),(978,869298093920985248),(979,1139516820342284448),(980,3416445),(981,136905573728409),(982,9187573042176412975271),(983,5111783787408652626005325860470984),(984,1657454962584191024),(985,9298028306845622304814),(986,14315123807345938333762),(987,106115489013809),(988,16980418748),(989,7158129430352400441490),(990,119309361143974),(991,1139547611231617208),(992,869297544769192109),(993,103366643826827),(994,1062978718233223343),(995,1085473625686343855),(996,1139547611231699122),(998,3383631),(999,837768498281513018),(1000,873796744135131270),(1001,1085473625686253728),(1002,1044962120432017583),(1003,1040432130981970062),(1004,12483674158),(1005,1523886),(1006,1573038),(1007,15503745190),(1009,783706608773414958),(1010,9297942706013082640430),(1011,16309330130),(1012,74962293209726508034556072),(1013,72845455328595368381579310),(1014,869295345141883022),(1015,846779546565255338),(1016,869297544702107818),(1017,16711983288),(1018,842274297670213779),(1019,102816753819818),(1020,2535581007851665260734022372622370),(1021,3383659),(1022,3383667),(1023,34156139382775536759210026),(1024,3039601),(1025,102816753819802),(1026,58035339234529919429312576),(1027,72542670448848202592682128),(1029,1135043453391888414),(1030,1067455927769473054),(1031,58829174300702),(1032,129207784136843),(1033,129207784038539),(1034,3481963),(1035,103915594293390),(1036,96218677321870),(1038,869298094457880745),(1039,9150688575525389566132),(1040,14020088508102268911676),(1041,8707854100274663620672),(1042,13577366650333239574576),(1043,73450729886136376067539078),(1044,1040432681274695830),(1045,9150449853405299318936),(1046,9187577558973266985127),(1047,7158124910807975280774),(1048,72844938756707061037490322),(1049,75264635363109006095352008),(1050,1058442130840731787),(1051,8486326530506415587462),(1052,1085473625619144864),(1053,74960522106096258303393944),(1054,1094477526070509718),(1055,8966176068551893532811),(1056,869297544030929050),(1057,3023201),(1058,869297544769020057),(1059,111225787599529900205940815),(1060,136905573990569),(1061,1932097572630626336),(1062,1121523865061171383),(1063,1094498968359362743),(1064,828762948898046099),(1065,12765709898993713274909),(1066,1085497268139204777),(1067,13356005721448725102666),(1068,869298094524833945),(1069,104576031414278396255133725),(1070,76171219020335037466517712),(1071,1491118),(1072,32342381650910976496230442),(1073,134702725243050),(1074,299615645461932312132019552281),(1075,29319845736440270149648410),(1076,13577348635934797078569),(1077,1099011914909311159),(1078,1139516820879220912),(1079,13577312604388730871887),(1080,5111783787408652626005323712725159),(1081,941340842404167814),(1082,34156139369260889183813712),(1084,1085473625686343849),(1085,1121523865061089449),(1086,13577312604388260962352),(1087,564558995521729838427049132200),(1088,1121529911972389045),(1089,1121529913046130869),(1091,14020660462505091891230),(1092,240188175867049786649616834577),(1093,3579082724901046706193),(1094,8966180598543021744322),(1095,1139544860371943580),(1096,114852565094406983399596124),(1097,132506990485680),(1100,139104530219221),(1101,1139544311555596466),(1102,15369437304),(1103,1715924790516842528),(1104,37783211944479808718872593),(1105,534854176828931903333271257224),(1106,127008760782983),(1107,1139516821147566234),(1108,846779545692643467),(1109,1058449279075721355),(1110,76171182131347189529133243),(1111,1058452027854921882),(1112,1094477526137757862),(1113,68915892994512863035252908),(1114,136904768422005),(1115,1508768004824498224),(1116,1121502422705299632),(1117,1589839395187032124),(1118,37782916796570231319560221),(1120,564558995337230871942604849302),(1121,1585386372356243488),(1122,1121521666105114818),(1123,76171514204260216671240372),(1124,129207986045132),(1126,1860043827621675046),(1127,1139547609687875765),(1128,2028384577127457100133599765872650),(1129,9335174031210079281335),(1130,842273746773524627),(1131,102816619479187),(1132,1121530462130856117),(1133,1135041812513849533),(1134,1121523315305275561),(1135,13577312602188029493265),(1136,1715986363503575072),(1137,15772459234),(1138,127558852821209),(1140,8966176069101918019757),(1141,72844901899249360240484494),(1142,12322934001327489499150),(1143,7121276478999942758446),(1144,1094478076094898330),(1145,1121529911972421813),(1146,869297544769175725),(1147,73450729886136926427529384),(1148,34156139369260888915304480),(1149,11252964273515818975266),(1150,9187564044322335940742),(1151,12987016787981905403921),(1152,1103484725191131290),(1153,34156139337730741036646417),(1154,34156139337732942207516704),(1155,7121271971550816567440),(1156,14020088512500852293692),(1157,121509726724252),(1158,16175112368),(1159,8892199937224012578862),(1160,133604757094517),(1161,1094477525197996179),(1162,1490991),(1163,34155733468823776722681870),(1164,1080994218402029740),(1165,1589832797848731696),(1166,34155991763778151360233489),(1167,73449401725068866288173190),(1168,1139547609419415733),(1169,7181262878),(1170,8892393589807892275343),(1171,101716571013289),(1172,106115490054193),(1173,1085496717980573866),(1174,8412584591307564245127),(1175,564559297937638673671957897362),(1176,16107618416),(1177,37783211944479808718897181),(1178,614091105974070521880817033383),(1179,8412526042313250930856),(1180,98967590600734),(1181,100067639132328),(1183,1523894),(1184,264948488215864786404084260890),(1185,7158183480145401471146),(1186,7158183480145401471149),(1187,56826413414915840278855710),(1188,828762947891355783),(1189,1661872248267030542),(1190,309519165923762284772831928334),(1191,9335169527061367193780),(1192,74962330103191562487824414),(1193,32342344752912628822712334),(1195,1139539913509019818),(1197,833262149740863630),(1198,131947905556497),(1199,34156139337730740969537553),(1200,6420169582762187407393),(1201,29319698108434585984573454),(1203,36574175471427282584936465),(1204,282281160255261575416230772770),(1205,279803768687284843354467311642),(1207,9187505475537685807239),(1208,12986944725439192760337),(1209,12214550575),(1210,8486321992267675230262),(1211,626470202364397343411522625708),(1212,117112015749264),(1213,1058470170803527855),(1214,134705611301043),(1215,5111781311525474403186864887676953),(1216,1139547610761617589),(1217,9335174003719671251113),(1218,1121502421899878560),(1219,68725987057694),(1220,1139516821147680944),(1221,1121528814205984944),(1223,129205301256267),(1224,12765628834750780792858),(1225,1121523315976249510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e82279c351090d 0x23416f80350eea 0x9b44a3403585c2 0x19940f9826705ea) (w 0xa54127408d806a 0xad449b814f0392 0x243404687c711ea 0xb7e01a866503e6)) (q (w 0x13541ee849709f5 0x1bc08d807b0c66 0xb7c07780050cae 0xae43258681054a) (w 0x11cc33f8329039a 0x23d449b898906fa 0xd433287c7056a 0x1272170c1f3121a))) (q (q (w 0xc9c1a584ff0a02 0xde41bb85430a8a 0x16f42df87cd0f52 0xc9e20483810836) (w 0x1a2430d866d0cae 0x19e433f867705c2 0x64c031847308d6 0x19a40e481cd06fa)) (q (w 0xb7c07786730cba 0x192c4c48681054a 0x23d449b81670572 0xd433287c7056a) (w 0x195a170c1f3121a 0x135c24b837b117a 0x192c170817509a6 0xad415c89370d02)))) (q (q (q (w 0x1f1c47a8989054a 0xd433281f3121a 0x1602170c2df01de 0x23c0e5804b0012) (w 0xd2e0c982a11286 0xd64066865512fd 0x5fc4a382371006 0x23c0c3837104ee)) (q (w 0xd2c132863304b2 0xd660f980350cca 0x160400781911285 0xd433281f306b2) (w 0x12761ee838686b3 0xd6632b82f506b1 0x140c388310541 0x261c20c45078012))) (q (q (w 0xf7429286050f2a 0xdc413b867f08b2 0x3bc34083590a0e 0xd2c132863304b2) (w 0x7cc01a866505ea 0x17fc29243598cae 0x154422c83f90aff 0x199412c823703aa)) (q (w 0x99431983dd006a 0x154427b87668bff 0x47426b80d706f6 0x17fc146868902fe) (w 0x199412c80ef0532 0x195c33f83dd006a 0x19ba3b1c2650c66 0x13dc2a883f908fe))))) (q (q (q (q (w 0x135c336837b0ece 0x16d40bf861b00c6 0x200c14f828d0d12 0xdc433f83dd0ec6) (w 0x1400485071286 0x18cc12c80ef121a 0xbd41a5867904ca 0x19941ac865703e6)) (q (w 0x21cc0e6447f806a 0xa340bf817109ae 0x99415088030322 0x1ec066811c8b6b) (w 0x249c26b81cd0ec6 0xd4332817f02e2 0x14dc2ff476384ca 0x19fc2da8763128e))) (q (q (w 0xbd407781f306e2 0xd433283590cae 0x12cc0cc437188fe 0x6660f9835906e2) (w 0x22ca16fc2df05c2 0x243407283031072 0x2340cc42e183e6 0x23601a866505c2)) (q (w 0x195c20483af12fd 0x11ac33f842d04b6 0xa8c0c982770762 0x262434080890116) (w 0x7cc47a82b51272 0x2343e382b90c96 0xb8416f86330cc6 0x22ea0ccc0350cca)))) (q (q (q (w 0xe04269841b092e 0x19b40ba840904b7 0x1a24194861b0cae 0x1a0415280ef0f46) (w 0x23d415a89391312 0x2343e382b90c96 0x199417082df0c02 0x6621acc1f3006a)) (q (w 0xb8416f83590142 0x162a0ccc0350cca 0x18040cc814f0652 0x1f1c47a82b51272) (w 0x199417082df011a 0x2502046c1f3006a 0x1b640ccc6cf018a 0x1ec0e586cd0326))) (q (q (w 0x193c49f80ef023a 0x2841bd82e50da2 0xb7e04680a903e6 0x1b84239834f09f5) (w 0x1f1c4c482a50d22 0xbd414f42e183e6 0x125c050863905c2 0x1b4416f84d709aa)) (q (w 0x7cc04682e50c9e 0x24fc077808b0112 0x2a449f83110152 0x1e2a050c08b0112) (w 0xc0407b88b304e2 0x3de0f9890d0606 0x72419481870d19 0x243401a88b30496)))))) (q (q (q (q (q (w 0x47216fc1f30c02 0xb2c3f5807b014e 0x6f40a1813d11d6 0x28416f87c703e6) (w 0xe2188c08d01ee 0xf843424039868a 0xcfc1c6847b0646 0x11c13b803900fa)) (q (w 0x47403481cb032a 0x53c0078601121a 0x29c0f9832902b6 0x1f3c11d82c70592) (w 0xd43468329029e 0xb7c3e381f30c02 0xc4404680f70142 0x72414a82508073))) (q (q (w 0xe415a8937029e 0x243416f87c70622 0x23407b80a103e6 0x3b406286ce8073) (w 0xe0403386e10812 0x262431086d10c9e 0x99408d81170d9a 0x28401c893f015a)) (q (w 0xb940f9809d0c02 0xe604680f701de 0xca4366817504b5 0x134c03783a2813b) (w 0x102404e8545092e 0x262437081170c9e 0x9943e382a50d22 0x24fc08d86210da2)))) (q (q (q (w 0x23417280f701de 0xe04366409d83e6 0x27430987950836 0x1b8408b864f0812) (w 0x188436882651312 0x3dc077893f0236 0x2760f9808d05ca 0x1b3436f83270dad)) (q (w 0x18c239846b0db2 0x7240e6837d0326 0x1b840b3809d02a2 0x1b4432782a50d22) (w 0x1f1c47a89890c42 0x7cc132811b022e 0x1b2449f80f701de 0x23417286d30d0e))) (q (q (w 0x3dc15c811c813b 0x286046893f013a 0x16f43e683890d69 0xdec36883dd083a) (w 0x25bc0bf86df09ae 0x1b6436680a10f8e 0x7240e6819300d6 0x7cc486813d02a2)) (q (w 0x18e449f80f701de 0x28604682e5013a 0x154440180d70239 0x1d92076c23706fa) (w 0x116432b825b8702 0x734035862101da 0x96431c80f701de 0x141c4b7828d0dbe))))) (q (q (q (q (w 0x1f1c04e81f3121a 0xb9449f80a10d22 0xdec0cc40ed811a 0x66617286d909ae) (w 0x11ec265831900c1 0x3bc327811d0332 0xb94368890d0fd2 0x1074222855880c3)) (q (w 0xf7416fc38112c6 0x464310806704b6 0x64c36c86d100c2 0x1fa40e584970306) (w 0x574011801d0dae 0x18e407b80ef01da 0x25bc36f82590006 0x2740f9890d0a0e))) (q (q (w 0x24fc05086910f8e 0xb94366808d05ca 0xa042da4061811a 0x7cc15c80cd0f8e) (w 0x6443d1808d01ee 0x216a050c061127e 0x17ec3cd86cf080e 0x9ec36f83dd0a4a)) (q (w 0xbd40bf8011046e 0x3b622c82e504b2 0x1a4424b89250745 0x47407687c705c2) (w 0x3bc0f9890d0da2 0x27431c893f01ee 0x193c36680610f46 0x1b42076c08d05ca)))) (q (q (q (w 0xb9432780ef0332 0x1b6407b81f301da 0x1b3449f8191030e 0x16d20ccc08d05ca) (w 0x2843e3801104f6 0x1e8c0cc82b9019a 0x7cc4868191030e 0x184046893f01ee)) (q (w 0x24fc02582a08143 0xae408c806f0333 0x184046893f01ee 0x9da170c1f30396) (w 0x1a4415b831182ea 0xb940258199114e 0x72c0e4893f011a 0x1d720ccc1f30142))) (q (q (w 0x135c076858708ce 0xb840cc806f00f6 0x1b6405081c90396 0x23407b82e503e6) (w 0x286030809d127e 0x135c04781750d21 0xb94034807b0f46 0x724030808d01ee)) (q (w 0x24fc05081930396 0x64c170811d03e6 0x23407b893f0142 0x91c14e4061813a) (w 0x1840e487c7013b 0xad449b40a183e6 0x53c05080ed856e 0x1840f9890d0392))))))) (q (q (q (q (q (q (w 0x3b40a7824e8143 0x61c45987c7052a 0xe40f9890d0142 0x243446040a180c2) (w 0x1840a7803903e6 0x13dc1f486848333 0x106c2df87a90a86 0xdec01a86ed0812)) (q (w 0x1bf4328807b023a 0x197c3c582cb0fd6 0xa940cc814311d6 0x7cc0de80350f8e) (w 0x28404680f701de 0x1be20ccc061029e 0x205424084230d5a 0x1bac1a886990b6e))) (q (q (w 0x1bf437986510dd2 0x93e21680350dea 0x1d9c09385010ab5 0xe0401d846105be) (w 0x1a2c374806f04b6 0xd431180630dde 0x93c08c86ed07ba 0x1bf424b84a90dea)) (q (w 0x23ac36284350df6 0x9c4123863b033e 0x66412c82651166 0xd40ac815b0de6) (w 0x3bc0f9890d037a 0x284030808d01ee 0xe403082550333 0x188c12d86ec849f)))) (q (q (q (w 0x134c26a845900f6 0x994459863b035e 0x1bec374824f04b2 0x3dc077890d006a) (w 0x7240508061011a 0x3ac0f98199039a 0xe601c80610332 0x236a03dc1f90429)) (q (w 0x22e44268531076a 0x1cc0fe898308e6 0x9c43f985370432 0xe43ed885f00f6) (w 0x2861e2884c811b 0x3ae19d82e70d41 0x94401388fd0141 0x217c138808d04a6))) (q (q (w 0x22414f408d8072 0x3de17385808143 0x1f6c3f8819707be 0xa7a0ccc85f04ce) (w 0x50c3f8824f8bbe 0x3dc3f1425b856a 0x58c0cc825a81ef 0x2841288027027e)) (q (w 0xad442f826704a6 0x66601c87db0a6e 0xe1c12c890f05f9 0x1b0c1a983dd09f2) (w 0x18dc36086b10d66 0xe1a16fc5130d7e 0x202c1ee83fb04b2 0x19fc337867105fa))))) (q (q (q (q (w 0xcec33e86810c66 0xe43ed82df05ce 0x253a16fc199011a 0x66404682df094a) (w 0xc9e252871c85c3 0x1c19dc1fd1039 0x3dc19383af0876 0xa7c0c680d7019a)) (q (w 0x22ac1708219053a 0x23442f82b9022e 0x3bc01c87db0332 0x2242cf8010867f) (w 0xd160c6819701a2 0x192c33883dd09f5 0xb9c34086330cfe 0x3bc08e838f0192))) (q (q (w 0x134c26b80a7092e 0x94c12888f702ea 0xa7415282f705ea 0xebc21d842b068a) (w 0x664046885f0432 0x32619f80390fb6 0x3aa1a2c0a704a5 0x66401c81f903fa)) (q (w 0x3400880f681d7 0x1c8412a434f800e 0x18ca1a9c85f05ce 0x202c49983dd084e) (w 0x192c33888b10cfa 0x5541a986810cfe 0xd4e42f87db01ee 0x202c49983dd0525)))) (q (q (q (w 0x19fc32586710cfa 0xf7449942938d02 0x29c27c863706b3 0x1b0432686b30d86) (w 0x94414982e703fe 0x5f2149c85f04aa 0x1ac432686b3018a 0x1e3c443437185ce)) (q (w 0xd1c1b8866f0ce2 0x10bc24b837b092a 0x5d40ab84d309ae 0xdc632a885f0526) (w 0x65c1b880c9107d 0xcfc077808d10be 0x23d41a782fd054a 0x664075890d0fb6))) (q (q (w 0x2a442f43718072 0xdc41a9821704a6 0xbf447a82a5069e 0x23401c885f0fb6) (w 0x3bc075890d0332 0x3244574353867e 0xbd413682df069e 0x66442f835304ca)) (q (w 0x3ac48680390fb6 0x14243bd40c981de 0xc9c13282e109aa 0x26242d984a50a9e) (w 0x1f6c075833f0192 0xd3a064c0ef0072 0x324181883904da 0xe442f87db121a)))))) (q (q (q (q (q (w 0x24e2064c0eb0332 0xc9e47782e185ce 0x1f6c181883904da 0x3ac0cc803910be) (w 0xe4193885e867f 0xfec42543278332 0x12cc29286c30c0a 0xd4e26b84d508b2)) (q (w 0x1b0c27c81ff0539 0x116426981af0966 0x1d9c2e086450a4a 0xf741a9837b083a) (w 0xbd412c80ef0d66 0xb9c31b86b10d82 0x23401c87db04ca 0x7fe193833f01d6))) (q (q (w 0x219a1a9c2190d59 0x13c414f83970186 0x13dc2ce82df0432 0xe442f87db070e) (w 0x154a16fc33f01de 0xfec34083718966 0xf7433782df07f2 0x18cc046867f0ce2)) (q (w 0x99417a832703fe 0x1a820ffc33f04b2 0x7fc47a82df85c2 0x3ac0cc80390fb6) (w 0xebc0ab842c83ff 0xc42170c2191162 0x6941708293027a 0x9b417e8989054a)))) (q (q (q (w 0x217c3ed80c903fe 0x3ac0cc808d0072 0x167201cc33f01de 0xa72046c4b3103e) (w 0x24441c340c9835e 0xfe427b838681d7 0xf7420483868333 0x108c2e78540834b)) (q (w 0x5bc45841ff8932 0x10ec459429391ee 0x1d3c27c87528623 0x13e42c143278ea2) (w 0x34008858f0e4a 0x4ca193c327000e 0x10ec003800d0022 0xe26105807286fb))) (q (q (w 0x23d21c7c0110259 0x53c07643a383ca 0xf7e0e282fc8763 0x116c26f88010989) (w 0x162415943e18846 0xb9432742b38ae6 0x261c20d44078c96 0xe2c26385eb0f2a)) (q (w 0xe449880ef0c36 0x39436386570232 0x19c3664445927e 0x131c2f6856b00f2) (w 0x111417286210716 0x69c20381190cae 0x3bc0d184a10562 0xe4498893f01ca))))) (q (q (q (q (w 0x3bc35540798d8e 0xaca0d1c38b01ca 0x209429f81df0452 0x1f120d3c0350932) (w 0x1e8c35386a50f62 0x64c455808f0542 0x1b3c1fd81a70db2 0x1a1c15280ef10be)) (q (w 0x170c2af838b0da6 0x18840d185bf0f52 0x101c07286570232 0xbac01c893100f2) (w 0xfd20d1c93f0d8e 0x30c081866f068e 0x64c1a582a103a2 0x157c3d481a70cf2))) (q (q (w 0x16f42e185bf0f36 0x3bc175885f0836 0x19cc32e8079054a 0x68c172861b0716) (w 0x39420386570232 0x1b1c01c8931127e 0x195c0d182e5130e 0x19bc17286ce8207)) (q (w 0x69e1c185ae8347 0x77e30d867d0cda 0x188436e81a70d99 0x195a0d3c1df05ca) (w 0x24c20efc1030812 0x69e3638039034e 0x8a636e84f90dbd 0x8a4172880b0cf9)))) (q (q (q (w 0xace3b586cc8453 0xacc17280b50cd9 0x1b1c01c893110be 0x8a629c82288567) (w 0xa04222c1eb05f9 0xa8402980d088c3 0xb94336447b811e 0x61c110447f8d9a)) (q (w 0x132e42f893f1276 0x135633b82e50dad 0x1b6227dc45b0a41 0x141e24b84990f8a) (w 0x141c284c929098d 0x99403388ed068e 0xa9442f811d0c42 0x1f341bf810301a6))) (q (q (w 0x165c2e1855f0b7a 0x77c49f80e501de 0x195c36380391262 0x23ec0f1451385ca) (w 0xdfc43784c702d6 0x14de0c9894283c7 0x126428386d90616 0x144c03a81f103c6)) (q (w 0x217c17286870da6 0x1e415282eb122a 0x170c2af8103055e 0x24fc07280ef0b2e) (w 0x1b1c01c893103be 0xd2c33c45078cae 0x186c0f181f10932 0xa94175891510be)))))))) (q (q (q (q (q (q (q (w 0x157c08182af00f2 0x39407785970b86 0xe449881df127e 0x19cc32e86570d8e) (w 0x84c33e40798a0e 0x81c210892f09be 0x23c246834b0616 0x19e40c987c5053a)) (q (w 0x217c24b84990a7a 0x165c2de87fd054a 0x77c49f80e501de 0x195c36380391262) (w 0x99428485070cea 0x157c03c8075023a 0x3bc1bf85970b86 0xe4498893f01ca))) (q (q (w 0x40c06982a50d8e 0x241203cc65703be 0xb9436c41038716 0x1e423f41df8cf2) (w 0x195c4b581a280f3 0x10bc3d189130186 0x72411c868302a2 0xae417b893b080e)) (q (w 0x39407782b7056a 0x123436380391262 0x24fc3e283470326 0x68a0a8c47f10be) (w 0x18c0d3853b0b4a 0x84c217815d039e 0x7c4159892f0f46 0x250c10380c300a6)))) (q (q (q (w 0x54414e808f0542 0xd1c185843b08fe 0x77c0c987c5091a 0x24fc42f84970932) (w 0x54636380391262 0x3bc32b88c30d39 0x1e5449f807901ca 0x24c40a884c70bd6)) (q (w 0x84c11486c70072 0x7ac159893b0d3e 0x3940e882f903ca 0x1e436380391262) (w 0x24fc14e885f02a2 0xc2c18a88ac834f 0xdfc32b41e3861e 0x8a636380391262))) (q (q (w 0x10242a2878d0b2d 0x250c15c84070cae 0x1e449880e501de 0xe442f81e302a2) (w 0x11fc29c893f0d8e 0x54417b81a682a3 0x54649f80e50d8e 0x195c06183070345)) (q (w 0x24c449f82b90542 0x77c03c86c70072 0x165a0d3c47f02a2 0x101c32b8409050a) (w 0x5440ef847f034e 0x24c449f80e501de 0x54603c86c70072 0x184c3ca859708fd))))) (q (q (q (q (w 0x24c407280ef1042 0x77c03c86c70072 0x217c49f81510326 0x1e41fd81a280f3) (w 0x106c32b40798cae 0x7642b982e882a3 0xe2c26184c702d6 0xe2412d416b806a)) (q (w 0x7c40fd81f71272 0x186c08d82fe834f 0xabc158866702d6 0x1ea441082a5055a) (w 0x9042e185bf0abe 0x994339865d00f2 0x19d40d3416b8932 0xcc05380be834f))) (q (q (w 0xbec15b82b51272 0x7dc199403387a6 0x434333803303f6 0x199420d841701de) (w 0x24e2019c265006a 0xc0c15b82b503f6 0xba6333828585fe 0xc1e34481e71271)) (q (w 0x94c12a820b029e 0xcc1bf866c8667 0x1e40b588ff0c36 0x56c217848c8067) (w 0x10ba0b5c7dd101a 0x8641c483cd02ae 0x14c2d1848a8697 0x5ac47a88af0366)))) (q (q (q (w 0x86433a85390696 0xd4332819700f2 0x12f433c826502d7 0x116c48d434b8c66) (w 0x23d433f809303a2 0xe2433b8871017e 0x109c0af801d0fba 0x9341a5858102b2)) (q (w 0xf4c25e86750a72 0x86431982650fea 0xd433280790416 0xdfc1328079018e) (w 0x19c431980330cda 0x18cc1328079068a 0x434174861a803b 0x199449988a101de))) (q (q (w 0xa1430d4093806a 0x43433380ef0216 0x9941a280788217 0x21c21a5c63305d3) (w 0x141e051825502be 0x141c2c0816b018d 0x42c20c81290cfe 0x86410582170cfa)) (q (w 0xcc33c801d0696 0x199403c8539097a 0x19743348675006a 0x18cc13286710ce6) (w 0x19f43d5880a803b 0xd433282650432 0xd1429c807909ee 0x43413280791266)))))) (q (q (q (q (q (w 0xce01c8667055a 0x2ec01b831b010d 0x9340a78121017e 0x82c36d81c90d12) (w 0x64401983d305d2 0x199403c80030016 0x19c40698265006a 0x1602019c0390fba)) (q (w 0xcc05fc7f50ef2 0x7433d80390fba 0x99401a866500f2 0x994063401d8c66) (w 0x7fc33c403380f2 0x19fc40588ab08b6 0xe2433e88710582 0x29c12982190416))) (q (q (w 0x52c0a7815b0cee 0x19d429c867b0066 0x1e401a866504ca 0xe2416082a08067) (w 0x1b6c0e4814f018f 0x19d401982e90416 0xd43328191019e 0xa94150403380f2)) (q (w 0x19940c880cf0066 0x17544124033806a 0xcc319416b9042 0x4d2019c01d0c96) (w 0x1e401987dd022e 0xce00e864b0c66 0x1e2063c0c70545 0x99401a8665017e)))) (q (q (q (w 0x1f72019c0330c66 0x743258033108a 0xd4332863304ca 0x19bc3b8807e803b) (w 0x19e424b82a10186 0x1e6c2af8825098e 0x44420d85bd0b86 0x19ec33081d90716)) (q (w 0x19943ee82b90072 0x7ec1c44033806a 0x46417d807f83ee 0x19d415c80330c36) (w 0xd433280790fba 0x4d60558254817f 0xbf415b838902aa 0x199403c867500fe))) (q (q (w 0x22d433f42ad806a 0xba615289090a86 0x1ea4264845905fe 0xe2c2e185bf0abe) (w 0x186c08e88ff03b2 0x19c405f864b055a 0x19ec330801d015e 0x86433e87dd0072)) (q (w 0x2fe01a866500f2 0x1743d487850375 0x148c30d85fd00fe 0x6e41c4803307ba) (w 0x9b44bf867f1016 0x19f405f825904e2 0x199403c85390432 0x743388675006a))))) (q (q (q (q (w 0x46430d405d8fba 0x942019c3010066 0xadc003826d02aa 0x199403c829d056a) (w 0x1742c08675006a 0x22a202ec7dd0b02 0x1f7401a86650572 0xa840298490817f)) (q (w 0x20942638679092e 0x23fc1c585c30abe 0x199403c807f0c36 0xe433d8675006a) (w 0xd4332829d03a2 0x17405f864b0fba 0x1ea417441b98ce2 0x22c447f867d0b7e))) (q (q (w 0xa140b7817b0c36 0xadc17982f71272 0x2fc32581b9056a 0x19c401a866500f2) (w 0x1743ee80390cf6 0x740578906817f 0xadc15a893904da 0x1e43ee80350cca)) (q (w 0x70421083308373 0xd8410c84ef0056 0x17342af867d08c6 0x170c09484f7016e) (w 0xf7420c89330b7a 0x19cc32e866900f2 0x59c08382a50cc2 0x19e415b82b51272)))) (q (q (q (w 0x1f7401c867b0932 0x2312015c0350cca 0x22c4217849306ae 0x14cc298817508de) (w 0x16406a40b7801e 0x16842b780970ad2 0xf6c1eb86150ff2 0x2dc27b80930a86)) (q (w 0x128433c802b0cfe 0x19d424b8499093e 0x19ec339865d0cd2 0x9b40b3803b0072) (w 0x199415b82b51272 0x41c1528079006a 0x1e543b9402b8fba 0x1d401585450c26))) (q (q (w 0xe433d82a50372 0x41c05f805d0fba 0xae00e86710c96 0x19f402cc2190539) (w 0x19fc1ee84190252 0x192c083802b1172 0x19a401a866500f2 0x7433886730cba)) (q (w 0x2fc3ee80390cf6 0xac15c80328057 0x19c401a8665017e 0x1992015c7dd003a) (w 0x94a019c035011e 0x24e4136805d8152 0xcc03ac2b5056e 0x199403c802b042e))))))) (q (q (q (q (q (q (w 0x1f72015c7dd006a 0x199403c821700ea 0xf740754033806a 0x964138867f12fe) (w 0x41c03c853904a6 0x33404880890c96 0x85c00e8671053e 0xcc01a866500f2)) (q (w 0x227c44840338fba 0xd4c33e407587ba 0x1ea424188910842 0x14e42de85bf0ff6) (w 0x19fc01a866500f2 0xc400d40978932 0x25c20b837b0102 0x6340d685810cf2))) (q (q (w 0x24e41ee818b0352 0x99c138826d0cfe 0xe433d80af00f2 0x44430d80ef0306) (w 0x160200dc0350cca 0x65c3ad825102be 0xbec0d3807f03f6 0x186c32582b90036)) (q (w 0x1e40778111020e 0x1f7433a80350cca 0x2084470807c8037 0xbf415282b90372) (w 0x5bc0b9804d008e 0x96c3e089390336 0xd4332807904a2 0x6c3ee80390cf6)))) (q (q (q (w 0x19c400e802b0066 0xf4c42640318cf2 0xe2430d817b12be 0x1d40d481a70cfe) (w 0x86414a867d05fa 0x19d401a866500f2 0xe433d86790932 0x6c3ee86610062)) (q (w 0x19c400e802b0066 0x57c01484548063 0x1da428f867708b2 0x22c401382528053) (w 0xe2412940478432 0x4d4026c02702aa 0x65c0c6858100eb 0xd433280790062))) (q (q (w 0xc601580330cea 0x63420c80970cf1 0x9b433f893907ba 0x6c018826704e2) (w 0x19ec01581830066 0x199403c87dd0072 0x6e00e8671006a 0x160200ec1590b01)) (q (w 0x20a43eb8021009e 0x12341a38627085e 0x19940c9880d0f8a 0x9ac128402b806a) (w 0xc633a89390712 0xd1c22b87c50861 0x18c1bc8377064a 0x61c0e481cf0366))))) (q (q (q (q (w 0xe405a867a8067 0x85c237830680fb 0x56c12885310416 0x79c0c381c8812f) (w 0x186c04b82750062 0x1b6a04bc15b0706 0x119c26b853104d6 0x1f43ee80970cf6)) (q (w 0x25e01a866506f6 0x1f5c22a80250691 0x2be0ad87df030e 0x25c46f85ab0065) (w 0x1640f3861b03a2 0x61c0ad81c90362 0xce33680350cca 0x6c433d80af08b2))) (q (q (w 0x61c0ad81c90db6 0x199413a826b1272 0x25343374097806a 0x15c429583d0816b) (w 0x2d434085530a9e 0x9412a82650522 0x123403786790042 0x19b430d80590096)) (q (w 0x73c15080b580c6 0x2de0c3813d0286 0x199412d87c11271 0xe41ca40bf806a) (w 0x9c43de853281ab 0x10bc05b40eb8fba 0x6c40d981e700b2 0xd4332818703a2)))) (q (q (q (w 0x1602094c6850066 0x4a40e441a78096 0x61c01984790682 0xd4332845901d6) (w 0x215a019c13d0cf6 0x1b1c02c8715101e 0xd433281b10352 0x35433d86810ff6)) (q (w 0xa72075c6790286 0x19f438a80eb0f26 0x1b1c3ee818700b2 0x6cc3fe80350cca) (w 0x61c02c842f091a 0xd433286c70fba 0x50c4a381b30886 0xd433287dd027a))) (q (q (w 0x13741d2822681d7 0x1784305851f0a42 0x175c3fd86450be6 0x19a438a845b0906) (w 0x19e424c86730cba 0x18042c541298cfa 0x644363883d035b 0x6e601a86650fba)) (q (w 0x199445288d70b01 0x6b412b4285806a 0x61c0c886750712 0x1f7401a86650d8e) (w 0x199446b86c6835b 0xc1425f42ad806a 0x1974338866f0702 0x153c40542e98ce6)))))) (q (q (q (q (q (w 0x120c291849709ee 0x17d43fe88150bf6 0xbc08782e909c6 0x18c035866d0c36) (w 0x1e0c0e68207052a 0x199c2c0801702b2 0x64c33c81910306 0x9643ee80350cca)) (q (w 0x1b1c33f82650c66 0x116c0ea867a805f 0x199429185251016 0x19fc1328259006a) (w 0x248c243410f846e 0x24e408785fb0ff6 0xbc10b82ad029e 0x64c33c81870306))) (q (q (w 0x1b1c3ee80350cca 0x43c3c48676821f 0x64c26d84310d8e 0x43e3ee80350cca) (w 0x52c0ad85cd0661 0x5fc29281ad0bf6 0x9643ee86c708b2 0x8dc27741ad8cfe)) (q (w 0x53c0ad8939085a 0x64c36382190372 0xd433287dd030e 0x9ac0d6810e8373) (w 0x1c540c3814f1272 0x64c363815b0cee 0x136c3ee80350cca 0x6b61ee8670821f)))) (q (q (q (w 0x24e4135867f021e 0xd43328187029e 0x1b1c13286330fba 0xab40d6802e821f) (w 0x1c5413286330cfe 0x10c40e682850cee 0x64c3638191021e 0x136c3ee80350cca)) (q (w 0xbc13a8030805f 0x1f740c386c7021e 0x15fa017c0350cca 0x15441fc867107ba) (w 0xc04077856109ee 0x164c38a894f0366 0x10c419c867708b6 0x19ec132863304b2))) (q (q (w 0x19f4138867f0072 0xa74123820700b2 0x19941338939056e 0xe742ab4031806a) (w 0xabc02d80430cde 0x1ed42d085690aba 0x70c1af844b065e 0xe9c0ec81c1037e)) (q (w 0x14fc0e984c50986 0x1ff43d4855f09c2 0x17f430186050b9a 0x165429080170bf6) (w 0x14c340880b0b02 0x125424b84ad068e 0x110c22d842f091a 0x19fc339865d0cd2))))) (q (q (q (q (w 0x1984061867d033e 0xce42468677101a 0x17ec3fe84df0842 0x1d5440584a70a46) (w 0x23c10382470062 0x99412c829d0542 0x9c433f80390cf6 0x24e415b80590cfa)) (q (w 0x5e01a866504ce 0x19bc1ff834d0bb1 0x13c42d08421072e 0x19f42ae821910d6) (w 0x1a0440584ff0a02 0x19cc32e86690f0e 0x19e40c1819f0cfe 0x13dc01a8665031a))) (q (q (w 0x148c292825f08c6 0xe433d863304b2 0x994138867f094e 0x19bc200864a8063) (w 0x57c14f8581019a 0x224433b8339048e 0x10841a9867d0e2a 0x19ec34084990906)) (q (w 0x62c0c1867f0072 0x199415b818d0cf2 0x17ec3fd8271006a 0x5c01885fd0f52) (w 0x19c2021c2671272 0x10c38e83f90832 0x18143ca830101de 0x6a40d784a70062)))) (q (q (q (w 0x9c433f8265002e 0x19941338939056e 0x202c0944017806a 0x19bc20085908063) (w 0x192c15282a30186 0x19b401a86650582 0xd433287dd030e 0xd1c313842e8087)) (q (w 0x56c0db8747091a 0x19940c381b10392 0x2441e8405b806a 0xa8c0258581065a) (w 0x224c29680350cca 0x19e4021867b09a6 0x56c123824b00b6 0x6dc40b81c90046))) (q (q (w 0x24e414881870362 0x99401a86650466 0x25a021c0170fba 0xd433280af0a52) (w 0x91c05b867a80b7 0x74406a81b303ce 0x16c2178947053a 0x50c0c3829100b2)) (q (w 0x1f7413280350cca 0x160204bc043002e 0x95c057c0890f06 0x19f401781c5021f) (w 0x64429c842d06a6 0x1f7401a86650326 0x67c0ad810e833f 0x199414e829f0322))))))))) (q (q (q (q (q (q (q (w 0x24e413587dd006a 0x19d402180970712 0x10e00b80350cca 0xbe0dc802f0cf9) (w 0x1f7414e8257038a 0x25e01a8665002e 0x6cc0f380b50cf5 0x251c0e781d101aa)) (q (w 0xe240c382a10416 0xd433287dd0cea 0x43e1618938816b 0x10bc05a419f8466) (w 0x91c1c4829100b6 0x99433a82190416 0x1a040cf80170fba 0x16e01a86650086))) (q (q (w 0xa7c04b8191015d 0x1a040cf805b053a 0x199400b87dd0086 0xbc0e44017806a) (w 0x9b43ee817702e2 0x1e0c2c54017802e 0xbe40e4885e805f 0x195a021c6c701ca)) (q (w 0x16e07783f9093a 0x175c32284a70a45 0x11fc0d18351090a 0x96402d871d092e) (w 0x13dc33c82650c66 0xbd403c86810422 0x1b1c42f806101ca 0x16e01a8665002e)))) (q (q (q (w 0x8444a789190a29 0x60c02d867e812f 0x217c132828f0326 0x16e01a8665002e) (w 0x2be216832b08a9 0xd4332805b0085 0x8dc04b4043802e 0x2d613d894680b7)) (q (w 0xbe442f80430502 0x5c36380e505ea 0x217a021c0350cca 0x39417a82f9016a) (w 0xd433280170d8e 0xa3205ac04302e2 0x5c405a828f12ee 0x18417a86810086))) (q (q (w 0x1b1c42f80e500f2 0xd43328265002e 0x17ec12288cc802f 0x116c38a85210ac2) (w 0x19f427b89310cc6 0x18415d82110a16 0x26240f5865f1276 0xd433280790d02)) (q (w 0x10e363885f002e 0x19fc02183390ced 0x8442858431038a 0x7ac32f893b0576) (w 0x1e434089890326 0x18400b80350cca 0xce2021c6c710be 0x142c21880b5838a))))) (q (q (q (q (w 0x197c49d82bb0422 0x1a044c4819303d6 0x5c01a866500f2 0x67e363885f00c2) (w 0x1c54264880109bd 0x90c0cf84d508b6 0x19f432b838b0086 0x64c10884f70a16)) (q (w 0xaec03089310cc6 0x7ac32f893b03a2 0x1a044c481f10c36 0x5c01a866500f2) (w 0x10e33f885f0d8e 0x17d42af82b3098d 0x1b1c42f80611262 0x14743b0419f83a2))) (q (q (w 0x67c26f86571206 0x19f423d84950842 0x84c24b83f901ae 0x153c2a88211040e) (w 0x10c43182a1053a 0x3bc03089310cfe 0x24ec0e882bb01ca 0x7c430d81eb0cbe)) (q (w 0x199403c86811312 0x217c3638017006a 0xfe408186568087 0x10c4c088cf092e) (w 0x7c40f5893b0c36 0x1a044c4865f03a2 0x1e4030893101de 0x1994363885f01ca)))) (q (q (q (w 0x1602021c017006a 0x14ca030c009001e 0x23fa081c50f0766 0x7dc30d838b1236) (w 0xe2433d88b903a2 0x1f5c46e84670fba 0x116401a86650cea 0x67e02180170a6a)) (q (w 0x106c1fa83730cd9 0x17443ca85b9088e 0x1c5426f85f50bee 0x14d422c819f0cee) (w 0x81c02180590cfa 0xd433280170216 0x6b61a8866c833f 0x19e40cf83d302d2))) (q (q (w 0x12c2a784f70922 0x19bc068836d0216 0x102c191864b08f6 0x184061829d0cea) (w 0x199415083f9011e 0x67e00b8103006a 0x56405b41b987ca 0x6ec3ee81d103ce)) (q (w 0x35c06c858105fe 0x5c01a8665019e 0x19ec1c484110086 0x14cc23884750a8e) (w 0x19d421781b90a6a 0xa8414e8059011e 0x10c08180350cca 0x2de0cf8319002e)))))) (q (q (q (q (q (w 0x22e406b807f0239 0xfb43ea87dd05fe 0x2dc2368535066e 0x10c00b8675033e) (w 0xd433282a1053a 0x1eec3ee40b78ce2 0xe240bd898901b3 0xd43328675096a)) (q (w 0x40e0308043002e 0xe240d9821501b1 0x14d4081832308ea 0x10c15080170cea) (w 0x143c0478061053a 0x199405b85530aa2 0x125425b4103806a 0xff42028354833f))) (q (q (w 0x107420c804106fe 0x1e5422e84810906 0x17d42fb855f102a 0x19ec33c871509be) (w 0xc8c1ad84b10956 0x19a433a810b07ca 0x81c33e80170ce6 0x13dc0478061053a)) (q (w 0x154c24b85510a1e 0x10c02c8677016e 0xf4c32580350cca 0x1d2020c6710206) (w 0xd43328675096a 0x252203ac043002e 0x85407541038046 0x19c443781b30bc2)))) (q (q (q (w 0x11c423a867b0712 0xc8c24b853508b2 0xa84067858100ea 0xa742a986770082) (w 0x143c04780610cea 0xd433280b70aa2 0x19d446280170086 0x33c2c0807500c2)) (q (w 0x154c020808f0542 0x19b401a8665016e 0x1fc4af861a8083 0xbfc45c867b01de) (w 0x1f543ee86610072 0x14d41e983370ce2 0x199433a832308da 0x1d60218017006a))) (q (q (w 0x10c4237845311b9 0x1d425a84ab0712 0x154c28784970082 0x23c03080b70aa2) (w 0x5c33a8059053a 0x10601a86650086 0x53c12a83c511b9 0xafc16189390b66)) (q (w 0x10c01a86650082 0x5ec0e44075802e 0x53c075c535016f 0xafc16189390b66) (w 0x10c01a86650082 0x1054338410b802e 0x53c05b41b98f2a 0xafc16189390b66))))) (q (q (q (q (w 0x10c01a86650082 0x137c0dc85f68377 0x6e630d87150212 0x199402780690f8a) (w 0x6fe1e9867d006a 0x71c3bb81ed0371 0xaec3338581037e 0x60433d82c50c96)) (q (w 0x95404588b10cfa 0x16cc0a78251040e 0x199415f82c31272 0xf4c03a8677006a) (w 0x14c42a484f70216 0x10402180170376 0x5c09a804280eb 0x16cc49c814f00ea))) (q (q (w 0x199402082bf0586 0x1c8a020c043006a 0x199445882510416 0x1040218017006a) (w 0x19c44c3801a80eb 0x104085c6810037 0x86410585168303 0xa8c02588168373)) (q (w 0x11dc49c80590377 0x10c02083b50372 0x14c443180350cca 0x1d40c0814f0b02) (w 0xd433280170086 0x6fe0ac81ce80eb 0x6e40a1804d04a1 0x11c29883b508ee)))) (q (q (q (w 0xd4332867500ea 0x1360208043002e 0x11e203ac6db0391 0x24e205bc341016e) (w 0x1d401980b708de 0x944105804d0a4e 0xd43328043002e 0x6e02086810036)) (q (w 0x1e5433880fd12e1 0x1c5433684490ba6 0x8641c4861b0056 0x199433a82530666) (w 0xf4c0218017006a 0xa8a019c0390cce 0xd433289391062 0xf1401940b780c2))) (q (q (w 0x5c153815b0cee 0x52c0ba81810a4e 0x6c021804d08b2 0x1c542f884488037) (w 0x52c10382190cfa 0x24e403a80b70056 0x10c00b80350cca 0x116401a866510c6)) (q (w 0x119c33b853309ee 0xce00b801b0a6a 0x10c00b8103037d 0x2de0dd829c809b) (w 0xdac07ec1b10651 0x6e418d847902b6 0x10401a8665016e 0x10c019804d0b02))))))) (q (q (q (q (q (q (w 0x14cc00b801b0a6a 0x14ca019c0170036 0xcc49c8863002e 0xce00d80350cca) (w 0x53c00b801b01d5 0x160200dc0330086 0x6c0c040338156 0x21c40ab89388037)) (q (w 0x19d401c82b7056a 0x10c00b80350cca 0x13610b805c8083 0x5c01a86650036) (w 0x5c02e401b8086 0xd43328043042e 0x1a0415f810e81d7 0x6060448252821f))) (q (q (w 0x60414d41b98546 0x743ee4181842e 0xd433282b9019e 0x840d3401d8086) (w 0x42e2d9810a834f 0x1f141f984970ac9 0x13bc278842d072e 0x98c08282f08377)) (q (w 0x18541a285630c66 0x199c0dd867d1212 0x24e40e882b510c6 0x19fc20080b70f76) (w 0x30c15280610036 0x19bc029801d0c96 0x3ac12980270b02 0x53c01a86650546)))) (q (q (q (w 0x10c128810b02b6 0x42c0a7810f002e 0x5c01a866504a2 0x1a430d401d8086) (w 0x43e0e881e1038e 0x252a0ddc8130eed 0x1a430d88df0706 0x126c46841bf80c6)) (q (w 0xbc4243848104ba 0x17b42f085630ff6 0x7b430d810911be 0x19cc32e81bf038e) (w 0x59c0de801b0cfe 0x43c01a866d0076 0x1c544078043029e 0x192c33681bb0cf2))) (q (q (w 0xd433288a70cce 0x116c2178043029e 0xcc00d867f0cee 0x53c00b825501d6) (w 0x125c45b40338086 0xc941c187c506f2 0x1f5430d804f0862 0x7b433685810f12)) (q (w 0x18c01081d102f6 0x95401987d70d06 0x3ac00b80350cca 0x1d433d8043029e) (w 0xb141618389029e 0x82c10c82a50cea 0x199400e82970086 0x24bc0e44033806a))))) (q (q (q (q (w 0x3ac030867505a6 0xd433280430416 0x125c24c841e8213 0x1a430d83830d3e) (w 0x13e336810f009e 0x199c02781030b01 0x4f408482b9009f 0x202c34082a5002e)) (q (w 0x6c10c867d0066 0x7410580750cf6 0x3ac01a86650086 0xe2415b804e8213) (w 0x3ac00b86750212 0xcc4058681054a 0x19ec00d82190cfa 0x10c00e820b00ea))) (q (q (w 0xf82027c0350cca 0x19dc0e886790932 0x13c3eb81c70eee 0x81c33f80750cf6) (w 0xcc40586810416 0x10c00e82190cfa 0x13e00d80350cca 0x112422d84350cf5)) (q (w 0x1c5426f85f50ba2 0xe2433b802b036e 0x13c0a5814f02b6 0x5c33a80331016) (w 0x81c075801b0cfe 0x10c00e82190cfa 0x7608580350cca 0x19dc019c45b03fd)))) (q (q (q (w 0xad433d893902ae 0xd43328039056e 0x13e40a582a50086 0xce27c8032809f) (w 0xd433286db1285 0xe43ee801d00c2 0x1fbc332410981d6 0x42e00e8043006a)) (q (w 0x116c33d81098212 0xa72087c01b0cfe 0x59e01a8665003a 0x126444883a9044d) (w 0x25c0d9894e8377 0x6ec3408989037f 0x157c2fd860b0ed2 0x137c2b085f50ffa))) (q (q (w 0x197433486790e2a 0x6c33f80170ce6 0x10c00e80590cfa 0x81c08580350cca) (w 0x43c084867b02ce 0x95405384a68377 0x13142f286450ed2 0x253c1c4849702de)) (q (w 0x19d44c4875503a2 0x16400d867f002e 0xd43328043003a 0x42433d81670216) (w 0x42e33381bb021e 0xbf41e681b30919 0x164221842f002e 0xd43328043003a)))))) (q (q (q (q (q (w 0x42c33381bb0212 0x7400b82fc8217 0x160408181ce8377 0x12541c48053029e) (w 0x10c00b86750056 0xd433282a101d6 0x2ca015c7dd003a 0x172424d80190ace)) (q (w 0x9842e883e10892 0x15842fa82ed04ba 0xac33c871509be 0x81c08582eb05b2) (w 0x43c084867b02ce 0x19cc32e8443085e 0x19f400d867f0482 0x1994021801d00b2))) (q (q (w 0x69c4144019806a 0x3ac02180170fae 0x5c0af81348167 0x42602180190cee) (w 0x42e24b849912a1 0xfd2087c1bb0fb9 0x2244305879b035a 0x43c0df86810802)) (q (w 0x1604067864b0cde 0x82c06180b30212 0x6c33f829d0542 0x6433b867d01d6) (w 0x10c00e80590cf2 0x59e25e80350cca 0x56c03a820b04a1 0xd433280390fba)))) (q (q (q (w 0x160203ac043002e 0x3ac24a810900a6 0x1d433d81670542 0x19dc00e80350cca) (w 0x129c01440538032 0xa602180170146 0x186c26383830cd9 0x199433a81d100fe)) (q (w 0x125c0878043006a 0xa8405987dd0b46 0x108426f85f50abe 0x10c02c867d00a6) (w 0x1d433d829d040e 0x199400e80190cee 0xa412a40a3806a 0x17ec051858102be))) (q (q (w 0x14c21084df0ffa 0x1d433d829d040e 0x19fc00b80190cee 0x16433e80eb0036) (w 0xd43328043003a 0x9541e784548033 0x11ec00b8495085e 0xa8427b855101ae)) (q (w 0x16433e80191016 0x199400d8043003a 0xe240b7817b006a 0x26240df82ff0eaa) (w 0xa7410580170cea 0x16433e80191016 0x1994021801d0036 0x1eea014c4bd006a))))) (q (q (q (w 0x2cc217802b037e 0x18425e80290fba 0xa7410582a101d6 0x16433e80191016) (w 0x1994021801d0036 0x35406c4019806a 0x82c00c867b0072 0x18400e829d0542)) (q (w 0x10c01a866501d6 0x9c04485808033 0x14414c825104a6 0x10c00b80350cca) (w 0x24c338401b8032 0x85c0178252803b 0x19940c88043002e 0x4d2014c019006a))) (w 0x5c014858102b2 0x19943ee81910086 0x14c019006a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,1515550),(12,1392670),(13,1269790),(14,55615199910757308737765405),(15,109412682498185),(20,1572894),(24,343045836833097821368627915873064537374750),(25,309521584070648513799190446118),(26,59),(28,1974465),(32,76171514204247570743877662),(33,1490974),(35,1094477526137757831),(38,102816686727315),(39,477901983070909114440150245406),(42,129758144512204),(43,1135039060446134318),(44,1094478076094898346),(45,5132063722038993922395282962063532),(46,101167352135827),(47,1067447679351627914),(56,11678122127),(57,1026919683100868776),(59,8486475166888049688710),(60,1491069),(61,9187564022332975931565),(62,106108308545566),(63,68915893003520062491336849),(67,116560246309013),(70,76473708765689468830515373),(71,103366643761299),(75,626472622208523650349258932396),(77,534854176828936409132123234440),(78,6936818046562217574567),(80,846779546229465235),(87,1053969871388590215),(90,614090803558139166988571074728),(91,6899884020519922909323),(94,58337607596431973335433262),(95,579414275845580450235606695966),(99,68915671624569631903293594),(100,1067456478330634413),(114,12550848672),(118,68915893012529460567990440),(123,95667310641286),(126,851276548451647627),(129,101167351849095),(133,614091406434421783192476147742),(146,1121530463808970936),(147,10994520702001000833034),(148,4908922517805486298066573116915742),(150,873790146729820294),(151,873792345753075846),(152,873796743799586950),(153,124804368777350),(154,101167352037511),(155,873791246241448070),(156,873793445264703622),(157,873797843311214726),(164,107214464712872),(166,14610325769466728251436),(168,1585367130567213088),(176,8523413684433464967302),(177,1035923583082487942),(178,1035927981128999046),(180,29319808829433623911571482),(181,37783101309053563100954672),(190,29319808793404826892607514),(192,6936818046012461760659),(194,194621209362531),(199,133605830836371),(204,74054860457265503704383520),(205,1053937981860438154),(206,1053944578930204810),(207,72544293951494368339001514),(209,1491034),(210,309521584107469916310260129817),(220,6899911046516069187731),(223,626472622208523650349258932401),(237,123616834470152191827386402),(238,1121502422705299616),(239,15704965226),(241,1135039063264878779),(256,134702725243019),(260,846779546028163211),(264,9335151511563211866284),(271,837769598330101906),(272,8929070911221921120426),(273,8929061902373466046630),(276,12214476879),(282,76473413397078220452782240),(284,1062978716488294539),(295,70729097265498520043225259),(301,70729281732942006387622062),(306,1515673),(315,9298244509318241452204),(321,1121523865061171353),(324,1116998273120755879),(325,1116998273120780440),(327,1116994424628682904),(329,73450729886136926427553966),(339,75264635363083714307678375),(362,828762948898177171),(363,12886392922),(366,837769598330044584),(367,98967724851368),(368,5111781311830583955540573393682601),(392,68613661539609205741576364),(398,1121502422369714342),(403,76171477310752275358351477),(404,96768768655499),(406,126457260597382),(412,9150666051479267508390),(413,1085473625686335657),(414,132505715417264),(415,16174817440),(417,7158142941701373878410),(418,101167352135833),(423,1026919682765324456),(425,76171477315281164759933111),(428,309521584107469918509283385369),(433,114912589840528),(435,129207784546474),(439,1058470169796796554),(440,1139543211641372845),(442,12322906976431257542726),(446,124806650757288),(450,2535600816102142132265419658395682),(451,36574286124867380446691360),(452,8412557571359201657000),(455,564559297457987292910505246854),(457,130303873360038),(461,819754099772031030),(463,16308920494),(465,869297544769167533),(469,9187573055923462799573),(471,9298276039463032750258),(472,564558995558641344821335548071),(479,127006881423459),(480,1099011914909556887),(486,9298240006267967209642),(490,792729752825897095),(492,1139544860908757171),(495,7121289990348647784615),(497,1049444828667314345),(499,1026940025743884441),(501,75264635363083714307678358),(507,1040432130579177622),(513,1044962122311000233),(515,12215091228),(517,9335079443521531822237),(521,16913244316),(530,125903880405126),(531,100616656593031),(532,7121285487298574753916),(534,15705358563),(535,16242229475),(536,16242262243),(537,136355885326525),(538,9150670557827942441133),(546,869298094524981417),(559,36574175493945280184918033),(560,1121502422705234089),(562,129207784259722),(564,70730536080009972552138919),(571,1135041812513890484),(572,1080992019110232232),(573,914334090999971996),(574,1117024664621220008),(575,1491022),(583,8412584591307564245134),(593,69823878667341090608521391),(603,1080994218401956012),(604,1135037413930541228),(605,1116991675178483832),(608,869287647553724561),(613,1089974476131958952),(615,58639691477384140665700490),(618,15436529766),(620,7158129430351393734795),(633,13355924648408021327914),(637,13872496542763753201720),(638,869289846577012881),(642,869295345141883040),(646,1103483076057931942),(652,1135043461982617780),(667,8670843516337842946223),(682,72846193301957052991029393),(687,3481969),(697,14647165183078376472610),(698,1630397080600928354),(699,1085473625619234989),(700,3350827),(701,9298276039463033012434),(702,846779546028261515),(704,80273610948638),(705,8929034874177625145458),(706,869295895300276381),(710,1080944184179867760),(715,12987016787981905813536),(716,1117019161626460249),(717,1053922586415644778),(718,1139544862318100653),(723,1139544860908855483),(724,1121529913046163637),(726,114852565094403134571905113),(728,2974031),(733,29319698112943135964528654),(738,101167352135815),(739,1085489020191482032),(742,3383655),(750,136904701657289),(753,623996742240588306150480822446),(755,7158160953349493571718),(756,6936818042713121456274),(759,1670904189016703036),(764,8633918497494601515146),(768,96768768532615),(771,977397129965658290),(772,626472622171585122908373622984),(774,1121523315976634537),(775,37783212016548400826384464),(779,74962256293719262832951494),(782,133605831188693),(789,9298240006267967611082),(794,684627416971264024),(799,106115020226720),(800,1116976276981891161),(802,3449209),(804,1117024659184681049),(810,16912711773),(811,1491040),(813,1139547611231781052),(815,1139516820946280621),(821,1026942225236975816),(834,1121530462130938039),(838,837749804301860922),(839,864771402066083904),(841,80273610948686),(842,80273610948698),(843,80273610948704),(845,864790096045736000),(848,810743601982406702),(849,1135006073687965820),(852,41210997066852412905024768521708699798),(866,9335169526511208620205),(867,1573046),(874,614091105752709613889171071176),(906,1089999759597133854),(907,623997044324487282064988283088),(908,1139547611231781084),(910,1139540462862344379),(912,824254399454986286),(913,76171514204269013099806900),(914,1134987379708313724),(928,1697919189174255696),(930,783720353071489158),(938,9335169527061300076717),(941,8486331036855090659496),(943,69518842983037269615321177),(947,36574286124865180886564896),(950,824256599686439062),(951,15839617219),(956,828762948495417479),(959,8965991420966902775942),(960,702614870398582801),(961,100617260753031),(963,139104596893867),(964,1044962122311065775),(966,3121505),(968,623996741945458426917663637672),(970,3514721),(971,1085473625417785504),(972,309519165923766794971811274812),(973,3383643),(975,16980418780),(977,100065357152390),(978,869298093920985248),(979,1139516820342284448),(980,3416445),(982,9187573042176412975271),(983,5111783787408652626005325860470984),(985,9298028306845622304814),(987,106115489013809),(988,16980418748),(989,7158129430352400441490),(990,119309361143974),(991,1139547611231617208),(992,869297544769192109),(993,103366643826827),(994,1062978718233223343),(995,1085473625686343855),(996,1139547611231699122),(998,3383631),(999,837768498281513018),(1000,873796744135131270),(1001,1085473625686253728),(1002,1044962120432017583),(1004,12483674158),(1005,1523886),(1006,1573038),(1007,15503745190),(1010,9297942706013082640430),(1011,16309330130),(1012,74962293209726508034556072),(1014,869295345141883022),(1016,869297544702107818),(1017,16711983288),(1019,102816753819818),(1021,3383659),(1022,3383667),(1023,34156139382775536759210026),(1025,102816753819802),(1026,58035339234529919429312576),(1027,72542670448848202592682128),(1029,1135043453391888414),(1032,129207784136843),(1033,129207784038539),(1034,3481963),(1035,103915594293390),(1036,96218677321870),(1040,14020088508102268911676),(1041,8707854100274663620672),(1042,13577366650333239574576),(1043,73450729886136376067539078),(1044,1040432681274695830),(1045,9150449853405299318936),(1046,9187577558973266985127),(1047,7158124910807975280774),(1048,72844938756707061037490322),(1049,75264635363109006095352008),(1050,1058442130840731787),(1051,8486326530506415587462),(1053,74960522106096258303393944),(1054,1094477526070509718),(1055,8966176068551893532811),(1056,869297544030929050),(1057,3023201),(1058,869297544769020057),(1059,111225787599529900205940815),(1060,136905573990569),(1062,1121523865061171383),(1063,1094498968359362743),(1064,828762948898046099),(1065,12765709898993713274909),(1066,1085497268139204777),(1067,13356005721448725102666),(1068,869298094524833945),(1069,104576031414278396255133725),(1070,76171219020335037466517712),(1071,1491118),(1072,32342381650910976496230442),(1073,134702725243050),(1074,299615645461932312132019552281),(1076,13577348635934797078569),(1077,1099011914909311159),(1078,1139516820879220912),(1079,13577312604388730871887),(1080,5111783787408652626005323712725159),(1082,34156139369260889183813712),(1084,1085473625686343849),(1085,1121523865061089449),(1086,13577312604388260962352),(1087,564558995521729838427049132200),(1088,1121529911972389045),(1089,1121529913046130869),(1092,240188175867049786649616834577),(1093,3579082724901046706193),(1094,8966180598543021744322),(1095,1139544860371943580),(1097,132506990485680),(1100,139104530219221),(1101,1139544311555596466),(1102,15369437304),(1105,534854176828931903333271257224),(1107,1139516821147566234),(1108,846779545692643467),(1109,1058449279075721355),(1111,1058452027854921882),(1112,1094477526137757862),(1116,1121502422705299632),(1122,1121521666105114818),(1123,76171514204260216671240372),(1124,129207986045132),(1129,9335174031210079281335),(1130,842273746773524627),(1131,102816619479187),(1132,1121530462130856117),(1134,1121523315305275561),(1135,13577312602188029493265),(1137,15772459234),(1138,127558852821209),(1140,8966176069101918019757),(1143,7121276478999942758446),(1144,1094478076094898330),(1145,1121529911972421813),(1146,869297544769175725),(1148,34156139369260888915304480),(1152,1103484725191131290),(1154,34156139337732942207516704),(1156,14020088512500852293692),(1157,121509726724252),(1158,16175112368),(1163,34155733468823776722681870),(1165,1589832797848731696),(1166,34155991763778151360233489),(1167,73449401725068866288173190),(1168,1139547609419415733),(1171,101716571013289),(1173,1085496717980573866),(1174,8412584591307564245127),(1175,564559297937638673671957897362),(1176,16107618416),(1177,37783211944479808718897181),(1178,614091105974070521880817033383),(1179,8412526042313250930856),(1180,98967590600734),(1183,1523894),(1185,7158183480145401471146),(1186,7158183480145401471149),(1191,9335169527061367193780),(1193,32342344752912628822712334),(1195,1139539913509019818),(1197,833262149740863630),(1198,131947905556497),(1200,6420169582762187407393),(1203,36574175471427282584936465),(1204,282281160255261575416230772770),(1207,9187505475537685807239),(1209,12214550575),(1210,8486321992267675230262),(1212,117112015749264),(1213,1058470170803527855),(1214,134705611301043),(1216,1139547610761617589),(1217,9335174003719671251113),(1218,1121502421899878560),(1220,1139516821147680944),(1221,1121528814205984944),(1223,129205301256267),(1224,12765628834750780792858),(1225,1121523315976249510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872411 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x942015c79104ed 0x1742c0402f82b6 0x1eb41e9801c80a7 0x199402180171162) (w 0x6c14f401d806a 0x14a00dc0350cca 0x6ac15a893902aa 0x5c01a86650036)) (q (w 0x94401480190086 0xce200dc043002e 0x19fc094867702be 0x262445c86811016) (w 0xe2445781a90862 0x19ec0c180170cea 0xa6414a80290072 0x160410c867d0032))) (q (q (w 0x1994021801b042e 0x5c09a4053806a 0x14c10b858102aa 0x10c01a86650036) (w 0x9540ab83888037 0x1f4014405384a6 0x19f4027825080c3 0xaec49c868105c2)) (q (w 0x10c00b829f04b6 0x1440c581910052 0x199400d81970cf2 0x13e28d8019006a) (w 0x10c01a86650432 0x19dc018868080eb 0x5c0b781571312 0xe433d81830086)))) (q (q (q (w 0x199400d81970052 0x19f428d8019006a 0x1c543ff403180ea 0xe433d818308b6) (w 0x6c0cb86790052 0x18400c80350cca 0x115a030c0750cda 0x9540308677079e)) (q (w 0xa541c4810b0062 0x19ec00b86750416 0x19e40c580290072 0x1d421880430a36) (w 0xd4332801b032e 0x2132018c04f0032 0xe240bd816f0f7a 0x20b2027c29f1172))) (q (q (w 0x1040ab801d09ee 0x94405f864b0d02 0xa9414a82b90576 0x144018867f009e) (w 0x6c0cb81910316 0x10c00c80290072 0x19d401a8665002e 0x10643c68908802f)) (q (w 0x6e391884c8033 0x11dc29a401d88e6 0x17bc26f40298a62 0x1fdc493837c8063) (w 0x9ac13a837c8083 0x1d6480886a80c3 0x190c00680110c69 0x166a03ec643000e))))) (q (q (q (q (w 0x1d2c008800d000e 0x9cc0a782548127 0x23e0c3808e8147 0x2ce0088007025d) (w 0x9b405fc37d075d 0x133429840d584e2 0x1a3206cc2fd0a9e 0x1c097829d006a)) (q (w 0x1cc0a48011001a 0x21e406c84410a22 0x1f3a06cc2fd03f2 0xb3415d80eb806a) (w 0x2152084c0d90592 0x36423985310a92 0xaec16e40d98212 0xa0413d84b304e2))) (q (q (w 0xa7416e410981b2 0x52409782710212 0x1cc0068011000e 0x9ec14084b3087e) (w 0xaec14e410981b2 0x9c4171839a8217 0x43e06c827b0502 0x24da094c2bb0a9d)) (q (w 0x1a840f98135921a 0x364140827b021e 0x134c294859c821f 0x43c16681f901b2) (w 0x1c34b40d98212 0x52084c00d0022 0x1cfc084410f801a 0x59e16482fe8213)))) (q (q (q (w 0x226a0d3c0110b05 0x6344ab41ab8426 0x6ee0d881c8835b 0x8ec10080a10259) (w 0x8dc1288253004e 0xb6c00b41c18462 0x71e17380168387 0x74e220843d0a5d)) (q (w 0x7220eac1f10601 0x15ea0ecc29d048e 0x786187830d062e 0x20aa0fbc21909e1) (w 0x56c1c941ff8286 0x13e42808968842b 0x9062d68416844f 0x106a05bc191016d))) (q (q (w 0x54c4c9424387f6 0x5362b9814c848b 0x216212ec16f02c9 0x90a12fc2c704f2) (w 0x8ac3e342438716 0x140c2a8422b845a 0x6a40d9849084c3 0x9e61c6855484c7)) (q (w 0x20a412883290685 0x8c4438428182b6 0x8cc2a74285905a 0xca42674297846e) (w 0x8b411982508537 0x88e0a78222855b 0xa6a157c05f01d1 0x22a2159c00902b2)))))) (q (q (q (q (q (w 0x4b412b42d38322 0x5240088007001a 0x12bc24842dd8712 0x6dc0d8898a85c3) (w 0xb860c682e085c7 0x2574314837f0c5d 0x10c17286e085d3 0x6a4420404380f2)) (q (w 0x80400642eb91ea 0xbb623784548403 0xbc606f80d7053d 0xbd60c381e70395) (w 0x2ca17bc18d1255 0x342059c149001a 0x3217cc011001a 0xb7217dc7c30586))) (q (q (w 0x322139c27304d2 0x7042a740c98586 0x9cc12941c1857e 0x93e127829c84e7) (w 0xdc20d3c74f034d 0x75c43e43058586 0xc1e096825083af 0x1e7a197c007001a)) (q (w 0xcc618f83210822 0x75c199c8430b2d 0xdfc48d859683af 0xd0e1dd8086866f) (w 0xd2603980b30545 0xd2e05982f90545 0x113a1a6c4670a69 0xa821aac30f0612)))) (q (q (q (w 0xe243ad418b8316 0xd2e039834a86af 0x43a0c5c2c10315 0xcba087c0070022) (w 0x4c4183432f80e6 0xd6e16188e8860f 0xd12139c21904e5 0x4ba134c269041e)) (q (w 0xd7e14e87c30b8a 0x20c000856d0195 0x20e47482728003 0x32e39484990e55) (w 0x3400380110b19 0xd864be882c84e7 0x216a1b5c0f50ca5 0x33c347437187fa))) (q (q (w 0xde60d480b286e7 0x1862046c2cd0119 0x93a07fc0f501fe 0xdee0fe81f900e6) (w 0x2ee1e583bd0175 0xcba05fc073017d 0xd12197c1490022 0x186a1c1c0a71146)) (q (w 0x15a07fc0ff0f02 0xaec19f838d838e 0xcfe3ed826505fe 0x187c03389530d61) (w 0x1acc35786bb0c9a 0xcfc08d8017038e 0x1f7413287db108a 0xdf4471834a867f))))) (q (q (q (q (w 0xe6e15a82b7072b 0x6360c6847b04c5 0xe521cec11b0981 0xbf41a2820b031a) (w 0xcfc3ed88450736 0x6363ee885f04de 0xf9c1b1831b0705 0x12541b384d70616)) (q (w 0x262417e8295079a 0x5bc0ba8173085e 0xd1412a83f70432 0xe740a0813d014e) (w 0x6343ed826f108a 0x6363ee833f10be 0xcfe08080fb0c79 0xd8e08081130c65))) (q (q (w 0x1a521b3c8e50c19 0xe0e008800d000e 0xe5607d80f50c61 0xe5431981070c95) (w 0x9ce3a68272872b 0x1bea1c1c7310705 0x35c2a9439b87ba 0xe961358920873b)) (q (w 0x1ee41c480b30215 0x43e316810e874f 0x18ea1d4c45b0e11 0x4644c2439b8736) (w 0x9b43cb41fb83f6 0x39c1dc8098876b 0x2274039409981c6 0x2360a1808c81c7)))) (q (q (q (w 0x103a073c2b711d1 0x46427e43b986d2 0x35613380d48777 0xf5e05480ab0265) (w 0x9c43f9807b06ad 0x96e105825a80f7 0x11e418d8341118d 0x9c43ad820b0036)) (q (w 0x9b409f801c8037 0x1cc0038836803b 0x524003838e8683 0xf043df4149801a) (w 0x259c31143578a06 0xe3e37d86f30dee 0x94c12a816f0711 0xf0615d87b91312))) (q (q (w 0x9da1a0c26d0681 0x9de09e81fd08d6 0x2142101c1b30405 0x2ac3e8409f813e) (w 0x65c18343db84a2 0xf96410873687c3 0x1f4a1c7c38f0c75 0x33c0c543e78596)) (q (w 0x80622082008317 0x2321b3c46f06cd 0x22c050408d81b2 0x1d610580748143) (w 0x1fa200ec0d90039 0x41c0d243ed921a 0x4ae0958226820f 0xa120a6c4370299))))))) (q (q (q (q (q (q (w 0x10e409541a58fe6 0x13e175804e8257 0xf82113c31b12f1 0x116c48e428583c6) (w 0x188c088863a87c3 0x59e13381668223 0xaec3dc83410781 0xfde18684ec8683)) (q (w 0x16418081a9074d 0xce21d3c1670576 0xf8437643ff82b6 0xd437b86f30c46) (w 0x64c0f189428803 0x105627c8932880b 0x1f6415a82b70d41 0xae01583ec882f))) (q (q (w 0x4d205ec4170179 0xed405e81f30c7e 0x4d616587a4817b 0x864216825b075d) (w 0x13e4211803087db 0x88e09f82228063 0xb2e16581e505f9 0x105e13681eb0501)) (q (w 0x15ea20ec2670b09 0x116c47c441f8c3a 0x1bdc1f086f2886f 0x9b449b43e18df6) (w 0x111e0f583028873 0x10060e881f10801 0xe9a225c65f00e5 0xc0417f81bf04da)))) (q (q (q (w 0xa720dfc1670576 0x2ca229c251038a 0xe24229445d830e 0xe6c08883e088c7) (w 0x8e437a41118c46 0x11b60a7832887c3 0x199a02ec21b00b9 0xeba19fc33f06c6)) (q (w 0x86441f842d00ea 0x4cc1a9830680eb 0x256c458436383c2 0xb0c02582f9029e) (w 0x64402c82a3057e 0x9941a242f98432 0xdca1d7c3dd0c7a 0x199c07a8653019a))) (q (q (w 0xa7c10b812e86e7 0xdac33344718542 0x11e610b82a286d7 0x40432544878326) (w 0x1602086c36b021a 0x4341b980cd0202 0x2e609080b886d7 0x11b2191c6090645)) (q (w 0x53c0e4437383de 0x10d2249c1ef08db 0x82423844358952 0xf6611883d88413) (w 0x1b8a03ac07506c5 0xdaa238c0350386 0x103a086c10d019e 0xd4c023436b8c3a))))) (q (q (q (q (w 0x73c0bb845c8937 0x86c0c7445d839a 0x10f421f84d0831f 0x15ec335862a8437) (w 0x1f9435f449d8c3a 0x12864b782fe893f 0xee21f2c3e50e69 0x4043814227844e)) (q (w 0x1e6c4c841018cde 0x18f40788666894f 0x3e431840f18ca6 0x1c2c089864681f3) (w 0x12b621d88c88227 0xc6e18c831b081d 0x2234215836d06d5 0x12be1b485c686d7))) (q (q (w 0xee220fc421083d 0x2f21dcc7170756 0xda436a44b5838e 0x187418887c6897b) (w 0x12bc05e840f01be 0x71c3ec81f3086a 0x98c25744bf8826 0x22c03b426386ca)) (q (w 0xc941df4005800a 0x157c1ba8481108e 0x182c30887cd0ff6 0xd44410849906fe) (w 0x22e0e9883280ef 0x111a079c0f301f1 0x97c09a837d04fe 0xd4442b40f9822e)))) (q (q (q (w 0x9541b08252822f 0x44c3a1425f84e2 0x1e1c0dd854e8227 0xdf412b84e7042a) (w 0x29c051815b07fe 0x113a0ddc18d04d2 0x10ec21e87e70792 0xdd6252889286c3)) (q (w 0x10ac1b688990821 0xc6448543bf911a 0x1306285837c888f 0x1302002c005043d) (w 0x1542a781fd03f2 0x94a02ac4a506ea 0x9bc13480a30896 0x15420540a3814e))) (q (q (w 0x156167840d095a 0xffa0eac11903a9 0x178a0fec42b082e 0x192a10fc86b0432) (w 0x3c40798633020a 0x103c18f871681e3 0x3ce18d83b307de 0x416109818700e5)) (q (w 0x35c06f82f10542 0xdd61c0888884d3 0x199431186ed06a2 0x11ac13486e90dea) (w 0xfe4113821b10ba 0xb4c48f440b81de 0x74e0e983b88857 0x264401e80650001)))))) (q (q (q (q (q (w 0x1f343cd837707e2 0xd441c0841b0b7a 0xa84082829e8003 0x7fc0c88040807b) (w 0x2a4053835306c6 0x56c3c182571162 0x19636380418432 0x86c38b410588e2)) (q (w 0xf52082c227020a 0x4bc3dd421b82ba 0x192113c0cf019a 0x10ac16084b91316) (w 0x4140fa821b044e 0x1c0a082c41308e2 0x4143ee421b8386 0x89e3bf85f8820b))) (q (q (w 0x57e0af80ab1079 0x23c402880cd025d 0xda4079435380b2 0x74c1d983e9081e) (w 0x74e16c86b081e7 0xc6c207831f0979 0x41416cc42d0c3a 0x4541ba800086c7)) (q (w 0x1bb425781f50c46 0x1b943718351081e 0xfe434586e90dea 0x187420980d3006a) (w 0x20ba000c105085a 0x1c008800d00de 0x12bc0f781e903ea 0x42d4840f063e)))) (q (q (q (w 0xd8c082842d0c3a 0x4d2000c21b0fba 0x9dc05f83bb0816 0x13c421683ab0456) (w 0xeb41db861d0766 0x7cc48684af081e 0x43ed8007806a 0x84c05f40118826)) (q (w 0x23c414740bf849e 0x7e41f388f501ae 0x9dc0c68361017e 0x4416c80d38572) (w 0x462098001000e 0x103c18f837b095d 0x1f6c15c85a9020b 0x44079842d0c3a))) (q (q (w 0x1e0008413000e 0x7cc008c2690601 0x34e15c827701a6 0x4560f984af081d) (w 0x45435883ed12e5 0x1cc4069842d0c3a 0x401a80070dd6 0x45408240d38826)) (q (w 0x3cc216861d0b52 0x1c37582b901a6 0x620980350002 0x45c29f88690255) (w 0x1e6c2af88150c16 0x1e641f882ab0b6e 0x211a003c49906a2 0x1e542f0860b0482))))) (q (q (q (q (w 0xdfc24c85db0ff6 0x34c20f811681a7 0x1bec00383970dda 0x1bd437e86e30dee) (w 0x1e22183f90dd2 0xb4c21580cd0265 0x1e032800681e7 0x7dc0ab83cb1079)) (q (w 0x400387dc80cb 0xbbc4124007806a 0x1fec3ca85e10b2e 0x1782082c37f0bb6) (w 0x49c412803f094e 0x6142e5857903b6 0xaa40828857090a 0x1dc24c837f0556))) (q (q (w 0x1b8c37b86ed06a2 0x1ba437a86ef0dfa 0xfe0de84430d16 0x11bc0e7818706f9) (w 0x5741e884550042 0x25409941058656 0x139c49383cf0322 0x11bc424853508aa)) (q (w 0x384160837d02a6 0x23cc08280f301b6 0x1ca40658482812b 0x44c2cb40cb8e5a) (w 0x32c43087430eae 0x1e6c13e88150b7a 0x61c1f9837d0b6e 0xa7c14e80c30306)))) (q (q (q (w 0xb041be40cb8842 0x212429980cb057a 0x2541cb84eb09ca 0x54c176409587f2) (w 0x61c02c86c68197 0x23cc065837d0582 0xfc04a83bd0786 0x115a04ac3f909b6)) (q (w 0xa72065c32b02ba 0x10ac3bf80cd025e 0x9141a440e185a6 0x32c07080db0582) (w 0x18742d4840f063e 0x136c1fc803f012a 0x104c0038001006a 0x55c12840078fba))) (q (q (w 0xd4a01fc21900c2 0x62c006409582be 0xb5c02081d281e7 0xcca020c7030dd6) (w 0x115422c886f0202 0x416070832b02ba 0x1fec0e484210ae9 0x182c0e88153048a)) (q (w 0xb041f2816b0706 0x126408282a5057a 0x41639b837f0e6a 0x414358810103ad) (w 0x1cdc24c80410e5e 0x1cf437587030e6a 0xd41fc80070e4e 0x49a003c0010826)))))))) (q (q (q (q (q (q (q (w 0xe842bc868d0076 0x18742bd80cb0b96 0x121421081850342 0x126403b80d310ae) (w 0x1bdc37d86ed06a2 0xfe437486f50dfa 0xee0de844309b6 0x115423e81eb07c5)) (q (w 0xae4070832b02ba 0xd4c42f403b8076 0xc6c01d87db0572 0x104c00380350002) (w 0x5dc14780be8083 0xbaa05fc30105fe 0x35c150819b051e 0x57c0c68361017e))) (q (q (w 0x1f6c15c80410006 0x104c01a831b0076 0x250a01dc0070002 0x11f424181eb0306) (w 0x57406580af0842 0x1ac2020c2b901c2 0x34c02080af838e 0x1cec24c831b0e5e)) (q (w 0x1cf437587350e6e 0xd41fc803b0e4e 0xee00380010826 0x19940ea888b0c45) (w 0x1061a88077054a 0x10402b82e70cc9 0x1bd437e86f70dda 0x4d425040418dd2)))) (q (q (q (w 0x3841b0803d01ae 0xe3401ec2b908c2 0x2ba020c3f90082 0xec02086eb007a) (w 0x42098035000e 0x157c42386ec800f 0xd4422d83f10b6e 0x1bf437b86fb0de6)) (q (w 0xee1fc86e90dea 0xf6216849b0d8d 0x36c06f807501c9 0xec1d0803d01c2) (w 0x104c000857b072e 0x1c216861d006a 0x126c021403d8fba 0x10615c842d01c2))) (q (q (w 0xf4020821f0085 0x420980350076 0x10b430e857b072e 0x21ac0d1403b800e) (w 0x1cbc1bf860f09ee 0x1cec399849908b6 0x1cf437587350e6e 0xd41fc803b0e4e)) (q (w 0xee003842d0002 0x1f3c23080df0a09 0x220c0e387d90596 0x10b4238893f04e2) (w 0xa8c0c8812e807b 0x8643c1835301b6 0xf4363818f0fba 0x10b401a84130076))))) (q (q (q (q (w 0x24b40084041800e 0xe3415c80e108c2 0x16a4207831f0082 0x42098035007a) (w 0xec003842d0c3a 0x13c411580048003 0xeb41db83b3097e 0x12bc207831b06d6)) (q (w 0x16000847103e6 0xc1a003c0790df9 0x8e412c805d0566 0x3ec24b840110ca) (w 0x3e41cd863b10ea 0xdfc22d80070cca 0xdac376849d0de6 0x1437b84710636))) (q (q (w 0x1bc4000841307f2 0x1f6c01a86fb0dd2 0xdb41b287c4800b 0x24bc15c8942800f) (w 0x13c4109821d0d8e 0x12b41d683b703ee 0x104c0c98007081e 0x217c008c0050002)) (q (w 0xc7c190840e8077 0xeb41db81f6807b 0x39c06a835e8083 0x7dc1d087dd0572) (w 0xec10c80410bc6 0x104c002801106d6 0xedc04540058002 0xf418d840f118a)))) (q (q (q (w 0x122c03082928023 0xd941b684af04c6 0x134142403b800e 0x12441708061008e) (w 0xdb41b2803b0916 0x142388041081e 0xee021800106d6 0xf63e380df0969)) (q (w 0x124412f819507ad 0x441b683650916 0x71c3ec82cb007a 0xae41af401184e2) (w 0x9c402e80110432 0x141b580430076 0x1dfa000c0010826 0x116c19b40058652))) (q (q (w 0xaec2f4810a8023 0xf61d084e90077 0x84c0f281eb0695 0x1ee40c9810b1286) (w 0xdb424540758576 0x1de44c841106ca 0x250c10981eb00e5 0xaec3dc81930216)) (q (w 0x6ac244829680f3 0x5f41a881de8117 0x195c06280750452 0x68c42f847f002e) (w 0x3bc3638001080e 0x222a03ac93f01ca 0x1b6431080af86a2 0x195c45382e50326)))))) (q (q (q (q (q (w 0x68c42f847f002e 0x39403a80d70232 0x24fc00083f90d8e 0x23c4028805880eb) (w 0xbc14b834a817f 0x17409c40d383d2 0x7041a582fb0522 0x57c23580d3031a)) (q (w 0x864257832309a2 0x1761b683690082 0x20f41e783d70c2d 0x192069c15b05f2) (w 0x8643e182fb0a96 0x35610c86a880cb 0x89c06a80a901a1 0x6ec06981c100ca))) (q (q (w 0xdb4223833102be 0x342032c0410822 0x21ac21988f1017e 0x174032842d031e) (w 0x419884470822 0x17603a84710082 0x11c0cd818d03fd 0xd4c02c80bf0f06)) (q (w 0x11c410c805d058a 0x209a02ec0750002 0xd2c1eb883d02aa 0x1c24881c1032e) (w 0xefc208836d06ca 0xd6c020833100ee 0xa42003c00100ea 0x20f404181550116)))) (q (q (q (w 0xd4c02c80ab008e 0x1c20682c5095a 0x1d4000805d08e2 0x194416781d4808f) (w 0x10642de879b06e2 0x28c31d839b01f6 0x71c44587d90c46 0xfe41a886ed0cca)) (q (w 0xa6a02ec6e90de2 0x7cc36289350622 0x52c14d4065894a 0x1324224825903a2) (w 0x1bdc1bf845b10ca 0xefc21086f300ca 0x16f42e686e900ee 0xe6c20c85c30abe))) (q (q (w 0x1f64051863b01f6 0x199437886fb038e 0x1bac02e86f50dda 0xd403a80470002) (w 0x1edc1c7406587f2 0xb3c0fe81d50222 0x1f64051806500aa 0x17437a86ed038e)) (q (w 0x401a86f10dd6 0xf4202ac075008e 0x9bc216844d07de 0x134054818f11aa) (w 0x223c223803b007a 0xf615d80410432 0xbc40df83b5074d 0x8640008047007a))))) (q (q (q (q (w 0xd0201ec07500aa 0x2541a981670156 0x39c0c9800705e2 0x86415d810b007a) (w 0x1d4000804700aa 0xb0c01f837c800f 0x57c09980bf057e 0x140c0fb83a111a6)) (q (w 0x18430387be807b 0x7dc01e842d06b6 0xf628188d30432 0xd5c1eb82390859) (w 0x1f3c1f5841703d6 0x71c16482cd0fb2 0x1a14462836d0cb6 0x1bc4238827101b2))) (q (q (w 0x1d40038503007a 0x1e8a000c0350002 0x3c00986e7109e 0x41878009061a) (w 0x1e0c2f34001806a 0x1fdc129400784ae 0x952004c2dd0712 0x26004814f124e)) (q (w 0x3610088d90019 0x53c43d817b0651 0x840e7400d801a 0xf610b824d0262) (w 0xfda01fc0fd0af9 0x8c0b24041861e 0x64c23d84948047 0x9ac2868532808f)))) (q (q (q (w 0x176218845680ab 0x1362030c3450239 0x64c40c400b8016 0x1d61bf85ba80cb) (w 0x1a6c047806f102d 0x564096804d04d6 0x53c01a86e30dfe 0x11e203bc6c70fba)) (q (w 0x4b4026826b100a 0xd437186ff02b2 0x20e36387dd029e 0xcb40da83350101) (w 0xf4400f8943023e 0x79c04180cd0122 0x9ac34d880500ee 0x134132814f02b6))) (q (q (w 0x1bfc3ee8159025a 0x7e01a86e30d8e 0x7c38883af0e09 0x564096821707a6) (w 0x1b8c36386ff0fba 0x200c3714077806a 0x20141514081806a 0x13410b814f0102)) (q (w 0x1bfc3ee8159025a 0x20601a86e30d8e 0x1e6c385885b0e01 0x10641a385bd05c2) (w 0x231438283fd02d2 0x199c38381ff003e 0x194c38180c300ee 0x13413280cd01e2))))))) (q (q (q (q (q (q (w 0x4b404080350dc6 0x1f7436381590dfe 0x5a41a88700803f 0x20c023870a8107) (w 0x8cc0fb842f0e0a 0x3c400f869b046e 0x24413287030ca6 0x20402680c3019a)) (q (w 0x1b8c37f812d00ee 0x53c0ad8159006a 0x10ba00fc6c70fba 0x12540db821500b2) (w 0x1c2c0c987c50012 0x11e383834706a2 0x1c3404c805f09a5 0x18c03589170246))) (q (q (w 0x1cc22e817f02ee 0x4bc14c820b052a 0x7c46b825704aa 0x1bfc38380090322) (w 0x1b1c3ee80350dc6 0x18c48b4059867e 0x23c41881cf0e1a 0x62c16080c7003e)) (q (w 0x11c02c813d030e 0xd437186ff0e0e 0x16619f86c70fba 0x64409780a9003d) (w 0x56401a86e30dfe 0x105202fc7dd0d8e 0x1c3c329871307ba 0xafc086863d0e22)))) (q (q (q (w 0x14cc0fb82a5057a 0xa8c1e283cb014e 0x243fb8863053a 0x53c34d838900be) (w 0xd4371870702b2 0x247202fc6c70fba 0x5ec38687d50752 0x189434d83dd06e6)) (q (w 0x3403482ad0e22 0x1a3c31e833f0afa 0xf141e780a703a2 0x240e781c90042) (w 0x17c46b87dd0e0e 0x2601a86e30d8e 0xf744a980590ca5 0x1ac31e87110c4a))) (q (q (w 0x1174213827500c6 0x2ac105807304aa 0x64409780070e16 0x17c46b80090326) (w 0xd437186ff0e0e 0x2638086c70fba 0x222c1fc83fb1045 0x6c40558625008e)) (q (w 0x73c0e4868f00d6 0x199c46b8393007e 0x240c387010d8e 0x3601a86e30fba) (w 0x189402cc06905e9 0x62c32983fd1116 0xd43718047003e 0x1c0436387dd0cce))))) (q (q (q (q (w 0x4e200fc00d0012 0x7c054824d016e 0x1bfc004800d02b2 0x1b1c3ee80350dc6) (w 0xa8a004c7050e06 0x6e2006c2170112 0x85c096401f842e 0x11e12a825302b2)) (q (w 0xd5202fc7f70441 0x70c004406b88ce 0x1de0f489448013 0x732040c2c50539) (w 0x8b42784083891e 0x9b4222408b8476 0x24423182fc8123 0xca403740958746))) (q (q (w 0x25204cc7ed029e 0x752051c147056a 0x9fc42240a98572 0xadc0f28942816f) (w 0xb8c03b40bf830e 0x6b40d9840480ef 0x8c0e440c3836e 0x144410840238396)) (q (w 0x218c2a740c78286 0xa5c4a740cd857e 0x49423b834c81a3 0xbfc0bb837881a7) (w 0x197c00440d58602 0x9cc119825281b7 0x37e0a7874d0712 0x37e06f82b70011)))) (q (q (q (w 0x37c0ac871f0411 0x39e1ef818081c3 0x39c133808f04e5 0x27404a408f829e) (w 0x24047858d00a2 0x1d340ac80df01c2 0x9ca047c25500a3 0x8cc0e489270362)) (q (w 0x644047857d013b 0xadc139408f80a2 0x11c004823304da 0x24da023c08f0e3e) (w 0x82c4978091017e 0x11c0048257042e 0x11e028874d0e3e 0x14614d80bf0871))) (q (q (w 0x23e139826d0011 0xca40e780690409 0x1fda06fc13f0322 0x23c13380df000e) (w 0x11c124824b0e3e 0x61c04e829c800f 0x11c1258249000e 0x9ca047c251000f)) (q (w 0x53c00482b50f82 0x19ea047c007011e 0x724497870d05b6 0x1c7c047820b049a) (w 0x36023800d0e9a 0x9340e7804b0079 0x1c7c006829d0542 0x1342c6400d808e)))))) (q (q (q (q (q (w 0x1c7c0c883da807b 0x11e0068047000e 0x64402381590079 0x250a003c00d000e) (w 0x3c0c883290762 0xf6076887e801b 0xf409f814f00a1 0x3400a8013017e)) (q (w 0x99c051400d8c5a 0x61c15b81d88027 0x3200ac3a303ca 0x7ac13687ed0206) (w 0x360098015021e 0x882023c2e5002d 0x142026c55110c6 0x26243d7838d062e))) (q (q (w 0x7446e817b08ea 0x1fcc126820b0432 0x1c2028c84d0492 0x1cc47a83a300fe) (w 0x9243f9820b00a2 0xf1c02e801a80a3 0x1b402588a7115e 0xe8c2bb81a900fe)) (q (w 0x82c10c807311ea 0x9243f98021049a 0x12c453401b80a2 0x260c03f874500da) (w 0x7412487f3071a 0x14610c80210036 0x7ac23082950391 0x6e126801b00a2)))) (q (q (q (w 0x124c0e481e900e5 0x6c00440518416 0x17610b80f68037 0x174036c0830011) (w 0x85c212824d0416 0x7403d405d8036 0x80c1ce811c803b 0x3641758989100e)) (q (w 0x2ac02e407b8586 0x20e06c800880bb 0x22028c19100a1 0x82c04180d3003a) (w 0x9243f980510432 0x73a00ec24d00ba 0x6c02e8191049a 0x1f7400e80568037))) (q (q (w 0x13c067811c803b 0xaec4c481dd00fe 0x17400d87dd003a 0x71c05382490fe6) (w 0x9d423980288037 0x95402981a4803b 0x8640398275003a 0x1aca00ec01b0416)) (q (w 0xe402b402992c2 0x116c47c86ae809f 0x18dc35e86b907ba 0x71c0c686c10d66) (w 0x6fc21880ef0672 0x9c40688755092e 0x5415b813d048e 0x253a028c219011a))))) (q (q (q (q (w 0x23d40d9807f00f6 0x4f4105821900a2 0x540c682b7028a 0x14e0e3804e80a3) (w 0x1c82028c051002a 0x47404b88ab038e 0xbf41e0807f0036 0x9b419d818d05fe)) (q (w 0xaec3dc80730122 0x6e028820b0432 0x17ac3ca82430e61 0xe2c3a4845b0992) (w 0x1d4439f810f07fe 0x7c40f580070876 0x71c02b87b3012a 0x3bc00d80510416))) (q (q (w 0x15e17e81d105fe 0x15c19d81f305bd 0x15e028820b05fa 0x1934360849f06b1) (w 0x1b0c35986370052 0x6c10c818d038e 0x3b2014c2b9054a 0xa40f98493121a)) (q (w 0x12640184029852a 0xffc1e687490126 0x1a8c0d3837d01c6 0x11b2018c20700e6) (w 0x864003803103d6 0xa54014838d0416 0x6c0288057054a 0xa60c9848c800f)))) (q (q (q (w 0x1ff426f84230e96 0x1d2447785230bf6 0x10fc22881c707ba 0x12ec193807d087a) (w 0x1cc0d3837d0212 0x964123826f04da 0x82c10c8207000e 0x72003c01b00a2)) (q (w 0x1c28d8271113a 0xcba003c0510036 0x78a009c013029e 0x65c050813b00d6) (w 0x58c3f882b504b6 0x146c44e8013065e 0xf1443d401b84e2 0x94c2e2801b02ea))) (q (q (w 0x9c4003831d0f82 0x1f0c05080f68037 0x4c00d82bb003b 0x22743e082530b8a) (w 0x1c28d8271063a 0x171400e82528037 0xaec029401d800e 0x9443e08013003a)) (q (w 0xcc3a64013800e 0x121c0e2802b0126 0x1d4c0a58089003e 0x110421d886b034e) (w 0x1d243a88141028e 0x1d34121810e803b 0x7cc0f8873101ea 0x644151800b0cea))))))))) (q (q (q (q (q (q (q (w 0x184c3ca801d025a 0xae432c84091212 0x17141298251054a 0x10ec43581a70e36) (w 0x1d4c0a087c1028e 0xbc220843f0252 0x2e3a881c70d6e 0x1adc005845305f9)) (q (w 0x1c009873f038e 0x7cc486400b8036 0x41c05486588027 0x4c3a68967001a) (w 0x1d4c47787890e92 0x21ac09481c7064e 0x10fc3a8873f0c86 0x10ec2208145087a))) (q (q (w 0x99c13782590036 0xa72006c00b04da 0x5401e80b305e6 0x23ba009c26d04ce) (w 0x6642a94015838e 0x13c36083dd0a9e 0x3bc0e386b30c6e 0xadc14e81af01aa)) (q (w 0x99c0068013002a 0x6c005825904de 0xe6c1c34007800e 0x1e9c12c826f01de) (w 0xe6a005c0350cbe 0x1c0178401068a 0x1f1c118800d806a 0x59c14b886d01de)))) (q (q (q (w 0x1c01a800b0f9e 0xfe42a784f70122 0x1dbc0ce400b8aa6 0x9b419481c90536) (w 0xcba009c1eb029e 0xcc400ac93705e6 0xb3416782c90026 0xa6a005c0070016)) (q (w 0x53c13682230082 0x1524164801503d6 0x1f200ac43f059a 0x9bc139810f08be) (w 0xcbc0e881f303e2 0xba4482401b926e 0x7440778497003b 0x1f1c0b3886d03e2))) (q (q (w 0xfe4003800b002a 0x7e133825107b2 0x7c015c0350ded 0x1c00580150f8e) (w 0xc540cf401f84ce 0xaba018c30f0616 0x224042823f0a8e 0x83404f8253023a)) (q (w 0xf640064033860e 0x21b40b380ef06da 0x24400d82670f8e 0x1c00a843f092e) (w 0x3a4030400d8016 0x10bc24a88110092 0xf62a8850b047a 0x8fc06e80b10239))))) (q (q (q (q (w 0xf6129803d0a8e 0xf41ec83f90039 0x744077800d096e 0x714018803302b6) (w 0x7c400f81590f8e 0x6c0b3826710da 0x5421f84970122 0x1f1c015800b000e)) (q (w 0x125c21f801b04ce 0x1c00580150122 0xe6c21b86e8801b 0xd400dc6f30dee) (w 0x12cc10a826f01de 0x125c006865f0f4e 0x1bea005c0070016 0x2c006c007006a))) (q (q (w 0xc0c0f880fe8017 0x761ca80ef04de 0x7e20e813501d5 0x1f640778505003a) (w 0x1f64282801e8057 0x88c0f0829a803f 0xc60f5814f04da 0xc943ea403381d6)) (q (w 0x116422d80750de6 0x1bdc37488df00ce 0xbf43e3862303a2 0x99c00f82c70232) (w 0x10642e1855f0066 0xac01a86fd07f6 0x1c3ec800b001a 0xbf43e38400803f)))) (q (q (q (w 0x1c107808b005e 0x26440a6403d84ce 0x1ba40b6835d070a 0xe1c28f853f0562) (w 0x1be427c80190732 0x3141cb83f5007a 0x89400f865110a6 0x1e6c34586e50066)) (q (w 0x19142df87a90b7a 0x1bf41fd84190b82 0x2c006802b006a 0xd433280070fb2) (w 0x744008401f800e 0x20a437b82fd0de6 0xd140538039045a 0xfec00f839b0dd2))) (q (q (w 0xcc13380350dfa 0x1f64005800d0056 0x2bc1f04011800e 0x6dc40b862300de) (w 0xc0c17e86650236 0xe6c374826f0ef2 0x1c37e83fb03ca 0xf84037401f8016)) (q (w 0x46c0db881706e2 0xb2c18182fd0ca2 0x1ba40f2826f0ef2 0x263c37a40338cca) (w 0x1944062837107ea 0x1ba40f282cb05fa 0x12a400d403d8cca 0x6242488497042a)))))) (q (q (q (q (q (w 0xdc41fa86f5068e 0x219437b401b818a 0x7240ad86f3086a 0xe0405786f50312) (w 0x6c32883bb0c46 0xcc31d803d04b2 0x1e6c0f286e90cca 0xfec00f84190b7a)) (q (w 0x2c006802b0dfa 0xd400387d90022 0x3bc09a801c8023 0x1c00886ea8037) (w 0x1ba200ec035037a 0x150c30987950b2e 0x102415386f709ee 0x6c37e86510072))) (q (q (w 0x197c165829b054a 0x1b9c00e82711172 0x6e0f28007006a 0x6c00fc0350dd9) (w 0x1c00f401b800e 0x83c21883fe803f 0x56c0178055106a 0xd4375402b84ce)) (q (w 0x8ac11883eb0022 0x7c0de800704a6 0x7400f403384ce 0x1bd41fd80ae803b) (w 0x1bac31186650dd2 0x7141e680350dfa 0xf144408055085e 0x7c00d80070796)))) (q (q (q (w 0xcc00e81f103e6 0xd41e283a4806b 0x6201ac033003a 0x4439e87390c82) (w 0x19540458685001a 0x8ec1e583c5014e 0x21b417e82a5058e 0x99c00f81bd006a)) (q (w 0xca006c0ef0066 0x1140744019814e 0x11f4015804b0636 0x1f5402a813b0016) (w 0x4741e783c50156 0x7cc0f8822f0032 0xa0401784a305aa 0xcc006815b0fbe))) (q (q (w 0x99c0a3813f003e 0x128c416801c801b 0xc0c17f82ad0476 0x51c133800d017a) (w 0x262006c01b037a 0x5416882b303f6 0xcbc04881eb0026 0x4e28d8271113a)) (q (w 0x2c00880310705 0x6c0de80070026 0x1c3ed800d003e 0x1b34005c009000f) (w 0x11ea006c01705ca 0x42c45383d901ae 0xe400440118576 0x3200ac9310027))))) (q (q (q (q (w 0x140c27640178452 0x6e06180288033 0x6a00ec06b00ed 0x484060401b85ee) (w 0xa6038802c803f 0x10fc3a780010a99 0x169c021402b8882 0xb60048007127e)) (q (w 0x204c032402f8002 0x2044150403186de 0x9744a1403388ca 0x10a01ac1910afa) (w 0x10a01cc00b1132 0xa3406d403d8432 0x12022c21900e6 0x54c201817b0fbe))) (q (q (w 0xd841cf8045000b 0x149c1e8403d807a 0xc241aa8041008b 0x1142764041861a) (w 0xef42748532808b 0x58405f8287008a 0xd841b38073089e 0x87410c80ad0082)) (q (w 0xf2400c80428083 0xf610c803d0082 0x164020c0370171 0x1dfc1e780f30686) (w 0x6341aa844f0506 0xd9c03983e90bba 0xdc00f404586c2 0xe8c07980590686)))) (q (q (q (w 0x183a00fc073031a 0x163424c837f07f6 0x166c34a86930e4a 0x11422c8529003e) (w 0x874276801909ee 0x7400d83e90bba 0x6341b0836700e6 0x21c020401b807a)) (q (w 0x1dfc05f80f300b2 0x1cc00d830d0796 0xe41b385dd07d2 0x6e01e818d06c2) (w 0xb0c2a981b31289 0x48414480bb0af6 0xfc02c80bf010e 0xe4000800f01e6))) (q (q (w 0x185a00ec073031a 0xc4c18481e1060a 0x4039801d0efe 0x1400d803d06c2) (w 0x86432b803d031a 0x14065839e800b 0xb0c0648552800b 0x14a412980428037)) (q (w 0x5d40a4801b0a32 0xf2c1e4844f08ae 0x400284f509de 0x24fa002c3610072) (w 0x16002801d8016 0x13d200fc00b0085 0x1ca01bc3a1043a 0x1f241308719036e))))))) (q (q (q (q (q (q (w 0xf41de8848807b 0xac00085030032 0xea00cc4db003e 0xdc00f8009016e) (w 0xf601784e9003a 0xdc00f803b0011 0x1d0427d403b803a 0xfe3b385990ebe)) (q (w 0xfe01f80470dbd 0xfc3ac86490ecd 0x5e4014403f85d2 0x195a014c1eb02de) (w 0x9640098497007e 0x3bc08c802905fa 0x1f0c09b80091076 0xf401d82c50aa6))) (q (q (w 0xdc00f80050002 0xf2c1868019003a 0xbc27484f70792 0xa43b6883c8053) (w 0x741e5802f09d2 0x9e419a83908053 0xc2426984d70962 0xa2c493818c8077)) (q (w 0xf62a9871d052a 0xc6425b81970065 0xe7a019c003065a 0x136c00f802b08ba) (w 0x1dfc01284f5003a 0xe4184803b0066 0x13d426d802b000a 0x13b400f8549003a)))) (q (q (q (w 0x13d4300839e804b 0xdc3d1802507a2 0x2b2019c01d109e 0xcc001857d031a) (w 0xf42a4802507a2 0x40bb817102fe 0x4f400c8037003e 0xa442784ed09ea)) (q (w 0x48404d4003803a 0xb1415d81ed02f2 0x960c6857d0652 0x7442780370f45) (w 0x26c03481208067 0x5cc16282bb0396 0x644012803502de 0x6340528033001e))) (q (q (w 0x213c00f80050072 0x3e001801d0052 0x1b4014839f09e9 0x3c05680270042) (w 0xdc26d801f0056 0x3e00e8029109e 0xc24004892f05f9 0x9615d80088043)) (q (w 0x136c00f802b0042 0xc00e84f5006e 0xe7c014800f07a2 0x7a001c02909ea) (w 0x1112007c01d004a 0x14e4004813d0852 0x8600e801f001e 0xc6425b81ef0679))))) (q (q (q (q (w 0xe4018802107de 0xc09e8019003a 0x400f800f0aa6 0xc1de84f5073e) (w 0xe7c00d834e8007 0x2cc040834a801f 0x6cc011401980e6 0xb0c0c382190aa6)) (q (w 0xc00780190036 0x1400f802b003a 0xb2001c00109b6 0x16001800109ce) (w 0x4002801b003d 0x24fa002c00306fa 0x1400e400f800e 0x12042d88376800b))) (q (q (w 0xaec273824e8033 0x1e400e401b8b4e 0xc002813d061e 0x1c42f40218012) (w 0x8601080090047 0x5c0ef83510031 0x734031800d0346 0x6c24b81eb08d2)) (q (w 0x4f421080010e3a 0x840048007000a 0x1c021801d0006 0x142c02140018012) (w 0x60058001005e 0x64c187830b0929 0x164ba86d88007 0x2400380470db9)))) (q (q (q (w 0x88400882348033 0x46003819312f6 0x6200dc05b0421 0xb2406340018002) (w 0x12ac46289208033 0x2400386de803b 0x744c04021808e 0x7613d81470032)) (q (w 0x10ba012c4db0861 0x136c265402789b6 0xae26d80968053 0x882016c4db00bd) (w 0x136c026402f89b6 0x4626d80108063 0xa200dc4db0035 0xa600482bb08c2))) (q (q (w 0x1c26a403390be 0xde0018536806b 0xa2005c00b0029 0x61c108801b046e) (w 0xaec0098007005a 0x640194015803e 0x660078013000e 0x4c01480030039)) (q (w 0x1c007801f0032 0x13ca001c00710be 0x13240c185e10ff6 0xac10881d110c6) (w 0x77c00283a31312 0xd4008845b002a 0xaec009800d004e 0x5c023800b003e)))))) (q (q (w 0x8c01080070346 0x218a002c003001e 0x8444c4813f016a 0x4c01280150056) (w 0x1405f80030576 0x8c02386cb003e 0x542001c007001e 0xfe426385eb0f2a)) (q (w 0xbc0668031092e 0xc01b819303a2 0xaec011800b002e 0x3c07280ef003e) (w 0x48001000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h55 h59 h61 h95 h107 h111 h123 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1229,Z2339,Z3861⟩,⟨Z405,Z1438,(R (R Z2721 u55 55) u61 61),(R Z3980 u79 79)⟩,⟨Z787,(R (R Z1656 u95 95) u128 128),Z2978,(R Z4067 u103 103)⟩,⟨Z1021,Z2020,Z3517,Z1021⟩⟩,⟨⟨(R u65 Z125 65),Z1285,Z2488,Z3901⟩,⟨(R u107 Z542 107),(R (R Z1497 u95 95) u125 125),Z2768,Z4014⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1742 98),(R (R Z3093 u59 59) u64 64),Z4098⟩,⟨(R u18 Z1081 18),(R u107 Z2106 107),Z3641,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z213 1),Z1341,(R u98 (R u82 Z2587 82) 98),(R Z3930 u109 109)⟩,⟨Z617,Z1534,Z2878,Z4032⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),(R (R Z3199 u61 61) u64 64),(R Z4135 u112 112)⟩,⟨(R u31 Z1134 31),(R u107 Z2200 107),Z3760,(R u31 Z1134 31)⟩⟩,⟨⟨(R Z298 u66 66),Z1412,Z2656,(R Z3963 u79 79)⟩,⟨Z716,(R u63 (R u31 Z1569 31) 63),(R (R Z2935 u59 59) u61 61),Z4049⟩,⟨Z964,Z1929,Z3337,Z964⟩,⟨Z1202,(R u107 Z2252 107),Z3826,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1256,Z2345,Z3868⟩,⟨(R u65 Z443 65),Z1442,Z2733,Z3984⟩,⟨Z791,(R u98 (R u65 Z1689 65) 98),Z2997,Z4073⟩,⟨Z1053,Z2028,Z3601,Z1053⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1306 18),Z2513,(R Z3906 u103 103)⟩,⟨(R u107 Z554 107),Z1513,Z2783,Z4019⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 Z1780 107),Z3112,(R Z4109 u103 103)⟩,⟨(R u82 Z1103 82),(R u34 Z2128 34),Z3675,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1370,(R (R Z2616 u55 55) u59 59),Z3936⟩,⟨Z634,Z1539,(R (R Z2884 u55 55) u64 64),Z4036⟩,⟨(R u82 (R Z916 u66 66) 82),Z1854,Z3221,Z4142⟩,⟨(R (R Z1177 u95 95) u119 119),(R u111 (R u107 Z2207 107) 111),Z3765,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z329,Z1423,Z2679,(R Z3967 u79 79)⟩,⟨Z722,(R u31 Z1574 31),Z2948,(R Z4053 u103 103)⟩,⟨(R u18 Z981 18),(R u98 Z1942 98),Z3380,(R u18 Z981 18)⟩,⟨Z1212,(R u107 Z2259 107),Z3830,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1267,(R (R Z2377 u109 109) u112 112),Z3877⟩,⟨(R u65 Z450 65),Z1446,(R (R Z2750 u119 119) u125 125),Z3992⟩,⟨Z795,(R u34 (R Z1729 u2 2) 34),Z3004,Z4077⟩,⟨Z1063,(R (R Z2059 u103 103) u112 112),Z3614,Z1063⟩⟩,⟨⟨Z174,(R u82 Z1323 82),Z2539,Z3918⟩,⟨Z592,Z1520,Z2793,(R Z4024 u109 109)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1810 34),(R (R Z3119 u123 123) u128 128),(R Z4126 u109 109)⟩,⟨(R u82 Z1113 82),(R u98 Z2152 98),Z3686,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1389 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z3945⟩,⟨(R (R Z666 u79 79) u109 109),Z1551,(R (R Z2906 u119 119) u128 128),(R Z4041 u112 112)⟩,⟨Z949,Z1866,(R (R Z3226 u125 125) u128 128),Z4150⟩,⟨Z1182,(R (R u107 Z2220 107) u123 123),Z3789,Z1182⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1427,Z2690,(R (R Z3972 u79 79) u112 112)⟩,⟨Z778,(R Z1632 u64 64),(R (R Z2961 u123 123) u125 125),Z4058⟩,⟨(R u82 Z998 82),(R u98 Z1950 98),Z3460,(R u82 Z998 82)⟩,⟨Z1216,(R (R Z2297 u47 47) u61 61),Z3835,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1274,(R (R Z2458 u47 47) u64 64),Z3896⟩,⟨(R Z509 u66 66),Z1490,Z2755,Z4004⟩,⟨Z817,(R u98 Z1735 98),Z3017,(R Z4086 u112 112)⟩,⟨Z1070,Z2070,Z3619,Z1070⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1331 82),(R u34 (R u18 Z2561 18) 34),Z3923⟩,⟨Z613,Z1529,Z2804,Z4028⟩,⟨(R u82 Z902 82),(R u98 Z1828 98),Z3177,(R Z4130 u109 109)⟩,⟨(R u82 Z1121 82),(R u98 Z2161 98),Z3739,(R u82 Z1121 82)⟩⟩,⟨⟨(R Z270 u2 2),Z1394,Z2647,Z3954⟩,⟨Z706,(R u63 (R u31 Z1562 31) 63),(R Z2911 u128 128),Z4045⟩,⟨Z960,(R (R Z1900 u103 103) u109 109),Z3318,Z4163⟩,⟨Z1192,Z2240,Z3806,Z1192⟩⟩,⟨⟨Z377,Z1432,Z2696,(R Z3976 u79 79)⟩,⟨Z783,Z1649,Z2966,Z4062⟩,⟨(R u82 Z1008 82),(R (R Z1983 u47 47) u55 55),Z3493,(R u82 Z1008 82)⟩,⟨Z1223,Z2329,Z3854,Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1231,Z2341,Z3862⟩,⟨(R u1 Z424 1),Z1439,(R (R Z2722 u55 55) u61 61),Z3981⟩,⟨Z788,(R (R Z1657 u95 95) u128 128),Z2992,(R Z4069 u109 109)⟩,⟨Z1023,Z2021,Z3525,Z1023⟩⟩,⟨⟨(R u65 Z126 65),Z1286,Z2499,Z3902⟩,⟨Z546,(R (R Z1499 u95 95) u125 125),Z2776,Z4016⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 (R Z1745 u66 66) 98),(R (R Z3094 u59 59) u64 64),Z4100⟩,⟨(R u18 Z1087 18),(R Z2115 u109 109),Z3652,(R u18 Z1087 18)⟩⟩,⟨⟨Z218,(R u31 Z1342 31),Z2594,Z3933⟩,⟨Z618,Z1535,(R (R Z2880 u55 55) u64 64),Z4033⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),(R (R Z3200 u61 61) u64 64),(R Z4136 u112 112)⟩,⟨(R u31 Z1137 31),(R u111 (R u107 Z2201 107) 111),Z3761,(R u31 Z1137 31)⟩⟩,⟨⟨Z300,Z1413,Z2664,(R Z3964 u79 79)⟩,⟨Z718,(R u63 (R u31 Z1571 31) 63),(R (R Z2938 u59 59) u61 61),Z4050⟩,⟨Z966,(R u98 Z1932 98),Z3339,Z966⟩,⟨Z1203,(R u107 Z2253 107),Z3827,Z1203⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1262,Z2374,Z3873⟩,⟨(R u65 Z446 65),Z1443,(R (R Z2747 u119 119) u125 125),Z3985⟩,⟨Z792,(R u98 (R u65 Z1692 65) 98),Z2998,Z4074⟩,⟨Z1057,Z2031,Z3602,Z1057⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1316 82),Z2525,(R Z3909 u112 112)⟩,⟨(R u107 Z558 107),Z1515,Z2787,Z4020⟩,⟨(R u18 (R u1 Z840 1) 18),(R u107 Z1792 107),Z3113,(R Z4110 u103 103)⟩,⟨(R u82 Z1107 82),(R u98 Z2145 98),Z3680,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1375,(R (R Z2619 u55 55) u59 59),(R Z3940 u79 79)⟩,⟨Z639,Z1540,Z2897,Z4037⟩,⟨Z917,Z1855,Z3222,Z4144⟩,⟨(R (R Z1179 u95 95) u119 119),(R u111 (R u107 Z2209 107) 111),Z3774,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z332,Z1424,Z2680,(R Z3968 u79 79)⟩,⟨(R u31 Z727 31),Z1606,Z2958,(R Z4055 u109 109)⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),Z3399,(R u18 Z983 18)⟩,⟨Z1213,Z2265,Z3831,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1268,(R (R Z2378 u109 109) u112 112),Z3878⟩,⟨(R u65 Z452 65),Z1447,(R Z2751 u125 125),(R Z3994 u103 103)⟩,⟨Z796,(R u98 Z1730 98),Z3013,Z4078⟩,⟨Z1064,(R (R Z2061 u103 103) u112 112),Z3616,Z1064⟩⟩,⟨⟨Z184,(R u82 Z1325 82),(R u34 (R u18 Z2551 18) 34),(R Z3919 u79 79)⟩,⟨Z596,Z1521,Z2794,(R Z4025 u112 112)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1824,(R (R Z3120 u123 123) u128 128),(R Z4127 u109 109)⟩,⟨(R u82 Z1115 82),(R u98 Z2154 98),Z3733,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1390 u95 95) u123 123),(R Z2644 u123 123),Z3946⟩,⟨Z671,Z1552,(R (R Z2907 u119 119) u128 128),Z4042⟩,⟨Z950,Z1867,(R (R Z3227 u125 125) u128 128),Z4152⟩,⟨Z1189,Z2223,Z3791,Z1189⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1428,Z2691,(R Z3973 u79 79)⟩,⟨Z780,Z1643,(R Z2962 u123 123),Z4059⟩,⟨(R u82 Z999 82),Z1959,Z3488,(R u82 Z999 82)⟩,⟨Z1217,(R (R Z2299 u47 47) u61 61),Z3837,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1277,(R (R Z2459 u47 47) u64 64),(R Z3897 u79 79)⟩,⟨(R Z510 u66 66),(R Z1494 u95 95),Z2757,Z4008⟩,⟨Z820,(R u98 Z1736 98),Z3071,Z4090⟩,⟨Z1072,Z2074,Z3620,Z1072⟩⟩,⟨⟨Z194,(R u82 Z1332 82),(R u98 (R u82 Z2577 82) 98),Z3924⟩,⟨Z614,Z1530,Z2805,Z4029⟩,⟨(R u82 Z903 82),(R u98 Z1829 98),Z3194,(R Z4131 u109 109)⟩,⟨Z1126,(R u98 Z2163 98),Z3756,Z1126⟩⟩,⟨⟨(R Z273 u2 2),Z1404,Z2652,Z3960⟩,⟨Z707,(R u63 (R u31 Z1563 31) 63),Z2912,Z4046⟩,⟨Z961,Z1905,Z3321,Z961⟩,⟨Z1197,Z2241,Z3808,Z1197⟩⟩,⟨⟨Z388,Z1433,Z2697,(R Z3977 u79 79)⟩,⟨Z784,(R Z1653 u95 95),Z2971,Z4063⟩,⟨(R u82 Z1009 82),Z2011,Z3495,(R u82 Z1009 82)⟩,⟨Z1225,Z2332,Z3858,Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1234,Z2342,Z3863⟩,⟨(R u65 Z434 65),Z1440,(R (R Z2724 u55 55) u61 61),Z3982⟩,⟨Z789,(R u34 (R u1 Z1666 1) 34),Z2994,(R Z4070 u112 112)⟩,⟨Z1044,Z2025,Z3546,Z1044⟩⟩,⟨⟨(R u65 Z127 65),Z1288,Z2511,Z3903⟩,⟨(R u107 Z547 107),Z1500,Z2781,Z4017⟩,⟨(R u18 (R u1 Z833 1) 18),Z1746,(R (R Z3096 u59 59) u64 64),Z4102⟩,⟨(R u18 Z1089 18),(R u34 Z2119 34),Z3656,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z221 65),(R u31 Z1352 31),Z2597,Z3934⟩,⟨Z622,Z1536,(R (R Z2881 u55 55) u64 64),Z4034⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),(R (R Z3201 u61 61) u64 64),(R Z4137 u112 112)⟩,⟨Z1156,(R u111 (R u107 Z2203 107) 111),Z3762,Z1156⟩⟩,⟨⟨Z307,Z1414,Z2665,(R Z3965 u79 79)⟩,⟨Z720,(R u63 (R u31 Z1572 31) 63),Z2946,Z4051⟩,⟨Z967,(R u98 Z1936 98),Z3341,Z967⟩,⟨Z1210,(R u107 Z2257 107),Z3828,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1264,Z2375,Z3874⟩,⟨(R u65 Z447 65),Z1444,(R (R Z2748 u119 119) u125 125),Z3986⟩,⟨Z793,(R u98 (R u65 Z1694 65) 98),Z3001,Z4075⟩,⟨Z1058,Z2053,Z3609,Z1058⟩⟩,⟨⟨Z139,(R u82 Z1319 82),Z2537,Z3911⟩,⟨(R Z559 u79 79),Z1516,Z2788,Z4021⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1795 u103 103),Z3117,(R Z4113 u103 103)⟩,⟨(R u82 Z1108 82),(R u98 Z2148 98),Z3682,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1381,Z2636,Z3943⟩,⟨Z650,Z1541,Z2898,(R Z4038 u103 103)⟩,⟨Z938,Z1860,(R (R Z3224 u125 125) u128 128),Z4146⟩,⟨(R (R Z1180 u95 95) u119 119),(R u107 Z2211 107),Z3784,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R Z347 u79 79),Z1425,Z2681,(R (R Z3969 u79 79) u103 103)⟩,⟨(R Z746 u47 47),(R u31 Z1611 31),(R (R Z2959 u123 123) u125 125),(R Z4056 u112 112)⟩,⟨(R u18 Z985 18),(R u98 Z1948 98),Z3445,(R u18 Z985 18)⟩,⟨Z1214,Z2269,Z3832,Z1214⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1271,(R (R Z2379 u109 109) u112 112),Z3879⟩,⟨Z455,Z1478,(R (R Z2752 u119 119) u125 125),(R Z3998 u109 109)⟩,⟨Z797,(R u98 Z1731 98),Z3015,(R Z4080 u103 103)⟩,⟨Z1065,(R (R Z2062 u103 103) u112 112),Z3617,Z1065⟩⟩,⟨⟨Z187,(R u82 Z1328 82),(R u34 (R u18 Z2557 18) 34),Z3921⟩,⟨Z598,Z1527,Z2799,Z4026⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),(R (R Z3122 u123 123) u128 128),(R Z4128 u109 109)⟩,⟨(R u82 Z1119 82),(R u98 Z2157 98),Z3735,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1392 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),(R Z3951 u109 109)⟩,⟨Z697,(R u63 (R u31 Z1557 31) 63),(R (R Z2909 u119 119) u128 128),Z4043⟩,⟨Z951,Z1874,(R Z3229 u128 128),Z4156⟩,⟨Z1190,Z2235,Z3801,Z1190⟩⟩,⟨⟨Z353,Z1429,Z2693,(R Z3974 u79 79)⟩,⟨Z781,Z1644,(R (R Z2964 u123 123) u125 125),Z4060⟩,⟨(R u82 Z1000 82),(R (R Z1979 u47 47) u55 55),Z3489,(R u82 Z1000 82)⟩,⟨Z1218,(R (R Z2300 u47 47) u61 61),Z3839,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1280,(R (R Z2460 u47 47) u64 64),Z3899⟩,⟨Z512,(R (R Z1495 u95 95) u125 125),Z2762,Z4010⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1739 98),Z3085,Z4094⟩,⟨Z1074,Z2083,Z3632,Z1074⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1334 82),(R u98 (R u82 Z2583 82) 98),Z3925⟩,⟨Z615,Z1532,Z2859,Z4030⟩,⟨(R u82 Z906 82),(R u98 Z1836 98),Z3195,(R Z4132 u109 109)⟩,⟨Z1129,(R u111 (R u107 Z2197 107) 111),Z3758,Z1129⟩⟩,⟨⟨Z287,Z1407,Z2653,(R Z3961 u79 79)⟩,⟨Z710,(R u63 (R u31 Z1566 31) 63),(R (R Z2933 u59 59) u61 61),Z4047⟩,⟨Z962,(R u34 Z1911 34),Z3328,Z962⟩,⟨Z1200,Z2242,Z3813,Z1200⟩⟩,⟨⟨Z402,Z1436,Z2699,(R Z3978 u79 79)⟩,⟨Z785,(R (R Z1654 u95 95) u128 128),Z2972,Z4064⟩,⟨(R u82 Z1010 82),Z2018,Z3496,(R u82 Z1010 82)⟩,⟨Z1226,Z2333,Z3859,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1235,Z2343,Z3866⟩,⟨(R u65 Z440 65),Z1441,(R (R Z2726 u55 55) u61 61),Z3983⟩,⟨Z790,(R u34 (R u1 Z1669 1) 34),Z2995,Z4072⟩,⟨Z1051,Z2027,Z3553,Z1051⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1299 18),Z2512,Z3905⟩,⟨(R u107 Z548 107),Z1510,Z2782,Z4018⟩,⟨(R u18 (R u1 Z836 1) 18),Z1752,Z3111,(R (R Z4104 u103 103) u109 109)⟩,⟨(R u18 Z1093 18),(R u34 Z2122 34),Z3661,(R u18 Z1093 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1369,(R (R Z2615 u55 55) u59 59),Z3935⟩,⟨Z628,Z1538,(R (R Z2883 u55 55) u64 64),Z4035⟩,⟨(R u82 Z914 82),Z1852,Z3220,(R Z4140 u112 112)⟩,⟨(R Z1176 u95 95),(R u107 Z2205 107),Z3763,(R Z1176 u95 95)⟩⟩,⟨⟨Z309,Z1421,Z2678,(R Z3966 u79 79)⟩,⟨Z721,(R u63 (R u31 Z1573 31) 63),Z2947,Z4052⟩,⟨Z970,(R u98 Z1937 98),Z3368,Z970⟩,⟨Z1211,(R u107 Z2258 107),Z3829,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1265,(R (R Z2376 u109 109) u112 112),Z3875⟩,⟨(R u65 Z449 65),Z1445,(R Z2749 u119 119),Z3988⟩,⟨Z794,(R u98 (R u65 Z1695 65) 98),Z3003,Z4076⟩,⟨Z1059,Z2056,Z3613,Z1059⟩⟩,⟨⟨Z159,(R u82 Z1322 82),Z2538,Z3914⟩,⟨Z565,Z1519,Z2789,(R Z4022 u103 103)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1800 34),(R (R Z3118 u123 123) u128 128),(R (R Z4124 u109 109) u112 112)⟩,⟨(R u82 Z1109 82),(R u98 Z2151 98),Z3683,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1388 u95 95),(R (R Z2641 u119 119) u123 123),Z3944⟩,⟨Z652,Z1542,Z2901,(R Z4040 u109 109)⟩,⟨Z948,Z1862,(R (R Z3225 u125 125) u128 128),Z4148⟩,⟨(R (R Z1181 u95 95) u119 119),(R u111 (R u107 Z2214 107) 111),Z3786,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1426,Z2682,(R (R Z3971 u79 79) u109 109)⟩,⟨Z777,Z1620,(R (R Z2960 u123 123) u125 125),Z4057⟩,⟨(R u82 Z997 82),(R u98 Z1949 98),Z3458,(R u82 Z997 82)⟩,⟨Z1215,(R Z2275 u112 112),Z3833,Z1215⟩⟩⟩,⟨⟨⟨Z88,Z1273,(R (R Z2456 u47 47) u64 64),Z3881⟩,⟨Z471,Z1479,Z2753,(R Z4000 u112 112)⟩,⟨Z815,(R u98 Z1732 98),Z3016,(R Z4084 u109 109)⟩,⟨Z1069,Z2064,Z3618,Z1069⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1329 82),(R u34 (R u18 Z2560 18) 34),Z3922⟩,⟨Z610,Z1528,Z2802,Z4027⟩,⟨(R u82 Z901 82),(R u98 Z1827 98),(R Z3123 u128 128),(R Z4129 u109 109)⟩,⟨(R u82 Z1120 82),(R u98 Z2160 98),Z3738,(R u82 Z1120 82)⟩⟩,⟨⟨Z262,(R (R Z1393 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),(R Z3952 u112 112)⟩,⟨Z701,(R u63 (R u31 Z1560 31) 63),(R (R Z2910 u119 119) u128 128),Z4044⟩,⟨Z952,Z1888,Z3317,Z4158⟩,⟨Z1191,Z2236,Z3805,Z1191⟩⟩,⟨⟨Z359,Z1430,Z2694,(R Z3975 u79 79)⟩,⟨Z782,Z1646,Z2965,Z4061⟩,⟨(R u82 Z1007 82),(R (R Z1982 u47 47) u55 55),Z3491,(R u82 Z1007 82)⟩,⟨Z1222,(R (R Z2302 u47 47) u61 61),Z3840,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1282,(R Z2461 u64 64),Z3900⟩,⟨Z541,(R (R Z1496 u95 95) u125 125),Z2767,Z4012⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1740 98),(R (R Z3092 u59 59) u64 64),Z4096⟩,⟨Z1076,(R u107 Z2093 107),Z3639,Z1076⟩⟩,⟨⟨(R u1 Z211 1),Z1337,(R u98 (R u82 Z2586 82) 98),Z3927⟩,⟨Z616,Z1533,Z2872,Z4031⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),(R (R Z3198 u61 61) u64 64),(R Z4134 u112 112)⟩,⟨(R u31 Z1131 31),(R u107 Z2198 107),Z3759,(R u31 Z1131 31)⟩⟩,⟨⟨(R Z296 u66 66),Z1410,Z2655,(R Z3962 u79 79)⟩,⟨Z713,(R u63 (R u31 Z1568 31) 63),(R (R Z2934 u59 59) u61 61),Z4048⟩,⟨Z963,(R u34 Z1916 34),Z3335,Z963⟩,⟨Z1201,Z2243,Z3823,Z1201⟩⟩,⟨⟨Z403,Z1437,Z2700,(R Z3979 u79 79)⟩,⟨Z786,(R (R Z1655 u95 95) u128 128),Z2977,Z4066⟩,⟨(R u82 Z1011 82),Z2019,Z3500,(R u82 Z1011 82)⟩,⟨Z1228,Z2337,Z3860,Z1228⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
