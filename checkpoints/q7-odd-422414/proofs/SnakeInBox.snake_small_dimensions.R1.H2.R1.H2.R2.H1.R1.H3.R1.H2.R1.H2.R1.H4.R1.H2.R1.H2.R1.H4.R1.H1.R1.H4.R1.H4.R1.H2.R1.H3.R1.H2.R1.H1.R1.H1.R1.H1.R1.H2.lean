import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138552290541646) (lf 155655) (lf 155655)) (lf 15637749897) (lf 16175079631) (lf 16712007864)) (node (lf 43433863536647) (lf 797232803100295312) (lf 121510733373595) (lf 3408175)) (node (lf 48929945346057) (lf 11511308765289616048152) (lf 16242229475) (lf 3309923)) (node (lf 88521357615255) (lf 15503777927) (lf 139104396091565) (lf 123155503644696))) (node (node (node (lf 10134610055) (lf 131957099724906) (lf 10134610055) (lf 10134610055)) (lf 102816082649227) (lf 63227623530515) (lf 139104060407996)) (node (lf 10035244966473436872716) (lf 11289920815357093109778) (lf 68725987057741) (lf 3391803)) (node (lf 50031738724379) (lf 1414163272303001642) (lf 62129454243913) (lf 3375473)) (node (lf 88521357631633) (lf 58829979639883) (lf 64329148424243) (lf 100066161770526))) (node (node (lf 5033287691) (lf 12684992683) (lf 6241853525) (lf 3293443)) (node (lf 14161207443) (lf 7852236853) (lf 139103322218701) (lf 3342663)) (node (lf 120409073885339) (lf 139100906021045) (lf 1117024664621220008) (lf 3449251)) (node (lf 1368103) (lf 981897982156300426) (lf 66528306159669) (lf 1490998))) (node (node (lf 86321394720907) (lf 11879702699) (lf 53332287332377) (lf 3408159)) (node (lf 30238650327059) (lf 12416639155) (lf 6375989279) (lf 3440987)) (node (lf 86322065875085) (lf 178126521466952) (lf 68727060930667) (lf 100065222246416)) (node (lf 1384489) (lf 15906480269) (lf 139104664330421) (lf 136351925076026)))) (node (node (node (node (lf 1204363) (lf 131956025983066) (lf 1204363) (lf 1204363)) (lf 58827026571307) (lf 15101173905) (lf 68727329366077)) (node (lf 96216999387275) (lf 1080961228892078224) (lf 120960977617050) (lf 3244337)) (node (lf 101715094462613) (lf 136901614297257) (lf 1612345848116297798) (lf 3457383)) (node (lf 720663361889681550) (lf 7047028807) (lf 1974385) (lf 133051108442136))) (node (node (node (lf 13356032135) (lf 138554572243056) (lf 13356032135) (lf 13356032135)) (lf 837765199746654346) (lf 14698586323) (lf 25636634718)) (node (lf 6493974569610265067656) (lf 133602810945683) (lf 105181121517887267174711324) (lf 3522875)) (node (lf 50029859659787) (lf 12685107379) (lf 66528037642281) (lf 3506545)) (node (lf 123705863954577) (lf 12175328513094859710474) (lf 1666395641519685682) (lf 119857371365406))) (node (node (lf 9597722763) (lf 15906250925) (lf 14295916693) (lf 3482023)) (node (lf 7748434236364146507923) (lf 16443154611) (lf 139103053652125) (lf 3359055)) (node (lf 120407194820747) (lf 139100905971869) (lf 1630362445917470794) (lf 3391869)) (node (lf 30239724199943) (lf 6241755211) (lf 68727597867061) (lf 126456051843126))) (node (node (lf 112710479126669) (lf 1450033) (lf 66526963769369) (lf 3522847)) (node (lf 10268893331) (lf 12416639127) (lf 106390194929471084095537184) (lf 3244381)) (node (lf 8117288054694580748428) (lf 14228750536) (lf 68726792478765) (lf 119856431841296)) (node (lf 7046766631) (lf 1504253957890457614) (lf 1135043461982617780) (lf 1835104)))) (node (node (node (node (lf 1543626759) (lf 128657893703776) (lf 1543626759) (lf 1543626759)) (lf 58827026554891) (lf 16174882961) (lf 14020102025498824769596)) (node (lf 113810124972175) (lf 63225878454323) (lf 1810525) (lf 3408183)) (node (lf 828750302635278484) (lf 1116994424628740264) (lf 128108608643271) (lf 3441003)) (node (lf 53328528793629) (lf 15638012103) (lf 13577380161132188991536) (lf 102265050841116))) (node (node (lf 92919001391241) (lf 1417261) (lf 16309248211) (lf 8658034801)) (node (lf 5570224147) (lf 837769598330101906) (lf 123709890977949) (lf 3547567)) (node (lf 85232590957988797898440714) (lf 1548349) (lf 132506789404841) (lf 3424627)) (node (lf 123705863905425) (lf 129207314784459) (lf 134706483585203) (lf 131951999451166))) (node (node (lf 10403045515) (lf 1433647) (lf 1098999269653364884) (lf 3211529)) (node (lf 117108525703317) (lf 12685058197) (lf 9298167940976811278492) (lf 3490127)) (node (lf 6862900449933387776138) (lf 1532087) (lf 130307900334283) (lf 3408255)) (node (lf 10847144907794660253702) (lf 14832738507) (lf 136905641320661) (lf 138550679928886))) (node (node (lf 25840603766799) (lf 11215841098488869093392) (lf 51133398212635) (lf 3260709)) (node (lf 10671546515) (lf 828762948696850582) (lf 15101296800) (lf 3375457)) (node (lf 8117414157133615890572) (lf 1468216364308684806) (lf 13429788193594314162220) (lf 131951059927056)) (node (lf 11879653543) (lf 13893165199) (lf 13872528070710125199416) (lf 1982578)))) (node (node (node (node (lf 4764917767) (lf 128658296356966) (lf 4764917767) (lf 4764917767)) (lf 10994736881380184383498) (lf 1080977173958426768) (lf 139104127525053)) (node (lf 113810124955783) (lf 63225610002451) (lf 53332555816989) (lf 3522871)) (node (lf 32437673631771) (lf 33539064487979) (lf 127558852591782) (lf 3244397)) (node (lf 18143888220177) (lf 15638012041) (lf 16175177905) (lf 128653330300956))) (node (node (lf 900812294652502150) (lf 4094042157) (lf 1089990970819895442) (lf 3187075)) (node (lf 10403094675) (lf 4094074931) (lf 121510733389981) (lf 3260741)) (node (lf 102814874558611) (lf 68723570860077) (lf 136905372803241) (lf 3309941)) (node (lf 1417385) (lf 120410416439435) (lf 134156727763122) (lf 100067235512366))) (node (node (lf 13624369291) (lf 1360113478899417126) (lf 1720470) (lf 3522833)) (node (lf 1237015) (lf 1396146674501828646) (lf 6510338127) (lf 3293523)) (node (lf 1286173) (lf 1499295) (lf 129758144512170) (lf 3539327)) (node (lf 127005338427527) (lf 1941709) (lf 134706483601589) (lf 123157785346106))) (node (node (lf 43432789794827) (lf 132503030849705) (lf 12765570287955624935450) (lf 3326247)) (node (lf 12282159239) (lf 66524279136281) (lf 194621209362531) (lf 3490145)) (node (lf 10551960966121102983190) (lf 13490512007) (lf 139104127639757) (lf 86871619387416)) (node (lf 11879653513) (lf 13893214353) (lf 16712106216) (lf 123159127523406))))) (node (node (node (node (node (lf 141838208024582) (lf 123159932829786) (lf 141838208024582) (lf 141838208024582)) (lf 8560118009301034123400) (lf 15101190289) (lf 136905574121656)) (node (lf 43433863667727) (lf 1080961229026328744) (lf 120410684874907) (lf 3457327)) (node (lf 48932092846103) (lf 101717107974297) (lf 16242262243) (lf 3342691)) (node (lf 10805829787) (lf 1035941177416278150) (lf 1080994218401956012) (lf 126454038577176))) (node (node (node (lf 13355835527) (lf 136355146301546) (lf 13355835527) (lf 13355835527)) (lf 129205167055019) (lf 63228026183699) (lf 1139544861982818492)) (node (lf 10035244966473436872712) (lf 133602945179827) (lf 53332555702301) (lf 3440955)) (node (lf 32437673615379) (lf 1414163272303001626) (lf 62129454243881) (lf 3408241)) (node (lf 123705863954589) (lf 50033081278475) (lf 63228563054643) (lf 102265185058846))) (node (node (lf 2885902347) (lf 15906218155) (lf 7852466261) (lf 3326211)) (node (lf 12013756563) (lf 12416622771) (lf 123709890863261) (lf 3162443)) (node (lf 102815008776339) (lf 103916399599773) (lf 1925227) (lf 3187075)) (node (lf 30239724216359) (lf 1053955576194228362) (lf 68727329415253) (lf 113261912113206))) (node (node (lf 95117487743115) (lf 11745452199) (lf 66526426865689) (lf 3440927)) (node (lf 30238650327047) (lf 101717107957927) (lf 1843297) (lf 3473755)) (node (lf 103914386186389) (lf 1679561) (lf 62129722712141) (lf 102264245534736)) (node (lf 3288670247) (lf 1695823) (lf 1135043461982863540) (lf 138550948364346)))) (node (node (node (node (lf 9799024774) (lf 136354072559706) (lf 9799024774) (lf 9799024774)) (lf 58827831877675) (lf 16174915729) (lf 68726792364093)) (node (lf 113809185431691) (lf 1466419) (lf 120960977551514) (lf 3162419)) (node (lf 101715631349911) (lf 136901614280857) (lf 1612345848116297766) (lf 3178857)) (node (lf 1318945) (lf 7047159881) (lf 70926084186217) (lf 138548666662936))) (node (node (node (lf 7305658333200028598407) (lf 138555109113976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1053944579064430763) (lf 16309199059) (lf 8658067577)) (node (lf 1204243) (lf 133603213631667) (lf 123709890978005) (lf 3178813)) (node (lf 50031738740763) (lf 12685107371) (lf 13282196226605859799080) (lf 3539313)) (node (lf 88521223381137) (lf 12175328519691929477130) (lf 1666395090623021106) (lf 123155906297886))) (node (node (lf 10403029131) (lf 12684992653) (lf 16443482325) (lf 3514795)) (node (lf 86321931657363) (lf 12685090997) (lf 9298167940976811344076) (lf 3408207)) (node (lf 120409073901723) (lf 139100905906333) (lf 1630362445917470762) (lf 3416479)) (node (lf 56628540203047) (lf 7315497035) (lf 13724918087124272185396) (lf 128655075131446))) (node (node (lf 918828891648401546) (lf 62125695688749) (lf 66526426767385) (lf 3178789)) (node (lf 10671562903) (lf 12282388631) (lf 12987084341976450695200) (lf 3293533)) (node (lf 8117414157133615939732) (lf 1630279) (lf 68727060930637) (lf 123154966773776)) (node (lf 3825606697) (lf 1504253957890424846) (lf 2039929) (lf 1884262)))) (node (node (node (node (lf 2617368583) (lf 131956428636256) (lf 2617368583) (lf 2617368583)) (lf 58827831861259) (lf 16175079569) (lf 14020102025498287898684)) (node (lf 96217938911371) (lf 63225475784723) (lf 53332555817045) (lf 3424567)) (node (lf 828750302635278472) (lf 1116994424628740248) (lf 128108608413863) (lf 3457387)) (node (lf 18144022437905) (lf 13490512009) (lf 1657395039200706608) (lf 1277980))) (node (node (lf 110511187435657) (lf 3288703019) (lf 14698569875) (lf 8658034785)) (node (lf 3422773267) (lf 1089971177462849682) (lf 139103053766869) (lf 3178821)) (node (lf 87421711769747) (lf 33539064504349) (lf 136904835915977) (lf 3473779)) (node (lf 725166411895472272) (lf 120410282221707) (lf 133605898215603) (lf 133051511095326))) (node (node (lf 11476787339) (lf 26941189349415) (lf 14161600663) (lf 3326221)) (node (lf 117110136348821) (lf 16443220149) (lf 9298154428528259072156) (lf 3539279)) (node (lf 8043618172539944263826) (lf 1532079) (lf 130307900137643) (lf 3441023)) (node (lf 10847144912192706764806) (lf 15906480331) (lf 136905641320629) (lf 1523770))) (node (node (lf 43432789811215) (lf 97318524526737) (lf 50033349713947) (lf 3309861)) (node (lf 12282159251) (lf 1515577) (lf 1859683) (lf 3408225)) (node (lf 1302559) (lf 13893181639) (lf 139104396091627) (lf 136349106503696)) (node (lf 12416524455) (lf 113813011087502) (lf 13872528070710125068344) (lf 2031736)))) (node (node (node (node (lf 4765048839) (lf 131956831289446) (lf 4765048839) (lf 4765048839)) (lf 129204361732267) (lf 1080987069563076752) (lf 139104597410012)) (node (lf 113811198697607) (lf 63225878437907) (lf 68725718605853) (lf 3211577)) (node (lf 50029859676187) (lf 33539064487963) (lf 127008761233574) (lf 3309933)) (node (lf 53328528777241) (lf 1663051) (lf 16175145137) (lf 131951865233436))) (node (node (lf 1138699) (lf 7315267629) (lf 1744981) (lf 3195139)) (node (lf 14161191059) (lf 7852171315) (lf 139103053766813) (lf 3293509)) (node (lf 120407060603027) (lf 68723570860061) (lf 136904835670185) (lf 3252619)) (node (lf 1482921) (lf 129206509461643) (lf 133605831098546) (lf 1425454))) (node (node (lf 13624500363) (lf 1360113478899417102) (lf 1622166) (lf 3211543)) (node (lf 17044108140563) (lf 1396146674501828630) (lf 6510338079) (lf 3342675)) (node (lf 51129237069837) (lf 1433759) (lf 129758144315562) (lf 83572547584016)) (node (lf 127005875298439) (lf 1679501) (lf 139104933028053) (lf 126456320278586))) (node (node (lf 43433863536651) (lf 132503030849681) (lf 12765570287405265141786) (lf 3244331)) (node (lf 6715326495144419672198) (lf 66524279119897) (lf 194621209395299) (lf 3514795)) (node (lf 10551960966121102983182) (lf 15503843527) (lf 139104127639725) (lf 102264782405656)) (node (lf 15637815465) (lf 15101190345) (lf 136905574121656) (lf 126457662455886))))) (node (node (node (node (node (lf 1138823) (lf 126458467762266) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 16174932113) (lf 2072701)) (node (lf 81605370723237347941498886) (lf 1080961229026328720) (lf 120960977617098) (lf 3506479)) (node (lf 88520954929301) (lf 136901614297269) (lf 1892455) (lf 3359079)) (node (lf 10805829783) (lf 1646665) (lf 1135037413930401964) (lf 128653061865496))) (node (node (node (lf 11208417415) (lf 138554169589866) (lf 11208417415) (lf 11208417415)) (lf 129204361715851) (lf 1522266157712302098) (lf 1139544861982818492)) (node (lf 9731940489) (lf 102816485367955) (lf 68725987057693) (lf 3473723)) (node (lf 50029859659795) (lf 1414163272302936090) (lf 66527500755017) (lf 3457393)) (node (lf 88521357598865) (lf 58829174300683) (lf 1666395641519816786) (lf 1294366))) (node (node (lf 5033385995) (lf 12685025453) (lf 14832804051) (lf 3350935)) (node (lf 14161240211) (lf 12685058227) (lf 139103322218653) (lf 3244363)) (node (lf 120407194820755) (lf 139100906021037) (lf 59930565173323) (lf 3219847)) (node (lf 56628003282983) (lf 1053962173263995018) (lf 68727329415221) (lf 119858981978166))) (node (node (lf 95118293049483) (lf 11745452175) (lf 66526963769417) (lf 3473695)) (node (lf 10256632912558071889926) (lf 101717107957911) (lf 53332555800609) (lf 3490139)) (node (lf 121508719730837) (lf 1745097) (lf 62129722712109) (lf 1179664)) (node (lf 3825541159) (lf 43435743043599) (lf 1117027414004367540) (lf 1687630)))) (node (node (node (node (lf 1105927) (lf 138553095848026) (lf 1105927) (lf 1105927)) (lf 32438747488267) (lf 16175079625) (lf 14020102025498824900700)) (node (lf 87420906365063) (lf 32439284441139) (lf 990912328639266970) (lf 3277107)) (node (lf 6789122479188201341064) (lf 136901614182553) (lf 1612345848116068390) (lf 3342697)) (node (lf 18144022470681) (lf 5973286921) (lf 62129722695729) (lf 86871887822876))) (node (node (lf 9740205152083657170950) (lf 1053937981860438154) (lf 14295916691) (lf 8658067569)) (node (lf 1812127763) (lf 133602945163411) (lf 123709890977997) (lf 3309885)) (node (lf 50031738707987) (lf 12550824107) (lf 136905372803303) (lf 3359091)) (node (lf 123705863938201) (lf 120410416455883) (lf 134706483716307) (lf 126454441230366))) (node (node (lf 11476770955) (lf 15906349229) (lf 14832803989) (lf 3547567)) (node (lf 117108257235091) (lf 12416622741) (lf 8265136760400524181660) (lf 3440975)) (node (lf 120409073868947) (lf 851282596235411612) (lf 1630362445917274154) (lf 3359103)) (node (lf 56628003266567) (lf 7315628109) (lf 13724936103172250435636) (lf 131953610063926))) (node (node (lf 1171471) (lf 62125695688745) (lf 1794139) (lf 3195173)) (node (lf 10268893319) (lf 100617327796375) (lf 12987084341976450662432) (lf 3342685)) (node (lf 8117414157133615939724) (lf 56630151028807) (lf 68727060930605) (lf 126453501706256)) (node (lf 7046832169) (lf 12322848423038629232654) (lf 66527500640313) (lf 1917034)))) (node (node (node (node (lf 4764852231) (lf 136354475212896) (lf 4764852231) (lf 4764852231)) (lf 10994520702001000833034) (lf 1080987069697327304) (lf 139104664527069)) (node (lf 113810124955787) (lf 32439284424723) (lf 53332555817037) (lf 3473719)) (node (lf 828750302635262088) (lf 1116994424628641944) (lf 127558852821190) (lf 3506539)) (node (lf 53328528793625) (lf 1908937) (lf 1657395039200673840) (lf 119857237147676))) (node (node (lf 110512261177481) (lf 4094009387) (lf 16309182611) (lf 8657969249)) (node (lf 5570256915) (lf 1482805) (lf 121510733455517) (lf 3195205)) (node (lf 87421711769739) (lf 68723570860085) (lf 136904835915945) (lf 3539315)) (node (lf 1008894837821505680) (lf 129206375243915) (lf 134156727894226) (lf 136350046027806))) (node (node (lf 13624270987) (lf 26941189349391) (lf 1720518) (lf 3244303)) (node (lf 954862087250813074) (lf 1499191) (lf 9298167940976408625308) (lf 3162451)) (node (lf 8043618172539944263818) (lf 1532063) (lf 129207851638955) (lf 3473791)) (node (lf 127005338443943) (lf 13758980237) (lf 139104664576213) (lf 113262180548666))) (node (node (lf 43433863553039) (lf 132503030849709) (lf 12765570287955625001034) (lf 3326245)) (node (lf 10671546503) (lf 66524279136309) (lf 63229100089443) (lf 3440993)) (node (lf 18144022421519) (lf 127007486189767) (lf 132507057873101) (lf 138548129792016)) (node (lf 15637749927) (lf 15101190349) (lf 13872528070709319761976) (lf 2064508)))) (node (node (node (node (lf 10134560903) (lf 136354877866086) (lf 10134560903) (lf 10134560903)) (lf 102815948431499) (lf 1728595) (lf 139104597409980)) (node (lf 6420178585566483398790) (lf 11289668611578937106450) (lf 68725987057749) (lf 3277113)) (node (lf 32437539397651) (lf 33539064422427) (lf 1908841) (lf 3342701)) (node (lf 53328528777233) (lf 50033081294923) (lf 132506990739632) (lf 136349911810076))) (node (node (lf 1812062219) (lf 7315365933) (lf 6241820755) (lf 3227907)) (node (lf 10403111059) (lf 4094107701) (lf 139103322218709) (lf 3342661)) (node (lf 102814874558603) (lf 11658900734476825231388) (lf 1080992019110232232) (lf 3375481)) (node (lf 1482925) (lf 129207314768011) (lf 2007157) (lf 123156980039726))) (node (node (lf 7453250302387237781643) (lf 1360113478899384334) (lf 14094483606) (lf 3244315)) (node (lf 17044108140551) (lf 1396146674501730326) (lf 6376087631) (lf 3359067)) (node (lf 51131384569883) (lf 102266796621982) (lf 129207784521898) (lf 85771570872336)) (node (lf 819750800968704134) (lf 15906611405) (lf 139104933028021) (lf 128655343566906))) (node (node (lf 25840603750407) (lf 132503030833297) (lf 121510733439179) (lf 3309867)) (node (lf 1253401) (lf 66524279021593) (lf 133606435250403) (lf 3539297)) (node (lf 10551960966121102950414) (lf 13893165191) (lf 130307900154029) (lf 1245208)) (node (lf 12416524425) (lf 16174932169) (lf 16712106168) (lf 128656685744206))))) (node (node (node (node (node (lf 1204359) (lf 128657491050586) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 16175079629) (lf 68727329366109)) (node (lf 87420906365067) (lf 1080961229026295952) (lf 990912328639266970) (lf 3522863)) (node (lf 84122774184073) (lf 101717107875993) (lf 57731273482279) (lf 3424615)) (node (lf 10671546511) (lf 5973286983) (lf 1135039063399170220) (lf 131951596797976))) (node (node (node (lf 13355901063) (lf 136355548954736) (lf 13355901063) (lf 13355901063)) (lf 129205167022219) (lf 1522279351851835410) (lf 1056863)) (node (lf 11879456905) (lf 133603213615283) (lf 105180088500219139439820828) (lf 3506491)) (node (lf 32437673615371) (lf 1414162721943142426) (lf 66527500754985) (lf 3482023)) (node (lf 123705863954585) (lf 58829979607051) (lf 1666395641519816754) (lf 113260301500446))) (node (node (lf 5033517067) (lf 11879686285) (lf 16443416787) (lf 3449251)) (node (lf 14161436819) (lf 12148170901) (lf 139103053717661) (lf 3342667)) (node (lf 102815008776331) (lf 139100906021021) (lf 59930564976683) (lf 3375485)) (node (lf 56628540153895) (lf 1679437) (lf 68727597867093) (lf 123157516910646))) (node (node (lf 95118293082253) (lf 792729753094504590) (lf 53332287234073) (lf 3490079)) (node (lf 100615582834835) (lf 12416639143) (lf 12987084341976450695256) (lf 3539291)) (node (lf 6936696433977169445004) (lf 1745101) (lf 68726792478797) (lf 113259361976336)) (node (lf 2751782921) (lf 1504253957890457670) (lf 1135041812513849524) (lf 1785946)))) (node (node (node (node (lf 2617319431) (lf 126458870415456) (lf 2617319431) (lf 2617319431)) (lf 58827831894059) (lf 15101141137) (lf 14020102025498824900668)) (node (lf 113809185431687) (lf 63225610018867) (lf 120410617757850) (lf 3309875)) (node (lf 720660063086346376) (lf 833265998702641304) (lf 1612345298024710182) (lf 3391851)) (node (lf 18144022470673) (lf 1646791) (lf 1657395039200706664) (lf 100066027552796))) (node (node (lf 84122371432583) (lf 1053944578930204810) (lf 133605361361107) (lf 8658067553)) (node (lf 3422740499) (lf 133603213598867) (lf 139103322218715) (lf 3350935)) (node (lf 50031738707979) (lf 846779546229620890) (lf 132506789404873) (lf 3391859)) (node (lf 123705863938193) (lf 129206509478091) (lf 134706483716275) (lf 128653464518686))) (node (node (lf 13624254603) (lf 15906218125) (lf 16443416725) (lf 3383707)) (node (lf 99516339658901) (lf 16443187381) (lf 9298167940976811344028) (lf 3457359)) (node (lf 120409073868939) (lf 1135011022429913260) (lf 1630361895557480490) (lf 3383707)) (node (lf 56628540137479) (lf 1679563) (lf 139104933028083) (lf 136351656640566))) (node (node (lf 17043571204103) (lf 62125695688721) (lf 51133398278171) (lf 3227941)) (node (lf 12282175639) (lf 12282290327) (lf 15101304993) (lf 3318163)) (node (lf 8117414155484147122316) (lf 56630151012359) (lf 13429788191944845393964) (lf 128652524994576)) (node (lf 7046897705) (lf 13893198023) (lf 13872528070710125199448) (lf 1966192)))) (node (node (node (node (lf 2617434119) (lf 138553498501216) (lf 2617434119) (lf 2617434119)) (lf 10994736874783114616842) (lf 1008919579920498832) (lf 139104664395965)) (node (lf 113811198697611) (lf 63225878470707) (lf 68725987057755) (lf 3506487)) (node (lf 1269787) (lf 1531963) (lf 127558852821158) (lf 3178861)) (node (lf 53328528793617) (lf 1646729) (lf 16175177961) (lf 123155772080156))) (node (node (lf 900812294115631238) (lf 7315234859) (lf 133605361344659) (lf 3162371)) (node (lf 5570453523) (lf 3825639475) (lf 139103053766861) (lf 3227973)) (node (lf 120407194837147) (lf 33539064438813) (lf 136905372803273) (lf 3277173)) (node (lf 160532187676712) (lf 129207314800843) (lf 134156727894194) (lf 138549069316126))) (node (node (lf 11476885643) (lf 25841409253391) (lf 14094483606) (lf 3490065)) (node (lf 954862087519248530) (lf 31339772698647) (lf 6510338139) (lf 3277139)) (node (lf 8043618172539877081226) (lf 1499311) (lf 129758144512202) (lf 3506559)) (node (lf 127005875314855) (lf 1810637) (lf 139104664576181) (lf 119859250413626))) (node (node (lf 25840603750411) (lf 97318524493969) (lf 12765570287955625000986) (lf 3211559)) (node (lf 12282224791) (lf 66524279136297) (lf 194620672491619) (lf 3473761)) (node (lf 17044242358287) (lf 15503794375) (lf 132507057873069) (lf 85772107743256)) (node (lf 12416589993) (lf 16174932173) (lf 136905641238713) (lf 119860592590926)))) (node (node (node (node (lf 13355786375) (lf 138553901154406) (lf 13355786375) (lf 13355786375)) (lf 129205167038635) (lf 63228026200147) (lf 139104597278908)) (node (lf 7600842263877932630150) (lf 11289920813158069854226) (lf 53332555767837) (lf 3359035)) (node (lf 32437539397643) (lf 32439015923739) (lf 66528037642343) (lf 3285391)) (node (lf 53328528744465) (lf 58829174317131) (lf 1990771) (lf 138548935098396))) (node (node (lf 2885804043) (lf 11879686315) (lf 7852433491) (lf 3260675)) (node (lf 12013723795) (lf 7852204085) (lf 123709890928797) (lf 3211591)) (node (lf 120407060603019) (lf 103916399665309) (lf 1117020816129196200) (lf 3424633)) (node (lf 12081004712) (lf 1053962173398221003) (lf 68727597867123) (lf 102266795671606))) (node (node (lf 9887797121271134789642) (lf 1360112928808026126) (lf 66526963769429) (lf 3359007)) (node (lf 30238650343447) (lf 1396146124410372118) (lf 6376087583) (lf 3391835)) (node (lf 103914654638235) (lf 630857) (lf 1941613) (lf 86871082516496)) (node (lf 1035927981128999046) (lf 14832738445) (lf 136905641074869) (lf 131953878499386))) (node (node (lf 43432789794823) (lf 132503030800529) (lf 121510733439131) (lf 3359023)) (node (lf 31338296188951) (lf 11511025036863824265240) (lf 15705358563) (lf 3162467)) (node (lf 10551960965571011592206) (lf 127007486173319) (lf 139104396091597) (lf 119856968712216)) (node (lf 15637881001) (lf 13893181585) (lf 136905574121656) (lf 131955220676686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ef2416c43108a9 0x1eea3dec76b04de 0x20c63b2882f84de 0xfca419c4d907cd) (w 0xdac22a4835871e 0x20e64188594906f 0x197a41dc74f0e09 0x4ac0bc465f8e9e)) (q (w 0x20fe029809c907b 0x1452420c12b0fb1 0x1d3c33f484389fa 0x1cfc3a086f4908b) (w 0x147c2f746f589da 0x211e32f86f08e7f 0x1d34314484982fa 0x1d3c3a6484b8c9e))) (q (q (w 0x18a4426c6f10e9b 0x1a7a428c4ed109f 0x1bbc339469f8e9e 0x214e1b081b70d76) (w 0x143c42ac6490e11 0x1d363a6873c90af 0xedc24248598c52 0x2176218848490b7)) (q (w 0xda242fc74f0e41 0x16ea430c3f907fe 0x193433448638186 0x219e102855890cb) (w 0x15bc35b873b0e31 0x1bec32b456f86c2 0x962434c7290caf 0x16b42ab486b8396)))) (q (q (q (w 0x2116422872090db 0x1d623abc7570c51 0x19a633486290c9a 0x21be34187270cc9) (w 0x5ea438c0ed08b5 0x147c41c48738256 0x21d6107825a9073 0x1a2a43bc2af0015)) (q (w 0x6dc14f866b0e86 0x172419a860e8d17 0x14a42c848798c56 0xe3c22d487b84da) (w 0x1c1642f870490fb 0xe3c1c183f706d1 0x21fe16182b090bf 0x220612082430c39))) (q (q (w 0x1fd2441c1ad0fd1 0x22163f387e9095e 0x1ada443c5730ab5 0x129c1b086e90e76) (w 0x222e2b985569113 0x22363fa83470fa5 0x1bce3a4874b0de5 0x1be2447c64f0e8d)) (q (w 0x1c9c36748918df6 0x1b42449c7550d9f 0x1a1634286d18df6 0x13aa323c6470d25) (w 0x4fc0054693908e 0x1b7244ac13b108f 0x225e37886dd8e9e 0x1a8244cc64b0d4d))))) (q (q (q (q (w 0x226437246a18e96 0x1b7636e87469133 0x12f444dc3fb06d1 0x226a44ec4f10982) (w 0x1d4c314489b895a 0x130425e83688ea7 0x22861dc87e4913f 0x228e25b83ad0915)) (q (w 0x1a0a452c4af09e1 0xbcc16e48a78c92 0x55400481529153 0x1f941fa836882a7) (w 0x22ae0a4800a82ab 0xa2c1914145828a 0x22be3258696915b 0x1caa331c6470cc5))) (q (q (w 0xb7a458c5950c9a 0x1d52457c667115e 0x1a0e31486830e4e 0x193434348b384ba) (w 0x22de25b8368916b 0x199a45cc74b0e91 0x1d14336464b8c96 0xd82333c1b70d36)) (q (w 0x191433a48bb8d66 0x3042444645836e 0x22f62e785fc8ceb 0x116245fc45307e5) (w 0x25400548c18866 0x88c2ad48c38fca 0x231635086908447 0x1562463c5cf0b6d)))) (q (q (q (w 0x1d3c36448c989fa 0x1b7a3a7c6f10d93 0x18ac3f948cb8e96 0x14dc2038368919b) (w 0x17f430088cf8bb6 0x234e2e785f891a3 0x199246ac6310fe5 0x23661f588d78d9e)) (q (w 0x236e3f486330fe5 0xb44226816501ad 0x237e1dc848491bb 0x1eba470c51f0a19) (w 0x21bc0be48e389ea 0x10b422c486f84ba 0x16741ca853e91cb 0x239e334817c8a7f))) (q (q (w 0x200a474c6490e49 0x205e3cb88170936 0x23ae120824d0ab5 0x106a476c3d90b0d) (w 0xc92477c36506ce 0x23ce19d88f1841e 0xc4e18a81bb0625 0x1a8c18ac7410e61)) (q (w 0x13402980a88d47 0x23d62af859c809b 0x16162ce83d90b09 0x201247bc1f70501) (w 0xda23e2c7c50396 0x1d2c34848f98852 0x223c39648fb8e5e 0x2a447c6110e5b)))))) (q (q (q (q (q (w 0x18da47ec0f501e2 0xc33588ff8e86 0x8241088901836e 0x241623485f29207) (w 0x1cba483c5bf0f69 0x83c12f49098e96 0x241e48387b69217 0x18de31c86370005)) (q (w 0x16a231cc8b90e45 0x1d2c34047238b7e 0x24360a584888d03 0xda2487c36b08ad) (w 0x1934354491187fa 0x1aa617c89048c9b 0x1832482c1cb0a1d 0x1a7c3a349138922))) (q (q (w 0x192632486948d3f 0x245602b80590ab9 0x157248bc3b707e5 0x165248cc05300aa) (w 0x15cc2ac491b84de 0x247e2b9861a923b 0x121445bc4b3116d 0x248e07484569243)) (q (w 0x1222340c6810e5d 0x1c9c389472f829a 0x186a492c6a50e27 0x1c22493c62105a6) (w 0xa5c19146498c92 0x24a6107854c8e13 0x24962a689250649 0x1c42387c74b0e1d)))) (q (q (q (w 0x1524398c7310e82 0x1934190492b8b4a 0x2116422825a925b 0x1b52497c44b0c41) (w 0x1b0a36ac6b30e86 0x12ac44d46c38e86 0x24c62b086129137 0x16543f9851d0bf1)) (q (w 0xbe43f948399072 0x24d61b9845a9267 0x123a49bc3ef08b5 0x15842c949398862) (w 0x1c1e3a087069277 0x5523a0c37b07e5 0x122a0aac7e507f6 0xdcc1b4493d895a))) (q (q (w 0x25062568368927f 0x11624a1c4ad0909 0xcec3c9494581e6 0x1f9404c88c2928f) (w 0x230e05e84588133 0x16f42df85f90fe5 0x252e1e884889293 0x135c26c88a10fcd)) (q (w 0xa260de82889143 0x2c4a6c37d08b9 0xf3c1c78368929f 0x1164214895188b6) (w 0x1f924a9c4dd0fce 0x1fb24a9c953126e 0x60c24549558aba 0x256610787d292af))))) (q (q (q (q (w 0x179a4adc44506d1 0x25762fc8601059e 0x2c4afc0c508b1 0x2506255894092c3) (w 0x1f4a4b1c3590f81 0x6e4142496586aa 0x189c41c4285850e 0x60c27842879062)) (q (w 0x81410789548307 0x72c327867f04b2 0x1eec41887c10e42 0xd6c1ac82870fa6) (w 0x10ac223850106aa 0x254c1bd84590fd6 0x1fbc201845b02aa 0x122a143c7e50802))) (q (q (w 0xa1c26e87e70306 0x10a422c428792a6 0x137c27087e702aa 0x1162143c2870f4a) (w 0xf5c1b4864f888a 0x116c1c782870cff 0xdcc33f848a850f 0x136c3d2837d028a)) (q (w 0x1f9426b87e712a6 0xa1c22d87e909b2 0x228404a88be850f 0x1f9426d87a511fa) (w 0x123c14387e909b2 0x1e9447e88a10292 0x19fe14387e909b6 0x19fa41cc3e302a9)))) (q (q (q (w 0x13d43f648a19136 0x16a24a9c7eb117f 0x189c14b833b111e 0x223c1ca8948911f) (w 0x10c43f883550fa6 0x11b44428491083a 0xda4258879309c6 0x1f0433f84ad0956)) (q (w 0x1f9427087a501ee 0x1152447c2871142 0xda444788a1871e 0x223e33f84ab095a) (w 0x2f4005802708a9 0x223c14384891293 0x25a6447848892cf 0x259c4b480590909))) (q (q (w 0x13840aa4967911e 0x25ae0a489698f4a 0x1e944b6c18509e1 0x122c1dc87e509c2) (w 0xa1c447867f12d6 0x25a2447c9670852 0x259c214888f11fa 0xb7233fc2870cfe)) (q (w 0x16f42fc46498c92 0x17f40ff853c911f 0x11144b649678bf2 0xa1c26f87a508aa) (w 0x135c3f484dd02aa 0x14324b4c67f0fce 0x189e31385950e0a 0x1eea382c1fb0c01))))))) (q (q (q (q (q (q (w 0x112c4b6496b86b6 0x147428f87f30bf2 0x1eec41881cb0c4e 0xdac1bd87eb06b6) (w 0x100c20087ef12d2 0x1e9407b87c102aa 0x135c26f87e50fd2 0xa1c33f87e709ba)) (q (w 0xa1e389854c82ab 0x1aca313c8b10d0d 0x19fe1b0800311fe 0x1a1e14682951201) (w 0x1ace22c844509e1 0x13c2458c40d06d1 0xcc431048ff87ae 0x25be31787f492d3))) (q (q (w 0x133e267836709a1 0x1222268c05907e5 0x1bec39449718862 0x25ce21884588e53) (w 0x25d625b83b10915 0x12224bbc44b0b69 0x12bc30f49798962 0x17e40ff85fc92f7)) (q (w 0x1ee4038876092fb 0x3cc07c800a8f73 0x252e4a5848e92ff 0x17ca4c0c74b0cc1) (w 0x13a22f9c6290e9a 0x232c3a8474d909e 0x261631484751307 0x261e26b862f092e)))) (q (q (q (w 0xe8e1ce83a30cfd 0xe544c4c38f0a31 0x263627e85b49317 0xf0a4c7c24d0c35) (w 0xf0e244848500b2 0x264616d866302f9 0xd9427881af0831 0xc7c2d5499386ce)) (q (w 0x15842a4431f8a9e 0x1b7e4c086de932b 0x11e2458c4071161 0x5e24c0c3a10236) (w 0x1bd42fa49978232 0xf0237ac51f08d2 0x11724ccc3690852 0x125c23c499b86f6))) (q (q (w 0xde0fe8036933b 0xebc4cfc5790aad 0x1be639486f8875f 0x172394c5210b1d) (w 0x14c428b49a180c2 0x19a441e41d783ae 0x26963a886289347 0x1d424d3c4970e99)) (q (w 0x1d2631487490e96 0x1af41b0474b8c1a 0x1d463a3860e8d7b 0x5e24d4c2eb08b1) (w 0x1bec3ab49ab8cd2 0x1d5431449ad8dca 0x17e2393c7270eab 0x2411449af8b2e))))) (q (q (q (q (w 0x19343ac49b18562 0x26d631483271367 0x2a4dbc38308a9 0x1ac434c49b98776) (w 0x18a416d87590d33 0x115401384589377 0x26fe01083f2937b 0xb7a4e0c33b0645)) (q (w 0x26f44db49c38d32 0x27161848600936f 0xda24e3c8590e7d 0x4ac4da49c987b2) (w 0x1c9639387249397 0x147c28447278b1e 0x273e1cd855c939b 0x14d428b81f30c01))) (q (q (w 0x274e17085b693a3 0xa8e2e982a30b6d 0x139a35bc6b706c1 0xdfc28d49d5909e) (w 0x275e29685f886ff 0x156a4ecc5cf0c35 0x4ac19349db8736 0x250e1d8894293bb)) (q (w 0xd824efc12b08f1 0x137c31446bb8d76 0x278e27985b493c3 0x16d42dd82c90bd1) (w 0x17d642c85f493cb 0x14aa42cc23b0add 0x279e284850f03d2 0x1cc1f4874f09d5)))) (q (q (q (w 0x1b5636a836093d3 0x123a372c6fb0dc9 0x26cc31446fb829e 0x27ae06884509367) (w 0xf024f6c4b30c35 0x27be2ac855700b6 0x186a4d9c9b30645 0x27ce2ea89f1897a)) (q (w 0x125c4f0884d09d5 0x18a44c18476909b 0x2786255885a9307 0x2a4fac89f0c35) (w 0x90411449f7937a 0x27ee1bd845493f3 0x5ea449c8930c51 0xdac1f549fd80e6))) (q (q (w 0x1cc46c817a93ff 0x1cfe318873e91b3 0x1aa2500c0e911c9 0x137c41e46a98c66) (w 0x267626b899c907b 0x13b243dc63110f5 0x12fc4c94a038c6a 0x269e26b89a69327)) (q (w 0x213246cc4e111b1 0x18cc37a484d89b6 0x190632080028deb 0xa321c6430005) (w 0x18f4001463b8c76 0xe31f80028c7b 0x6da31fc66b036d 0x19bc0db466b8cda)))))) (q (q (q (q (q (w 0x19be33881b68cdb 0xd820dbc673036d 0x1ae41b046718d6a 0x18a63ac862886c3) (w 0x1bfa32cc6b10cb1 0x1d1431d46738e86 0x19ae3a2866a8c77 0x18f2338c7450ce1)) (q (w 0x1cec336463d8e76 0x1ac639d86b68cdb 0x19ba001c71f0005 0x1c7c1b0466f8e3e) (w 0x1ad637786d886c3 0x190235bc6ef0dd5 0x1bbc35d46418dde 0x194e35786528d73))) (q (q (w 0x190a33cc6af0cf1 0x18bc4d346438d5e 0x1aee317884c8d5f 0x21fa36cc1211381) (w 0x149c42942e585ca 0x1c942c946eb8a4a 0x1bfe06c84588ddf 0x121238fc6410d1d)) (q (w 0x1cee21884ad079e 0x16ea3a1c44512ed 0x5ea3a2c5b7088e 0x21361f6875991ae) (w 0x25de30f824d0b05 0x10ac4fd49a793e2 0x184c36e84789383 0x1b7619d849b0242)))) (q (q (q (w 0x26024f8c5d113ad 0x10744f14a058936 0x281e474859293c7 0x1462504c41d0b71) (w 0xdac28e8a0b8382 0x1cc3ac83e8941b 0x283e38785488eb3 0x1162377c5610ddd)) (q (w 0x10742444a1181de 0x236250ac1171427 0xc543664a17831e 0x286e21183a29433) (w 0x183250ec7490c21 0x22e423a85a50a8a 0x1b642d08476943f 0x16843084a218c22))) (q (q (w 0x288e12185868b43 0x289e2ab8a258aba 0x1692514c0d908b5 0x252422c4a2b9212) (w 0x28b64b6845a9293 0x214a517c0ed0015 0x6fa518c56d0ad6 0x25dc30d4a338596)) (q (w 0x186a51ac5db12ef 0xedc5134a378bb6 0x28ee20e84589473 0x288251ec5bd0bf9) (w 0x11da510c49b0242 0x188251fc11b0936 0xb4c2f24a4185a6 0x1b8618a86e09487))))) (q (q (q (q (w 0x5c40b680b901a9 0x1176011845c948b 0x290e30d8a430c41 0x11d236ac6d5084d) (w 0xe844c24a478742 0x292632186c0930b 0xda2525c0eb08b1 0x16aa526c4c70992)) (q (w 0x107423a4a4f89e6 0x175421589ea94a3 0x1c76322871c94a7 0x14a42ca81eb0be1) (w 0x29562b0860c83d7 0x116c22a80c10871 0x145252cc37714af 0x296252dc3770a5e))) (q (q (w 0x13cc2d34a5986ca 0x297e0c2845894bb 0x116a530c3770a29 0xddc22d4a6381de) (w 0x299e36b842694cb 0x1672534c4fd14b5 0x3ac22d4a6b872a 0x29be215845894db)) (q (w 0x2792538c38110e1 0x13f42ab4a7389fa 0x175421585b494eb 0x29e62eb85b694ef) (w 0x6fa53dc3c907cd 0x1ba42544a7d8692 0xef44a446e98d62 0xec42ab4a7f8912)))) (q (q (q (w 0x10cc4234a818aea 0xeaa541c4850916 0x2a161f583e70082 0x2162543c4330015) (w 0x147c2c78595079a 0xf341e4854890b3 0x2a2e322870c9513 0x1152546c51108a9)) (q (w 0x16fc52a4a8f86ee 0x2a4609f893894ab 0x145a549c3bd0915 0x247a54ac51b0722) (w 0x27ba436c57310da 0x2a5e27e8a7507a2 0x5e254cc38108b5 0xa9c2db4a9b8d26))) (q (q (w 0x16b430e4a9d8bae 0x3b4074800a953f 0x2a8e06580c89543 0x22b254fca9f13dd) (w 0x22b624485b9022e 0x163a528c39b14a1 0xe3c52b4aa58ad6 0x28ea554c365154f)) (q (w 0x10742d44aab81b2 0x2abe1cd848a955b 0xda2558c57f1485 0x288a559c4b9096a) (w 0x288e2ab855d07ba 0x85a55ac5bd0bf5 0x2a6233dc66d0cf6 0x3d422d4ab781ea)))))))) (q (q (q (q (q (q (q (w 0x213e42784ea9573 0x184a55dc1f70c01 0x129419d84eb0de6 0x2af601481dc8de7) (w 0x145255fc57f0c35 0x257255ec517157a 0x2b0629689d7088e 0x274430082e71579)) (q (w 0x15c11442e78a2e 0x15f62ab855d0afa 0x2982561c5330a29 0x112c4ae4a618a66) (w 0x2b1e29689d7158b 0x2b261b2853712b9 0x28ca565c95b136d 0x2b362fe897d11d6))) (q (q (w 0x2b3e2bd88eb0c41 0x406051810102f9 0xbc2568c52d05cd 0x17ea178c2f30516) (w 0x267a569c5dd060a 0xd0430f499f8762 0xe544ae4ad58bba 0xc542d24ad786ca)) (q (w 0x147428a4ad98ea6 0xb4e16985e695b7 0x15ec56ec34b0c41 0x2b862ed85f895bf) (w 0x15cc29c8abb0b39 0x2b96018811295c7 0x179a140c23f0501 0x2b9e4b3853d0376)))) (q (q (q (w 0x6fa574c4f30ab1 0x295a575c3490696 0x107c50d4aed86d6 0x10de21b85ba9437) (w 0x1212577c0df02f1 0xda2578c3dd07a6 0xa9c2dc4af387ae 0x10744db4af58ba6)) (q (w 0x18741a384cc95ef 0x187257cc5cf13b2 0x15fc4ec4afb8b02 0x10bc45b8afd86d2) (w 0x2c0627e8a6095ff 0x2882173c4fd05cd 0xdec28a4a218676 0x2c1612182289607))) (q (q (w 0xda4583c5db12cd 0x2c1e1b28b069613 0x2a585c08b07e5 0x23e0478b0d8116) (w 0x1b0e45d86c30751 0x2c3e225844710b5 0x17e251aca3506d1 0x28dc1b44b11872a)) (q (w 0x2acc2454a37916e 0x171414785a69627 0xda42bc8a42962b 0xd941b98a56962f) (w 0x33606680c89633 0x1afa58dc5bf0c21 0xd9426646718ce2 0x149c0e3850a8d7f))))) (q (q (q (q (w 0x1d5c3728478838f 0x2c7e51d8476963b 0x16d24a2c4351289 0x2442590c42b0ba2) (w 0x10d422c491187ee 0xb9e29682e69647 0xfca592c2c50561 0x15cc5354b278736)) (q (w 0x2cae1e8895a9653 0x153a14ec68d0539 0x76c1bf468d8426 0xdfe55b800a83b7) (w 0xdec22d80c113f5 0x2cbe0f88518965b 0x2cc606280bd1335 0x2ac2599c5bd0b51))) (q (q (w 0xc343004ab186ce 0x2b0a59bc535166b 0xd9c2c1437586ea 0x280c37c85949587) (w 0x2ce609981888df3 0x43a59dc51f0b29 0x167c58c4b3d81d2 0x226644c83249633)) (q (w 0x115259fc47d08a9 0x2d0e2188b4186e6 0x17f258bc89f162d 0x11144db4b458bba) (w 0x2d2606f8990968f 0x18725a5c6150bf1 0x19341924b4d8bae 0x2d46124861c969f)))) (q (q (q (w 0x2d4e2e485c71461 0x11da1eac3d500d5 0x3040054b558242 0x116a5acc02516af) (w 0x27fc22d4b5b86fa 0x13f42ae49ff8d92 0x2d7e19d861296bb 0x2d8609181270c85)) (q (w 0x2d8e09281290c81 0x2d9626184bf06d1 0x187a5b3c09707e5 0x3142424b69858a) (w 0x75428b4b6b8916 0x2dbe1e783c496db 0x2e60b680b902e1 0x28925b8c1f503bd))) (q (q (w 0x16da512ca7509fa 0x1532153c2a70ba6 0x278c4ca4b73873e 0x46c26f817a93c7) (w 0x2dde0ce878c96eb 0x17e25bcc8b70911 0x230c2444ac5958a 0x2b9e573895c9187)) (q (w 0x26e04b809b0015 0x1b125bdc2c90565 0x23ec16e46c58cda 0x18042de82f30b4a) (w 0x77c13348fb8bf2 0x2df61a681b9048a 0x116a5a0cb41116d 0x14fa5bfc45516b2)))))) (q (q (q (q (q (w 0x9725c0c1b904ea 0x83c42246278c4e 0xf3c20b48459276 0x2e1605f800a9707) (w 0x123c245844515e5 0x2e2616482b0970f 0x218a5c5c5bb0b6a 0x15a43074863886a)) (q (w 0x2e3e21885ba971b 0x10c42da82c90b75 0x2e4415885ba9723 0x7d40ee4b938862) (w 0x116a5cac5150a36 0x10d45514b9786f6 0x292c22481109547 0x2e6e279854e9733))) (q (q (w 0x2e525cec3950c01 0xf742c34b9f86ee 0x157458285569743 0x2e8e1bd851a960b) (w 0xfcc5d2c38f170d 0x2ea61bb8368974f 0x24025d5c37b1729 0x13325d6c1cd038a)) (q (w 0x2ebe30f861d07ba 0x16a25d8c4f50b49 0x9bc3b146a38d46 0xe6c2af855a9767) (w 0x19c63388370976b 0xfcc1b983d70835 0x2ede48485a88837 0xb625dcc8b504b1)))) (q (q (q (w 0x180440e4bbb852e 0xda240ec2f305f2 0xe4422d4935926a 0x25f4165830e977b) (w 0x185c1694bbf8bfa 0x2f0625d848a85a7 0x72c4074bc3826e 0xda42178b78978b)) (q (w 0x2f262968516978f 0x2f2e14683350641 0x74a5e6c4bf1071 0x18725e7c63b0cee) (w 0xb0c0df857b068a 0x31c2fe897d10fe 0x2f462e785b70b6a 0xf4e2ac83d30ab9))) (q (q (w 0x2f4e03a80830ebd 0x2f4c3d380710ecd 0x2f4e04188e68ecf 0x1d925e2cbc50f8d) (w 0x2f563f487a5032e 0x16d249ec3b11279 0x4643cb4bd78862 0x2f6e2bb855897b3)) (q (w 0x87c1e98b2106d1 0x17f416181bf10fe 0x16dc2da80c712fa 0x163a5eec5f9072a) (w 0xe542ff4bdf8c6a 0x24b6496862897c3 0x2f8e3f280830f49 0x8545f2c6410cf9))))) (q (q (q (q (w 0x27fe4ff86f0842b 0x2f9e23f84450871 0x1f9a5f4c67309f5 0x51c0054beb8742) (w 0xb8c18841438286 0x146a0a3c1f30586 0x13f428b42e389fa 0x24be49785e497db)) (q (w 0x86c5f7c57b0ab1 0x178e49785e297e3 0x24be24b84990f3d 0x1dde3ce84690eed) (w 0x2fce40584690efd 0x1e4237ac19f0de9 0x16725fac7d90932 0xe841f34bf78ae6))) (q (q (w 0x1e54252880c97f3 0x23fc269492f925e 0x173c30e4bfb89e2 0x2ffe27a87c897fb) (w 0x160a600c0551271 0x16f4504458387ba 0xd8c1b284d29413 0x205e49788169807)) (q (w 0x187a497c5610f5d 0x3ea2c1c61d0b06 0xda2602c459137a 0x1052204c409081e) (w 0x301e1ec83950b2e 0xf5c44f88b70999 0x122a604c44b149a 0xb2605c3bd027e)))) (q (q (q (w 0x105a007c38d001e 0x7dc2ce402d86ce 0x303e28f8590981b 0x22c2608c033021d) (w 0x290448f4c1386ca 0x30243104a418ae6 0x14b42ce4c098c3a 0x305e02c8150982b)) (q (w 0x17e260cc3150b55 0x176c4be4c1b8bba 0x307e2b9861c983b 0x11e2610c5dd0c35) (w 0x10441b44c238742 0x295c0038382984b 0x15843934c278872 0xd2430f47278c5a))) (q (q (w 0x13f44e98bdc9853 0x30ae107854a93a7 0x145a616c4970f51 0x10d40054c2f8a6a) (w 0x30ce1de800a9863 0x188261ac3d31751 0x10d42dd4c378922 0x30ee29983689873)) (q (w 0x116a61ec05902ad 0x25bc3f44c3f85de 0x13d442b875492df 0x2c760908b1c90af) (w 0x1de2620c3950a81 0xd9c20c4c4388d2 0x1cb43074c4586ca 0x11541c889b68e5b))))))) (q (q (q (q (q (q (w 0xea636283a8988f 0x1b1620084130ecd 0x16d405f82eb1711 0x2e263a2842b08b2) (w 0x2bba2c2c5390b09 0xe443004aef831a 0x15e43104c4988aa 0x313625884f09897)) (q (w 0x452627c3d90ab5 0x20c3e14c51819e 0x31562f0836898a7 0x2f9a169c44b05a5) (w 0x13c1ea4be7818a 0x3e0f3800e87ab 0x277a0f3c5d513d9 0x18b449d49df89be))) (q (q (w 0x27b63158b1a9277 0x2602498c62d1261 0x137c51f498189ba 0x27f627089fc947f) (w 0x21ca502c4dd1409 0x18d4275487389be 0x16160dc85849637 0x27524e3c631138d)) (q (w 0x13843ac49d58c6a 0x7ae31881ea8eb3 0x294a394c6350e51 0x18b45524a53898e) (w 0x316626c83e898af 0x295258dc4d91635 0x13644ea4a558c62 0x261626e898493ab)))) (q (q (q (w 0x2112379c62f0de5 0x18c442c48458c5a 0x18f432a808490b3 0x1d142f485b6810b) (w 0x1176010845c8cab 0x316e002800702a1 0x2e9a62ec4f50a15 0x144c5b84c5f876e)) (q (w 0x90c11745138052 0x1b72117c55300b6 0xf3c1e046dd8742 0x31861c1845a96e3) (w 0x15020cdc19b0f25 0xbfa631c517152a 0x20aa34dc66b0d36 0x8a2632c81f0a3e))) (q (q (w 0x319e2ac855700b6 0x1de2634c33b13d9 0xf4c2c34c6b81de 0x147c4114c6d8ab2) (w 0xe8423d4c6f9032 0x31ce1d0854e98e3 0xe263ac44708b1 0xbf442943998732)) (q (w 0x16042f18afa85fb 0x21a643480a295f7 0x1f3a63bc4470bcd 0xe5429e4c798b7e) (w 0x31f62258ae698f7 0x26f263fc51f0be1 0x5042454c818862 0x284620e8a109907))))) (q (q (q (q (w 0x156a37dc3bd0df5 0x18e449d4ba19742 0x178c30e46399262 0x178c56185e48bc7) (w 0x9242ac4ac38b06 0x9bc3af4c8598da 0x18ac3a489ec990f 0x11dc50486108e93)) (q (w 0x1d5c42586e50e8e 0x322621488b09413 0x169a645c29705b5 0x2cb4005472d8e5a) (w 0x323618785fc965b 0xc9a4c7c98f0c3d 0x121408b841d0d46 0x19a443946a38916))) (q (q (w 0x4643ca4c8f80e6 0x324e0bd88731923 0x13d461587310b4d 0x14b455e4731852e) (w 0x169c3408258992b 0x325e28e8ab48d03 0x200a492c20f1249 0x324264cc7f90742)) (q (w 0x227c2784c918256 0x1efc10787ca9937 0x327e319884e993b 0x1dec31984690e99) (w 0x2142650c1550fb2 0x4ac3c64ca38c66 0x46c3c84ca58242 0x32a64658980994f)))) (q (q (q (w 0x32ae0c981950ed5 0x37c03881cb10dd 0x1dec3b187db0f46 0x96c34283e8995b) (w 0x2ee65dc86288d0b 0x20b2657c3911059 0xee46234cb1871e 0x16e428880bf0016)) (q (w 0x112c3a18c81105a 0x25cc49c8caf06d2 0x32be21884891296 0x32ce58d80831091) (w 0x1d52426c4e11099 0x4645774cb58c5a 0x32e65c28458996f 0x161a5f7c21f17dd))) (q (q (w 0xc1407d43e187c2 0x32ee00480050616 0x32f64b785dd11b5 0x5ac0b380690995) (w 0x330641887ee997f 0x21d43e581cb1031 0x7dc1414cc384ba 0x331e2b08c2a998b)) (q (w 0x5b244cc89908f1 0x1c40bd4cc98922 0x127435c4ccb8256 0x33361188c6c8d73) (w 0x333e250849d0d79 0x13b2668c3bd0ab9 0x128435c4cd388ca 0x1c0638084f88d73)))))) (q (q (q (q (q (w 0x19120e8c01703a1 0xbd43224cd5840e 0x33662b68cd785ee 0x152a66dc13d0015) (w 0xedc5b54cdd8e26 0x117c232867099bf 0x338e093863699c3 0x30ba672c52d0bf5)) (q (w 0x337465a4c2f83aa 0x2d3c3144ce78ac2 0x23d628e88f4969f 0x33a62ba83b10ab5) (w 0x33ae27884bf0811 0x33b6309854708f1 0x18da677c9f11161 0x8141334cf181c6))) (q (q (w 0x1a9c44884ea99e7 0xcec08c84a50646 0x2a6a353c62f09b6 0x18bc26d812b092e) (w 0x33de2988bf699eb 0x22da4c0c6df1301 0x12645aa4cf994d6 0x2ab62de8aac99f7)) (q (w 0x18fa67ec5cf0c3d 0x18c463f4cff866e 0x19a633489fc9a03 0x14aa681c499109d) (w 0x3416285850f0712 0x341e17b81c305b1 0x342612f817705bd 0x18fc671c12319c5)))) (q (q (q (w 0x342419c81c90386 0x22d44da83211796 0x342e314864d0d32 0x142a678c0e119e1) (w 0x11942734d0d89f6 0x24b6107892c9a1f 0x2442688c55f1829 0x13f45e84d138bb6)) (q (w 0x1f403b86409a2b 0x346626284f09a2f 0x157448c8057174d 0x8fc124855a9a37) (w 0x30962058c248493 0xf9a68ec20f0641 0x1b1c35e83ab06da 0xb3c165861c9a3f))) (q (q (w 0x348e5408a369a43 0x341238ec71d0ae1 0x20c439470d8e1a 0x10de15684369a4b) (w 0x13c2494c3a11251 0x1abc3f34d278362 0x1c7c1504d298fea 0x20ac24b880a8543)) (q (w 0x212642484ec8e3f 0x4c631e865d0261 0x2f72150c0b30541 0x18022d8c5b10b66) (w 0x305231ec3690a76 0x239a32ec24d048a 0x34ae3d287bb17c6 0x2872696c5350a31))))) (q (q (q (q (w 0x314c3d04a1d892e 0x24ce499877c98a7 0x17f2697c08302f9 0x1652698c5dd0616) (w 0x72c45947258e4a 0x39431d865a9167 0x196e503866481cb 0x1d92503c3bd0ab5)) (q (w 0x1da2699c7e500ea 0x1eda69ac775092e 0x18dc38b4c2d985a 0x34e647b86009a6f) (w 0x2dd269dc55f0cb5 0x127c35e4d3d9302 0x21945ba449f8946 0x34fe14589b28947))) (q (q (w 0x18026a0ca6b1705 0x12544274d438a5a 0x351e033816c9a8b 0x5a26a4c2c9037d) (w 0xd2c6a34d4b80d2 0x353606881689a8f 0x33c0864d4f896a 0x34363398d0c9aa3)) (q (w 0x2ff2572c30715c9 0x2a6a9c57b0696 0x26ca6aac13d0272 0x174c2fe4d57852e) (w 0x15843ff4d598616 0x34408a47ff8ffa 0xc3429a85fa9ab7 0xd3c12581688bf7)))) (q (q (q (w 0x4b409786408497 0xdac56d8bde9abb 0x2236446879295b7 0x6fa31ecb070c79) (w 0x199c1804d5f868a 0x199e18681be8603 0x1af2246c41d0919 0x1f40ba86431a8a)) (q (w 0x83c4e54d6180ee 0xaae14582ab0fa6 0x27724e5c1910f25 0x12643c949dd841e) (w 0x4a41d3847a9ac7 0xe4e1c981129acb 0x31726b3c23f037d 0x128c3734d698396))) (q (q (w 0x12643498b748947 0x6440cb875c8d27 0x321e64387b08ebb 0x35ae3f188730f6d) (w 0x1d7a251c4a31409 0x1e8a3aec75d16ee 0x1f7a502c7d50106 0x6444cb4b779766)) (q (w 0xf3c01984149767 0x63c3cb4d6d8152 0x35c627a8c2a9adf 0x1f826b9c1950ef9) (w 0x19640804d7588d2 0xc145a2410190ca 0x1dee6ba877a860b 0x1e7c400808316e9))))))))) (q (q (q (q (q (q (q (q (w 0x65c0cf87789aeb 0x1d7c0ca875a9aef 0x1d43b441959aee 0x113406a475b8fee) (w 0x2c12226c16702da 0x15cc6334d77876e 0x35ae6b5880c9af3 0x35ee3f1812b1019)) (q (w 0x1dde3bd8bb30eed 0x1c43b4812b0ec5 0x121a6bec17d02f2 0x1a9c3ce4d7f827e) (w 0x2c2a6c0c7e11056 0x31045814b0b8776 0x3616113855c9b07 0x17d25a8cb510b05))) (q (q (w 0x2fd43eb4d878a3e 0x179663a85e497eb 0x246a572c0ef15c9 0xef4548491b8a3e) (w 0xd842b687289523 0x172417f869d0cde 0x1cf439f85f50b8e 0x212c390851f154a)) (q (w 0xd8628f872485ff 0x1a7619d820f169d 0x1e5237cc26f0df1 0x1d2a392c997107a) (w 0x32843f0473f8ac2 0x2a41cb8038954b 0x80610083988073 0x3302127c24f07c1)))) (q (q (q (w 0x13745fc439984a2 0x2fe626b8cfa87c3 0x35925d9c4db1765 0x13646694c7589be) (w 0x303e3188c0e9943 0x246a660c6331a1d 0x12f44d3491b8c62 0x2bee0de8afa934f)) (q (w 0x32ca26dc4db1535 0x6443534a9b89b2 0x28763178a1c8d4f 0x1a4a5e9c4e117a5) (w 0x1384334469389ae 0x4060c9810089c3 0x3302334c6331941 0x13746114ca189b2))) (q (q (w 0x269e2ea89a69847 0x1bba659c4df1995 0x135c50e46ef8c5a 0x1a4e0c8869289af) (w 0x347a26ec4dd191d 0x137c15544d989b2 0xb61b2802c8557 0x6fa26fcc0f1011)) (q (w 0x4843cc4a1d8486 0x232c4848a1e991f 0x33061b58916943f 0x332e038818f16e9) (w 0x334e3d8818d0f35 0xa7267dc24d18d9 0x35bc3d5429d8006 0x1e1a3aec75d0ed6))))) (q (q (q (q (w 0xdac514478799a6 0x343e360837099a7 0x360a68fcd811029 0x2c0e5818ba303ea) (w 0xc8a422c26f1089 0x10226b2c33b0232 0x2a3c1b446b38d66 0x31a624d8c68951f)) (q (w 0x1a2c33b800103a5 0x8e415c81e30cd6 0x21d44ee832504be 0x199435088a7041e) (w 0x202a000c12b0cc2 0x1ea20e9c80509be 0x21d211ccca51922 0x469244df80ea))) (q (q (w 0x65c50140018106 0x19de07988c08cd7 0x1d92345cd730f49 0x11a43be419f833e) (w 0x35be2df84d69017 0xbac6c0c44b0b71 0x328a6c1c45909aa 0x362640583590d16)) (q (w 0x16a42f881c105e1 0x1fc428f88e10b7e 0x212c39e87eb0fea 0x1d4c38389a51212) (w 0x11641b5841d0fde 0xbc66c480ef08b6 0x142c3f6820515d1 0x9b42af856104b2)))) (q (q (q (w 0x229c42a887b038a 0x147c65a82ff11d2 0xb5407e87eb0fea 0x7161ab8d890f76) (w 0x1fba17fc13f1625 0x4b431b41c5838a 0x238423b88bb039a 0x23a442a86e518ae)) (q (w 0x32d401d84970eae 0x1f4c00587e70a3e 0x117c3dd87eb0fea 0xdac20e894508ca) (w 0x3bc22c843108b6 0x36241a882f1038a 0xbc624b8930838b 0x7163f783570389))) (q (q (w 0xee424583ff116d 0x6446aa879290f7 0x188a0a1c1430f4a 0x228c1b446238abe) (w 0x2f8c4244ae986e6 0x1d944d187e710f6 0x1e9428f84690df2 0x3643f587d30efa)) (q (w 0xd443dd81c501ee 0x11a427646f981de 0x2bc12b89b49093 0x11943388d6111c2) (w 0x349403e84ed08be 0x1bc4325870710e6 0x212c3ab87531a8a 0x1e943f3812b1346)))))) (q (q (q (q (q (w 0xd643dd87eb0fa6 0x1b441f5487b86a2 0x2ba43ab8be30fca 0x116422d842906d6) (w 0x71437c835910f6 0x35341b446f98f76 0x1841ff83f9149a 0x5fc66983ea90f7)) (q (w 0x1e4c43d8be30fca 0x1a2c3d281910256 0x1b4448d876506b2 0x212c3ab87210c96) (w 0x1eec3f587d30fce 0x67c3be4b138316 0x35b41348360833f 0x18443d848b00aa))) (q (q (w 0x1e940c887930976 0x1fac1ac868b17aa 0x1be4589818b09c6 0x39237cc351038a) (w 0x21cc03e80771092 0x212c3ab86f10c96 0x3bc46040e59346 0x2144424c4690efa)) (q (w 0xd643d280e50fce 0x2ac3e987bb05aa 0x29f40b540ab8016 0xc40198a4d1a8e) (w 0x19c1a5816681cb 0x4341818307037e 0x6443c980cb01ca 0x1a2c5ea87a501ce)))) (q (q (q (w 0x2c055818b06b2 0x1be41a881c509c6 0x43606580e48157 0x11dc2c7854510b1) (w 0x119422f851f08f6 0x1fc427a89548607 0x13cc18187e70862 0x11641b5841d0a12)) (q (w 0x11a43be80ef08b6 0x1c8437287071946 0x181442587570ea6 0x16402b87eb0a3e) (w 0x2f44af4303822e 0xc0c37cc00b060f 0x9b4135869a8607 0x17d44e382bf06c2))) (q (q (w 0x1eec07e851f05aa 0x284423b42bf8fd6 0x1d5c37282bf09ca 0x6443c9813f0fce) (w 0x45c1ac868b0f4a 0x272c3d242bf8606 0x2ac15f86f88607 0x1de2055c7ef038a)) (q (w 0x71606c80ef0eee 0x1de43bd883d17e5 0xc7a15fc0d901de 0x10c43c2878909ea) (w 0x12241cd83bd083a 0x1dec25d89ab0916 0x36407781c50ef2 0x242438787570c96))))) (q (q (q (q (w 0x26ac63544e5934a 0x10ac2dc46f981b2 0x1dee0d581668eef 0x2aa3c2cd630fcd) (w 0x12ec24440ab86ae 0x1f9c63887e48f13 0x104361487b8fda 0xb1e163816e92ab)) (q (w 0x272e3ab86e5163d 0x3182055c0ab0fe5 0x1fb2508c43906ca 0x2c4e3f587f110ae) (w 0x1e925f9c6af0fe9 0xafa630c7d31346 0x10143b242bf81ee 0x1f4c3d28cb318d7))) (q (q (w 0x30b40388d6a98e3 0x101464f8d35092e 0x1d5c3258c709a9b 0x10e41ac83650706) (w 0x11a415f845908b6 0x243ab864b1946 0x31c61a887bb0156 0x3182508ca1108b1)) (q (w 0xd5c6384c6181b2 0x1fb415587a498e3 0x20944ee87b69ac7 0x268c0578d6093bb) (w 0x192c4ee87b71ad6 0x2776314864d0eae 0x217a6b0c85f08b5 0xafc22c845b0856)))) (q (q (q (w 0x1d5c651864b08d2 0x217e1a88c710156 0x1ecc3d78907143d 0x277424b89cb0256) (w 0x10b400547b3934a 0x213c2488ab106d2 0x10741ac87b31552 0x117c23282bf08b2)) (q (w 0x192c3e9885108d2 0x1eec42f80ab0eae 0xab461c47b386a2 0x217c27f800b1397) (w 0x251400547b38f66 0x24741208afa928b 0x4ac3db49dd9af2 0xe6c4c3847b0fc6))) (q (q (w 0x116420e8359160a 0x1d5c32586e5057e 0x2fcc234850113ba 0xd4442f850113ba) (w 0x217c4a280ab0f66 0x15dc5c047b386ae 0x1ece3d987e690bf 0x251648e82411af1)) (q (w 0x33e250fc36b14d9 0xef45434bf38c32 0x107456c84f50fda 0x1d3424884890916) (w 0x157c4894c398b7e 0x1fb41de85570916 0x116420e8ad909ea 0x21243be800b01de))))))) (q (q (q (q (q (q (w 0x16fc2808c3908d2 0x1fc442587470fea 0x30cc24748498fd6 0x21243d949138cee) (w 0xb261648b689093 0x2ba45b4c38f0705 0x139422c845b0852 0xd6433b87eb0016)) (q (w 0xd444248ca308d2 0x12ec0e244e58f66 0x2126234848908b2 0x25c63d9897109c9) (w 0x71427f84b513c9 0x10c422c891301ee 0x1d343ab84690c96 0x12443d984e506a2))) (q (q (w 0x3dc42441c592e2 0x1d34325843108b2 0xd444b884910eae 0x7163d984e5038a) (w 0x139623482bf08b1 0xafc50883591a99 0x11a427280c50fce 0x1eec3ab864b1a52)) (q (w 0xd5c0e280ab06a2 0x5340a7800a857f 0x13961ab87ba829b 0x1fd43f6869d0f25) (w 0x4fc08b84e50fa6 0xafc0a686770016 0x19dc005414d838a 0x53415f89150d3b)))) (q (q (q (w 0x34aa0a6c501038a 0x35c43f842bf81b2 0x21263f687eb0fa6 0x2122489c2cb0699) (w 0x11fc2148a430abe 0x1be44d284590e1e 0x11a41ac83570f76 0xd440e2811710a2)) (q (w 0xd3223fc14d0f66 0x2c52086210276 0x24542ab8b810902 0x1ecc23f857313ba) (w 0x2ac280814d06a2 0x1244242414d838a 0x3bc405874c88ff 0x164242849108b2))) (q (q (w 0x1ecc43184310016 0x12060e2814d09fe 0x15d42188d830909 0x15c09f855b0ae6) (w 0x714271800b00b2 0x1ecc0a684810156 0x28420a6c1c5060e 0x3bc2718bd5080a)) (q (w 0x12061ac81c58d16 0x1fc43f38d6f0fe9 0x2f540c58cbf0662 0x43a37cc30309c6) (w 0x1be406580ef01ca 0xc0c24080cb1402 0x138c1ac868b17aa 0x3960a6818b0156))))) (q (q (q (q (w 0x1a2c077895f0389 0x53405580e506b2 0x71624b8b1e81cb 0x2d3c23b83311991) (w 0x1fb42dd820f083a 0x269446584ff1ac6 0x21b2240c7a50256 0x11dc23d84910736)) (q (w 0x1fd42408459083a 0x1f9c3d2812b038a 0x1844d288cb0fa6 0x62c055800b01de) (w 0xc0c2718bd50d16 0x2a8a240c14d06b2 0xd4424082ad01ce 0xd643dd868b0606))) (q (q (w 0x21ea073c0e5029a 0x358c20285bb083a 0x1fd444387e709fe 0x3bc05587e7038a) (w 0x45c0058c3d00ae 0x232c2718bd50d16 0xc1c0a68143134a 0x39407383590f76)) (q (w 0x2ac0778d6081cb 0x62c34580611a9e 0xd645ea800b0606 0x19dc0a684e301ca) (w 0xd64181889501ca 0x132a072c14d01ca 0x6743b240e78e86 0xd5c07241438f26)))) (q (q (q (w 0x5361488bac81cb 0x2d6a0cec0e50fe5 0x17543bb41c581f2 0xc1e2e88966855b) (w 0x1212240ca6f1071 0x10a44db46778766 0x1dde224810e8df3 0x122a3d9cad70831)) (q (w 0xf0a424c3b3029e 0xef424246778cee 0x10a441c48638786 0xe04012851a90db) (w 0x36416d48879532 0xfd44d3883892e3 0x2b5e1a987ba9547 0x1d0c4f28b2b1445))) (q (q (w 0x2c7e63e896695d3 0x111422589fb12cd 0x211603a88449703 0x60622c81810911) (w 0x30ce1b3842f0785 0x2c8a61cc0950311 0xde422b4c3d81e2 0x2a4e0a48a9288af)) (q (w 0x1efa638cba91059 0x1e3e3e5878f11e6 0x14b428b81f10b09 0x69c27841f1992a) (w 0x23ce21589b68b0b 0xc3c3004c7d93e2 0x275c4e8852d0bbe 0x173c5df8cfc8bbf)))))) (q (q (q (q (q (w 0x33265b284f0997f 0x13c267cc35b1755 0x25046194d4d9282 0x358665889409867) (w 0x358e4db84fd1715 0x22c26b5c1a309e1 0x284c3914d6d98fa 0x44c16680d69427)) (q (w 0x15cc4f74d6f821e 0x360e1ec85569ae3 0x20a26c4c9330f81 0xefa6c5c6310c56) (w 0x26b46114d8d87a2 0x1fd431581211b1f 0x1f9c3c987ed0fca 0x36460aa87f30fa6))) (q (q (w 0x8e011802108b5 0x1fd42b0862d0db9 0x1e4c3f387ed0fca 0x209a36ec1550fde) (w 0x1eba413c62b0c5a 0x364e3d487a7130a 0x36560aa812b08ed 0x22c26cbc83d0dbe)) (q (w 0x11a42fa4d99897e 0x36243f9877d0fd2 0x32ac3d54d9b82aa 0x1e920cac1950f02) (w 0x6363c9877d031a 0x554090833b1131 0xc7449848998742 0x1b943a3854d1846)))) (q (q (q (w 0x32d43ab884b0e26 0x24c60aa85610c5a 0x2d523a6c1550e99 0x34fc5044cab935a) (w 0x1d0c2694a0982aa 0x134e54b84fd07ba 0x10743878b9b1715 0x4845044b9b934a)) (q (w 0x11142778bfa9a7f 0x3642277c4d3136e 0x124460183171ada 0x13be6cc8c0309de) (w 0x36461b183650995 0x55418b8b9b130d 0x1fa41d0820f06b2 0xd6c3dd87e70fda))) (q (q (w 0x1f94277896f187a 0x358e61e8d629737 0x11146cec3d70995 0xc5c1ac8d631b3f) (w 0x1fd45cd84ef1b22 0x358e36f8c229737 0x5540e5868304bd 0x1fb40958d8e8d07)) (q (w 0x12443f387e50f4a 0x554277896f1736 0x13f41ee80e69b1f 0x2d1c26540e7952e) (w 0x232c57b8d949b43 0x39c6c88491134a 0x2e6c3d2815509de 0x1f9c2778d8f12de))))) (q (q (q (q (w 0x36441eb8da089df 0x14e44e24af781ce 0x1fb41d08930938b 0x124427787e50fde) (w 0x34fa5cdc7e71263 0x36546c94d3f8676 0x368627787ee9b1f 0x209c2488d3f0f25)) (q (w 0x2fa40e34da389de 0xe145a988bb17d3 0x2a5c3e087eb16ca 0x18442af856b0b8e) (w 0x150c2cf84910c26 0x1d4c38389a51172 0x294451245c782aa 0x29b2512c15514e6))) (q (q (w 0xbcc6c480eb0726 0x22ec5f486448727 0x361c2f884430d7a 0x1fac28f8c570726) (w 0x1f045b28385144a 0x12442e383350672 0x232c5cd85430b3e 0x212c39e8721134a)) (q (w 0x13bc41387530e0e 0x68c26184bf1b42 0xe4e1ac81551b46 0x27941b584f31399) (w 0x36543f5841d08aa 0x130c1c987a5144a 0x12446d08da3097e 0x1c1c4d288cb1736)))) (q (q (q (w 0x55427788270ea6 0x32845a943938fe6 0x23824f2c80f0b8f 0xdb46ae87c7039e) (w 0x27945a981b71942 0x26dc20e84750752 0x15b42e4812f06b2 0x1eaa097c1550ad6)) (q (w 0x4ac09787a70b8e 0xd6c13687ba825f 0x4bc29487a50b2a 0x184c308812b0fde) (w 0x269445c88cb1412 0x212c39087571122 0x4be0aa87530e0e 0x117c518860903d5))) (q (q (w 0x147c4ea8ca117be 0x1f943f787eb0fd2 0x1c8439e812f066a 0x5543ab884b1122) (w 0x364407387f3104e 0x150c27784910726 0x17e2097c7e71736 0xe4e25f84c31876)) (q (w 0x39a1d4c0870015 0x24c458084d316ca 0x2c444b34529825e 0x11dc18d89ba8b8f) (w 0x36407b841d0f82 0x21f430882f308aa 0x171c2de8b9d071e 0x5544d288b91196)))))))) (q (q (q (q (q (q (q (w 0x172620e88a08b8f 0x2d942e387a51b2a 0x232c2488d3f0f26 0x288a2e3c155134a) (w 0x11d41cd89670b5a 0x232c24889b7083a 0x171c6c88931134a 0x554277812f0a52)) (q (w 0x14a605f82e4825f 0x4bc2e3c62d0fdd 0x14442da412f89de 0x24bc3d844ef8bf2) (w 0x24be27784548c23 0x1f9a498c4450896 0x20aa097c7f5025e 0x291c3d7482b9b16))) (q (q (w 0x24a62b0892893cb 0x1e62504c3a11329 0x28960aa898516aa 0x30f422c80f71715) (w 0x26944658a249463 0x1f943f38a2582aa 0x12441c78455083a 0x291e09784c5113e)) (q (w 0x21c246ac8d50fdd 0x22c446a487186f2 0x291e09784bd148e 0x1f02528c1551095) (w 0x2c060aa8d891376 0x1f9c588c9850fd9 0x2c425a9c8db0922 0x2d4c3f24b9b8922)))) (q (q (q (w 0xdac419879696a7 0x107461184550242 0x1d5c51288cb0da2 0x1fb40aa83a1134a) (w 0x124446d87e50fce 0x236c5cd4a25948e 0x13242638a8f083a 0x289452387e70fca)) (q (w 0x291c5a94b9b825e 0x2e6c27f8a31083a 0xc0c3f44a31862e 0x32644ef87aa8607) (w 0x2fc2dd4b539022 0x2d4a5cdc4591716 0x2fa64d288cb109e 0x107422c80ef1735))) (q (q (w 0x361e2088a4c9933 0x27925f4c15517d1 0x2fa24f2c1551b2a 0x26b44f24be98922) (w 0x236c2488a8f083a 0x26b60aa84c70992 0x2d4c6c78c990d15 0x55418b89a51196)) (q (w 0x2fa43f289ad09fe 0x291c46d812f0922 0x26b63f38a251462 0x2e7a4f2c0cb1679) (w 0x29dc1ad836906b2 0x2a5c27e8ab707ba 0x107441b88e0944b 0x1fbc3e08b550396))))) (q (q (q (q (w 0x5543f587f30f26 0x1d4c38389a51196 0x10341ac81551463 0x12f41ad83690f76) (w 0x26b451284910982 0x227a523c7e9025e 0x236c46a8b3d881a 0x291e0978a4716a7)) (q (w 0x11dc20e8c6108b1 0x329418b89a51196 0x2d4c523849102aa 0x13143f44a47825e) (w 0x291e523812f16a7 0x13f41ee8a770999 0x291c3f34b55952e 0x2e7e1eb84cc948f))) (q (q (w 0x31864db8be9888a 0xd8c35f4c9989c6 0x26b45aa8c990d7f 0x213a64cc4e3025e) (w 0x55427188db0922 0x5544274a47948e 0x363e44f8c609b17 0x363c6d0c40d0d7d)) (q (w 0x210a6c7c573152e 0x2d5444f8395071e 0x55465587969b47 0x12444db841d113e) (w 0x3dc51887ba8f2f 0x28c60aa887d06b6 0x10745188ca51305 0x368c3cb838f08aa)))) (q (q (q (w 0x26b409784911b1e 0x1e5e0978b5302aa 0x236c46a84c51b1d 0x28c43cb87e69463) (w 0x32643cbc12f135a 0x9fc08a819e96a7 0xd2c0df81f703f2 0x2ca454f834902ca)) (q (w 0x62c2b983691142 0x31420b2c4c70992 0x7d40a381bf0066 0x16dc5ea868b1086) (w 0xddc28d857b0c2a 0x62c54b84fd144a 0x287c286414789c6 0x1f0428f81cb1b36))) (q (q (w 0x1eec3f587f30fde 0x1d4c38384e306b6 0x29340a38a3106b2 0x291c3cb8b5302ca) (w 0x7d60aa812f135a 0x277c11d839d0add 0x1b9422f8bdf0b2a 0x1d5c4ea851f0e42)) (q (w 0x1e943f987ef1096 0x7d43f287eb02aa 0x28c42a186050922 0x5945268147070a) (w 0x26b4523879716a6 0x227a0a3c7e7025e 0x7d62e785f9072a 0x7d42e78be9125d)))))) (q (q (q (q (q (w 0x2e7a0fcc12f028e 0x7d40fc84ff14ee 0xb920fcc12f028e 0x13fc62385b7086a) (w 0x7e45268533177a 0x173c2fc88bd062e 0x274a0fcc12f028e 0x23ac1a642e58b9e)) (q (w 0x1afc5d78b2b0596 0x22f42e7831703ea 0x18d43f7439d888a 0x5543f4884f0adf) (w 0x67e0cf87e88f2f 0x4d40b380610f2e 0xc3c0058349059a 0x29b407b80f5030a))) (q (q (w 0x365c3d54797886a 0x15bc6c5484b9006 0x6fa425c0d91096 0x1fa4345830b1aa6) (w 0xe445de87971096 0xe742628a4d0a6e 0x7e41728c47083a 0x17e44be88bd0922)) (q (w 0x4be09781470b9e 0x2a5422d80251729 0xda20a3c4fd06ee 0x7e62b98a9f1142) (w 0x20ec2af872117bd 0x13cc2d6850b0c3a 0x1e5e46687f4873b 0x1e4c3d28ca91349)))) (q (q (q (w 0x20ee0aa87e50fda 0x212e3cb849106aa 0x20943db89811ae9 0x1f4a427c8010f3e) (w 0x278a425c12f1096 0x1cfc4c2870f0b7a 0x2b2a466c3a1134a 0x4bc3e9498187ae)) (q (w 0x1fbc59d87ea935b 0x134c4c049d58fe6 0x1f9c601884b09a7 0x23360aa88cc9097) (w 0x35b2413c8271055 0x20ae42584cf1806 0x128a4c0c3530fa5 0x1e4c3f687a517c6))) (q (q (w 0x1eec4b2884f0fca 0x62c09784911302 0x24c418344a38fce 0x213c2518bfa909f) (w 0x133c4258c031056 0x1d82251cc0309a6 0x1f02267c76d0396 0x134e5f187eb0d06)) (q (w 0x27a2415c4451b01 0xd4c4d6484b82aa 0x5546b1817a909f 0x243e20e890e9263) (w 0xfb24c0c45f0da9 0x2614367841d106e 0x2f8c4f1c3a10eaa 0x12443dd83550fda))))) (q (q (q (q (w 0x36643e987e512de 0x554251884f025e 0x107458849e98fce 0x1fba512c9b7143f) (w 0x1e5c3fa87ed119a 0x28c64f484910fca 0x2a3c2d68a6116c9 0xe4e25f84c30726)) (q (w 0x21da523c1d51a59 0x146a54bc5bb137a 0xcba0ecc38103b2 0x30140048139045a) (w 0x59a116c1bf166e 0x42c08480e919b6 0xf7c11681b9061e 0x180422585af0996))) (q (q (w 0xd442888355125e 0x2bd422c89bd08aa 0x128c1c9884f0fa6 0xfaa084ca31025e) (w 0x367c084422d82aa 0x4262518a310726 0x6fc4be844b1b39 0x1f4c0848343067e)) (q (w 0x28c409784a30726 0xfae6188a968213 0x17403688930459 0x35541f581bf043a) (w 0x25bc5ca89d106d6 0x1f4c3f282a707be 0xd4444381550726 0x4243a184cb0fa6)))) (q (q (q (w 0x4bc5188393109e 0x4263f38d8d0946 0x1f9a1c9c1971095 0x18b446643df9462) (w 0x1f7c3ea87dd0922 0x25c45de43eb8fc6 0x17f42fc828b05e6 0x1d4c2de86470b6e)) (q (w 0xd440aa87c30e96 0x13fc40087ff0b8e 0x1b8c36783e88b5f 0x5546c984750106) (w 0xd543f683a10b92 0x2d942d783530f76 0x4241ef812f07d6 0x4be24884a313d2))) (q (q (w 0x4bc1efc5c70fe9 0xf7c512412f93d2 0x4bc6c884910fca 0x4263f389e90212) (w 0x88a097c4f31609 0x128a111c3dd07a2 0x51c57443eb9b32 0x103c1cc45af89fa)) (q (w 0x1fac3e08be31166 0x26b40aa882706aa 0x2d9408483eb0b5e 0xd4442787bb0946) (w 0xfae0848af7135a 0x90c09e8343065d 0x288c4f783c10b0e 0xe3c2fc84550b5a))))))) (q (q (q (q (q (q (w 0x2d9445884c3072a 0x128c08489ad097e 0x12fc2d888a0897f 0x128c08483eb16ca) (w 0x128e1a889ac87d7 0x25bc26943eb87d6 0xf742ad8355040a 0x132c11187bb07a2)) (q (w 0x206c0e587cc8447 0x2d1c11189ac897f 0x4241f58d9101ce 0x2bd44be8c8c81cf) (w 0x39a084c4450896 0x3644ff40e78946 0x88e0aa8a9b1636 0x1f9a1f5c1550ea5))) (q (q (w 0x1fb2261c3551076 0x39a2d7c7931a7a 0x235426145b1967a 0x130e4d685b10922) (w 0xd5424888db1075 0x130e3f384c3135a 0xda22e3ca4b0ef9 0x29dc2608353028e)) (q (w 0x26b407384fd16aa 0xe6403a86268b93 0x103c371c7ef0eca 0x1fbc44f81cb0a3e) (w 0x1f9446a87eb0fe6 0x26b42d883530f76 0x1f0407384c30b92 0x1d4e35f8c608b63)))) (q (q (q (w 0x130e2d884c30b92 0xd5422c8353057d 0x12443f68985083a 0x88a15fc1550fca) (w 0xd543f787a517c6 0x131c264849103f2 0x13143f487e5068e 0xafc1a987bb01ce)) (q (w 0x13143f388db135a 0x2a3a0fcc0e70986 0x278a0a3c147143e 0xe7422a422382aa) (w 0x9a40548919071e 0x5943f7851f0c4e 0x1fac0e582230fda 0x2c5f18061028e))) (q (q (w 0xcc1a989e50f76 0xd545ea868b10e2 0x1fa452681f90316 0x1f9c3f287f30f82) (w 0xd1c26384c90922 0x130c26288db135a 0x5544c1414781ce 0x7e62b98c0882cb)) (q (w 0x6fa111c5cf12f9 0x88c15fc3450682 0x173c4d68109175e 0x426073814703ea) (w 0x2d1c1cecd5f175d 0x39c0a385cf135a 0x11141ce44c38d7e 0x25f418584c3125e))))) (q (q (q (q (w 0x26b40fa8109117a 0x42607381470b9e 0x301a0fac97d037d 0x2be42e785f9098a) (w 0x42426484c7098a 0x128c07389ad028e 0x26dc5a38c2681cf 0x1a7c36c410981ce)) (q (w 0x29645b2414798d2 0x128e68f87b4873b 0x5f20bcc15502f1 0x554276417d82aa) (w 0x13a60aa84e88987 0x5fa0bdc15502f5 0x55423c417f82aa 0x11de0aa847688f3))) (q (q (w 0x13aa23ac15508e9 0x55427344eb82aa 0x11ee0aa847a89cf 0xf9a1f4c15507d1) (w 0x5541f643e782aa 0x13b60aa88e687db 0x26422d8c15510dd 0x55450145c982aa)) (q (w 0x1a7e0aa89968c4f 0x17ca35fc1551375 0x55431445f382aa 0x1f0e0aa89a48c53) (w 0x1d523abc1550ead 0x554542475582aa 0x1ffe0aa89b48fc7 0x288240dc1551355)))) (q (q (q (w 0x55453d482782aa 0x1bce0aa86f29077 0x2c72425c15510a1 0x554393484f82aa) (w 0x21460aa88568e4f 0x1bd242bc15515b1 0x5544e346f582aa 0x221e0aa8aee90df)) (q (w 0x1d2a342c1550d09 0x554649474b82aa 0x23360aa8cac9127 0x26ca3a4c1550e91) (w 0x55465b48e782aa 0x25c60aa8ca2925f 0x32d24c1c155193d 0x554673499182aa))) (q (q (w 0x26960aa8cec932f 0x1bba496c1551259 0x55468546ef82aa 0x26b60aa8d029357) (w 0x22ca4d9c1551771 0x55469548b382aa 0x26ee0aa8d44936b 0x4024e3c155169d)) (q (w 0x5545a4410182aa 0x27a60aa8d5693c7 0x1c9239fc1550e7d 0x5546be472582aa) (w 0x17d60aa85f493ff 0x2c4a072c15501c9 0x55443d4a0382aa 0x2ae0aa80aa90f7)))))) (q (q (q (q (q (w 0x268a1b0c15506c1 0x55469749a382aa 0x19ae0aa866a943f 0x16c20aac1550339) (w 0x2504084419d8396 0x28964d7861a9443 0xb8443f4a318bb6 0x233646687be85c3)) (q (w 0x31f253dc1930ec9 0x1fc445883650802 0x1f4c19d8d1c950b 0x2a3e3fa87ed0f26) (w 0x227a54bc40d1281 0x2a6e2e785f90a6e 0x2a7e0bc883d194d 0x1982565c07302f9))) (q (q (w 0x334c1164a2b9456 0x2ba6030816895b3 0xe72577c4af1551 0x119c35e439d8962) (w 0xb3c187446188c2 0x2bd61b5822c88cf 0x1a1257bcb6108c1 0x8b257cc3a1041e)) (q (w 0x5f2506c25d141a 0x20c1164b1195b2 0x2c7624a84ea9627 0x14f259dc8d70459) (w 0x4640bd453d977a 0x10f405a867e9693 0x2d3e219899a8cff 0x13aa5a9c5db13ad)))) (q (q (q (w 0x15dc60a474f8e9e 0x2d5652886f08aef 0x5fc5d7c8650c51 0x2fa60c584f09773) (w 0x2fee030813502d1 0x122a601c20f0ffd 0x2dbc1f94c078296 0x16ac370847a96df)) (q (w 0x30c62df87f48dc3 0x2236095811b1119 0x187a630c07307d1 0x31a62ee85fd0596) (w 0x15c236fc6df08f5 0xf441e04c7d9a6e 0x1b4c432817a87a3 0x324e699896a991b))) (q (q (w 0xf7c4b784010826 0xdbc5d682149933 0x10c11b80b30576 0x16ac284850b063e) (w 0x11ec63985490b4a 0x232c38789090e0e 0xe8427a86cb0d9a 0x1cc64c87a48577)) (q (w 0x1d941d082bb07d2 0x10743f587e50826 0x17e428e84290fce 0x167c56489b7088e) (w 0xf7c4588401150a 0x1fb215dc79712de 0x111c4d782bb13de 0x2b2428089b70852))))) (q (q (q (q (w 0x101c3cb8a850b3e 0x25bc1ef88b10802 0x1cc59d8aca8577 0x2cec0c287a49677) (w 0x116422a80d906d6 0x167c0c582bb1582 0x104c3b28797150a 0x25bc1ef84010fca)) (q (w 0x13c45638b46830b 0x2b2420088b1030a 0x1e5c4b78a850b3e 0x100446d418587be) (w 0xf7e2b787e88577 0x187a3cbc9111072 0x17f408582e9177e 0x176c5c0889d172e))) (q (q (w 0x61446a83df160e 0x292c1ae496f86ca 0xfc4289830f04ce 0x111422c845505d2) (w 0x90412283450bf2 0x25f42fe82cb037e 0x6144b782bb0bb6 0xb2c0df85810c36)) (q (w 0xaec2ed85fd12fa 0x144e0c2879712de 0x17e40c285970c39 0x25bc15d85db0a26) (w 0x17f215dc1850f2e 0x28cc30f45139466 0x2d2a3cbc185159e 0xc2c301496f8a6e)))) (q (q (q (w 0x5ec3d24a85997a 0x162c2a44b3b97aa 0x68c3c9458b8a12 0x2e06090812b0f4a) (w 0x201e4038d1d191d 0x1f925d6c32f06b9 0xa6c3704bbf8576 0x82c63e46e18846)) (q (w 0x4b43704c7d8426 0x6fc184887e825b 0x231c2da82c3018e 0x1a02063c8db030a) (w 0x34ca184c1cb052e 0x23c43e946818576 0x21943268b3b180e 0x16f427a85a50e6a))) (q (q (w 0x1fb420e81170662 0x12145c38c090c36 0x105c1ec8b831502 0xaec0168afd0fe2) (w 0x1b8646d818507be 0x2514192820f0fd9 0x9441ef81850662 0x98460a487f8fa6)) (q (w 0x23c628185010ab6 0x9d413c8c21037d 0x2bf61ef88db030a 0x24963e98b811249) (w 0x8f611e82370649 0x13c259dc4c11561 0x30862628b81835e 0x1e5e2fe897d0f2d)))))))))) (q (q (q (q (q (q (w 0x20c647c4e50f81 0x1b9c432817b110e 0x221e0738aa88dcf 0xf7c15d8185113e) (w 0xe6c3cb4c9988da 0xf841f385db0fda 0x19943b286cf0812 0x3641b58179142e)) (q (w 0x23540c2845908aa 0xf7c64c84f10316 0x1e5c46a4c9f8236 0x102459b81b28f2f) (w 0x1e5c2ee85db037e 0x13c446a8185159e 0x42c45e479787be 0x285c1b58a5708b6))) (q (q (w 0x61420487650366 0x13c446a846d02e6 0x46c0ac83df1932 0x11ec1cd8796942f) (w 0x1b9c23682bb10f6 0x311458381b10efa 0x46c64f841d142e 0x5cc15d818502b2)) (q (w 0x3264278818b11aa 0x7fc63d415987be 0x295c45e88d305ca 0x23641d0836b0fda) (w 0x235423681850eb2 0x1d9415d89930316 0x13c40ac8793035e 0x18820ffc3df1932)))) (q (q (q (w 0x223467e8aa91392 0x5643c9899303fe 0x614302846d1932 0x5661ef88d50576) (w 0x1cc56588d707d1 0x10244a8876501b2 0x1224278818b0852 0x22141ef848b0736)) (q (w 0x5643f386050ade 0x211c0d941ff830a 0x2cca172c0ef01f2 0x57c3e9861f052e) (w 0x10741ef84f11906 0x1f4a373c185090a 0x21242d48759852e 0x2e7400585bd06d2))) (q (q (w 0x6cc08580ed0bfa 0x116c17287c10dce 0x2364330836b1212 0x1fc4204876513fa) (w 0x2dac42e841d0852 0x1f9c0b988d5090a 0x56444284f10316 0xf7c0c286050ade)) (q (w 0x2522172c1ff022e 0x7fc17280590906 0x28b20acc1590fce 0xaec1e78419071e) (w 0x61425784f10352 0x255c0ac87a507be 0xf7c0c284af09e2 0x1fb20ffc1590f4a))))) (q (q (q (q (w 0x1a942ad86cf07c2 0xcc41a683230482 0xa5c0c289270c42 0x1e4c3f387d30242) (w 0x295c1b587f10346 0x7fc554836907b2 0x1e9427881a9188a 0xb961ef82bb02b2)) (q (w 0x120e15d8c930459 0x20c41028d3304b5 0xaec1ad855b0f76 0x32fc1aa82e484b7) (w 0xf7c0c284f1034e 0x1f0446a81590f4a 0xe8427a858a85cb 0x1c3c383825b0fda))) (q (q (w 0x1b4c36586cd116a 0xe442fc86150906 0x1fc452b87eb06d6 0x12f40738a59081e) (w 0xf7c15d8185113e 0x1f9c0ac87a50fde 0xb9212dc8d503fe 0x5643d2825b06b2)) (q (w 0x6a42078c9a84b7 0xe4607387f085cb 0x2e741ac81f303b9 0xe541c7851906b6) (w 0x234c0ff8aa88907 0x96c1e78369072a 0x1e9417282bb188a 0x61446a83df02b2)))) (q (q (q (w 0x6241ad809e82b3 0x103444f896c813f 0x96e2628d6a83ff 0x19220ffc1ff0309) (w 0x13d4624850f05e6 0x2b443f589b70396 0x167c15d87ed0a06 0x36422a836b0f76)) (q (w 0x177418743df88b2 0x2b8c4db89d71a86 0x7fc46d83df1142 0x292c22c80f70f82) (w 0x56415d818506b6 0x311c2fc41ff883a 0x326a25ec9d707bf 0x185c604456f881a))) (q (q (w 0xaec0c288a1097a 0x197461288f68b17 0x22844db8d43182a 0x12f42ed835b0c42) (w 0x162e2c581850576 0xf5c2ad80090781 0x247c440835505c2 0x13fc16181bf0ae6)) (q (w 0x16d429c852d0b72 0x1fc445e88d30b9e 0x15ba324c2bb030a 0x192446d86a594be) (w 0x5640c2846d03fe 0x12bc0c041ff883a 0x61446d87e70ade 0x22c42ed84bc8303)))))) (q (q (q (w 0x7fc0c081850576 0x3502366c159083a 0x176c1a68245184a 0x61430d89270c42) (w 0x15cc1e146d38576 0x4dc36986e78afe 0xaec2428489121a 0x348430146d3830a)) (q (w 0x31223cbc185197a 0x13d4184483183ee 0x1fb4568820f0fd6 0xc263dd87f10a06) (w 0x211e2d38a1907d1 0x24742ad84f30736 0x187434085bd0612 0x9d4122823f0f76))) (q (q (w 0x9a414b8831037e 0xd6453587c10822 0x1e5c46987f10fa6 0x1f9c36988b70a6e) (w 0x7fc0c086cd030a 0x2d2c1aa8159083a 0x1f9c36988b70a6e 0x10740ff81810d9a)) (w 0xffc159030a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(1,220453289410566),(7,1188999232510689289),(17,1171591),(22,123159598186640),(27,900821639964467334),(28,435805674616520401644369838214),(38,6494024117452704669832),(66,23575750664013640577925126),(71,113809252556943),(76,87420973473870),(77,113811198722191),(79,510079659085119510680716787846),(85,74962256289190918019350625),(92,8117414157133615882380),(99,604188189753744392773382275201),(102,64383048328715367900954771),(114,74961887142613322904313953),(115,133605495619790),(128,130869503709918554684006414),(132,1035949424961503432),(134,626446022704158281875865084041),(150,4243192539749424783379),(151,8670879544034477555811),(152,27202970889757340920266758),(161,85771571437601),(162,120407194820742),(163,37783396492986988307562525),(166,2332732137901572505995236178280458),(169,981886983952629915),(170,9150620989088540393569),(172,16107184207),(178,576511335945879578),(188,1288047087694594070),(189,1288047087694594062),(190,1288047087694561294),(191,1288046537603203086),(192,9150670543529526173786),(193,123709823377563),(194,2064513),(198,86871888822305),(202,1008893188151312417),(205,85768416796697),(206,255032272593907155633241767950),(207,123155504037921),(219,222104838832168),(226,13893034119),(227,13208413748962376736809),(232,10847144907794660253719),(233,911198831170329092483483123760),(235,1085494518957400233),(236,127008761045127),(237,1040455772629557383),(243,1139544312226996437),(245,13873608934620694192169),(248,623997044324487282064853745838),(250,136905573695660),(252,1139543212648104124),(255,87419832131663),(256,128103306305670),(266,17531121683048928624328710),(273,139104933011625),(278,183623744012302),(279,130305752514731),(284,981871590654828571),(286,1414190210337841178),(292,129206173704365),(293,5111711970866114490478215791067284),(295,138554573168781),(301,139103321710749),(320,797232803033186448),(322,131953275027600),(323,1914089222441615402),(324,1080963428250878096),(334,17531416866987303042629638),(336,34456525915544701768908806),(337,1121529913046130869),(339,1121529913046163637),(341,601694174053453080856019460127),(342,139104530112690),(349,1695873),(351,139100906021032),(355,66497856869826268782346380),(356,139102986346675),(361,134706416558269),(368,102266997989522),(369,1094503917571063974),(370,139103321710737),(371,9187573055923731357870),(376,114852565058373787260248124),(382,299606879753503323454850826265),(383,986399382491603083),(384,4427475311459307946008),(385,123155906789409),(386,139104932520117),(387,9187573055373639852232),(388,5050919227134694551313931389296688),(393,136351858475160),(394,3449203),(399,7505387856700126030729720984199195),(432,576527280341049392),(442,1121523315976560841),(447,127004264513674),(456,121510666289266),(457,38689205310393034637303825),(460,131951059410991),(462,1089998118517973149),(465,27506161805062804009533446),(468,716152614832693382),(471,1139539913509298381),(481,8634067138824709456076),(488,995415378242396298),(489,129207784546474),(490,111611974123661),(495,1121530463070601422),(496,1504261105521385542),(499,183623744045126),(500,183623744045070),(501,3440768),(502,1504245711217672206),(516,15101231249),(525,72543814313632103021019278),(539,1094498968963309715),(550,465519862336850895076083253388),(555,115462211027079),(558,14094033031),(560,1837521980254421017),(563,1103483625746530456),(570,1558296054712647754),(571,1558296054712647706),(572,1558296054712582170),(573,1558295504352788506),(575,120410617757789),(576,133605763965078),(577,1121523314298445958),(582,990912328102002771),(591,1837521980522823709),(593,5111781306086415294320222111416352),(606,1121530463808798926),(607,8855473083357954695207),(609,1585337444088872992),(615,8486322008206566809616),(616,932353984919879819),(617,69520835506141548071215146),(619,563013731606028348),(620,67797402372312750923445173886997069834),(621,38689205310367193228328982),(622,38688983890906357032017937),(623,91277847339953085911261201),(624,4722722284834474115089),(626,1499182),(627,1585337444088905816),(628,12987084341976316444704),(629,1585337444088905760),(630,576478346570022926),(631,9187577560622601748679),(649,1121530460318826664),(660,102266997989527),(670,1080992019109970070),(671,9150670557827942449320),(695,139104395993248),(699,9187564045425672847533),(702,71032730754029767500349595),(705,9335151511563211866284),(706,123709823377561),(709,9187564045974019235969),(720,940873120095320660024565923891),(727,579403089887133719752108924942),(728,14508844000472858901004302),(739,14094163992),(740,16926990841650492131688462),(751,75264524642109967161540760),(753,9335169527061367193780),(754,1117027414004105366),(761,576527280542253112),(762,576527279736946744),(765,1121530463137374361),(776,8855491084563197567006),(785,1139544860908814445),(787,1585329197751664672),(788,3539072),(795,213856219643910),(796,4612194984015327363120),(797,216055242899462),(798,76473745650164370754699433),(799,213308745809960),(800,222652312666118),(801,224851335921670),(802,224853617901608),(803,3449143),(804,75264524583554372288389234),(805,3514655),(806,3547451),(807,14832803990),(809,3350797),(810,9298276039463032750258),(811,3514641),(812,3547409),(813,1292603469383696432),(814,1121528813870096557),(815,3383583),(817,2547999),(819,1121498024121827481),(820,12987052816778052313120),(821,12987016787981636984849),(822,218256548134952),(823,220455571390504),(824,3099404326940413845510),(825,3187043),(826,990912324880752787),(827,8634067138824709456011),(828,3350823),(829,32038452888361113923944458),(831,28110587807869520008265734),(832,79173494628367),(833,4722830383870988599310),(834,2914918856409968099342),(835,17833685210871661313736710),(837,86871619936289),(838,13355924648406880313355),(841,4722803382063359827982),(844,3547447),(845,2103172047373022330904),(846,120408805294214),(847,10551803340134145040406),(848,3416379),(849,544759813427198308464242081834),(850,1139543211977097375),(851,4612122900030191558685),(852,13872496542762679066649),(855,563003285842886688),(856,218258695880776),(857,123705796771985),(858,3318099),(859,3318109),(860,1824026575072108616),(861,563003285842427935),(862,224306009833544),(863,576491542320398358),(865,32039633624114613744893962),(866,1085491215857999887),(868,3383631),(871,3481935),(872,3514703),(873,616566985609883415658057949313),(874,4206235996809310306322),(876,11585118278274758623261),(878,76171182126839191989092411),(879,1292583126337929242),(880,37555234685434904737244954295712210958),(881,72540862415688911043289126),(882,3514715),(883,76473450488742895968469198),(884,37480131907821365445066780),(885,36573880323514957748928556),(887,68727060914224),(889,4612172460517417549853),(890,36574175471427282584936465),(892,1035948325114331336),(893,1058466323049701515),(895,1720343),(896,222109000056931),(898,136901547139241),(899,3449191),(900,11585073225236054728730),(902,1010267275345448851108805279782),(903,3416427),(905,3481963),(910,37480832969660159670714408),(911,9298276025712023183453),(913,13651153631026661179442),(914,86446239585456102966550550),(915,68727060914280),(916,13577312604388663763017),(918,316950433269082905973854011442),(919,990912328639144083),(920,287236849716500806075570118703),(925,133605764063437),(927,4722929496602325114972),(928,127007486197902),(929,133605831188693),(930,133605831123122),(932,563016481593065532),(933,576529479565672540),(934,576514084792107040),(935,1508776250423607328),(936,15200693646216236204092),(937,8486511201733591023772),(938,3473536),(939,3506304),(940,102262299353139),(941,8043708236831480209423),(942,1008893188419747873),(947,927828394320977935),(955,7859263322892843270280),(957,56825306493165181198278796),(962,119857237205085),(963,8855148809893817745441),(964,1139531116342124698),(967,6369256027706776000641441565368346),(971,9187541525777798832257),(985,76171514204273410408284304),(988,6715398548333900587023),(990,8264925050529462878257),(993,3408000),(994,8486484158686758821927),(1009,100957481266341228218777670),(1023,576493191252230170),(1027,52176945458194211648724393209652174875),(1029,83571004678233),(1035,1135030266030686301),(1037,576478346570055702),(1038,8560325134194445836313),(1043,7708172398800220013494626989596701),(1045,133605495578802),(1046,16309248198),(1047,95665095319569),(1048,1121511769426501801),(1049,1504255607157899334),(1050,113813011112078),(1051,1720391),(1052,15101231311),(1053,1504253408134668358),(1054,10551947470165694996502),(1055,6420237140058287759494),(1056,8264979067335235330075),(1057,1094503917638443206),(1058,37783101309046414865981457),(1059,35063091961357398421422094),(1061,70375254458400),(1062,23879015370781403396653070),(1063,4722780864068108902429),(1064,4722884455657577693222),(1065,3099395317540793450536),(1066,3481959),(1067,576524531696156754),(1068,7464233779847732975262145941504072),(1069,1058466873409683663),(1070,133605428519114),(1071,9150670557278186627245),(1072,14228775057),(1073,8117553796213143863435),(1074,3547423),(1075,129758144512043),(1076,13613913316773089886216),(1077,11142297321521979711530),(1078,123709756694735),(1079,544999334170386520),(1080,13490135175),(1081,10551947470165694996494),(1082,11142315338119512449038),(1083,1094477525801844870),(1084,14020088512500382261301),(1085,12766200861180406939674),(1086,1646742),(1087,777494657245019666799711871002),(1089,88521223381088),(1090,121504357154906),(1091,121510666289353),(1092,29017651170518961222123548),(1093,1139543212648317130),(1095,16712007797),(1096,3514721),(1097,86446239585456102966550542),(1098,120407060603014),(1099,2892123),(1100,309517351981630540618521722909),(1101,123709890977999),(1102,139103322103968),(1103,139103322218696),(1104,1720521),(1105,1139531116141191322),(1106,139103322202272),(1107,3481903),(1108,1396217593001721878),(1109,986375739971616902),(1110,777500098112323837167787278395),(1111,1292563332980850710),(1112,16175079636),(1113,4722830383871055749134),(1114,3547439),(1115,139103053766856),(1116,3416445),(1117,213310893555784),(1118,139104933011640),(1119,128650578813027),(1120,14698070163),(1121,120960977617043),(1122,2580791),(1123,1139547611231699122),(1124,1094504467595583658),(1125,3416411),(1126,38219077857660543034895253730585075744),(1127,9335174032310597918945),(1128,1139547611097473208),(1129,139104933011688),(1131,2744607),(1132,2914900833214291722257),(1133,16644833409),(1134,121508719665298),(1135,990912328639307915),(1136,13208413754460270542886),(1137,8633787858466026315806),(1138,14295416979),(1139,576493741612089370),(1140,3481969),(1141,129206173802669),(1142,138554573168812),(1143,131956429463696),(1144,75264561580639609352175791),(1145,1094501167584100552),(1146,132502963200105),(1147,833263249520951440),(1148,120410684883144),(1149,616564261504849560192244039702),(1150,10671546506),(1151,15101173920),(1152,1918659564040838266886),(1153,32340684347767820887670790),(1154,13208332681418425950255),(1155,9298275992726473170974),(1156,3416435),(1157,11142315338119445266446),(1159,10067009607),(1160,16174973135),(1161,851282596570955932),(1162,129207784136843),(1163,1058466322848465038),(1164,129207784038539),(1165,13577348635934461386769),(1166,1139543212648317098),(1167,1139544862318485724),(1168,1139531116342493384),(1169,115462009725075),(1170,4564002723179489224994332432891951),(1171,139104060407989),(1172,896306371543924372040243961903),(1173,35063092006408789468790858),(1174,4722848401019082522671),(1175,10551803352778528759833),(1176,264946977058585738679398121486),(1177,136349642858551),(1178,116562125750422),(1179,13893197974),(1180,133605361270938),(1181,1657393389933256752),(1182,1058469622188712090),(1183,116562125750471),(1184,123709890977992),(1185,1058469622188753101),(1186,76473450479738993235148974),(1187,85770296074299),(1189,120410617782426),(1190,115462613680263),(1191,945869731268804746),(1192,14228742294),(1193,128658296430691),(1194,32039633624114613744893967),(1196,102261762416683),(1197,121510196510920),(1198,1135044011537268948),(1199,10403102867),(1200,85222218612870),(1201,1302582),(1202,1302586),(1203,1121530463741853896),(1204,139104060407869),(1205,1302574),(1206,123709823377559),(1207,9335174030111306129609),(1208,66526963761184),(1209,16309248150),(1210,1139539913039519898),(1211,9335151511563212128460),(1212,1013430326775750810),(1213,1139544861244612796),(1214,16712106153),(1215,12282159242),(1216,299615947471990259758389592082),(1217,66526963793952),(1218,4722848418613416312911),(1219,563003285842837578),(1220,127558852616358),(1221,15503794342),(1222,1099011915513651410),(1223,139104597278893),(1224,28455182449),(1225,1080987619922919581),(1226,13356005721448725102666),(1227,563012083009732650),(1228,7785453852792479875210),(1229,127007687565462),(1230,12765709902292852490266),(1231,1139539913509396685),(1232,61057026490673648194666635),(1233,4722776342873476685846),(1234,63145347830456800377835441619514777626),(1235,76473524289237686672859340),(1236,14094360755),(1237,316950431165883833704062992415),(1238,576514084724539421),(1239,136905574195437),(1240,56221766037669437796352171),(1241,576487143736950822),(1242,7600842271573506523158),(1243,126457931743432),(1244,1058459725509836934),(1245,576514084724908064),(1246,1720455),(1247,932356186828890247),(1248,133606166667471),(1249,1950088878576943126),(1250,136905372393641),(1251,576493741612023834),(1252,15906537672),(1253,133605830877331),(1254,13208413754460270772294),(1255,129207784259659),(1256,136904701657257),(1257,9187577560622870356153),(1258,13577920662914649292848),(1259,136905574195431),(1260,1139547611231781084),(1261,129758144053323),(1262,626472622208528154501192302766),(1263,12765561280205473407007),(1264,8670983144970466771151),(1265,16926990841650492131713038),(1266,720662262310920328),(1267,891425031574052344718489616454),(1268,4722884429816101527578),(1269,9003002017000365203609),(1270,14020088512500852293692),(1271,8707921672962785788108),(1272,1121529914053157077),(1273,1139544312227045589),(1274,1139544861982859464),(1275,14094057610),(1276,851282595832750218),(1277,15503868111),(1278,10551893412126692425745),(1279,708167595791243854139286085654),(1280,14295441555),(1281,8929278100440655380518),(1282,7600896314764337471503),(1283,1062978719373934731),(1284,109412398870107956041179215),(1285,127558852591655),(1286,827035228664883611583922954254),(1287,1878060425422848074),(1288,73148498570856949995421830),(1289,916142128071627735384957280306),(1290,120960976576539),(1293,34759974995184208725999622),(1294,130304208887976),(1295,10551893420373096783894),(1296,1035951624186085576),(1297,9298240006267967611082),(1298,1139547611298930908),(1299,9298240006267967471818),(1300,1622039),(1301,1292596872448065618),(1303,84122774159498),(1304,1139547611097432277),(1305,103916265373864),(1306,76473745650166570851860680),(1307,9335174027361318961352),(1308,76171182131347190535807180),(1309,1228883),(1310,16711614581),(1311,12765709898993713274909),(1312,1139543212648267957),(1313,9335169527061367455956),(1314,544757697290793403921059741836),(1315,1121523314097250473),(1316,179771359182854),(1317,14094164121),(1318,139103053611165),(1319,1666456664415027250),(1320,3383424),(1321,1139544310682984601),(1322,114852565094406983399596124),(1323,133055538430150),(1324,133056410894537),(1325,132506655146185),(1326,1666456664482406450),(1328,136904701657289),(1329,13289054361),(1330,15503794326),(1331,1801502528748806162),(1332,1094507216374653129),(1333,132506990485680),(1334,13288857753),(1335,16309198998),(1336,15503401095),(1337,76171477315286115515269330),(1338,1094504467595583690),(1339,139104530219221),(1340,1139544311555596466),(1341,79167052046361),(1342,1139514621117661341),(1343,1058466873409683659),(1344,1085496717980950733),(1345,990912328102027398),(1346,9187523506978356928641),(1347,120410684342406),(1348,1630361895557636173),(1349,198465338834984),(1350,128108608643282),(1351,94909975052706117683920943),(1352,1094503916765421707),(1353,1058466873409265803),(1354,127008761258150),(1355,132506252452059),(1356,15503376519),(1357,9335174031211086225629),(1358,1139544311555645621),(1359,86445058993852977741291542),(1360,10268893322),(1361,9335147007963584798927),(1362,74961665795205130460020768),(1363,133055538430153),(1364,16242131145),(1365,679959),(1366,1666466566462398514),(1367,120960977158219),(1368,9335169527061703000269),(1369,121510733349021),(1370,136904768422005),(1371,15503450247),(1372,13288857735),(1373,136904768364713),(1374,8560329705972183711912),(1375,1139544862318362829),(1376,9298280542513911357651),(1377,626472622208523650349258932396),(1378,1135044011537268957),(1379,9298280542513911357661),(1380,1135044011537342665),(1381,10551893412126692392977),(1382,1121530463406080189),(1383,1139539913106604205),(1384,1121528813870399662),(1385,1139547610493149365),(1386,1139547609687875765),(1387,1531950),(1388,183623743627278),(1389,111229698818183583327068231),(1390,1139540462862180509),(1391,1139539913106366621),(1392,139104932921557),(1393,1139547611097555113),(1394,824251651280019601),(1395,76171514204273412018962632),(1396,66496823744058005491163275),(1397,139100905865373),(1398,133055538430023),(1399,1139543761733001417),(1400,130306826453197),(1401,14832795848),(1402,183631797149710),(1403,240187269025021027455676391430),(1404,32342123337929554938683406),(1405,9335169527061702738093),(1406,8707872130065598111873),(1407,76473745663681217957617864),(1408,9150404799263593086998),(1409,1117024664487215311),(1410,8670987639222433071242),(1411,1139547611030405333),(1412,9335174029561080414408),(1413,1058459725174284427),(1414,932325396946477190),(1415,1103511116020621519),(1416,12323713114164265476110),(1417,1504245710949048351),(1418,13651153627726985224245),(1419,76473708765686172778922184),(1420,119860660609139),(1421,12987016787981905813536),(1422,12987084341976249245728),(1423,76171514204273412019036360),(1424,136905506963669),(1425,16308682899),(1426,851282596369686674),(1427,113812742193227),(1428,1139543212648112304),(1429,121510196502728),(1430,127007485673606),(1431,1044962120431968425),(1432,127007485812883),(1434,136904768299161),(1435,136904701190297),(1436,5903674262249538740366),(1437,9335169527061703041229),(1438,139104395993309),(1439,121510733373638),(1440,1139532216458166479),(1441,133605361311945),(1442,139104932528309),(1443,1035949424625959112),(1444,10551803340134145040398),(1445,1139547610829095133),(1446,1139544312226742453),(1447,1040451924338589843),(1448,9335151511563211866289),(1449,1139547611097522389),(1450,2891904),(1451,116008611299462),(1452,116009685147786),(1453,13892763783),(1454,1094503917571096746),(1455,114852675792881974466011165),(1456,1842004685268148230),(1457,1824007878944710662),(1458,123709890822301),(1459,932356186829086859),(1460,126457663250566),(1461,120960977551507),(1462,1044962122311000233),(1463,8634058125027579117706),(1464,119860593516682),(1465,13355929156954645700650),(1466,10551947455322220896270),(1467,8855274904080005603375),(1468,1139531116342476954),(1469,1103514961828012178),(1470,38219138714800128892264596842663231622),(1471,13288923274),(1472,123709823361169),(1473,1008919579853389968),(1474,98416425255046),(1475,120410080870554),(1476,133605831123130),(1477,8966135548799832473746),(1478,114852675792886373519163437),(1479,133605831172274),(1480,133605831172277),(1481,8966135553747634798738),(1482,8523413684433464967302),(1483,15503843478),(1484,7859141725703306944662),(1485,1094498968359354550),(1486,16711753912),(1487,1008927827197329564),(1488,76171182131344440615600298),(1489,127008761307302),(1490,120410080862362),(1491,986402131404865678),(1492,127007821758663),(1493,8523413689381267292294),(1494,56826228938466804081344666),(1495,2351232),(1496,13651113095330943262802),(1497,10551974491763392094230),(1498,129204025663563),(1499,1878064824006098994),(1500,576477796478664718),(1501,11437499272096421175334),(1502,15638012054),(1503,1056846),(1504,1139531115805253786),(1505,1139531115805270173),(1506,8486511180284925698087),(1507,9335146996416699236506),(1508,1121528813870399654),(1509,11585118260682304167978),(1510,123709890879645),(1511,30829600828698431366184966),(1512,9335174031210683580598),(1513,4722722293080878473238),(1514,123155906691105),(1515,134156727894235),(1516,8264843959344266731547),(1517,1085496717980573866),(1518,9187577560622870315190),(1519,1657386792527921249),(1520,136905573867704),(1521,113260301246479),(1522,164378196393990),(1523,133055739748507),(1524,15101296673),(1525,119853948723275),(1526,1094503917638443174),(1527,1139539913509134509),(1528,1139539913509036205),(1529,9335137990317962666160),(1530,8265123232005697019962),(1531,1139543212648366256),(1532,12765583798204147130397),(1533,66496823753066854013345931),(1534,1139547611231781052),(1535,8486321992267675230262),(1536,1094495116310208651),(1537,4722848400468722704410),(1538,945855987910377618),(1539,990912328102273183),(1540,139104060244156),(1541,1058466873409249419),(1542,1085497268139139241),(1543,13577348635934797389872),(1544,7416311777694326096017),(1545,16175079625),(1546,1121528814205984944),(1547,7490215850328657715346),(1548,1896078671618916402),(1549,139104932921525),(1550,139104932765865),(1551,1139544862318485692),(1552,139103321694353),(1553,12765628834750780792858),(1554,16174973073),(1555,73148498570860252624437448),(1556,1139544860908757149),(1557,13355929156955920621615),(1558,9298140884736309698590),(1559,1121523315976298665),(1560,138546586230899),(1561,73450877631245545411035336),(1562,8671010170416454492330),(1563,139104060145757),(1564,7637672709877644050571),(1565,1121524415823773900),(1566,16308756627),(1567,13289054375),(1568,136355549880488),(1569,5829855740962542395422),(1571,128108541395150),(1573,1139539913106628796),(1574,123709756276893),(1575,129206375235754),(1576,6789217058629136621704),(1577,7600878300365559554063),(1578,1139545409590984885),(1579,1657393389933232205),(1580,1504255607157899278),(1581,837756402579759239),(1582,13208386729564038815782),(1583,1058466322848104590),(1584,1504245711217352721),(1585,9150666051479267508390),(1586,9298276032309361516649),(1587,8707921672960638042284),(1588,139104932823221),(1589,16174931984),(1590,9298240006267967209642),(1591,9150639029324163661929),(1592,1094501717742616780),(1593,13355924648408021327914),(1594,12765628834200420605963),(1595,1135041812513841332),(1596,9150404784419448447030),(1598,2515296122368783587787465577086982),(1599,113643749955257346237980728),(1600,16309248135),(1601,990912328102273181),(1602,9298240006267967250602),(1603,8855148803289835233310),(1604,132506252435667),(1605,11437499272096421175318),(1606,1508723469435748366),(1607,442414),(1608,981870484633411611),(1610,75264524642109965081100456),(1611,136901546647657),(1614,8633913996085943459883),(1616,12987052816778924777545),(1618,711654509138894875),(1623,133606300934298),(1624,16309248201),(1625,86441553675605619815735313),(1628,115460734533766),(1629,9187311814154826997899),(1630,134705208270977),(1632,1058466322848006215),(1633,747786514375139103323181146126),(1634,1080965627274182828),(1635,109412398870107956040917039),(1636,123708481208477),(1637,10551947463568558104593),(1638,9298240006267967193133),(1639,1837537373954220104),(1640,1058470171944239243),(1641,581655),(1642,15089702393262884872232),(1643,1842038771873669164),(1644,123617277286611945135743031),(1646,1914089222441812010),(1647,1058466873409659027),(1648,36573585112556085078188038),(1649,1751932692720738310),(1650,1121530463808970936),(1652,1085496717511073962),(1653,123705796829329),(1655,1121529914053157089),(1656,1751930493697449994),(1657,792729752825872427),(1658,37782510941167465194053654),(1659,9335137998015349260457),(1660,8523413689381267169414),(1661,76171182140359338062487722),(1662,1139547611231649980),(1663,14314948153214964662301),(1664,13872496542763753201720),(1666,891425031574052344718489354278),(1667,11437526291494759424041),(1668,6288294709540321106910483858055195),(1670,117581244339748101895807014),(1671,1837511533753065478),(1672,1121528813869989997),(1673,1139547611366039759),(1674,9335174031210683621558),(1675,1823983689688825871),(1676,139103321718941),(1677,8670987648569691422859),(1678,11585037196439035723823),(1681,626472924403067052012930293960),(1682,86441553765684210439553055),(1683,123709823328401),(1684,1135026959375073312),(1688,139104932503705),(1689,113259361722383),(1690,9298140877039728304144),(1692,9187523481139364069520),(1693,1292663393774084144),(1695,73446966471072129072193565),(1697,136905372786872),(1699,76472675437228434505547921),(1700,134702188298408),(1701,66498483964537087903039633),(1702,123709756604576),(1703,66196547657538609962229900),(1704,55617266144289887205113992),(1705,9335174031210683146397),(1708,136905506594969),(1709,7859141725703172726920),(1710,1824007880823758854),(1712,133605764079835),(1714,11585118260681968443421),(1715,98967926169768),(1716,108203104088588605979025455),(1717,123709823377565),(1719,64078972100324597892792456),(1720,76473450479738995181469900),(1721,83569393541151),(1723,71032730817082911062605962),(1724,76473450479738993033724076),(1725,9298140900131283918875),(1727,8117553796212875042955),(1729,129207784546506),(1730,1058470170803527819),(1731,1139543211708227729),(1732,136351656902713),(1733,70375254491168),(1738,12765561280206010277919),(1742,1135030266232520916),(1744,1085489020862537884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b360c2896f11b5 0x9d430e85bd0611 0x9a441881bf048a 0x1e5c1ac8a6b0f82) (w 0x22dc29b88d30d9a 0x61446d81590da6 0x8a2366c14b0fa6 0x155c2ad824911e2)) (q (w 0x52436685731652 0x14dc469848f0296 0x236c0ac86d3116e 0x13cc423414b830a) (w 0x24742de82970d02 0x8fc30e87d30f76 0x6fc122835504ea 0xd6420887c11062))) (q (q (w 0x1fc42b98b290f2e 0x1b4c45b853711a6 0xe6c0c288db02b2 0x1a0434246cd8296) (w 0x83c535841104d2 0x236c36988b70fa6 0x52c1cd818502b2 0xd544b586cd0fda)) (q (w 0x1b4c45b85371696 0x52e46d8159030a 0x1fac2de84f51255 0x1fb42af8a5b0bf2) (w 0x236c46985030fe2 0x1b360c285730736 0x15fc3668ae106d1 0x180a369c18511b6)))) (q (q (q (w 0x176c603861f1226 0x2f0c46d8369116e 0x17e446d4831830a 0x1f0439887ba908f) (w 0x27143e9835b0fd6 0x18540df8c0714b6 0x20c442385bd0bba 0x234c3f885030da6)) (q (w 0x15fc2c0855f11b6 0x1b4e0c285730fda 0x15fc369853711f1 0x61446d81ff02b2) (w 0x1140a646d38296 0xc84285854f0166 0x193442a871310fe 0x169410787350e66))) (q (q (w 0x13d411887d30f76 0x6fc198834506b6 0x18843f885bd0fda 0x1fac55f8a81124e) (w 0x28dc45b8aff0a02 0x147429b85390a5a 0x16720a6c18511b6 0x12dc118c621048a)) (q (w 0x8c40c24731830a 0x20c630b85f88463 0x9a413a82490611 0x16f41ac8a6b0f82) (w 0x8c423e88310c3a 0x236c4698731146e 0x29aa118c7d3030a 0x8c40df88b71576))))) (q (q (q (q (w 0xc2646d81850f2e 0x2bf41f486810f75 0xe6c367859d184a 0xd342d48bc30e66) (w 0x186c31085bd0bb6 0x27143e082970612 0x1e5c3e98231037e 0x1b4c0a688d30fe2)) (q (w 0x236c0ac81ff0296 0x30220a5c355030a 0x17e452b8617071e 0x61446d88d3088a) (w 0x9146128d38829b 0x61430d86210bb6 0x5640a6859d15fa 0x309a0a6c14b11b6))) (q (q (w 0x2764118c61b0bb6 0x14dc0a582bb030a 0x236c0ac814d0a5a 0x11140738c268613) (w 0x53429b852d0612 0x52c46d81590576 0x61406388bc829b 0xdbc6ae40c791b6)) (q (w 0x1b9439c850908f6 0x1c4438a85cd0e0e 0x1fc427a85491256 0xad456a87d3018e) (w 0x13fc21d85db088a 0x14b41b481bf0fd6 0x181428e85370a72 0x236c2f58159030a)))) (q (q (q (w 0x24aa184c7ed0742 0x1fc41d084f5111e 0x17360c288db11a6 0x1fac5a98ba90a29) (w 0xc2446985030b9a 0x16042bf85730fda 0x5640c2814d0abe 0x52c3f388db03fe)) (q (w 0x140c1ad8ad0829b 0x2be44b243098ae6 0x1a0413487e70fda 0x7dc0df82750f76) (w 0x275c2ee852d0c02 0x167c1848c25182a 0x2d4c0a5814d0c92 0x17360ac818511b6))) (q (q (w 0x30241e880050905 0x9142e6855b0c42 0x30540fb81bf047e 0x14b42ee86010612) (w 0x167c15d818513ae 0x52c46d814d0c92 0x5342c5430982b2 0x12f21e8c15911b6)) (q (w 0xe8427a892b0b7a 0xf442af85730fda 0x53432483090fd6 0x61446d814b0fce) (w 0x52e0ff81590576 0x2b840a588b102b1 0x6140ac8597029b 0x5360a6818483ff)))))) (q (q (q (q (q (w 0x534467853713e9 0x6140ac814b03fe 0x61459e8158829b 0xd5449241ff8296) (w 0x52c2b7835b0f76 0xcc41d0818502b2 0x186c30f87ed0abe 0x6140ac81ff123e)) (q (w 0x111c35241ff8fce 0x52c0ac81851162 0x32240c041ff83fe 0x5640a681ff08da) (w 0xab4458414b8296 0x56459e88da829b 0x2fac1f44181830a 0x15cc36783c30fda))) (q (q (w 0x187c3108665088e 0x1d941a380731596 0x60445884130366 0x1fc459d8c8b0fa6) (w 0xaec16d828b029a 0x56446d856f0316 0x1df406f8d89030a 0x5360a587a50f82)) (q (w 0x5640ffc4130ec9 0x1a5c3258acb11b6 0x1e943be80df029a 0x236c2b7818b0296) (w 0x5363e0818502b2 0x247c184c44708a9 0xfa41d083d18fda 0x2364332836b0d9e)))) (q (q (q (w 0x62c3f3811b16ea 0x1e9403981850ade 0x236c0ac88b10296 0xfa446b89fc8907) (w 0x12145bc839b022e 0x22c420684830852 0x1d943c980730302 0x6b40c5814b0f4a)) (q (w 0x6140ac856f0362 0xdac1e8448391b6 0x1b3c1f4822d0742 0x62c3d288730cca) (w 0x52c1a887d31162 0x120c0a681810ade 0x5360c2815911b6 0x1e24373815f0c41))) (q (q (w 0x1cc0a687e70852 0x22c420981b30eca 0x1e9415d84830302 0x56446d856f0296) (w 0x32341f4414d830a 0x6145188c2482bf 0x2d1a0c0c159029a 0x1044612818116a6)) (q (w 0x6143d280730eca 0x5340a581590576 0xf462ed89ae8303 0x6fa241ccbd0bf1) (w 0x166413c82750f2e 0x2b2a25ec14d02b2 0x115406c841d1456 0x1fb43f584f508b6))))) (q (q (q (q (w 0x52c3d28b29182a 0xe3c0c288d30fe2 0x10443b285f90b7a 0x162e0a681590a6e) (w 0xba45f38b7b1759 0x185c22d84550182 0x12f40fb8281030a 0x2e742fc86150b16)) (q (w 0x14dc4698411071e 0x12ec259830306d2 0x52c0ac84af096e 0xda2140c185029a) (w 0x6fc2ed85810e62 0x27140c28ad30bf2 0x348a25ec159029a 0x102c37045cd8ae6))) (q (q (w 0x10a457f83690a02 0x12f42968c470fd6 0x1eec14081810576 0x6140a6815906ae) (w 0x1884122858a897b 0x14dc56981bf0b02 0x5340ac89c5097a 0xfb225ec281030a)) (q (w 0x116c245836b0736 0x5f40bd80d9022e 0x1cd439988650d9e 0x6144c781f48b17) (w 0x13d444587ec83eb 0x1f4c1a98ad10fd6 0x16942d484f3052e 0x18560a68159030a)))) (q (q (q (w 0x187c2fe82cb03e9 0x2b8c45f41f5830a 0xd1456881bf0fd6 0x5340ac818506a6) (w 0x2aac2d442cb89e6 0x1cbc60246498b92 0x6fc2d2830d083a 0xa5c3e983450596)) (q (w 0x12f43e082f30c92 0x6040a587a50b16 0x173c3f885dd0b7a 0x5340c2828103ea) (w 0x10745d887ec8597 0x311c3f585010b9a 0xaec3008d430a6e 0x52c3d2858b02b2))) (q (q (w 0x173c3f885bd0302 0x5340c2828103ea 0x107436686148b9b 0x18842bf86e706d2) (w 0x1fc42e685f70596 0x7d42de85db0b9e 0xaec25e87c10b16 0xa040c0814d02b2)) (q (w 0x7d60a587a5030a 0x1fa2165c58115b9 0x14e459a44bd8d16 0x6fc65e8c288b17) (w 0xc0c16584bd0b16 0x5340a5815903ea 0x1b9a0fac281030a 0x101c2068a370852))))))) (q (q (q (q (q (q (w 0x61414081f51162 0x7d60a681590576 0x234c4e88ae30a05 0x235c1f642818a72) (w 0x1fb406f83a102fa 0x1df41b587e70f82 0x18042ed830d14ae 0x7d40c08ae312fa)) (q (w 0x234c0a587a5138a 0x6140a681590a72 0x5642c584bc8b9b 0x15bc2e6814d0296) (w 0x5640c285cd0316 0x5642b781848b17 0x361c0c245cd8316 0x17341818bd502b2))) (q (q (w 0xb2c0df45f78296 0xb2c69881be8c2b 0x173418184bd0bee 0x5340a58159030a) (w 0x13d450745cd8b16 0x21cc3f8855f0cc2 0x1f4c67e86250742 0x290456a83490fda)) (q (w 0xb2c3f581bf197a 0x5340ac81850a5a 0x1e942e6858b0302 0x17de0fa87e70296) (w 0x6142fb84830c29 0x120e2c5814d02b2 0x15242a78a8918f9 0x13d4387836f025a)))) (q (q (q (w 0x1fc43308931109a 0xe8406388930256 0x2b543f684ff0fa6 0x18140de8cbd1482) (w 0x17340c08589030a 0x7d43f3814b0f4a 0x56429687eb0906 0x8c44db40c7829a)) (q (w 0x31c0df858113b2 0xaec0c285370a5a 0x7d42c5814d02b2 0x1f9c08d8792818f) (w 0x234c576884c825b 0x4b40c2814d018e 0x17340c081f50906 0x1fb2118c14b0f4a))) (q (q (w 0x8c41cd83a1159e 0x5340c285f90bb6 0x8c606381f50fce 0x1f4c179829713c5) (w 0x2b54301877d0f82 0x6fc65e8a8515a6 0x31c46987f10462 0x162c0c0814d030a)) (q (w 0x31e0a587a50b9a 0x2b32118c5f90299 0x15cc23c861d0736 0x24c433087ed1196) (w 0x14dc526812d02f6 0x5340ac81850462 0x52c3d285cd0302 0x31c24881f50fce))))) (q (q (q (q (w 0x31c2ed8af2825b 0x31e0c2814d025a 0x173c2ed81f5154d 0x5340638185025a) (w 0x186c2ed88b0818f 0x56459e80c6825b 0x6142c0812d030a 0x52e0ac814d018e)) (q (w 0x4b42cb8c1b037d 0x31c2c5814b167a 0x31e0c2814d02b2 0x2efa096c3a102bd) (w 0x1c40bd40c7818e 0x1f6c45987be8297 0x22dc30f414d9986 0x60603887ba82b3))) (q (q (w 0x6160638d8b0fd1 0x7d6202840117aa 0x8c660483d11221 0xaee3928a9f0fad) (w 0x12441e8cd131449 0x180a0fac1f50907 0x185c2898539181a 0x50c6c545138c32)) (q (w 0x31c289834b0fd2 0xff411884050802 0x27ba118c48307a2 0x18821e8c557079e) (w 0x160448e83d70482 0x169c18a83ea8907 0x14e611887e48a27 0x1d522c5c49109d5)))) (q (q (q (w 0x126c69f459791d2 0x17de5db87c28b9b 0x1d52301c08302fd 0x10346644287850e) (w 0x13a624b84e8881b 0xe4a30ac3a107d1 0x32c0b443938742 0x186628885f88c2f)) (q (w 0xa0e0dd81bd0505 0x119e2fc84670c01 0x1d42324c7130ea9 0x1a062b0862d14a2) (w 0x227a345c1a71139 0x11ea34bcd27081e 0x17742c145a38b46 0x6b42064583837a))) (q (q (w 0x1b3636887568d4b 0xa1a015c02f0055 0xe8423d42878742 0x1b864e687ea8da7) (w 0xfc008820b1201 0x192c40d817b064a 0x1b9e3e186a10eae 0x1c4631784a51b15)) (q (w 0x122238ac5bf0e95 0x1f0a392c485182e 0x19242a7472f818e 0x1cc66b987e88c93) (w 0x14fa399c9c30c51 0x1ffa29fc1b90b02 0x18b43ab4735852e 0x1d2e06389b28e73)))))) (q (q (q (q (q (w 0x1d4631082410ab1 0x2e5a3cbcbaf10e5 0x2ebc0bd483181b2 0x1c432d817a908f) (w 0x21261db8d1a8cb7 0x268a33ac0bd0ce9 0x6ac608484d81be 0x22064c9841490ff)) (q (w 0x7e2445c3b71069 0x4e40b3488d9652 0xfb604183ec911f 0x144a449c0710b61) (w 0x2d945c0451389ea 0x22fe5838838913b 0x10e2467c0c70ead 0x235e2fe88d5888e))) (q (q (w 0x1eaa46cc3b50ab5 0x4f457448db985a 0x23c60c5830317aa 0x24360c580a917a9) (w 0x249603684ed0f49 0x2e8c3a083bb0a05 0x24c640d87aa9257 0x18e00280630071)) (q (w 0x224a1c9c4970725 0x5cc3b587bd032a 0x1e945f185ae9293 0x27c461245af8fca) (w 0x25961cd899492af 0x1eaa4b7c3cf07e5 0x16c640987bd0b62 0x1fb43f585130fe1)))) (q (q (q (w 0x12dc5584513818e 0xd942ed81588f7b 0xd942148b7882b3 0x27163c483029387) (w 0x1e4c3d2818f0ec9 0x27d62e785b493c7 0x2f6a398c0fd0e61 0xd9c4d34a0f843e)) (q (w 0x285e0d08bfa934f 0x13a250cc63509d5 0x18cc07244e98c5e 0x18be46f867681cb) (w 0x2262319c8df10c5 0x6e403146778936 0xc1e1b2830680c7 0x1cfa0aac0c702a9))) (q (q (w 0x18c41b0473f8c5a 0x18c62bf862086c3 0x2c02431c3651101 0x9bc32d4881818e) (w 0x226606389248cb7 0x280a072c5eb01c9 0x18ac38a48df818e 0x1c5631a884a8c57)) (q (w 0x26d2431c36710c5 0x31c2694925818e 0xaae06382aa89a7 0x226231ac6350cb5) (w 0xf745fe465b812a 0x100455149b58c3e 0xdec0028b7e9407 0x2722512cbab1746))))) (q (q (q (q (w 0x16b422a4a2b906a 0x28c619c8b8c945b 0xefa379c5610de5 0x1545c343bf879e) (w 0x14a42dc4a4180a2 0x13be2e884ee8a53 0x5c22bac57507a1 0x12e0ab81530096)) (q (w 0x1b4a0a9c24b02d5 0x21343ec424b8256 0x1eac40187c70f02 0x10d415785ba8da7) (w 0x1e060288156855f 0xa8252fc8db1b15 0xa8616f82dd056e 0x1f9a542c4970e7d))) (q (q (w 0x192c3d287d3107a 0x5b41814a9f8eae 0x15d46b84aa38316 0x1d7c17c86f48aeb) (w 0x1e843da87790f62 0x276237ac7ab0f5a 0x1eaa126ccfd049a 0x13743e9477994be)) (q (w 0x31c3f387e50eca 0x125c40044dd8f4a 0x2a9e0638b5494bf 0x5aa064c0e90191) (w 0x297c3fb404b8096 0x1754194861e8fef 0x297e22a838f06d2 0x20bc0be8d3b0ab5)))) (q (q (q (w 0x1d945ea8b6700a6 0x20e4430800b0f4a 0xfcc03680230132 0x10d421587ef018e) (w 0x1f9422d80d908aa 0xfac383850e8133 0x28742ae482f89e6 0xbec17e4a1d8aae)) (q (w 0xbfa17dc46308d6 0x27e42ad42fd8772 0x50e0a187e885ff 0x118e2bd88eb17f9) (w 0x11ae27e89d11439 0xa8e2e982a317b9 0x174e42e843114fd 0x69601781a5021d))) (q (q (w 0x18c6526863106d1 0x9ce1398277037d 0x223a13bc3cd1111 0x22e439748898196) (w 0x51e14b8146911f 0x1fbc3f58c7f0fe5 0x23ae0638a510e7a 0x43a4eac0c713a9)) (q (w 0x1e42166c113059a 0x32443eb811b194a 0x27e6299889e8f23 0x6fa50ec20f138d) (w 0x9e467b4a7f8446 0x1d5438985489563 0x31c3f387ed0742 0x1fbc1cc893a9577)))))))) (q (q (q (q (q (q (q (w 0x2afe49c80e69277 0x1a0a564c59f1591 0x142a106c20d00f6 0x1d420f7c1ef03ca) (w 0xf6460a47518af6 0xe344348594959b 0x88c519438d8716 0x1d12434ccfd117a)) (q (w 0x1fa2519c42b1972 0x1f6a0cdc77d0336 0x1f2a568c7dd09ea 0x83c4354ad397fe) (w 0x2b76063862895ab 0x11a4261c0c70985 0x1df455384e30e62 0x23f44b947318fe6))) (q (q (w 0x10c422e81451802 0x2b8633e821888bb 0x632571c40f1281 0x2a8427684bd0962) (w 0x24e424480d900aa 0x1e94063806d12e6 0x25ca22ec43108ba 0x1174028800b017a)) (q (w 0x33ac0c6445d8046 0x13b4576c18b097a 0x31c0368353013a 0x2c0788aa10f4a) (w 0x2ee2579c0d90046 0x1e9457987d30256 0x31c03680d901e2 0x8c005845d0fce)))) (q (q (q (w 0x2be632588ce95e7 0x2c21a8af308b1 0x31c4174af38046 0x2bcc0e589190fd6) (w 0x20be56b87eb0f82 0x4ac06380d91771 0x2da422d49198fa6 0x24c3d283531232)) (q (w 0x1f9c011806d012e 0x262049caf308ba 0xfc61f1840107e2 0x2641a8836b105d) (w 0x1fbc31a812b0fa6 0x24c3dd845d0fce 0x125c6c540998eca 0x2f5404c85730fea))) (q (q (w 0x156c2af83f10fd2 0x31c04e883f00aa 0x24c22e87e70046 0x2bca049c3e30f4a) (w 0x21a2049c0930116 0x10041cc4099849a 0x147c6b443f18806 0x20be1dd8b668c6b)) (q (w 0x121241fcb2d06f6 0x10c420b8b8307ae 0x11a44b844179962 0x1fcc07588698efa) (w 0x354168816c9233 0x216a06ac00900c2 0x317c2178c5b1566 0x165c2ca42d186ca))))) (q (q (q (q (w 0x1dc403887b08b2f 0x26d62e789b495e7 0x2e742fe844f06d1 0x6be0d78cea95fb) (w 0x2bfe3f486270fdd 0x109a07cc0f91299 0x62c3594427887a 0x3bc4a6c30313c6)) (q (w 0x103c6a64b01831a 0x23164628320965b 0x1562144c1bb0511 0x345c3804b3399f6) (w 0x1c06107887510d6 0x19cc68b868309f1 0x9ac136863f036e 0x1c061078cc70e02))) (q (q (w 0x2cd609a80870311 0x2cee5ca84531715 0xda41c78a2d14b5 0x27c656689f113ae) (w 0x2442516c96f06d1 0x17f24e0c0e71382 0x10ac2e884590a52 0x23ce1b288f2967b)) (q (w 0x2c925a3c8a1136d 0x173c4fa85b7086a 0x2d4e06f883c9697 0x252c07a80f11155) (w 0xb1a455c43112e6 0x2cd2163c2b1164a 0x2d2c67e4b258342 0xdee1bd8a2c966b)))) (q (q (q (w 0xdea516c89708e9 0x11521bdc9fb0856 0x14a42ff46198c32 0xda427784548a53) (w 0x11542888b9a89df 0x2d2c28882ae9697 0x1bc6714b4b88aa 0x13c2037c17d02f2)) (q (w 0x18ec3284a97952e 0x19464248d768c77 0x18825aac4bb1905 0x29425b4c3450b02) (w 0x2c423d4b75818e 0x1d5c37281251036 0x12443a783e88eaf 0x1d3e24784890736))) (q (q (w 0xe6c378858b0909 0x45c0bd815f0cbe 0x2fcc48f415f8e9e 0x7ee0fd8b2e8b17) (w 0xc7a3a7c1210f25 0x10842d5431f8736 0x1c6431b86b10526 0x16342b8871d0e2e)) (q (w 0x10400a823b03da 0x317412f89b30712 0x1d5442a8629116a 0x19241e587c31212) (w 0x10c4456425f89ea 0x1d22149c7f10b7a 0x16fc34044218676 0x100447988b08d63)))))) (q (q (q (q (q (w 0x1b3636683e08e2f 0x19d631986750015 0xac238cc4af1381 0x116452f80bf05d6) (w 0x101c156842b0592 0x234a175c7191162 0x632203c09913f2 0x282238cc18b1a32)) (q (w 0x3584073471d89ea 0x1cc56c8aca8f87 0x1ecc5778418915b 0xcec47347b387ae) (w 0x11bc2fb462d8c5a 0x16fc14b874913d2 0xb8e17187f09367 0x124e24984951175))) (q (q (w 0x1fc206ac0d5142d 0x2f443f849b5936a 0x282610789aa9383 0xa5c14682950e01) (w 0x1d5450488b50e26 0x2e3c3f846298c52 0x1cd450a85f68e03 0x25c43d54a5f852e)) (q (w 0x22f43f84acb8f6a 0x207c137819c917b 0x1df20cec0711052 0x12bc244482981be) (w 0x16ee2dd87f095b3 0x2892175c2eb0fe1 0x32c43f84a2584a2 0x2cbe61987f095df)))) (q (q (q (w 0x2332343c6870641 0xa4419148cd96ee 0x39c4ec4b778666 0x2c8e59187f093b3) (w 0x1fd43f686b10fdd 0x27a458087c096f7 0x1fd419d87a50232 0xc0c0c689e30d2e)) (q (w 0x349a580c0c70f26 0x1fc42018b2d01ce 0x278c0c58b0101cf 0x1682580c303031a) (w 0x294447381650e8e 0x20c42345a1818e 0x2c043e94847818e 0x1b7636e87d294a3))) (q (q (w 0x29122cbc0c70b2d 0x2082580c247048a 0x1b843f74b7f98de 0x29cc2ec898c8dc3) (w 0x268604489a08bb3 0x2e061dc8ab31afd 0x1cd414b82570e65 0x23243f84257818e)) (q (w 0x232662187b48e67 0x1fc2218c4310fe1 0x175c3f842a98552 0x16de2db87f08baf) (w 0x1fc22dac5b50fe1 0x13f43f845b98b72 0x179e2cf85e689fb 0x140a43bc8770fe1))))) (q (q (q (q (w 0x16cc3f845038b3e 0x16b62d687f08b67 0x10e2159c59f0565 0x173c3f844398b3e) (w 0x17562ea87f08b9f 0x17c22f7c0c70bdd 0x10ac3f845f1818e 0x10be21787f08857)) (q (w 0x164a21ac4350fe1 0x31c2c74593818e 0x1836063860c8b1f 0x1642309c0c70c25) (w 0x31c3074591818e 0x13ae06384ea8c1f 0x1fc2273c0c709cd 0x31c2ca45d18ba2))) (q (q (w 0x13b606384ec8b2b 0x140249cc9390fe1 0x167c4ae45018b3e 0x1d36063874c92bb) (w 0x1fc235fc0c70d7d 0x269c3f849f393e6 0x1cee39d87f0934f 0x290a539ca730fe1)) (q (w 0x167c52b4a438b3e 0x29de53b87f094af 0x1fc2534ca690fe1 0x31c2f948439086) (w 0x294e52987f08be7 0x1d521f5c0c707d5 0x31c4c24755818e 0x1ffe06387fe930b)))) (q (q (q (w 0x1fc23a1c7430fe1 0x79c3f847458e8a 0x206e063881a83cf 0x1fc2413c0c7104d) (w 0x167c5634b219642 0xb9e17387f0958f 0x296253aca750fe1 0x20b43f84a598b3e)) (q (w 0x2aa62cf8aa8905b 0x1fc258bc59f162d 0x2e4c3f84b439686 0x2e365c887f0970f) (w 0x2b9a425c0c71095 0xa9c3f84ae78b3e 0x2e3e5e387f0854f 0xb4a562c59f1589))) (q (q (w 0x167c5f342d38b3e 0x213e063884e9723 0x1fc2428c0c710a1 0x31c42b49d393a6) (w 0x231e46387f090af 0x1fc232ac6550fe1 0x2f5c3f84b939902 0x2eb60638d8a973b)) (q (w 0x2bea26dc0c709b5 0x2ff43f84afb8b3e 0x2e265c487f0975f 0x178a53cca790fe1) (w 0x167c56145e38b3e 0x1cb6063872c9587 0x239a5c5cb8b0fe1 0x32bc3f848e7818e))))))) (q (q (q (q (q (q (w 0x25ce4b987f09763 0x269254eca9d0fe1 0x31c49649a5818e 0x2ede68a87f0925b) (w 0x26b24d5c0c71355 0x2d743f849ad818e 0x138606384e096bb 0x2f4a459c0c71165)) (q (w 0x31c4dd4bbf818e 0x271e06389c69377 0x1a4a155c2ab0fe1 0x31c4f44693818e) (w 0x17962cf85e493d3 0x17d24c6c98d0fe1 0x31c5af45f5818e 0x237e2cf88de96bf))) (q (q (w 0x2aa183c3070fe1 0x272c3f840ab818e 0x10de21b87f09397 0x2772156c2ad0fe1) (w 0x31c4d149dd8b3e 0x1ef62cf87bc9347 0x2842240c4810fe1 0x31c3414a118b3e)) (q (w 0x2e6e5cd87f08d07 0x1b8a42ec85d0fe1 0x354c3f846e3818e 0x2f1e63887f09787) (w 0x1fc20b2c0c702c9 0x31c2e64bd1987a 0x167c58f45cd8fe2 0x2b062cf8ac0963f)))) (q (q (q (w 0x53258ec0c71639 0x27d43f8414d818e 0x234e46987f093eb 0x31da54dca9b0fe1) (w 0x31c39a4bd38b3e 0x1b9e06386e68e6b 0x1fc2426c0c71099 0x31c3244bd797da)) (q (w 0xa1e06382868c93 0x24c25dcc0c71771 0x255c3f84931818e 0x280e50187f092af) (w 0x144a46bc59f11ad 0x31c2fb45138b3e 0x24ae2cf892a8bef 0x28c246ac59f11a9))) (q (q (w 0x9343f84a31818e 0xe4e0638392849b 0x1fc2231c4630fe1 0x174c3f84a7f94fe) (w 0x2afe55f87f08ba7 0x1fc2235c46b0fe1 0x31c60142a38546 0x1e5e063879697bb)) (q (w 0x1fc254fc0c7153d 0x31c3bc42238446 0x2a4654887f08ef3 0x1fc2369c0c70da5) (w 0x31c1c642af855e 0x836063820c871b 0x287259acb350fe1 0x11743f84a1d818e))))) (q (q (q (q (w 0x13be27787f088bb 0x1fc259dcb3b0fe1 0x33bc3f845298a52 0xdee1bd87f097cf) (w 0x1fc204cc0990fe1 0x28cc3f84b3d967a 0x29be53787f09467 0x1fc220bc4170fe1)) (q (w 0x23cc3f849f193e2 0x22ae45587f091e7 0x1fc2168c2d10fe1 0x24c3f84b4b9696) (w 0x57e063815e8127 0xe723abc0c70ead 0x31c12f439d8b3e 0x1c5e38b87f084bf))) (q (q (w 0x1b32415c82b0fe1 0x35843f846cd818e 0x101e20387f097d7 0x1eca3e1c7c30fe1) (w 0x31c4d9459f8b3e 0x26ce0638a088f67 0x297a314c0c70c51 0x2d343f840c7818e)) (q (w 0x27664ec87f09413 0x1fc252fcd590fe1 0x2b8c69345d98bb2 0x1f9427a8c728fe3) (w 0xc92571c7eb0fce 0x48424d833b134a 0x25a624889688677 0x188430f857f18a9)))) (q (q (q (w 0x1d5427a8cdc8aff 0x1f9433b8792934b 0x107412546778fda 0x2d362c987b08497) (w 0xa4468e82c10bed 0x5fa5f6cadd0c9a 0x147c62e4bfb915e 0x1f6c6b487be97fb)) (q (w 0xa5c2894bff8fba 0x35a43e04c018f82 0x1afa601c7eb0fda 0xa5c5ee4c05852e) (w 0x302603f817e980f 0x183a252c4a50841 0x9de2df89ed04ee 0xf0a606c1a31899))) (q (q (w 0x217421883cf0ba6 0x9141aa834e9823 0x2a46128cc4982f 0x31406185b89837) (w 0x309e0c58cea8187 0x1022614c245069d 0xa2c2dc4c3381a2 0x310e03684ec987b)) (q (w 0x2d941fd84b1110d 0x2f34278488789e2 0x31162588390979b 0x13c2624c1ad1799) (w 0xd4c55e4c55835a 0x317624b8bac98b7 0x22da303c6071759 0x91429f4c6f95de)))))) (q (q (q (q (q (w 0x22c45c1885c8a7f 0x9145358911184a 0x16040f38c6f0c42 0x10440a1818498df) (w 0x12ec2578491116e 0x16a408b848c98e3 0xf3c3e9829713d2 0x28dc1f583150b7a)) (q (w 0x160431083310a6e 0x31c44c78c6f16d2 0x31c431082450b3a 0x14fc57d448d8b02) (w 0xf0a29bcc6f091a 0xd6c5bc87251662 0x24b44c784470f76 0xa5c3f68bf306d2))) (q (q (w 0xd2c1a283310f7a 0x9142c0853714d6 0x1f4c637848d15f6 0x31bc2468afb068a) (w 0x162c18483688a7f 0x167429f85590a22 0x914120853714d6 0x31bc24687bd15f6)) (q (w 0xd142f142418b02 0x62c5cc4309837a 0xc0c0cd8c2501d6 0x6f4188834b0286) (w 0x62c16a856f0372 0x12360c5856e8623 0x18741c885d51221 0xc442c08afb0c42)))) (q (q (q (w 0x24b440343118482 0x140414b89e9128a 0x2b7432687d313b2 0x50c202835b0f76) (w 0x197419882410b02 0xc0c18883450696 0x188229bc34b091a 0x9f42028c150ea6)) (q (w 0x90418885370286 0x2934165453f8b02 0x2f744b5459d8822 0x2eba2d4c16d022e) (w 0x90429f8a4d1552 0x1d4e18885810a6e 0x30042d482471829 0x189456f85bd0fda))) (q (q (w 0xb543e982970ea6 0x2f541aa8581175e 0xc4429b853f0b3a 0x3252123c48d0316) (w 0x9d60dc8c1504ea 0x612188c0711165 0x16043108491098a 0x35c20c2c2470696)) (q (w 0x16ba1a5c4830462 0x1eec29c83e306aa 0xd1431083530922 0x16041a587e70fa6) (w 0x9042808185048e 0x160418487d28697 0x16f4600434b8696 0x814198891d0c3a))))) (q (q (q (q (w 0x1f9c090873513d2 0x1404120858105aa 0x4860c287930696 0x2bec2de8a5d04e9) (w 0x1f9a1a5c5810c3a 0xcc438484838e9e 0x61416a82970696 0xc5456e864d0242)) (q (w 0x18821a5c24107d6 0x197428181f91b42 0x1f4a13ac58104ea 0x61413a83090696) (w 0xb542c081210482 0x9d63c28bac8243 0x1fa40c282470482 0x90637884ea830b))) (q (q (w 0x484123c9f31161 0xb62090c581030a 0x27920c2c2db03a2 0x72c3f541d18066) (w 0x131c6128bd48613 0x2a543d6434b8606 0x2e52246c1c10396 0x2ee229bc0051752)) (q (w 0x2aa41b4453f84ae 0x131e26484bb098e 0x1d92264c43908b1 0x1df444f8199081e) (w 0x131e263819b0f26 0x16063ca81911005 0x18fc0e1826d04b9 0x27122cec17519e2)))) (q (q (q (w 0x2fc4b945a995b2 0x30f205fcb870e02 0x190c23045af8b7a 0x189613d8acc88c3) (w 0x2b7232ec31507d5 0x1d3e16f87098d32 0x1cba3a9c89709d5 0xa0423347859196)) (q (w 0x1c7e38f88148f2b 0x1fd2403cb7b0fe5 0x15844d24815928e 0x251e3678754912f) (w 0x2f52188c26f0621 0x28b427549c5961a 0x30458683f293b3 0x12f462149f3838a))) (q (q (w 0x1e9407780d91072 0x1fa43498792945b 0x36427646938fce 0x278a52ec06d0f4a) (w 0x297454ac18b02d2 0x11244f980510092 0x272516ca2d088a 0x27cc0e28a2d06ae)) (q (w 0x4ac36f49f387e6 0x1da43b189ff0dbf 0xe6c00583b906a2 0x297603884ec945b) (w 0x1df2516c41d145a 0x262c1bd4a7b94f6 0x29ec5164acd9256 0x1e940e280ef13e6))))))))) (q (q (q (q (q (q (q (q (w 0x20f2516c0d90182 0x28b427246df8dbe 0x2b340aa87e8945b 0x218421582ef11ae) (w 0xba40e280c10806 0x27cc1dc8a2d0116 0x22e06081c50016 0xba602880491529)) (q (w 0x166027805902d1 0xbbe40186df0fb1 0x2ba24f9c1ad00b1 0x114c0454a2d8356) (w 0x10041f889d48117 0x1dba4eacb750e42 0x1d863b0876d1ad2 0x1c457986ef0ee9))) (q (q (w 0x6743ba4a7b82fa 0x29ee57c8a7a833b 0x224a40ac8150fa5 0x20640e58a9584de) (w 0x1f4240cc7cb0ede 0x2064410419d833a 0x1dac69a84ea9033 0xfcc1cd89d895bf)) (q (w 0x2182013c021004e 0x65c54a49d98856 0x1ea43b488090f8a 0x20fc27e8b948ed3) (w 0x26e060809a8f8b 0x114c04587c50125 0x26e41f9409381da 0x114c06080ed0126)))) (q (q (q (w 0x1b4c4d187688127 0x1bd637a8195119a 0xc4c1018bef037d 0x270437a8a9d050a) (w 0x204c5e289488f8b 0x233624b8026907f 0x1de441f8769033a 0x6763dd819501b2)) (q (w 0xc4c10182bf0c39 0x1bd42d68551050a 0x1eec0ce88d30f8a 0x744ec841d01b2) (w 0x24441f9802505c6 0x844b78369072a 0x24c07d842b08a6 0x2eb20cec0c10116))) (q (q (w 0x154430d82858922 0x16f447546f58b5a 0x99c14482b10b6e 0xb1450447699b12) (w 0x98410181bf14f2 0x1bd45f88769045e 0x10ac48888d30626 0x1f5c03788ba8407)) (q (w 0x192c6bd84970942 0x206c42584411a6a 0x80c3bc8bad119e 0x27640ca80d90da6) (w 0xfcc01282e3003a 0x25bc1b48395070a 0xd4c21584530042 0x22c04980fb033a))))) (q (q (q (q (w 0x30b4013401d8182 0x1fa2037c7ab0f52 0x247c3f387f5119a 0x107407d819511de) (w 0x111406088d50116 0x24e229801d14ae 0x2c1dd8c4307e5 0x247c477419d8ef2)) (q (w 0x24c0768bd5033a 0x111406088d501b2 0x24e229801d14ae 0x1e420cec0c1145d) (w 0x206c08b832f02de 0x2ccc12781bd0566 0x80e280855918da 0x12843bf8af70fad))) (q (q (w 0x2eb44258d7b119a 0xbbc00680d91036 0x11843c5422f81b2 0x93e42586bb092a) (w 0x9b4135828f036d 0x2f144358b631a12 0x11d412787c71026 0x1a6401e87e70eae)) (q (w 0x13b440d86e5116a 0xd4c3dd88cf15ba 0x8be00680d9045e 0x201440f88cd101d) (w 0x3641018205045e 0x101452b84450892 0x841f9839b0126 0x67407d806f08a6)))) (q (q (q (w 0x107400e80c10116 0x1d5c01e824e8407 0x3401384ed1036 0x163a013c7e901b2) (w 0x215c390822f8c0e 0x2024401880d16ea 0x1464279851d004e 0x107403782031746)) (q (w 0x24c2028b59003a 0x3ec01083f30736 0x114c060808b033a 0x2e8c2a8861a804f) (w 0x1cc43d2406f960e 0x212c39888c88407 0xfcc013806f0fd2 0x67407d8021080a))) (q (q (w 0x111406088d50116 0x24c229801d14ae 0x67425e401d96b2 0x114c0498b0b003a) (w 0x5f46438b4c803b 0x1bf437b886511d2 0x12ec3ae85b109d6 0x7040ee81b911da)) (q (w 0x156c4c584910abe 0x290428087bb0916 0x2124417805100a6 0x2c48b806d076e) (w 0x245c010891110c2 0x36400e84310852 0x76229808b0182 0x9e06080210015)))))) (q (q (q (q (q (w 0x23ea029c45307e6 0x13d40e587b50a3a 0x321c3d6891b0b2e 0x1e843d7875f0f62) (w 0x215c55a877280df 0x1d8427a8bfd0a3a 0xfac38383110ede 0x65c0be40938396)) (q (w 0x6763b8881315e6 0x1a640e588a90125 0x65c52e409395ba 0x13b20cbc76d101e) (w 0x24c3e0424f8f72 0x192c037819d032e 0x2eac5ba88cf0e42 0x144308b670f76))) (q (q (w 0x107406c891100a6 0x140c21484530116 0x93a029c01d0862 0x6740768093032a) (w 0x3643dd800b032e 0x233c32580c1083a 0x152411b821480df 0x2862049c2510a9e)) (q (w 0x20440988643093e 0xa6414b80931042 0xc545ba86f10b56 0x24e397870f07d6) (w 0xd4c568881d1915 0x24c3f684f50f06 0x654276881b007a 0x1a6406c800d01da)))) (q (q (q (w 0x2c2818ba315ba 0x107403783950f82 0xe141cd846d0182 0x2e8c21483ad06d2) (w 0x140c02983b916b2 0x2444218808b003a 0x1be21488610852 0x16f430889770f6d)) (q (w 0x1c3c1fe88570a92 0x1ebc3d6872f11c6 0xda45ac8ba300de 0xe6c23e83ad0772) (w 0x10c4214850300a6 0x1f9a029c01d083a 0xc0a037c7d30dbe 0x1bc049c18b00b2))) (q (q (w 0xaea098cb670736 0xfca0cbc9ff145a 0x5a402c80498092 0x11dc12b8bf4833b) (w 0x6743c8858102fe 0x5fe0cb818b0f82 0x1b940bf805109a1 0x4c43dd88cf0c96)) (q (w 0x107406c800501f6 0x111422480c10f4a 0x22c029845314ae 0xf144df800a8263) (w 0xd9c060813102ff 0x74029845314ae 0xd9c060817e8263 0x74029845314ae))))) (q (q (q (q (w 0x205c23a87e682ff 0x25da0cbc8cf0dca 0x1c41cd819718d6 0x13b403683f309da) (w 0x65c5168764832f 0x206c276811700e2 0xd4c07d87bb11e2 0x1114098817f000a)) (q (w 0x295c46a83670892 0x22c060841d01b2 0x1e9400e805308a6 0x1f426782a08263) (w 0xd4c3dd87b900e2 0x6020bfc3170076 0xd0c0df8adf03aa 0x13c0b7833f068e))) (q (q (w 0x1b40bf8741159a 0x206c27686f10d32 0x28b409e8b7515ba 0x1e9402980d9027a) (w 0x304045800501f6 0x1a640bf404f8262 0x5fe56e881b09da 0x4540f9835303b9)) (q (w 0x141bd8acd072e 0x60403686928303 0x13c430817f036a 0x10ac3d2805301b2) (w 0x22c00280fb0262 0x310428c404f8182 0x5fc1a98a5f03ba 0x1406b88610376)))) (q (q (q (w 0x1d9206bc42b1222 0x1eec1cc81c11126 0x60432d8acc8303 0x606215891106a6) (w 0xd1c1cc8a7b1031 0xf5402441978f76 0xd4c0cb816d00ca 0x4f421589110302)) (q (w 0x13c08280d710c2 0x1e9400e845301b2 0x1407d81310856 0xcba024c0c10116) (w 0x1d0429b805b0b66 0x132c1a3835302fe 0x310c09e842b07ae 0x1245cf842b10c2))) (q (q (w 0x10ac3d2805301b2 0x1ba024c08b0262 0x27fc3dd8b670736 0x218420e88cf0c96) (w 0x14c06c80490856 0x12622981310f4a 0x4c4215886117a9 0x3b40ca40498092)) (q (w 0x1b45b7404f8016 0x30406c804f09da 0x1e9400e805308a6 0x4c421588610092) (w 0x1264368b6e803b 0x13e00e84530136 0x12401084030139 0x8600e8453009e))))))) (q (q (q (q (q (q (w 0x99c6428719153d 0x322a024c50106a6 0xcc43e98297118a 0x6cc6c487c102de) (w 0x81410d806b09e2 0x100420189670092 0x111c22483fb1656 0x1261a988390856)) (q (w 0x7ec18785fd1881 0x2e8c2aa82670512 0xd4c0ab80490a32 0x100c4b783f3122e) (w 0x12641c84470802 0x10041f885970fdd 0x2752027c5190a3a 0x1243dd804f12ce))) (q (q (w 0x10042238b5701da 0x8401383fb1072 0x22c06080d916b2 0x2752010c01d08a6) (w 0x9e3dd85031756 0x9c1dd889907e5 0x10ac22284f10316 0x114c06c80051072)) (q (w 0x9e00e808b0042 0x111446b810b09e1 0x9c41c84290856 0x8400280fb003a) (w 0xfca013c0c10116 0x12617489e313e6 0x1243d2835300dd 0x100c41c8b2b0892)))) (q (q (q (w 0x2d9c436839b07f6 0x8400280fb004e 0x3640458453003a 0x25b400ec0c1083a) (w 0x1fd2010c839088a 0x1fb43f787d30de6 0x72013c7930fd2 0x843f4404981ee)) (q (w 0x7407a8b56809f 0x30446b88bc80a7 0xbcc6c489870fea 0x107406c82dd0fce) (w 0xfac32387c10612 0x19600e804912d6 0x7740f98be11231 0x140c2d6837b06b6))) (q (q (w 0x1240328acd19f2 0x74029809501ea 0xe6c02983b90776 0x12600e80eb009e) (w 0x124229818707e5 0x112402c4049803a 0x66c1ff88611656 0x8422983f3033e)) (q (w 0x14c04a80490316 0x7600e80eb003a 0x861dc813f091d 0xe42024c01d08a9) (w 0x1c2416e404f8872 0xd9c25c804e80a7 0x18dc1998cfe80b3 0xa5c08f811d125a))))) (q (q (q (q (w 0x1960e181c9180e 0x17a035c4910131 0x192c050817b02b6 0x1af432988cf0cae) (w 0x11042c985650ac6 0x3a02fc26f071a 0x28c00b80ad0c76 0x40412e817d02f6)) (q (w 0x1cac45a88650cb2 0x9bc31384eb00be 0x745cb400f954e 0x112c2e9405f93f6) (w 0x29a45408b9d06d2 0x36426d406f89fa 0x3644b9408b88b2 0xedc5a189208137))) (q (q (w 0x12cc51a409d8862 0x22e248808a8143 0x28e17180251531 0x2e241e9839506d1) (w 0x210c171835304c6 0x28e05184fd172a 0x28e0518c3f05c5 0x2b605184fd1869)) (q (w 0x2b42e889d30bf9 0x35e21580ac8183 0x199436783ed0fc9 0x62c3d286c502fa) (w 0x1164278835501b2 0x14c45b68b8b0f76 0x2f6c2008d4903ae 0x28c5ae839b06d6)))) (q (q (q (w 0x16d405687450e86 0x2e2a07dc0d709fa 0x318c2a082ed18b6 0x3ec2c381b908b2) (w 0x1d141b283d30e66 0x35c06084fd015a 0x241f783c08183 0x28c1e98b5d0182)) (q (w 0x264c1a640c189fa 0x187c164832907de 0x30448e857b0baa 0x2d7405687450e86) (w 0x2b605184fd0e66 0x30627e883907a1 0x3041b383ef13dd 0x30605184fd14ea))) (q (q (w 0x13f43a2832d1711 0x272406040ad815a 0xddc05140ad815a 0x14cc23340a3815a) (w 0x1e4094817a815b 0x35e15585ba8183 0x3ee2a189530c91 0x1e1443d841d01ad)) (q (w 0xf8c3d284d30256 0x3ec2a184ff08da 0x35e1ac83a1041e 0x120c42789691439) (w 0x262080c46d0f26 0x2e2461241058722 0xc5c49487ef0217 0xe8407d854309fe)))))) (q (q (q (q (q (w 0x1c3c34183e31a66 0x35c3e0820f0e5e 0xe44310411f8fd6 0x1fbc13686870662) (w 0x13fc23683170216 0xf8c699820d0a86 0x2b7432686830102 0x1d2c143823b0abe)) (q (w 0x1fac06b87c10396 0x83c07d811f0fea 0xe8408040d78742 0x150c10786770fea) (w 0x157c143410187c6 0x16aa080c20f0202 0x1462085c509121e 0x2a645ac89990a5e))) (q (q (w 0x360a08fc9bd0702 0x542098ca39076e 0xda20a8c48b16d6 0x10d4005415790e2) (w 0x33621680cc82b7 0x1e920b7c64f0995 0x5fe3be87650326 0x1fd43f685bf1509)) (q (w 0x2d3a0c0c7f30fce 0x13f432a40f381e6 0x64e5328368830f 0xed422c8a9902b5) (w 0x29dc0c9857914ea 0x28cc539415b89fa 0x65627e8009086a 0x29d20c9ca6f0325)))) (q (q (q (w 0x654005805b07b2 0x13f40c983d31532 0xed4151846a832b 0x56c0ca84fd0326) (w 0x7740dc89b082b7 0x16ec5eb82a904c6 0x10d415789cb1696 0xf4c54c815b0016)) (q (w 0x18da0adc4fd0326 0x2ce203dc08100f6 0xe1c2f741938342 0x2fa0cac5250a12) (w 0x175c4c6419789fe 0x16f42db419d8bb2 0xb44ae41b38516 0x6d66788492805b))) (q (q (w 0x75624983870d99 0x75e16d866302f1 0xb8a0eecbbd1311 0x9654c80250702) (w 0x1dc20fdc9471625 0x6440c788130fe2 0x63e3cd87b10f0e 0x56a10ac0e908b1)) (q (w 0x1074527421b81e2 0x93e3e184f08477 0x32212bc0e91645 0x12fc0294287886a) (w 0x206a029c7cd0f76 0x16bc35f4289822e 0x6f458042a38be6 0xaae20088be8553))))) (q (q (q (q (w 0x3a0c8c1911359 0x1fb43d287e900e2 0x2be45a4400f8eca 0xb261dc89388577) (w 0xb2402883b91069 0x241eb872485b7 0x4fc1a8843106b2 0x26a441542e38592)) (q (w 0x1c9416d82e306d2 0xb242188009027e 0x1f62164c35906a2 0xb6e3d5893117b2) (w 0xb6a171c47f1759 0x116406c82e301ee 0x10a45c081430852 0xff420284011222))) (q (q (w 0x164a07bc3510772 0x156c5a4855f04aa 0x233c47487ed0c96 0x1e4c4c889c7143a) (w 0x1fbc3e987f50f4a 0x3dc1dc83570f76 0x52402b8117102a 0xc0c20189e281ef)) (q (w 0x278a07bc14901ee 0xd640c58303165a 0x1f4c15d879285b7 0x1b404a87a50577) (w 0xee45d3409585b6 0x25607b809505b7 0x8400e887d05f9 0x22da010c351012a)))) (q (q (q (w 0x123c245801d10fa 0x2d0204ac0210772 0x3c3f740f79722 0x253448888611072) (w 0x3dc242801d0852 0xec3a085010ca2 0x841ac82c90772 0x14409f87bb06a2)) (q (w 0x1882007c357012a 0x10a4515892716fa 0xd4c41a8921116e 0x1d040078057027e) (w 0x8604b80050772 0x2563e989e90f81 0xd4c0108815022e 0x99a164c13f001e))) (q (q (w 0x6f40ef85870b32 0x156c41582b10376 0x25041eb84ff09aa 0x84164885d017e) (w 0x240028057027e 0xee43a08353106a 0xee45d3800f012e 0xdc0884021812e)) (q (w 0x290201bc4490eee 0x123c16d801d10fa 0x197c12040978772 0x2f140388bfa8483) (w 0x1eaa045c08b0ed6 0x1d74251808b1306 0x6f44768405135e 0x116414582b101b2)))))))) (q (q (q (q (q (q (q (w 0x2784259882b0922 0x1f0442e8431161e 0x21242ad85011456 0x1eec00783b90012) (w 0x4fc02b81170042 0x25c0a4814f00a2 0x1e3438887b68117 0x21443b642c98f56)) (q (w 0xb240a5876f099e 0x10a449088cf0c96 0x20d41b58911017e 0x10141f984010eba) (w 0x4fc08b800f0772 0x25c0a4814f00a2 0x843dd808b09fe 0x53c04581968297))) (q (q (w 0x188216dc00f012e 0x1f442af833101ee 0x1e3c3df8c2b064a 0x45c56987cb193a) (w 0x1c3c56e864d027e 0x3c04b814f0e5e 0x3de01087bb0116 0x190c2908d0f10a1)) (q (w 0x1f7c3ed8bff0396 0x3843f682e3980e 0x1c1c0bd801101ee 0x233c1f5881b0c96) (w 0x45c01d83e305b6 0x22c0a580210f76 0x3de0078097029e 0x1ebc3d18c07017d)))) (q (q (q (w 0xb7a174c4ff0f42 0x1f40e582e30532 0x14fc5dc87db0fba 0xfac3838add0d32) (w 0x9ac5bb859c85df 0xb8c0a687dd0f32 0xbbc07080e302ea 0xfac45a864d0e0e)) (q (w 0x1f040c782db15ba 0x22c0a582e901ee 0x1eec007803b07c6 0x53c09f81170042) (w 0x1443a080970292 0x2a007c3b9012e 0x1222010c00f19be 0xabc05f40518862))) (q (q (w 0x25e0c588fe8117 0x1d2c39085070b21 0x69c54b40f796ea 0x52e30187ba8293) (w 0x1dea0a6c3a50d19 0x184a0bac273019e 0x14f20c7c339047a 0x1fb216dc8d30446)) (q (w 0x13f45c542e392b2 0xbbe186811485d3 0x269217ec0d905bd 0x904439430984be) (w 0x8945034241892e 0xc4e07888c0861f 0x75a192c5070b4d 0xbe614b82f901be))))) (q (q (q (q (w 0x224406086690369 0x224427541b58c96 0x29342bf432d8932 0xf245d6437b8692) (w 0xe3646786d107d2 0x1f4a06dc0db0c81 0x124a1d2c7e70256 0x541c383b98c6e)) (q (w 0x49423883e707d2 0x117c45d43c58182 0x192c0608cf11096 0xbc16643d1919e) (w 0x3fc16f43d381da 0x135a07fc2971776 0xb0c2dc43d58b7a 0x6643cf42cf859e))) (q (q (w 0x6643b943e78eea 0x51c3c943ef8f3a 0x2d945548c44828f 0x14fc5028bb887e3) (w 0x35bc3bb845887f7 0x11ae37f8c8a88c3 0x1c8223ac0d905b9 0x10e223ec59316ea)) (q (w 0x116c00f89bd0eee 0x6240a18137000e 0x11fe0c580f50046 0xb861708d510561) (w 0xe645bf83e103a5 0x18843188c4b0abe 0x1f943f986550be2 0x1daa0e9c3690286)))) (q (q (q (w 0x1d6c03a81651a6a 0x74c4da83e1845a 0x1b441b485bd0b5a 0x2dd439e8721119e) (w 0x74e179841d0fca 0x58c0e9861f07c1 0x10741668113021e 0x233c36882e1137a)) (q (w 0x62c1b58381003e 0x1f940a18117000e 0x116c4388a6f0722 0x1eec0a1813708fe) (w 0x6241aa835906b6 0x62c07a802316b6 0x161455b8a2083a7 0x1b9443d42cd90e2))) (q (q (w 0x2a41e78249119e 0x58409b83691836 0x44c230841d0eee 0x45c0038a4b034a) (w 0x74c01788710312 0x8c5ad835b059a 0x2a20b0c18b01ea 0x301c3f641a587b6)) (q (w 0xd541ac87c10fa6 0xd6c3dd8189022e 0x74e0c580f50046 0x14124c13716e1) (w 0x1d940cc8792859b 0x5843be82cd05c3 0x74c5828b5b0312 0xd6c55b8501000a)))))) (q (q (q (q (q (w 0x62c07a802306aa 0x1acc124819a87c3 0x2d6c0e98b0507c2 0x8c0c4835b06aa) (w 0x3d4002818b0a02 0x66a0e9cab702c2 0x6243598161059a 0x62c07a808d16b6)) (q (w 0xcc450e87ec8493 0xa0c1148a450ab6 0x1a41ec81a50552 0x1eec0c5841506ce) (w 0x26f2114c7d30336 0x309411442a98856 0x2ae400f83790552 0x66c09b83910492))) (q (q (w 0x6245ad86b3022e 0x62c046835b06aa 0x74c0b080f5000a 0x3d4240824e803f) (w 0x62c0b0819f03a6 0x6bc0bf401f803e 0x74e25e8161831a 0x62c5ea8cc913c5)) (q (w 0x2bb2114c397003e 0xbe00f8229005e 0x115a114c01f02c1 0x13c42588b65009e) (w 0x43c00380d11072 0xbc0c5822901da 0x62c11480ed08c2 0x1fb2114c02f000e)))) (q (q (q (w 0x18843fa86ef0ab6 0x359c13483d9079e 0x44c0fb81bf048a 0x21c41b481a507a6) (w 0x34461287ef0046 0x12f401780ed021e 0x8a40c58bd50606 0x26f41b48059003e)) (q (w 0x344430800710e2 0xbc0c580ed021e 0x8a45ea8303097a 0xcc43584007803e) (w 0x302c09f87ed02da 0x2f54181818b00c2 0x10cc09d8486803f 0xc0c0038a828047))) (q (q (w 0x97450587ea805f 0x3b656e88b51166 0x26ac22d825305f9 0x2f8c07641a58f4a) (w 0x3b656e8699034a 0x134190833102e9 0x3b43dd89a1040a 0x2b743268395071e)) (q (w 0x1843e9818b052e 0xcc18180070016 0x21f2076cbd5097a 0x2acc07687c101de) (w 0xbc0078abf097a 0xc0c003800b027e 0x32c43f8ab281db 0x12f401780ed01d2))))) (q (q (q (q (w 0x1fd2017cbd50606 0xc0c219813b0b52 0x4fc5e087f481db 0x1c01780ed0016) (w 0x12343a7402f8606 0x1a143e08083052e 0x44c10780d901de 0x9a413981f70f76)) (q (w 0xda40df80330152 0x1f946a387ed0a06 0xecc02880cf01a2 0x3c09f83bd00aa) (w 0x2c25d80610126 0x1c0c580ed0fea 0x1f4c5ea8303097a 0x30a2049c02f0736))) (q (q (w 0x184516816d019e 0xcc054838f167e 0x1541d98d4f06d2 0xc0c25e818b00c2) (w 0x2aca076c60517aa 0xb140a9411383a2 0x10cc064811302d6 0x62c076800b0196)) (q (w 0x2f5418184bd000e 0xbc04988950c0a 0x2fa2017c0070606 0x278a049c02f0962) (w 0xbc049818d0fe2 0xf9c3a483ee805f 0x226c5f584090b3e 0x13c424884ab152e)))) (q (q (q (w 0x25e456c877d0316 0x25e440a845901d6 0x24e003814515b2 0x116a064c0070289) (w 0x3ac0c48055174a 0x44e204876481db 0x2c076877d0332 0x62c18980070f26)) (q (w 0x24c21480c9189a 0x1c00540938316 0x4fe01783130193 0x233c53686d115e9) (w 0x62403681538fca 0x62c076417581d6 0xbcc51e893281db 0x63614b8c050bee))) (q (q (w 0x1074299894b0829 0xbcc0c686011a86 0x72c3f58c051266 0x36456e869901fe) (w 0x1eec3be819f164a 0x13fa0c6c00f06b6 0x2a4425a84b9178e 0x1f040c68051017e)) (q (w 0x4fc07687d306b2 0x622076c02f0126 0x66c0a180eb0752 0x62c189800701da) (w 0xbc0a2802f0126 0x28ec5fc402f800e 0x1f9c46786e50f26 0x3ac3e9802f0fd2))))))) (q (q (q (q (w 0x239400540938336 0x8ac11f806281db 0x21c03080eb00ba 0x24b209fc135164a) (w 0x1c07641438516 0x350c43140ed91fa 0x72c44082f30fd6 0x1f0407f82971916)) (q (w 0xb1c22785b8828b 0x5141c8842b142e 0x1df43e98add0d32 0x1843dd80d901d6) (w 0x241ad8135164a 0x24c1ac802f01da 0x1fcc23482a281db 0x1faa0a2cb3d1b12))) (q (q (w 0x3fc0e081cb1256 0x1eec56e8699028a 0x23f43be87d306b6 0x1f0406c80eb003a) (w 0x3b404887e906b2 0x2c940c9800a81ff 0x1c076809101fe 0x4d406a40ed8126)) (q (w 0xe442638d9c81ab 0x62c07588fd01aa 0x516099861681ff 0x63614b892d0fd9) (w 0xd6c19882ff0f76 0x1c005818b0172 0x2e659283590f82 0x2e45e88b250191)))) (q (q (w 0xf5c1e783d90fa6 0x3b443080ff00d2 0x306205cc093005e 0x63458283eb09e6) (w 0x2ec14b816b0662 0x11643dd841d086a 0x1f040c5813306b6 0x2c9401783c106b2)) (q (w 0x32601784c88177 0x218400380bb0015 0x218407f87d3164a 0x2e4049802f01da) (w 0x177 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(1,220453289410566),(3,1105953),(7,14698537099),(14,14161666199),(15,37222846554355942714429073314198462497),(16,1058466873409659014),(17,990912328102027411),(18,129208119517298),(19,76171182126842489181798432),(21,59847953079089831810809991),(22,76171514159228618041065587),(23,14698364961),(27,527426234951974958342899630214),(28,435805674616520401644369838214),(36,13893157015),(37,4462669911486872350414054800654482),(38,6494024117452704669832),(39,8154442781860782784658),(40,120960977158258),(41,72544035498902454085812246),(44,8154411253364453253266),(47,1892559),(49,53199119357152700186869899),(50,34760565182894980355907613),(53,139104931954781),(55,1085496718316494962),(61,1751943688910684175),(66,23575750664013640577925126),(69,1017933924523991154),(71,113809252556943),(73,1008908581783961633),(74,837769593967050778),(75,15101173793),(76,139104932823154),(77,14697775127),(78,1139539913039536242),(79,510079659085119510680716787846),(80,626472924366164547869290889416),(81,1058472921126355058),(85,9150666050926625734753),(86,9187518990734413070488),(92,8265064685210742956065),(93,8265132239205153513505),(95,1017933924792713330),(96,10551947481160811274251),(97,134150821666930),(99,66499000275189672045895722),(100,7822257239256711716897),(102,7859114700806605160595),(106,544757696257681158551547027595),(107,8485984209099603533871),(109,14942002325038624227334),(114,1035928528602734689),(115,1013397887357427826),(118,8265100714007761920033),(121,1040451924338860179),(123,34156139364758386114945066),(124,115462613950599),(125,1035891143395065898),(127,4543799557155771815056417450237985),(128,5755866086190589894703),(130,1139547609553813618),(132,1035949424961503432),(133,916183833466578105988018880562),(134,626446022704158281875865084041),(137,15101231120),(143,72846303955397148637479047),(144,139104395567159),(150,32342123337914710390685710),(151,8670879544034477555811),(152,9298240006267967594703),(159,4746584031251832972515985685880971),(161,806203161198420015),(162,66496823753066854348906636),(163,47152719195987748139262007),(164,1085491219952558233),(165,10552321279929815875606),(166,13355924648407215857675),(168,66499000662538279307149450),(169,113260369223694),(170,1117019163707097185),(171,116561924006023),(172,1139547609620979900),(173,129208119640178),(175,66196436693304502038814734),(176,123705662570529),(178,50583642456090),(183,9298167940976811278486),(186,927829494840115353),(188,1288047087694594070),(189,1288047087694594062),(190,1288047087694561294),(191,86871620321313),(192,76171477274744365234659425),(193,123709823377563),(194,767611684168065468537604784168),(195,76171477279255116050219122),(199,114859537981668596111482906),(200,53332421107741),(201,5866771763054372855950),(202,113652235457531251960594505),(203,8634112174819372351602),(206,9150643533480057020530),(207,123155504037921),(215,15100780689),(217,124252666609715),(218,71282305685716634040921000708099268631),(219,222104838832168),(226,13893034119),(227,13208413748962376736809),(233,10604445729),(234,117269752542751101043810383),(235,16926990841650492131721238),(236,127008761045127),(237,1040455772629557383),(238,127007083249814),(243,1139540462795399282),(245,13873608934620694192169),(247,1612345298024603689),(248,623997044324487282064853745838),(250,1139547611097325726),(252,1139543212648104124),(253,43435407302687),(255,16175079440),(256,128103306305670),(257,136350046290017),(262,3800385095994014294027),(266,14094114963),(269,1058472916696588402),(273,139104932405362),(278,183623744012302),(279,111225787617547597250306080),(280,139104932995279),(284,981871590654828571),(285,1666456670857748530),(286,1414190210337841178),(288,37782510941167465194053646),(291,1139543212715417714),(293,104579868404599722252656671),(294,1139547609687761010),(299,10268860530),(301,139103321710749),(303,2515303550009019421672902249234470),(313,98967926202513),(314,119857237205024),(315,63140865400600210088290008187105935388),(320,1139547611097522345),(321,131953543487662),(322,14831853600),(323,6567734528705788272754),(324,85214298890262),(329,94908794393493469892411451),(334,17531416866987303042629638),(336,6287829244992428595538186706436102),(339,1121520564580032626),(341,1139547610359275727),(342,139102516559986),(343,124257364500594),(345,819754100241612915),(349,837755294745616398),(351,139100906021032),(356,9298167906338032844830),(357,1139543211641249949),(359,115461137539186),(360,4766908538978287230469930816168050),(361,134705007009907),(365,9335174029561079971954),(368,85771570913305),(369,128655343083563),(370,139103321710737),(371,9187564045425672831090),(372,71032915243979706371031154),(373,1139543212379873394),(375,9187239745015581409416),(376,114852565058373787260248124),(380,299616248301339463385859964953),(381,4464512927989814886425),(384,4427475311459307946008),(385,123155906789409),(386,139104932520117),(387,1121528264047370354),(388,307043890308155370335036063782),(391,1062978719373975691),(392,4169428061659701960721),(393,14698143891),(394,3449203),(399,7505387883296789250697935456788507),(402,111829918476949987696984103),(406,1932097572563058717),(413,940939013525403961419945697309),(421,9335137991967364071457),(432,66528037625904),(442,1121523315976560841),(445,1139543210299138205),(447,127004264513674),(454,436892599731879950),(456,121510666289266),(457,37782879903088132489469969),(460,131951059410991),(462,1040455223813054579),(465,27506161805062804009533446),(466,119859249930267),(471,1139539913509298381),(476,29319882629919617180581894),(479,128657491869899),(481,8634067138824709456076),(482,55501069833355360575853292354145607707),(488,20106541055307373028807192243696033815),(490,1103450634692812860),(495,1121530463070601422),(500,183623744045070),(501,420),(502,12322780866295170981919),(504,1013431426824650909),(509,4178636939803671142434021946114070),(515,1139547610426384498),(516,15101231249),(518,132506251952285),(523,1008926726879838322),(525,72543814313632103021019278),(528,4612231017210392829981),(531,1522279352455815186),(533,14295916658),(535,120410819158130),(536,14698569842),(538,14161174642),(539,1017933924591100018),(540,981901281160478835),(550,465519862336850895076083253388),(558,14698012786),(561,9335174026810422042738),(563,1121523862779265176),(565,11437927144847548284983),(570,1396198901371297830),(571,1558296054712647706),(572,1558296054712582170),(573,1558295504352788506),(574,7584186416),(576,123708950888562),(577,119857236893723),(585,1747449987975569480),(594,4612231017210728374301),(606,123155906756641),(609,193520556769312),(611,1139532211961094177),(617,8486430115495793778730),(620,67797402372312750923445173886997069834),(621,3579082699059637731350),(622,8043708259925788590112),(623,91277847339953085911261201),(624,355801964828901393),(626,1499182),(627,193520556802136),(628,12987070831177367224352),(629,193520556802080),(630,17594266599438),(631,9187518995683692052594),(638,129208120270962),(640,15436898419),(641,15705333875),(649,1053968764427460658),(660,75264635327069211141005426),(668,139104932995150),(670,1080992019109970070),(695,139104395993248),(698,9335137998015014060238),(699,9187564045425672847533),(702,71032730754029767500349595),(705,9335174029561348718773),(706,123709823377561),(709,76473561187229983072297136),(711,202317723697256),(713,202317723697200),(714,202317723664432),(720,37783175028475312430604314),(721,104576326593708772664172570),(726,134705409843314),(731,134155586650226),(732,134154512908402),(733,124258908258418),(739,14094163992),(740,16926990841650492131688462),(742,563012631691485213),(743,139104933027954),(744,136905641074802),(745,129207382007922),(746,139104664330354),(747,139104664068210),(751,75264524642109967161540760),(753,9335169523759611019379),(754,1117027409843110003),(755,1135041810500321395),(759,1693419988130267224),(760,1693419988130267192),(762,66527433523256),(763,63779392602162),(765,1121530463137374361),(771,563014282167197728),(774,1711436585663037532),(775,1711436585663037500),(777,1711436585126035516),(778,1504261105521385486),(780,1121530463137849554),(785,1139544860908814445),(786,9187564043224904753297),(787,1585329197751664672),(788,37783101309035419481268255),(789,563016481593196636),(790,4612194957624229470234),(791,1053963273782313099),(793,990912328639283339),(794,886401642377635721902182293551),(795,213856219643910),(796,4612194984015327363120),(798,76473745650164370754699433),(799,213308745809960),(800,222652312666118),(801,224851335921670),(802,224853617901608),(803,3449143),(804,58830449360938),(805,3514655),(806,3547451),(808,8670987648569691291822),(814,371),(815,3383583),(819,1121498024121827481),(820,12987052816778052313120),(821,12987016787981636984849),(822,218256548134952),(823,220455571390504),(824,3099404326940413845510),(825,3187043),(826,8117553796213009211526),(828,3350823),(829,32038452888361113923944458),(831,28110587807869520008265734),(832,563013732679901244),(833,463901001343385614),(834,2914918856409968099342),(835,6368825186185023938097789209231366),(837,1139534414675697817),(843,139103321661585),(844,3547447),(845,2103172047373022330904),(846,120408805294214),(847,10551803340134145040406),(848,3416379),(849,544759813427198308464242081834),(850,132506251927705),(851,4612122900030191558685),(852,13872496542762679066649),(855,563003285842886688),(856,4612231017211802509372),(858,3318099),(859,3318109),(860,1824026575072108616),(862,224306009833544),(863,30790016974870),(865,32039633624114613744893962),(866,1085491215857999887),(868,3383631),(870,58829979639878),(871,3481935),(872,3514703),(874,4206235996809310306322),(876,11585118278274758623261),(878,76171182126839191989338268),(880,13208949747138566045766),(881,8855085730906832756774),(882,3514715),(883,2170366398229017461856369264246802),(884,37480131907821365445066780),(885,36573880323514957748928556),(887,68727060914224),(892,1035948325114331336),(893,1058466323049701515),(895,1720343),(896,124259512238194),(898,136901547139241),(899,3449191),(902,1010267275345448851108805279782),(903,3416427),(904,68725986557981),(905,3481963),(906,62128917250080),(907,132506588029042),(910,896306371617738378730550288463),(911,9298276029017134923869),(913,13651153631026661179442),(915,68727060914280),(916,13577312604388663763017),(918,37783212025555599678210098),(919,416),(921,1062978720179241074),(922,517946396431958042),(924,28723617905),(925,123709756645490),(927,563013732679901276),(929,124259646742642),(932,563016481593065532),(933,26391433527334),(934,53332488683552),(936,1139539913509404845),(937,190771777732640),(938,424),(939,409868250168680467),(940,102262299353139),(947,927828394320977935),(956,9298167939323515895838),(960,8043618172539877081231),(962,347),(964,1139531116342124698),(970,76473745654669071705620632),(971,409860003831472142),(985,37783396492986988374745143),(990,9335169526510470668403),(1009,100957481266341228218777670),(1016,123709756219537),(1019,9298140911124588765262),(1023,32438948806682),(1027,9298276037814301646908),(1029,83571004678233),(1034,138550948626493),(1037,17594266632214),(1043,940939013525403965817992208413),(1044,83566574952471),(1046,14698463346),(1048,15503843351),(1049,1504255607157899334),(1051,1720391),(1052,15101231311),(1053,1504253408134668358),(1054,10551947470165694996502),(1056,8264979067335235330075),(1058,37783101309046414865981457),(1059,355810211233259546),(1061,6510280736),(1062,3357573164031870754841),(1064,517972787932479526),(1065,3099395317540793450536),(1066,3481959),(1067,63779392733266),(1068,7464233779847732975262145941504072),(1069,1058466873409683663),(1070,120960977551474),(1071,9150670557278186627245),(1072,14228775057),(1073,131955691208861),(1074,3547423),(1075,129758144512043),(1076,83571004678176),(1077,11142297321521979711530),(1079,544999334170386520),(1082,11142315338119512449038),(1083,842271545871089778),(1084,14020088512500382261301),(1085,12766200861180406939674),(1086,1646742),(1087,7416298266895443984529),(1088,1116992773346967574),(1089,88521223381088),(1090,121504357154906),(1091,15100805277),(1092,56826413324833400894414988),(1093,1058466322848489614),(1094,1139543212648005808),(1095,381),(1096,3514721),(1099,4612203994514123972650),(1102,123708481183889),(1103,139103322218696),(1104,1720521),(1105,1139531116141191322),(1106,139103322202272),(1107,3481903),(1109,120410281861234),(1110,12323713114164265476113),(1111,1292563332980850710),(1112,16175079636),(1113,463901001410535438),(1114,3547439),(1115,139103053766856),(1116,3416445),(1117,213310893555784),(1118,139104932528242),(1121,120960977617043),(1123,1139547610090455154),(1125,3416411),(1127,428),(1128,1139547611097473208),(1129,139104932921458),(1132,1062978718434410635),(1133,9298167939323516395550),(1134,121508719665298),(1135,1053968764359983142),(1136,13208413754460270542886),(1137,8633787858466026315806),(1139,32989308665882),(1140,3481969),(1144,67707963308071667656384545),(1145,126458133069938),(1146,132502963200105),(1147,833263249520951440),(1148,120410684883144),(1149,616564261504849560192244039702),(1150,10671546506),(1152,1918659564040838266886),(1153,32340684347767820887670790),(1154,13208332681418425950255),(1155,9298275992726473170974),(1156,3416435),(1157,11142315338119445266446),(1158,67706339863979995392180257),(1160,16174973135),(1161,851282596570955932),(1162,129207784136843),(1163,1058466322848465038),(1165,13577348635934461386769),(1166,1139543212648317098),(1167,1139544862318485724),(1168,1139531116342493384),(1169,115462009725075),(1170,927837191353401366),(1171,139104060407989),(1172,896306371543924372040243961903),(1174,481918149437308975),(1175,10551803352778528759833),(1178,116562125750422),(1179,13893197974),(1181,13577884581334025592879),(1182,1058469622188712090),(1183,116562125750471),(1184,123709890977992),(1185,1058469622188753101),(1186,76473450479738993235148974),(1189,120410617782426),(1190,86871888805921),(1191,945869731268804746),(1192,14228742294),(1193,128658296430691),(1194,32039633624114613744893967),(1195,1121528813869736050),(1197,121510196510920),(1198,1135044010866016371),(1199,10403102867),(1200,85222218612870),(1201,1302582),(1202,13356357008817132494946),(1203,1121530463741853896),(1205,1302574),(1208,66526963761184),(1209,14698070130),(1210,1139539913039519898),(1211,9335151511563212128460),(1213,1139544861244612796),(1214,16712106153),(1215,12282159242),(1216,299615947471990259758389592082),(1217,66526963793952),(1218,481935743771099215),(1221,15503794342),(1222,1099007517198532722),(1223,139104597278893),(1224,28455182449),(1226,13356005721448725102666),(1227,563012083009732650),(1229,127007687565462),(1230,12765709902292852490266),(1231,1139539913509396685),(1233,409860003831472150),(1234,517973337956999210),(1235,9335133493865563725938),(1241,37782879731931553494065183),(1243,126457931743432),(1245,53332421484576),(1246,1720455),(1248,9335174026812032729202),(1249,139102919499930),(1250,67707483562114764608946209),(1251,32989308600346),(1254,13208413754460270772294),(1255,129207784259659),(1256,136904701657257),(1259,136905574195431),(1261,129758144053323),(1262,626472622171607639805522198643),(1263,12765561280205473407007),(1265,86871888756769),(1266,720662262310920328),(1267,891425031574052344718489616454),(1268,517946946456313882),(1269,9003002017000365203609),(1270,14020088512500852293692),(1272,1121528813869990002),(1274,1139547610090717298),(1275,14094057610),(1276,9335174025712856998109),(1278,10551893412126692425745),(1279,708167595791243854139286085654),(1280,14295441555),(1281,1139539363686375538),(1286,827035228664883611583922954254),(1287,1085496717980688557),(1288,69521278336081311319507059),(1289,916142128071627735384957280306),(1290,120960976576539),(1291,8117283551094550700171),(1293,34759974995184208725999622),(1294,481918149437284378),(1295,10551893420373096783894),(1297,9298240006267967611082),(1298,1040455772629549103),(1299,9298240006267967471818),(1300,1622039),(1304,14020088509751536082989),(1306,76473745650166570851860680),(1307,9335174027361318961352),(1308,76171182131347190535807180),(1309,1228883),(1311,12765709898993713274909),(1313,9335169523761758765171),(1315,1121523314097250473),(1316,179771359182854),(1317,14094164121),(1318,139103053611165),(1320,102265185861665),(1321,1139527814250438770),(1322,114852565094406983399596124),(1323,119860996128883),(1324,127008224387187),(1325,132506655146185),(1327,136901345615986),(1328,136904701657289),(1329,13289054361),(1330,15503794326),(1331,1801502528748806162),(1333,132506990485680),(1334,13288857753),(1335,14295416946),(1336,15503401095),(1338,1062978720179503218),(1339,139103389261938),(1342,1139514621117661341),(1343,1139547607003398258),(1344,1085496717980950733),(1347,120410684342406),(1348,1630361895557636173),(1349,198465338834984),(1350,128108608643282),(1351,94909975052706117683920943),(1353,1058466873409265803),(1356,15503376519),(1357,9335174030110500823154),(1360,10268893322),(1361,67707963312575267686416417),(1362,74961665795205130460020768),(1363,353),(1365,679959),(1366,1666466566462398514),(1367,120960977158219),(1368,9335137998015349252265),(1369,121510733349021),(1371,15503450247),(1373,1053962166820683855),(1374,8560329705972183711912),(1376,9298280541963484291187),(1377,626472622134709627167352127603),(1378,1135044010866090099),(1379,9298280541963484373107),(1380,1135044011469906035),(1381,9150593953743793029150),(1383,1139539913106604205),(1385,8634112154473641828406),(1386,91277847448039477437923375),(1387,1531950),(1388,1139534415481421978),(1389,111229698818183583327068231),(1390,432),(1392,14905446625006609326090),(1393,109416273159295822887477290),(1394,824251651280019601),(1395,76171514195260713998024819),(1397,139100905865373),(1399,14698487922),(1400,130306826453197),(1404,287),(1406,136902889373845),(1407,1585399025262854176),(1409,1117024664487215311),(1411,1139547611030405333),(1412,9335174029561080414408),(1415,1103511116020621519),(1416,12323713114164265476110),(1418,13651153627726985224245),(1419,76473708734155476956676211),(1420,119860660609139),(1421,12987016787981905813536),(1422,1585320401255899168),(1423,76171514195260714602004595),(1424,136904366006386),(1426,716158662482206859),(1427,113812742193227),(1428,1139543212648112304),(1431,70730462468694406227099762),(1434,76473745587108477205397618),(1435,136904701190297),(1437,4685796223563058870448514441199730),(1438,136903493369970),(1442,139104932528309),(1443,15436759246),(1444,10551803340134145040398),(1448,9335151511563211866289),(1449,86441553675610017862246425),(1450,1139531115805499549),(1452,116009685147786),(1453,13892763783),(1455,14020088505352482938909),(1456,1842004685268148230),(1458,123709890822301),(1461,120960977551507),(1465,13355929156954645700650),(1466,413),(1467,11585073224685896048666),(1468,1139531116342476954),(1473,1008919579853389968),(1474,98416425255046),(1478,124259512262770),(1479,9335038901779036323954),(1481,14697947250),(1482,8523413684433464967302),(1485,1017928976990388338),(1486,134155586986098),(1488,76171182131344440615600298),(1492,127007821758663),(1494,6510313504),(1495,1139547610761625714),(1496,128107802738802),(1497,10551974491763392094230),(1498,129204025663563),(1499,9335174026812368273522),(1500,17044175241230),(1501,11437499272096421175334),(1502,15638012054),(1503,355810211233259542),(1505,9335174026808475754610),(1507,1040451924674576498),(1508,1121528813870399654),(1509,11585118260682304167978),(1510,123708950970525),(1511,30829600828698431366184966),(1513,1135041810433212531),(1514,123155906691105),(1515,1058473471284396146),(1518,481917599077490714),(1519,1657386792527921249),(1521,113260301246479),(1522,164378196393990),(1523,1121528813870391410),(1526,4243233067197262110767),(1528,1139539913509036205),(1531,1139543212648366256),(1536,8634112154473709068347),(1537,108207494967663784778072111),(1538,517946396499173398),(1539,4243233054552609906714),(1540,10551893411576601034759),(1541,1058466873409249419),(1542,123709756268701),(1543,13577348635934797389872),(1544,120960977584242),(1545,16175079625),(1546,1121528814205984944),(1547,1135011022027235487),(1549,4300328926383309274431919636971656),(1550,139104932765865),(1551,1139544862318485692),(1552,139103321694353),(1553,12765628834750780792858),(1554,16174973073),(1555,123705595404321),(1556,1135011022429913265),(1557,13355929156955920621615),(1559,1121523315976298665),(1560,138546586230899),(1561,1013396238090018961),(1563,139104060145757),(1564,7637672709877644050571),(1565,1121524415823773900),(1571,128108541395150),(1572,123708950945945),(1573,1139539913106628796),(1574,123709756276893),(1575,129206375235754),(1576,6789217058629136621704),(1577,7600878300365559554063),(1578,123709823361177),(1579,1657393389933232205),(1580,1504255607157899278),(1582,68725987041312),(1583,1058466322848104590),(1584,1504245711217352721),(1586,9298276032309361516649),(1587,8707921672960638042284),(1588,139104932823221),(1589,16174931984),(1590,9298240006267967209642),(1594,12765628834200420605963),(1596,9150404784419448447030),(1598,2515296122368783587787465577086982),(1605,11437499272096421175318),(1607,442414),(1610,75264524642109965081100456),(1611,136901546647657),(1616,12987052816778924777545),(1625,86441553675605619815735313),(1629,9187311814154826997899),(1632,1058466322848006215),(1634,1080965627274182828),(1635,109412398870107956040917039),(1637,10551947463568558104593),(1638,9298240006267967193133),(1639,1837537373954220104),(1640,1058470171944239243),(1641,581655),(1642,15089702393262884872232),(1643,1842038771873669164),(1644,123617277286611945135743031),(1647,1058466873409659027),(1648,36573585112556085078188038),(1649,1751932692720738310),(1650,1121530463808970936),(1652,1085496717511073962),(1653,123705796829329),(1656,1751930493697449994),(1657,792729752825872427),(1658,37782510941167465194053654),(1664,13872496542763753201720),(1666,891425031574052344718489354278),(1667,11437526291494759424041),(1670,117581244339748101895807014),(1672,1121528813869989997),(1675,1823983689688825871),(1682,86441553765684210439553055),(1683,123709823328401),(1684,1135026959375073312),(1688,139104932503705),(1689,113259361722383),(1697,136905372786872),(1701,66498483964537087903039633),(1709,7859141725703172726920),(1714,11585118260681968443421),(1716,108203104088588605979025455),(1717,123709823377565),(1724,76473450479738993033724076),(1725,9298140900131283918875),(1730,1058470170803527819),(1732,136351656902713),(1738,12765561280206010277919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x324099810d13c9 0x2ec1c884cb098e 0x62c43080ff0172 0x2e60768093005e) (w 0x1faa05dc1351871 0x1eec45980c980be 0x3b4488839881db 0x4cc0c48a0100da)) (q (w 0x2ec1ac87c10016 0x1c0c5835b0f76 0x27a076c19f01d6 0x2c003818b0266) (w 0x27e0cf80eb000e 0x29340b780591495 0x24508845b06ee 0x1c0768391013e))) (q (q (w 0x8b202cc19f01d6 0x116c1b588cf0da2 0x3fe03680ed8fca 0x27c09a8175033d) (w 0x27e049818b0172 0x11641b9803706d1 0x3ac003818b14da 0x2c1ed8144806f)) (q (w 0x16404f80bb006e 0x24c05c819f01d6 0xde01780070316 0xfc42784059812e) (w 0x21f44ad4093979a 0x1df204bc0eb1496 0x13c4049809705c2 0xdc01780590316)))) (q (q (q (w 0x1fcc21087f480b3 0x26da04bc7d30f26 0x120c04a842b0146 0x104c01786dd0fa6) (w 0x33ac40a8409081e 0x164172818b06b2 0xdc02c8403006e 0x1666138a51006f)) (q (w 0x278c017818b0125 0x1fb202cc03700b2 0x10ac22a409f8d9a 0x29c65d8c508173) (w 0x1ccc3f640a784e6 0x11ec13383a103be 0x5a41ec811700ae 0xc40198107082a))) (q (q (w 0x62c04480a70152 0xc0c03087e5097a 0x257c0b4403397aa 0x21fc052836907ae) (w 0x32c074818b13ca 0x1645ea8303097a 0x29d404f4057806e 0x19ec0f282de8113)) (q (w 0x2b7436682bd0d32 0xfec39a8c05046a 0x3bc3e08095052e 0xe9421c845901b2) (w 0x22401b87a5005e 0xe0c1b483cf07b2 0x1f4c25e836b071e 0xec01787e50fce))))) (q (q (q (q (w 0xdc02c80570016 0x8944e74089800e 0x21ec23d87bb09fa 0x233c5dc86e517c6) (w 0x1e9401783a50fce 0xdc00380570016 0x115420e845b01b2 0x13cc370409f8112)) (q (w 0xf94019855d0fe6 0x11ec3dd82250736 0x1b943838be310f6 0x27c46783eb1772) (w 0x116c22a80d9083a 0xbc1d287e70722 0x1f945ea8c250f4a 0x298c00380570016))) (q (q (w 0xdc02c84bd0112 0xce017808914ae 0x62c00481090095 0x15e01b802f0606) (w 0x15c005842d1245 0xe0c53180950662 0x1e9401783a5000e 0xc0c25e80d106ca)) (q (w 0x30241d14057806e 0x1fcc06c842308ca 0x5bc6ca847909ce 0x1f9c248834b158e) (w 0x252044c8910c96 0x365420e845901de 0x27e3d287d3097a 0x2bac018827f1219)))) (q (q (q (w 0x1e0404f84970fea 0x62c02581690662 0xe943f487e7097a 0x2c03087a5005e) (w 0xdc5ea8303000e 0x27c04488ce813f 0xbc1d287e90fa6 0x28043c280370f4a)) (q (w 0x10ec1b387e500ae 0xdc18184bd01a2 0x27ac19883d480af 0x10ac500804b0fea) (w 0x105402b839114a6 0xcc1b2836701a2 0x12f418187e70fd2 0xdc017818b00b2))) (q (q (w 0x1c9c62b86c28067 0xc0202bc51f08ca 0x1afc16f82b503ca 0x17442dc828b0562) (w 0x139c0c780570fe6 0x22e43908699133a 0x2b7437288910d42 0x1f04467872f16ea)) (q (w 0x2a8407784970076 0x29bc50087f501b2 0xc0c1f18a530856 0x10ec07e87e70fa6) (w 0xe943f487eb10c2 0x17c3f787a5005e 0xdc5ea8405097a 0x2c7c025403b8066)))))) (q (q (q (q (q (w 0x1fd424b85a10662 0x1f4c0c58b071402 0xc0c25e80d10fce 0x1e9401783a50fd2) (w 0x276c4ce4057806e 0x1fa43f387f50302 0x5c405289e480b3 0x81402c8a4d0096)) (q (w 0x163c39a83310abe 0x2ac28f87c1012a 0x1c8437280570fe6 0x1fbc01d8b75119e) (w 0x62c3d287e9074a 0x10143e9802f000e 0xc0c43080d107fe 0x12f45ea805f0fd6))) (q (q (w 0x278a017c0370066 0xbc201817f1892 0x1cd2017c0370066 0xc2c0df4033822e) (w 0xee60287c0806f 0x11641b480c51a95 0x15e07480cb1402 0x1eea02cc7490fe5)) (q (w 0x12c42e9408984f6 0x1445778ab2813f 0x29601783030282 0x2184030839102d9) (w 0x29e017818b027a 0x21dc09c80cb050d 0x12f401780070016 0xd843f540ab8606)))) (q (q (q (w 0x9a43f981870fde 0x306c0548afd184a 0x161a05dcbd50316 0x2ec02a855b184a) (w 0x21841c888f100c2 0xcfc0df8031068e 0x12f405280a70686 0x89c181835317aa)) (q (w 0x313a05dc02f0156 0x2ac11380bb076a 0x2940538329005e 0xbc18180ab17aa) (w 0xeec2028ba0814f 0x23c40b383910686 0x89c05380d114a6 0x4f405284bd0316))) (q (q (w 0xc0c0558061005e 0xbc43f440a797aa 0x1fbc30a86cb1172 0x1b405387ed0fce) (w 0xd1c3fa83310fca 0x1744e283911546 0x4f40528009000e 0xbc5ea80ab00c2)) (q (w 0x23c40688c250606 0x1c02e89c50722 0x4f400480a5097a 0xc0c0558061005e) (w 0xcfc0b3405d97aa 0x18e43fa40bb819e 0x20c198834711b6 0xe441d086851546))))) (q (q (q (q (w 0x45406888610fca 0x9a413f81f70fde 0x1eec0df8031009a 0x1f9c102821d0442) (w 0x2ec05387ed014a 0x2ac09e8bd500c2 0x62c01784bd0606 0x7dc6ad8860818b)) (q (w 0x33e01880a9077e 0x59c1c880d110c1 0x33c0df834302da 0x2ec062805d00aa) (w 0x2ac09e8061014e 0x12f4017818b014a 0xcba02acbd50606 0x87402ec3510566))) (q (q (w 0xd0c444800b027a 0x1c0c581bd00ce 0x2f5418184bd005e 0x2ec02e406780aa) (w 0x183a02ec18b005e 0x1fb446c855f111e 0x1fca052c5bf0d62 0x1fbc02a80a512fa)) (q (w 0x2f5403381bf0816 0x1543fa83670bce 0x179c06888f0814b 0xc0c1a384bd05a6) (w 0xbbc2488058814f 0x12f4018818b11e2 0x125c3f4405997aa 0x15400f87490fce)))) (q (q (q (w 0x14ec2ff401f8fde 0x104400f87f3061a 0x16406888dd06d2 0xd1c3fa80a5014e) (w 0x1545ea805d0662 0x4f405d81bf0012 0x62c01784bd0606 0x2d5452c401f80ce)) (q (w 0x1bbc0e587f50fd6 0x62c57287c10e96 0x2f5418184bd005e 0xcac551405580aa) (w 0x34402a836907ae 0x9fc0fb81150fde 0x1343dd87ed04d2 0x814110822700b6))) (q (q (w 0x2ec0df8031003e 0x12f4017818b027a 0x7e0338bd50606 0x2ec0df8031021d) (w 0x2c09c80e90196 0xbc003818b003e 0x19c5ea8303097a 0x6fc15280cc803f)) (q (w 0x32c43f803106d2 0x2c4f2813901d2 0x19c00f806100d2 0x62c25e830317aa) (w 0x582003c02f000e 0x1a00fc00701fa 0xd4c0a54031984e 0x46c325894d01b2))))))) (q (q (q (q (q (q (w 0x1f944a087e7119e 0x1e4c0178403081e 0x349c00380310f4a 0x7e003801f0efa) (w 0x1c00f888713c5 0x1e01783550316 0x4ba00fc07b0c7d 0xdac23d850f0736)) (q (w 0x3d44de845b083a 0xfac38388cf0dca 0x1f9c0e580d70fda 0xd6428287c10fca) (w 0x2d6c1ad87bb06aa 0x3d40c48137022e 0xbe005808d0342 0xbc07a8a990fd5))) (q (q (w 0xbe1aa87d30016 0x3c40c9809101fd 0x7f4233402f805e 0x119a018c2010c02) (w 0xc4054827f0b36 0x12446028aa4809b 0x3ac6c480d9000e 0x258c0178b2506b2)) (q (w 0x112406a405586aa 0x13a02cc1a1142e 0x16422280550862 0x2c940758009003a) (w 0x2acc028405b805e 0xd64174813f077e 0x1760d081350012 0x68460b8063069d)))) (q (q (q (w 0xefc09f4067810e 0x113c0698067123e 0x15450b848902da 0x309420289b700ba) (w 0xd540d0805b0822 0x3ac030813506b6 0x684026802f164a 0x184043800506b2)) (q (w 0x1360178b2501d6 0x16443184bb009d 0x13e5928009003a 0x17c2af847d00a5) (w 0x35422788630c36 0x11541c78a4d142e 0x3641348c29009e 0x2409a844d06b2))) (q (q (w 0x1840d08b2501d6 0xab401d87d2809f 0xd3c01a8a4d01aa 0x13c03180390152) (w 0x36400282b1089a 0x24043813500c2 0x2c940758d890342 0xa0c01c403586b2)) (q (w 0x331438240398376 0x2a4614824515d6 0xe422680350062 0x4d403080eb009a) (w 0x140048087164a 0xd641aa835b005e 0x10c40af40058342 0x206c55581648013))))) (q (q (q (q (w 0x19f46838216805f 0xcdc67886410c7e 0x1cd44f48b77007e 0x2d2408c80e301c2) (w 0x17da018c2971766 0x2c741e84035883a 0xe65ba86f11346 0x18ba01dc07f16c1)) (q (w 0xd945e3404d8922 0x206a029c4ef009f 0x544284055824a 0x11432440138026) (w 0x14cc45b40598086 0x1eea02dc09911a6 0x80c3f4405d948e 0x18e27e857480c3))) (q (q (w 0x307a033c8411005 0x1fa2034c5d70692 0x1ee0b9830304ea 0x1eea043c0d902b5) (w 0x6fa046c357108e 0x2932048c2cb124e 0x15cc558809114b2 0x29633483d08123)) (q (w 0x224458e87e10f7e 0x33c40ea40a7919e 0x3043e788231096 0x1162054c8cf0c96) (w 0x19a41e887cb0496 0x2c745d680a70152 0x206c06c88cf1122 0xe9404880a78fd2)))) (q (q (q (w 0x1ec1ab872f1196 0x125c0da87d080f7 0x233c40d8bad0e3e 0x1ec048c3a50fd2) (w 0x1ee00387e706ae 0x2a63dd83a5108d 0x18da03dc00700f6 0x1f2c45d83a10eae)) (q (w 0x2ae467864b0182 0x232c1ab83a5014d 0xf8c03d80630e5e 0xd5c04840638152) (w 0x26044c2409180c6 0x13a43f087dd1942 0x4946bd8b1d092e 0x2efc04380670256))) (q (q (w 0x224404887bb108e 0x18e03d8063119e 0x18a033c205138d 0x1372031c7e7000e) (w 0xf8c03dc1730826 0x299a031c00700c6 0x1e4a048c43d0006 0x20c44d140a78d4a)) (q (w 0x187c1bd85e48153 0x1a3a05dca5b149a 0x1f92060c29f1a2e 0x18fa031c05f00c6) (w 0x119442540c599e2 0x12a01cc0390197 0x296402b84390892 0x3152025c1ab08b2)))))) (q (q (q (q (q (w 0x2d940254057898a 0x1fa434b8a59102a 0x2d4c01c83310efa 0x219406c87c1012a) (w 0x2b744d1808d09ba 0xe943f381730fca 0x2a43f3404b8fa6 0x1fcc003804b0fa6)) (q (w 0x189c077880a8097 0x28c378815b0fd2 0x469287ed0cbe 0x1f9c28282d509ca) (w 0x1b6c21340018fa6 0x1fb4321887b1846 0x1fc03c808701c2 0x233c3cb89a30dca))) (q (q (w 0x12c3f280010f82 0x1fcc3e983a50fce 0x1f4c05480630fde 0x269c20440018fce) (w 0x600380008097 0x2de2031c4a109d5 0x2ca41b4858b088e 0x85a03fc7bd111a)) (q (w 0x1b4445640a997ca 0x33656e88cf10ca 0x2e145eb89151761 0x56c012870105da) (w 0x260a067c00109fa 0x211c08b848b0922 0x29aa068c7e50fe6 0x15cc45b855b04c2)))) (q (q (q (w 0xddc01a845481a7 0x16fc35387931566 0x1f0414b80d30fea 0x15cc52140358fa6) (w 0x33a40ab800a81a7 0x1a8c3c982051816 0x34c3fa85bf0d4e 0xd45b584850852)) (q (w 0x1f0414b87f30002 0x1eec27280610fa6 0x1fa4000817301a2 0x47c5438458806b) (w 0xec41de80611542 0x1bc0008173006a 0xdac0fd40358002 0x1be2728a6300c3))) (q (q (w 0x2a8422c8a99150d 0x1f0401887931816 0x191c326877d00de 0x2b7423484910c96) (w 0x1c544c188cf07d6 0x1fcc3e985430002 0x1f9401a87ef0fd2 0x13f405f80cf0063)) (q (w 0xc602f80010062 0x2c5c1de8b591315 0x270c245848912a2 0x122c1cd83e8806b) (w 0x233c08b84b10da2 0x5cc5f188470576 0x1be3f280310002 0x12bc442881513d9))))) (q (q (q (q (w 0x138c23684910962 0x1df434b876481a3 0xd408b82f909c2 0x76400540d38fe6) (w 0x250c24486330276 0x169c20e879309e6 0x1fd42df87231aca 0xc5432680d101a6)) (q (w 0x2dd41f58add0e8e 0xa5c3f980010062 0x1eec27287d30f82 0x33c018c7e500de) (w 0x401884fd017e 0x82018c00700be 0x296c47c40219566 0x1be28187bd0786))) (q (q (w 0x5e0f18017179d 0x33e1e68adb1075 0x48c43a80171215 0x2345f18bbf024e) (w 0x14140b982d509ca 0x5e56e88b50fca 0x22dc3c984a50fe9 0x34e3e98a5b1566)) (q (w 0x19a435e845f0985 0x7a40c240d580c6 0x19e466b85f11776 0x16fc51889b301aa) (w 0x34c03740e9852e 0x3a43fa85030002 0xfac32380170f82 0x2dd4378873d0e8e)))) (q (q (q (w 0x1f4c3f987ed0fca 0x33c2069c5050062 0x22ec5a4869f00f2 0x117c06780ef8dd2) (w 0x34c3f787151636 0x19a400b87c101d2 0x140c000846d0a0a 0x1fa43f687f30fa6)) (q (w 0x1cf439086f10fca 0x1b443258b750e8e 0xc41f58647119e 0x3cc00540d3800e) (w 0x428181db001e 0x34e02f80d281d3 0x3c218897f1335 0x3ce08b805081e3))) (q (q (w 0x3d61ab8a1d0f75 0x16da07ec8b70785 0x15a42de854b09e6 0x2207fc20b1462) (w 0x1f943f4800101a6 0x1c272817317c6 0x2600080d301e2 0x3f6208840b01f9)) (q (w 0xee276803b1035 0xec07180e10c85 0x117c54480ee820f 0x3f43f787151636) (w 0x53408380d50fea 0x10c406684f30eca 0x1fb43e9846d017e 0x1c3c467864b0f82)))))))) (q (q (q (q (q (q (q (w 0x1bc43f286690e5e 0x4069800716ea 0x243f480310fe6 0x5c3f6400980be) (w 0x2f1a00bc0310fa6 0x5a069c4ab095a 0xc40744017800e 0x400b80f1002e)) (q (w 0x3a64148880802f 0x1fd46b287930d4a 0x4068829700de 0x1f043f987d30012) (w 0x2b743268b750e8e 0x1d92037c0170062 0x24bc4fe877d0362 0x2cbc45840f18232))) (q (q (w 0x40378c1301fb 0x1f02037c0310012 0x6b43c940e981d2 0x3184138410981e2) (w 0x1a2425385930792 0xbdc66b866d0dda 0xce421e841d08d6 0x29546b28723066a)) (q (w 0x1fd440386290ac2 0xa5c0748109114a 0x24271800108da 0x1f943f687f30fa6) (w 0x2dd43a387210f82 0x191c46786d10c96 0x2b7432683eb062a 0x1bc3f780170062)))) (q (q (q (w 0x1d9407984e0802f 0xa4a025c4af0096 0x20545af86810922 0x1fd42b087d30f26) (w 0x122c27c896481d3 0x206c01d81170e06 0x3a4258809b0077 0x1fbc00b804b0fea)) (q (w 0x1d1c326870f00de 0x1f945ba8add0e5e 0x428287d30fda 0x1c02f80090062) (w 0x262de80c68003 0x19242a4875718f9 0xf344d187970022 0x1eea00bc54913be))) (q (q (w 0x714072404b99e6 0x31e20e831e80df 0x1c8422f846510b1 0x19a422f885881e7) (w 0x317a084c7151636 0x15a42a5410d822e 0x1ca4667410f8416 0x47e4148c8a822b)) (q (w 0x2232092c5630b1d 0x29f2097c91d04c2 0x46403f879304f2 0xcc44e38117074a) (w 0x247442f8205025e 0x43e9850113ba 0x206c062869a80ff 0x2694023831d046a))))) (q (q (q (q (w 0xfac38381ef0a92 0x2abc1d240c5857a 0xe92097c0fb022e 0x252099c1170916) (w 0x1244099813586ae 0x8dc097823c8273 0x9e40df412f8fa6 0x6dc06e80da827b)) (q (w 0x11c18e82351036 0x7bc2a489a5018a 0x11e15e83eb0e0e 0x4ca062c8850c41) (w 0x1b9a06dc3a5095e 0x206c47380af0522 0x36c0638ad881bb 0x16aa06dc117074a))) (q (q (w 0xc7418c881b1556 0xc543f587d3134a 0x4fe3f6895307d6 0x4fc2af8c371759) (w 0x2eb209fc7f50662 0x15243dd839b0272 0x1cbc38787d31856 0x1e4a09cc7ed12a6)) (q (w 0x4bc1d281190976 0x290a097c7d3047a 0x4ac08c84a90876 0x50624887f50fa6) (w 0x5ec008829b18f9 0x50440d89c711ce 0x2a242b8871b0d6e 0x4e42af812f175a)))) (q (q (q (w 0x192c2c487d3027e 0x1c3c56e864d119e 0x1fb400089530e5e 0x1f92097c7f500fe) (w 0x16f4200897b1576 0x1fac4d283190a26 0x4e619887ed12a6 0x2b8a062c0c50fe9)) (q (w 0x11b400b85470802 0xcc409c855f018a 0x233c37285890fa6 0x44a9872f0e1e) (w 0x1fa43fa807f0fda 0x36c3e94017825e 0x1cbc38783eb062a 0x36c07a809481b7))) (q (q (w 0x1fb409787e9002e 0x43e9807f12a6 0xf3467040178fea 0x6c4c189710b1e) (w 0x1fbc28f86e10a16 0x2dd439087eb0fe6 0x1fe3f483eb0e0e 0x1f9c1d285a30ffd)) (q (w 0x15641cd83b7040a 0x233c37287d30aae 0x36c2af858e81b7 0x1fa408487e500fe) (w 0x1fcc3f7851f0a02 0x2dd439086f10fd6 0x3d62a18001002e 0x1fcc3f7851f0b1d)))))) (q (q (q (q (q (w 0x4be5ba87210fd6 0x290a09cc001002e 0x2b64257861b088e 0x1b0a09fc117074a) (w 0x107c02083cb1436 0x227c0b289df070a 0x1fd406286210922 0x157c27188cf0dca)) (q (w 0xcc443389c68283 0x206c0bd80110282 0x3d409c855f027e 0x1fd43e985010a86) (w 0x3d600088cf0c96 0x12ec3c480c70265 0x45c1d281190f26 0x1c3c1f583150fa6))) (q (q (w 0xf4464740c78e5e 0x5cc3f28be30cd2 0x19aa099cb750de2 0x18dc249808508ca) (w 0x1d5c4ef820f0426 0x1b945ba86f101f6 0x4cc1f18b27119e 0x1c843f681250fa6)) (q (w 0x142c00d836b16ea 0x1c1c3f5851f12a6 0x1f02042c06d07d6 0x1eec1ab845f01de) (w 0x2f8c38a8b1b0cd2 0x3be3e981730fca 0x144c13385bd16a1 0x81410783190f76)))) (q (q (q (w 0x4ce19887ed0fa6 0x3ee0368b2701f5 0x83c09981350f75 0x1f4c04280ef01f6) (w 0x2dd439081250de2 0x142c0e086e106d6 0x1c1c3f587ef0a3e 0x5ec036881b07d6)) (q (w 0x1fd44a987ed018e 0x12a042c8cf0c96 0x303c61589a504d2 0xd5c41480aa8097) (w 0x308c3dd8697087a 0x2f8c26e887b06da 0x5cc09286e50fca 0x142c00d8b750e42))) (q (q (w 0xfac38387eb0a3e 0x206c467864b02f6 0x1f9c4a987ed018e 0x6c49b83f28037) (w 0x1b440d80d906d6 0x233c32580c702f6 0x17c200dc7ed12a6 0xcc42de80dd03de)) (q (w 0x11b425780c50c36 0x1fa4025855f0036 0x31c0bd806d010a 0x1fb4370850b0382) (w 0x1c1c38780f512a6 0x147c390873d0c96 0x2dd446783eb0e5e 0x1f4c3fa80170fde))))) (q (q (q (q (w 0x5e00087eb0fe6 0xc6c24484910e91 0x16fc42b85a7083a 0x6e08b83eb062a) (w 0x183c248831b1425 0x12e08b85bf0c56 0x41c00681550f81 0x36c3f280d50c86)) (q (w 0x48c00d804b0abe 0x1fcc3e98501024e 0x2dd43a386f1002e 0x6e00083eb062a) (w 0x3642df8a3b10ad 0x14341b58a62810b 0x6dc66b81e50f82 0x11a435c8ccf0efa))) (q (q (w 0x1bac2f885ef08ca 0x21e4250849d0672 0x16fc3e9862b0c1e 0x1c1c5ba87470e7a) (w 0xa6c32140ab87d6 0x1f943ff80d500f2 0x157c2ac80db040a 0x5ec00880850156)) (q (w 0x31743f3801b1036 0x5c3f587d30a02 0x192c5ba86f10fe6 0x1f9200dc001119e) (w 0x1d941cd83b718c2 0xe9406884130916 0x2dd43a387f3022e 0x7fa042c8cf0da2)))) (q (q (q (w 0x21420087e513fa 0x233c325801b0fd2 0x338c42387e48037 0xd5c00681c50f76) (w 0x1af466b87c101ca 0x117c232856d1176 0x1c843e980ab18ae 0x2dd439e8d010a3e)) (q (w 0x43f587ef10de 0x2163f980170b7e 0xa5c14881eb0d35 0x15b420e82fb0e46) (w 0x34402584890ad6 0x16fc3e98117074a 0x2dd43a3873d0e42 0x12e3f483eb062a))) (q (q (w 0x4446198bcd09b9 0x1f9c41387931106 0x2dd43a387d302e6 0x1fa456e864d0dca) (w 0x31640d80d9119e 0x1f944fe87f10ec9 0x36c1fa8a3881b7 0x206c081877d018a)) (q (w 0xbcc04287e90096 0x6c3f7886f1a02 0x16fc30287eb0a02 0x2dd439e87f3002e) (w 0x6e00088cf0c96 0x49c18d867f0e91 0x12c37f881a8097 0x2ac0728567001a))))))) (q (q (q (q (q (q (w 0x12e20e87d30fd6 0xc6c3a4843d04ed 0x1392042c12b0232 0x10040bd817317c6) (w 0x300402580850fd2 0x1c1c39e81950fda 0x254c42b87eb07d6 0x1d1c2df801b0a26)) (q (w 0x1f4c3f9801716ea 0x12e00088cf0c96 0x201c6808561008d 0x254c3f6804b0fde) (w 0x1cbc39e870f0036 0x43f587d316ea 0x1fcc00b85bf0c0a 0x6e1e28b1a802f))) (q (q (w 0x2e3a023c4bb00a1 0x2512025c9751652 0x15cc48f86210b5a 0x13fc53b8910810b) (w 0xdcc53783688157 0x36e22d83f7018b 0x206a06eca6f10c1 0x3e400540ef8136)) (q (w 0x3d621b800f0862 0x3e658d84910ba5 0x39406a800d0c85 0x39624b802e801b) (w 0x19844658a3b08ed 0x36406d40fb892e 0x316062845a8207 0x317a088c357017d)))) (q (q (q (w 0xe4647412580da 0x268a01cc7e5108e 0x1f9c1d280390206 0xe600b87d30fe6) (w 0x15cc01c82470fd1 0x1f9a01cc0170fea 0x100403d412b98ba 0xe601c812b0fd2)) (q (w 0x13ec01786730925 0x4244b8807f08ca 0x1f9c3f587f3002e 0x1bc43f78543074a) (w 0x401c8b750e42 0x117c4aa402f8fd2 0x1abc4ce8b1b08ca 0x1fa44dd802f092e))) (q (q (w 0x1fbc2a183a50fe6 0x1bc43e987e70f2e 0xe446786e516ea 0x13745378408805f) (w 0x1f9c4d180d902e6 0x120400b802f0fa6 0x5c4d180d9005e 0xee2017c7e70fa6)) (q (w 0x2eb403c86690162 0x1e5c00887e510f6 0x2dd437887e71346 0x33c201cc8cf0dca) (w 0x22ec3e0841d18ea 0x119422f806f1736 0x5c4dd803912e2 0x1fb427f83a50fe6))))) (q (q (q (q (w 0x1b943e987e71346 0xe6000802f119e 0x308c03c80b10121 0x1fb41d287e510f6) (w 0x1f9c4d187970022 0x1be46786e50fa6 0x147c50187270fe9 0x1fa403784010fde)) (q (w 0x5c01787ed0072 0xbe00087eb0fe6 0x12ec04282cb0279 0xe6034804b0f12) (w 0x35400681070f81 0x1e4c01c800d8fea 0x45c08c81270246 0x3bc5ba86f10fa6))) (q (q (w 0xbc00b80010fe6 0x3e201cc7e50fd2 0x260a025c7e5154e 0x1a65ba871501e6) (w 0x1fbc00b804b005d 0x2a01cc7e90072 0x3c1688b0f0186 0x2172025c45d18be)) (q (w 0x12c48888610836 0x12e22e8173076e 0xe601780170072 0x1f4c08c809f0f25) (w 0xbc00b807b81de 0x11c00640398072 0x46409381230f26 0x2dd437887d3022e)))) (q (q (q (w 0x211c08887ba801b 0x5c01787f3001a 0x36000803909fe 0x1f94023c0f5017d) (w 0x13fc00b802f001a 0x1e4a006c0390002 0x45c08c84890962 0x1f4c21880bf011a)) (q (w 0x343f480470fca 0x5c017803909fe 0x2ed4309400d8002 0xd7c42c401788f2) (w 0x36003800c805f 0xe62fc85db1849 0x2c42023c52d11a5 0x1bc436486fd10ca))) (q (q (w 0x2b1c560848880ff 0x2361798d42810b 0x13a048ca230915 0x8fc446404f86c6) (w 0x27e4a2891d1af2 0x30e21885cf07bd 0x3640e0841d11f5 0xddc532851908aa)) (q (w 0x58c48940ef8a66 0x10a4228857b0bfa 0x28dc2ed81591386 0x2984079c8b706d2) (w 0x107430c40f5933e 0x13cc2d385ab0b7a 0x25dc578861a8213 0x169c2d585bd083a)))))) (q (q (q (q (q (w 0x26f422586748223 0x466214861908b2 0x46608c8c3b12b9 0xd7442e86251705) (w 0x13c21884ef07ae 0x136c026800a824f 0x2f1c4a58117017a 0x36428885290ba2)) (q (w 0x13f42188973105a 0x1cec029404d9726 0x10a45d440538862 0x1ab205ec45908b6) (w 0x10d415841338c82 0x240209ac9f5118e 0x42c05882c10a46 0x1c1c19185ab0b4e))) (q (q (w 0x2b7432683eb062a 0x10fc212410b81b2 0x42a09cc5ab0b4e 0x1cd427a82350426) (w 0x206c07189e9052e 0xcf419681388217 0xc16086ab0dae 0x8d410985a719e2)) (q (w 0x27a414b873509ea 0x38446783eb062a 0x2382001c81b01c6 0x38c0e784ed002a) (w 0x2eb200ac3eb0e0e 0x8d4054402f805e 0x27a439a80e1007e 0x3040bd403f8022)))) (q (q (q (w 0x206c32580af0572 0x2a64678bdd143a 0xdc2060c38906e1 0x4f607180e11492) (w 0x1f414c828f1205 0xfac32384ed05be 0x72c03e82a0827f 0x1904570403d807a)) (q (w 0x1a0c45980430466 0x10e07080e302ee 0xbe5ba8721005d 0x1e40bd804518b1) (w 0x31641c683aa808b 0x2dd437881770036 0x233c32586d1008a 0xdcc02489348037))) (q (q (w 0xf40be407986d2 0xf6432869902f2 0x245c047828519bd 0x50612f8904811f) (w 0x17dc2a685bd0c45 0x1c3c248846f08e2 0x147428b41458e5e 0x2fb423983268297)) (q (w 0x55656e864d0522 0xdfa019c2050065 0x335c23541578626 0xce420e84f70e06) (w 0x16fc3d987230b4e 0x2b7434c82970a0a 0x8520acc3eb062a 0x10cc461415f8866))))) (q (q (q (q (w 0x16f420e83de82c3 0xa5c47185a70b56 0xfac18a87a30f5a 0x5060a08c2a82c7) (w 0xcdc08e801f1215 0x24b460380650666 0x7e56e88b5052e 0x25c422f802f1175)) (q (w 0x1244275402f8196 0x47621888ab0786 0x10c427988371209 0xfac3838167817e) (w 0x1ae0358bac82d3 0x19241cd8aef1241 0x83c05f843109e6 0x269413488f482d7))) (q (q (w 0x5b61078ad51ad2 0x16fc5dd83250be1 0x9441ae416f852e 0x5d613187ba82e3) (w 0x1eea0bbc2650f75 0x94447b417984c2 0x5fe12882e682fb 0x15f20c0c2511579)) (q (w 0x9445ca418584a2 0x6261288c94830f 0x24920c5c25118cd 0x9444ee418d84a2) (w 0x64e1288650831f 0x7c204fc251013d 0x30bc3dd419984a2 0x67e0ec87ba8337)))) (q (q (q (w 0x2cea0d0cbf10f75 0xc3c3dd41a584a2 0x64c11d885a8357 0xce40a180fe835b) (w 0x50e3a98c2281ff 0x1a203ac0750c29 0x343d24069800e 0x1fa403487ee836b)) (q (w 0x1fcc30285430fd6 0x1a40c7896a80d3 0x6d2034c1b50a02 0x1c1c686418f92d6) (w 0xbe28f83eb005e 0x72c00386050a86 0x1fcc3f487ef12d6 0x73e0da80690fd6))) (q (q (w 0x24141b580b91221 0x27c27983eb0e0e 0x2e461241d18fd6 0x2fdc13488b31a66) (w 0x2414285836b0a3a 0x1fac0e583eb0e0e 0x79c61284168173 0x74405c41d58ae6)) (q (w 0x63c04f84f300d2 0x23c0954069839e 0x246c286876506d6 0x23a442a896b0396) (w 0x1fbc3fa89910a3e 0x1a40da87eb0fd2 0x3e466c816e811f 0x1a6418a8ccf0b1e))))))))) (q (q (q (q (q (q (q (q (w 0x260c47486f10e7a 0x2dd456e83eb0196 0x147c62e89910fce 0x1fa43f787f50fca) (w 0x23c03487d30fd6 0xb72047c7f3000e 0x2dd439e816f0206 0xfac18a8add0d32)) (q (w 0x2e60e587d30fea 0x140462e81930fcd 0x362407580da8207 0x25ac08182d50172) (w 0x1fa43f5808f036a 0x3352047c0690fea 0x4428686830a4e 0x2bc146864306de))) (q (q (w 0x2b7434c82d905ba 0x8340e583eb0e0e 0x20414a86428023 0x81c19c86830642) (w 0x63c106801119ae 0x2b74378864d01aa 0x1fd404787e516ea 0x1a43e987eb0fd2)) (q (w 0x1032008c7f3000e 0x6cc16c40698346 0x2dd439e8d011776 0x142c2798add0d32) (w 0xfac383851f0396 0x1a5c37187e48103 0x147c0408d890d16 0xb543f587ef0396)))) (q (q (q (w 0x27c2808246811f 0x443e9808f0ae6 0x5a05cc18f036a 0x1f9c241849b00ce) (w 0x233c3728b750e8e 0x29b46c440178f26 0x72c470836b0102 0xb543e987eb00cf)) (q (w 0x63c1f58707036a 0x20544b980168103 0x5bc16e80d900d2 0x2b7434c8b750e7a) (w 0x1fac3e983eb062a 0x205400b40db8fea 0x36c6c486a50292 0x1f4c3f587f50396))) (q (q (w 0x1fbc0da801105aa 0x4605c818f0102 0x1fca040c08f0fa5 0x2c1c03c40118022) (w 0xb6a047c501075e 0x12c3f3883d01b2 0x2b7443287d3011e 0xfc0bd408f8022)) (q (w 0x322c08386c70036 0x1f940358715008a 0x1fa43e98543011e 0x2b7434c88650fde) (w 0x6e00888cf0da2 0xebc5a2863d037d 0x140445e403f8342 0x311a01fc011007e))))) (q (q (q (q (w 0x23e30085fd155a 0xbcc01f806b052e 0x1fa43d287d30036 0x1c008872f1212) (w 0x222c0bb855c8037 0x2c1c1b48b19076e 0xfe0088501075e 0x1ae04c80c30721)) (q (w 0x2c2200dc96b0035 0x30e1d780b99632 0x36e00885010326 0x72c285851d11a5) (w 0xfac38381038fd6 0xb5406d89c109e6 0x23a0a4c0110036 0xa5c0e582d905e6))) (q (q (w 0x2b7434c87d30fd6 0x1ac0b7c3eb062a 0x6e008801b0292 0xbcc08f8d310ccd) (w 0x6844b5808f0f4a 0x1d8a08fc2970a02 0x1f543d188ad0812 0x259c5de85f88293)) (q (w 0x116420e85f70b7a 0x23c1798c8b01b2 0x25ac5838149052e 0x2b7434c88650036) (w 0xfac18a88cf0da2 0xfe003803f0022 0xe6c1678463037d 0x8e40b28479083a)))) (q (q (q (w 0x233c37287e70fa6 0x88c24884c5095e 0xfc4b588bd0132 0x5ba00dc01b0022) (w 0xfe008801b01b6 0xfc4e084f30205 0xb5400d83eb0e0e 0x325c2fb401b8022)) (q (w 0x11641b5841d0a1a 0x1a6416f80d908b6 0xfe1f5870715ba 0x16f422d837312cd) (w 0x36422c841d0bee 0x4456e86991916 0x141c11740db852e 0x116420e85f70b56))) (q (q (w 0xa5c5dd8c8b01b2 0x2b7434c8b750e42 0x1fbc3f583eb062a 0x1f9a081c01b0fea) (w 0x268c40d806d021a 0xb5c01f410d89da 0x1fac0088297021a 0x13620a4c2f30f4a)) (q (w 0x11462e849d020e 0x5963f280631636 0x1fd43d281030292 0x150c3f587e90fde) (w 0x21945ba86f10036 0x1f4c46786d115ba 0xbcc01f410392d6 0x5be0e58bbb007f)))))) (q (q (q (q (q (w 0x2b7434c82970fd6 0x4408181778fa6 0x52406d4103800e 0x22b43b240db8fa6) (w 0x73e3f28149835e 0x1e946b2879301b6 0x192c3e982970206 0x1fd43f787390da2)) (q (w 0x36e56e864d0036 0x2f320e8c96b000e 0x1b643c981d98346 0x23c0c987f50fce) (w 0x1fac0e58bbb05e6 0x6c3e9829701b6 0x193434c81030a02 0x7441f5831515ba))) (q (q (w 0x392047c0070022 0x12c06dc7e7074a 0x1b440b287a50fd2 0x2b7446786f110ca) (w 0x1fbc3fa87a516ea 0x6c2a187eb0fd2 0x1ea025c7d3011e 0x1ee3d2804b011e)) (q (w 0x1df43c988830125 0x1fd43f3884d0b9a 0x12c047801b09c6 0x12e3d2807b0fa6) (w 0x3304482407b92d6 0x64c27987eb08ba 0x1ec1f58707011e 0x1fbc07c87e480f7)))) (q (q (q (w 0x2dd437887e9011e 0x4ac3fa407b80f6 0x6c3f4807b0127 0xb540b387ea80f7) (w 0x12c4b583eb0e0e 0x5c3fa40f9811e 0x1e4a00bc1d9102a 0x1f9c2e683911ad6)) (q (w 0x1f4c07c80170fea 0x6c047804b00f6 0x8406d4017800e 0x2b243fa86a70f26) (w 0x43406c8b5b03ea 0xa5c00880170f4a 0x5bc4b5401b8fa6 0x1fac3f482970036))) (q (q (w 0x4456e86990fa6 0xfdc59e80788037 0x1c00880170036 0xda200dc0170802) (w 0x2ca2010cac90df2 0x15cc48e8a3702f2 0x6c00880211502 0x12e00b85011502)) (q (w 0x15d403cc0930fd1 0x6c00b85010096 0x30943b2404b800e 0x1f943d288f3019a) (w 0x5c025896b0036 0x5dc008404b800e 0x5a2047c04b00f7 0x143b2409385aa))))) (q (q (q (q (w 0x1fd4049812a819b 0x6c3f587e900d6 0x1c0258011011e 0x1be44b584dc8097) (w 0x47c56488b10826 0x1a643e9804b002e 0x6c1f5831515ba 0x12a008c07b0022)) (q (w 0x1c00880170e2e 0x5e4b587a48023 0x1e9200dc05f0021 0x12e4b580110062) (w 0x1df201ac1830069 0x17c2348d3302a6 0x1ae3f4800515fe 0x1b469983810055))) (q (q (w 0x6b454980ed0016 0xfac18a8313116e 0x3640e0886903ba 0x1a6414b86bf1776) (w 0x1e4c25287f515ba 0x2dd4378806b04ea 0x156a015c0110fd2 0x15e44ba83b10066)) (q (w 0xac6c480eb017a 0x1e4c25287f504ea 0x1fa45ba86f100d6 0x12c3d282d50fe6) (w 0xae3e980110062 0x1f9c019ca9302ad 0xe7412d87f502b2 0x1e943e987f30a86)))) (q (q (q (w 0x1ee01580110062 0x2c5c1b382e50831 0x29640688034811f 0xd602f87f3011e) (w 0x18b42488a150fcd 0x1fd404b81470e46 0xac14b87a5006a 0xc545ba87470fe6)) (q (w 0xc43e987ef07d6 0x1c03d87930022 0xcc424180948057 0x247c60f8a4d116e) (w 0x169c20e85bd1142 0x1f4c04f84f30b56 0x171a01ac3eb062a 0x16fc39186a9083a))) (q (q (w 0xa5c16a80350fea 0xc543e98b750e7a 0x1fcc015804b07d6 0x1fa400880310f4a) (w 0x1f9c068803280f7 0xb5401a87f502b2 0x1d1c14b80110a86 0xac02587d316ea)) (q (w 0x4401887a50fe6 0x86c0d2402b80f6 0xce27e802502b6 0x4401887a50096) (w 0x42015c02b05aa 0x1df2018c02b01ea 0xe940eb80df1a62 0x1f4c14b802b0062))))))) (q (q (q (q (q (q (w 0xd602f87e48063 0x6fc01882f31689 0x44015819b0342 0xac32e81088063) (w 0x12e3e982970022 0xb540b887a50062 0xac07780f28063 0xe0402e407b8022)) (q (w 0x8c567800b037e 0xec40d5892702a2 0x5c403d8579096e 0x13cc16a802b0022) (w 0x17622286188047 0x29641b485db131e 0x24e60e8368811f 0xac07a84f300f5))) (q (q (w 0x31a40df407b8022 0x2c6c24889d10ea2 0x1fbc5ba86f1006a 0x24a04ac02b0022) (w 0x12c04a409394b2 0x5f46a1404b8fd2 0x14b40908bf70072 0xac018896b0096)) (q (w 0x17e2018c0070022 0x6fc2ee8c6913f2 0x27e40c0403993a2 0xe40dc81a10ea2) (w 0x176c4c583688073 0x14d4300897d03e6 0x8c09b834c8097 0x6fc025893d1896)))) (q (q (q (w 0x12bc63482d50072 0x8e01580110062 0x8c56783b100f5 0x2b2011c031095e) (w 0x6fc634889f1a62 0xac01180928097 0x96c26e407b8022 0xd3444e802300be)) (q (w 0xd8c0dd84c11896 0xac018804b00f6 0x12e00382d50022 0xac018808f0071) (w 0x12c01182d50022 0x13041e78ace8047 0x8e018804b0046 0x4c43f488330fc9))) (q (q (w 0x233c368836b0046 0x155c0ba839b0a36 0x8c63685870316 0x245400540318022) (w 0xa4563808502c2 0xc42968bc90a2a 0xa600880230056 0x24540c2819f0015)) (q (w 0xec40488a2316d6 0x8c00880291502 0x45c20e848e8053 0xc5414b87350b56) (w 0x2a342ff403187d6 0x16ac17985bd083a 0x13cc14b8c8b0b4e 0xfac18a8add0d32))))) (q (q (q (q (w 0x8142aa80308073 0x464014404b89e6 0x1ee008802b0046 0xa42ad804b0fa5) (w 0x16aa025c07b0762 0x10741f583150eb2 0xa4279804b15e2 0x8c03c402980f6)) (q (w 0x107437f80388097 0xc5414b84f30b56 0xa4025403987d6 0x36c3fa4029800e) (w 0x350c59b803680f7 0x1af41c387e2806f 0x11408340858d8e 0x233c3688add10ca))) (q (q (w 0x23c0ab87a4811f 0x12442508c0b010a 0x2eb43c984410da2 0x1f943888715119e) (w 0x150c3f487f50fde 0x8c00887d308da 0xb2025c04b0036 0x12c296857704fa)) (q (w 0x8c008802b0036 0x1e4a014c0070052 0x19343688d650292 0xa5c56e88cf10ca) (w 0x1f4c3fa87e50f4a 0xb600d80290046 0xe455b8cd10015 0x205419082050626)))) (q (q (q (w 0x8c0148011181a 0x2b7432687d3052e 0x28342ca40398056 0x68c67583991a66) (w 0xe43f386d90f26 0x22d432686d112d6 0x2dd456e88cf0e42 0x1fd43f787e5052e)) (q (w 0xa401180110fa6 0x1722016c02d0036 0x1cb201cc0730dfe 0x20540fb84f31a22) (w 0x16140d184670bbe 0x1d9414b80390f4a 0xb543e987f50fca 0x2b044eb85bd0036))) (q (q (w 0x350c17984f112ba 0x14b40118ac50826 0xa4016802b0022 0x2fc3f3401b800e) (w 0x1fa43fa8cf50047 0x2edc3d280870fa6 0x6c27e82d50056 0xcc4b580298022)) (q (w 0xb54008801b0052 0xa402980a28053 0x1c00d80110056 0x6e1b280a08023) (w 0xa60da801102c5 0xae5ad837d0091 0x6e00d893f08a9 0x6c1b183ad1241)))))) (q (q (q (q (q (w 0xe6c09d848e8037 0x254c35389950f26 0x1fa43fa80170fda 0x2a1c00d800b0fde) (w 0x1c3c01587d3052e 0x3c0da80110e5e 0x254c06380028037 0x443f587e90fda)) (q (w 0x1f4c01480038c0a 0x23c08a8b1a8053 0x1f943d287ed0ac2 0x1fac3f487f50fde) (w 0xa45ba87210de2 0x6e008801b0fa6 0x1fbc1d2810b0fd9 0x1f4c00d80110fd6))) (q (q (w 0x6e4b580070f4a 0xc5425789530221 0xa5c00d801107d6 0x20a414440298fa6) (w 0x107462484b1090e 0x35942d5839b0f26 0x5c3f68953132a 0x2b7432687f50fde)) (q (w 0x1cbc38783eb062a 0x1f4c14b801b0022 0x1484393401b8052 0x170c1cf81070d7a) (w 0x254c6008995029a 0x1fbc3f287a50fda 0x1c3c16a87eb0fea 0xa43e980110e5e)))) (q (q (q (w 0x259a00dc96b0036 0x342d385bd1632 0xfac18a87a512a6 0xa5c00d896b0022) (w 0xdb442940298fa6 0x1fcc4e681c70b82 0x158c20e843f07be 0x2aec2d585bd0aca)) (q (w 0x1f943f689531802 0x1c1c16a87eb0fde 0x441f58315052e 0x1c01487d30036) (w 0x2b542c68c2a8037 0x1fbc3f689531806 0x22d43e982d50fd6 0x1c3c1f5870715ba))) (q (q (w 0x6e00d80110e5e 0x600d8001002d 0x151c2a280310fcd 0x2f7c41986cd0736) (w 0x2dd4390838b070e 0xa63f788cf0da2 0xa435e808f002d 0x189c58d8441019e)) (q (w 0x1bc43f4805f0fca 0x233c3688b750e42 0x3c43c9402b8fde 0x227c27880170292) (w 0x1b4456e886514c2 0xac02f87e5119e 0x1f4c00d85030002 0x600380110fda))))) (q (q (q (q (w 0x114083838b199d 0x1f945ef86271636 0x1c8437887e900be 0x1b4456e886516ea) (w 0x73a015c7ef119e 0x35943c9802b00be 0x1fbc3f687a50ac2 0x2194000801b0fea)) (q (w 0x233c3688add0c9a 0x25ac00887d3052e 0xb540b88001800e 0x22dc4518a348057) (w 0x1ba42b18b72805b 0xa4220814502ba 0x17c3f286271636 0x2dd4378801b0fd2))) (q (q (w 0x1fbc302872f0e1e 0x24b41988c07041e 0x1f4c14b80110fda 0x96c3c940298002) (w 0x2c0c68387e5003e 0x2b7434c85030fe6 0x120a018c2970fda 0x45c1ba81d9005a)) (q (w 0x12bc004897a805b 0x1d461087648013 0x1f9400487e70906 0xcc40148031005a) (w 0x1fb41078c07125a 0x233c368801b0a06 0xa5c01580110002 0x1449d40098fa6)))) (q (q (q (w 0x2a3c0158b750e42 0x1fd414b8add0c9a 0x443e987ed0012 0x33ac49d401b8002) (w 0x1fd4547801b0346 0x19345ba87210fda 0xac008800115ba 0x1c00487d3052e)) (q (w 0x4d416285828003 0x400882d5118e 0x2420384fe8013 0x1d3422185ca8037) (w 0x19c3f940298e7e 0xfac38382d50fd6 0x340c787a50fa6 0x3c47e402b8fde))) (q (q (w 0x1ac13a811d12e6 0x22440da802b0002 0x1fa4008818f119e 0x9bc26f402b8fe6) (w 0xae003802a805b 0x402d805f0209 0x44004c00909fe 0x36a019c02b0063)) (q (w 0x416a8039817e 0xcc27f87e90fea 0x2fa022c0170022 0x50a024c2d5009a) (w 0x1243f383a5092e 0x25ac3d2805f0fca 0x1fb40158001008a 0x1fa401987f50022)))))))) (q (q (q (q (w 0x1cdc0144045800e 0x9ac0db866f0d72 0x3dc3948bcb04da 0x2b744cb87210c9a) (w 0x17ac00087eb16ea 0x1fd42b087e90056 0x11410787ef0066 0xa600887ed0fa6)) (q (w 0x2f8c02482410fcd 0x114014817300be 0xcc01587f50fd2 0x9a015c0010fa6) (w 0x17c3f28845019a 0x1f4c014802b0f4a 0x1fd400887ed0fde 0x9e00380450066))) (q (q (w 0x4008801b031d 0xcec3f3401b804e 0x1f4c000879301d2 0x1d1c3fa87ed0fde) (w 0x1b9456e864d16ea 0x1372014c011119e 0x6bc4418c49189a 0x6c271896b0052)) (q (w 0x2134011402b804e 0x1f4c00082d50f4a 0x25ac3be801109fe 0x10bc41c40338056) (w 0x12c401d84890fca 0x213440d87e7022e 0x1fbc3e980291052 0x9c00087f50fda)))) (q (q (q (w 0x1df4008872f0e1e 0xcc282802b002e 0xc40da401b8036 0x1e9431487f48053) (w 0x1f4c01487ef0fda 0x44a014c0110036 0x20402f87e5005a 0x1f4c3f787ed0fe6)) (q (w 0x44d380290036 0x2b7445a80270022 0x1f9449480228057 0x331c279893b0806) (w 0x1c8401380010fea 0x1fb43f7872f0e1e 0xb54008802b16ea 0x44004801b0fa6))) (w 0x13 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,131953878523959),(1,5132019149848652497346158341128223),(2,123155973906577),(3,33),(4,1139542659602767904),(6,16644522015),(7,14698537099),(8,15772106807),(9,517972787932028935),(10,36574175471404191230189575),(11,376862),(13,1080966168841666592),(14,14161666199),(15,284758550716163460821070184477),(16,623997044324469261067932500083),(18,129208119517298),(19,131956429242423),(20,1080966175753953312),(23,2515318406800869495211766445293600),(26,1892430),(27,1121528813869957273),(28,559605119522781819973398691871),(30,8782565639842110285384908540207126),(31,75259875486049720714280998),(33,262474420308425731350280232983),(35,1139547611097522290),(39,127008291496050),(40,120960977158258),(42,409845160357314579),(43,139103321694361),(44,58830448975883),(46,9187577554025263636693),(47,1892559),(48,109406708949023),(49,1585335794821341216),(50,34760565182894980355907613),(52,132506251944093),(55,70730204155715729555193887),(60,138553499271200),(61,9298140900129471987743),(63,1589814101318819854),(68,132503030603822),(69,1017933924523991154),(70,136905372786745),(76,139104932823154),(77,14697775127),(78,1139539913039536242),(81,1058472921126355058),(82,58488486226286213858576681870402248727),(83,132506251894812),(84,282282669899700414925699801114),(85,9335137997465526591602),(92,626472924366146532920622940275),(93,5132063720829662211335346545934451),(95,1017933924792713330),(96,1468231208118312966),(97,5132066196407656919180122051436659),(98,113813144911986),(100,1695846),(101,66526963638304),(105,1040455223813562482),(106,123323420671536547729367072),(107,8485984209099603533871),(110,113809520992370),(114,4612122917621169643546),(115,1013397887357427826),(125,10589106706979375243290),(126,72846414721438230353870962),(127,940943842255763620476385353773),(128,5755866086190589894703),(130,1139547609553813618),(135,13356005718149585920045),(144,139104395567159),(146,1058466322848104463),(147,41377110001515992673049020350783012978),(149,119855156830240),(150,32342123337914710390685710),(151,136355549855852),(152,9298240006267967594703),(153,174273801043974),(154,76473745587089785239273586),(156,111838108831314865574789138),(158,23576710133417695275835402),(159,19109822793423367188100046196108943382),(160,4036922185888840249218562394648995687376961574),(165,127008760971369),(170,284758551158957378383563317290),(173,129208119640178),(175,14698094739),(181,626463855430034833277750566959),(182,7261850426733050246319304941690927),(184,102266796490799),(189,1288047087694594062),(191,9187564045425672339503),(195,8523413684433464639535),(196,75264524642109965081051183),(198,927828387811295254),(199,16644522030),(200,53332421107741),(201,8670987648569691291695),(202,113652235457531251960594505),(203,8634112174819372351602),(204,623997044324487282064853745711),(205,1121523315976249390),(206,9150643533480057020530),(217,124252666609715),(218,16644522142),(219,222104838832168),(226,13893034119),(227,13208413748962376736809),(233,10604445729),(234,76473450479737895736950898),(236,123708950962333),(247,1612345298024603689),(250,1139547611097325726),(252,1139543212648104124),(253,43435407302687),(273,139104932405362),(280,139104932995279),(294,1139547609687761010),(299,10268860530),(320,1139547611097522345),(334,17531416866987303042629638),(339,1121520564580032626),(341,1139547610359275727),(342,139102516559986),(343,124257364500594),(351,139100906021032),(356,9298167906338032844830),(365,9335174029561079971954),(369,128655343083563),(373,1139543212379873394),(384,4427475311459307946008),(386,139104932520117),(387,1121528264047370354),(388,307043890308155370335036063782),(392,4169428061659701960721),(394,3449203),(454,436892599731879950),(456,121510666289266),(457,37782879903088132489469969),(460,131951059410991),(466,119859249930267),(501,420),(502,12322780866295170981919),(536,14698569842),(565,11437927144847548284983),(570,1396198901371297830),(576,123708950888562),(577,119857236893723),(617,8486430115495793778730),(622,8043708259925788590112),(626,1499182),(629,193520556802080),(630,17594266599438),(631,9187518995683692052594),(638,129208120270962),(640,15436898419),(641,15705333875),(649,1053968764427460658),(668,139104932995150),(670,1080992019109970070),(695,139104395993248),(698,9335137998015014060238),(705,9335174029561348718773),(726,134705409843314),(733,124258908258418),(743,139104933027954),(746,139104664330354),(753,9335169523759611019379),(762,66527433523256),(765,1121530463137374361),(771,563014282167197728),(774,1711436585663037532),(775,1711436585663037500),(778,1504261105521385486),(791,1053963273782313099),(794,886401642377635721902182293551),(800,222652312666118),(801,224851335921670),(802,224853617901608),(803,3449143),(804,58830449360938),(805,3514655),(806,3547451),(820,12987052816778052313120),(824,3099404326940413845510),(831,28110587807869520008265734),(832,563013732679901244),(833,463901001343385614),(835,6368825186185023938097789209231366),(843,139103321661585),(844,3547447),(846,120408805294214),(850,132506251927705),(858,3318099),(866,1085491215857999887),(871,3481935),(872,3514703),(874,4206235996809310306322),(882,3514715),(893,1058466323049701515),(895,1720343),(896,124259512238194),(899,3449191),(902,1010267275345448851108805279782),(903,3416427),(905,3481963),(910,896306371617738378730550288463),(919,416),(921,1062978720179241074),(929,124259646742642),(932,563016481593065532),(933,26391433527334),(938,424),(939,409868250168680467),(947,927828394320977935),(956,9298167939323515895838),(970,76473745654669071705620632),(971,409860003831472142),(1019,9298140911124588765262),(1034,138550948626493),(1037,17594266632214),(1044,83566574952471),(1052,15101231311),(1059,355810211233259546),(1062,3357573164031870754841),(1064,517972787932479526),(1066,3481959),(1067,63779392733266),(1072,14228775057),(1074,3547423),(1077,11142297321521979711530),(1079,544999334170386520),(1082,11142315338119512449038),(1099,4612203994514123972650),(1104,1720521),(1107,3481903),(1111,1292563332980850710),(1112,16175079636),(1113,463901001410535438),(1114,3547439),(1116,3416445),(1117,213310893555784),(1123,1139547610090455154),(1125,3416411),(1127,428),(1128,1139547611097473208),(1129,139104932921458),(1135,1053968764359983142),(1136,13208413754460270542886),(1137,8633787858466026315806),(1152,1918659564040838266886),(1153,32340684347767820887670790),(1154,13208332681418425950255),(1155,9298275992726473170974),(1156,3416435),(1160,16174973135),(1162,129207784136843),(1166,1139543212648317098),(1167,1139544862318485724),(1174,481918149437308975),(1181,13577884581334025592879),(1189,120410617782426),(1191,945869731268804746),(1193,128658296430691),(1195,1121528813869736050),(1200,85222218612870),(1203,1121530463741853896),(1205,1302574),(1208,66526963761184),(1209,14698070130),(1218,481935743771099215),(1222,1099007517198532722),(1234,517973337956999210),(1267,891425031574052344718489616454),(1272,1121528813869990002),(1274,1139547610090717298),(1275,14094057610),(1279,708167595791243854139286085654),(1287,1085496717980688557),(1294,481918149437284378),(1295,10551893420373096783894),(1298,1040455772629549103),(1299,9298240006267967471818),(1300,1622039),(1304,14020088509751536082989),(1309,1228883),(1311,12765709898993713274909),(1327,136901345615986),(1336,15503401095),(1339,139103389261938),(1343,1139547607003398258),(1349,198465338834984),(1351,94909975052706117683920943),(1357,9335174030110500823154),(1360,10268893322),(1377,626472622134709627167352127603),(1381,9150593953743793029150),(1385,8634112154473641828406),(1387,1531950),(1390,432),(1395,76171514195260713998024819),(1404,287),(1418,13651153627726985224245),(1420,119860660609139),(1424,136904366006386),(1434,76473745587108477205397618),(1438,136903493369970),(1442,139104932528309),(1443,15436759246),(1453,13892763783),(1466,413),(1473,1008919579853389968),(1478,124259512262770),(1481,14697947250),(1486,134155586986098),(1494,6510313504),(1495,1139547610761625714),(1501,11437499272096421175334),(1505,9335174026808475754610),(1508,1121528813870399654),(1509,11585118260682304167978),(1513,1135041810433212531),(1515,1058473471284396146),(1518,481917599077490714),(1521,113260301246479),(1523,1121528813870391410),(1537,108207494967663784778072111),(1543,13577348635934797389872),(1544,120960977584242),(1545,16175079625),(1546,1121528814205984944),(1553,12765628834750780792858),(1554,16174973073),(1557,13355929156955920621615),(1560,138546586230899),(1577,7600878300365559554063),(1583,1058466322848104590),(1586,9298276032309361516649),(1589,16174931984),(1590,9298240006267967209642),(1596,9150404784419448447030),(1605,11437499272096421175318),(1625,86441553675605619815735313),(1635,109412398870107956040917039),(1637,10551947463568558104593),(1638,9298240006267967193133),(1639,1837537373954220104),(1641,581655),(1643,1842038771873669164),(1650,1121530463808970936),(1653,123705796829329),(1656,1751930493697449994),(1658,37782510941167465194053654),(1664,13872496542763753201720),(1666,891425031574052344718489354278),(1667,11437526291494759424041),(1675,1823983689688825871),(1684,1135026959375073312),(1689,113259361722383),(1716,108203104088588605979025455),(1730,1058470170803527819),(1732,136351656902713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x205454781b30d01 0x13cc49d81a919d6 0x1fbc3f687f5198e 0x401480270fa6) (w 0x2b743268b750e42 0x4400d872f0e1e 0x15ba000c0070012 0x5b40644009834e)) (q (w 0xfac3838add116a 0x1fb40c787d30002 0x3ac05d401b8022 0x8c0b687ea8047) (w 0x6c3f2801f0f26 0x1c1c45a800d0f4a 0x1a64683850307d6 0x24b419887f315ba))) (q (q (w 0x63c3e98001052e 0x1faa00dc0110fda 0x7040e585f50296 0x36243be8bbb08d2) (w 0x1f4c16a85030036 0x63c56e86990fe6 0x2ac3f2401b8022 0x7e3f387ed01ae)) (q (w 0x17c3f28d330c29 0x5ac00287e7003e 0x343d287d305aa 0x443f688cf0da2) (w 0x1fa400d8001031e 0x17c08087e4800b 0xb540b587e7003e 0x1fb40c787d30002)))) (q (q (q (w 0x143f4801b0022 0x1a40328792800b 0x6e56e86991776 0x362400d816b003d) (w 0x63c00282d50012 0x443f6800d0f4a 0x200fc0010fa6 0x362400d801f05d6)) (q (w 0x1e940c780050012 0x4416a87d30fda 0x65a002c001001a 0xb0c5a2400985aa) (w 0x14aa00fc8c7026a 0xa040c440239516 0x9c2818046804f 0x1f4c0018016804f))) (q (q (w 0x4416a84ff003e 0xbcc6724003800a 0x6fc0e085dd1776 0x484281819b0a2e) (w 0x4400180470a5a 0x43e98add0d32 0x72c0a04003800a 0x1fb43f58953041e)) (q (w 0xfac397870f0e0e 0x1f4c3028011002f 0xb5427f801f0006 0xc01380050022) (w 0x14000801105aa 0x254c51d85aa8007 0xa5c1f583150022 0x2b7434c8c8b01b2))))) (q (q (q (q (w 0x2344000401f8fa6 0x1400f82f30006 0x7c54d8b34803f 0x400882d509fe) (w 0x1e52001c003000a 0xb54001852d006e 0x1c00280010242 0x1fcc61885128007)) (q (w 0x4400187d3052e 0x206c0918424800b 0x6dc06f884d0d6a 0x107423581ef0602) (w 0x170c2e2810f0b56 0x1fac4a987f50f4a 0x2b7434c87ed0a26 0x17ac397870f0e0e))) (q (q (w 0x25ac1f58315052e 0x1400880030fa6 0x24b43048c2a800b 0x1fb42898953002e) (w 0x1f4c14b872f0e1e 0x160038011000a 0x1fa43fa80390f49 0xc00284ff05aa)) (q (w 0x100400040178022 0x7c05f806e803f 0x4427f82d50f4a 0x140044027800a) (w 0x9c00b40058022 0x4aa00bc96b0013 0x1fa400187f5000a 0xa62098d32804f)))) (q (q (q (w 0x1440a84831439 0x1a0c013802903b2 0x43f687eb041e 0x5c3e980110006) (w 0xd2002c0070012 0x341c518864501aa 0x1bc400282970b7e 0x2f2c34c8b750e8e)) (q (w 0x1f4c56e864d041e 0x12004c0030fea 0x70c23a401780be 0x3fc3228cd712e6) (w 0x1cbc38786990e8e 0x2b74326820f1796 0x9e5ba86f101aa 0x261436a80b51845))) (q (q (w 0x1f9c694849708be 0x1f940318669004e 0x2dd43788009002e 0x1fd43e988cf0dca) (w 0x1a9454740098006 0xb5400d82971b12 0x1f4c00080110006 0x40200bc00d0f4a)) (q (w 0x1f9407e87e700d2 0x1fa46098017003e 0x1f4c3d287f30012 0x1fb456e864d001a) (w 0x1c0c780110002 0x7040468bba8013 0x1a64006c5031792 0x22426e401795ba)))))) (q (q (q (q (q (w 0x17c4f8896b024e 0x243e9801705aa 0x1c0088001000a 0x5c0068be6802f) (w 0x2b7434c80050012 0x3600880010fa6 0x1a1c30580071759 0x96402081c30392)) (q (w 0x2f9c13487e910ea 0x30ac324855f182a 0x83c2798503021e 0x1934387800d0332) (w 0x1fd456e872f116a 0x416a87d30fda 0x2400280110006 0x1394001c7c10003))) (q (q (w 0x2600e82da800b 0x6d2006c07b0fd1 0x2e2008c00306b2 0x5c4002401787f2) (w 0x1e94061800c8037 0x1428081930022 0x13345e18a7e803b 0x26459e83d70132)) (q (w 0x1a7200fc305013a 0x6a013c1c5001e 0x7e00e8011003e 0x3ec65980dd0ec9) (w 0xe943f38cf501b2 0x143d287e90fea 0x1f4c00f801b004e 0x1d9200ec05f003a)))) (q (q (q (w 0x1f9c3cb80710806 0x64c3e980050f4a 0x7e00e80050a02 0x7c014c3071071) (w 0x1c02f8011003a 0x6c0e2869c803b 0x1f4099401f801e 0xe9c2b2829b067a)) (q (w 0x2f740aa81910f2e 0x1f9c32489a5143a 0xb8c3f48953074a 0x1fbc3f587a50fda) (w 0x7c002801d0fa6 0x343d2402b8c0a 0x2a2015c02b003e 0x43e987ed074a))) (q (q (w 0x7400d8027000a 0x602f87a50056 0x17c00082ab0021 0x116406c89fe8037) (w 0x2b9c4b384470806 0x2be400880051632 0x17c00d8001003e 0x17c00880010052)) (q (w 0x7d4000c0070f4a 0x7c00640118022 0x420087a50022 0xd640014001800e) (w 0x7ea000c0010007 0x1f943d2818d19a6 0x1c00180050002 0xe0d880e68003))))) (q (q (q (q (w 0x1fca002c3170001 0x2006c7ef181e 0xd04000401195ae 0x7610f80008037) (w 0x200fc2270001 0x1410c4027829e 0xae1a880008053 0x2016c3550001)) (q (w 0xcac00040318652 0xd61a280008067 0x201bc2a70001 0x361400040398df6) (w 0x11615f80008077 0x2024ca0f0001 0x1414e4001855e 0x10e00280428097))) (q (q (w 0x16aa002c0050079 0x38405780b115a6 0x10c404589f6807b 0x17a43a1862e809b) (w 0x2e345ce8431009a 0x1f4463c85a4809b 0x1c2c4f3405395a6 0x2a02dccf1027a)) (q (w 0xe4c3f44027804e 0x1fd43b287e70fca 0x31946b440638fda 0x1963e8881f104a) (w 0x1f0426981250d05 0x178a033c0110fd6 0x1b41b583f30aa6 0x134c0e5868311c2)))) (q (q (q (w 0x8143f587f30f82 0x44019875510aa 0x90c56140698fde 0x1a603480330bc6) (w 0x44280813109a5 0x4f402a890080d7 0x21bc680838705ea 0x5403b88e104d6)) (q (w 0x1a0c0e5886b0b7e 0x1fcc3e087f50fce 0x229c5ba873d0fd6 0xf8c3f7875510aa) (w 0x1c00ac7a509a6 0x740df81e100d6 0x1faa00ec2050022 0x1fb43f78065112e))) (q (q (w 0x4400e875510aa 0x5ea00ec069040a 0x157c09740558086 0x13b2034c55900cb) (w 0x157c006405580aa 0x1f0402a82550ab2 0x192c3d285430fd6 0x365ba8721119e)) (q (w 0x7600e850100d1 0x1fcc3e086350fd9 0x1fbc3aa88550fd6 0x5a00ec011003a) (w 0x1540368be318be 0x233c325801d0a86 0x443e087eb0f4a 0xc24514813e802f))))))) (q (q (q (q (q (q (w 0x300c46f852306d6 0x72c3b280170fda 0x1e943f587c10622 0x443aa88550c0a) (w 0xfc16c40178fde 0x9ac0db828f007f 0xfac323874b04da 0x333401440698396)) (q (w 0x345c33e8069040a 0x1f9c513839b0eae 0x2f8c03b813107f2 0x1fac18880550eca) (w 0x233c32585430a02 0x1a63d287c10053 0x1c7414786db0271 0x38c09e89030c86))) (q (q (w 0x148c108813f007a 0x72c44b88510a42 0x1fd43f68c0312a6 0x1ae3aa88550fd6) (w 0x1cbc484870f0f82 0x5c3f780690f4a 0x5e003801d0022 0x24742b980330bc5)) (q (w 0x144a00ec0170a02 0x38c481828f0b82 0x2144184813f007a 0x1fb460181cb0a4e) (w 0x1e943f587f30f82 0xfac18a875510aa 0x44302801d00d3 0x15d41028066803b)))) (q (q (q (w 0x1c2a037c231123a 0x4fc1088d0519e2 0x24140df830903c2 0x1fb44a981cb0242) (w 0x16243d287eb0f82 0x1bc3aa88550c0a 0x1404008801d0bd6 0x192c02a401d802e)) (q (w 0x1c46354055919e 0x2f8c008854300aa 0x442a18055002e 0x1f04037c7a50fd6) (w 0xa3c17a82d880e7 0x19040e381b680eb 0x38c108820909ea 0x13b43418055007a))) (q (q (w 0x1d418a875510aa 0x1ee1f586470396 0x7b410886430e19 0x22cc341803d01c6) (w 0x142c1f5831509da 0xf63aa88550396 0x1c4040cc6b17c5 0x1fac3f9807b010b)) (q (w 0x104480407b8022 0x269432480130ad2 0x17b456540138d06 0x643d382dd0802) (w 0xa64009890306de 0x71c48285a700ea 0x1edc47181cb1ad2 0x1eb448387b50f5e))))) (q (q (q (q (w 0x191c3aa885500f6 0x10600883eb062a 0x1d2430783cd0cfd 0x1d605b804b0572) (w 0x1d40e6801910a1 0x192c276817b00b2 0xc542d38747119e 0x1d5442a819507d6)) (q (w 0x1d2200ccb750e7a 0x190c3e382b9199e 0x1dc62984010096 0x65405b801900fa) (w 0x1f3c63c87cb0b4e 0x1e8402987d115a6 0x215418a80410f92 0x2dd43aa83eb0e7a))) (q (q (w 0x7400b801100e6 0x191c0e5803e8033 0x142a01fc01107d6 0x12e0e589050182) (w 0x1c43fd84050ed9 0x843bc40538106 0x13d401e40218d8a 0x10143b7403d80aa)) (q (w 0x190c360804b09ea 0x1d5442a803f0532 0x1c403b808300fa 0x240c009403f8022) (w 0xb7c05982b703de 0xe2402d881b05ba 0x200427a8d6910a2 0x20c03b803f0ffa)))) (q (q (q (w 0x16240e5803d00fa 0x191c3aa88550bd6 0x300a009c01107d6 0x11645e985f90a3a) (w 0x1d5442a84ed01b2 0x4400980530022 0x7b410480228027 0x215a011c8b30d06)) (q (w 0x12d43038489083a 0x1de43d582c90a92 0x24441f986c50736 0x1ebc00887550e26) (w 0x1b43d688e30f6e 0x1d9c2058020807f 0xe2458a8023007e 0x238c6b4890506d6))) (q (q (w 0x4c3d687af0f6e 0x1d541f58855062a 0x742c4801100de 0x1f0400b80190bd6) (w 0x19430e4013800e 0x95426988610bc2 0x5e00d80110732 0x5c3a582050019)) (q (w 0x1540e580130a02 0x363f580110a86 0x17e416e80d90a79 0x17740dd8b4505e6) (w 0x441f586470396 0x36009800d0fd6 0x1fba00bc1bd18d9 0x660e1874b04da)))))) (q (q (q (q (q (w 0x81400880670029 0x562808013002e 0x6400a80290fdd 0x14040068017040a) (w 0x1f043d280110026 0x561c4813c801b 0x181400d858300d1 0xc54389806a802f)) (q (w 0x5c3f7875507d6 0x4400687c10f4a 0x204008400d8026 0x1fac02a8071001a) (w 0x1f043d280110a86 0x1624042803c8027 0x3402085eb0f4a 0x5e00887eb0026))) (q (q (w 0x1e9401e80830a71 0x1a42c480110bd6 0x343f580170c0a 0x1c3e080110026) (w 0x24545ad8960801b 0x2f8c08b881b01b2 0x1fac008854300aa 0x1f043d28501001a)) (q (w 0x35a400a88508027 0x72c3aa88550fda 0x211c0bd80770fd6 0x2b7443281171036) (w 0x4c00687a50022 0x18422d400d8f82 0x1f9427680d90022 0x4e3d2801117c6)))) (q (q (q (w 0x160a006c00d00be 0xac00640158036 0x2e0a006c02d000e 0xcc450855b184a) (w 0x247c31085d50b5a 0x15cc0ea85750722 0x1456e4017801a 0x63200cc0df000b)) (q (w 0x1c00887c11052 0x6e016802b0f4a 0x7600680d300a1 0x24440fc80310559) (w 0x6a010c00d07fa 0x643f5401b80be 0x443d2877d0f82 0x74c00d800d0056))) (q (q (w 0x6e02180e48033 0x29200cc02d0031 0x340264023871a 0x3400280108053) (w 0x10c44a584ee800b 0x2eba018c00d009e 0x88c53f80450af6 0xce00c800d14be)) (q (w 0x10c40af80390015 0xe600680191726 0x4a019c03300f2 0x3427e8011144a) (w 0x150c0e5802e8027 0x1814008800d0fd6 0x4c3e087e90fe6 0x6c002402f8066))))) (q (q (q (q (w 0x1fa43f587e70fea 0x1e9400dc0110f82 0x150c00987ef005e 0x5c009c02b0072) (w 0x4200bc0130042 0x152010c00d02fe 0xbe3e087eb17c6 0x5c00980210035)) (q (w 0x863d285430072 0x1fe440087f70c19 0x1a4436788b907da 0x2f5c0e082df0d2a) (w 0x6fc145855f0a62 0x16ec399839b0b7a 0x7c01d898d033a 0x61c005836b08a6))) (q (q (w 0x56c012800101b2 0x3427e80490022 0x8400b80130072 0x4427e8a250f82) (w 0x150c00d400b801a 0x1e9400580170072 0x364240400b8056 0x1f043f5802f000a)) (q (w 0xe405185430022 0x62005c00b001a 0x1e92009c00d04ae 0x2e003802b0016) (w 0x2e4c0af80270061 0x1200bc00d0032 0x5c3f5800d0136 0x6e0068956802f)))) (q (q (q (w 0x1d0a00bc0170f81 0x234c299836900ba 0x93401a8baf07ba 0x542e785fb037e) (w 0x13aa00ac00d0032 0x17c5f187e500fe 0x1f9c3fa84970022 0x2c00a80170fd2)) (q (w 0x7e0068046802b 0x7c00d805f00c5 0x560058017002a 0x344fa80090209) (w 0x5c00a84ff00f2 0x48453f40098016 0x2403c800d006e 0x5c00a800b09fe))) (q (q (w 0x632004c7a50f82 0x34218805f0dfe 0x8c0c640158022 0x2dd43788be30fca) (w 0x543f3805f002f 0x243f487f30022 0x1fcc00b87e6802b 0x34a43f4401b8fd2)) (q (w 0x5600a87c0803f 0x4404d88af143d 0x253a010c28b001a 0x843f2800f1542) (w 0x6400887eb0396 0x4380800d0862 0x5400584ff001a 0x117c33840018f82)))))))) (q (q (q (q (w 0xf1c4b880cb11c2 0x38c05580c50fde 0x141f1870701b2 0x1f9c0e5801707d6) (w 0x343f487f30fd6 0x2400a800b0022 0x22ea007c7c10002 0x3941e3812919e2)) (q (w 0x117c23280d9018a 0x1f9c00f801b000a 0x1fa43f987f50fd6 0x2400a8011001a) (w 0x1e943e08001001e 0x3042000c0070056 0x4257800d00be 0x3e02b80188013))) (q (q (w 0x342188839168d 0x46c09687e4802b 0x1e4c3f3807100be 0x2c00887ed0eca) (w 0x400780190d2e 0x332c3f340098012 0x29dc00a87650f26 0x2427f88cf0c96)) (q (w 0x1a5c005800d0022 0x1e94000800f0032 0x6400680028013 0x9c00e40038002) (w 0x400c8a710026 0x1f945f18614801f 0x1d5436787e700be 0x3c008800b0fda)))) (q (q (w 0x2c8445887ee801f 0x1f043f587650622 0x2c008800f09fe 0xe001800d0002) (w 0x2c27f80090051 0x1fba005c00f0006 0x10744708a3f014e 0x36422d845906d6)) (q (w 0x1fcc3f381cb000a 0x443e087eb0fea 0xfac383800b0032 0x3c001872f1196) (w 0x1c3d280010012 0x2d0056 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h95 h96 h97 h104 h107 h108
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4113,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1012 82),(R u104 Z2045 104),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z319,(R Z1229 u96 96),Z2311,Z3538⟩,⟨Z574,(R Z1420 u32 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3773⟩,⟨Z751,(R u107 Z1792 107),Z2794,Z3931⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4158,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1063,Z2074,(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z377 u40 40),(R Z1260 u17 17),Z2343,Z3591⟩,⟨Z628,(R (R Z1469 u31 31) u61 61),Z2653,Z3826⟩,⟨Z805,Z1866,Z2922,Z3964⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1107 82),(R u34 Z2128 34),Z3325⟩,⟨(R u65 Z447 65),(R u18 Z1306 18),Z2369,Z3651⟩,⟨Z654,Z1533,(R Z2699 u114 114),Z3861⟩,⟨Z917,(R Z1900 u97 97),Z2969,(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨Z275,(R u95 Z1157 95),Z2236,Z3462⟩,⟨Z524,(R u95 Z1368 95),(R u63 Z2402 63),Z3737⟩,⟨Z702,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2755,Z3901⟩,⟨Z970,(R u98 Z1950 98),Z3010,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4129,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1027,(R u104 Z2052 104),Z3195⟩,⟨Z329,(R Z1234 u96 96),(R (R Z2325 u111 111) u125 125),Z3547⟩,⟨Z594,Z1429,(R (R Z2615 u55 55) u59 59),Z3789⟩,⟨(R Z772 u111 111),(R u34 Z1802 34),Z2859,Z3937⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4164,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1070 u81 81),(R u107 Z2091 107),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z400,Z1271,Z2354,Z3596⟩,⟨Z633,(R u95 Z1474 95),Z2665,Z3831⟩,⟨Z812,(R Z1875 u33 33),(R (R Z2935 u59 59) u61 61),Z3971⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1115 82),(R u98 Z2152 98),Z3335⟩,⟨Z455,(R u82 Z1323 82),Z2375,Z3680⟩,⟨Z659,Z1545,(R (R Z2721 u55 55) u61 61),Z3874⟩,⟨Z934,(R u34 Z1910 34),Z2978,Z4044⟩⟩,⟨⟨Z288,Z1182,Z2242,Z3467⟩,⟨(R u107 Z542 107),(R u95 Z1373 95),Z2458,Z3745⟩,⟨Z719,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2762,Z3908⟩,⟨(R u18 Z974 18),(R (R Z1982 u40 40) u55 55),(R Z3017 u114 114),(R (R Z4070 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4136,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1039,(R u104 Z2056 104),(R Z3200 u61 61)⟩,⟨Z335,Z1242,Z2329,Z3574⟩,⟨(R Z614 u108 108),(R Z1442 u96 96),Z2623,Z3805⟩,⟨Z781,(R u98 Z1828 98),(R Z2881 u55 55),Z3945⟩⟩,⟨⟨Z184,Z1076,(R u107 Z2102 107),(R u63 Z3269 63)⟩,⟨(R u1 Z421 1),(R Z1282 u81 81),Z2359,Z3620⟩,⟨Z643,Z1500,Z2680,Z3837⟩,⟨Z821,Z1886,Z2948,Z3977⟩⟩,⟨⟨(R u65 Z231 65),Z1129,(R Z2166 u108 108),Z3352⟩,⟨Z498,(R u82 Z1331 82),Z2379,Z3686⟩,⟨Z665,(R u127 (R u95 Z1592 95) 127),Z2732,Z3882⟩,⟨(R Z940 u17 17),(R u98 Z1936 98),Z2994,Z4049⟩⟩,⟨⟨Z308,(R Z1203 u32 32),Z2285,Z3493⟩,⟨(R u107 Z551 107),(R Z1391 u123 123),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3758⟩,⟨Z723,(R (R Z1768 u33 33) u43 43),(R Z2779 u50 50),Z3914⟩,⟨(R u82 Z997 82),(R u104 Z1991 104),(R Z3093 u59 59),(R (R Z4076 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4153,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1048 u17 17),(R u104 Z2060 104),Z3223⟩,⟨Z344,Z1251,Z2333,Z3579⟩,⟨Z621,Z1452,(R (R Z2645 u119 119) u123 123),Z3813⟩,⟨Z788,(R u98 Z1841 98),(R u104 Z2901 104),Z3956⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1087 18),(R Z2115 u97 97),Z3318⟩,⟨(R u65 Z437 65),(R u18 Z1293 18),Z2364,Z3637⟩,⟨Z650,Z1509,Z2691,Z3848⟩,⟨(R u82 Z906 82),Z1893,(R (R Z2961 u123 123) u125 125),Z4017⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1151 u31 31) u55 55),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3399⟩,⟨Z512,(R (R Z1363 u31 31) u59 59),(R u63 Z2390 63),Z3704⟩,⟨Z671,(R u127 (R u95 Z1598 95) 127),(R (R Z2748 u119 119) u125 125),Z3886⟩,⟨Z962,(R u104 (R u98 Z1943 98) 104),Z3001,Z4056⟩⟩,⟨⟨Z315,Z1215,(R Z2300 u61 61),Z3506⟩,⟨(R u107 Z558 107),Z1404,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3762⟩,⟨(R Z747 u31 31),(R u107 Z1781 107),Z2787,Z3919⟩,⟨(R u82 Z1008 82),(R u104 Z2041 104),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4124,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1021,(R u104 Z2046 104),(R (R Z3123 u108 108) u128 128)⟩,⟨Z320,(R Z1230 u96 96),Z2320,Z3540⟩,⟨Z575,Z1423,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3774⟩,⟨(R u95 Z753 95),(R Z1795 u97 97),(R Z2802 u114 114),Z3934⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4160,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1064,Z2083,(R Z3228 u125 125)⟩,⟨(R Z378 u40 40),Z1265,Z2344,Z3593⟩,⟨Z630,(R (R Z1470 u31 31) u61 61),Z2654,Z3827⟩,⟨Z807,Z1867,Z2932,Z3965⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1109 82),(R u34 Z2131 34),Z3327⟩,⟨(R u65 Z449 65),(R u82 Z1316 82),Z2370,Z3661⟩,⟨Z656,Z1534,Z2700,Z3866⟩,⟨Z922,(R Z1901 u97 97),Z2971,Z4038⟩⟩,⟨⟨Z276,(R u95 Z1166 95),Z2239,Z3463⟩,⟨Z529,Z1369,Z2435,Z3738⟩,⟨Z703,(R u98 Z1735 98),Z2756,Z3902⟩,⟨(R u18 Z971 18),Z1958,(R Z3013 u114 114),Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4131,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1032,(R u104 Z2053 104),Z3197⟩,⟨Z330,Z1235,(R (R Z2326 u111 111) u125 125),Z3553⟩,⟨Z597,Z1436,(R (R Z2616 u55 55) u59 59),Z3793⟩,⟨Z777,(R u34 Z1813 34),Z2870,Z3939⟩⟩,⟨⟨⟨Z139,Z4167,Z139,Z139⟩,(R Z1071 u81 81),(R u107 Z2093 107),(R u63 Z3265 63)⟩,⟨Z406,Z1274,Z2356,Z3598⟩,⟨Z634,(R u95 Z1475 95),(R Z2673 u50 50),Z3832⟩,⟨Z814,(R Z1877 u33 33),(R (R Z2938 u59 59) u61 61),Z3972⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1119 82),(R u98 Z2160 98),Z3337⟩,⟨Z486,(R u82 Z1325 82),Z2376,Z3682⟩,⟨Z660,Z1546,(R (R Z2722 u55 55) u61 61),Z3875⟩,⟨Z935,(R u34 Z1911 34),(R Z2989 u50 50),Z4045⟩⟩,⟨⟨(R Z296 u66 66),Z1186,Z2243,Z3488⟩,⟨(R u107 Z545 107),(R u95 Z1379 95),(R Z2459 u40 40),Z3747⟩,⟨Z720,Z1746,Z2767,Z3909⟩,⟨(R u18 Z981 18),(R (R Z1983 u40 40) u55 55),Z3071,(R (R Z4073 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4137,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1043,(R u104 Z2057 104),(R Z3201 u61 61)⟩,⟨Z340,Z1245,Z2330,Z3575⟩,⟨(R Z616 u108 108),(R Z1443 u96 96),Z2630,Z3806⟩,⟨Z782,(R u98 Z1829 98),(R (R Z2883 u40 40) u55 55),(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨Z185,(R u18 Z1077 18),(R u107 Z2103 107),(R u63 Z3270 63)⟩,⟨(R u1 Z423 1),(R Z1285 u81 81),Z2361,Z3632⟩,⟨Z645,Z1506,Z2681,Z3839⟩,⟨(R Z824 u96 96),Z1887,Z2958,Z3978⟩⟩,⟨⟨(R u65 Z232 65),Z1130,(R u107 Z2211 107),Z3380⟩,⟨Z504,(R u82 Z1332 82),Z2380,Z3688⟩,⟨Z667,(R u127 (R u95 Z1594 95) 127),Z2736,Z3883⟩,⟨(R Z941 u17 17),(R u98 Z1937 98),Z2995,(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨Z309,Z1211,Z2294,Z3495⟩,⟨(R u107 Z554 107),Z1394,Z2488,Z3759⟩,⟨Z724,(R u107 Z1777 107),Z2781,Z3916⟩,⟨(R u82 Z998 82),(R (R Z2010 u111 111) u119 119),(R Z3094 u59 59),(R (R Z4077 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4154,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1053,(R u104 Z2063 104),(R (R Z3224 u125 125) u128 128)⟩,⟨Z345,Z1254,Z2339,Z3582⟩,⟨Z622,Z1453,(R (R Z2646 u119 119) u123 123),Z3816⟩,⟨Z790,Z1852,(R u104 Z2904 104),Z3957⟩⟩,⟨⟨Z194,(R u18 Z1089 18),Z2117,Z3319⟩,⟨(R u65 Z441 65),(R u18 Z1297 18),Z2365,Z3639⟩,⟨Z651,Z1510,Z2693,Z3854⟩,⟨(R u82 Z907 82),Z1894,(R (R Z2964 u123 123) u125 125),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1153 u31 31) u55 55),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3424⟩,⟨Z513,(R (R Z1364 u31 31) u59 59),(R u63 Z2392 63),Z3706⟩,⟨Z680,(R u127 (R u95 Z1599 95) 127),(R (R Z2750 u119 119) u125 125),Z3895⟩,⟨Z963,(R u104 (R u98 Z1944 98) 104),Z3003,Z4059⟩⟩,⟨⟨Z316,Z1218,(R Z2302 u61 61),Z3521⟩,⟨Z559,Z1410,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3763⟩,⟨(R Z748 u31 31),(R u107 Z1789 107),Z2788,Z3924⟩,⟨(R u82 Z1009 82),(R u104 Z2042 104),(R (R Z3119 u123 123) u128 128),Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4127,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,(R u104 Z2047 104),Z3177⟩,⟨Z323,(R Z1232 u96 96),(R (R Z2323 u111 111) u125 125),Z3542⟩,⟨Z592,Z1424,Z2594,Z3784⟩,⟨(R u95 Z756 95),Z1799,(R Z2804 u114 114),Z3935⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4161,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1065,(R (R Z2086 u33 33) u43 43),(R Z3229 u128 128)⟩,⟨(R u104 Z392 104),Z1267,Z2345,Z3594⟩,⟨Z631,(R (R Z1471 u31 31) u61 61),Z2655,Z3829⟩,⟨Z808,Z1868,(R (R Z2933 u59 59) u61 61),(R (R Z3966 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1113 82),(R u98 Z2148 98),Z3328⟩,⟨(R u65 Z450 65),(R u82 Z1319 82),Z2371,Z3665⟩,⟨Z657,Z1535,Z2706,Z3868⟩,⟨Z924,(R Z1903 u97 97),Z2972,Z4040⟩⟩,⟨⟨Z281,(R u95 Z1169 95),Z2240,Z3464⟩,⟨(R Z536 u43 43),Z1370,Z2448,Z3739⟩,⟨Z716,(R u98 Z1736 98),Z2757,(R (R Z3903 u32 32) u96 96)⟩,⟨(R u18 Z972 18),Z1971,(R Z3015 u114 114),(R (R Z4067 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4132,Z88,Z88⟩,Z1037,(R u104 Z2054 104),(R Z3198 u61 61)⟩,⟨Z331,Z1236,(R Z2327 u125 125),Z3559⟩,⟨Z612,Z1440,(R (R Z2619 u55 55) u59 59),Z3800⟩,⟨Z778,(R u34 Z1814 34),Z2872,Z3940⟩⟩,⟨⟨(R Z165 u2 2),(R Z1072 u81 81),(R u107 Z2094 107),(R u63 Z3266 63)⟩,⟨(R u1 Z417 1),Z1277,Z2357,Z3603⟩,⟨Z637,(R u95 Z1484 95),Z2678,Z3833⟩,⟨Z816,Z1880,Z2946,Z3975⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1120 82),(R u98 Z2161 98),Z3339⟩,⟨Z489,(R u82 Z1328 82),Z2377,Z3683⟩,⟨Z663,(R Z1547 u96 96),(R (R Z2724 u55 55) u61 61),Z3880⟩,⟨Z936,(R u34 Z1922 34),(R Z2991 u50 50),Z4046⟩⟩,⟨⟨Z300,Z1189,Z2276,Z3489⟩,⟨(R u107 Z547 107),Z1381,(R Z2460 u40 40),Z3749⟩,⟨Z721,Z1752,Z2768,Z3912⟩,⟨(R u18 Z983 18),(R Z1984 u55 55),Z3091,(R (R Z4074 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4139,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1044 u17 17),(R u104 Z2058 104),Z3220⟩,⟨Z341,Z1247,Z2331,Z3577⟩,⟨(R Z617 u108 108),(R Z1445 u96 96),(R (R Z2641 u119 119) u123 123),Z3808⟩,⟨Z784,(R u104 (R u98 Z1837 98) 104),(R (R Z2884 u40 40) u55 55),Z3951⟩⟩,⟨⟨Z186,(R u18 Z1081 18),(R u107 Z2106 107),(R u63 Z3272 63)⟩,⟨(R u1 Z424 1),Z1288,Z2362,Z3633⟩,⟨Z646,Z1507,Z2682,Z3841⟩,⟨(R Z827 u96 96),Z1888,(R (R Z2959 u123 123) u125 125),Z3979⟩⟩,⟨⟨(R u65 Z233 65),Z1132,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3385⟩,⟨(R Z509 u66 66),Z1341,Z2381,Z3697⟩,⟨Z668,(R u127 (R u95 Z1595 95) 127),Z2745,Z3884⟩,⟨Z950,(R u98 Z1938 98),Z2997,Z4053⟩⟩,⟨⟨Z310,Z1212,(R Z2297 u61 61),Z3496⟩,⟨(R u107 Z556 107),Z1398,Z2499,Z3760⟩,⟨Z729,Z1778,Z2782,Z3917⟩,⟨(R u82 Z1000 82),(R u104 Z2039 104),(R Z3096 u59 59),(R (R Z4078 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4156,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1057,Z2064,(R (R Z3225 u125 125) u128 128)⟩,⟨Z347,(R Z1256 u17 17),Z2341,Z3585⟩,⟨Z624,Z1455,Z2647,Z3817⟩,⟨Z792,Z1854,(R (R Z2907 u119 119) u128 128),Z3959⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1094 18),(R u34 Z2122 34),Z3321⟩,⟨(R u65 Z443 65),(R u18 Z1299 18),Z2367,Z3641⟩,⟨Z652,(R Z1526 u32 32),(R Z2696 u114 114),Z3858⟩,⟨(R u82 Z910 82),Z1898,Z2965,Z4025⟩⟩,⟨⟨Z244,(R (R Z1154 u31 31) u55 55),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3445⟩,⟨Z517,(R (R Z1366 u31 31) u59 59),(R u63 Z2396 63),Z3733⟩,⟨Z681,(R (R u95 Z1600 95) u96 96),(R (R Z2752 u119 119) u125 125),Z3896⟩,⟨(R Z964 u81 81),(R u98 Z1948 98),Z3004,Z4060⟩⟩,⟨⟨Z317,Z1224,Z2307,Z3524⟩,⟨Z565,Z1414,Z2525,Z3764⟩,⟨(R Z749 u31 31),(R u107 Z1790 107),Z2789,(R (R Z3925 u32 32) u96 96)⟩,⟨(R u82 Z1010 82),(R u104 Z2043 104),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4128,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,(R u104 Z2051 104),Z3194⟩,⟨Z328,(R Z1233 u96 96),(R Z2324 u111 111),Z3543⟩,⟨Z593,Z1428,Z2598,Z3787⟩,⟨(R u95 Z767 95),(R u34 Z1801 34),(R Z2805 u114 114),Z3936⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4163,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1069,(R (R Z2088 u33 33) u43 43),(R u63 Z3235 63)⟩,⟨(R u104 Z398 104),Z1268,Z2351,Z3595⟩,⟨Z632,(R (R Z1473 u31 31) u61 61),Z2656,Z3830⟩,⟨Z810,Z1872,(R (R Z2934 u59 59) u61 61),Z3969⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1114 82),(R u98 Z2151 98),Z3333⟩,⟨(R u65 Z452 65),(R u82 Z1322 82),Z2374,Z3670⟩,⟨Z658,Z1536,Z2710,Z3873⟩,⟨Z926,Z1905,Z2977,Z4041⟩⟩,⟨⟨Z287,(R Z1178 u119 119),Z2241,Z3465⟩,⟨Z541,(R u95 Z1372 95),(R Z2456 u40 40),Z3741⟩,⟨Z718,(R u98 Z1739 98),Z2761,Z3906⟩,⟨(R u18 Z973 18),(R (R Z1979 u40 40) u55 55),(R Z3016 u114 114),(R (R Z4069 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4135,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1038,(R u104 Z2055 104),(R Z3199 u61 61)⟩,⟨Z333,Z1239,(R (R Z2328 u111 111) u125 125),Z3560⟩,⟨(R Z613 u108 108),(R Z1441 u96 96),(R (R Z2620 u55 55) u59 59),Z3803⟩,⟨Z779,(R u104 (R u98 Z1826 98) 104),(R (R Z2880 u40 40) u55 55),Z3944⟩⟩,⟨⟨Z172,(R Z1074 u81 81),Z2096,(R u63 Z3267 63)⟩,⟨(R u1 Z420 1),Z1280,Z2358,Z3613⟩,⟨Z638,(R Z1498 u125 125),Z2679,Z3835⟩,⟨Z818,Z1881,Z2947,Z3976⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1121 82),(R u98 Z2163 98),Z3341⟩,⟨Z497,(R u82 Z1329 82),Z2378,Z3684⟩,⟨Z664,(R Z1548 u96 96),(R (R Z2726 u55 55) u61 61),Z3881⟩,⟨Z937,(R u104 (R u98 Z1932 98) 104),Z2992,Z4048⟩⟩,⟨⟨Z305,Z1192,Z2283,Z3491⟩,⟨(R u107 Z548 107),(R u95 Z1384 95),(R u104 Z2476 104),Z3756⟩,⟨Z722,Z1765,(R Z2778 u50 50),Z3913⟩,⟨(R u18 Z985 18),(R u104 Z1985 104),(R Z3092 u59 59),(R (R Z4075 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4140,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1046 u17 17),(R u104 Z2059 104),Z3222⟩,⟨Z342,Z1248,Z2332,Z3578⟩,⟨Z618,Z1447,(R (R Z2642 u119 119) u123 123),Z3810⟩,⟨Z786,(R u104 (R u98 Z1838 98) 104),(R u104 Z2897 104),Z3952⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1083 18),Z2109,Z3317⟩,⟨(R u1 Z426 1),(R u18 Z1290 18),Z2363,Z3635⟩,⟨Z648,Z1508,Z2690,Z3847⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1892,(R (R Z2960 u123 123) u125 125),Z3980⟩⟩,⟨⟨(R u65 Z237 65),Z1141,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3397⟩,⟨(R Z510 u66 66),Z1349,(R u63 Z2385 63),Z3703⟩,⟨Z670,(R u127 (R u95 Z1597 95) 127),(R (R Z2747 u119 119) u125 125),Z3885⟩,⟨Z952,(R u104 (R u98 Z1942 98) 104),Z2998,Z4055⟩⟩,⟨⟨Z314,Z1214,(R Z2299 u61 61),Z3500⟩,⟨(R u107 Z557 107),Z1403,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3761⟩,⟨Z735,(R u107 Z1780 107),Z2783,Z3918⟩,⟨(R u82 Z1007 82),(R u104 Z2040 104),Z3112,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4157,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1058,Z2070,(R (R Z3226 u125 125) u128 128)⟩,⟨Z349,(R Z1259 u17 17),Z2342,Z3589⟩,⟨Z626,Z1464,Z2652,Z3823⟩,⟨Z795,Z1855,Z2912,Z3960⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1103 82),(R u34 Z2125 34),Z3323⟩,⟨(R u65 Z446 65),(R u18 Z1303 18),Z2368,Z3644⟩,⟨Z653,Z1532,(R Z2697 u114 114),Z3860⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1899 u97 97),Z2966,Z4034⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1155 u31 31) u55 55),Z2235,Z3460⟩,⟨Z518,(R (R Z1367 u31 31) u59 59),(R u63 Z2398 63),Z3735⟩,⟨Z700,(R u34 Z1719 34),Z2753,Z3897⟩,⟨(R Z967 u81 81),(R u98 Z1949 98),Z3007,Z4061⟩⟩,⟨⟨Z318,Z1227,Z2309,Z3536⟩,⟨Z571,(R Z1415 u32 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3765⟩,⟨(R Z750 u31 31),Z1791,Z2793,Z3930⟩,⟨(R u82 Z1011 82),(R u104 Z2044 104),(R (R Z3121 u108 108) u123 123),Z4110⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
