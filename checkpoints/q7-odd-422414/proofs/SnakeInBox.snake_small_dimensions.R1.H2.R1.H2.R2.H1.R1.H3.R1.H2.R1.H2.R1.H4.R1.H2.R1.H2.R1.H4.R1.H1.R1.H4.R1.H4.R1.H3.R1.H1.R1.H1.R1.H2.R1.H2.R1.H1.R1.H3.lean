import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s1779136 : Store4 := (node (node (node (node (node (lf 1138823) (lf 16712081641) (lf 1138823) (lf 1138823)) (node (lf 53328528777241) (lf 100065222246416) (lf 53328528777241) (lf 53328528777241)) (node (lf 101167352135830) (lf 136352327729216) (lf 101167352135830) (lf 101167352135830)) (lf 15638143177)) (node (node (lf 13624270987) (lf 1974385) (lf 13624270987) (lf 13624270987)) (node (lf 12282290311) (lf 10469621788) (lf 12282290311) (lf 12282290311)) (lf 1531963) (lf 14295916691)) (node (node (lf 12013723795) (lf 68727597867123) (lf 12013723795) (lf 12013723795)) (node (lf 129205167022219) (lf 16912449566) (lf 129205167022219) (lf 129205167022219)) (lf 532535) (lf 1810587)) (node (node (lf 102814874558603) (lf 136904768684216) (lf 102814874558603) (lf 102814874558603)) (node (lf 106114751783057) (lf 12214452278) (lf 106114751783057) (lf 106114751783057)) (lf 106115221553312) (lf 128658297348290))) (node (node (node (lf 1597579) (lf 130307900137643) (lf 1597579) (lf 1597579)) (node (lf 53328528744465) (lf 138548129792016) (lf 53328528744465) (lf 53328528744465)) (node (lf 66524279136281) (lf 704590) (lf 66524279136281) (lf 66524279136281)) (lf 15906513101)) (node (node (lf 86321394720907) (lf 62129386946608) (lf 86321394720907) (lf 86321394720907)) (node (lf 127005875364007) (lf 12214255646) (lf 127005875364007) (lf 127005875364007)) (lf 103366643826858) (lf 16443449557)) (node (node (lf 47832447000599) (lf 136355885498580) (lf 47832447000599) (lf 47832447000599)) (node (lf 1433647) (lf 13087653934) (lf 1433647) (lf 1433647)) (lf 483375) (lf 68725987057693)) (node (node (lf 12550627467) (lf 68727262249020) (lf 12550627467) (lf 12550627467)) (node (lf 1466419) (lf 131953610063926) (lf 1466419) (lf 1466419)) (lf 1859779) (lf 57181517660230))) (node (node (node (lf 10134610055) (lf 129207784521898) (lf 10134610055) (lf 10134610055)) (node (lf 106113677893785) (lf 105563317338136) (lf 106113677893785) (lf 106113677893785)) (node (lf 136902151184567) (lf 786518) (lf 136902151184567) (lf 136902151184567)) (lf 1712209)) (node (node (lf 96216999387271) (lf 134706483716275) (lf 96216999387271) (lf 96216999387271)) (node (lf 1368201) (lf 639006) (lf 1368201) (lf 1368201)) (lf 1548349) (lf 1777753)) (node (node (lf 83573018345606) (lf 66528238960728) (lf 83573018345606) (lf 83573018345606)) (node (lf 96768768688270) (lf 126455514972206) (lf 96768768688270) (lf 96768768688270)) (lf 385055) (lf 16980353181)) (node (node (lf 18144022470681) (lf 139104664527037) (lf 18144022470681) (lf 18144022470681)) (node (lf 133603213598867) (lf 13087752250) (lf 133603213598867) (lf 133603213598867)) (lf 1745101) (lf 1044962122311188646))) (node (node (node (lf 13356032135) (lf 139104127639757) (lf 13356032135) (lf 13356032135)) (node (lf 1368103) (lf 10469228572) (lf 1368103) (lf 1368103)) (node (lf 12953526425) (lf 16912449622) (lf 12953526425) (lf 12953526425)) (lf 62128917192721)) (node (node (lf 95667176464518) (lf 134156727763122) (lf 95667176464518) (lf 95667176464518)) (node (lf 1908921) (lf 15704342558) (lf 1908921) (lf 1908921)) (lf 139100906021021) (lf 66526963769369)) (node (node (lf 119307817394327) (lf 136905641238745) (lf 119307817394327) (lf 119307817394327)) (node (lf 62126769446929) (lf 138550143057966) (lf 62126769446929) (lf 62126769446929)) (lf 106115288670369) (lf 53332220182560)) (node (node (lf 53328528793625) (lf 83572547584016) (lf 53328528793625) (lf 53328528793625)) (node (lf 101717107957911) (lf 12885688384) (lf 101717107957911) (lf 101717107957911)) (lf 109964519030918) (lf 66528037642343)))) (node (node (node (node (lf 1204359) (lf 16712016073) (lf 1204359) (lf 1204359)) (node (lf 53328528777233) (lf 105562780467216) (lf 53328528777233) (lf 53328528777233)) (node (lf 101167352037526) (lf 138551351017536) (lf 101167352037526) (lf 101167352037526)) (lf 15772246155)) (node (node (lf 11476885643) (lf 62129655578704) (lf 11476885643) (lf 11476885643)) (node (lf 15503646887) (lf 10469687324) (lf 15503646887) (lf 15503646887)) (lf 103916399648939) (lf 1089987672217763986)) (node (node (lf 14161207443) (lf 136905641320661) (lf 14161207443) (lf 14161207443)) (node (lf 102266259726474) (lf 100067235512366) (lf 102266259726474) (lf 102266259726474)) (lf 532527) (lf 1663131)) (node (node (lf 10537361547) (lf 2072701) (lf 10537361547) (lf 10537361547)) (node (lf 132504104607919) (lf 12214517814) (lf 132504104607919) (lf 132504104607919)) (lf 1630403) (lf 133056343859394))) (node (node (node (lf 1597587) (lf 129758144512202) (lf 1597587) (lf 1597587)) (node (lf 53330676293657) (lf 10200793112) (lf 53330676293657) (lf 53330676293657)) (node (lf 66524816023577) (lf 16107044942) (lf 66524816023577) (lf 66524816023577)) (lf 15906611405)) (node (node (lf 1171471) (lf 132506990739632) (lf 1171471) (lf 1171471)) (node (lf 127005875298439) (lf 12482723870) (lf 127005875298439) (lf 127005875298439)) (lf 103366643826842) (lf 16443482325)) (node (node (lf 47832447049751) (lf 138554908754132) (lf 47832447049751) (lf 47832447049751)) (node (lf 97318524510351) (lf 11677581358) (lf 97318524510351) (lf 97318524510351)) (lf 483359) (lf 16980353237)) (node (node (lf 121506840682651) (lf 68727262117948) (lf 121506840682651) (lf 121506840682651)) (node (lf 102816619585683) (lf 136351656640566) (lf 102816619585683) (lf 102816619585683)) (lf 1679555) (lf 56631426072614))) (node (node (node (lf 11208351879) (lf 1941613) (lf 11208351879) (lf 11208351879)) (node (lf 106113677893777) (lf 10201251864) (lf 106113677893777) (lf 106113677893777)) (node (lf 12416639129) (lf 16107044950) (lf 12416639129) (lf 12416639129)) (lf 62128917192783)) (node (node (lf 783705509597364358) (lf 134706483585203) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1908903) (lf 704542) (lf 1908903) (lf 1908903)) (lf 68723839311901) (lf 66526963769431)) (node (node (lf 100065759912082) (lf 66528238960696) (lf 100065759912082) (lf 100065759912082)) (node (lf 96768768655502) (lf 131953073193006) (lf 96768768655502) (lf 96768768655502)) (lf 1581121) (lf 53332488683600)) (node (node (lf 53328528793629) (lf 139104597409980) (lf 53328528793629) (lf 53328528793629)) (node (lf 102266796662930) (lf 13087801408) (lf 102266796662930) (lf 102266796662930)) (lf 116561924391106) (lf 127558852591782))) (node (node (node (lf 10403029131) (lf 131957302051020) (lf 10403029131) (lf 10403029131)) (node (lf 12282355879) (lf 95667980976156) (lf 12282355879) (lf 12282355879)) (node (lf 16711688377) (lf 16643981408) (lf 16711688377) (lf 16711688377)) (lf 132505178546321)) (node (node (lf 114909770817679) (lf 1099011914909499570) (lf 114909770817679) (lf 114909770817679)) (node (lf 102816082649227) (lf 16107044894) (lf 102816082649227) (lf 102816082649227)) (lf 138551150198940) (lf 136903762026649)) (node (node (lf 7969822190145161576584) (lf 136905574121688) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953460911) (lf 102266795671606) (lf 12953460911) (lf 12953460911)) (lf 106115490054320) (lf 1859683)) (node (node (lf 35736342749201) (lf 85771570872336) (lf 35736342749201) (lf 35736342749201)) (node (lf 100617327796375) (lf 126456722931776) (lf 100617327796375) (lf 100617327796375)) (lf 14564270279) (lf 16175145191)))) (node (node (node (node (lf 1597575) (lf 130307900334283) (lf 1597575) (lf 1597575)) (node (lf 53330676293661) (lf 9664462864) (lf 53330676293661) (lf 53330676293661)) (node (lf 100617260679318) (lf 1597526) (lf 100617260679318) (lf 100617260679318)) (lf 1053954476615417994)) (node (node (lf 13624500363) (lf 62129655578672) (lf 13624500363) (lf 13624500363)) (node (lf 15503515783) (lf 136349911810076) (lf 15503515783) (lf 15503515783)) (lf 103916399648923) (lf 16443416787)) (node (node (lf 12013756563) (lf 139104664576213) (lf 12013756563) (lf 12013756563)) (node (lf 128654538793098) (lf 102266258800686) (lf 128654538793098) (lf 128654538793098)) (lf 532511) (lf 120960373571738)) (node (node (lf 12550643867) (lf 68727329235005) (lf 12550643867) (lf 12550643867)) (node (lf 12953460881) (lf 12214599734) (lf 12953460881) (lf 12953460881)) (lf 1663171) (lf 133056612294850))) (node (node (node (lf 106662426919046) (lf 129758144512170) (lf 106662426919046) (lf 106662426919046)) (node (lf 53330676293649) (lf 95667712540696) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953526455) (lf 16643981390) (lf 12953526455) (lf 12953526455)) (lf 15906480269)) (node (node (lf 43433863553039) (lf 132506722107568) (lf 43433863553039) (lf 43433863553039)) (node (lf 1450151) (lf 12885426206) (lf 1450151) (lf 1450151)) (lf 103366643761306) (lf 48384350765126)) (node (node (lf 100615582834835) (lf 138555110105300) (lf 100615582834835) (lf 100615582834835)) (node (lf 792729753094504590) (lf 11677646894) (lf 792729753094504590) (lf 792729753094504590)) (lf 450607) (lf 14832803997)) (node (node (lf 121508719763613) (lf 68726725247036) (lf 121508719763613) (lf 121508719763613)) (node (lf 133603213631667) (lf 138550679928886) (lf 133603213631667) (lf 133603213631667)) (lf 1745091) (lf 127558852821190))) (node (node (node (lf 11208417415) (lf 68727060930667) (lf 11208417415) (lf 11208417415)) (node (lf 106113677861009) (lf 10201333784) (lf 106113677861009) (lf 106113677861009)) (node (lf 16711622839) (lf 16241279062) (lf 16711622839) (lf 16711622839)) (lf 53331750412305)) (node (node (lf 79174434898054) (lf 134156727894226) (lf 79174434898054) (lf 79174434898054)) (node (lf 1515697) (lf 786462) (lf 1515697) (lf 1515697)) (lf 106115557187741) (lf 53332287348761)) (node (node (lf 100065759912070) (lf 66528238829624) (lf 100065759912070) (lf 100065759912070)) (node (lf 96218677297294) (lf 133052584837166) (lf 96218677297294) (lf 96218677297294)) (lf 106115557171361) (lf 53332488683552)) (node (node (lf 18144022437905) (lf 139104597278908) (lf 18144022437905) (lf 18144022437905)) (node (lf 133053390676114) (lf 12885540928) (lf 133053390676114) (lf 133053390676114)) (lf 1630279) (lf 127008761233574))) (node (node (node (lf 10403045515) (lf 138554371817676) (lf 10403045515) (lf 10403045515)) (node (lf 11745419399) (lf 100066027552796) (lf 11745419399) (lf 11745419399)) (node (lf 136902151184537) (lf 138555109113976) (lf 136902151184537) (lf 136902151184537)) (lf 1728595)) (node (node (lf 6493974569610265067656) (lf 133605831098546) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 129205167055019) (lf 16241279006) (lf 129205167055019) (lf 129205167055019)) (lf 138551351550108) (lf 136903761928345)) (node (node (lf 102814874558611) (lf 136905574121656) (lf 102814874558611) (lf 102814874558611)) (node (lf 11879702673) (lf 105565330604086) (lf 11879702673) (lf 11879702673)) (lf 106115490054304) (lf 63229100089443)) (node (node (lf 53328528793617) (lf 9663922192) (lf 53328528793617) (lf 53328528793617)) (node (lf 828762948696850582) (lf 128655746220096) (lf 828762948696850582) (lf 828762948696850582)) (lf 15638012103) (lf 136904835915977)))) (node (node (node (node (lf 1204363) (lf 130307900334251) (lf 1204363) (lf 1204363)) (node (lf 35736342700049) (lf 136349106503696) (lf 35736342700049) (lf 35736342700049)) (node (lf 1515577) (lf 1597536) (lf 1515577) (lf 1515577)) (lf 15906480331)) (node (node (lf 7453250302387237781643) (lf 62129655382064) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100617059360903) (lf 11677319198) (lf 100617059360903) (lf 100617059360903)) (lf 102816351084699) (lf 14832836821)) (node (node (lf 1237015) (lf 139104933028053) (lf 1237015) (lf 1237015)) (node (lf 128655344099466) (lf 105564793733166) (lf 128655344099466) (lf 128655344099466)) (lf 483383) (lf 1810525)) (node (node (lf 12550627475) (lf 68726792364093) (lf 12550627475) (lf 12550627475)) (node (lf 16174817457) (lf 128655075131446) (lf 16174817457) (lf 16174817457)) (lf 1728707) (lf 1892455))) (node (node (node (lf 11208302727) (lf 129758144315562) (lf 11208302727) (lf 11208302727)) (node (lf 88521223381137) (lf 100065759117336) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115288719513) (lf 16912449614) (lf 106115288719513) (lf 106115288719513)) (lf 43985767284750)) (node (node (lf 96216999387275) (lf 63779392733234) (lf 96216999387275) (lf 96216999387275)) (node (lf 1515687) (lf 1597470) (lf 1515687) (lf 1515687)) (lf 102816283967642) (lf 48384350666774)) (node (node (lf 100615582834823) (lf 2039929) (lf 100615582834823) (lf 100615582834823)) (node (lf 96768768688294) (lf 11677728814) (lf 96768768688294) (lf 96768768688294)) (lf 450591) (lf 16980353229)) (node (node (lf 1318945) (lf 139104664527069) (lf 1318945) (lf 1318945)) (node (lf 133602945163411) (lf 105565599039546) (lf 133602945163411) (lf 133602945163411)) (lf 1679561) (lf 127558852821158))) (node (node (node (lf 13355901063) (lf 132507057873101) (lf 13355901063) (lf 13355901063)) (node (lf 88521156264080) (lf 136349643374616) (lf 88521156264080) (lf 88521156264080)) (node (lf 136901614297241) (lf 16643981398) (lf 136901614297241) (lf 136901614297241)) (lf 62127843434513)) (node (node (lf 95667176464522) (lf 134156727894194) (lf 95667176464522) (lf 95667176464522)) (node (lf 1908913) (lf 15435874334) (lf 1908913) (lf 1908913)) (lf 139101174472891) (lf 66526426882073)) (node (node (lf 100065692762246) (lf 66527433523256) (lf 100065692762246) (lf 100065692762246)) (node (lf 1450033) (lf 136351119769646) (lf 1450033) (lf 1450033)) (lf 106115557105825) (lf 53332488618016)) (node (node (lf 35736342749209) (lf 139104060407996) (lf 35736342749209) (lf 35736342749209)) (node (lf 101717107957927) (lf 12885606464) (lf 101717107957927) (lf 101717107957927)) (lf 56630687948871) (lf 1908841))) (node (node (node (lf 11476787339) (lf 138554573168844) (lf 11476787339) (lf 11476787339)) (node (lf 15503581351) (lf 105563585773596) (lf 15503581351) (lf 15503581351)) (lf 16711622809) (lf 16309199059)) (node (node (lf 10403111059) (lf 2007157) (lf 10403111059) (lf 10403111059)) (node (lf 129204361715851) (lf 16643981342) (lf 129204361715851) (lf 129204361715851)) (lf 532539) (lf 119311240331416)) (node (node (lf 10537361555) (lf 136905573990584) (lf 10537361555) (lf 10537361555)) (node (lf 16174686383) (lf 13087719478) (lf 16174686383) (lf 16174686383)) (lf 106115489988768) (lf 133606435250403)) (node (node (lf 53330676293663) (lf 95667175669776) (lf 53330676293663) (lf 53330676293663)) (node (lf 101167352135846) (lf 131954281152576) (lf 101167352135846) (lf 101167352135846)) (lf 14564335817) (lf 16712016103)))))
set_option maxRecDepth 65536 in
private def p1779136 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82a18fc01f0065 0x352190c16502d2 0x29c0814323817a 0x2f41554325809e) (w 0x2240ec4327854e 0x53c15643298332 0x1ec14242dd85ba 0x6cc0ec407b80fe)) (q (w 0xcb6078800c8657 0xcbe0688021041d 0x32198c0a903dd 0x51c1554333860a) (w 0x17c031800c866b 0x18e179800c80bf 0x32183c3070019 0x52c15642f185e2))) (q (q (w 0xb7c006413f827e 0x73e0e78172866f 0xb9417181b305d5 0xcee06d82c28673) (w 0x9820a0c1410551 0x8c094433d8166 0x2ec183433f8256 0x2f41074341859e)) (q (w 0xd16071815a8687 0xd1e153814b0589 0xd1c0a881490555 0xd1e0c782b08293) (w 0x3521a4c0a903e5 0x50c153434b8152 0x5441634143855a 0x320a1c143028a)))) (q (q (q (w 0x77415c42c78592 0x2cc116434d857a 0xd4606d80d2869f 0xd4e02680eb0201) (w 0x5fe0bf81810459 0x60616681b305ad 0x8b411581890439 0xd56075812a843b)) (q (w 0x7aa1abc241057d 0xd5c16040998132 0xd5e0cc822683d7 0x952136c21504d9) (w 0x72413541098212 0x72e0e581ce86b3 0x56a0d1c1a50345 0x2e412f41cf821a))) (q (q (w 0x2dc130425b84b6 0xd7610a822286b7 0x4121afc23f04a9 0x3b4097436181da) (w 0xd960cb822686c7 0x7621b3c17b02f1 0x3b411e43698332 0x8ce119824886d7)) (q (w 0x5721b6c0e70455 0x6e412b436f8122 0x88a1b8c1f904af 0x4c409643738326) (w 0x6ec024828c86eb 0x6c41668177035e 0xb44161824304b6 0x12e02581ae8377))))) (q (q (q (q (w 0x7ba1b1c0c106c5 0x6e40ea437783f6 0xdee072816086f3 0x69e12d81a70389) (w 0x6540ec437d8486 0x7140e381d486ff 0xa6a1c0c2cf0302 0x71415381cd00e6)) (q (w 0xdf40e6c381059e 0xe06076814886fb 0x1a40a443838472 0x6ba1bec18306fa) (w 0x1140d3438582ee 0xdf400682430472 0x7240ea41a78592 0xa6c1538073070f))) (q (q (w 0xb3c164818100be 0x11411c824505b2 0xb241be800d039a 0x51c161405f834e) (w 0xcb4162800d01de 0x17c1648205047a 0x2cc0fa405f86fa 0xe0c0dd40ef83da)) (q (w 0x40a0d3c2430596 0x6ee02780a10226 0xd820e6c13506dd 0x43409e42058142) (w 0x4bc12280ff00ca 0x81c11c80150252 0x5241b580ed040a 0x12c15342058586)))) (q (q (q (w 0xb340bb8181040a 0x17c0d382cf0596 0x53c16141a785a2 0x87c0528376840b) (w 0x5c40ef8235048a 0x7a202fc05f034e 0x6440eb40a583f2 0x7a60fc8372834f)) (q (w 0x30a121c0c10659 0x582079c0f3000e 0x6dc08442458232 0x30e09380c28213) (w 0x3fa196c1f70445 0x30a04cc1150132 0x30e11e82110046 0x6c402583810585))) (q (q (w 0xb34153823104b6 0x47c19682608463 0x6c408fc1b5051a 0x8c404c82c30096) (w 0x30c0ed81e905ae 0xb2c15381770326 0x84c0e282cd059e 0xb44169818b030e)) (q (w 0xb2402f8173042e 0x28c12180f28097 0x7fc0f681ef0032 0x8d411e8211049a) (w 0x61c10c804b03be 0x66164805f02e6 0x6b40d8811f0301 0x84c165819302ee)))))) (q (q (q (q (q (w 0xb4c1688019033a 0x4dc0a4404b859a 0x67c0b9405f8286 0x12e02582ce8133) (w 0x262061c0b50205 0xb240258099842e 0x64c0e9404b8032 0x7bc057826081e7)) (q (w 0x7b208fc1df03fe 0x84c0d68175065a 0x6402581df033a 0x6c408f419f8326) (w 0xb3416782cb033e 0x6b208fc2d30096 0x640ce82cd0302 0x77c08f80ef02ea))) (q (q (w 0xb2404c82cf0096 0x53c15340198032 0x26607982ca8097 0x8d2077c19904fd) (w 0x7e412840f3849a 0x6760db8250823f 0x4aa0cfc205054d 0x4440a141ad826a)) (q (w 0x3fa025c04b0586 0x97a0e9c101002a 0x5a40f141df8222 0x5e60b1817883c7) (w 0x68a0c2c1650309 0x58c1b341a382ce 0x7860b481e082c7 0x320f4c1a50465)))) (q (q (q (w 0x69411e41ed855e 0x43c14641a5846e 0x8c6009800c840b 0xb62119c21504d1) (w 0x7e411142438482 0x76e0ed822e8447 0x94603481830389 0x5f60fa817d03dd)) (q (w 0x4b20f7c1370259 0x87c10542d180c2 0xcb607680fe8417 0x75a1b0c1c903ad) (w 0x4440ad43678326 0xdbe0d8825e86d7 0x9821b9c11d02c1 0x3ac082411d823a))) (q (q (w 0xdde08a8260820b 0x85c0b9437d83fe 0xe0611f825c842f 0xe0e0cc808303ad) (w 0x4ba1c4c24104d5 0x5c410d40f181e2 0xe2e1b4827e82e3 0x46c12e827102b5)) (q (w 0xdb6100836d01ce 0x5221c6c19906c1 0xe1c14d438f826a 0xe4e037838f0723) (w 0x9741cac1a90495 0x1bc049838a872f 0xe4603783910717 0xe660d882d302ba))))) (q (q (q (q (w 0x39413f808306d1 0xb2a1cdc2cf0362 0xe6c14d42cb8326 0xe4c0b0439b871e) (w 0xb3c16983990736 0x43416143938362 0x51e09a82c5028e 0x262162c0b502bd)) (q (w 0x2660a3829b0392 0xe4c04c83910589 0x6c416782d905a6 0x1e410282c28133) (w 0xe3c14d4147829e 0x6640eb42058392 0xa6c072807304fe 0x5841538149026a))) (q (q (w 0x1ce169815d040a 0x75a161c06f03a9 0x97a165c06f0596 0xb4a135c26b047e) (w 0xb6416780730596 0xb5c0dc83908597 0xa340ad80b704c2 0x72414d8091071e)) (q (w 0xb6416980730596 0x752039c099059e 0xb1204cc2a7028e 0x60204cc099040a) (w 0x67a025c0990096 0xb0c0254099821e 0x51e16c82cf00e6 0x51c0e4838b0535)))) (q (q (q (w 0xb3c039804b05a6 0x46c16b404b85b2 0x264146804b0372 0x32025c2cf00e6) (w 0x762039c0150086 0x6e417540998372 0x8160da81d8828f 0x34a161c0650259)) (q (w 0x39412242c58062 0x27e04f80ce848b 0x11609680450251 0x892165c0410019) (w 0x85a1c5c26103ee 0x774117421782fe 0x8340c3821083bb 0x8a60cb8228830f))) (q (q (w 0x5360a8814d0551 0xbe4156807d0505 0x61c10f820c8723 0xe4e0a782e4830f) (w 0x7b219ac3350551 0x33c009801d00ce 0x8c21ccc12d01a2 0x8c606880cf003a)) (q (w 0xb6e0a7814b05b5 0x5340cf4335866a 0x4b40228230829b 0xb740a28140833f) (w 0x9cc0d582488283 0xe6e16082dd84ee 0x94a1cec067025d 0xafc07682bd03d6))))))) (q (q (q (q (q (q (w 0x8dc0d2824c84a7 0x4640898140834b 0x8de0ca81d68227 0xbda0bec17d02f1) (w 0x33a126c2fb02ee 0x63a17dc0b5015e 0x6541b0439f832e 0xe8e0e483788743)) (q (w 0x5dc0cb802d031d 0x62e0c5821a805b 0xa3c089833b02c1 0x44c0b08140831f) (w 0x5040a6828b01b6 0xcec0a7818e8677 0x63e0a680c90282 0xcde19b814f03d9))) (q (q (w 0xad219dc1b503a9 0x53c15d43938726 0x57c0a042e985d2 0x63c0388378874b) (w 0xa7409b82ed0392 0x5041d28135029e 0xde608d816080e3 0x53c175807105c9)) (q (w 0x9d2038c14106f2 0x8720c5c2730316 0x1c2139c0cf017a 0x1c60a0814d01b6) (w 0xe960a680db0281 0x2ec006809d0589 0xbc00642c5855e 0xabc16280d10062)))) (q (q (q (w 0xae4193809e858b 0x7241b8826d056e 0x4c409082b50192 0xba415f82c1020e) (w 0xde405780b904e6 0x58409a81370532 0x50403883a502be 0x4b2064c14d031e)) (q (w 0xf4014801b027a 0x37401780cd0162 0x27401880cc8037 0x58400d402981ba) (w 0x6e01480dd03da 0xa6008801501a5 0xf608180ff0596 0xcf2058c0b304b9))) (q (q (w 0x57e058824b0352 0x54c0c7c0df0285 0xdc609c82c2864f 0xaca1bcc13702b5) (w 0x46c1bc43a58366 0xea61a6822e874f 0xafa11dc23b0579 0xeae0d881b304c2)) (q (w 0xa3a0c0c181059d 0xcd21d6c2eb036e 0x44413043af8242 0x6cc0db82948763) (w 0xa5c0da831a8767 0x6e414942978766 0x4340b042938622 0xc5a1d9c0db0637))))) (q (q (q (q (w 0x8f2149c2970526 0x7c067423d83c2 0x3fc02080f4803f 0xe9415f40f58206) (w 0x9f41c68298852f 0xe3603780950122 0x58405b83ab0565 0x2fc19743a5821e)) (q (w 0x7e00f80d2817f 0x87412e81a9042d 0x2cc069421784c2 0x80410e432f816e) (w 0x6c413082928757 0x9f404682b48527 0x5a40f2407b80f6 0x1ce0b38072811b))) (q (q (w 0xe42038c07105b5 0x254122407b80f6 0xdc000803883cb 0x14c0018054806f) (w 0x14e19c81d88073 0x15618781950511 0x91613d81950541 0x9ee1d7810d027d)) (q (w 0xf2144c0110205 0x7c14481ed0016 0xebc0a4827b01a6 0xebc04d81210296) (w 0x7b20a5c1210292 0x40c07f82890082 0xa861ac82b484f7 0x52216dc37f0505)))) (q (q (q (w 0x9ec06941218242 0xc3e0c982b484f7 0x5d40bb8349056d 0x52c06d81208723) (w 0x5f40fa4121827e 0x52e0c1820e827f 0x26c067812301f9 0xaac071810d068a)) (q (w 0xe8c14540fd8242 0xc1c98035012a 0xa6416080fd00de 0xafc00f80d3026a) (w 0xd141bc82730402 0x5f607181210556 0x9f415883a10725 0x1bc0be81f5858a))) (q (q (w 0xa641bc82c101fa 0x4841558345026a 0xd841c9417d81c6 0x5f4059822d0322) (w 0xde409a82c10532 0x48415580e3068a 0xe620bec0fd00de 0x7dc12b4273817a)) (q (w 0x41c08d821d057e 0x55413981130516 0xe4c07181210556 0x1ac1af827484af) (w 0xaac08382c5012e 0xe4c15f81b90242 0x9d2139c1130516 0x25c12a823f03a2)))))) (q (q (q (q (q (w 0x46c15f81b9058a 0x44c14581070006 0x95c1c980e302aa 0xd2001c1210556) (w 0x2bc11680d30076 0x95609680bb0172 0x9cc01d805d012d 0x2e4057822d01a6)) (q (w 0x95408981210556 0x95c0aa80e30236 0xe00181210556 0x32207ec0fd02fa) (w 0xa0bec0e30636 0x484155817d021a 0xb0403781f48007 0xd1409a829906f2))) (q (q (w 0x484155817d0006 0x7ac11d41f581c6 0x7ec0f08359047e 0x2f41c9821d0756) (w 0xfc0208043025e 0x4c40be80fd03ea 0xa6407183790582 0xaac0018345026a)) (q (w 0x48c07f40438242 0x10c07ec09b019e 0x4841558003068a 0x26c01e400381c6) (w 0x2c07181cf02aa 0x5540954043800e 0x2f41d5805282fb 0xe40898379025e)))) (q (q (q (w 0x10401f80e30322 0x10c172833500de 0xe1a01cc003029e 0xde417682010672) (w 0x14e17280e30226 0xbb41008147070d 0x5f40a3c0e306f2 0xe41168053051e)) (q (w 0xc0a7829d05ca 0x1bc020803f01c6 0xcd40d68043066a 0xe6020803f0086) (w 0x38c0b0810d00e1 0x14e04d801e8087 0x38c014812105e2 0x3f400180430072))) (q (q (w 0x15c071810d068a 0x10c07180290072 0x8dc17040298006 0xbb4048829d0392) (w 0xa04172811306f2 0x10c0378335012a 0xe60718003029e 0xe40218135012d)) (q (w 0xb9202bc003066a 0xbac11681910132 0x15c1a2811b0172 0x38c04e80d30062) (w 0xe4147804300de 0x9d202bc003029e 0x8b410e819b0396 0x17412a834480e3))))) (q (q (q (q (w 0xc02180e3026a 0x15c19a80bb066e 0xb9405c814680bb 0xa3c19a804300de) (w 0xc0a7829d0072 0x19c0d081c48133 0x1c40cd826f02e6 0x8b40c4800b012e)) (q (w 0x61419a821d0456 0x8b410e8189026e 0x10c07180990456 0xcd405d83370072) (w 0x17602e800300ae 0x1c619a801d0259 0x4d40388045066d 0x38c0688057066a))) (q (q (w 0x7bc059821c80e3 0x3440678335003a 0x8b207ec0e300ba 0x3f401a803b0132) (w 0x38c02e80d100e2 0xd602b80030086 0xc021803b069d 0xd405e80d1019e)) (q (w 0x1c404b80e3066a 0x10c19a8035017a 0x26c001c0390006 0x43401480030206) (w 0xe5c1d840038006 0xe9c01ac2010053 0x53408880ed01ce 0x6fa01cc0030292)))) (q (q (q (w 0x9740d4805902fe 0x39c08881610762 0x44401c81010402 0x4aa01cc003029a) (w 0x39c0e7403b807e 0xa641d182b48087 0x544160828b057e 0x1bc04b819b0032)) (q (w 0xc18d814c8033 0x28c0f0405781ce 0x176076832d034a 0x1c6160815105b1) (w 0xa8204cc1b30569 0x54414c82bd03d6 0x56c1c781310072 0x524073837900e2))) (q (q (w 0xd6416740e38006 0xb5c14d82d50482 0xe3c098803901c6 0x5241bc807102b6) (w 0x32038c00301ce 0x64097835300d2 0x5a4115822d040e 0x1740d280a10166)) (q (w 0x53403880ed065a 0xe3c0a483790072 0xc02b80e702b6 0xc086814c8033) (w 0x6dc1c240038032 0xe604d80ce8033 0x1c606d815b0246 0x38e14c814f0539)))))))) (q (q (q (q (q (q (q (w 0xc174835704f9 0x3240a083930126 0x6d417140fd866a 0xba4140828f0652) (w 0xe4c04880930006 0xcd4064814101c6 0x66403781d6828f 0x24c0a3814f04fa)) (q (w 0xcd406480e30726 0x5f60a0800305d2 0xacc084811b057d 0x99c07e80d702b6) (w 0x53c145817d04ca 0x5040718091028e 0x42609883350192 0x4240a3c1c90725))) (q (q (w 0x5f606d815a8213 0x53c158417f8236 0x12400c418585c2 0xa2c15482bf0566) (w 0x12605e819e8033 0xcd4064806f06cd 0x4240a0800305d2 0x53c17341098726)) (q (w 0x4240c241898572 0xcdc03380f08213 0x2fc04f809d03c6 0x5040648157019e) (w 0x53419a80bd041a 0x19c0e1812c80cf 0x8540c480bd0686 0xba419a814d0426)))) (q (q (q (w 0x82a033c1410006 0x2760b4816502d6 0xc17481930725 0xe2c17540bf8282) (w 0xa3c1b481b90362 0x3f41c9814f0502 0xc174806f0122 0x56407080d700ce)) (q (w 0x50419a80c9029a 0xcd409a82c281c3 0x9b417440f18282 0x62408481410006) (w 0x5ae0e4836681fb 0x61407880e30726 0xba419a80c900de 0x3f2078c1410006))) (q (q (w 0x53419a80f1017a 0x6e412d82ea81fb 0x9a411f81d90362 0x244140828f0332) (w 0x3f40e480e30126 0xc17480c900de 0xcd403381090282 0xe341c940678726)) (q (w 0xc17483350192 0x3f6033814f0282 0x6e415f811b02b5 0x38413e839306d2) (w 0x32403781350126 0xcd40a0800305d2 0x9b2049c067029e 0xba404980e3028e))))) (q (q (q (q (w 0x62408481410006 0x53419a80f1017a 0x24c07e828a8127 0xa5a033c067029e) (w 0xab2049c0e506e6 0x386037808506f6 0x9b2049c38d0125 0x75404982ad0266)) (q (w 0x44c1c1827d01c2 0x61c05181e28127 0x304033826301da 0x88415c81210556) (w 0x50c1c6805a81c3 0x3840f680a7001e 0x44c1a981b101f6 0x48415580670516))) (q (q (w 0x68c0d58250801f 0x484155825f0496 0x7b415981b3057e 0x3b40078103009e) (w 0x19c1a981b104c6 0xae409082ab0226 0x3e15a828b0126 0x7b40608069025d)) (q (w 0xd4c0078101009e 0x24c15c811300ce 0x48415582b50516 0x20c1bd827c801f) (w 0x16e04282ad00de 0x44c15a800f03aa 0x2140ea400f8516 0xafa041c003055a)))) (q (q (q (w 0x44c15981b304d6 0xad404180858362 0x20e00182ad0266 0x24e1a9832503d9) (w 0xa2c00780830575 0x20e1b382b0801f 0x212070c2330571 0xaac05d806106ea)) (q (w 0xa6414582b50242 0x2441d24061801e 0xad403380610286 0x18600782990516) (w 0x44c09081cd0555 0x9f403d8368810b 0x6a03dc2bb056a 0xe200dc0bb000e))) (q (q (w 0x2ec03d80e381be 0x19c09082ab0286 0x1ec047801a80f7 0x98c03080850286) (w 0xa2c08981210556 0x19a00dc00f0532 0x44c09082ab0126 0x50a00dc01b0516)) (q (w 0x3c14c801b039a 0x484155828b0226 0x6e19d82b2801f 0x19a030c0ed0251) (w 0xa6409a815d021a 0x484155806f0102 0xad4007801b0286 0x6e001818e801f)))))) (q (q (q (q (q (w 0xd9203dc22904f9 0x50c06f82bb01ae 0xac2042c2b10426 0xacc0db81af0722) (w 0x44c1458105008e 0x50c09082ab0282 0xad2078c0b9057e 0x9f404382b106fe)) (q (w 0xafc07881b7058a 0xa2c0a082ad022a 0x50c09082ab0226 0x50c0a0809b0566) (w 0x292043c10d016a 0x640c240a582ee 0x61200cc0870226 0x5d40158347017e))) (q (q (w 0x6415b81f301a6 0x32408d80b902b2 0xaac0438141029a 0x92200cc0af0242) (w 0x21e0c582dd02e2 0x19c16080db06f1 0x4841558141029a 0x240f640af8032)) (q (w 0x7040964009800a 0x25a05fc1210556 0x8641d440c981ca 0x3f607482bd01e3) (w 0x98407e820302e5 0x4a405780610032 0x91c11f80450012 0xaac05f827704ea)))) (q (q (q (w 0x86a07ec2b70242 0x67c19381c30422 0x2409682ad0286 0x42609082ab008a) (w 0x4240ae80c906d5 0x9dc057816f037a 0x5ca064c019017e 0x3a415e80c901e2)) (q (w 0x8fc02280090252 0x2fc13b8275048e 0x2bc03081e3056e 0x32607e81210556) (w 0x322009c0130511 0x32609082ab06e2 0x1bc072836904f9 0xc0ae836b0576))) (q (q (w 0x5ec15a83490286 0x5cc0fe82610362 0x5e2078c0af0032 0x28c08181f1002e) (w 0x5bc10c808d03fe 0x9dc12380c901e2 0x11400480bf04ea 0xaac057801900c2)) (q (w 0x58c0f940458242 0xd2c0ff837d0022 0x11402f809b0206 0x33a05fc019015e) (w 0x17c04d80c9816e 0xea2078c0af008a 0x48415580210686 0xc8c1d440fd857a))))) (q (q (q (q (w 0xcb415e81ed01fa 0x3fc07481030082 0x484155805f0136 0x9c411f80bf056e) (w 0x2bc00c80f104ba 0x4c06a40bf808a 0x26c05f8019015e 0x116057804500be)) (q (w 0x484155832d072d 0x2fe02280af0032 0x72414c813505a1 0x48415582b5001e) (w 0x11416080f18286 0x3b412540fd83da 0x2fc04d80fc8213 0x4240e940bf815e))) (q (q (w 0xaac05f825d0352 0x11405780190242 0xad40e4800e817f 0x2dc0ad81350532) (w 0x48415580190286 0x3c05b80cc801f 0x2bc00c80130162 0x2fc12c80450582)) (q (w 0x3f606f80ce801f 0xb0407880c9017d 0x3e00781ed008a 0x3e00780b3017d) (w 0x64007835b019d 0x38205fc0af0136 0xdac0f18131030e 0xdf405980b7065a)))) (q (q (q (w 0xb0400c81210556 0x8fc00182bb008a 0x2fc0a183b103be 0x7b2007c00f015e) (w 0x640af404580d2 0x32601f812e817f 0xaac00780eb0202 0x3e05780190242)) (q (w 0xaac05780eb0739 0x5402240f18242 0x6405780ff0202 0x484155812f01e2) (w 0x334017827c8267 0x1ea06cc0d701b2 0x37403d4147805e 0x3641588147019a))) (q (q (w 0x7bc15680af0136 0xadc0fc81210556 0x29203dc00f057e 0xc8c15982b1069a) (w 0xadc03d81ed0026 0xaac078800f057e 0x2bc04d80190242 0x9f40ba839e80f7)) (q (w 0x2dc06e82b10692 0x1ec1a5809f0056 0x26c07e82bb015e 0x4cc09280af01da) (w 0x33a015c1210556 0xae203dc13d01b6 0x89c1098215041e 0x84017827d032e))))))) (q (q (q (q (q (q (w 0x7b2010c2b101b2 0x4d415680210026 0xac160801900f6 0xaac05780fd0576) (w 0xae2010c0f10242 0xd2c19182b703ba 0xac0f580e90042 0x2bc09980ed057a)) (q (w 0x26c00781210556 0x76c0c34021815e 0xaf40f581430006 0x7ac15d80e1001e) (w 0x50c02f80030582 0x3a407682bd0042 0x2bc09082ab0266 0xaea010c131001e))) (q (q (w 0x90409880030466 0xaac06f819e8057 0x50c01080090242 0xaec02fc0f10006) (w 0x1ee00782bf03f2 0x8403083a90579 0x3a409082ab015e 0x84c112409f8266)) (q (w 0x641bc80d705ba 0x2bc0108061001e 0x17c15d81210556 0x56a03dc2ad00f6) (w 0x1ec0c340a58032 0x1840f381e3013e 0x48415580af0042 0x21413e405f80be)))) (q (q (q (w 0x24106823101ba 0x484155812d01e2 0x54c1d481430042 0x78c09980e900be) (w 0x8403082bd03ce 0x2609082ab015e 0x7c414581f70339 0x40c00b804f0566)) (q (w 0x3c15f80190156 0x260578009056e 0x17e10982150735 0x3c409680090089) (w 0x76c01081210556 0x18415e812901d2 0x48415580af0042 0x8fc0e082748013))) (q (q (w 0xaf400481eb025a 0x3c057802100c2 0x7b2004c1210556 0x3fc0808015007e) (w 0x4841558023024e 0x3e00480af0032 0x7b200ac013065d 0x2bc00c801506aa)) (q (w 0x48415581430176 0x2ba00ac00f0012 0x3c09082ab06aa 0x641c0822e8043) (w 0x42c0438252807f 0xaec01f82bf03f2 0x3fc06980e90036 0x840f680a70026))))) (q (q (q (q (w 0x5419882b7069a 0x2bc00c80930516 0x23415e80bb055a 0x4841558143017a) (w 0x26c07f40158012 0x48c05780190037 0x4841558143002a 0x1cc11e40158012)) (q (w 0x3b419681010152 0x50c05d80bd002a 0x2bc00c81210556 0xa8416040158012) (w 0x4d409b823f0532 0x1cc09582390262 0xaac196800f0202 0x5405780190242))) (q (q (w 0xaac09b80be8043 0x3c09580150242 0xfe01081210556 0x484155800f0255) (w 0xacc04c811e801f 0x4dc0f580a3056e 0xaac01f82bf001e 0xc15d80af0242)) (q (w 0x3fc01082bd002a 0x9ea007c0af0032 0x28400a801901b6 0x2bc00780eb03da) (w 0x52010c1210556 0xaac0078123014a 0xac201fc0090242 0xa9c00182bb005a)))) (q (q (q (w 0x54072827d0042 0x5c0f982b70566 0x7b405080190206 0xaac057800f01d6) (w 0x3e01f80b70242 0x54001830f0575 0xac15e40178562 0x4ac09b82c100ba)) (q (w 0x8c00a80af0032 0xaac00780c10572 0x8612780090242 0xada011c0a3027d) (w 0x23400b80230446 0x3b415d812300be 0x401080c10572 0x2400a8003001e))) (q (q (w 0x93c09082ab015e 0x40c02c8050802f 0x57405b80ad0762 0x8fc058402186d6) (w 0x3fc14c82c10542 0x4c40918135026e 0x1c00b82bf0042 0x2400a800f0002)) (q (w 0x4841558019015e 0x16c08c828a8003 0x1e09a82990102 0x4dc16081c9034d) (w 0xad400381350532 0x3e0d981d48013 0x8b410082bf0566 0x4dc16081c90012)))))) (q (q (q (q (q (w 0x1c07381350532 0x1c0414009856a 0x4dc16082b50392 0x2415d81350532) (w 0x1d403c8284800f 0x560c6821e8013 0x200bc1450001 0x5b4079401982a2)) (q (w 0x752011c16902ce 0x7c01e402b86de 0xf604d80d2805b 0x8aa01fc09b01e9) (w 0x8dc1864045842e 0xb202dc1d50366 0x18a002c005014e 0x50c00b800500a6))) (q (q (w 0x37c185405386a6 0x50c1b481d9032a 0x5c180405380a6 0x1bc0a080530366) (w 0x14c00b828280a7 0x4f409540538226 0xa7c0d9838680bb 0x1bc00b83030602)) (q (w 0xbe2029c053011e 0x14e029805f802e 0x186176814f0581 0x97402c80b30205) (w 0x1d608b807384be 0x40407f80590679 0x116100804480f7 0x1ea040c20105fd)))) (q (q (q (w 0xd74040407b822e 0x7dc031825105fa 0x68c0ca82610376 0xc0c03a82f5072a) (w 0x1ec076811706a6 0x5c141814100a6 0xbc06e80d080eb 0xd4c19280630176)) (q (w 0x50403a8143022e 0xbe02f8053002e 0xa1a029c123019d 0x16e02d81d50366) (w 0x1d615282450655 0x72418e80550655 0x11202ac05b00ea 0x19c030404581ce))) (q (q (w 0x5fc06d805280b7 0x12c038801a80a7 0x16c08780190006 0x1c4167401b805e) (w 0xc02017c10f0032 0x1ac095400f801e 0x70402e406180da 0x6ac084405d80c2)) (q (w 0x1bc08b802a80c3 0x6c0a08061038e 0xac00b800e8057 0x17400d81c700de) (w 0x43c039400f8036 0x254037806100aa 0x3c02d801b0122 0x16419e80548057))))) (q (q (q (q (w 0x43c015810101fe 0x3c048809500b6 0xae02f800f80de 0xd02017c02f0725) (w 0xe4c1a981bb0032 0xbc097812b02aa 0x6c007802b0382 0x6e06e803c801f)) (q (w 0xae04d80c301a5 0x71401282090189 0x9d4095827703d2 0xdc40e8813900ca) (w 0x5940c1800c804b 0x4b40608086805f 0xcfc0e9800c807b 0xf6034803c80ab))) (q (q (w 0xd4c09b804f0041 0x5ac1844021821e 0x17618983190546 0x12a02fc0ad0205) (w 0xde4030c0190006 0x6402540658226 0x57409b805700cf 0x17a02bc1490226)) (q (w 0x15407680870042 0x6400182c90096 0xd4c032805702ae 0x50c089814d0292) (w 0x11618280448043 0xc5c1b183890629 0xccc02281c900d2 0x3c15183190622)))) (q (q (q (w 0xd4c0dd80e702c2 0x4dc098810f039a 0x52c00a8026808b 0x27400680690182) (w 0xd4c0178137008a 0xda200ac1bb021e 0x6413f82d30302 0x9c01e8306804f)) (q (w 0x3c02e8310804f 0x40c02c811d004e 0x39c05b80ad065a 0x540ae815b00de) (w 0xdc0a48353039a 0x53408781bb03ca 0xa42007c1430042 0xa2a00ac07f00f2))) (q (q (w 0xa2a010c07f0116 0x9e2013c07d0112 0x9e013827d00f2 0xde2017c10d0069) (w 0x10401d403580be 0xbe1b6802e806f 0x8d2014c1110051 0x2dc014403b82ce)) (q (w 0x5401082ac8053 0xf605a80d28043 0xad2020c24305a9 0x2601382950012) (w 0x9e04d82fb0205 0x26c1bb80b7003d 0xee0b4803a808b 0x50c0a0803d01fd))))))))) (q (q (q (q (q (w 0xa0c149837e807b 0xc9400d832f0042 0xbcc01e80f90596 0x2ec17a82f90282) (w 0x50c09082ef01aa 0x6e0a081430056 0x2ec006803105b5 0xbd409082ef05e6)) (q (w 0xa4401081b5004e 0xbbc08181050226 0xbe40a081430242 0x322013c01b05ee) (w 0xd24126402b81d6 0x114180403182ea 0xc40d781b10366 0x33c0158063016e))) (q (q (w 0x5040a1812105de 0x11c17a82f705f2 0xae013801b0022 0x6d405c8031035d) (w 0x34016804d0522 0x4401580bb0196 0xbcc00d8027008e 0x5040a1812105de)) (q (w 0x26c17a82f705f2 0x3600b81410286 0xaca00bc10d02f9 0xb200dc2e3029e) (w 0x9e04d80db021a 0x12a00ac01505f1 0x7ba003c00702a2 0x39418f8033003a)))) (q (q (q (w 0x1c0ad401d874e 0xbc07c801d0052 0x3ec02980ed0022 0x3c0284007801a) (w 0xd44006401181d6 0x1c07d8011003b 0x4c07d801c800f 0x52008c0f9000e)) (q (w 0x8414a82b500ee 0x26037800906f6 0xb4c07280ef0409 0x50c017804b06f2) (w 0x64167828d059a 0x13c004801101da 0x40a003c0f9000e 0x57a004c007022a))) (q (q (w 0x26076800901ee 0x3940038025012d 0x3c0ae815b006a 0x1e09b8017021a) (w 0x1c00c80170095 0x1041ac400f8086 0xb64167829b05ae 0x4c400380ed0032)) (q (w 0x4609180e3026a 0x4403380db0071 0x24003800f0246 0x641634007800e) (w 0x74c080833f006e 0x4dc0304009800e 0x1c07f809b0012 0xc840634007821a))))) (q (q (q (w 0x43400f80cf005a 0x1c004c0db0136 0xfc01d802c801f 0x9c406d809b021a) (w 0x1c00780170023 0xfc011802c801f 0x3c06d809b021a 0x244028400f800e)) (q (w 0x4ec00281030016 0x26c00480270022 0x3c088801701b6 0x522002c0070766) (w 0x32002c005000e 0x1419a40038006 0xd7c0c54007801a 0xc09b815b020e))) (q (w 0x46c0a783ad05d6 0x1409b815b0036 0x46409b80490002 0xaba000c13702b6) (w 0x400282df029e 0x140a6400181b6 0x1c02d800d0002 0xd000a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1779136 : (runProg 5 (evenMask 217) (s1779136,get4 s1779136 0) p1779136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h84 h86 h90 h95 h109 h111 h125 h128 h136
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u65 := Z2
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have good : Claims4 f s1779136 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u84 Z2691 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z790,Z3901,Z790,Z790⟩,⟨(R (R Z1390 u95 95) u123 123),Z4077,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u98 Z1839 98)⟩,⟨⟨(R u65 Z233 65),Z2859,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z951 84),(R Z3949 u103 103),(R u84 Z951 84),(R u84 Z951 84)⟩,Z1447,(R u109 Z2097 109)⟩,⟨⟨(R u65 Z446 65),Z2966,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1069,(R Z3980 u79 79),Z1069,Z1069⟩,(R u63 (R u31 Z1560 31) 63),(R u111 (R u109 Z2306 109) 111)⟩,⟨⟨Z652,(R (R Z3122 u123 123) u128 128),Z652,Z652⟩,⟨Z1216,(R Z4038 u103 103),Z1216,Z1216⟩,(R (R Z1657 u95 95) u128 128),(R (R Z2537 u81 81) u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2736,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z795,Z3917,Z795,Z795⟩,⟨Z1404,(R (R Z4103 u103 103) u107 107),Z1404,Z1404⟩,(R u98 Z1943 98)⟩,⟨⟨Z275,(R (R (R Z2884 u55 55) u64 64) u184 184),Z275,Z275⟩,⟨Z961,(R Z3964 u79 79),Z961,Z961⟩,(R (R Z1495 u95 95) u125 125),(R u98 Z2157 98)⟩,⟨⟨Z522,(R (R Z3015 u90 90) u114 114),Z522,Z522⟩,⟨Z1129,Z4021,Z1129,Z1129⟩,(R u63 (R u31 Z1568 31) 63),Z2345⟩,⟨⟨(R u109 Z664 109),(R (R (R Z3199 u61 61) u64 64) u190 190),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1235,Z4046,Z1235,Z1235⟩,(R u98 (R u65 Z1695 65) 98),(R (R (R Z2615 u55 55) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z2752 u119 119) u125 125),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z815,Z3925,Z815,Z815⟩,⟨Z1427,(R (R Z4115 u107 107) u112 112),Z1427,Z1427⟩,Z2011⟩,⟨⟨Z332,Z2947,Z332,Z332⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R Z3969 u79 79) u103 103),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,Z1500,Z2223⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R (R (R Z3092 u59 59) u64 64) u188 188),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,⟨(R (R Z1179 u95 95) u119 119),Z4028,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,(R u63 (R u31 Z1573 31) 63),(R u109 Z2365 109)⟩,⟨⟨Z778,Z3221,Z778,Z778⟩,⟨Z1280,Z4052,Z1280,Z1280⟩,(R u98 Z1739 98),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2787,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z917,(R Z3940 u79 79),Z917,Z917⟩,⟨(R u84 Z1437 84),(R Z4123 u107 107),(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2031⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z2961 u123 123) u125 125),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R Z3976 u79 79),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,Z1536,Z2242⟩,⟨⟨Z598,Z3111,Z598,Z598⟩,⟨Z1202,Z4033,Z1202,Z1202⟩,Z1649,(R (R (R Z2460 u47 47) u64 64) u176 176)⟩,⟨⟨Z784,Z3895,Z784,Z784⟩,⟨Z1370,(R Z4070 u112 112),Z1370,Z1370⟩,(R (R Z1794 u103 103) u107 107),Z2652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u84 Z2693 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z792,Z3903,Z792,Z792⟩,⟨(R (R Z1392 u95 95) u123 123),Z4078,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R u109 Z1898 109)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z2880 u55 55) u64 64) u184 184),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u84 Z952 84),(R Z3950 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,Z1478,(R Z2114 u107 107)⟩,⟨⟨(R u65 Z447 65),Z2994,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z4017,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,(R u63 (R u31 Z1562 31) 63),(R u111 (R u109 Z2317 109) 111)⟩,⟨⟨(R u109 Z653 109),Z3177,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1217,(R Z4039 u107 107),Z1217,Z1217⟩,(R u98 (R u65 Z1689 65) 98),(R (R Z2538 u81 81) u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z2747 u119 119) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z796,(R Z3919 u79 79),Z796,Z796⟩,⟨Z1413,(R Z4110 u103 103),Z1413,Z1413⟩,(R u98 Z1948 98)⟩,⟨⟨Z300,(R (R Z2907 u119 119) u128 128),Z300,Z300⟩,⟨Z963,(R Z3965 u79 79),Z963,Z963⟩,(R (R Z1496 u95 95) u125 125),(R u98 Z2160 98)⟩,⟨⟨Z531,(R (R Z3016 u90 90) u114 114),Z531,Z531⟩,⟨Z1158,(R Z4022 u103 103),Z1158,Z1158⟩,(R u63 (R u31 Z1569 31) 63),(R u109 Z2361 109)⟩,⟨⟨Z701,(R (R (R Z3200 u61 61) u64 64) u190 190),Z701,Z701⟩,⟨Z1273,Z4048,Z1273,Z1273⟩,(R u98 Z1731 98),(R (R (R Z2620 u55 55) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2753,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z817,(R Z3929 u107 107),Z817,Z817⟩,⟨(R u84 Z1428 84),(R Z4120 u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2019⟩,⟨⟨(R Z347 u79 79),Z2948,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z3970 u79 79) u107 107),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,Z1516,Z2229⟩,⟨⟨(R (R Z561 u79 79) u107 107),(R (R (R Z3093 u59 59) u64 64) u188 188),(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,⟨(R (R Z1180 u95 95) u119 119),Z4030,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,Z1606,(R (R (R Z2456 u47 47) u64 64) u176 176)⟩,⟨⟨Z781,(R (R Z3225 u125 125) u128 128),Z781,Z781⟩,⟨(R (R Z1282 u81 81) u90 90),Z4066,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2645 u119 119) u123 123)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z2802 u86 86) u114 114),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z948 84),Z3943,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u84 Z1438 84),(R Z4139 u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2056⟩,⟨⟨Z388,(R Z2963 u125 125),Z388,Z388⟩,⟨Z1063,(R Z3977 u79 79),Z1063,Z1063⟩,(R (R Z1551 u86 86) u90 90),Z2265⟩,⟨⟨Z616,(R (R Z3118 u123 123) u128 128),Z616,Z616⟩,⟨(R u84 Z1213 84),Z4034,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R Z1654 u95 95) u128 128),Z2488⟩,⟨⟨Z785,Z3896,Z785,Z785⟩,⟨Z1381,Z4073,Z1381,Z1381⟩,(R u98 Z1827 98),(R u84 Z2680 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2732,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z793,(R Z3909 u112 112),Z793,Z793⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z4082 u107 107),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,(R Z1901 u103 103)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z2881 u55 55) u64 64) u184 184),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z953 84),Z3959,(R u84 Z953 84),(R u84 Z953 84)⟩,Z1479,(R u98 Z2151 98)⟩,⟨⟨(R u65 Z449 65),Z2997,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z4018,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,(R u63 (R u31 Z1563 31) 63),(R (R u109 Z2327 109) u125 125)⟩,⟨⟨(R u109 Z654 109),Z3196,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R u84 Z1225 84),(R Z4041 u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u98 (R u65 Z1692 65) 98),(R (R Z2539 u81 81) u114 114)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z2748 u119 119) u125 125),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z797,Z3922,Z797,Z797⟩,⟨(R u84 Z1425 84),(R Z4112 u103 103),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u98 Z1950 98)⟩,⟨⟨Z310,(R (R Z2910 u119 119) u128 128),Z310,Z310⟩,⟨(R u84 (R u82 Z997 82) 84),(R Z3966 u79 79),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,(R (R Z1497 u95 95) u125 125),(R (R (R Z2191 u47 47) u59 59) u171 171)⟩,⟨⟨Z541,(R (R Z3017 u90 90) u114 114),Z541,Z541⟩,⟨(R Z1176 u95 95),(R Z4023 u107 107),(R Z1176 u95 95),(R Z1176 u95 95)⟩,(R u63 (R u31 Z1571 31) 63),(R u109 Z2362 109)⟩,⟨⟨Z713,(R (R (R Z3201 u61 61) u64 64) u190 190),Z713,Z713⟩,⟨Z1274,Z4049,Z1274,Z1274⟩,(R u98 Z1732 98),(R (R Z2641 u119 119) u123 123)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2755,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z820,(R Z3931 u112 112),Z820,Z820⟩,⟨(R u84 Z1429 84),(R Z4121 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2020⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z2959 u123 123) u125 125),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z3972 u79 79) u112 112),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,Z1529,Z2230⟩,⟨⟨(R (R Z563 u79 79) u107 107),(R (R (R Z3094 u59 59) u64 64) u188 188),(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,⟨(R (R Z1181 u95 95) u119 119),Z4031,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,Z1644,(R (R (R Z2458 u47 47) u64 64) u176 176)⟩,⟨⟨Z782,(R (R Z3226 u125 125) u128 128),Z782,Z782⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z4067 u103 103),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,Z1746,(R (R Z2646 u119 119) u123 123)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z2804 u86 86) u114 114),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z949 84),Z3944,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1439,Z4167,Z1439,Z1439⟩,Z2064⟩,⟨⟨Z400,(R (R Z2964 u123 123) u125 125),Z400,Z400⟩,⟨Z1064,(R Z3978 u79 79),Z1064,Z1064⟩,(R (R Z1552 u86 86) u90 90),Z2269⟩,⟨⟨Z650,(R (R Z3119 u123 123) u128 128),Z650,Z650⟩,⟨(R u84 Z1214 84),Z4035,(R u84 Z1214 84),(R u84 Z1214 84)⟩,(R (R Z1655 u95 95) u128 128),Z2499⟩,⟨⟨Z786,(R Z3897 u79 79),Z786,Z786⟩,⟨(R Z1388 u95 95),Z4074,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u98 Z1828 98),Z2681⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z794,Z3916,Z794,Z794⟩,⟨Z1394,(R Z4086 u112 112),Z1394,Z1394⟩,(R u98 Z1937 98)⟩,⟨⟨Z244,(R (R (R Z2883 u55 55) u64 64) u184 184),Z244,Z244⟩,⟨Z960,(R Z3963 u79 79),Z960,Z960⟩,Z1490,(R u98 Z2154 98)⟩,⟨⟨Z512,Z3003,Z512,Z512⟩,⟨(R (R Z1074 u81 81) u86 86),Z4019,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,(R u63 (R u31 Z1566 31) 63),Z2329⟩,⟨⟨(R u109 Z663 109),Z3197,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u84 Z1226 84),Z4045,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u98 (R u65 Z1694 65) 98),Z2594⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z2750 u119 119) u125 125),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z814,Z3923,Z814,Z814⟩,⟨Z1426,(R Z4113 u103 103),Z1426,Z1426⟩,(R (R (R Z1983 u47 47) u55 55) u167 167)⟩,⟨⟨Z329,(R (R (R Z2934 u59 59) u61 61) u185 185),Z329,Z329⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z3968 u79 79),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,(R (R Z1499 u95 95) u125 125),(R (R (R Z2195 u47 47) u59 59) u171 171)⟩,⟨⟨Z546,Z3071,Z546,Z546⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z4025 u112 112),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,(R u63 (R u31 Z1572 31) 63),(R u109 Z2363 109)⟩,⟨⟨Z777,Z3220,Z777,Z777⟩,⟨Z1277,Z4050,Z1277,Z1277⟩,(R u98 Z1735 98),(R (R Z2642 u119 119) u123 123)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2782,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z825 u79 79) u112 112),Z3938,(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨Z1430,(R Z4122 u107 107),Z1430,Z1430⟩,Z2021⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z2960 u123 123) u125 125),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u84 (R u82 Z1009 82) 84),(R Z3975 u79 79),(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,Z1530,Z2233⟩,⟨⟨(R (R Z564 u79 79) u107 107),(R (R (R Z3096 u59 59) u64 64) u188 188),(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,⟨Z1182,Z4032,Z1182,Z1182⟩,Z1646,(R (R (R Z2459 u47 47) u64 64) u176 176)⟩,⟨⟨Z783,(R (R Z3227 u125 125) u128 128),Z783,Z783⟩,⟨Z1369,(R Z4068 u107 107),Z1369,Z1369⟩,Z1763,Z2647⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z2805 u86 86) u114 114),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z950 84),Z3946,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u84 Z1440 84),(R u109 Z2096 109)⟩,⟨⟨(R u65 Z443 65),Z2965,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1065,(R Z3979 u79 79),Z1065,Z1065⟩,(R u63 (R u31 Z1557 31) 63),(R (R Z2271 u107 107) u112 112)⟩,⟨⟨(R u109 Z651 109),(R (R Z3120 u123 123) u128 128),(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R u84 Z1215 84),Z4037,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R Z1656 u95 95) u128 128),Z2525⟩,⟨⟨Z787,Z3900,Z787,Z787⟩,⟨(R (R Z1389 u95 95) u123 123),Z4075,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R u98 Z1836 98),(R u84 Z2682 84)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1779136 ok1779136)
