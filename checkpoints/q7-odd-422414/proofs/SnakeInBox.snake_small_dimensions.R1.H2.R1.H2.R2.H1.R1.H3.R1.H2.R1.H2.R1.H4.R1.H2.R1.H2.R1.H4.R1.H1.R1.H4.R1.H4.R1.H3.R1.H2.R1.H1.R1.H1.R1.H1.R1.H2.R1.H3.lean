import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2576334 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 133053792796736) (lf 155655) (lf 155655)) (lf 32438747488267) (lf 6241787981) (lf 7986798647)) (node (node (lf 9664848010) (lf 16912449637) (lf 9664848010) (lf 9664848010)) (lf 1482805) (lf 972895731106496662) (lf 3178789)) (node (lf 119307817394325) (lf 4501284810151336230938) (lf 139103053717661) (lf 105563317338136)) (node (lf 106113677893785) (lf 106115288670369) (lf 549498535348551754) (lf 835619))) (node (node (node (lf 11208302727) (lf 16241279043) (lf 11208302727) (lf 11208302727)) (lf 15906218155) (lf 44535523123217) (lf 136904768684216)) (node (lf 1204243) (lf 1499191) (lf 123709622509781) (lf 3260741)) (node (lf 50029859659787) (lf 33539064438813) (lf 1843297) (lf 102265050841116)) (node (lf 1368227) (lf 696397) (lf 1908945) (lf 14362001454))) (node (node (node (lf 110512261177481) (lf 14362034262) (lf 110512261177481) (lf 110512261177481)) (lf 26941189333009) (lf 63228026183699) (lf 4722929499900524331068)) (node (lf 86321931657363) (lf 66524816023607) (lf 9150593986187843240136) (lf 3309941)) (node (lf 121508719763613) (lf 139100906021037) (lf 1859683) (lf 12214255646)) (node (lf 30239724216359) (lf 56630687948871) (lf 134706483585203) (lf 123157516910646))) (node (node (node (lf 42333143965709) (lf 16912449626) (lf 42333143965709) (lf 42333143965709)) (lf 63225610002451) (lf 14832804051) (lf 1007711)) (node (lf 118209782161559) (lf 101717107875993) (lf 68725718605909) (lf 9664315408)) (node (lf 35736342749209) (lf 4228341815) (lf 531481937547378758) (lf 1335342)) (node (lf 7046897705) (lf 15638077641) (lf 139104664576213) (lf 15369453626)))) (node (node (node (node (lf 1204359) (lf 1597518) (lf 1204359) (lf 1204359)) (lf 102815948431499) (lf 15906513101) (lf 66528305946681)) (node (node (lf 44531361882121) (lf 16643981414) (lf 44531361882121) (lf 44531361882121)) (lf 4094107701) (lf 1777753) (lf 3309861)) (node (lf 6789122479188201341064) (lf 103916399583387) (lf 1135030266232471708) (lf 10201284632)) (node (lf 123708011454621) (lf 106115489988768) (lf 1941613) (lf 16241279011))) (node (node (node (lf 13355835527) (lf 16912449603) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 15101206733) (lf 8389615707)) (node (lf 5570453523) (lf 4353710855362368028694) (lf 136904298930391) (lf 3342667)) (node (lf 85772310036618) (lf 68723839311925) (lf 4722803383716721393696) (lf 117658213859356)) (node (lf 10773348927599370633250) (lf 1745091) (lf 15906709681) (lf 835630))) (node (node (node (lf 1138699) (lf 14362132566) (lf 1138699) (lf 1138699)) (lf 12953460909) (lf 133605092909203) (lf 139104664395965)) (node (lf 954862087519248530) (lf 66524279119897) (lf 67626206978131) (lf 3219847)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 860261) (lf 1597470)) (node (lf 56628003266567) (lf 98531217785703672605851654) (lf 1099011914909499570) (lf 12214681654))) (node (node (node (lf 95118293082253) (lf 15033253984) (lf 95118293082253) (lf 95118293082253)) (lf 102816619602099) (lf 16443482325) (lf 576527830432333886)) (node (lf 963853893275631750) (lf 136902151184565) (lf 68725718605853) (lf 15369109520)) (node (lf 53330676293663) (lf 4228309023) (lf 1908841) (lf 12483584058)) (node (lf 15637749927) (lf 15638012041) (lf 9298276040563618513076) (lf 136351925076026)))) (node (node (node (node (lf 1335435) (lf 1597530) (lf 1335435) (lf 1335435)) (lf 3288703019) (lf 8707854109071898132620) (lf 4722911483302723125304)) (node (node (lf 114910844559501) (lf 16912449642) (lf 114910844559501) (lf 114910844559501)) (lf 12416622771) (lf 66526426882121) (lf 3162419)) (node (lf 7969822190145161576584) (lf 103366643761306) (lf 6510338135) (lf 10201415704)) (node (lf 123708011454609) (lf 614467) (lf 16980484301) (lf 16912449571))) (node (node (node (lf 13745036271623) (lf 15033172046) (lf 13745036271623) (lf 13745036271623)) (lf 279249568330498086) (lf 123709085524113) (lf 8255332411)) (node (lf 12013723795) (lf 828762948696850582) (lf 136903762043033) (lf 3318163)) (node (lf 1286173) (lf 95509714816837451367415836) (lf 123709890961569) (lf 10469818396)) (node (lf 1417385) (lf 1745101) (lf 67627817787443) (lf 16912449582))) (node (node (node (lf 11476770955) (lf 138552827412566) (lf 11476770955) (lf 11476770955)) (lf 11879653521) (lf 1089988771729391762) (lf 139104597278908)) (node (lf 47830836387863) (lf 66524279021593) (lf 4501428942933745877018) (lf 85771570872336)) (node (lf 8117414157133615890572) (lf 139100905906333) (lf 1908965) (lf 15033171998)) (node (lf 100616656707719) (lf 7047028807) (lf 68727329415221) (lf 105565599039546))) (node (node (node (lf 918828892453707914) (lf 835685) (lf 918828892453707914) (lf 918828892453707914)) (lf 102816619585683) (lf 4353854988144777773126) (lf 8658034785)) (node (lf 3246879176145877778452) (lf 136902151184537) (lf 53332555702301) (lf 136349106503696)) (node (lf 35736342732817) (lf 2398355985748246003744) (lf 13282196222757233557544) (lf 639011)) (node (lf 12416524425) (lf 58829174300683) (lf 8121147507) (lf 12885540928)))) (node (node (node (node (lf 873787397950750854) (lf 835651) (lf 873787397950750854) (lf 873787397950750854)) (lf 7315365933) (lf 423381800648753166) (lf 136904835801273)) (node (lf 7674638247921714299016) (lf 12685090997) (lf 66526426865689) (lf 3277117)) (node (lf 50029859676187) (lf 35738222026781) (lf 6376087583) (lf 10469228572)) (node (lf 319523) (lf 1663171) (lf 1135037413527748780) (lf 12885426222))) (node (node (node (lf 92919001325703) (lf 868430) (lf 92919001325703) (lf 92919001325703)) (lf 1450033) (lf 1728595) (lf 2072701)) (node (lf 14161436819) (lf 100617260679318) (lf 136904298930377) (lf 3244397)) (node (lf 3394471143134332141580) (lf 139101174472891) (lf 123709823844512) (lf 138548935098396)) (node (lf 1876141) (lf 1630279) (lf 4501537042520553046098) (lf 13087719478))) (node (node (node (lf 13624369291) (lf 835674) (lf 13624369291) (lf 13624369291)) (lf 32439284441139) (lf 5704933397) (lf 1056887)) (node (lf 100615582834835) (lf 136901614297269) (lf 53332555817045) (lf 100065222246416)) (node (lf 18144022470673) (lf 4362592315) (lf 57731273252903) (lf 868382)) (node (lf 3288670247) (lf 14564270279) (lf 112434676543674628493180980) (lf 117660227125306))) (node (node (node (lf 43432789811215) (lf 16241279077) (lf 43432789811215) (lf 43432789811215)) (lf 6863008549520194945170) (lf 4353854987594686316566) (lf 3162371)) (node (lf 101715631349911) (lf 9150418326558640242840) (lf 123709890928797) (lf 10939990040)) (node (lf 53328528744465) (lf 4722659250934043246624) (lf 136904835670185) (lf 737315)) (node (lf 1400875) (lf 13624688778) (lf 7986896999) (lf 12885729344))))) (node (node (node (node (node (lf 155659) (lf 136352327729216) (lf 155659) (lf 155659)) (lf 58827831894059) (lf 7315529805) (lf 7986667575)) (node (node (lf 9664848006) (lf 16913309820) (lf 9664848006) (lf 9664848006)) (lf 3825639475) (lf 118761685926038) (lf 3195173)) (node (lf 101715094446217) (lf 4501284810151336165402) (lf 139103053652125) (lf 13087473688)) (node (lf 123705863938201) (lf 869298094524989600) (lf 549498535348551722) (lf 1335398))) (node (node (node (lf 13355786375) (lf 16241942642) (lf 13355786375) (lf 13355786375)) (lf 12685025453) (lf 53331750412305) (lf 1121530463204868280)) (node (lf 3422724115) (lf 65424767508519) (lf 136903762043093) (lf 3293509)) (node (lf 50031738740763) (lf 68723570860077) (lf 70925010313297) (lf 105563585773596)) (node (lf 1400995) (lf 11953940565911115726914) (lf 1908913) (lf 737326))) (node (node (node (lf 900803498022609030) (lf 123159664394326) (lf 900803498022609030) (lf 900803498022609030)) (lf 35737416622097) (lf 102158438002440724053245970) (lf 4612235521360850026556)) (node (lf 117108257235091) (lf 31339772715033) (lf 8265118743802991411352) (lf 3342709)) (node (lf 103914386137229) (lf 139100906021021) (lf 63229100089443) (lf 12482723870)) (node (lf 56628003282983) (lf 47834057990151) (lf 134156727894226) (lf 12214640694))) (node (node (node (lf 86321394720907) (lf 15033213024) (lf 86321394720907) (lf 86321394720907)) (lf 63225878437907) (lf 16443416787) (lf 1007679)) (node (lf 118209782145171) (lf 136901614297257) (lf 51133398294557) (lf 117657408552976)) (node (lf 53328528793625) (lf 4228341807) (lf 531481937547378726) (lf 12214255651)) (node (lf 11879653543) (lf 14027399305) (lf 139104664576181) (lf 12483084346)))) (node (node (node (node (lf 1335431) (lf 14362001475) (lf 1335431) (lf 1335431)) (lf 102266125508770) (lf 14027432077) (lf 4722911483303528562744)) (node (node (lf 97316511015053) (lf 16912449638) (lf 97316511015053) (lf 97316511015053)) (lf 7852204085) (lf 66526426882133) (lf 3326245)) (node (lf 7969714099905612644488) (lf 102816351084699) (lf 1135030266232406172) (lf 123155503644696)) (node (lf 106113677861009) (lf 106115221553312) (lf 68726792478765) (lf 16241680498))) (node (node (node (lf 11208417415) (lf 16913031292) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 123709085556881) (lf 8389615675)) (node (lf 10403094675) (lf 4353710854812276670486) (lf 123709622509721) (lf 3162451)) (node (lf 102265051635858) (lf 35738221912093) (lf 4722803383716721328160) (lf 10469720092)) (node (lf 1384611) (lf 1679561) (lf 15906513073) (lf 868398))) (node (node (node (lf 2730307288387953983499) (lf 14362165334) (lf 2730307288387953983499) (lf 2730307288387953983499)) (lf 11879686289) (lf 1089988771796639938) (lf 139104127525053)) (node (lf 1237015) (lf 35737953443865) (lf 67626072694859) (lf 3277185)) (node (lf 8117288054694580748428) (lf 139101174472877) (lf 893029) (lf 639006)) (node (lf 56628540137479) (lf 118210990497927) (lf 133605831098546) (lf 133053121708086))) (node (node (node (lf 112710479126669) (lf 133055940280416) (lf 112710479126669) (lf 112710479126669)) (lf 133602945179827) (lf 14832803989) (lf 8658067577)) (node (lf 963870385950048390) (lf 136901614280857) (lf 68725987057749) (lf 9664512016)) (node (lf 18143888220177) (lf 4228243487) (lf 66527500755017) (lf 12885426211)) (node (lf 12416589993) (lf 8560262142083443769480) (lf 9150688575524852891828) (lf 138550948364346)))) (node (node (node (node (lf 1597579) (lf 15033172035) (lf 1597579) (lf 1597579)) (lf 4094009387) (lf 423382350740144198) (lf 136905641238745)) (node (node (lf 114910844690577) (lf 136355683172466) (lf 114910844690577) (lf 114910844690577)) (lf 12685058227) (lf 48934106505241) (lf 3277107)) (node (lf 7969822190145161560200) (lf 102816283967642) (lf 6510338079) (lf 133051108442136)) (node (lf 864779649611399312) (lf 680003) (lf 16980484269) (lf 16912769148))) (node (node (node (lf 22541666230281) (lf 827470) (lf 22541666230281) (lf 22541666230281)) (lf 279249568330498062) (lf 14027399313) (lf 8255266907)) (node (lf 14161207443) (lf 101167352135846) (lf 136904298930389) (lf 3211625)) (node (lf 2213753419977885646860) (lf 106115557187765) (lf 123709890896033) (lf 10469851164)) (node (lf 1482921) (lf 1876173) (lf 64329148424243) (lf 102266795671606))) (node (node (node (lf 10403045515) (lf 15033172058) (lf 10403045515) (lf 10403045515)) (lf 12953460881) (lf 1744981) (lf 139104060407996)) (node (lf 47832447000599) (lf 94300641405253634983526424) (lf 4501428942933745811482) (lf 9663922192)) (node (lf 18144022454287) (lf 9298023808194401697964) (lf 1941733) (lf 827422)) (node (lf 92370185240710) (lf 5973352521) (lf 68727597867093) (lf 12482797626))) (node (node (node (lf 918828892453732493) (lf 1876070) (lf 918828892453732493) (lf 918828892453732493)) (lf 133603213631667) (lf 3468384250458863616022) (lf 8658034753)) (node (lf 3246879176145877778440) (lf 136901614182553) (lf 68725987057693) (lf 138548129792016)) (node (lf 53328528777233) (lf 4722659250934311747632) (lf 16712016073) (lf 1335374)) (node (lf 15637881001) (lf 58829979607051) (lf 8121147495) (lf 117660629778496)))) (node (node (node (node (lf 1105927) (lf 1597542) (lf 1105927) (lf 1105927)) (lf 7315234829) (lf 1712209) (lf 136905574121688)) (node (lf 7674638256168252850316) (lf 12416622741) (lf 53332287234073) (lf 3350935)) (node (lf 50029725442067) (lf 68723839311931) (lf 6376054863) (lf 10940022812)) (node (lf 352291) (lf 1728707) (lf 1941737) (lf 548910))) (node (node (node (lf 110511187370119) (lf 16241279054) (lf 110511187370119) (lf 110511187370119)) (lf 35737416622125) (lf 50033618231379) (lf 4722929499901061333084)) (node (lf 7748434236364146507923) (lf 1515577) (lf 123709622395033) (lf 3309933)) (node (lf 121506840682651) (lf 103916399665309) (lf 123709823778976) (lf 286750)) (node (lf 1876149) (lf 47834058006599) (lf 4501537042520553046066) (lf 12214452278))) (node (node (node (lf 7453250302387237781643) (lf 868442) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225610018867) (lf 7852466261) (lf 1056863)) (node (lf 118207768879251) (lf 106115288719529) (lf 53332555817037) (lf 102264245534736)) (node (lf 35736342749213) (lf 4362592311) (lf 65427854876743) (lf 16241279006)) (node (lf 3825541159) (lf 15638012103) (lf 139104933028083) (lf 12482986042))) (node (node (node (lf 43433863553039) (lf 16242221170) (lf 43433863553039) (lf 43433863553039)) (lf 8929061901273753084066) (lf 119311441748119) (lf 3187075)) (node (lf 119307817394327) (lf 9150449853405299277976) (lf 139103322218701) (lf 10200924184)) (node (lf 53330676293657) (lf 106115557171377) (lf 1117020815994978472) (lf 1335386)) (node (lf 32438747504683) (lf 1679437) (lf 7986896983) (lf 15369502784))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138551351017536) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827026554891) (lf 7315628109) (lf 2039929)) (node (node (lf 9597698182) (lf 868454) (lf 9597698182) (lf 9597698182)) (lf 4094074931) (lf 118761685827734) (lf 3227941)) (node (lf 119309428007061) (lf 4501284809600976371738) (lf 1135030266232471756) (lf 10201186328)) (node (lf 106113677893777) (lf 106115490054320) (lf 549498535348355114) (lf 868387))) (node (node (node (lf 10134610055) (lf 16643981379) (lf 10134610055) (lf 10134610055)) (lf 11879686285) (lf 53331750395921) (lf 8389615731)) (node (lf 5570207763) (lf 4353710855362368127014) (lf 119311441764505) (lf 3342661)) (node (lf 102814874558611) (lf 68723570860061) (lf 4722803383716721393744) (lf 13087506460)) (node (lf 1466531) (lf 1646787) (lf 1712305) (lf 15033172014))) (node (node (node (lf 900812294115631238) (lf 14362124374) (lf 900812294115631238) (lf 900812294115631238)) (lf 11215908654132547092496) (lf 133605092925651) (lf 139104664527069)) (node (lf 99516339658901) (lf 66524279136281) (lf 9150562459341049888920) (lf 3252619)) (node (lf 121506572181645) (lf 106115557138589) (lf 125359560868002) (lf 12885426206)) (node (lf 30239724199943) (lf 56630151012359) (lf 134156727894194) (lf 15369420854))) (node (node (node (lf 95117487743115) (lf 15369764960) (lf 95117487743115) (lf 95117487743115)) (lf 92487031301390908245950482) (lf 14832836821) (lf 974911)) (node (lf 118209782145159) (lf 136901614297241) (lf 68725718605901) (lf 9664413712)) (node (lf 35736342749201) (lf 4228341791) (lf 531481937547149350) (lf 12215148598)) (node (lf 12416524455) (lf 15638143177) (lf 139104933028053) (lf 12483117114)))) (node (node (node (node (lf 1597575) (lf 14362894422) (lf 1597575) (lf 1597575)) (lf 94569476931722) (lf 15906611405) (lf 4722911483303528431672)) (node (node (lf 114910844559503) (lf 16241279082) (lf 114910844559503) (lf 114910844559503)) (lf 4094074901) (lf 66526963769431) (lf 3211559)) (node (lf 7969822190145161576596) (lf 103366643826858) (lf 1135028616360984732) (lf 15369175064)) (node (lf 123705863905425) (lf 1597507) (lf 13429720636300764741676) (lf 16643981347))) (node (node (node (lf 13355901063) (lf 14362001486) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 14027432081) (lf 8255332459)) (node (lf 12013707411) (lf 101717107957911) (lf 136903762043081) (lf 3277139)) (node (lf 102265051635850) (lf 68723839311917) (lf 4722803383716452892704) (lf 123155772080156)) (node (lf 1417379) (lf 1745097) (lf 129757943038128) (lf 16241279022))) (node (node (node (lf 9597722763) (lf 133055269191766) (lf 9597722763) (lf 9597722763)) (lf 106114751733905) (lf 963886882651390098) (lf 139104597410012)) (node (lf 17044108140563) (lf 66524816023593) (lf 4501428942933745877066) (lf 3309953)) (node (lf 8117414157133615939732) (lf 139101174472861) (lf 958565) (lf 14362001438)) (node (lf 88859811084653856798556166) (lf 109964519030918) (lf 2007157) (lf 136351656640566))) (node (node (node (lf 112711552966797) (lf 136354475212896) (lf 112711552966797) (lf 112711552966797)) (lf 102816485367955) (lf 1761367) (lf 8658067553)) (node (lf 1253401) (lf 106115288604825) (lf 53332555767837) (lf 9664544784)) (node (lf 35736342732825) (lf 1581121) (lf 66527500754985) (lf 12886237248)) (node (lf 11879653513) (lf 50033081294923) (lf 9298262528114529304756) (lf 12885450816)))) (node (node (node (node (lf 1335443) (lf 15033983072) (lf 1335443) (lf 1335443)) (lf 7315234859) (lf 423382350740144142) (lf 136905641238713)) (node (node (lf 6493974569610265067656) (lf 138554706460786) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12148170901) (lf 66526426882073) (lf 3326259)) (node (lf 1269787) (lf 1548349) (lf 6376087639) (lf 136349643374616)) (node (lf 1008894837687255184) (lf 811075) (lf 15906480301) (lf 12214255662))) (node (node (node (lf 40133852274697) (lf 1876046) (lf 40133852274697) (lf 40133852274697)) (lf 279249568330465294) (lf 15101206673) (lf 8255266875)) (node (lf 12013756563) (lf 101167352135830) (lf 123709622493337) (lf 3342697)) (node (lf 3394345040695296950284) (lf 106115557187757) (lf 123709622460577) (lf 133051376877596)) (node (lf 1876137) (lf 1876181) (lf 65428660183123) (lf 105565330604086))) (node (node (node (lf 11476787339) (lf 827482) (lf 11476787339) (lf 11476787339)) (lf 864788446778294416) (lf 5973385299) (lf 1139544861982818492)) (node (lf 30238650327059) (lf 106115288719541) (lf 4501428942383386017818) (lf 10939924496)) (node (lf 1318945) (lf 9298010295745849426076) (lf 2007269) (lf 1875998)) (node (lf 100066766635142) (lf 7047159881) (lf 68727597867061) (lf 13087752250))) (node (node (node (lf 1171471) (lf 868453) (lf 1171471) (lf 1171471)) (lf 133602945163411) (lf 4353854988144777773078) (lf 8657838145)) (node (lf 84122774184073) (lf 7084382990303170461848) (lf 68725718556701) (lf 85772107743256)) (node (lf 53330676293661) (lf 4722659250934311747616) (lf 16712016041) (lf 14362001443)) (node (lf 15637749897) (lf 99740291179273090748661770) (lf 8121147479) (lf 12885639232)))) (node (node (node (node (lf 1543626759) (lf 868419) (lf 1543626759) (lf 1543626759)) (lf 11879686315) (lf 53331750412365) (lf 136905574121656)) (node (lf 7674638256168252850312) (lf 16443187381) (lf 66526963769369) (lf 3178821)) (node (lf 50031738724379) (lf 33539064504349) (lf 6376054815) (lf 10469359644)) (node (lf 417827) (lf 1859779) (lf 1941713) (lf 1597486))) (node (node (node (lf 92919001391241) (lf 16643981390) (lf 92919001391241) (lf 92919001391241)) (lf 26941189365777) (lf 63228026216531) (lf 4722929499901061333052)) (node (lf 15944596496403) (lf 31339772813337) (lf 136904298930329) (lf 3342701)) (node (lf 121506572230805) (lf 139100906021045) (lf 123709555343520) (lf 1335326)) (node (lf 1026919682631073954) (lf 56630151028807) (lf 4501537042520552914994) (lf 117659958689846))) (node (node (node (lf 15944059559947) (lf 16241279066) (lf 15944059559947) (lf 15944059559947)) (lf 32439284424723) (lf 7852433429) (lf 1056831)) (node (lf 100615582834823) (lf 106115288719513) (lf 68725987057755) (lf 105562780467216)) (node (lf 53328528793629) (lf 4362592303) (lf 65427854876711) (lf 16643981342)) (node (lf 3825606697) (lf 13490512009) (lf 136905641320661) (lf 123157785346106))) (node (node (node (lf 43433863536647) (lf 16643981413) (lf 43433863536647) (lf 43433863536647)) (lf 8929043885775664726162) (lf 118211661586583) (lf 3285391)) (node (lf 101715094462601) (lf 1531963) (lf 123709890863261) (lf 100065759117336)) (node (lf 53330676293649) (lf 106115557171361) (lf 59930564976683) (lf 15033720928)) (node (lf 58827026571307) (lf 6241755211) (lf 7986896951) (lf 12885737536))))) (node (node (node (node (node (lf 1138823) (lf 639043) (lf 1138823) (lf 1138823)) (lf 58827831861259) (lf 14832771277) (lf 66528440164409)) (node (node (lf 1187857) (lf 16241279078) (lf 1187857) (lf 1187857)) (lf 7852171315) (lf 118211594469526) (lf 3260709)) (node (lf 119307817394313) (lf 103916399648939) (lf 1008927826794610844) (lf 117657945423896)) (node (lf 123705863938193) (lf 106115490054304) (lf 549497984988561450) (lf 1335402))) (node (node (node (lf 11208351879) (lf 16644595832) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 53331750363153) (lf 8389615723)) (node (lf 5570224147) (lf 4353710855362368126998) (lf 123709622509769) (lf 3293511)) (node (lf 102814874558603) (lf 35738221977629) (lf 3579091739248066953248) (lf 10469621788)) (node (lf 1859747) (lf 1679555) (lf 15906709713) (lf 1876014))) (node (node (node (lf 900812294652502150) (lf 15369683030) (lf 900812294652502150) (lf 900812294652502150)) (lf 106114751766673) (lf 118211795902611) (lf 139104664527037)) (node (lf 117108525703317) (lf 35737953542169) (lf 9150593986187708924056) (lf 3187075)) (node (lf 121508719730829) (lf 139101174472885) (lf 827491) (lf 548894)) (node (lf 56628540203047) (lf 56630687883271) (lf 134156727763122) (lf 12214648886))) (node (node (node (lf 112711552835723) (lf 15033221216) (lf 112711552835723) (lf 112711552835723)) (lf 92487031319405306755432466) (lf 16443449557) (lf 778303)) (node (lf 819738705199775878) (lf 106115288703129) (lf 51133398229021) (lf 123154966773776)) (node (lf 53328528793617) (lf 4228309039) (lf 531481387455791142) (lf 12482723875)) (node (lf 11342766217) (lf 14564270217) (lf 139104933028021) (lf 133053390143546)))) (node (node (node (node (lf 1204363) (lf 737347) (lf 1204363) (lf 1204363)) (lf 1417261) (lf 14832738445) (lf 4464643554372395663416)) (node (node (lf 97316510998665) (lf 16643981418) (lf 97316510998665) (lf 97316510998665)) (lf 7852236853) (lf 53332287348761) (lf 3244337)) (node (lf 7969822186296669536392) (lf 103366643826842) (lf 6510338139) (lf 10201382936)) (node (lf 123708011454617) (lf 581699) (lf 13429788191944442740780) (lf 16644333688))) (node (node (node (lf 13356032135) (lf 737358) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488486540) (lf 15101206729) (lf 8255332443)) (node (lf 10403111059) (lf 100617327796375) (lf 119311441666201) (lf 3277145)) (node (lf 102264984453258) (lf 68723839311901) (lf 123709890961617) (lf 15369207836)) (node (lf 1482915) (lf 1876169) (lf 1990771) (lf 16643981358))) (node (node (node (lf 10403029131) (lf 136353804124246) (lf 10403029131) (lf 10403029131)) (lf 12953460905) (lf 1089987672217763986) (lf 139104597409980)) (node (lf 30238650343447) (lf 66524816023577) (lf 3468402267056396386330) (lf 83572547584016)) (node (lf 8117414157133615939724) (lf 139100905971869) (lf 1876195) (lf 737310)) (node (lf 88859811120682653817520134) (lf 1646665) (lf 68727597867123) (lf 138550679928886))) (node (node (node (lf 918828891648401546) (lf 138553498501216) (lf 918828891648401546) (lf 918828891648401546)) (lf 133603213615283) (lf 65426915254355) (lf 8658067521)) (node (lf 3246771085906328846344) (lf 136902151184553) (lf 68725987057741) (lf 133050571571216)) (node (lf 53328528777241) (lf 35738222010417) (lf 13282128667113555558440) (lf 1597603)) (node (lf 15637815465) (lf 58829979639883) (lf 9298276040562678857908) (lf 13087801408)))) (node (node (node (node (lf 1597587) (lf 1876163) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 423382350740111374) (lf 136905641107641)) (node (node (lf 7674566190327676371080) (lf 138555109113976) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16443154611) (lf 53332287332377) (lf 3211577)) (node (lf 32437673631771) (lf 35738222026805) (lf 6376087631) (lf 138548666662936)) (node (lf 1008911880453062808) (lf 1630403) (lf 139104127393965) (lf 12482723886))) (node (node (node (lf 84122371432583) (lf 835662) (lf 84122371432583) (lf 84122371432583)) (lf 279249018239107086) (lf 1008921229187940496) (lf 8255135803)) (node (lf 14161240211) (lf 101167352037526) (lf 136903762026649) (lf 3178861)) (node (lf 3394471143134332141588) (lf 106115557187741) (lf 123709823844560) (lf 136349911810076)) (node (lf 1482925) (lf 1026937276964864194) (lf 63228563054643) (lf 12214362166))) (node (node (node (lf 11476885643) (lf 1876058) (lf 11476885643) (lf 11476885643)) (lf 1466419) (lf 7852433491) (lf 1056891)) (node (lf 47832447049751) (lf 101717107974297) (lf 1810525) (lf 9664053264)) (node (lf 18144022470681) (lf 9298023808193998979228) (lf 57731273482279) (lf 835614)) (node (lf 1384489) (lf 14027399367) (lf 112434528969722038816768052) (lf 12482887738))) (node (node (node (lf 25840603766799) (lf 1876074) (lf 25840603766799) (lf 25840603766799)) (lf 133603213598867) (lf 4353854988144777674774) (lf 14167680481138641207360)) (node (lf 101715094462613) (lf 9150449853405433594024) (lf 139103322218709) (lf 10200793112)) (node (lf 35736342700049) (lf 4722659250934311682080) (lf 15638012073) (lf 14362632278)) (node (lf 8560118009301034123400) (lf 13691871426) (lf 8121147447) (lf 123158187999296)))) (node (node (node (node (lf 9597689991) (lf 1597546) (lf 9597689991) (lf 9597689991)) (lf 12684992683) (lf 53331750412361) (lf 136905573990584)) (node (lf 7674638256168252833928) (lf 16443220149) (lf 103972048106303450790821912) (lf 3227973)) (node (lf 50029859659795) (lf 68723570860085) (lf 6375989279) (lf 100066027552796)) (node (lf 811043) (lf 630857) (lf 1941681) (lf 639022))) (node (node (node (lf 110511187435657) (lf 16912449614) (lf 110511187435657) (lf 110511187435657)) (lf 35737416622121) (lf 50033618214931) (lf 4722929499901061201980)) (node (lf 46731190542357) (lf 35737953558553) (lf 136903761928345) (lf 3285391)) (node (lf 121508719730843) (lf 103916399599773) (lf 1013430876934635680) (lf 376862)) (node (lf 1368103) (lf 56630687899719) (lf 4501537041969656250418) (lf 12214550582))) (node (node (node (lf 24740957921293) (lf 16643981402) (lf 24740957921293) (lf 24740957921293)) (lf 63225878470707) (lf 14564368595) (lf 1007735)) (node (lf 118207768879239) (lf 136902151184567) (lf 53332555816989) (lf 13087408144)) (node (lf 18144022437905) (lf 4362592287) (lf 65427854647335) (lf 16912449566)) (node (lf 7046832169) (lf 14564335817) (lf 136905641320629) (lf 12483076154))) (node (node (node (lf 43433863667727) (lf 16644874360) (lf 43433863667727) (lf 43433863667727)) (lf 8929061900174174208146) (lf 118761685926086) (lf 3350935)) (node (lf 119309428007063) (lf 4501284810151336230954) (lf 139103322218653) (lf 102264782405656)) (node (lf 88521223381137) (lf 106115557105825) (lf 58830516477995) (lf 1876131)) (node (lf 58827831877675) (lf 7315497035) (lf 7986798679) (lf 12885770304))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x67e0cc819f0ac5 0x8ca44cc3df076d 0x90c1bc489b80ee 0x227e0e38566913b) (w 0x2224433849d0e1d 0x228e08a830e9143 0xeda452c3df098d 0xd6c3ca48a7895e)) (q (w 0x144c29648a986ba 0x48c3f148ab82d2 0x18dc33448ad90b2 0x22c60f282b4915f) (w 0x22ce1ad82c10549 0x14b245ac1c70461 0x9cc18648b78836 0x22ee1b187989173))) (q (q (w 0x22f63da83690e89 0x1f6a45fc0df0909 0x1eca460c6330c6a 0x2122461c35906b6) (w 0x213a462c5f30bea 0x231e46288890bfe 0x23262fa86030f99 0x232442785f70f79)) (q (w 0x17cc2fb87c69193 0x1f3430088889197 0x144c3a748cb9196 0x14643a848cd8a1e) (w 0x8ca466c8cd10a6 0x59437348cf8406 0xd643cb48d182d2 0x9dc00c48d386ba)))) (q (q (q (w 0x1b1c34848d5834a 0x6a413286810d23 0x236614e85ee91af 0x236e1eb83df0909) (w 0x9e2451c3151145 0x88432748dd8522 0xc6c1ba48df843e 0x238e336816911c3)) (q (w 0xdda472c4b10c41 0xb9c0de48e786be 0x23ae2b9861a91d3 0xd0c18748ed876e) (w 0x20343bb801891df 0x23ce1ac837691e3 0x23d63a2834d0ebd 0x21fc17884bd0c45))) (q (q (w 0xe2a47bc5510aaa 0x10bc29e48f9849e 0x1d4433a874491f7 0x1c0433a870a91fb) (w 0x24061b0874291ff 0x240e3ed86290fd5 0x24163e886750fb9 0x1fd2483c66f10dd)) (q (w 0x62484c8530cea 0x49c3bdc8110ef6 0x62485c7db024a 0x62486c7931056) (w 0x623b6c7ef0eda 0x623bec77d102a 0x1a923b4c7d50ed2 0x243e34583a30cfe))))) (q (q (q (q (w 0x244627d84f7076d 0xd2c32982270711 0x23a617688e89227 0x2102453c4a5114d) (w 0xaa248ac5170a36 0x3c09549178576 0x1474416412b825a 0x62096c9150e96)) (q (w 0xc023bfc3b70efe 0x1554326491584ae 0x17dc3dd49198aa6 0xd6445d491b907a) (w 0x1d04301874c923b 0x1ee43b28018923f 0x1ef4160884e8ecb 0x180c3e749218fe6))) (q (q (w 0x24960f481bc9247 0x6a434b86c90d05 0x210c2fa886c8d2f 0x24a617282b4924f) (w 0xce4441879311d1 0x189431f492b866a 0x99c33e8692925b 0x1ddc0de467d8d0e)) (q (w 0x1a741d14777908e 0x68c0d2830c925f 0x154c2aa864e9263 0x23a649888e91267) (w 0x1e4e44187930379 0x24c617382ed11d2 0x24d63a685f50eb9 0x24de25584bd1191)))) (q (q (q (w 0x1d0449cc5f70eb9 0x6a433f868a9277 0x1a2e2ed861e8cff 0xcd41c2821d0619) (w 0x15542ef8924927b 0x24960d0861f0c42 0x153c49fc5550b89 0x250e19c830e9283)) (q (w 0x251618780570619 0x251e0d081a50571 0x25261cb839b090d 0x252e3da85f71005) (w 0x25363e085f710d9 0x24424a7c5db0b89 0x19ac3af4951885e 0x1d544a8875e92a7))) (q (q (w 0x19bc335880292a3 0x1d14339875c92ab 0x2566214853692af 0x17942b98911076e) (w 0x13424adc61f0c42 0x19cc427495d887a 0x202441a891092bf 0x176c30d4961885e)) (q (w 0x2444214853a92c7 0x1fbc3fd8805076e 0x19b4335886c92cb 0x1d44338875c92cf) (w 0x1fdc338880292d3 0x19d4339886c92d7 0x19c43e6496b92d6 0x7bc0de496d8f82)))))) (q (q (q (q (q (w 0x88c30f8621053e 0x25c6124838892df 0x69415949738696 0x12f447b896f0342) (w 0x63c1c3838b0c0a 0x14743d048f785ba 0x18dc42d496f8e7e 0x1e82460c8c10fca)) (q (w 0xd943cb497588ee 0xd8c3a149778e7e 0x1cfa4bcc97706d6 0x1d0a4bdc79f0a3e) (w 0x1894315875b04e6 0x1894334497d8ebe 0x1d141ae873e92ff 0xd7c1b587989303))) (q (q (w 0xd7c1bc49819302 0xb4e34b82d29307 0x1a5e3b0879d0031 0x1d864a489470031) (w 0x2ac235813d0191 0x20243b98018827b 0x1d6c2a187588ee7 0x26162a18868928f)) (q (w 0x214a4c3c2950191 0x22224c4c72d0232 0x170a4c5c8670ce2 0x8d24c6c54f0aaa) (w 0x111c241498f86d6 0x6840e94991894a 0x17fc2fc884c83a7 0x1d5c08b87309327)))) (q (q (q (w 0x9a418649958fc6 0x155430e49978666 0x9c415a49998aa2 0x13a4429499b81b2) (w 0x18324cec72d10de 0x34c154499f8b9e 0x268e19783749343 0x269619282030605)) (q (w 0x269e0d881b705f1 0xc024d4c4950c19 0x15404a49ab84be 0x6dc17b49ad80a2) (w 0x7ac12a49af8362 0x13cc197892c84ab 0x1efc0e388589363 0x26d624e860c9367))) (q (q (w 0x16ea4dbc25f0b75 0x7cc1f549b984ae 0x26f614c83549377 0xc3a4dfc5530b31) (w 0x19024e0c2910532 0x7e411b49c3864a 0x271e1018236938b 0xc3c189821f0419)) (q (w 0x272e36386789393 0x27360d480050d02 0x1d72102c1fd040a 0x33c15449cf8b9e) (w 0x8d24e9c70b13a3 0x273c3af49d58472 0x19ec33c8004939f 0x19ee12b82aa8cf3))))) (q (q (q (q (w 0xaa24dac2c51369 0x95c15349d7858a 0x276e18a837493b3 0x277615f82c10e29) (w 0xe124efc5430b0d 0x6cc4f0c24f06aa 0x80c3d749e38362 0x71c15449e58fd2)) (q (w 0x27a6162860c93cf 0x18fa4f5c1c7046d 0xb041bc49ed864a 0x27c60e382a493df) (w 0xa924f9c31906e9 0xc5432849f584be 0xb043a249f78b9a 0x27ee0e3823493f3))) (q (q (w 0xb144fec0cf054d 0x229c06d848093ff 0x97c1534a01802e 0x194c14f864c9407) (w 0x281e2c48580940b 0xe124ebc9d70e15 0xc541814a0985b6 0x283612b82a49417)) (q (w 0x1aaa507c4690ca5 0x1832355c69d0d8e 0x15a430846c78b9a 0x27260d189c89423) (w 0xce43284a138626 0x285e1628802942b 0x28663a285190fe9 0x121a458c8b103a5)))) (q (q (q (w 0xeda50dc02b005e 0xbc2424a1d88ca 0x28861ec8482943f 0xeda511c467076d) (w 0xeda512c4a1094e 0x173c2dc4a278972 0x28ae4ef87fc9453 0x18ea516c1b105f5)) (q (w 0xa742f64a2f8b12 0x158a518c61b0c42 0x97c2de4a33838e 0x28de0f582f4946b) (w 0x160251cc29105e9 0x7940e94a3b8a82 0x28fe45882b8947b 0x1be400c4a41816a))) (q (q (w 0xa641c446f98e06 0x272c34e4a438716 0xc4002c3a3000a 0x3cc05f80bd006a) (w 0x2732018c16b01e2 0x17ba05fc25904ba 0x14e20b5c649053e 0x6234ec48308c2)) (q (w 0x7ac17c41ab8356 0xeda4e5c389070e 0x15545184a45885e 0x15042e24a478c36) (w 0x292e13982b89493 0x293629e84070a71 0xc42527c2730625 0x243c0d44a51866a))))))) (q (q (q (q (q (q (w 0xe2c1118386921f 0x14ec1ef853894a7 0x295e233864c94ab 0x2966214859d076e) (w 0x1e7a52dc5db0c99 0x186a52ec6e10486 0xa7c1ab45798af2 0x153c2a24a5f8c92)) (q (w 0x6d402083b68a8b 0x19b433a88048083 0x14241d8850a94c3 0x142e45388be8a13) (w 0x187a45fc4690b85 0x121a531c61b03e6 0x1dc36c4a219442 0x19f40d44a658f2a))) (q (q (w 0x16c614385b10cfb 0x299e203840f0131 0x1986330865f08e9 0x26d2534c4d70a51) (w 0x9cc2e549b58bee 0x644215853a94d7 0x29be2f8866894db 0x29c6287866d0cd1)) (q (w 0xce01982d101e5 0xc0a079c63712b9 0x12a424142d1822e 0x268e33789a294e7) (w 0x29d614b85c10bd5 0x166253bc67306e9 0xf740234599881a 0x29ee0f88a798046)))) (q (q (q (w 0x134a53ec181070d 0x10ec0024a7f8246 0x12d41db4005887e 0x12cc5134a818976) (w 0x29162148a44944f 0x18cc1f7811909a5 0x177c1c08a369507 0x2a162d1861b0c42)) (q (w 0xc32543c3ef0b0d 0x14b2544c297053e 0x123c23b4a8b8846 0x7c0234a8d81a2) (w 0x134a547c09f0136 0x19a2548c62909ba 0x2a563d48a938be6 0xe2a54bc2730b89))) (q (q (w 0x1e420c4a9984a6 0x27642e34a9b8dae 0x2a7e2118414953b 0x137c2944aa180f2) (w 0x2a9624e85289547 0x11da553c4dd0a51 0xb8415b4aa98782 0xcdc53e4aab83a2)) (q (w 0x1a9635283a2955b 0x1e52557c0370211 0xda44fe4ab186d2 0x2ace0bd837493fb) (w 0x149255ac6290cd1 0x15d430e452589ba 0x2ae628b8668956f 0x104a55dc5410ac1))))) (q (q (q (q (w 0x4741804abd8782 0x46439f4abf864a 0x11fc01684829583 0x2b1624a89e89587) (w 0xe22563c1f30715 0x63c1c34ac9849e 0x2b3648886509597 0x11fa567c24f0709)) (q (w 0x19a2568cac3079a 0x12242944ad38bfe 0x2b5e254853695ab 0xad456cc02b03a5) (w 0x34423b4adb8566 0xda4139879495bb 0x6cc56c4adf92f2 0x134256cc2b3056a))) (q (q (w 0xf042384ae18246 0x2b9628784cc95c7 0xedc20684090a6d 0x25e2573c4450952) (w 0xaca574c9810672 0x2cc15a4aeb85b6 0x177c13585c495db 0x1a7e34f83a295df)) (q (w 0x186a578c1230605 0x13745724af388c6 0x2bd608a84d095cb 0xad257bc6010cd1) (w 0x48c1824af98c2e 0x121c07084c695f7 0x1a8c1d14afd88fe 0x172c14b85ee8d47)))) (q (q (q (w 0x5b41ba4aff8b86 0x2c0e0b185289603 0xe8a582c4a915a1 0x18dc53f46ab8d56) (w 0x2c1e1e0856094ff 0x2c2631b811d09a5 0x1cfa585c18f1301 0x12845684adf95be)) (q (w 0x2c3e0b18aa6961b 0x1932558cab10e7d 0x2c4e2f08b1189ee 0x135c26e864d0f61) (w 0x2c5e0f98384962b 0x29da58cc9110c99 0xafc1bc4b1b859e 0x2c7e16f861e963b))) (q (q (w 0x15124c3c0ad130d 0x69413f4545834e 0x7560d081d484ff 0x17aa226c39b0899) (w 0x15542f645eb8aaa 0x9f60d2827c8bdb 0x82a227c39b089d 0x68c106420b8346)) (q (w 0x112e1cd844a841b 0xf32228c39b08a1 0x15542f443cd872e 0x9ee0d2827a8bd3) (w 0x236213cc1a504f1 0x15542f748d98aaa 0xfde1cc83f68bdf 0x15ea1ccc39907f1)))))) (q (q (q (q (q (w 0x69446e43f98aa2 0x23762aa8a748af7 0x15ba0b5c46902d5 0x15342ec456f8a92) (w 0x22ae33a88aa8bb3 0x15c21fac39107e9 0x15342eb45718a92 0x99e0ce82668baf)) (q (w 0x163a132c19d04c9 0x152c2c6458f8a96 0x110e1c984428b1b 0x7320e7c199039d) (w 0xe3c1e441cd8332 0x264606d89908793 0x2aaa4dac6711369 0x143c5484a7581ba))) (q (q (w 0x24ae49589309523 0x235a498c74912a1 0x18ac4d248d7833a 0x26963148a7092a3) (w 0x238a2d8c54d0b61 0xd8415548e386be 0x8160cd820494e3 0x2962555c369054d)) (q (w 0xd941684a598a5e 0x2c8633a852885a3 0x2a9a545c51f1515 0x144c5464aa78a1e) (w 0x161c980048a27 0x256a546c50f09a1 0x25bc4ba495b9332 0x1a0634081a892eb)))) (q (q (q (w 0x6a2341c6830351 0x1a1c0d446858d0a 0x6a634481a88d0f 0x19da1d1c6a10745) (w 0x1b3433b46898d96 0x1a0e36486828cef 0x1a7a342c6c50d09 0x1afc343469f8d8a)) (q (w 0xe8e35f83a28d0f 0x1a8a350c6b10d4d 0x1a6c34a46a38d62 0x6860d080188d2b) (w 0x620d7c1af0031 0x68c00c41a7834e 0x6960d280188347 0x620d6c1ad0031))) (q (q (w 0x1e0c00c469b8e7a 0x1ac63c580188d4f 0x6235fc71b0031 0x1e1c00c46c58f1e) (w 0x6636a80188d93 0x6f2005c00b0379 0x540de40118022 0x6f63b781bc802b)) (q (w 0x2372365c39d0a89 0x15540b546cd88c6 0x69e1ce81a682d7 0x1a6a0dec8170379) (w 0x206c353469b8e92 0x1ac641186b08d4f 0x1b1235fc7250d7d 0x207c36446c5904e))))) (q (q (q (q (w 0x6636f80188d93 0x23a236ac5f71165 0xd8c4a8471b8672 0x16c60ce85b086c7) (w 0x296239ec51914fd 0x59c545476f885e 0x1e1e3368aa68f07 0x1a8a079c51501e5)) (q (w 0x2af23c5c4910916 0x205e3cf878f87de 0x1eac3d187a112de 0x14dc56887a90836) (w 0x15142e1846708d2 0x205c3d548b38f3a 0x1e9c1db84450f42 0x14dc20d87a90f3a))) (q (q (w 0x1184222845f12de 0x1e743d383b71166 0xab42bd48178f46 0x1e742a285c29167) (w 0x23a601081d291bb 0x17124a8c0b90b89 0x29663ce854515be 0x29fe008800b0349)) (q (w 0x170c4a8c9510899 0x2a9e28c873e9517 0x1e8c319897b1525 0x18cc3344abd8f56) (w 0x1ea452c8abc9647 0x134408e871c957b 0x1eba592c4d709fa 0xfbc2664abd957a)))) (q (q (q (w 0x135c319879f164f 0x10e455384290a6e 0x2b4a594c7ab102e 0x25be25487a112de) (w 0x1ea455e88dd1652 0x29643d587a30c66 0x29662c88b1891bb 0x1e9c3ce866b0f62)) (q (w 0x1bec4fe8794957b 0x1e640c782df0e7e 0x2b9c58c87b10cde 0x1e7412b80b9089a) (w 0x293432c83b10f4e 0x2af43d7861f0576 0x1e742a285c30b8a 0x2542573c81711ba))) (q (q (w 0x2af43d78ae70952 0x1e742a288dd0b86 0x1c7246ec8170762 0x254626b84fd13da) (w 0x2b7c4f6cab90f3d 0x18cc3ce85450b96 0x1ea43d785f30f56 0x18541c24ab98f46)) (q (w 0x9cc54285ad157b 0xc943cc8797031e 0x1c7431f8315065e 0x135c20684fd080e) (w 0x17343d587a30c66 0x237455c85db0f62 0x29343ce85450b96 0x1e3c3d04a85902e)))))))) (q (q (q (q (q (q (q (w 0x106c3cf8ad10a2e 0x1e8c3d48a850a6e 0x2b7c4b7879d0f56 0x1ea43ce85450b96) (w 0x2ae43d587a30c66 0x2ae602b820c950b 0x2b9e187830d036e 0x2ca6488816b0bde)) (q (w 0x2cae00480b3147d 0x4a2560cac10e39 0x2cbe1878b2d80ae 0x135c27e8ac109a1) (w 0x1eac3d186330a6e 0x2a1421486670872 0x2ca44bc4ac1902e 0xc3a594c7a70f3a))) (q (q (w 0x6240038b318252 0x79417d81d306fa 0x11ec15a82b9053a 0x2ac45858b2b098a) (w 0x2ca6594853b12f2 0x2cce00780b71425 0x2ca4254844d12f2 0x205c1d884291582)) (q (w 0x2b0646e8a850b82 0x1ea43d785f313d9 0x2b043d587a30c66 0x18fc45184d093db) (w 0x10e43d587a30c66 0x1e8c55384d70f62 0x228c4a887969147 0x1ec43d587a30c66)))) (q (q (q (w 0x23ce18d88f29147 0x27b42ed88a312b1 0x2a142e085cd102e 0x25bc4f648a391ba) (w 0x18cc3d48ac11146 0xc02451c7ab0f46 0xce439f87970246 0x172c3298257062a)) (q (w 0x1ec43cc84fb0b22 0x15143d7866b0ce6 0x1eac31988170f3a 0x2a0c39f49518cba) (w 0x13f438e84d712b3 0x33c4ba496f8f3e 0x63c244873f0df6 0xf044b7853b0a6e))) (q (q (w 0x1e543cf8b050f42 0x15143d487ab14d6 0x25be40b84290f3a 0xc0c269857d0c85) (w 0x4744bac3250c66 0x1eac26b84fd0e3a 0x1ec432e865b0b9a 0x13a44ba49ed8f2e)) (q (w 0x62439f871d0246 0x1e5c4f689758a76 0x19bc3cc842912de 0x1eac4a885db0f62) (w 0x196c32c85cd102e 0xfbc26a49518cba 0x1e7c3cb812312df 0x164432983390e7e))))) (q (q (q (q (w 0x19cc3d8879909f6 0x196c31987af0cd6 0xfbc26b84cc93db 0x2ccc226879f15ae) (w 0x1eac3d186330762 0x2c92542c4290872 0x10e43d587a30c66 0x10a4542879712ea)) (q (w 0x176c3d8866f0f32 0x254421c85c113da 0x1734451865b0cba 0x1e8c40b87ab11ba) (w 0x205e23088be8cb7 0x228e2e284630b95 0x2a6a45fc0d71555 0xb3c1ba48dd8322))) (q (q (w 0x25d6313866892a3 0xe22196c32d0cfd 0x13a454149ed8692 0x1eaa54dc71d150b) (w 0x2cc226495992b2 0x10ac0c3853a9583 0x2a6c39f4b2589fa 0x5400586969653)) (q (w 0x10e42e34b358022 0x161dd8004966f 0x194a524c2571491 0x78c1594b398672) (w 0x9cc4e48a4e9677 0x2576317895c9393 0x4644ae8ad10f41 0x196c3d684610e7e)))) (q (q (q (w 0x135c3d184f90e3a 0x1e743d383b708ca 0x1342553c7a3154e 0xbbc59a4b3d8b66) (w 0x134259fc7a705d2 0x2cf455f4b41823a 0x474192862f0c7e 0x2d0e12b85bc967b)) (q (w 0x12545a2c0d108e9 0x2d2637d873f168f 0x18fa5a5c11912b9 0xd0c3284b4d865e) (w 0x2d165a2873e969f 0x17c421e8b0b1691 0x2ba657486509693 0x10f45a34b518f62))) (q (q (w 0x63c37d873f0be2 0x2d162f88b4496a7 0x267e16785f1133d 0x18bc5374b558f32) (w 0x2d664ed865096af 0x2d125adcaa70a71 0x1eb43d0843d0912 0x2d643d84b458cb6)) (q (w 0x12d45a286fa96b3 0x1e9c1db8b5b0942 0x2d2a5a2c7af0f3a 0x62438e873f09d2) (w 0x2c2c37d849516aa 0xdd44fb860c9617 0x17c45a4866893ef 0x28a43d84b498c5e)))))) (q (q (q (q (q (w 0x150c21c84630c9a 0x16743d587a915a2 0x1eb431785f10f3a 0x1aea514c5370cb6) (w 0x15ba2c6c58d0d46 0x1e822b7c6830d66 0x1e9c1db8b491452 0x196c3d68aa70f3a)) (q (w 0x267e4cf8b588d77 0x2d42514c43d15c5 0x196c3d68aa71616 0x1aec25087a108ce) (w 0x2b8e3ce87a7076e 0x2d4c3cc82cf133d 0x119c3d086fb15c6 0x1aec24484a1096a))) (q (q (w 0x1e9c1db8b4502aa 0x1eb43d78aa70f3a 0x18c433446bb8cb6 0x25ec35d87a2933f) (w 0x104e1f784128d77 0x2b8e12483350711 0xedc35d84b316b5 0x2a6a585c79d0f4e)) (q (w 0x1e7c39f89810312 0x2a6e3d587a31616 0x2a6c3d885e515d1 0x1e743d383b7154e) (w 0x168457946bb8d76 0x18bc35d86689537 0x1ea235dc65b0f5a 0x196c3d686bb0bf2)))) (q (q (q (w 0x179432646bb8f46 0x2ba62748b3c954f 0x134235dc97b0d75 0x2caa579c11909d2) (w 0x10a435d4b0b8172 0x2cf614f85ea9657 0x29f25a2c62f0999 0xa42434b4985ba)) (q (w 0x193459e86529697 0x160410a858e967b 0x2cd63d38b3496a3 0x149a5a9c1751641) (w 0x1aac2214b558846 0x2d6621c8b268d57 0x2d6e2808503076d 0x1af25aec4390999))) (q (q (w 0x119452b46bd8cfe 0x11fa5afcb3d14af 0xe225b0c3b90872 0x2cc2274b63869a) (w 0x13425b2c48508fe 0xfec3514b678872 0x2dae129838896d3 0x2a543d74b6d869a)) (q (w 0x11dc00e8418952b 0x11142e1401d8786 0x38424243c38bc2 0x9ac2f185c496df) (w 0x2dce1a2801096e3 0xff620283fd0b01 0x43a5bac16906e9 0x173450a4987930e))))) (q (q (q (q (w 0xc4c1a0820c96ef 0x2dee19c831096f3 0x2df632885c1061d 0x2dfe2f788d915b1) (w 0x17125c0c29304f9 0x1eaa5c1c5e304de 0x2a5654a87a30c66 0x18fa5c2ca450a75)) (q (w 0x2e459946098c12 0x2e1425085389667 0x14dc2178b2a970f 0xeb41eb8b649657) (w 0x2e2e2c88b3c9713 0x13fc38e84d712b1 0x2e3613982b292b3 0x1e45c7c3ef0829))) (q (q (w 0x2e4636b873f0f56 0x19a25c9c67f0d85 0x12125cac7a90bf2 0xb7c1c24b978796) (w 0x2e6e2c8864c9733 0xae415b829104fd 0x12b425183b6973b 0x12fc25b83b6973f)) (q (w 0x2e86178838a896f 0x22625d1c4691461 0x28c244cc465080e 0x1872518c3ad0ae6) (w 0x19425d2c5e705b2 0x9f25d3c5e7067a 0x2ea61868311016a 0x17b25d5c2710571)))) (q (q (q (w 0xb8c3104bad853e 0x2ec601e8110975f 0x1aee1d683b10d75 0x2ece1a783511669) (w 0x2e522cbc5970ca5 0x2e563d687a30c5e 0x17125dac5f91451 0x197c2664af995f2)) (q (w 0x2ee65ae85c2976f 0x2e545ddc79d0a8a 0x137430983ef0cbe 0x2c825deca950f56) (w 0x2ee45ca4bbf82f6 0x92c2d64bb989ba 0x16b25e1c5951783 0x2f0c59a8251145e))) (q (q (w 0x149420d84230dae 0x17342ef84dd0cbe 0x2e7c32f8b951772 0x122454a879d0f4e) (w 0x1eac3ce854507de 0x17fc3d44525977a 0x1ec42928a2f8f42 0x2ecc38e45258f4a)) (q (w 0x2ece26b84df0ca2 0x2c525dbc439176d 0x15142e18bb70b22 0x2e7c3d583ef0f3a) (w 0x2a542ed87a70f3a 0x1e942928a2f172a 0x28be0918a908a4b 0x2edc53587970e7e))))))) (q (q (q (q (q (q (w 0x1ea4300879509ba 0xfbc5ca879d0a8a 0x2eea58ac7b10f56 0x176c3d583ef0cbe) (w 0x2ecc54a8b95162a 0x149458a85db14c6 0x14963d28a95172a 0x1e8a58ac273061d)) (q (w 0x9bc2e345258a4a 0x14945914bb38bbe 0x252292c7a30f56 0x164c3274bb780d2) (w 0x2eee19a83849773 0x1e525dec27315b5 0x1e5c187827315ee 0x5043cc863f0636))) (q (q (w 0x14945ca813b0312 0x2f1e1c085ac978b 0x268c31d87990b12 0x23ec0aa8bc50e3a) (w 0x1eac31387a91656 0x186c31085cd0576 0x1e9c3ce8a450ae6 0x2e5432d84b90d76)) (q (w 0x2f163d88a950a4a 0x135c32d84b91655 0x2a542928b95178a 0x2cac2ed88ea9657) (w 0x2e54292865b0972 0x118c1db4525952a 0x2cae2ba81d2952b 0x2ea5cac29f061d)))) (q (q (q (w 0x173c4964bc58186 0xd2c1a38b349793 0x2f361d685069797 0xe1a5e7c3390619) (w 0x1b042eb4bd185be 0x2e4c2eb46c18d46 0xa3c22d86c09727 0x11240718482851f)) (q (w 0x1904147863a97a7 0x2f561278b34851f 0x1e7a5ebc29304f1 0x117c22745258a4a) (w 0x2e2e1d88b8a97b3 0x19a25edc43d08e9 0x3445ed4bdd918e 0x2f8639f8bdf8bf6))) (q (q (w 0x186a5f1c9111715 0x179c30f4be58c8a 0x2fa651487ac97cf 0x193a5f5c6470709) (w 0x166c2d18bcb157a 0x179c30e4abd8aea 0x9241278b3f166a 0x2cfc5f5861c97db)) (q (w 0x186a59fcbed0b26 0x134a5f5c64d1132 0x1c743cb811d09be 0x2264329834d0672) (w 0x1e6432b87a70f3a 0x1e5e33687b10cea 0xedc21e8b890f41 0x194c26b8407168a))))) (q (q (q (q (w 0x1e5c31082ef1796 0x2fac2ed85e50f5a 0x2af45f68b3f0b5a 0x1ebc3d887ab07de) (w 0x19d4338866d0f32 0x1e8c3d3879d0f4a 0x47407947978f3e 0x14ec25c891081e7)) (q (w 0x97c4fe4abd8a7a 0x2f2e2f18650967f 0x19325f5c5e30c9d 0x2fa43d04bed8b4e) (w 0x122425c84a90cb6 0x2fa633587af0cb2 0x2fa429e81891651 0x19bc3cc87a90f56))) (q (q (w 0x2f843d64b298a4a 0x12f432d87a10df6 0x2f8624484b90952 0x129c512865b1715) (w 0x1cfc46e83c10f42 0x1e643d3879d0a76 0x237629287af0ce6 0x2fa61f7843d1689)) (q (w 0x16b45eac24917a9 0x1eb454585e30c8a 0x129c1f287a117d2 0x237426b84f71222) (w 0x1ea43d5854507de 0x2f843d786730f32 0x2ca43d887a70f3a 0x1e8c3cf85250f2e)))) (q (q (q (w 0x1e644ac85368f33 0x1e7c3d18b290f62 0x2e423ccc5250f2e 0x1e5c3cc841b086a) (w 0x14963d185250f3e 0x1882293c4df0a4d 0x11a45d6479785de 0x25e23ccc61f070e)) (q (w 0x2b7c3d647a9866e 0x256623385ec91bb 0xa7c30e4adf8c3a 0x2e4632e8bc89653) (w 0x2f8601580b30341 0x2c825f4c6330f91 0xb3c3e64bef89e6 0x2fce26f852a97e3))) (q (q (w 0x18fa5fac0570345 0x2fde19483750516 0x2fe611d823f0d01 0x2fee27e84f9076d) (w 0xdd25fec4df16a5 0x6a218bc317058e 0x18825ffc23b047e 0x29e653c8a7b03ea)) (q (w 0x1f1400a80110ec9 0x300627b865294f7 0x170a53dc00b14f5 0x194a601c46708be) (w 0x90c4794c058686 0x302622f844c980f 0x1942605c2930ca1 0x117c5604c0d869e)))))) (q (q (q (q (q (w 0x303e137830c9583 0xe2a53dc7c514f5 0x304e1268c1185da 0xd1460ac2e7070d) (w 0x306612389ec982f 0xe1a60dc277061d 0x19d43344c1d868a 0xd241a28a7a983f)) (q (w 0x53c05581509843 0x7d41f48a8e8157 0x89c3294a8f813e 0x177c2e24c238446) (w 0xccc53d4c2584de 0x2d41864c27866a 0x17ec5ed4c298622 0x534114806e97b7))) (q (q (w 0x4741b14c2b8296 0x30be1f784d2985b 0x30c617382ed14f5 0x160a619c1730e31) (w 0x6fc11a4c358406 0x2e8e5d1861a986f 0x274261cc1f90b0d 0x30f60e38c3b858a)) (q (w 0x9e261fc0b10349 0x31062e585c3052e 0xf32621c5430acd 0x3116243848307b2) (w 0xad2623c17b0e11 0x74c0d981e504fe 0x70c4e64c49973a 0x103428341c98392)))) (q (q (q (w 0x21fa625c6510c9e 0xa5c3274c4d9332 0x15960e38564989f 0x1212628c2491775) (w 0x2eb2629c3e507b6 0x80c17f4c558c92 0x3166309864c98af 0x219a5bccb79061d)) (q (w 0x95c17f4c5b838e 0x317e121837698bb 0x2c462ed8b111515 0x17602e805f1399) (w 0x46e08d80bd026d 0x1b4a4e6c5db152d 0x1b82630c07b00fe 0x318e630874b00ee))) (q (q (w 0x4b24bdc97b0a49 0x22f2632c8cd0952 0xd9c3a048a99152 0x316c3e048bd86d6) (w 0x319e6018a8a98b7 0x1fdc3a281670db9 0x31ae0b1874e98d3 0x31b63a581170e4d)) (q (w 0x7ac30e4c6f8fae 0x1efc301884098e3 0x27c4688c6898e7 0x17fc45f4c7582aa) (w 0x14f409d850c98ef 0x1fc3a24c798a6e 0xdac46e4c7b8fe2 0x4400586b091bb))))) (q (q (q (q (w 0x1d5400a4c7d90f6 0x44005876898ff 0x2c3bd4c818fc2 0x24043a04c838022) (w 0x1a6c3aa80109203 0x32143aa800a990b 0x137c3df4c7f98fe 0xda41b287b2990b)) (q (w 0x320600a8c8086cb 0x2ac21b2c3651201 0x240616e88bd917a 0x194c32784690bd5) (w 0x4400a876c990f 0x2362644c7fb0016 0x2602645c5c51146 0x150c54349019202))) (q (q (w 0x323e211852a991b 0x2e4245dc8bb0fa1 0xf043f94b9189d2 0xa641864c918ffa) (w 0x32561a08ba89927 0x17aa64bc4610899 0x237c1108a0f941e 0xee01d810a9933)) (q (w 0x193246fc8df0419 0xa446494c9b8a0e 0x17a650785e89927 0x283e26e84df0e71) (w 0x327639b849d0de9 0x327e42f849d0e11 0xfe245dc8d31175 0xd843da48d398a6)))) (q (q (q (w 0x5421b0c8c30fa2 0x230e27e853b0816 0x25ba650c4491889 0xbbc0054ca38872) (w 0x9f41874ca585d2 0x32a61048310994f 0x1efa653c9c1194d 0x2182655c7a306ce)) (q (w 0x283e507872b09e6 0x32b6332865d0c19 0x1432657c2211671 0x1e82658c539149a) (w 0x193a659c7bd06ce 0x1ec20b4cb58bb6 0x2742058070996f 0x8741884cb9812a))) (q (q (w 0x32f619983869977 0x324c1c34cbf98fe 0x2cda661c3331983 0xd6c3fa4b378b9a) (w 0xeb42864cc58f7e 0x283c4ce4cc78756 0x283e6638a54933b 0x171a664c2ef0715)) (q (w 0x39a665cc1b016e 0xeda666c4831586 0x2912667c42b0862 0x19bc3a8875f1802) (w 0x33463aa87490cea 0x2d6c20389110a0d 0x16f43ad4cd388d2 0x2a2402b830e8b7b))))))))) (q (q (q (q (q (q (q (q (w 0x1d3a66ac297053e 0x244466bc75f0c52 0x31fa66cc7550e92 0x42a66dc24b04a2) (w 0xce41c24cdd807e 0x33862b985ac99bf 0x334e3278cd30ca5 0x1712671c5f90ead)) (q (w 0x2e3a62ec5db18ba 0x106c39f875918c6 0x1d2c21788cd0866 0x80c3ac4ce58e9e) (w 0xd043a1891d0466 0x1d14369824318c6 0x164c6728cd30696 0x339e39f87490eaa))) (q (q (w 0x1d3c33a817517e5 0x339c21a88cd0ea2 0xd441a587190e8a 0x1d2420d8ce519a6) (w 0x2d025f9c5930eaa 0xfe42d64b418c6e 0x179c19e864e99cb 0x1d144548c1e99cf)) (q (w 0x1d6c17482d90bf2 0x14844668c250c3e 0x141c23287570a8a 0x14843ac87490c66) (w 0x2ae44e04ce98262 0x33b630e8ceb9926 0x1c6467489110ea1 0x33b42b98b5b0e9e)))) (q (q (q (w 0x10342f387550e92 0x2efa674cce7174e 0x1d12676c521119a 0x16b2677c6f7177e) (w 0x18843228cf183d6 0x244449884b90af2 0x15d431c87550e92 0x17f466886688af3)) (q (w 0x22a43a085ad0c5a 0xb8c0f5875b0e8a 0x176c322864905de 0x15d453186210eb2) (w 0x33ba668c579119a 0x233426b82ef05e6 0x33be24485790ea2 0x5f421186750a59))) (q (q (w 0x93c3a586d30e8a 0x187432285ad19b6 0x3344244889919de 0x23342ba87550e92) (w 0x337a2bcc5790ea2 0xd0c0c94cd185de 0x1794311865105e6 0x14da677c4350a72)) (q (w 0x19d45594cf3948a 0x1d1445486f71567 0xbbc17982e3062a 0x15d430e86510576) (w 0x8e445b85ac99eb 0xd0c38c817506ee 0x14844668653062a 0x28a43a74cf78cea))))) (q (q (q (q (w 0x1d6c24487570e96 0x28a62c88b9f0e9a 0x122467b87550e92 0x33d42ed8521119a) (w 0xdb44c085750af2 0x33e61278cde99ef 0x1d6c6718cf70e8a 0x15e467a85db0c2e)) (q (w 0xd0c0c98abc99eb 0x16b43298b3919b6 0x289c25e84290b22 0x1d543a48cf50ea2) (w 0x1d3267ac5790aea 0xee41e0843908fe 0x251c0e385670b72 0x18b439f874b0eae))) (q (q (w 0x1d043ad85fd0eb2 0x18842e685db05c6 0x15d467a8cf794c6 0x33da674cce918fe) (w 0x34c5014cf58aea 0x33ee2f3861a99ef 0x19445ad89f30e31 0x2b343a8867502f6)) (q (w 0xbac3a2891d0dee 0x1d2415d829905d2 0x27ce2b985e70eaa 0x187a67ec43d1681) (w 0x31fc2f38cfb13e6 0x27ce674874319ea 0x1d543a48a59144d 0x2ff65fe874494b3)))) (q (q (q (w 0x7fc16583bf121d 0x10042c183750ac2 0x5b433a852d0a52 0xd1c4a387190e8a) (w 0x19446018315069e 0x1d3437b84530bfe 0x16445cf84b7076e 0x1cec3aa864d0b12)) (q (w 0x15a424487530e8e 0x29643a888cd0502 0x18d43a485450ae6 0xefe3ab86130eb2) (w 0x1644327834717f9 0x11943a78719076e 0x1d444bc83bf16b6 0x184c63f8a59119a))) (q (q (w 0x1d543a485750ae6 0x27cc2448ce90e86 0x114e14c861c877f 0x33b43a845458bce) (w 0x135c2448591144e 0xba43a287490eaa 0x179c30e82eb0dee 0x15162f385450c9e)) (q (w 0x27cc2a2857918fd 0x19d458e4545877e 0x1d1448e8ab28af3 0x1d4430e82bb05de) (w 0x164425b8a270dee 0x1d24328864d062a 0x16b248ec7430eaa 0x31943aa87491452)))))) (q (q (q (q (q (w 0x28a63ad87570bf2 0x336c52ccc630465 0x25e41018a290472 0x176c3a187590e7e) (w 0x2ed43a7473f923a 0x332248ec75b0e9a 0x19d43a288f5032a 0x12c437b81790a5a)) (q (w 0xedc21686d3123a 0x31943a8875714b6 0x16946698a570e96 0x106c1ef876f0b3a) (w 0x1d543a48c7f0e7e 0x27cc2448ce90c72 0x193239fc545077e 0x114c32848f58bce))) (q (q (w 0xefc2a2873f0bce 0x114e13488bc877f 0xeda2a2c3ef0e9d 0x1e3c3ac473f8866) (w 0x17e42b0478f8a2e 0x2d9400483cc923b 0x2c1423189f3889e 0x28a43c7874c9453)) (q (w 0x184c1f0841b0e92 0x30223c7c74b0eae 0x13743a74a29973e 0x2c7626b86529567) (w 0x225a5fec2df1775 0x259e4b3886f0ce2 0x241e53089070fed 0x29865ad83510ca9)))) (q (q (q (w 0x15e2632c2df0565 0x125437f457982f6 0x125437e4ce98fd2 0xb7c3104cf58f9a) (w 0x123424a870a99f7 0x1c54247886c99ff 0x12743834cff99fe 0xb6c1c54d019086)) (q (w 0x341605c827e9a07 0x213a683c2970b82 0x224267fccff1a02 0xa5c1594d0187de) (w 0x1d863b088f09a13 0x342e23f83db15a1 0xadc15980b104fd 0x343e1f180449a1b))) (q (q (w 0x31fa688c2fd12f1 0x23ea689c349068a 0x31fa68ac3ab1502 0x318a68bc24f0492) (w 0xba463f4d19886a 0xbc45654d1b85de 0x4400a86c89a3b 0xbbc1748877194a)) (q (w 0x11fc1ed8620994b 0x1ef41ad87f29a3f 0xbc419b83869a43 0x34961ee80449a47) (w 0x2344369817d0ea1 0x93c1248a7a91a3 0x34a60ae8aa29a4f 0x34ae123824d14f5))))) (q (q (q (q (w 0xd8a696ca250a79 0x45c1804d2f822e 0x3140894d31864a 0x34d603f87ba9a67) (w 0x34de25b82eb1a65 0x2b025f0c39b17c1 0x11a462a4ac188f6 0x16662a9859898ab)) (q (w 0x31a2618c2dd1861 0x60460b48d191a2 0x31a60c58c12982f 0x23ca691c1811a45) (w 0x10b45e148f38cde 0x29fe00a8a7e9787 0x2f6a5e4c66b1791 0x145c5414bdb8a2a))) (q (q (w 0x2bce28c8af29507 0x2a1255fc629157d 0xf7c5c44a858a2e 0x2ed628b8bb49713) (w 0xc5a518c3af1461 0xe6c514431786b2 0x28a631a8c3486b3 0x142a61ac4ad1a3d)) (q (w 0x263457f450b801a 0x257628a895c95ff 0x1b02355c3930d55 0x5d45f7454d8a9a) (w 0x29860dc8a608d83 0x34da562c6031589 0x19ac5374bef8376 0x7628d801c94df)))) (q (q (q (w 0x18fa5a3c51d168d 0x19c44a84d1f8cde 0x34de28a84cc92a3 0x2fda69cc50f0a55) (w 0x14645ef4bf78cde 0x34ee1ae823297bf 0x2b720e4c1990391 0x19c4296451d8a3a)) (q (w 0x15e61ad857895bb 0x20a554c51b1551 0x29fa040c081000e 0x18a45794083837a) (w 0x332e13b8cca94ff 0x29ba603c66f180d 0x145c5914a6f8c4a 0x34fe2fa8b469a7b))) (q (q (w 0x310a4a8c17b12a1 0x108c65b4c438bf2 0x17ba288c5110782 0x2eea65bc3390666) (w 0x57439c4d41934e 0x1f846404d4390de 0x228c2f785c49903 0x2d2e0128b4a9a8b)) (q (w 0x2f226a3c32f1a3d 0xd1c1c24d4989d2 0x108c3794d4b85aa 0x2ed43f84d4d907e) (w 0xb6c16a8b349a9f 0x9fc00481d29aa3 0x20fc1e0888a9aa7 0x355e1e684849aab))))))) (q (q (q (q (q (q (w 0x3a26acc0b70b95 0x5bc3914d5b88f6 0x1d440c886d29abb 0x35866a883869abf) (w 0xad2363c6c70c9d 0xe1a6b1c61d052e 0x33f43fa4d659a26 0x543624cfd89ae)) (q (w 0x359e43f800b0022 0x1f6a6b4c3ef0b09 0xfa40234d6b94fe 0x35b609d8194808f) (w 0x2eb25fec24917f9 0x2e6467d861d08ce 0x20c1278cd10aea 0xb7c4cc845304e6))) (q (q (w 0x33464bc88bd17fa 0x1b2c5358b331ab5 0x187423380fb0bda 0xb7c66f838b19f6) (w 0x2cd26adcb990666 0xc3a6b7cd1706d6 0x93c0e94d71815e 0xacc0158b2b1ab6)) (q (w 0x25e416f8cd1056a 0xdac34d4cd1917a 0x2ae655c830e9ae7 0x265e19981b7132e) (w 0x2b626b9cd730d2d 0x25e422988bd05aa 0xaec5ea838488a7 0x1ec424e85cf195a)))) (q (q (q (w 0x1eb437d87af0f4a 0x127415d8cac8b9f 0x1d743a88385139e 0xdac68b875b0dee) (w 0x173e2298cd10b9e 0xad2504c24f1411 0x93c6b74ad981c2 0x31fa5eac4530492)) (q (w 0x35466a88d6f86d6 0x25e41c58ae305b6 0x35d65ea8453117a 0x35462298d511179) (w 0x554333865d116d 0x28442d648b79aea 0x22dc15d86650cba 0x1e9448086fb093a))) (q (q (w 0x33441b587af17aa 0xc3413985ce916f 0x22f445b82210b26 0x35d46a8837d1202) (w 0x25743d048b792f2 0x31e446e84e9144a 0x1654528830d0f62 0x1aec52282210b26)) (q (w 0x4640dc879d0cba 0x2a0a4aec36b0f46 0x33941f2853709ae 0x1c74522895d0b5a) (w 0x1e7c45b81890d76 0xdac3ce87ab0f46 0x2f5466889790cba 0x35440dc8d7506fa))))) (q (q (q (q (w 0x2ccc10481288d77 0x9cc535830f061a 0x1e7632785e90d96 0xc323d5c2731915) (w 0x16b245bc6631872 0x234c241895d8a6a 0x10f43a688b7055a 0x251c3ad8b450872)) (q (w 0x1d2c3ab83ef0f56 0x13a43ac86670d96 0x22f44bc879d0ebe 0x18ea333c7190e9e) (w 0xc34139875b139e 0x8842c9875f09d2 0x62438c86670b12 0x22f44bc86630cba))) (q (q (w 0x35d41be8bd508a6 0x1aec3a78cd11aa2 0x10e408a8a8c8c77 0x173c13985c7061e) (w 0x198c65685cd1772 0x194a2e7c8bd12f2 0x13743af86678b26 0x12743a785cf09ae)) (q (w 0x1bdc668875d0ea2 0xdf46a886bb0c76 0x173e6ba82bb1202 0x173c5dd8d6f1669) (w 0x173e5ea845312f2 0x237431dc6cb1a89 0x1ec438e8b910f5a 0x1aee1b587af0f46)))) (q (q (q (w 0x24b23cec2730c75 0x13a43ce875b139e 0x1aec3a7875f0e32 0xe1466f83150f52) (w 0x25e432e85cf05b6 0x2f542298cd1117a 0x164c2f48bb888a7 0x17a627e8a248b9f)) (q (w 0x1aee5de81e31719 0x69a3d4c0090251 0x153c0058011002a 0x23761348082916f) (w 0x17b2480c0150341 0x13a442f45ed88c6 0x1a1c34c49798e6e 0x28462e08ccc8d33))) (q (q (w 0xccc599c24d18fd 0x1b4c1c3838b066a 0x5d43a2815502e6 0x237419f83109723) (w 0x114c4c04bbb8626 0x30e60c2838897ab 0x9cc5c6802b0569 0x74446e82b4995b)) (q (w 0x2f6c3a74cd18056 0x25241ec8a1c9aa3 0x4a21ecc483090e 0x4ec0944d6f89fe) (w 0xf841ef86209aeb 0x12a425e80e887bf 0x35e605783129aef 0x1bda6bdcbc90eb5)))))) (q (q (q (q (q (w 0x11ec5354d7d81c2 0x134459b863e9aff 0xce4199879c966f 0x13a418a86051af6) (w 0x1d7c19b87190e9e 0x356c3ae4d7b8672 0x74416d82b51af6 0xccc63f81e903c6)) (q (w 0x31fc16d82b3066a 0x35426adc3350666 0x7a43a682b70196 0x2c7c30e84a90912) (w 0x1d6c16d85cd139e 0x31543c78ad69aa3 0x1d3425486210c3e 0x2f243ae85bd087a))) (q (q (w 0x1d6c16d831509d2 0x1e3e56f8cfa8b7b 0x16f43a74d7b8aea 0x1d6c671875f1aa2) (w 0x356c12b897d04e6 0x1c6419a833318fe 0x2c7a2dec339066e 0x14a4244863f0b9a)) (q (w 0x1d7c5e4875d0cda 0xb6c18a8b910eb6 0x25f419a833318fe 0xce43af84f304e6) (w 0x23343a883370e32 0x1d2a2decd5b0b7a 0x18044ba4b918782 0x1d045ea87570eb2)))) (q (q (q (w 0x1d4433688cd0b7a 0x18fa2dec3390ebe 0x256431049758c52 0x63c1c54ce38c3a) (w 0xb144d04d5185da 0x356e19e830e9343 0x2f225cacb95152d 0xbd430f4d81862a)) (q (w 0x4400a86f89b07 0x3616386800b0e1a 0x54008800b0d91 0x2c0d14d8790ee) (w 0x22dc6a24d89802a 0x1dca6c5c2df05b6 0x20d400a80110016 0x20dc0e387ba9b1b))) (q (q (w 0x364668883029b1f 0xc546c8811d105d 0x18d41a687271b27 0x1f5c41c879f0406) (w 0x18045194d958672 0x25dc2924a338a86 0x365e08b872a92ef 0x36662fc8543160d)) (q (w 0x28a26cdcd11119d 0x2d543be4d9d8a86 0x440058d8d0032 0x179c24488cd002a) (w 0x188426b853102aa 0x194c62683870c3a 0x94c12485a30b3e 0x2b3e3028acf070a))))) (q (q (q (q (w 0x344459a8c571b0d 0x320418a825f0c62 0x20c4a78c7d0672 0x18146268015116e) (w 0x2d5656783470696 0x6845aa82b314f5 0x4404180150016 0xd2c0de8605189a)) (q (w 0x16ea5aacacf068e 0x213442485430bf2 0x1cca6cfc8c11096 0xbfc1808203022e) (w 0x1f9c5da87e29b43 0x367c6d087db0fae 0x4ac22580bb04ae 0x3ec0808453077e))) (q (q (w 0x230421681950962 0xf7c4668977076e 0x179424485ad148a 0x18842e686470bb6) (w 0xce418a80170c3a 0x33240da834d0696 0x2d541278acf0aea 0x367e2ed861c8203)) (q (w 0x1f8c3ed8bb50fb1 0x14444254da38fce 0x80c376888510d2 0x367c6ca8da3046e) (w 0x318c258848908a6 0x6fc466833912ee 0x654310810703ee 0x93c5678cc9069a)))) (q (q (q (w 0x1612083cb550aea 0x214a6cac6350406 0xc0a6d2c83107de 0xd9c3d943038c6a) (w 0x18c44d54da79a22 0xf7c21683b69357 0x2b3c32385e50b5a 0x2d542ba824f036a)) (q (w 0x144e1e085129b53 0x2d526cbc1231b2d 0x12242934ab7956e 0x1dec35f877d0c42) (w 0x16b400680130836 0x41c55b86471b52 0x33240aa834d119a 0x15d4080824f159e))) (q (q (w 0x191c4ae410196aa 0x3324080861d0c42 0x2b3c5aa824f0aea 0x186c297864c8203) (w 0x15542f28a44820f 0x2c62083c5ad020e 0x41c2a886150ae6 0xba41a5837b037a)) (q (w 0x193a083c10105de 0x169429e437b8c2a 0x14cc2d645278702 0x185c32985270712) (w 0x404083837b0c9e 0x17943228cf2820f 0x154c2c88a270c36 0xbbc0838593037a)))))))) (q (q (q (q (q (q (q (w 0x14fa1bdc10105d2 0x169c566891106fa 0x289c1bd86150ae6 0x154c2c98591037a) (w 0x40417782e9020e 0xdee1f7873c820f 0xbbc17485931669 0x2f3c64045278202)) (q (w 0x68c29386a71b3a 0x2c6c3894f0d62 0x6f40088083002a 0x154c2c48593116e) (w 0x149e08082ef05d2 0xd9c30081c713e9 0x31f45e78c8112bb 0x6940d186a7129e))) (q (q (w 0x22dc16f8a7b0576 0x40417482ef037a 0x253c4ae8c7c93eb 0xaec17e8ab78af6) (w 0xbbc45b82df14f6 0x193a566c10105d2 0x2b343f08acf8672 0x27d4005855510e6)) (q (w 0x149c08082ef05d2 0x2b3c55b8c8093eb 0x27d4008855510e6 0xb7c53d85270576) (w 0x40417482ef116e 0xecc1a68c9a93eb 0x542aa8107076a 0xba4177852713ea)))) (q (q (q (w 0x257443d4ab78202 0x2b3c6408ab7196a 0x27d400a855510e6 0xba453d85270576) (w 0x2cd408082df05de 0x27d608082ef05d2 0x149255bc6151771 0x233408082df117a)) (q (w 0x17f44fe4acd820e 0x2c6642687070f7a 0x1f0437e848f17bd 0x17ec45f87bf16ab) (w 0x1f2c63b88869937 0x2e2412b8b191936 0x4ec21b830f17e6 0xb7c15d8507030a))) (q (q (w 0x179465a810705e2 0x18542d6840715c6 0x924080834b0c9e 0x20ea58cc52713ea) (w 0x18b43f24c7780f6 0x280c4434c9b8c62 0x221a501c9e70fc6 0x280c6d4c5fd0c02)) (q (w 0x1efc5aa87bc9407 0x33c3834b558f96 0x2d545018dab81ae 0x32d421b83d716ca) (w 0x141a21bc4071b4e 0xe245f98437030a 0x185c2f285ad080e 0xb7c15d864f0c2a))))) (q (q (q (q (w 0x924083810105e2 0x2b3429389f50696 0x80c3e441079632 0x41c32944378f66) (w 0x41e29389f50696 0x2a92293c6710cd1 0x23343ee86ff0ce2 0x280e6ce885893eb)) (q (w 0x4400a800b0ef9 0x4740918718959b 0x145c28c874a9633 0x1bf406887bc96ab) (w 0x33c3874bf39b56 0x58c3734da7838e 0x34441194dab82be 0x36be00880189b5b))) (q (q (w 0x1a9a566c8651599 0x21cc00880150016 0x36ce1a383869b63 0x2f7a63ec01518f9) (w 0x95c56d4db5892a 0x36e603b8dac9b6f 0x36ee3e681c71111 0x36e26dec8cd0cd1)) (q (w 0x36fe3ad8db98406 0x10626e0c51f0831 0xaa26e1c3c100fe 0x34441804dc581ae) (w 0x158c2e68a488603 0x3702524c60b0daa 0x5841ba4dc78782 0x179c4b54dc9857e)))) (q (q (q (w 0x1fc4c74dcb920e 0x52403585049b9b 0x90c4c14dcf829a 0x28d621e8a349ba3) (w 0x9942eb86950d85 0x45c1804265850e 0x15542a8861a850f 0xf041f788848d2b)) (q (w 0x22126e9c417082a 0x8d446787c9038e 0xe6c1d48afe9bab 0x82445c4dd7873a) (w 0xbcc6c64dd9866a 0x9cc2e34ddb85d6 0x377e05884829bbb 0x105a6f0c2470711))) (q (q (w 0x6dc5164de38782 0x379631b84d2945b 0x1d326f3c6371b21 0xca41964de980ee) (w 0x13bc27586a48653 0x13ae26e8840865b 0x14a26f5c12511e1 0x2bc26f6c3750c12)) (q (w 0x12f430f4af19a22 0x37c668883749bdf 0x1ca26f9c31b0cde 0x34443344df5822e) (w 0x14e427c8cce9bef 0x2c945408df98a7a 0x37f637187291bf7 0x210a6ffc3ef0b01)))))) (q (q (q (q (q (w 0x5a40b2815b1bfa 0x1c1c406884702aa 0x228c2264dfd82c2 0xf4c2a64e018b96) (w 0xd243bb43d388aa 0xd2417687769c07 0x60460b83890716 0x380e1a28e029c0b)) (q (w 0x381e2ef82e90c3d 0x18ac698cd111a61 0x24842ba8d9e9c13 0x34444574e0b8576) (w 0x38362c88a26915f 0x14e2707c4350a7d 0x26aa708cb850966 0x12d466749ab9a22))) (q (q (w 0x1942709c5390a76 0xafc1b84e158bb6 0x2b2e1738aca86e3 0x385e1c2829d0ca1) (w 0x15c270cc3ef1b29 0xf462b1856707a2 0xbfa2b8ca8f0b59 0x386e12f82ff9a22)) (q (w 0x212a70ec07f1059 0x71c4244e1f8406 0x9243bb4e21846e 0x387471087bc9c47) (w 0x2fa70ec74d1a22 0x7ec10081c50382 0x1e8470f8e1c83f7 0xba41c342018fb2)))) (q (q (q (w 0x289a70fc7771c3b 0x388629d853d09fa 0x1d32712c07f046d 0x2fcc3a64e2782d2) (w 0x388e1768e229c53 0x2cda715c9110a71 0x38b631584dd0246 0x2dd2717c3ef1bc9)) (q (w 0x13745e44b758cea 0x5a42758dec9c63 0x19d44668d110e9a 0x214418d862b1086) (w 0x38b2275c84f0fb2 0x18ac6888123122a 0x2fdc1ff83d2922b 0x14a4295863f0c82))) (q (q (w 0x1374091873d09a2 0x2334688880b1082 0x214418d862b0cea 0x16bc27586050fb2) (w 0x1dda1e9c84302d2 0x1d321ffc2d905c6 0x10b439f43d387a6 0x1cfe034809a89d7)) (q (w 0x307a6f6c9931bed 0x21243158d111326 0x21443ec8843119a 0x193a1e9c7f307a6) (w 0x2f7260fc29d0532 0x116c2ec4e2d9a22 0x163a719c60b0c22 0x29a432946bd8d7a))))) (q (q (q (q (w 0x18d433a8e2c94d3 0x231c6de4e358fb2 0x210c71a884a9b7b 0x344462e4e35919a) (w 0x21243658ded062a 0x80c71a86350cea 0xf4c42587d90f42 0x31763f988cd1086)) (q (w 0x2ee42cd83ff1b3d 0x21246f685db196a 0x212c3ec86350402 0x19d44668e3518ba) (w 0xf4e1e987f31086 0x233614982990565 0x256a62ec1230605 0x16442c98a2707fe))) (q (q (w 0x2c421ffc80d108e 0x31743a64b118d96 0x34443d0884b0406 0x289c29c4c5d8636) (w 0x214462e88409bdb 0x38b262ec7f30fb2 0x19cc3ec88410c6e 0x2132716c7f3109e)) (q (w 0x2c441f7820313be 0xffc41688491096 0x18dc62e83d30402 0x38b43d087d91082) (w 0xffe0c68e1287a7 0xf4a4efc07b1a75 0x37f43a6412d825a 0x13e45228e2087a7)))) (q (q (q (w 0x317616b8d329623 0x1fca6fec06902a1 0x37843bb43d387a6 0x4b416a82db1c06) (w 0x9347014e138402 0x4b470983870716 0x38b616f8ada9c27 0x216a71ac2c106e9)) (q (w 0x217271bc6270c52 0x95c36a4e398c4a 0x38f612189ee9c77 0xd5a5ddc1271775) (w 0x38fe1878313043e 0x239a59bc629166d 0x2f543344e418486 0x14a423784d09c87))) (q (q (w 0xcc634c833088df 0x132629484c90cc1 0x38e2330c4dd12e9 0xf0444f46998c52) (w 0x38e61fd83b692eb 0x218245fc603117d 0x42722c8950c5e 0x1a647224cd599aa)) (q (w 0x391631388688d33 0x1f1a723c6270f9d 0x20ba724c6030bfe 0x14a429684dd0846) (w 0x34d669a87409c97 0x2fc64ee8bf10df9 0x27764ee8a170e01 0x11b45f980d30ded))))))) (q (q (q (q (q (q (w 0x1c041ae86fa942f 0x6f40088d889c9b 0x179c175861e9b13 0x39462ed8a8a9c9f) (w 0x394e00a80110251 0x395631786331119 0x8ca72bc5910ca5 0x197c2374e598426)) (q (w 0x18cc434446f8cd2 0x3c1068c289cb7 0xf046214e5d84fa 0x18b441d4c43838e) (w 0x2ae41864e5f9072 0x31f643d8c7c9573 0x398641786331071 0x21a24efc24313bd))) (q (q (w 0xd043334e639a7a 0x1bc416086d89ccb 0x39a646e8ab89ccf 0x44735c1a10565) (w 0x1ec36e4e6d8016 0x141c48c4e6f8fe2 0x1a5c1ae876c9ce3 0x39d669e87589ce7)) (q (w 0x1b9269cc4dd1a71 0x1d7a73bc6f309ba 0x19e435b4ab39566 0x39e626f8a828d6f) (w 0x39ee6c48e530625 0xbcc73ec57511c9 0x13c427686a49cff 0x13c669e873289db)))) (q (q (q (w 0x3a0642186750fe5 0x2f22303c60706f1 0x18dc2374e83865e 0xf042b2446f8246) (w 0x16c605485b08acb 0x199a742c2570601 0x12dc727466786a2 0xb4e14182d29d0f)) (q (w 0x19a2744c62b10c1 0x164462c4e8b9182 0x3a3661b82b698b3 0x1cfa747c2bb1305) (w 0x18b442e473f8496 0x2b6a72ace5510b6 0x49c6f54e9191ba 0x3a4e034814e9bd7))) (q (q (w 0x356a3d4c0070f51 0x39ea6adc01111ba 0x546d74e7b8106 0x240974daf8016) (w 0x1a643344e95800e 0x3a6609187b29d2f 0x3a4a74dc06b0295 0x3140844e9d86a2)) (q (w 0x39b60418e6c9d3f 0x3a22735c1a51cd5 0x27944474e898c6e 0xdce15d837293cb) (w 0x2b625d8c2e11761 0x3702750c2d704d6 0x1df2751c38f0722 0x18f2752c127024a))))) (q (q (q (q (w 0x18dc4294ea78516 0x1d5c0e386d49d53 0x5d40be86d09d57 0x3abe0e387569d5b) (w 0x3ac617585df0c3d 0x38dc43086331121 0x1194235810a9c6f 0x2fa65f487be9d67)) (q (w 0x1a9a4bac60312e9 0x44a75ac013002e 0x248c4284eb7818e 0x212430087bc9247) (w 0x18cc3ac4eb99c92 0x2c00a86be9d77 0xf043984ebd8022 0xd441a78c809d7f))) (q (q (w 0x21242fd88869d83 0xd741bb4ec39326 0x1d742f987569d8b 0x267e4cf875a9d8f) (w 0x243a764c1750e4d 0x243e42a8779101e 0x15ea474c1e711d1 0x3b2e2e185c50172)) (q (w 0x20a766c6330fe9 0x19ec1864ecf8682 0x3b4645d86688cf7 0x2bea769c15d0e45) (w 0x8e46e64afb8406 0x137e26f87229dab 0x362276bc1270ed9 0x17e43e34ed9843a)))) (q (q (q (w 0x18d46c34edb8bfa 0x18d44464edd9902 0x212a64dcc9b0fce 0x173a76fc84d0c5a) (w 0x39e438f4ee18696 0x2244083888e9dc7 0x20c00a8e009dcb 0x3ba646586689dcf)) (q (w 0x359a775ce2512d1 0xb9c1768c310bee 0x217c2fb87be9ddb 0xd2c1a38edc9ddf) (w 0x1fa431a888e9de3 0x1d6431a87429de7 0x5740b386d09deb 0xd2c1a38d669def))) (q (q (w 0x223c319885e9df3 0x221431988589df7 0x3bfe0c583889dfb 0x217a780c29f0b89) (w 0x223c44b8737185a 0x18ac3f24c2d8fd2 0x18d431387ea9e07 0x1f5c46788389e0b)) (q (w 0x350e6a1875e9e0f 0x3c263d986350f91 0x12a60ac3331829 0x12e02e80bf07e2) (w 0x1760de80151cd9 0x2fe070898715b1 0x1b4a1f8c18b1531 0x1d0a4c3cef71866)))))) (q (q (q (q (q (w 0x2212619c7d700fe 0x3a244814e6d8bf2 0x320431587929207 0x18c431588949d13) (w 0x1fac31287e69e17 0x17dc3f44f0b9e16 0x4541884f0d8f66 0x5643964f0f83f2)) (q (w 0x37d66fa87d89e23 0x2bc2789ce090e59 0xaec3634af18406 0x3aec3a746c78b26) (w 0x3c5619a8de09d77 0x23e278bc257179d 0x93c02e4f198302 0x60453e838b0692))) (q (q (w 0xe1278dc2dd182e 0x114c2924f1d8492 0x28c22c82649e3f 0x2afc53f8ae90c7e) (w 0xc943148159026e 0x5a40b187008147 0x5a40bd86f688b3 0x1c2431b86fe9e43)) (q (w 0x1bf4300870e9e47 0x19a424784c89e4b 0xd3c64444c981a2 0x3ca616f81009e4f) (w 0x3612641c0151905 0x59c0b186cf048e 0x58c0ae86f49e57 0x1bdc0b787189e5b)))) (q (q (q (w 0x94c0ca4f2d9e5a 0x20f2797c387070a 0x30ba798c705093a 0x215c6414f338c66) (w 0x3cd624e87e89907 0x108c378849d0d9d 0x3cde294852b1e62 0x2f3a5f3c2d917cd)) (q (w 0x24cc46e8f399b12 0x3cf63748dae9e77 0x3cfe38b849d112d 0x20fa79acf350dfd) (w 0x35327a0c72709e6 0x3d0e296852909ba 0x3d1679b84dd1e7d 0x3d0a7a3c18516d5))) (q (q (w 0x6146644f439e8a 0x6141c54f45849a 0x1e3a7a5c24d1e93 0x6cc0f181ef171a) (w 0x5e437b4f4d85b6 0x58c3674f4f82ce 0x23e27a8cf4f0da6 0x17fc42c4f5385b6)) (q (w 0x1ec3724f559082 0x29bc63e4f57905e 0x3d6e4668d0c9eb3 0x20a5d7c575175d) (w 0x2bbe3658adb15de 0x30e27aec46d118d 0x31340414c398692 0x61412383829ebf))))) (q (q (q (q (w 0x3c0e7828f029ec3 0x1472782c1851531 0x2c3c7aa4f639aaa 0xd146414b0f88da) (w 0x2c3c4454f658692 0x20c4a74b0f8bfe 0x2c3c7948f5c9ecf 0xb7c5de4b0f891e)) (q (w 0x3c05789c89ebb 0x9cc65682b501d2 0x3bc478e8edc9393 0x3dae1e0851c9ed3) (w 0x3db65878bd51d15 0x1eaa770c1b71dc1 0x3d745de8f6f8d96 0x2c3c74b8f6d1ebb))) (q (q (w 0x135c6574f7197aa 0xc3c02b8529041a 0x123c0b182731172 0x265c6c44caf8672) (w 0x41c77088dd061a 0x32bc7b9c3391266 0x2722657cf6d1ee2 0x32bc16d846d01da)) (q (w 0x2c3c5ea8e971eda 0x32bc16d8f6d19f2 0xe141a48728961f 0x21443ec82491c12) (w 0xbc6224caf8eee 0x384a7b6c2b7090e 0x9340ca4e13830a 0x6cc1aa8387070a)))) (q (q (q (w 0x30bc4254f718362 0x1f64416812309ba 0x30be481884110a2 0x320c3c98a2f1901) (w 0x74c0038398945f 0x168428482b70822 0x8a4115847b06b2 0xe1458f861d0692)) (q (w 0x2bbc56d82491a0e 0xd6622482df1332 0xd2423f899d15a9 0x9240728385079a) (w 0x58c2908aef1eda 0xd6416f8c351332 0xfbc51743598a42 0xe666418d8d1b0e))) (q (q (w 0x36843f58d6b0e41 0xc541a4890317aa 0x9ac1cc8249070a 0x28be21c8adb04ae) (w 0x21cc577c5f31a79 0x320c6c68d871ace 0x327c7254d6b8106 0x3cdc7a18e7710c2)) (q (w 0xd241c481851c97 0x2a946164e778492 0x58c552c521133a 0xb5473b8d6a9e87) (w 0x3d0c3658a2f1916 0x30bc1ac80ed17aa 0x2b42517c163161e 0x1b2c57f83ad1806)))))))))) (q (q (q (q (q (q (w 0x30bc1ac8dd7145e 0xd247b04359961e 0x58c0768e4a945f 0x91c61c8aa49ad7) (w 0x58c0768e4b0732 0x3dc47a58e4a8733 0x30e636585ca954b 0x6c4575892508f6)) (q (w 0x2b0458f4e7785b6 0x15d40fb4f439a0e 0x3d0c61a8043049e 0xb6c0728e77055e) (w 0x7a4683861c986b 0x30d415a82b71eda 0xb6c2908f711e8a 0x9347a48f70986b))) (q (q (w 0xb6c2908aa49cef 0x3b46178359186a 0x30621accb0f02c6 0x17cc3f44aa5830a) (w 0x6cc31d4c198fc6 0x30be16a8d8a8c77 0x9cc15a82df1edd 0x362e5608a6a986b)) (q (w 0x1e7415a86cb19f6 0x3d7416d8aeb03d2 0xd661ac8273132e 0x2e647a1c5a30c39) (w 0x2c413f8293052e 0x3d261ac82df1c5a 0x327c64e8ae91125 0x14a479a8f3f093a)))) (q (q (q (w 0x14847258f05133a 0x2ba60b180ed17aa 0x32763c98f591acd 0x392e2f885f3110d) (w 0xe625b9c34916e5 0xe6656d82d51e92 0x2ba2782c5f91125 0x3d241cc8359055a)) (q (w 0xb7c6b1878e8733 0x20ec21186ee9e6b 0xa4c2d18b989e7f 0x3d26595800904fe) (w 0xb7c15a82b71e6a 0xd641cc8d6b1e6b 0xe141498d529ad7 0xad415b8d6b04a6))) (q (q (w 0x21326b5c3590732 0x3d2e428884f14de 0xae400480b91889 0x1e0c41e4f59973a) (w 0x353479f8a6f0de2 0x16b411680990a5a 0x1214244845f114a 0xbc0138a1b0492)) (q (w 0x74c4698c9d0042 0x35ac16a8f4b1eb2 0xe6479a8bd50a42 0x3b40b18b0f06b2) (w 0x225c70487368043 0x80c448422d8fd2 0xbc62443998fd6 0x120c2428b0b173a))))) (q (q (q (q (w 0x7a43c78ae8914b 0x840d982db1a1a 0x2ff4748402186b2 0x25fa50dc2df1332) (w 0x222444b88930bf2 0x2ba47258e9695d3 0xd640108bd51436 0x392c78288888043)) (q (w 0x265e1348996973b 0x35ea624cb9d0cd1 0x312464ec2db0366 0x20ea6b5cbd50d32) (w 0x826bdc8370bf2 0xe0a010c3591ad6 0x22321acc337030a 0x164c5344d6b9cda))) (q (q (w 0x29a60838ef91ace 0x21ca725c34b1e39 0x2b6c72580831526 0x164c58e8a8c9e0b) (w 0x216400881230696 0x19a42f987e30d4e 0x172c2e284390aaa 0x39478280e3055a)) (q (w 0x2dc4534810717ba 0x334a534c8c10d96 0x164c12485ad11b6 0x209c6b388d3151b) (w 0x41c77c887f109e 0x3b7477886c6963b 0x36f2363c65f1ed2 0x2c51f4bdd820e)))) (q (q (q (w 0xd2c5464dbd8106 0x25243658b711b7a 0x141a469c10711a6 0x154c48c864f069a) (w 0x234c546c5550766 0x2c743638bdd0786 0x1b2c5b8852114d2 0x1cdc08b83028d8f)) (q (w 0x29a63f489e5111e 0x22144ca82031b21 0x230472185f30fc6 0xc541a68bd514d2) (w 0x1b1c16d824f070a 0x1ea2363c10717aa 0x164c59c8b1d8276 0x15c0d1820d15c6))) (q (q (w 0x2f3c187839b1616 0x1b1c139833914d6 0x2c48046c78d96 0x3122480c011037a) (w 0x41c5ea8bdd9936 0x2c3c01086c71937 0xb6c67c4ef182c6 0x1b1c7788cf99ee6)) (q (w 0x1b1e0108b0f02c6 0x8dc2ae8a87193d 0x2284798807f0cd2 0x2794447852117aa) (w 0x327a587c1071de6 0x172c08a8efb1946 0x9cc3658f31061e 0x223c587833919f2)))))) (w 0x3b408386c7093a 0x2a8c42c40218042 0x6c78e62 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,16617195862012035674647215093927985158),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,4353827965996720799751),(16,477900168243207539109505785881),(24,136127569817955574348880391086603411529738),(25,36573252854964684002082833),(29,65289410570967669760229511),(32,7822338328240803946633),(35,1049431082355728518),(37,360630428254605757145961990680317421237181017301181628031546404487174),(46,8412544060560386654376),(64,1179791),(65,1026919683100868776),(81,11693407058573287926783767231679517232101568233489),(85,8117414157133615882380),(95,534855084556336815274632355976),(121,4243165518152532975645),(128,139104932602040),(131,16980582593),(141,27808651428791457931272211),(149,12483526811),(150,117660630597718),(158,121508115734677),(181,136355885326525),(207,64878166204451),(208,873790146729820294),(209,873792345753075846),(210,873796743799586950),(211,124804368777350),(212,14905419600110310195234),(213,873791246241448070),(214,873793445264703622),(215,873797843311214726),(222,107214464712872),(228,2089335797133173826439968242941962),(230,10847144907794660253702),(231,10847144912192706764806),(233,11275657350),(234,12215181446),(253,2028404386284037923464322595741730),(256,117660227911766),(258,2170465435547780508135207559380998),(261,12483657899),(262,11544125578),(278,76171477058537498595442719),(298,864792845160382608),(306,36272091640008663909163026),(307,11289920815357093109778),(316,837769598330101906),(317,1089973376620331187),(318,1089971177462849682),(319,1089973376486105234),(323,4501275802401721540637),(327,1427417854162581457445396562946634865632149570),(360,4501275802401184669725),(361,2434136757675242934504849286643736),(383,549472143847866410),(384,549472143847866394),(385,3947882487940049616922),(395,4722659249284574347289),(404,123617277192009961460531234),(406,123315045737123898500644930),(408,2515266397298923014271456770277404),(428,7121285486749087408273),(432,105565600006207),(433,4612167936026263920666),(434,12483739711),(440,19647332235249081506856985),(441,6825871803763126665264),(445,3948017612972643278879),(460,1135009369000632363),(465,14794739153262386675778),(479,139104932429854),(481,1139544311555875029),(484,12027736546106405347334),(486,13423403142),(488,108807751515375703471489062),(489,117660629778465),(492,8412710711340798935190),(495,136903225057464),(504,106115221364881),(506,12175328513094859710474),(507,1671371),(508,136355079848104),(510,549497984988717133),(511,8412728728487013326993),(521,3948026620171965292614),(539,837769589873303595),(545,12470512451469814947858),(549,133055269994707),(550,117661972979858),(551,133055135768722),(552,133055269986450),(553,1581119),(556,864774697848676383),(567,21269615559050744215693932671453626399),(603,9187505488733100589209),(612,21270041497080665599394924525900783641),(623,7084252339178893434944),(629,1026937277300359313),(630,123314123386407213708361757),(632,47152829862928196569645084),(644,138553499295900),(645,8412683683694915035271),(648,3800466176182080364561),(649,35667112144807742734065689),(654,4353827965996116467737),(658,6308741166),(659,4501550554417738793022),(674,58829174300702),(678,297140974714950986839901093940),(690,35667149065317487917588527),(695,259998239548003133278107533346),(696,71334297995519290030301324),(700,436884901674221593),(701,837771247731761298),(710,269902968788159846498022473772),(711,1639378441399271468),(715,1139531665762648237),(716,138554371711148),(728,37178785865093753489162280),(734,1008912432088178718),(743,9335169527058145902765),(747,13724918087124272185396),(748,13724936101522781667380),(756,68917073748281861346967709),(757,1117027414004367540),(758,1135041812513841332),(759,1135043461982617780),(771,316949224453826638554708967456),(772,316950433490470847659435851833),(797,1135043461848121513),(813,133605763907630),(816,4722929496601251242044),(819,139102986281117),(827,14905550244087023272000),(828,14351864145614343323654),(829,465521978325794411181817249814),(830,2312442300355490579888528234397714),(831,15089887040847405711394),(832,14315123789751604543522),(833,14499591230488700059682),(834,14647165183078376472610),(835,14794739135668052885538),(836,14757976291497346859072),(837,1139547611231617208),(840,3186995),(842,16711983320),(843,80273610948654),(844,16913416315),(845,80273610948638),(846,8302007728900605739158),(847,14647165200672710262850),(848,3318087),(849,14942313105852063088706),(850,15052993570294320398402),(851,80273610948710),(853,282280555275775397087943393298),(856,1089951383434608754),(859,13466420430076284846086),(861,1094477526137757873),(862,307042076661049923723839471650),(863,702641815480746012),(864,4612122919274195460125),(866,1116972981198831736),(867,47152829790873902073446432),(868,80273610948714),(869,227),(870,136355885244595),(874,544971292731129894),(892,684627416971264024),(909,9334921798841869369497),(926,414381198463688735),(927,7674624745370176069774),(944,6752183951195412414550),(946,819735405792378934),(948,837749804301860922),(950,864771402066083904),(951,9335079445721696051394),(953,80273610948686),(955,963869287847886934),(957,80273610948698),(958,1008886590141939808),(959,64080595611984007657504902),(961,4722803380417313628177),(963,563003285842886688),(965,122408203798455938494070850),(967,623997044361371742119478616244),(969,1135006073687965820),(971,1121523865061171369),(972,623997044361322215168565248160),(974,9298276039460415529140),(980,10470252679),(981,76171477315281164759933111),(1035,133605831188693),(1100,1026942225639678146),(1101,2287612463763440263185),(1102,38688024583651682209234961),(1103,4353895526037841174575),(1104,1117015863091576921),(1105,133605831123122),(1106,8929197027404918743190),(1107,8412692696941886718105),(1108,12886392895),(1109,436897547735801887),(1110,102261426741275),(1111,576525629798441019),(1112,824256599552082054),(1113,837771247530205330),(1114,3800308532600855978026),(1115,124806650757288),(1116,1094478076094898346),(1117,12886425663),(1118,1491007),(1119,391843957598208031),(1120,1523835),(1121,8301958174457740894356),(1122,14362288247),(1123,16644751479),(1124,136353804632183),(1125,16644489335),(1126,103916131229862),(1127,3947882487389555646478),(1128,123158188392481),(1129,626471110534627685467914829974),(1130,8965991420966902775942),(1131,282280554095039643588122443794),(1132,1135043461982617785),(1133,118211527385238),(1134,8412557571359201657000),(1135,139104596877450),(1136,38690238206454625577926688),(1137,4612122903329330626591),(1138,1121523864993988761),(1139,4722659249833994616863),(1140,1368201),(1141,136905573990601),(1142,75264635309058112911671490),(1143,1139513522008596634),(1144,963850593868234838),(1145,562985691509030944),(1146,1139547610761887925),(1147,1121520015226888345),(1148,106115221495968),(1149,123709555286176),(1150,123158188269598),(1151,1008911879848861720),(1152,1026919682631073959),(1153,16912957563),(1154,1008911882130563130),(1155,138553499058305),(1156,123158188269658),(1157,707150362641645626),(1158,1134987379708313724),(1159,27203930336646697224339496),(1160,9335079445721964413122),(1161,1139531664957218976),(1162,4928942484119923925065414379790367),(1163,6825826766117115576342),(1164,16980418780),(1165,136351656632398),(1166,517971138665267270),(1167,117659958960158),(1168,9150548936445525671993),(1169,1135024766056366199),(1170,9187573042176412975271),(1171,1117015867252465760),(1172,1121496924475826326),(1173,7121285487298574753916),(1174,4722929496602459209788),(1175,14315123807345938333762),(1176,1013431426219999262),(1177,16980418748),(1178,136353804115998),(1179,1013429225385042039),(1180,136347428249630),(1181,136351656632350),(1182,869297544769192109),(1183,133606032556210),(1184,16309330098),(1185,1139516821147631770),(1186,103366643826827),(1187,133047819984926),(1188,14430003350),(1189,1116998272918937664),(1190,1117015865104982112),(1191,1139547611231699122),(1192,4464548950739855573017),(1193,138547123134494),(1194,136352327803005),(1195,136352327802910),(1196,1135041812513890484),(1197,9335174021313803600056),(1198,4243215040154167599151),(1199,1117010363989803073),(1200,1139534415615631438),(1201,1139547611231748312),(1202,68009899673635633255907392),(1203,138555109933185),(1204,136354475286558),(1205,136354475802753),(1206,1117015865105063990),(1207,36876185524866361928048666),(1208,106115489964192),(1209,139101174341792),(1210,3800470679781707800623),(1211,12483018798),(1212,1116978477884440669),(1213,507950),(1214,1135007723424800798),(1215,4722929497701970853950),(1216,1572927),(1217,4722659247634971361311),(1218,1008869545362612320),(1219,85771571437601),(1220,1008892084880662555),(1221,136354475286630),(1222,16309330130),(1223,216198623187427342),(1224,118211795427475),(1225,133055269232743),(1226,102265051201563),(1227,106115422937269),(1228,16711983288),(1229,842274297670213779),(1230,138553498763357),(1231,73144734984644371952394270),(1232,36574359866791184122036249),(1233,4611978786491785805853),(1234,563014831117656126),(1235,1116994424628682904),(1236,38690090871222504845148185),(1237,517946946456313882),(1238,6494024117452704669832),(1239,1116998273120780461),(1240,38690238436167346182168605),(1241,100061598310439),(1242,544999333096251417),(1243,36876591452328370553446455),(1244,6604483882421530288226),(1245,65289669010057027776749704),(1246,9298010295746184970396),(1247,138554371571884),(1248,102816753819802),(1249,38690238463185095320100893),(1250,770149624295243790),(1251,3947882487389488463886),(1252,8966081492959786098840),(1253,74960522106096258303393944),(1254,9335174031210079281335),(1255,1135043453391888414),(1256,35665599327128518891135001),(1257,4543636120656770663315433423421471),(1258,797171222059466766),(1259,4543636121564276837891334390202390),(1260,6604465837232668205078),(1261,6973445756352803045408),(1262,1116998270905163831),(1263,355820107844632593),(1264,623980117333645621125818163356),(1265,9298028310144627318940),(1266,136351925076011),(1267,35667111987164711735386134),(1268,38690090871222504912248857),(1269,3800308532600788828174),(1270,869291496716894365),(1271,38690090632502035633012768),(1272,35667111987164711735410735),(1273,8929197027406663803080),(1274,67706708771828323725033504),(1275,42041297813759992265004813484311380000),(1276,864757652734271518),(1277,3800308532600855977998),(1278,4353683833214512390169),(1279,36574359754197344811474969),(1280,68916704763853643288092819),(1281,4243237584542865252399),(1282,139104060407989),(1283,1067420189077553226),(1284,106115490046121),(1285,6973418733105569939482),(1286,6604465837232668205094),(1287,1135030814645682332),(1288,606664069463339737252917084306),(1289,102816283836554),(1290,1139544860908855483),(1291,819738700904062999),(1292,12885680192),(1293,1121502422638190760),(1294,8412710712439907877058),(1295,972895728220422279),(1296,118211594494102),(1297,9039931536143424225474),(1298,8412728726839155589314),(1299,9187505493132019597506),(1300,486447590205251631),(1301,58032940865028971502764074),(1302,1116998273120706712),(1303,869295894763380881),(1304,1135044011537137865),(1305,4243233079294842822703),(1306,302093037177474007727421743159),(1307,7084382990303170535576),(1308,7084382990303103352984),(1309,1022384192871030858),(1310,12416508038),(1311,100617260548230),(1312,824243954027487366),(1313,106115020226720),(1314,1026944424327389378),(1315,9298280542513307254996),(1316,40377896820013243709394736621514317862),(1317,1094477526070509718),(1318,123709555318944),(1319,1094477526070542490),(1320,869297544030929050),(1321,106115221528736),(1322,123709823721632),(1323,139104060383445),(1324,648552434423423018),(1325,1139547611231781084),(1326,79170072223793),(1327,9039899997201130422428),(1328,76473561164692741804105885),(1329,136905573990569),(1330,819734300642762767),(1331,8154384215269987958920),(1332,74960263707529945513689119),(1333,1094498968359362743),(1334,1013430876196315281),(1335,563016481593081918),(1336,4353697344013394558998),(1337,1121520016703504534),(1338,100616656593031),(1339,4464404833902378024992),(1340,1121515067826962569),(1341,819754099772031030),(1342,869298094524833945),(1343,562999986703556637),(1344,8412728726838417309849),(1345,3948017612972643049501),(1346,4612167953620597465117),(1347,4501487493027436552234),(1348,134702725243050),(1349,1099011914909532372),(1350,1139536614840238273),(1351,70427603630808318149271692),(1352,563003285842771994),(1353,4722915988551550877758),(1354,9039931532844889342146),(1355,1099011914909311159),(1356,106115221422225),(1357,1121515068766970065),(1358,604188189162971132675796426774),(1359,3579091732100301332494),(1360,3579091732100301447185),(1362,106114483200145),(1363,1139547610761887957),(1364,4353895520541424082966),(1365,4353683833214512390166),(1366,869297544769020057),(1367,55616491349509745386070151),(1368,12214329390),(1369,138544975421470),(1370,4722929497700561543230),(1371,9335174025709970989229),(1372,103366643826860),(1373,1022381993579307078),(1374,76473745596118426715701408),(1375,4612095880082298912797),(1376,14564352151),(1377,118761685926023),(1378,4722911482202070376473),(1379,1049444827861950624),(1380,106115489931424),(1381,1013416031648391321),(1382,1008905284121591904),(1383,1139544861982597307),(1384,972895731106513090),(1385,4722915978655342190654),(1386,8006463442074871758880),(1387,1121520017039089872),(1388,968375087236792473),(1389,101167352135848),(1390,4464548966684519170080),(1391,76171514204269013099806900),(1392,36875705900513246224801823),(1393,106115422855328),(1394,4612235510914348630090),(1395,103366643851442),(1396,76171477310723684565762110),(1397,869295345343209638),(1398,950360688727310483),(1399,38690090821675762387116094),(1400,36876185511338519071940639),(1401,4612235507615209349149),(1402,5719040153687721467986),(1403,4722915978655341985847),(1404,75264598406563314047271062),(1405,302089711708894155436793913375),(1406,614085967264501865862003212471),(1407,9298276039463033012434),(1408,38688024583653881836445721),(1409,38689205319407381657149465),(1410,9187491976835109552322),(1411,4353900032388126924879),(1412,3468402267055859392541),(1413,14161469587),(1414,8302003224201265742018),(1416,75264044999739702894657693),(1417,1139544312227045589),(1418,1094478076094898330),(1419,1049444828667314345),(1420,85768014356507),(1421,4464404833902377828377),(1422,121506840666247),(1423,1121530462130938039),(1424,3579091739248066830368),(1425,4722897966455855996990),(1426,123708816728209),(1427,36876185524866912287866959),(1428,1121523863249158325),(1429,136904835391622),(1430,94018714427538),(1431,6936818042713121456274),(1432,6936818042712114741386),(1433,7121253957703136583710),(1434,98967590600750),(1435,4929066279031579845472555744329754),(1436,1139540462862344379),(1437,828762948696940713),(1438,9335169527061367455956),(1439,35667554695511681882382361),(1440,3468402267056396263453),(1441,6604483882421530288210),(1442,4243174525901812154442),(1443,4464643538428000198681),(1444,869298094457725081),(1445,118211594018951),(1446,38690238463189493366661149),(1447,1139544860908806301),(1448,901257829801652386657408204843),(1449,3579091739248066830365),(1450,778331),(1451,4722911481652784619582),(1452,63775338472162517446254671),(1453,9335079443521531822237),(1454,7785075489943191248970),(1455,9335169527061367455961),(1456,118761684885575),(1457,1139516820409286813),(1458,1089989871509602502),(1459,7785075489943191248922),(1460,14942785992609566883906),(1461,106115489857681),(1462,1139516819335520401),(1463,972895730301067417),(1464,1139544311555612853),(1465,8412584596254762442891),(1466,3578961118364319547423),(1467,1139531664957333621),(1468,1139513522008572042),(1469,1139516821147566234),(1470,76473524199153047258488986),(1471,9298276040561604878514),(1472,1089975025887764626),(1473,1139544311555645621),(1474,8412728728488221622432),(1475,8412728728488422949024),(1476,133055337078985),(1477,1139547061408727245),(1478,1094477526137757862),(1479,3948026620171965292558),(1480,56630687883294),(1481,2434178864865468816020628893401122),(1482,73450582312183786861117594),(1483,972895730502123655),(1484,1121502422705299632),(1485,139104597278925),(1486,16644980855),(1487,9187505488733838868674),(1488,1121502421899804825),(1489,76171514204269013838307544),(1490,1139547610493149365),(1491,1139547609687875765),(1492,8929070911221921120426),(1493,842273746773524627),(1494,1135041812513849533),(1495,136903694672041),(1496,65288746528717261354746001),(1497,1121529911972421813),(1498,4243215057748501389391),(1499,53199119357155448965939336),(1500,139104597016749),(1501,68915671624569631903293579),(1502,1094477526137757864),(1503,3579091739248066830361),(1504,1062977069368320145),(1505,127557107556497),(1506,64383048328715367900954771),(1507,8707908152266621132961),(1508,563016481593065532),(1509,1139544311153000629),(1510,1008927826257715356),(1511,1139516821147631786),(1512,1121502422705299616),(1513,1094493471136735379),(1514,63),(1515,851282596369686674),(1516,133055471313042),(1517,517963990832963606),(1518,9150675033932933349438),(1519,4243161012903637934105),(1520,116009685147786),(1521,626472622208469602207069176002),(1522,9335174027911947329752),(1523,1139547609419407541),(1524,12214820918),(1525,1139544312226742453),(1526,1139544861781491921),(1527,616555801939071663091001532552),(1528,1116992773347090489),(1529,963870386016215063),(1530,873792346357121158),(1531,37783433282878050847334432),(1532,117269494144196338226946082),(1533,8412728729037172129949),(1534,1121502422638190765),(1535,122105197422654854925770786),(1536,1139540463198052540),(1537,133605831155925),(1538,1139540462862295197),(1539,4611978784841914384401),(1540,119311374639250),(1541,1139544860908757171),(1542,1139544860908757149),(1543,1094478076094881962),(1544,869291496448458905),(1545,869287647553724561),(1546,869297544567718041),(1547,106115020071065),(1548,136351925067834),(1549,1094478076094660755),(1550,869295895300276381),(1551,139104060121269),(1552,7121294492848293650486),(1553,139102986313901),(1554,1121529913046163637),(1555,7121294495598012334134),(1556,103366643761299),(1557,544755278406032920444406988938),(1558,9298276008122253246511),(1559,76171292622637906039029932),(1560,869296444452053046),(1561,102258474082319),(1562,9298253493974487982230),(1563,752135225852944398),(1564,16309174450),(1565,36574359754197344006168601),(1566,299617156619049190687030632473),(1567,873796744135131270),(1568,8966135548799832473746),(1569,34760565381070958293868591),(1570,118211594076294),(1571,684600475714592801),(1572,9150675002046693490750),(1573,9335151502765642449052),(1574,15369437304),(1575,1139540460714762419),(1576,106115422945453),(1577,128107534688406),(1578,134706416558269),(1579,36876185380734129878220847),(1580,9335174025712118735053),(1581,1008906378531954727),(1582,65288746582760457151651976),(1583,38688024583653881232490513),(1584,79170139185167),(1585,9664061455),(1586,1121502422369714342),(1587,1099011914909556950),(1588,106114214731921),(1589,53332354015257),(1590,85767141941275),(1591,102265051004955),(1592,1121530463204548777),(1593,117659958960218),(1594,554660008826812758685718421535),(1595,1089933785140699151),(1596,76170628643448889009602715),(1597,105557411618831),(1598,1089970077414260850),(1599,98967590600734),(1600,837768498281513018),(1601,98967590600794),(1602,819708464736944157),(1603,9335169527061367193780),(1604,864790096045736000),(1605,9298276039463032791218),(1606,36876480731324934110437418),(1607,38689205319407381053177873),(1608,963875878675734592),(1609,102816753819818),(1610,76473487157030168680571050),(1611,121510397894802),(1612,76473708765660331235451051),(1613,9335142478522212155486),(1614,9298280542510689738921),(1615,1116976276981891161),(1616,1094492917018550406),(1618,1121502422503882858),(1619,73146948904731627220058258),(1620,846779545893945483),(1621,12214550591),(1622,1094477526137757831),(1623,41875022780781108457922072901082038303),(1624,9298172441827256565916),(1625,117659958689855),(1626,1139547611231781052),(1627,9150688559029829476539),(1628,435806883542358030672054009992),(1629,846779546162536602),(1630,869297544769216672),(1631,58337570707446325763637278),(1632,7121289991998317871264),(1633,869297544567799968),(1634,105565330817087),(1635,138553297805468),(1636,1121502421899878560),(1637,1099011912359174291),(1638,7969961829223346929810),(1639,8412728724089973784721),(1640,68915671629080378624761991),(1641,76473265980763713637466300),(1642,9039931519648602062987),(1643,16912441374),(1644,1013431425616011294),(1645,98967925956638),(1646,65289410570967669760229521),(1647,1139516821147680944),(1648,1121526063547621552),(1649,9298280542513306992820),(1650,9150648024434629542056),(1651,1139547610761617589),(1652,9150422813659485626426),(1653,102816753819820),(1654,436899747295928345),(1655,344407132251434698095235224821247176564905),(1656,1062977069368418473),(1657,8412728728488490205378),(1658,9150404799260976144438),(1659,292188609098676389906676637721),(1660,1139543759585239223),(1661,1121523865061171383),(1662,547227530046654106857019760669),(1663,1117015867252736089),(1664,1134975281925840971),(1665,869295345208991904),(1666,1089987120784113843),(1667,134704335896755),(1668,1103483076057931942),(1669,1049457474863251650),(1670,8929061902373466046630),(1671,941344690761965702),(1672,516155),(1673,869298643206905886),(1674,8412728718041652920473),(1675,106114953125918),(1676,123709084262415),(1677,1121502422503882782),(1678,1121520015226929305),(1679,4612235521359776063548),(1680,963875885588070463),(1681,1121502422637977753),(1682,896308694488260742),(1683,869294795721678902),(1684,38689205319406831901335581),(1685,7121262966551994310710),(1686,68917073721255315042222240),(1687,4612167936026263937053),(1688,4612235490020875821085),(1689,65288783476248604570755208),(1690,100059182391311),(1691,4501419935184466886730),(1692,4722929486155488034848),(1693,292760367212609550),(1694,4722897966455654572094),(1695,544983389170819097),(1696,74960522101592658407694488),(1697,1135030261869674529),(1698,9298276039463032750258),(1699,4612235521359776063517),(1700,4612231017210325729309),(1701,1139516820879220912),(1702,1134986279256858705),(1703,58032682556559948887285824),(1704,1013416030842986649),(1705,8929061900174174257319),(1706,138546787311687),(1707,972895730435014790),(1708,1094498966211616915),(1709,626466575550026989830371754123),(1710,7084252339176946802713),(1711,869283245211238416),(1712,7121289989798690553902),(1713,9187523484988258820246),(1714,7121271967153038532638),(1715,1116991675178483832),(1716,4501492001574866247722),(1717,16241320042),(1718,8265136729060617158800),(1719,9335065932719629418634),(1720,846779546229465235),(1721,80273610948671),(1722,995384038737985674),(1723,9187491977930661314694),(1724,842270998262898835),(1725,16241320014),(1726,968374535332282392),(1727,73450582447309368270971031),(1728,851249057170874460),(1729,616567892008974100318041473176),(1730,810742502202212376),(1731,98967590600810),(1732,1026919682631098536),(1733,8966135552648190288023),(1734,98967590600782),(1735,100060793004071),(1736,549472143847800858),(1737,6973418741901662961693),(1738,486447588594638895),(1739,85765866643483),(1740,4243233079294843084879),(1741,481917598943272974),(1742,4243237584543737667631),(1743,1139547611231748280),(1744,386274166782203405514930774047),(1745,8929188004256167878714),(1746,123152483745867),(1747,5608057922228349820951),(1748,16241319991),(1749,1008885483583037465),(1750,265738769448386574),(1751,8412526040113757683728),(1752,98967590600806),(1753,1139516820946329760),(1754,4464630029828476887065),(1755,101167352053811),(1756,3947868970543292342289),(1757,1116992771199459367),(1758,8412539555310954938518),(1759,73144218426251469790765073),(1760,355825057190371342),(1761,31133308234819161901359135),(1762,35666521691354353029660703),(1763,3800421135787424473102),(1764,38688024583653881769353241),(1765,1103505066894467201),(1766,355810761995763743),(1767,5111721881337825933207185560600721),(1768,38688024556625135636045841),(1769,3468397761257611583502),(1770,6714894098445988388878),(1771,138555110088899),(1772,8965986917367544127627),(1773,1121498023584800846),(1774,1099011913835569335),(1775,972895731106341011),(1776,869298093786661009),(1777,3800452665383265624078),(1778,3468402267055859392538),(1779,409860555399315482),(1780,963817602411536399),(1781,7896048723000072126550),(1782,75264044999739153810210976),(1783,1121530462734844057),(1784,4722659249834733010976),(1785,562985691509096480),(1786,7896044218846057586715),(1787,576527830432333883),(1788,68917073725751215135105169),(1789,68917073626653331433922705),(1790,66497856833787026402869393),(1791,4501492001575336108111),(1792,1094498968627724434),(1793,7896075762190894997590),(1794,7896075755043331186774),(1795,1121529912375124149),(1796,562982392370028573),(1797,626471110018015262564363714617),(1798,76473745636652473770516674),(1799,1013430876934242449),(1800,9187505493132220842144),(1801,7896075760540889260118),(1802,1139547611231649980),(1803,9335043399330544656560),(1804,3984978655114472939567),(1805,4501523500931586908202),(1806,1121502422705283232),(1807,616558824216758743311718809686),(1808,75264044999732556069077149),(1809,64684652625860011723268182),(1810,2914864812664348262431),(1811,963823652343128097),(1812,963870386016665623),(1813,76472970819351583693226144),(1814,1121502422369714344),(1815,32342234076958386618327066),(1816,4612231017210728636476),(1817,7545373322689643506665528953864244),(1818,38690090632502035968614432),(1819,2064507),(1820,1026937276696379469),(1821,806210858115325990),(1822,316949222461456675905573486609),(1823,76169411027718040785748122),(1824,38688024574639534145527825),(1825,70376932425822),(1826,123153691926624),(1827,1135007169910759478),(1828,12214788183),(1829,139101174431917),(1830,105563317329944),(1831,1139547609419391129),(1832,9335174031210079502548),(1833,8412526040113757782171),(1834,1982587),(1835,139102986543292),(1836,2287671011108687552526),(1837,123153557487707),(1838,73146948904729977818603692),(1839,16241352782),(1840,1007694),(1841,67704568796379642124165182),(1842,139102986395821),(1843,9150404794861318774800),(1844,8412562077158120718504),(1845,7158165463545855164550),(1846,7986897002),(1847,864770297587687439),(1848,9335083948771232022684),(1849,864771402066083903),(1850,4722897957658756104222),(1851,623989486767011060931932389521),(1852,3948040130970779901981),(1853,8412557569709464420508),(1854,1121514517064655001),(1855,136903627448473),(1856,1008923977161121878),(1857,4612231017210392879133),(1858,806211407535628314),(1859,76473745596106880903979161),(1860,9297996781647895527547),(1861,837739907354705982),(1862,55617339886177951920021518),(1863,6825871803762186911775),(1864,8412557571909225906344),(1865,66497856833787026402918545),(1866,12483518599),(1867,9298248954636101468222),(1868,6863008500583537827867),(1869,66498483964537087903039633),(1870,76472675437228434505547921),(1871,55617266144289887205113992),(1872,1094492919233421465),(1873,43435205845006),(1874,8264983604474263158880),(1875,38690238463185093172600885),(1876,123153557487675),(1877,4464404830053416165406),(1878,702640713217089569),(1879,30239724199966),(1880,1121529912375025817),(1881,8154420235271450837128),(1882,13087326310),(1883,65289853400915678606860424),(1884,14362787959),(1885,1007646),(1886,8412526040113757782044),(1887,702609375927787548),(1888,9334903783892463099962),(1889,16242098295),(1890,4722659249833994739744),(1891,16643973150),(1892,702614873418768417),(1893,9003105606937009922230),(1894,105561371533376),(1895,76472970657206052846985384),(1896,7084387464212091158622),(1897,7084252339176946802719),(1898,797180567908302879),(1899,58035339130936131205513280),(1900,1026919682966642856),(1901,12214788211),(1902,837768498281513083),(1903,133055269265494),(1904,1139547061408506029),(1905,450657326354883521571874848799),(1906,106111194562666),(1907,73450656274817509529845928),(1908,9150404786069051260990),(1909,614085964091062825059390668838),(1910,9150454357004389654647),(1911,136351656632410),(1913,136351925100664),(1914,12483256350),(1915,702640713216827423),(1917,16644006008),(1918,1007718),(1919,869298093987930257),(1920,1094498966950027442),(1921,138550948372603),(1923,6862540110278970171406),(1924,102266796204086),(1925,138554706968699),(1926,1116994974384054330),(1927,103366642720795),(1928,8264843959342521901073),(1929,67705601845572965102927903),(1930,869297544030847121),(1931,1139516821147566131),(1932,869295894494945433),(1933,1026926830194761881),(1935,12952780846),(1936,83569393803297),(1937,102264782938136),(1938,100065759649816),(1939,76471642491624498616574016),(1940,139104932602039),(1941,477899263356943534823896784927),(1942,85772108308513),(1943,8265010643116403949720),(1944,1116976276981882958),(1945,3948026620722459303962),(1947,614064203979932779571881672736),(1948,626466575771405937512113602728),(1949,626455997486016870419141066920),(1950,810742502202146832),(1951,1089950282312065105),(1952,1134992874514653262),(1953,136905573728433),(1954,1121502421430018193),(1955,106115489833105),(1956,616567288173258097308430917799),(1958,76171513983567890065268905),(1959,83569393541137),(1960,83572548182049),(1961,106115154387104),(1962,14362271834),(1963,79170877382671),(1965,8929075414271926919334),(1967,6789212565475876470904),(1969,76166901959725058355355673),(1970,869298643206905946),(1971,626472924476817994559859818664),(1973,35667112104275346087731225),(1974,968389380955103382),(1975,9298276039460415545527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576334,get4 s2576334 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576334 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xacc56d81e30709 0x2b6c004827e9547 0x179c68681e903a6 0x68a13fccfb0c3e) (w 0x2c3e59c8389163a 0x2c760108ab30a51 0x14841c38e771a25 0x31fa651c02101da)) (q (w 0x328c16a82db154a 0x3cb47a786d30042 0x840768b1d02aa 0x2b6c6838ad0963b) (w 0x33ec30f85750ae6 0x1d3424e875d05be 0x1d2458e8489091e 0x9ac63f4b1d8042))) (q (q (w 0x3ca458e4ca395b6 0x2f5477a8668963b 0x2c743ae87570be6 0x2bc5fa4b1d8042) (w 0x16f4187830d056a 0x16f63a48273195a 0x14842de897f0eb5 0x3be664e8a1a9de3)) (q (w 0x1d6c3ab85f91de1 0x2c745ea85210b7a 0x1d6a778c0210ebe 0xb7c3ae8a6f1ede) (w 0x845ea875f1de2 0x16f467c4ef1963a 0x3bc458e80210a42 0x88405b8b0e8b7b)))) (q (q (q (w 0x22e4535830f043a 0x2c3e19c82731bb2 0xb6c63f86cb19f2 0x2c7477885bd05aa) (w 0x3192010c0210e92 0x2c2dec0150342 0xd2400881bd0106 0x305c6d74b1d982e)) (q (w 0x36be0b38ef70dd2 0x2c764cc8b1d14f9 0x36e411c8a0b0709 0x28a505c1230406) (w 0x1bc439b885f022e 0x2e82051c8970fd2 0x1e3c0c08b1d03de 0xd145e841ef982e))) (q (q (w 0x1bd451781851b0a 0x39dc56d82571c12 0x376629086ff0e2e 0x74a73bc0e11ed9) (w 0x121415b8ef1805e 0x11140f380be9def 0x2fe0708483056e 0x354e56d8d531a19)) (q (w 0x2f543678a0b0e11 0x8438886ff1206 0x3c162f98df69417 0x240c5058dd90e2a) (w 0x282e010870f0dfe 0x20c6408f0510e5 0x9ac53e83491ace 0x3c644818b1d15b6))))) (q (q (q (q (w 0x37664818668963b 0x1cc258ecb1d1415 0x3c663f1888b1c12 0x12c473b8d070c3d) (w 0x2b4c6574d0795b6 0x282c4818bd51a0e 0x2b6c12b8f1904d6 0x2a4c1164ad3963a)) (q (w 0x2b6c12b8f1915a6 0x8b65ea8903163a 0x8b24f0c1b113c1 0x3122116cb1d13c6) (w 0x282c4818bd503de 0x3d2415b41ef845a 0x2c7c30e838701f6 0x2b6c6a982970526))) (q (q (w 0x7bc1168a0b13c6 0x8b44818bd51892 0x305c68b838a83df 0x7bc01086f70302) (w 0x12c405f8d06845b 0x1d342ff8df69417 0x1bdc3ab87431416 0x3c143ae4a0b8042)) (q (w 0x8b43ab87431416 0x7bc3a1875f0c56 0x14a41f889869417 0x1d742e68b1f0912) (w 0x13cc1928bc9125a 0x282c3ad822d0e32 0x7bc37b87430ebe 0x2a4c38741ef8042)))) (q (q (q (w 0x18ac16f871517aa 0x7bc16e86ff0e2e 0x18d454941ef8042 0x1bfc5ea87110e1e) (w 0x7bc01081070e2a 0x7bc1a68b49045b 0x282e24480be925b 0x1bc45b887831ace)) (q (w 0x392c36588c7107a 0x2b4e16e810707e2 0x2f540838ef30cd1 0x7bc116892d15a6) (w 0x1e0c50588d295a7 0x21cc41b86eb01c2 0xb741f885f3118a 0x8b44968bd51d16))) (q (q (w 0x9fa3c1cad303de 0xb745ce8ec30962 0x1e0c64d81ee84ff 0x40616e81008f07) (w 0x122424680bf0e99 0x328c3a5842315ba 0xb741f88e4b0da6 0x24b40f781010eba)) (q (w 0x1d0a05fc783045a 0x8b405f827f133e 0x2fe3c18bd503de 0xe2c1a583471665) (w 0x2fa080c18b070e 0xb743c18101130e 0x2fe0f7892d045a 0x27243658d7f1249)))))) (q (q (q (q (q (w 0x9cc5c6893d056a 0x8438a8ef905be 0x33ec31d4101817e 0xad40f4838b01f6) (w 0x9cc5c68bbd0d76 0x2fc08081ef85ba 0x2ba477c80be8203 0x3612080cbd50202)) (q (w 0x9cc4cb893d0c76 0x2f2418a8f2e845b 0x25fc389427f8e26 0x2f5419b83850d76) (w 0x8438785f3017e 0x13cc116827e8f07 0x2fc29087830dea 0x40401087170c0a))) (q (q (w 0x3dbc5378712845b 0x40430280bf17aa 0x7bc010822d0e2e 0x2e7472141ef817e) (w 0x40430281ef045b 0x3af2080c1ef0d32 0x6041c141ef8e5e 0x3bc4242427f866e)) (q (w 0x24cc6288e9089e7 0x2fc08087838672 0x40405f8cdf049e 0x1c0c3658b0e918b) (w 0xb6c16a8d8519f2 0x231416e8101017e 0x17cc43940218042 0x1cc42ff8728817f)))) (q (q (q (w 0x23162f9888e8203 0x20f2496c34912e1 0x25fe378897180f6 0x11a4cfcc770ddd) (w 0x18e4781404783ea 0x27261508a1683eb 0x3b02505c2f11dd9 0x384c0964a178686)) (q (w 0xc16688830495a7 0xc0a55fcd11157d 0x146c6f143039a22 0x104e28b841295bb) (w 0x3b82574c55519a9 0x18cc5434b1d820e 0x2cce16c8d62950f 0x3452624c0b11ae1))) (q (q (w 0x146c6e14c77874a 0x326e3018dc48a37 0x2e524d4c5f51351 0xd6c6e44b9584d2) (w 0x32be2ba8e2c9947 0x116244ec35d1139 0x18d462b4cd59e56 0x32760838c9c98af)) (q (w 0x173a315c62b1385 0x17dc4d045cf836e 0x16362a5858c9343 0x37da4e1c62f1469) (w 0x6740fd4cf98c6a 0x341e0bf8dfa83f7 0x38f268ac50f1a51 0xd9c4fd4d2986ba))))) (q (q (q (q (w 0x35c60b28e409ac7 0x2bea6bfc1651ba1 0x152c35e4afb8c66 0x2c1e2ff8b068d7b) (w 0x37526e1c6710c19 0x14546e94dc59a22 0x37261ad89ee8a2b 0x19a2330c66d0cc1)) (q (w 0xd9c1554dd18a3e 0x1e3e16f878e9ba7 0x1e7250cca1919f9 0x34446d0479d8366) (w 0x143e287891499fb 0x326a48ac3af18ed 0x145c7994c7786d2 0x315e6888c568a2f))) (q (q (w 0x34a24e1c6031385 0x17fc2b24c9b8ce6 0x2bee6888afa8acb 0x2dd2694c6731b91) (w 0xdac6e8435f86be 0x143e336850e96eb 0x362228cc5191645 0x20c79c4da18442)) (q (w 0x1f5c03d8a9e9b93 0x8741064dd18db6 0x340e1268d029bab 0x2d8a6d9c2d51b65) (w 0x34147b64b638472 0x167c6274d05856a 0x378e2b485ac989f 0x37ee3af8f630e2d)))) (q (q (q (w 0x2b725c8cb910ead 0xe6c2e14e1380f6 0x33a667487d89c5b 0x1ce26a4c3251a91) (w 0x13a43904e3d823a 0x49c0d24e418fb6 0x2946528830d1852 0x39de3af81570e71)) (q (w 0x3a4619a83331acd 0x3af619a833318f9 0x14f2760c3451599 0x12d45c24ee19502) (w 0x16f2779c5391ddb 0x6f47af800b0022 0x266430283331e9a 0x18722dec22305be))) (q (q (w 0xb7c149829f195e 0x32be1e08858853f 0x2b7277cc47717b6 0xcd46174f038836) (w 0x3c6603f875c985f 0x3c7642584950e21 0x3cea794cb8f0fb5 0xce445c8389043a)) (q (w 0x34447454f2b9b66 0x1f6424687dc9e5f 0xccc19a8b349e67 0x37ec4284b3592ee) (w 0x1d4279ac4951bf7 0x3c464c386e71e22 0x2cd67a98b351ac1 0x9cc3d5863b15b5))))))) (q (q (q (q (q (q (w 0x55c396463b8d96 0x3ce63128b749ac3 0x9cc36589971a89 0xe5c1d48afc9e93) (w 0x34340f18d529e97 0x333c512869c9a1b 0x1f5a34ec42b1292 0x3a5a794c7e51e52)) (q (w 0x307274bcb9d08a6 0x34bc4464c1d85aa 0x2782697c7350fce 0x37624f0c1b305b6) (w 0x26541b14dd988a6 0x222c44287e30e62 0x18ec4bb8dd90be6 0x114c5494dd99d2e))) (q (q (w 0x240c6ec818910ce 0x3a5c31d89770042 0x21b40c48c2c9e9b 0x18ec4bb80211e9a) (w 0x8ac4de4c2d9d2e 0x94c21a838b19ca 0x25e450780a316d6 0x376444b886d0eba)) (q (w 0x25dc01082a108a6 0x30b47a98e970c76 0x359c7828db08147 0x28c4968c1d1902) (w 0x18ec4818c2d1ea6 0x40e740a39d2e 0x67434188d70d1a 0x151c2a58a28839f)))) (q (q (q (w 0x85c14281d9039e 0x366c57d8303046e 0x151e09181cf8406 0x1e0a2a5c39b161d) (w 0x28242e78f3b05aa 0x152c106463b8672 0x1b2c18785cb00ae 0xce431d82731172)) (q (w 0x624094454b8146 0x1e0e59d8ada8c77 0x279437889710465 0x3aa43ee497192ee) (w 0x219c2f9886c92f3 0x28a608e8516937b 0x3b746408f051acd 0x33e43ee4b0f9b62))) (q (q (w 0x219c43685f310d2 0x2cee2a589770042 0x19a25eec45317b9 0x2162616c8c108a6) (w 0x1af20e7c885039e 0x8f4120831d080a 0x25c45348e190a2e 0x1cdc378885f107a)) (q (w 0x73c2f9878d111e 0x30b460c8ec71b2e 0x114c5ee85af18c6 0x18e415081890322) (w 0x2cec2a589770146 0x36cc4b98b0e880b 0x152c05184051ea6 0x151e6888546880b))))) (q (q (q (q (w 0xd2c6f0454b80fe 0xe242d586528f1b 0x16ae27f834d0a76 0x25c61d2839b1e95) (w 0x29a622c8f210e89 0x1bfa587c31b0cc1 0x351259dc7d102f6 0x2e5613986cb172a)) (q (w 0x22c613988b11495 0x2f7613880e3147d 0x3644cd8a3d1755 0x1d86070876081b3) (w 0x5745ca81270e45 0x2e524cdc7450eda 0x5a434d8719024e 0x39aa4cdc99b02ea))) (q (q (w 0x28f66eb81a70f56 0x356a5d5c6cb1c01 0x2eaa616c3110682 0x8246ad4bab84e6) (w 0x49476b4c2d985a 0x356e3a2815d0e46 0x3a725d5c00f1755 0x3c9c0a64dd996b6)) (q (w 0xf401f8b5b1d3a 0x1dea74bc7ef0ff6 0x42274ec7690c6e 0x1fd2754c0c102fe) (w 0x3b4c3a24ed78c6e 0x3c1612b83049da7 0x171a793c03d0021 0x1d8437c4f3b888a)))) (q (q (q (w 0x3d2e0bf81488ec3 0x6ac0d780ed05f5 0x11b44b887611cd6 0x1d8676b87d08357) (w 0x1c6226fc4df0fe9 0x39ae769817502d2 0x1d2a769c1690d35 0x322276bc7f102d2)) (q (w 0x1d5a6ecc7fb1bb2 0x1db27a6c7fd02d2 0x25bc3f84f4f9da6 0x3b4a4b7c7ff0fea) (w 0x356e7358d5b024a 0x3b4e77a81690ec1 0xdd27acc03f012d 0x5a43ae4ea79d4e))) (q (q (w 0x3d861e0883a9ebb 0x355a7b1cbb50e95 0x355e22783ad08be 0x231c7b4c9810cd1) (w 0x10147b44f6f880a 0x22843634f69973a 0x22c407086690be6 0x2e5418783431302)) (q (w 0x14842028f6904e6 0x3d8444346c79ede 0x31127b0cbdb08ee 0x10147684d579aae) (w 0x152c3ab4ed18d8e 0x22142d782a1106e 0x3b447b7cc190be6 0x8b611686c712ee)))))) (q (q (q (q (q (w 0x3b4613a8b0b0b95 0x1f6c6888a9310b1 0x8b6363822d1ee3 0x2eac07089510e21) (w 0xc543ff8b9516f2 0x1014139830f1162 0x395446086330cc6 0x2c6c38446c7845a)) (q (w 0x38dc5bc8bab01c2 0x9cc18788b1062a 0x1fd472a88c10cc6 0x8b6202822d0d8e) (w 0x302a363c0b915d9 0x32443f84aed852e 0x15dc02083ea9637 0x2de672a8f688083))) (q (q (w 0x2e563fe8d4f1001 0x1042d682550d75 0x95620883b70aee 0x22847988aef0e21) (w 0x106c296849d193e 0x384560847d04aa 0x191c51f89811ca6 0x2a240b58d450682)) (q (w 0x13c02b81271172 0x155422681ab00b2 0x2a5c451839b016e 0x1484202827314d6) (w 0x1663658b79045a 0x101402c88bb1d15 0x23047b889771ede 0x356202cc05916f2)))) (q (q (q (w 0x389c3f941ab816a 0x5a45ca87f4845b 0x1d5c7b1875a84ab 0x95624682550e9e) (w 0x8b602c8405045a 0x1d7c3a189cf161d 0x10463a7875b0e8a 0x127653480e11aad)) (q (w 0x20043fa8e311009 0x10446e78169062a 0x39ac29088d102aa 0x161c1f7874a8823) (w 0x251c3ac87430406 0x3762450ce550e9e 0x42c16b82e1095e 0x3040708e971d52))) (q (q (w 0x2bbc0b488a095df 0x2f7406089910822 0x3d341168971093a 0x149453488d11cd6) (w 0x55429084051302 0x49c6ad422d80b2 0x95409644119cd6 0x290424e42558822)) (q (w 0x8b4534825501c2 0x266a116c059080a 0x29a413980d911de 0x3b4c54940d99cd6) (w 0x16412ac4051e9a 0x164202898101b2 0x104412a40d9845a 0x3644c0840500b2))))) (q (q (q (q (w 0x32343f84059880a 0x36640087f50ffe 0x3ab439181730db9 0x1d540b487fa82e7) (w 0x95677d8668845b 0x20ba208c31b0a1d 0x12765aa874f0a3e 0x16b2287c1890b55)) (q (w 0x178479d451f93aa 0x9d422485ca8b57 0x2286254869484eb 0x23be1cd839708fd) (w 0x1f5a4b8c2431d89 0x266e3a587271a62 0x300a48ec5431239 0x272471449d59476))) (q (q (w 0x28ee0c88c629393 0x129c43f8827076d 0x12a44774a418952 0x2bbe1248d889527) (w 0x60c07c868b198d 0x5b40bb86d0961f 0x2de61e5848096ab 0x187c5318a390b89)) (q (w 0x6d417a89989473 0x111458242f58376 0xe6c00b8c40972b 0x17dc3e44bab873a) (w 0x302e24e866897bb 0x2182646c9dd0f69 0xb143884d4f9c7a 0x1fac54287209ab3)))) (q (q (q (w 0x1d0c3ed87d70fca 0xa401284849ab7 0x1f9454187208053 0x1d0c6e7c7db0fae) (w 0x389e631897a9bb3 0x224441f837b10c1 0xdec3bd4e298ebe 0x39434d86c90ee6)) (q (w 0x38c658c85168ee7 0x38f63a7874b0eb2 0x394e0b2815b0da1 0x20d43aa837b10ed) (w 0x1d2a745ca4510ae 0x2b8273ac74f1cea 0x17dc69e4ae1893a 0x3ab67638e749d2f))) (q (q (w 0x3b1641e85f3106d 0x1ff279dc43915c1 0x2c9a7b1c7b50c02 0x2bdc42c4f69893a) (w 0x180469e4f6f8f7e 0x3dce39e87509ee3 0x361a7bac8691b4a 0x3dde12782391b36)) (q (w 0x3d443858dab0ea1 0x3d466d78acc9b57 0x1ffa76bced71061 0x1fd27bcc86902d2) (w 0x3dd44294f7b82d2 0x3dfe24e852a9efb 0x1d12470cd1111c1 0x3dec3a74f818e7a)))))))) (q (q (q (q (q (q (q (w 0x3e0e7bc87589ef7 0x238270ec3451c39 0x19bc41e8705059e 0x20fc3f884a90956) (w 0x45428b4f859062 0x1c140b687269f0f 0x1fc425584a717f6 0x1caa7c4c831106a)) (q (w 0x1d127c5c74f02b6 0x3e36391870102ae 0x2c227c7c1610de9 0x353c28b4f91893a) (w 0x5ec7b14d4f90c2 0x311c3fa4f939e4a 0x3e5624e8528988f 0x12742028bdd111d))) (q (q (w 0x3e5e0b087ee97bb 0x2ad27cccec51bed 0x277a7cdc49d1a22 0x216c3fa86e50406) (w 0x20e41b1897a9f3b 0x344441f872718da 0x33f412b8b3698db 0xc6c58c8e310eb2)) (q (w 0x1ffa59bc49d0cde 0x365c1b14f9f8a2e 0x19ac5ee8f9a9f43 0x2b425eece31111e) (w 0xbf44818b1916ce 0x2d9e24e84d7198e 0x1d3c42d8fa10e55 0x2d9e688897b16ce)))) (q (q (q (w 0x31b45b38d4f1121 0x29744794b6789ae 0x1b4a52ec83f0fe2 0xfbc6f289df0246) (w 0xfbc7c0849d0406 0x1ffc60386ec93bf 0x36b24efcf9d13be 0x20141cc86f30486)) (q (w 0x61c6318a5d13be 0x14f44bd81550312 0xbf468884d71d16 0x14124efcb6709f2) (w 0x323a52ec3ab075a 0x93c6644b67893a 0x20fc7b8888a980f 0x1d141bd87fe98db))) (q (q (w 0x180473a4c8f8fe2 0x1d626a7c7570e82 0x2b843a58de5964e 0x240c26b8ad10872) (w 0x12744ef8a5d05fa 0x14a4304835e9d17 0xa2c471435f893a 0x18fc20f845b0a9a)) (q (w 0x127418d852b0a52 0x1b2c40b850507f6 0x203c3a7882f06be 0x135c18d8e8b10a6) (w 0x241c17e89030b5e 0x323c3fa428b93be 0xf32145c4d70516 0xb9424281110046))))) (q (q (q (q (w 0x3ab46a78a6901c2 0x38ba011c1550ea2 0x135c0118f790246 0x3b5c4838a5d1a22) (w 0x8e24e89df0516 0x8c1afcf7b10a5 0x37da011c9df0516 0x3cec568428b893a)) (q (w 0x9441258c8288b7 0x15365ae84828a57 0x18267638d111ce9 0x1d444bd80211a9d) (w 0x127401189df1a22 0x30847a386d891c7 0x323e0108b3496bb 0x1b2c40b8f3b15fd))) (q (q (w 0x37de17e890309ae 0xbf448184d708b5 0x116e4ef88e314ba 0x3dd2471ca431599) (w 0x277c26b845b0cda 0x323e24e8c8e88b7 0x1bac6d882531485 0x24b46478b5d0c02)) (q (w 0x95c4fe4b5d980e 0x24b470e8acc991f 0x80c4f54e8b980e 0x16b45d08a8e9e77) (w 0x10342038253030a 0x844bb4f81881e 0x18043df4f9d893a 0x3e747d1c6691f43)))) (q (q (q (w 0xbf44818d1110b2 0x214c336849d10a6 0x8e4ef802308b6 0x8c22dc4d71c51) (w 0x200c2f987fc8047 0x38a65708e7493bf 0x35127cec4310a79 0x9e27d2c1bb0a9e)) (q (w 0x107c3554fa78892 0x1eea22ac455083a 0x1f227d4c8370c02 0x2b627d5c8850c02) (w 0x103c5474fad85ca 0xba47d34faf880e 0x2c7c30f85c30b8a 0x3ec630086d89f4f))) (q (q (w 0x2a946348c170f25 0x14847c48f849f67 0x38c43ff4f858046 0xbf44818977166e) (w 0x56c7c74b37893a 0xb3c0b688e09f13 0x217c38487f50e56 0x12ac26b8f85166e)) (q (w 0x2cde01184a912aa 0x17cc7c2cd3d10ed 0x215c41a887f10e6 0x34444aa8b370bd2) (w 0x9e259bc0230952 0x3e94224866b080a 0x12740dd898d10fe 0x3b143358f9a9f1f)))))) (q (q (q (q (q (w 0x2f765ee882f107a 0x15ac487858b10b5 0x18442ea85d30ada 0x1efc162862b0c7e) (w 0x19ac19285f3080a 0x217c384872b10b2 0x17a451283fb17ba 0x12a42558b371f1e)) (q (w 0x122417e890309ae 0x3ab22b5c49d0046 0xbf44818d1115c2 0x3dec294456d920e) (w 0x2bfc21c856d10a6 0x127448384890d96 0x15ac011846509ae 0x3dd453485288adb))) (q (q (w 0x162e24e84d70912 0x1c243fa8bbf10a5 0x241c24484d70b16 0x8c2b684b10ad6) (w 0x135c7b9456d893a 0x162e418886907de 0x37dc30445d390a6 0x17562b585d30cda)) (q (w 0x94c672803d013d 0x1d3c29481670dca 0x135c26381810baa 0x101c52e85090912) (w 0x1194282840f081a 0x8c2b585d30cda 0x1d2a207c49d0ada 0x14a22eac7051606)))) (q (q (q (w 0x127426b8f811b56 0x119428285090912 0x103c25885d30cda 0x8e2b680230ad6) (w 0x1752207cfa90cd1 0x3e8442c456b893a 0x8e011845a8adb 0xc0a22dc6010f9d)) (q (w 0x127426845d38406 0x17a617e8f2e8bab 0x145c4474609893a 0x1fc0e785f310be) (w 0x3b1c1508d9712ee 0x127417e8d111196 0x34447628c0a839f 0x18440e786688c23))) (q (q (w 0x230468885af09ae 0x127401182fd09fe 0x184658c84d0839f 0x2314442462b893a) (w 0x10c40c6853c918b 0x1fc4339883c9607 0x2efe08e8e2e966f 0x19cc5eec737111e)) (q (w 0x19cc3fa4df7893a 0x37dc7cf4e2f90be 0x142e1e5850a9d5b 0x2cdc7178b191d59) (w 0x8c26b84ff039e 0x214c64f8528839f 0x28a43964c9f893a 0x1cb46d28b089d5b))))) (q (q (q (q (w 0x3cbe24e8b0990d2 0x1fdc396815b0ea1 0x25ac7cc4e6b9cd6 0x2c42e54f73893a) (w 0x17a2620c4831882 0x17a624e81cf12d6 0x17a4763837b1189 0x23040e78f7309ae)) (q (w 0x17cc42c45e985fa 0x23042f4885f0516 0x73e0e7896b05fa 0xbf44608d111c51) (w 0x12745708de48bd3 0x24ec0b4894a9bcb 0x30406d810a9c53 0x3dd6031877a9ee7))) (q (q (w 0x37c2457c49d115d 0xeac5e64f8f8632 0x2fe05f887e979b 0x2b825cbc0e5172d) (w 0x5d43954f998c6e 0x3ab44184f9f8fea 0xab451c4ead90a6 0x1b2c55e8b0f0b8a)) (q (w 0x1a2c48883e118a6 0xf862ed861b0d2a 0xc544bb8cfd1c79 0xf0c2e28c4b04ae) (w 0x23042ed84d70d96 0xbf401181cf07c2 0x11244594b0f893a 0x314c3658d0b0b8a)))) (q (q (q (w 0x1a2c17e8b0f16b6 0x73c2ed861b0d2a 0x15cc48848b38046 0x38f630d8695161f) (w 0x3b927d0c6010f81 0x19c44b4883d06f6 0x1cbc5df88769f4b 0x2efe24e8857106a)) (q (w 0x3df43388fa510bd 0xbf446086109f4b 0x365c1824611893a 0x184442d874f0406) (w 0x17142e182570872 0x230426b89770d96 0x2a1a7dac49d05fa 0x232c3044fb78406))) (q (q (w 0x25dc7be8fa50042 0x13fc17e863909ae 0x12747da80231166 0x20c4338883c9efb) (w 0x339458b85ac9f6b 0x2b343388d66962f 0x1fc1248f769f73 0x18244b48fb5162e)) (q (w 0x155466989111196 0x3df42f1816b0c8a 0xbf4459802312ee 0x3cec3df4f77893a) (w 0x10e4308885b10b2 0x6443658c631882 0x135c7bb8bcd11f6 0xbf445989771a22))))))) (q (q (q (q (q (q (w 0x2b846414f3b893a 0x2b444b482490872 0x135c6698911162e 0x178c32282fd1182) (w 0x15540b58a09080a 0x3cec01188b31efa 0x18409a4f77893a 0x235c24c80bd121e)) (q (w 0x76418e83050c1e 0x365c11b82331b22 0x1d3c37287090406 0x215442f885b0e56) (w 0x15a468584390c22 0x92472585ad0576 0x1dcc6318011041e 0x291447d81550322))) (q (q (w 0x3847bb83cf179a 0x2f4c504865911a6 0x25dc79d82a1080a 0x230468885af09ae) (w 0x15542e682fd1166 0x178c0b586450bc2 0x18624e80231efa 0x21a209ac6cb1881)) (q (w 0x25dc10189e50ce2 0x214a1e7c49d05fa 0x8da24cc85f0ce2 0x25b403f81c7079e) (w 0x18244b4898b1f6a 0xbf468889771196 0x8c03084ff093a 0x1dce12485ac8c13)))) (q (q (q (w 0x172c68583d70106 0x379424c48d388fe 0x1b2c50488d30872 0x2d6c30484051f6a) (w 0x5ac2f1806109fe 0x23047be85550c8a 0x8c45982fd09ae 0x6447ce4061893a)) (q (w 0x176c3658fa68933 0x8c17e88b300c2 0x1826253891080c3 0x20d2459cec90fe1) (w 0x182458448d39f0a 0x8c03084d7177e 0x164c3b9490f893a 0x243c27f858a9613))) (q (q (w 0x19242e1458b8046 0x17a44c3843916d6 0x1014465852902aa 0x73c365848909ae) (w 0x1274011858b00c2 0x19c45ee8fb48bd3 0x162c29084d70bd2 0x2dac6d545e9893a)) (q (w 0x135c2948155121f 0x1274290834d0912 0x18431c84d71f4a 0x8c2f4858b0a42) (w 0x24cc28188a7039e 0x17a401181cf069a 0x5743a741cf80c2 0x19c424484d70a52))))) (q (q (q (q (w 0x1824395885f10a6 0x8c03081cf10ae 0x31ac64f458b893a 0x1c2442f88530ce2) (w 0x135c2c58503114e 0x8c03088570c12 0x10e430841cf839e 0x176c26b86cb0b86)) (q (w 0x1fd22c5c1cf0046 0x5bc24484d71642 0x214c25887090e56 0x1840e784a90b16) (w 0x8c0e78107093a 0x26345ac88768b17 0x162c5ad8857106a 0x8c17e84d71182))) (q (q (w 0x127403081cf095a 0x1861268cc88047 0xe1c3f783190601 0x23bc4a48531055a) (w 0x143428386bf0c92 0x4c74e83a70752 0x95c00b82fd001a 0x73e40887490246)) (q (w 0xea46eb8a930a09 0x13fc57e458b874e 0x170c0e7858b0bb6 0xe5c1d48bab0b96) (w 0x8c1ce83a50736 0x22a4774402385fa 0x20121cbc49d039f 0x17a64aa88970ce6)))) (q (q (q (w 0x1f9460c88bb1a79 0x2dfa45dc5e90fae 0xe5c4aaca9704e6 0x17a401188bb0d96) (w 0x2a0c3a143979c6e 0x1f9457ec721130f 0x2a0c3a24b218fae 0x1fc43ff872316ff)) (q (w 0xe5c2308ad0977f 0x25540e74bd3998e 0x2f4c23288bb0d96 0x127471b85e90046) (w 0x2244541875e839f 0x1c6245dc83f0e72 0x3e347c486f702da 0x13c6278872697a7))) (q (q (w 0x2c325eeca7f0e85 0x287c4584b0d88c2 0x56c4024a1f9496 0x33143344c6b8e72) (w 0x2c3442c89550be6 0x1f6c2f48cc70d96 0x73c71b885f0046 0x261a0e7c49d0a12)) (q (w 0x1f943eb87db09ae 0x356a4aac0230e42 0x29fc27849878046 0x29fc3ae44f19cea) (w 0x22ec278866b0e6e 0x2b1c2d64c9f88a6 0x10e464f4ac799ca 0x3d2458688cb15fe)))))) (q (q (q (q (q (w 0x261c66384d70d96 0x223a4c3c509039e 0x32ac3344b0d9a7a 0x38dc0e780a31dde) (w 0x261c430885f0cd6 0xd9433440a3893a 0x1f5c59387e4839f 0xd9624e8e370fb6)) (q (w 0x261e4488c6d0f9d 0x13c47d48b271f55 0x2c1421c8e37130e 0x22a47b7849d1152) (w 0x2bd2278c49d1c6e 0x11c2d64af5893a 0x2bd42958a67008f 0x3940c9812900a6))) (q (q (w 0x9cc7d68e3f143e 0x14342068e3709e2 0x10e42248365184a 0x1a5452286cb160a) (w 0x8c2548b951962 0x331c28480a309ae 0xfbc03d841886cb 0x12743f887ff0dba)) (q (w 0x1c8c53f874489e3 0x299e21c88bb0cde 0x2bd6430866f0fe9 0x2c1426b836514ce) (w 0xd960518509198e 0x1f6c3f58bdd0e41 0x33ec2ba8a1a94cf 0x1c9c53f874a97bb)))) (q (q (q (w 0x1ccc53f875898db 0x12742668c6d07de 0x3142662c8bb193f 0x15d41548c830576) (w 0x33c4c782390b5a 0x1d3c3848601038e 0x2f7466288590f7e 0x114c6318a67184a)) (q (w 0xd940c8818f0cb6 0x103458286cb0872 0x2e54522850d1962 0x1a54663802309ae) (w 0x38dc05185090952 0xd9663d82328147 0x299e37581c70db1 0x2a82658cddf1999))) (q (q (w 0x23545094aa1893a 0x105422a8528998b 0x153222ac49d099a 0x4940d14529893a) (w 0x153645c8b1500ae 0x1f443ee81690e85 0x1b2c40b8396999b 0x1b6c15d8d7e872f)) (q (w 0x15cc0c387430c42 0x12a45fd8a451c42 0x47c22a4d5b8fc2 0x1d0c61981690a2e) (w 0xfbc3378d5b0fba 0x1f7c3f587d112ee 0x135c23687d70fca 0x38dc05180230b5e))))) (q (q (q (q (w 0x12741cb86cb102e 0x306c508830e88ab 0x186c0a08183162a 0x29142b988fb18f2) (w 0x13f4254869517f6 0x219c7b887c08283 0x241c2074a1190d2 0x26944c34c1b893a)) (q (w 0x133624e84cc930f 0x133421c8ad515a1 0x269624e8fab07de 0x38dc60d8a11130e) (w 0x1ed24c3c981120e 0x2b5663d87fd1ac6 0x50452e84d7130d 0x205c051839708aa))) (q (q (w 0x3dc43da49878d96 0x3d346a781691ef2 0x261c76b89811422 0xe5c22a8141120e) (w 0x261e36588170146 0x284a57ccac115f1 0x153409f833f0022 0x2be45d78a1f01ca)) (q (w 0xecc4c3827314d6 0x115461281410a0a 0x1b2c40b80a3072e 0x17cc57a8e42827f) (w 0xe5e24e885910be 0x12743fa835d15ed 0xc3410e85ac86bb 0x320c5de833f0c2a)))) (q (q (q (w 0x29ac54b8af9175e 0x1e8c1ae87bf04e6 0x5042828407081a 0x216457a8397184a) (w 0x1b2c40b813f0fb6 0x4fe71b80a30046 0x19ac60c84531a79 0x1f5c3f287eb0fd2)) (q (w 0x14f21aec13f0046 0xa4417c83978956 0xe1c12785a51916 0x8ca22ac1890712) (w 0x3c7c63184d11e1e 0x2c5c11c825308a6 0x29742828407081a 0x205c57f843908aa))) (q (q (w 0xd7419b86cb1e92 0x28c09f8e3709ae 0x291429e435d893a 0x3742268c4a90312) (w 0x13443ee85051f02 0x1f5c3f2897707de 0x103a4c3c49d0fc2 0x3e84433440f893a)) (q (w 0x103c60589a5143f 0x19b441f440f9b56 0x271418849a59062 0x219c3e0813b038e) (w 0x271622983371d16 0x19b44488d4d171d 0x318c20789a5138a 0x38dc26b84531e3e))))))))) (q (q (q (q (q (q (q (q (w 0x14147c08a5d1a46 0x1b2c40b89870282 0x4fc051835d0046 0x282450d4141893a) (w 0x205c4c383370282 0x28c011835d0d96 0x3d5c6b14141827e 0x103458b823904a6)) (q (w 0x115452e8505080e 0x205c3d18f490f7e 0x1f6c19b86cb10b2 0x28c09f80230282) (w 0x846558fa286bb 0x134442987a30cda 0xd743658859102e 0x4fc0a0885710c2))) (q (q (w 0x28e24e8e370146 0xc3209fc125034d 0x50646a81250346 0x50209fc127027d) (w 0xbe20a0ccc5024e 0x3e1c188435d8302 0x1f7459d89f4881f 0x13461608a4888ab)) (q (w 0x1416230846515a1 0x37723d1c23914b1 0x20c24c3c46108d2 0x298c6c1456b8ad6) (w 0x271623084691766 0x2d624fac9fd0e11 0x135c09a87e51182 0x12743f086090fb6)))) (q (q (q (w 0x4d601180a30fae 0x1f8a524ce790e85 0x1f5a52ec7e51ee2 0x241452e4a499492) (w 0x1ecc3eb87db06c2 0x73a1b0c023026a 0x19c43d985f71182 0x8c09a87dd0fd2)) (q (w 0x28c1b08107093a 0x2d6c5cf88ea826b 0x1eec1ad8668839f 0x2cdc48d8361893a) (w 0x234a48dce610fe2 0x215c43f87fb0ce6 0x297644e86ea91a7 0x1b9257bcd3d0ffd))) (q (q (w 0x2c8c4424af99936 0x232c6054b3b893a 0x1d644e8871096b3 0x2cec0e38b590c66) (w 0x191428f4b3b9196 0x1b542b482570b8a 0x318c52e81c709a2 0x22a42928b3b1606)) (q (w 0x23ec0aa88cb0d96 0x2be228fc49d0582 0xaa406787091606 0x147c3a78859038e) (w 0x232c45485250582 0x147e24e88fb02aa 0x1d7252ecbbf0fe9 0x2be639b888f1506))))) (q (q (q (q (w 0x246c52e851f10be 0x182448884f7148a 0x135c45488cb11a6 0x2a0c3ff451f8146) (w 0x2a0c44748d38e46 0x255c46986730e6e 0x135c48d851f1c5e 0x1ed43398d3c8a3f)) (q (w 0x147c3df87cd0f92 0x147e48d88a91196 0x172a48dcb0d10bd 0x2a0c3a04b0d9962) (w 0x149a59dc71f0f92 0x127412a4527893a 0x2c8e24e8b2284ab 0x2d6611c8de309a1))) (q (q (w 0x20dc6c788b31a52 0x20c43f8883d0f76 0x1ffa459c8cb12d6 0x1f225d9c73302ea) (w 0x306e3df8bbf9a7a 0x2d660e38b5913dd 0x31e657c8d3d110a 0x31e442f8b5910b1)) (q (w 0x22cc60d8e6b14ba 0x135c465896b0a4a 0xf0c283840d080e 0x127428f80a30d96) (w 0x56c3aa451f9152 0x5c436948b38e5e 0x19a252ece530e32 0x19a624e88cb1cc2)))) (q (q (q (w 0x5025acce6310a5 0xfc285809f00c6 0x1bb446d871102fe 0x8e412180cb019e) (w 0x22140e389ef0552 0x127416085250eb2 0x142c7ba809e8283 0x1c240bf803f0892)) (q (w 0x33c37288db07b2 0xaa411c82430196 0x21643a781c713de 0x140c16081411a7a) (w 0x24cc5ad84ff12d6 0x127429280a30686 0x13fc4b586691236 0x4d405188cb0a3e))) (q (q (w 0x1efc5df87ba8283 0x13fc4b588cb0282 0x39d20a0c0a30a3e 0x3b5c2fb8b5902d2) (w 0x19a67ae886c87b3 0x246e3e081690e81 0x246c334896b07b1 0x28c28f84ff0282)) (q (w 0x25ac57b87f08283 0x5044a584ff0fea 0x1d420a0c0a30a3e 0x214a1ecc94d13a6) (w 0x71c4e8451f9422 0x27463ac88850e22 0x1c220a0c8a90281 0x37224e9c7110c66)))))) (q (q (q (q (q (w 0x103458b824f0492 0x14145c18507080e 0xce449989110d96 0x4d40a089ef8146) (w 0x2bde3d4830e9423 0x363c3a58c3b0e09 0x2c5e465883d0f76 0x34f43e48d5913a1)) (q (w 0x1c2257cc8cb15f2 0x1efc42f8859187a 0x2c5c4658d4f15f2 0x11f41f7852895f3) (w 0x7c415d83eb13a2 0x166c2cf808319be 0x24cc5678bb90b8a 0x11f63658b830672))) (q (q (w 0x2cbe19c8b2f179d 0x1b2c586847d1675 0x1efc4fa874e9677 0x167c66f8b3b0576) (w 0x2cbc12b85c1159e 0x112458b8af90cae 0x23ec292818f161a 0xeac51283ad148a)) (q (w 0xce449986cb1196 0x135c5088bcd093a 0x28460518141026a 0x20c47da8f310ad5) (w 0x15ac79b851e8ad7 0x11f44fa451f893a 0x147c32b896912da 0x16742cf8cdf0576)))) (q (q (q (w 0x232c58685c1159e 0x2e0c19c89cb02aa 0x14942b582570d96 0x19c438a447d893a) (w 0x25b40e389fd07b2 0xaec28f898b12d2 0x2c24041824f19be 0x149423e889907ca)) (q (w 0x554465893316b6 0x4ec1878257030a 0xce43658b831396 0x50409a8a1109fe) (w 0xf6624e84d70146 0xe2438d821d14a1 0xce40c08aad0a16 0x28442818b5b07b2))) (q (q (w 0x4d40a083391266 0x15143ac41418146 0x11f61278aee87b3 0xf820a0c8bd0281) (w 0x11944e243e18952 0x15d46788d9e8a3f 0x101c365894f0106 0x141c325833d0682)) (q (w 0x4d417a851f1896 0x28c0a083e10bb6 0x253c7678c4a8a3f 0x176c09a86cb0a0a) (w 0x14965e680a30282 0x14922a2c8b71ecd 0x1a543458a6305d6 0x176c1f0851f0962))))) (q (q (q (q (w 0x50408380a30282 0x24cc0e7451f8146 0x176c28f85030686 0x4d605181350282) (w 0x50624e8b9700b1 0x19cc0a084af08a9 0x2d6c3ee87e90fa2 0x135c3f0895509fe)) (q (w 0x50609a80a30046 0x2c5445c8b9717e9 0x15540b589110c12 0x2c9a0e7c275152e) (w 0x22e222ac49d0c66 0x2a5c0b58b15165a 0x22e213ac6cb04ea 0x50228fcb1500ae))) (q (q (w 0x28b213ac13504ea 0x32b41db820d0a16 0x153445c89330a3e 0x261c13a85030686) (w 0x50609a80a30282 0x19c43ee84ff15f9 0x1fa43eb84d7080a 0x28c3ed87e5093a)) (q (w 0x9d601181350282 0x27ba0e7c6cb039d 0x9d405181cf179a 0x3caa0e7c141026a) (w 0xc3c50481cf0276 0x9d419c813504e6 0x1f6a09dc0a30282 0x8c3ee87211492)))) (q (q (q (w 0x28c09d83e10fca 0xab44a741418046 0x1a2c30d8c530d96 0x5042818b5b173e) (w 0x28c09d85db026a 0x24420a0c0230fc2 0x1b2c4e641cf91d6 0x9d4083814084eb)) (q (w 0x4d605181350276 0xd6c3398e97103d 0x5c53587650fde 0xe741cd800d0026) (w 0x14c44e5413b904e 0x3fc55641418956 0x25240a08507098e 0xe9c1d483a511de))) (q (q (w 0x170c32485db0276 0x1f542c58b8314d6 0xe741cd88111012 0x27ca09ac023026a) (w 0x4ee09a8ad10a0a 0x5062fb85fd1125 0x5043e585f10f99 0x9d624e84708283)) (q (w 0x134a1adc49d0a59 0x127426743e1893a 0x11de24e847688e3 0x11d223cc49d08f1) (w 0x127426a4475893a 0x11ce24e8472898f 0x105a20ac49d0829 0x127420c4417893a))))))) (q (q (q (q (q (q (w 0x133e24e8a6e8833 0x2d5a269c49d1689 0x127436044d5893a 0x149624e8b408a0b) (w 0x25da296c49d16a5 0x127455a456b893a 0x1b0624e8cf88b17 0x1322237c49d08dd)) (q (w 0x127401044c9893a 0x255624e8f288043 0x3be24bbc49d171d 0x127454f4987893a) (w 0x27be24e8b34938b 0x162202c49d0809 0x12744b74059893a 0x127624e8f6092df))) (q (q (w 0x10e456b8b891609 0x39e426384d710d6 0xfbc08c88231506 0x221c4c9885d1076) (w 0x22524c9cc0b173a 0x31f24fac66d020e 0x298c30f86510532 0x16442c983b70bca)) (q (w 0x1472508c82310f6 0x28c409d4a498cb2 0x208c42684a915ae 0x24b470e8c7c94a3) (w 0x28443264a6f980e 0x15d43cb4a118bca 0x33c48b83848f2f 0x286c3e58ebd038e)))) (q (q (q (w 0x1eb4443865d0cb2 0xbbc56f8796922f 0x2a7e08381b30aea 0x221c0e38ed5122d) (w 0x2a7c50d87cb0f5a 0x20ec75e8d1d0e26 0x29bc6974917953e 0x245c08388950f5a)) (q (w 0x29bc0c48d2e94df 0x41c44a87ad122e 0x10bc71549178eb6 0x1f9a3b7cabd0ede) (w 0x92c4cf840f1b36 0x8e40f58c7d043a 0xa7462a86450b5a 0x15cc42e895b0c36))) (q (q (w 0x135c48885310a66 0x1dbc3d6888d1076 0x245c400866f112a 0x1062207c87b1046) (w 0x29be1e0876f87de 0x31f4128899f10ba 0x23d4329884d0446 0x20ec2d2859f15ae)) (q (w 0x22543d68887111a 0x103c48b88010cde 0x33cc70685ac8b4b 0x12cc50848f5948a) (w 0x3164513499f875a 0x16944cf8cf311ea 0x20043378895081e 0x103e43d8823122e))))) (q (q (q (q (w 0xedc1cec39d1c59 0x246452d85db0b22 0x1c0428e87448b4b 0x245e6fd866f1636) (w 0x1d02508c65908e9 0x1fca4e4cbf31392 0xbd255ac8510cde 0x1c5a56fc553178e)) (q (w 0x1ff2577c7010cde 0x2a2a57cc88b0cde 0x2c262548afd8d96 0x1fea135c26b1ebd) (w 0x1fba586c8830cde 0x9d258bc82b0cde 0x13a47c84b278872 0x2cd60698476965b))) (q (q (w 0x71c6e94b3b8cb2 0xf0428e87489683 0x20343818eb51012 0x2d162448659001a) (w 0x7544588ed101d1 0x11da021c04303ee 0x31fc0218cad1392 0x16b41c2859506aa)) (q (w 0x1b2c32c851d1a2e 0x1cc4542885883ab 0xaaa0fbc3c1110a 0x266c65687bb1b1e) (w 0x197432c865703ee 0x16543b941f79722 0x1c1454287108ee7 0x75437a87090dee)))) (q (q (q (w 0x10c65689c903ee 0x95c041824f13c6 0x19646fd86cb0aaa 0x2e440ea41f78ee6) (w 0x30d45f9499b8dee 0xe141aa84750196 0x2d4e21c87730cb2 0x36346d883c103a9)) (q (w 0x266c5a9824f1b0a 0x1b2c2ef81f70b96 0xd407741d58ee6 0x81427a80bd0d46) (w 0xaf411e86430352 0x71c1548dcd046e 0x162418a89c90f7a 0x16b41c2801b195a))) (q (q (w 0x75c12789e30086 0x1b8c416874d0e52 0x212c42487070eee 0x7543ba880b108a) (w 0x6246318dfb0ee6 0x197432c865714da 0x196c36585df0b9a 0x245a00dc15507f6)) (q (w 0x2cb201acab50cb2 0x122401a404387de 0x29145138b850036 0x12f42548489168a) (w 0x184c2aa84b90b4a 0x3b9a00dcb090c2e 0x25da01aca8b0bbe 0x2024408841b1a32)))))) (q (q (q (q (q (w 0x33cc29b897b103e 0x6e00d86950cba 0x2f62ed88eb0b49 0x1fc20eac3c10831) (w 0x389a0fbc83f0cde 0x19bc3a244f58496 0x12cc29b46438ebe 0x168430d465b8036)) (q (w 0x186c2d0865a8eeb 0x103c00d85dd0966 0x22ec33788d28037 0x205a32dc64303ee) (w 0x16b2422c6591576 0x135c32d48eb946e 0x2c5c5868bfb15ea 0x19bc448465b8036))) (q (q (w 0x106427883ef122f 0x2be44bd83c118c2 0x196c663818703ee 0x2bd400d865d0a7a) (w 0x19bc45d465b956a 0x944773466f95ea 0x16b433784f11786 0x25ec1e085df0c26)) (q (w 0x197436581f71516 0x2be455a8af5161a 0x135c25984b917f6 0x196c513840d081e) (w 0x28c00d8b0d162e 0x28e207801b162e 0x2be225cc11d1b21 0x177430d8569108a)))) (q (q (q (w 0x7dc55a8af90782 0x10bc2978a45172a 0x2c5c00d840f0146 0x16642d640a3961a) (w 0x2bf2278c1b103d6 0x38f22eec5db09ee 0x176c1ce85dd0952 0x1d5c45f87c68bbb)) (q (w 0x22fc37e465b9092 0x11e2337c7070dee 0x1f8a422c6591722 0x24b24cdc731064a) (w 0x38c43a149e38312 0x28de3a5874f0eb2 0x3644308820310b5 0x365c12b85cb0872))) (q (q (w 0x195c51b8dcf19fa 0x18541c2831518a2 0x278c28684070ee6 0x4d454580350492) (w 0x1e5c365881712f6 0x28c26b865d0d2a 0x1436207801b0bba 0x177c30b8a531dcd)) (q (w 0x1b2c6038a8b0aaa 0x12cc20785dd0146 0x6c28685310952 0x8dc20a8d8e8037) (w 0xf0459d450d8cba 0x184632c8aa88bbf 0x2c7c56d82971aa5 0x97c32d477385be))))) (q (q (q (q (w 0x364251bc7c70fc6 0x4642ea4abb9b2e 0x20bc21e8c6c95fb 0x212a584c82d107e) (w 0x1efa58fc3ef0a2a 0x159642c88410aca 0x10f43948a851095 0x22ee32b88bb193e)) (q (w 0x2cb63a7843d1089 0x21043948abf0fb1 0x13a42924abf90a2 0x1c643af8743087a) (w 0x1dca5a9c1070e9e 0x41c4f0801b0b5e 0x278456d47738312 0x26ac12b87bf05be))) (q (q (w 0x1cac43083251a62 0x2d4c6cb81070cae 0x1cc2192c1890036 0x2c246aa83c114fe) (w 0x11e44d5c43d08da 0x2d4c0838659087a 0x1f6a584c1890036 0x29fc38b4325864a)) (q (w 0x10f458480d10dea 0x63c0c48b53064a 0x2afa192c1070036 0x80416f82b504ae) (w 0x2c2619281070312 0x118c5a9c13b19e5 0x28c434a88ef0c3e 0x2d4a5abc4a9020e)))) (q (q (q (w 0x105c6c74b5391de 0x2b5a5acc65d046e 0x186c5a984610b42 0x28c45ab82e90bda) (w 0x2c2425484830d2a 0x2c2600d85af020e 0x1184231877515ad 0x2b040598451089e)) (q (w 0x1146584801b0b5e 0x2b0c23f8a310799 0x1dd600d85af020e 0xc943ba87730401) (w 0xb7c4f08db68ee7 0x1dcc2548201157e 0x114419281070312 0xfbc4e887c8864b))) (q (q (w 0x196411b850d1b1e 0x2a6c67944518cba 0x1436582813b15ae 0x16bc518869511de) (w 0x1dce25481070036 0x3a400a83331891 0x237415a8c6519a2 0xb7c5fe8c9d1332)) (q (w 0x159645d85648eeb 0x168c30e820d1511 0x16bc54f8015070a 0xc9462889990036) (w 0x25140d748bb801e 0x6c2d7861d12b2 0xe140838b450b46 0x63c19287731176)))))))) (q (q (q (q (q (q (w 0x187c5748b30835f 0x31440c488bb035e 0xc9400d85af153e 0x6be192818915ee) (w 0x3d0a45dcde90dc5 0xe140d78f5f052e 0x2a7c1928c510c0a 0x2bca0d7c01b0b5e)) (q (w 0x1e4c63f81ef087a 0x6bc19987771906 0x41c0c48657153e 0x314400d85af0ee6) (w 0x26ac42c41af864a 0x8dc6c78b5915ba 0x27ac3ab49458cba 0x19744a287411357))) (q (q (w 0x10f41f78d36928b 0x1a5429a8ade93a3 0x114442049e18aa2 0x15944164451928a) (w 0x15946c749458e9a 0x2514596865d046e 0x15a430c853709ae 0x318c228841b0b5a)) (q (w 0x272400d81f91b42 0xdf44f08ba90576 0x6bc17782e90702 0x6440c4865d12f6) (w 0xc943b98775020e 0x6be0c7801b0b5e 0xc9632f86591699 0x2172228c0630295)))) (q (q (q (w 0x2e24488456589ba 0x208c43d85390a7a 0x125c24d86a48ee7 0x22344c9875a928b) (w 0x196456b84ff0e6a 0x264e761865f0cca 0x264c5228533133d 0x12a4411887b0ee6)) (q (w 0x2a6c58247739d86 0x28c4411887b148a 0x294476184a90ee6 0x1dce44385ff0ee6) (w 0x264e16c8d090c3d 0x113a4cfc1bf1b99 0x5dc44e49e188c6 0x99621d826494a3))) (q (q (w 0x65a21dc7731739 0x3b0a3b9c09900d2 0x65c04a4a9b88da 0x19943038892953f) (w 0x1964010880102d2 0x21ac3ad8da90f96 0x38e41d146078876 0x120c2b986af08c6)) (q (w 0x384472849f0c3e 0x181424480ed05ca 0x187c2b98a94893f 0x1fc20b46af8c42) (w 0x179c1078c7c952b 0xca430f867f112a 0xddc15d82c70596 0x19643c4887906f2))))) (q (q (q (q (w 0x5a47474abf8cca 0x1f2c32c80211002 0x2b0e21d886b1b52 0x1a941fd86af1a15) (w 0x21e4411887b157e 0x8440081691042 0x10ec435875b0cb2 0x1c4c6d487cb175e)) (q (w 0x12243ad8ac30c42 0x2a6c4268607093e 0x21e44108da90f96 0xca224fc87b1046) (w 0x13741bd46078596 0x2004010897a86f7 0x36a43e586650cb2 0x1ac2357c43b10d6))) (q (q (w 0x260a358c0e501c6 0x1964070875b14d2 0x10ec4358da90f96 0x1d6a55fc6af06da) (w 0x10ec4358ac382d2 0x3847614adf8d5e 0x262574cda90f96 0x160c20d8589008e)) (q (w 0x22342af855d152a 0x8e412186ef110e 0x199403f82370466 0x7e43d686af0cbe) (w 0x1ac4028805501ca 0x36a43e58ae91d86 0x127a023c75b1076 0x10ec435849b092e)))) (q (q (q (w 0x19641ad40518f5a 0x1eb403f883a80ab 0xa345ff4ae98eb6 0x136442e428d81e2) (w 0x21ac32c8f9515e7 0x239a57bcadf0876 0xb2c5ff81a91cb2 0xa341ba48e7858e)) (q (w 0x1e2443c88e7157e 0x1c4c3d686af0cb2 0x36a43e58ec301c2 0x1d6c56f80cb15d2) (w 0x107c41d428d8cca 0x100457b828d0d46 0x208443c835b1f2a 0x2b7c21d886b0cb2))) (q (q (w 0x2254196863e851b 0x17341fd83b70bca 0x187c33f86a30ae6 0xb1c473836f0c42) (w 0x21e4411887b0576 0x197c32c87891042 0x12243328adf15d2 0x10ec43584970936)) (q (w 0x144357823b047e 0x3b0c0708713051a 0x1eb43ad8da90f96 0x107441d436f973a) (w 0x2172200c43b10d6 0x19642008f7f09b6 0x100656f843b10d6 0x31f42c98065045d)))))) (q (q (q (q (q (w 0x19fc1948281112a 0xdd418a8401128a 0x8fc11d8baf06de 0xa3424480510472) (w 0x1ac40708713173a 0x1e2441088791d86 0x36a43e586650cb2 0x1eb4357843b10d6)) (q (w 0x1a92023c04715be 0xd6c7ca842715e6 0x2084070871300a2 0x10ec4358da90f96) (w 0x263c0ed82890cfe 0x226c10987891afe 0x19643578d710486 0x11c377807710f2))) (q (q (w 0x19943ad8adf0f5a 0x127c1ad40659d86 0x1941cf83a1084a 0x2b7c02386ef0486) (w 0x1abc21d886b0cb2 0x15443540478f5a 0xadc3e540558876 0x2292032c0471b52)) (q (w 0x2f0c1158b9f0622 0x208c43d8da11b7a 0x36a43e58b331d86 0x15947ca4281808e) (w 0xa3621d886b0cb2 0xa041b7cb9f175d 0x208c43d85ad0b22 0xa067618da90f96)))) (q (q (q (w 0x185430984f300c9 0x3b0c023859b0c9a 0xca475340658aea 0x22521cfc32d0cfe) (w 0x3e5426b8065051a 0x19621d886b0cb2 0x164c2c8836f18f9 0x1624599839f112a)) (q (w 0x2e7476180650b5a 0x8e411f823b1f2a 0x208443c882310f6 0x197c33286590f12) (w 0x11c3578da90f96 0x20ec20f87ad0836 0x19621d886b00aa 0x19fc2768d9b0661))) (q (q (w 0xa2431c843b10d6 0x1abc32c837906ee 0x20843c486650f5a 0x3a1c449428990f2) (w 0xb2c1668c7d0e26 0x1abc411887b03ae 0xa3472c8288851b 0x199432c837906ee)) (q (w 0x22343d6807f0d5e 0x2252144c5930b22 0x20ec20f82890aca 0x19421d886b00aa) (w 0x2374013873e8513 0xadc15a817f03a6 0x1f9c0eb82cb0e26 0x141447983290e6a))))) (q (q (q (q (w 0x1f2c3c4887910f6 0x11c21d886b1b52 0x19641bc82bb06ee 0x225419686af0cca) (w 0x21e41bb83150ca6 0x21ac33286591042 0xa2426b86af0876 0x20ec20f8f3f0836)) (q (w 0x19421d886b00aa 0x10ec43586591f2a 0x15632c8f94804f 0x272013c0270eb5) (w 0x15cc14040658ee6 0x2141e680531462 0x31f453c80650052 0x3bc415b82d905ca))) (q (q (w 0x11c1b6843b090a 0x36a43e58b9d175e 0x1eb412186ef0472 0x122454d884d0d5e) (w 0xb9477b4065804e 0x2ebc03280510e26 0x11c6d487cb173a 0x9c54d884d0912)) (q (w 0x12141dc8a9480a3 0x2a6c4268489008e 0x14420d875b0f5a 0x3112013c0271076) (w 0x9a023c0091616 0x10ec43586af1586 0x3d62028cc0b004f 0x1962808b5b09d6)))) (q (q (q (w 0xa0617682e718f9 0xa260858899013d 0xaa2146c09102a1 0x4f408541fb83f6) (w 0x195c4fb413d8a72 0x1fc6e042cd8cc6 0x634540853e86df 0x19c44fa8892831b)) (q (w 0xe8621c8ddc873f 0xe82200c2711af1 0xb8c15a43a18b9a 0x109e3178c0a884b) (w 0x194221dc4d70999 0x8a404f449b8532 0xefc3ae449f8446 0x4b45d3877689b7))) (q (q (w 0x13ce35b858e89db 0x12240518bdf0c85 0x12f457784a9156a 0x141657a89070bd2) (w 0x104a2b2c9170ffd 0x2e8c29b8af50836 0xf0428285af161a 0x159457c8ab503ee)) (w 0x104e48385e90146 0x150c2098569160d 0x2ad40fb8af90aca 0x7de48385e90146))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16617195862012035674647215093927985158),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,136904298209394),(14,4353827965996720799751),(16,869295341987176495),(17,133605495595067),(19,16241320050),(20,118761685377159),(24,136127569817955574348880391086603411529738),(25,36573252854964684002082833),(26,616567590220394194411441193128),(29,65289410570967669760229511),(32,4381525423837087609684343861354641),(33,4612167953620597694493),(35,118209782136979),(37,360630428254605757145961990680317421237181017301181628031546404487174),(40,1089941486756053054),(42,535981688145772576),(44,9150409292967616389217),(46,8412544060560386654376),(48,1121502421430042769),(50,42041460303315733231494202125970423948),(64,1179791),(65,1026919683100868776),(81,9298280533164773351538),(85,8117414157133615882380),(94,9335174031209676865748),(95,16644874359),(108,8929088889881000149034),(121,4243165518152532975645),(128,117658214129692),(131,16980582593),(141,27808651428791457931272211),(149,12483526811),(150,117660630597718),(154,16309264599),(157,995414279334723778),(158,557138306314228841378277933192),(159,1022419930287661190),(160,136355683680375),(181,136355885326525),(185,864776900026572833),(198,564568668108990981562980049041),(207,64878166204451),(208,873790146729820294),(209,873792345753075846),(210,873796743799586950),(211,124804368777350),(212,14905419600110310195234),(213,133605830647955),(214,873793445264703622),(215,1121520015226708097),(222,107214464712872),(228,2089335797133173826439968242941962),(230,10847144907794660253702),(231,626472924513711482160274931906),(233,11275657350),(234,463918595677175822),(247,810742502202245148),(250,12483272827),(251,138552827969665),(253,160629893875422822442727869808710179446806),(256,117660227911766),(258,2170465435547780508135207559380998),(261,12483657899),(262,11544125578),(278,125906967076897),(298,1116963084386091070),(306,2434178864865136788155144104992786),(307,11289920815357093109778),(309,73449032767664997121982584),(314,531473140380483654),(316,837769598330101906),(317,1089973376620331187),(318,1089971177462849682),(319,7121285486749087408281),(320,8929093428119875035250),(323,4501275802401721540637),(324,310374242490502703344517289643383903584392),(325,70376932425787),(326,544756790596415182150296567953),(327,1427417854162581457445396562946634865632149570),(335,1121502422772408501),(358,5131994360520091781268433927602208),(360,4501275802401184669725),(361,2434136757675242934504849286643736),(378,1121522214183026840),(383,549472143847866410),(384,549472143847866394),(385,481918149437243418),(386,549471593488007194),(395,4722659249284574347289),(402,4612222010560893952029),(404,123617277192009961460531234),(406,123315045737123898500644930),(408,2515266397298923014271456770277404),(428,7121285486749087408273),(429,576514084523606048),(430,614076596982460083579682824349),(431,123158187950113),(432,6715191370660708991041),(433,4612167936026263920666),(434,7083837988768701603882),(439,355825057190502431),(440,19647332235249081506856985),(441,6825871803763126665264),(445,37782879903088132489699359),(459,1013428127618302105),(460,1135009369000632363),(462,16376553667),(463,1089977221353717857),(464,1094477526070108243),(465,14794739153262386675778),(479,139104932429854),(481,1139544311555875029),(484,12027736546106405347334),(486,13423403142),(487,1117015861547720747),(488,108807751515375703471489062),(489,117660629778465),(492,5302214686),(495,136903225057464),(496,549489738181591066),(504,106115221364881),(506,12175328513094859710474),(507,1671371),(508,136355079848104),(510,549497984988717133),(511,8412728728487013326993),(512,842273747041968275),(514,136352395354240),(519,1121529363222765682),(520,73446855664506345747865631),(522,43985767317518),(523,43985767284750),(524,43435675926542),(530,1121496924475957398),(531,576525631207727166),(539,837769589873303595),(541,995362593965752394),(545,12470512451469814947858),(549,133055269994707),(550,117661972979858),(551,133055135768722),(552,66496823744058005491163275),(553,1581119),(554,481935743771099215),(556,864774697848676383),(557,1135007169977966695),(567,2596388617443686728443721152725023),(568,414381199000682522),(569,396364601467912214),(570,531473140380483606),(571,531473140380385302),(572,531472590289027094),(574,1026926829993599147),(588,1013428676904624273),(589,1139544860908789941),(590,8928755606465138057238),(591,7674696810111240904840),(603,9187505488733100589209),(604,4501415414540529909789),(611,549489187821797402),(612,2596440612436493988933551572377625),(614,549489738181656650),(615,68727597850686),(616,4928942482911772913744474685235238),(617,517964540790063178),(618,576527280475168830),(621,139099764621342),(623,864776896872423488),(629,1026937277300359313),(630,626472923628204698082202681430),(632,9298203969773158998185),(633,2515288684753397086542147658792966),(634,97318389399567),(642,138553029296257),(644,138553499295900),(645,8412683683695116361863),(646,75264044999736955525202114),(647,139103321989277),(648,3800466176182080364561),(649,35667112144807742734065689),(650,409875400215879694),(651,481935743771074586),(652,4722897966455654432799),(653,3800421135787424604191),(654,4353827965996116467737),(655,1094478076094898315),(658,414381199000559645),(659,549505682912321598),(660,65289927034748691030958154),(661,98967925956698),(662,436899747295928349),(674,76473745663674068514472104),(675,2312459644815663473045342135771150),(677,2312459644815663563120083932143647),(678,73449401725068868234485894),(693,1523758),(694,12214788186),(695,259998239548003133278107533346),(696,71334297995519290030301324),(700,436884901674221593),(701,837771247731761298),(709,576529479699750974),(710,32947139672586426409041964),(715,1139531665762648237),(716,138554371711148),(722,9335174031209676832968),(725,1139544310817661106),(728,37178785865093753489162280),(734,76171513983568989845381297),(743,1139547061408465069),(745,481918149437284378),(746,549489738181656602),(747,13724918087124272185396),(748,13724936101522781667380),(750,1139547611231690973),(751,38991658108215576318369817),(756,138555109671041),(757,1117027414004367540),(758,1135041812513841332),(759,1135043461982617780),(771,1012672734756945604285812719641),(772,76472970819354333613318338),(776,4759723890163034218518),(789,5755933640735561760827),(797,8301904116418469838986),(813,963870382660976690),(816,563013731606028348),(819,139102986281117),(820,1117015860943790113),(823,7896026202246511738904),(827,14905550244087023272000),(828,14351864145614343323654),(829,465521978325794411181817249814),(830,2312442300355490579888528234397714),(831,15089887040847405711394),(832,14315123789751604543522),(833,14499591230488700059682),(834,14647165183078376472610),(835,14794739135668052885538),(836,14757976291497346859072),(837,1139547611231617208),(840,3186995),(842,16711983320),(843,80273610948654),(844,16913416315),(845,80273610948638),(846,68917073721255861844885649),(847,14647165200672710262850),(848,3318087),(849,14942313105852063088706),(850,15052993570294320398402),(851,80273610948710),(853,282280555275775397087943393298),(861,1094477526137757873),(862,37480722140563735033741346),(863,702641815480746012),(864,70376663900219),(866,1116972981198831736),(867,116010826260627),(868,80273610948714),(869,227),(870,136355885244595),(874,544971292731129894),(892,684627416971264024),(909,9334921798841869369497),(926,414381198463688735),(944,105565599522880),(946,819735405792378934),(948,837749804301860922),(950,864771402066083904),(951,481935193209880590),(954,75264561459018777228664984),(955,963869287847886934),(957,80273610948698),(958,1008886590141939808),(959,64080595611984007657504902),(961,101167352135857),(963,563003285842886688),(965,122408203798455938494070850),(966,1139516820207960209),(967,76171514204269011489185972),(969,1135006073687965820),(971,136903694753961),(972,623997044361322215168565248160),(974,9298276039460415529129),(977,797216303042912298),(980,10470252679),(981,76171477315281164759933111),(1035,133605831188693),(1058,581012186189774870),(1100,1026942225639678146),(1101,2287612463763440263185),(1102,4722659247634904252433),(1103,4353895526037841174575),(1104,136904567431383),(1105,133605831123122),(1107,8412692696941886718105),(1108,12886392895),(1109,436897547735801887),(1110,102261426741275),(1111,70376663769147),(1112,1094477526070378630),(1113,125904550895649),(1114,3800308532600855978026),(1115,124806650757288),(1116,1094478076094898346),(1117,963849490866233359),(1118,1491007),(1119,391843957598208031),(1120,1523835),(1121,8301958174457740894356),(1122,16643973226),(1123,16644751479),(1124,136353804632183),(1125,16644489335),(1126,103916131229862),(1127,3947882487389555646478),(1128,123158188392481),(1129,58034195140034396565274655),(1130,8965991420966902775942),(1131,282280554095039643588122443794),(1132,1135043461982617785),(1133,118211527385238),(1134,8412557571359201657000),(1135,139104596877450),(1136,4722929468561154310176),(1137,67706967134359789363265632),(1138,1121523864993988761),(1140,1368201),(1141,584377823914947465753189056664),(1142,75264635309058112911671490),(1143,14497276099),(1144,963850593868234838),(1145,562985691509030944),(1146,5132066193989547003012534693806256),(1147,1121520015226888345),(1148,106115221495968),(1149,123709555286176),(1150,123158188269598),(1151,1008911879848861720),(1152,1026919682631073959),(1153,16912957563),(1154,1008911882130563130),(1155,138553499058305),(1156,123158188269658),(1157,707150362641645626),(1158,1134987379708313724),(1159,8265010643114793304097),(1160,9335079445721964413122),(1161,1139531664957218976),(1162,123708548317337),(1164,16980418780),(1165,1008906376451637281),(1166,517972787999858758),(1167,117659958960158),(1168,9150548936445525671993),(1169,1135024766056366199),(1170,9187573042176412975271),(1171,1117015867252465760),(1172,1121496924475826326),(1173,7121285487298574753916),(1174,106114483224733),(1175,14315123807345938333762),(1176,1013431426219999262),(1177,16980418748),(1178,136353804115998),(1179,1013429225385042039),(1180,136347428249630),(1181,136351656632350),(1182,869297544769192109),(1183,133606032556210),(1184,16309330098),(1185,1139516821147631770),(1186,123314123386405014953541657),(1187,133047819984926),(1188,14430003350),(1189,1116998272918937664),(1190,1117015865104982112),(1191,1139547611231699122),(1192,4464548950739855573017),(1193,138547123134494),(1194,102259950567438),(1195,136352327802910),(1196,1135041812513890484),(1197,9335174021313803600056),(1198,4243215040154167599151),(1199,1117010363989803073),(1200,1139534415615631438),(1201,1139547611231748312),(1202,68009899673635633255907392),(1203,138555109933185),(1204,136354475286558),(1205,136354475802753),(1206,1117015865105063990),(1207,864758204167880730),(1208,4722659249833927507985),(1209,139101174341792),(1210,3800470679781707800623),(1211,481935193277063182),(1212,123157785567328),(1213,507950),(1214,1135007723424800798),(1215,1116971880478531599),(1216,1572927),(1217,4722659247634971361311),(1218,1008869545362612320),(1219,4353949563736952528918),(1220,1008892084880662555),(1221,136354475286630),(1222,16309330130),(1223,216198623187427342),(1224,118211795427475),(1225,1121515066753458342),(1226,102265051201563),(1227,106115422937269),(1228,16711983288),(1229,837755300987322429),(1230,138553498763357),(1231,752144571701780511),(1232,4464503913093844484121),(1233,4611978786491785805853),(1234,138553498542158),(1235,1116994424628682904),(1236,4722911482202070384665),(1237,2287643988960831848462),(1238,6494024117452704669832),(1239,1116998273120780461),(1240,38690238436167346182168605),(1241,100061598310439),(1242,544999333096251417),(1243,36876591452328370553446455),(1244,6604483882421530288226),(1245,65289669010057027776749704),(1246,136354475204704),(1247,138554371571884),(1248,102816753819802),(1249,4280162589091381600311),(1250,436892599530430478),(1251,3947882487389488463886),(1252,117659959230487),(1253,74960522106096258303393944),(1254,9335174031210079281335),(1255,1135043453391888414),(1256,36876480731318886796550223),(1257,10201554968),(1258,73450250387850510396645450),(1259,4543636121564276837891334390202390),(1260,6604465837232668205078),(1261,6973445756352803045408),(1262,1116998270905163831),(1263,136352327721024),(1264,134706416476306),(1265,123708011552925),(1266,136351925076011),(1267,35667111987164711735386134),(1268,38690090871222504912248857),(1269,3800308532600788828174),(1270,869291496716894365),(1271,869295344940482606),(1272,35667111987164711735410735),(1273,8929197027406663803080),(1276,864757652734271518),(1277,3800308532600855977998),(1278,4353683833214512390169),(1279,36574359754197344811474969),(1280,68916704763853643288092819),(1281,4243237584542865252399),(1282,139104060407989),(1283,1067420189077553226),(1284,106115490046121),(1285,869296444452053111),(1286,6604465837232668205094),(1287,1135030814645682332),(1288,581012736281559062),(1289,102816283836554),(1290,1139544860908855483),(1291,1139514620849135674),(1292,66800235601394356569202717),(1293,1121502422638190760),(1294,8412710712439907877058),(1295,123157517099104),(1296,118211594494102),(1297,9039931536143424225474),(1298,8412728726839155589314),(1299,9187505493132019597506),(1300,3948017612972643278877),(1301,58032940865028971502764074),(1302,1116998273120706712),(1303,869295894763380881),(1304,1135044011537137865),(1305,4243233079294842822703),(1306,302093037177474007727421743159),(1307,7896044233141655486520),(1308,616567893005251421378190950552),(1309,1013416029835354127),(1310,623996742166607659126263726214),(1311,100617260548230),(1312,8302012232500166361208),(1313,106115020226720),(1314,1026944424327389378),(1315,9298280542513307254996),(1316,4759656335617726603289),(1317,1094477526070509718),(1318,123709555318944),(1319,1094477526070542490),(1320,4722659247634904195089),(1321,106115221528736),(1322,123709823721632),(1323,139104060383445),(1324,648552434423423018),(1325,1139547611231781084),(1326,85771571175457),(1327,9039899997201130422428),(1328,76473561164692741804105885),(1329,136905573990569),(1330,819734300642762767),(1331,819734300173066256),(1332,105563317608481),(1333,1094498968359362743),(1334,1013430876196315281),(1335,3948067152569081389070),(1336,4353697344013394558998),(1337,1121520016703504534),(1338,100616656593031),(1339,4464404833902378024992),(1341,819754099772031030),(1342,869298094524833945),(1343,562999986703556637),(1344,8412728726838417309849),(1345,3948017612972643049501),(1346,4612167953620597465117),(1347,481939042305957930),(1348,134702725243050),(1349,1099011914909532372),(1350,1139536614840238273),(1351,70427603630808318149271692),(1352,563003285842771994),(1353,136904298913987),(1355,1099011914909311159),(1356,106115221422225),(1357,16241320023),(1358,604188189162971132675796426774),(1359,4543735173391551892811294102880392),(1360,436892599530545169),(1361,869298094525046962),(1362,106114483200145),(1363,1139547610761887957),(1364,4353895520541424082966),(1365,4353683833214512390166),(1366,869297544769020057),(1367,55616491349509745386070151),(1368,12214329390),(1369,138544975421470),(1371,9335174025709970989229),(1372,103366643826860),(1373,5755933623141227905055),(1374,76473745596118426715701408),(1376,14564352151),(1378,4722911482202070376473),(1379,74962108616168486349439136),(1380,106115489931424),(1381,1013416031648391321),(1382,1008905284121591904),(1383,1139544861982597307),(1384,972895731106513090),(1385,963872585375948886),(1386,864791188308623407),(1387,1121520017039089872),(1388,968375087236792473),(1389,101167352135848),(1390,463918595744325646),(1392,4501419935184131153951),(1393,106115422855328),(1394,4612235510914348630090),(1395,103366643851442),(1397,869295345343209638),(1398,139102986346675),(1400,36876185511338519071940639),(1405,3948013091778883608607),(1406,4501419935184130924573),(1407,9298276039463033012434),(1408,38688024583653881836445721),(1409,1013428676904296593),(1410,9187491976835109552322),(1414,138553834602625),(1415,76473745618638075261067458),(1416,75264044999739702894657693),(1417,1139544312227045589),(1418,1094478076094898330),(1419,138551552901249),(1420,85768014356507),(1421,117660629655616),(1422,139104462839981),(1423,7895616335099546132494),(1424,837755298772639802),(1425,576525630670856254),(1426,123708816728209),(1427,950324398467506246),(1428,1121523863249158325),(1429,136904835391622),(1431,9334921798841399476370),(1434,4353827965996116664345),(1435,136352327802958),(1436,1139540462862344379),(1437,4759656335617726799897),(1438,9335169527061367455956),(1439,35667554695511681882382361),(1440,4353895502396998934550),(1441,6604483882421530288210),(1443,4464643538428000198681),(1444,869298094457725081),(1445,118211594018951),(1447,1139544860908806301),(1448,901257829801652386657408204843),(1450,702640711069343769),(1453,9335079443521531822237),(1454,616552476138581021862728048656),(1455,9335169527061367455961),(1456,118761684885575),(1457,1139516819335520305),(1458,1089989871509602502),(1459,4722803382616336891921),(1460,14942785992609566883906),(1461,106115489857681),(1462,1139516819335520401),(1463,972895730301067417),(1464,1139544311555612853),(1465,8412584596254762442891),(1466,4722915986900672438303),(1467,1139531664957333621),(1468,7969961829224621981831),(1469,1139516821147566234),(1470,76473524199153047258488986),(1471,58032387359115173029216285),(1472,1089975025887764626),(1473,1139544311555645621),(1474,8412728728488221622432),(1475,8412728728488422949024),(1476,133055337078985),(1477,1139547061408727245),(1478,1094477526137757862),(1480,5839052830),(1481,2434178864865468816020628893401122),(1484,1121502422705299632),(1485,139104597278925),(1486,16644980855),(1487,9187505488733838868674),(1488,1121502421899804825),(1490,1139547610493149365),(1491,1139547609687875765),(1492,8929070911221921120426),(1493,133603750527158),(1494,1135041812513849533),(1495,136903694672041),(1496,65288746528717261354746001),(1497,864776897476436001),(1498,4243215057748501389391),(1499,53199119357155448965939336),(1500,139104597016749),(1501,68915671624569631903293579),(1502,1094477526137757864),(1504,1062977069368320145),(1506,64383048328715367900954771),(1508,563016481593065532),(1509,1139544311153000629),(1510,123160135016604),(1511,1139516821147631786),(1512,1121502422705299616),(1513,105563586494497),(1514,63),(1515,851282596369686674),(1516,133055471313042),(1517,517963990832963606),(1518,1121515067424596151),(1519,4243161012903637934105),(1520,116009685147786),(1521,626472622208469602207069176002),(1522,9335174027911947329752),(1523,1139547609419407541),(1524,12214820918),(1525,1139544312226742453),(1526,1139544861781491921),(1527,616555801939071663091001532552),(1528,1116992773347090489),(1531,37783433282878050847334432),(1532,117269494144196338226946082),(1533,8412728729037172129949),(1534,1121502422638190765),(1536,1139540463198052540),(1537,133605831155925),(1538,1139540462862295197),(1539,136902151053472),(1540,119311374639250),(1541,70376932425790),(1542,1139544860908757149),(1543,1094478076094881962),(1544,869291496448458905),(1545,869287647553724561),(1546,869297544567718041),(1547,106115020071065),(1548,136351925067834),(1550,869295345544462493),(1551,139104060121269),(1552,7121294492848293650486),(1553,139102986313901),(1554,1121529913046163637),(1555,7121294495598012334134),(1556,103366643761299),(1557,544755278406032920444406988938),(1558,76472970648196653763477643),(1559,623995229164667742869735792818),(1560,869296444452053046),(1561,102258474082319),(1563,752135225852944398),(1564,16309174450),(1567,873796744135131270),(1568,73450582442805770187129014),(1569,34760565381070958293868591),(1570,118211594076294),(1571,864774697849143329),(1572,103366643605651),(1574,15369437304),(1575,1139514071965917361),(1576,106115422945453),(1579,481918149437308975),(1581,1008906378531954727),(1582,65288746582760457151651976),(1583,38688024583653881232490513),(1585,9664061455),(1586,1121502422369714342),(1587,1099011914909556950),(1588,106114214731921),(1589,9298023790048297885727),(1591,102265051004955),(1592,1121530463204548777),(1593,117659958960218),(1594,554660008826812758685718421535),(1595,391843957598109727),(1597,105557411618831),(1598,1089970077414260850),(1599,98967590600734),(1600,837768498281513018),(1601,98967590600794),(1602,819708464736944157),(1603,9335169527061367193780),(1604,864790096045736000),(1605,9298276039463032791218),(1606,9150449851754151936057),(1607,6604465833934066016281),(1608,963875878675734592),(1609,102816753819818),(1610,76473487157030168680571050),(1611,121510397894802),(1612,76473708765660331235451051),(1614,1121529361075724457),(1615,5755947168027185471570),(1616,1094492917018550406),(1617,4722659249834464370713),(1618,1121502422503882858),(1619,73146948904731627220058258),(1620,846779545893945483),(1622,1094477526137757831),(1623,49483862368327),(1625,117659958689855),(1626,1139547611231781052),(1627,9150688559029829476539),(1628,435806883542358030672054009992),(1629,846779546162536602),(1630,869297544769216672),(1631,58337570707446325763637278),(1632,7121289991998317871264),(1633,869297544567799968),(1636,1121502421899878560),(1637,1099011912359174291),(1638,1008911882129981473),(1639,8412728724089973784721),(1640,68915671629080378624761991),(1641,76473265980763713637466300),(1642,54408192786748712834834463),(1643,16912441374),(1644,1013431425616011294),(1645,98967925956638),(1646,65289410570967669760229521),(1647,1139516821147680944),(1648,1121526063547621552),(1649,9298280542513306992820),(1650,9150648024434629542056),(1651,1139547610761617589),(1652,9150548933144977547322),(1653,102816753819820),(1654,436899747295928345),(1655,344407132251434698095235224821247176564905),(1657,8412728728488490205378),(1658,9150404799260976144438),(1659,292188609098676389906676637721),(1661,1121523865061171383),(1662,47152608240772939535212575),(1663,1117015867252736089),(1664,1134975281925840971),(1665,869295344739156113),(1666,73147945024407458219982998),(1667,8412728714190879137937),(1669,1049457474863251650),(1670,8929061902373466046641),(1671,941344690761965702),(1672,516155),(1673,869298643206905886),(1674,4722803382067185049629),(1675,106114953125918),(1676,123709084262415),(1677,1121502422503882782),(1679,4612235521359776063548),(1680,963875885588070463),(1681,1121502422637977753),(1682,896308694488260742),(1683,869294795721678902),(1685,7121262966551994310710),(1686,68917073721255315042222240),(1688,4612235490020875821085),(1689,65288783476248604570755208),(1690,100059182391311),(1692,4722929486155488034848),(1693,292760367212609550),(1694,4722897966455654572094),(1695,544983389170819097),(1696,74960522101592658407694488),(1697,1135030261869674529),(1698,9298276039463032750258),(1699,4612235521359776063517),(1700,4612231017210325721117),(1701,1139516820879220912),(1704,1013416030842986649),(1705,8929061902373466046632),(1707,1089989317391171718),(1710,7084252339176946802713),(1711,869283245211238416),(1712,8264843959342521901081),(1713,463901001410535438),(1714,7121271967153038532638),(1715,1116991675178483832),(1716,4501492001574866247722),(1717,16241320042),(1718,8265136729060617158800),(1719,9335065932719629418634),(1720,4722659249833927499793),(1721,80273610948671),(1722,995384038737985674),(1723,9187491977930661314694),(1725,16241320014),(1726,968374535332282392),(1727,4722659247634904244241),(1728,851249057170874460),(1730,810742502202212376),(1731,98967590600810),(1732,1026919682631098536),(1733,8966135552648190288023),(1734,98967590600782),(1735,100060793004071),(1736,549472143847800858),(1737,6973418741901662961693),(1738,486447588594638895),(1739,85765866643483),(1740,4243233079294843084879),(1741,481917598943272974),(1742,4243237584543737667631),(1744,1067478468093370536),(1745,8929188004256167878714),(1746,123152483745867),(1747,5608057922228349820951),(1749,123155504037921),(1750,265738769448386574),(1751,477896845173195353846318374943),(1752,98967590600806),(1753,1139516820879220896),(1754,4464630029828476887065),(1756,3947868970543292342289),(1757,1116992771199459367),(1759,73144218426251469790765073),(1760,355825057190371342),(1761,4464643554371925901368),(1762,819687570996060174),(1763,3800421135787424473102),(1764,76472970675220451356410024),(1765,1103505066894467201),(1766,355810761995763743),(1767,837755298772369439),(1770,11879669898),(1772,102265051119674),(1773,1121498023584800846),(1776,869298093786661009),(1778,4501419935184131317819),(1779,409860555399315482),(1781,7896048723000072126550),(1782,75264044999739153810210976),(1783,1121530462734844057),(1784,4722659249834733010976),(1785,562985691509096480),(1786,7896044218846057586715),(1787,614065412352187939103642755131),(1788,68917073725751215135105169),(1790,66497856833787026402869393),(1791,4501492001575336108111),(1792,1094498968627724434),(1793,7896075762190894997590),(1794,7896075755043331186774),(1795,1121529912375124149),(1796,562982392370028573),(1797,626471110018015262564363714617),(1799,1013430876934242449),(1800,9187505493132220842144),(1801,3800421136337515962385),(1802,1139547611231649980),(1803,9335043399330544656560),(1804,3984978655114472939567),(1805,4501523500931586908202),(1806,1121502422235349149),(1807,616558824216758743311718809686),(1808,75264044999732556069077149),(1809,64684652625860011723268182),(1810,2914864812664348262431),(1812,9150449851751937613857),(1813,76472970819351583693226144),(1815,136352327802970),(1816,5755866086741151178811),(1817,7545373322689643506665528953864244),(1818,38690090632502035968614432),(1819,2064507),(1821,806210858115325990),(1824,837755300987248698),(1826,123153691926624),(1827,1135007169910759478),(1828,12214788183),(1829,139101174431917),(1830,105563317329944),(1831,1139547609419391129),(1832,9335174031210079502548),(1834,1982587),(1835,139102986543292),(1837,123153557487707),(1838,73146948904729977818603692),(1839,16241352782),(1840,1007694),(1842,139102986395821),(1843,9150404794861318774800),(1844,8412562077158120718504),(1845,123158188490785),(1846,7986897002),(1847,864770297587687439),(1848,9335083948771232022684),(1849,864771402066083903),(1850,70376663531550),(1851,1134992876326101017),(1852,3948040130970779901981),(1853,8412557569709464420508),(1854,1121514517064655001),(1855,136903627448473),(1856,1008923977161121878),(1857,4612231017210392879133),(1858,806211407535628314),(1860,9297996781647895527547),(1862,55617339886177951920021518),(1864,9150454359204419666040),(1865,66497856833787026402918545),(1866,12483518599),(1868,6863008500583537827867),(1869,66498483964537087903039633),(1870,837749804301860987),(1871,55617266144289887205113992),(1872,1094492919233421465),(1873,43435205845006),(1874,8264983604474263158880),(1876,55616380669045303061651592),(1877,4464404830053416165406),(1878,8264843965394064212027),(1879,30239724199966),(1880,1121529912375025817),(1881,8154420235271450837128),(1882,13087326310),(1883,65289853400915678606860424),(1884,14362787959),(1885,1007646),(1887,702609375927787548),(1888,67706967192906584519057504),(1889,16242098295),(1890,16643973198),(1891,16643973150),(1893,9003105606937009922230),(1894,105561371533376),(1896,133605830877331),(1897,864793391291703329),(1899,123158187851809),(1900,1026919682966642856),(1901,12214788211),(1902,837768498281513083),(1903,133055269265494),(1904,68917073689727917956006041),(1905,450657326354883521571874848799),(1906,106111194562666),(1909,614085964091062825059390668838),(1910,68917073743778260310032537),(1913,8412728728487013384345),(1914,12483256350),(1915,7969961814929763008662),(1917,16644006008),(1918,1007718),(1919,869298093987930257),(1920,1094498966950027442),(1921,941308952808382478),(1922,806211407468380186),(1923,6862540110278970171406),(1924,102266796204086),(1925,138554706968699),(1926,1116994974384054330),(1928,123155772473377),(1929,67705601845572965102927903),(1930,869297544030847121),(1931,1139516821147566131),(1932,1116958683587534863),(1933,1026926830194761881),(1934,963853891262038105),(1936,83569393803297),(1937,102264782938136),(1938,100065759649816),(1939,68915413320603656676008073),(1942,85772108308513),(1943,8264843959346481815611),(1945,8265105217604838694970),(1946,623986462939549752499876061209),(1948,38690238445174544228802591),(1950,810742502202146832),(1952,1134992874514653262),(1954,1121502421430018193),(1955,106115489833105),(1957,56825306493165181198278796),(1958,105559962165281),(1959,7084207325725359611937),(1960,4543737650481146651058823999266847),(1961,106115154387104),(1962,14362271834),(1965,8929075414271926919334),(1969,105565331054656),(1970,869298643206905946),(1972,4501487489728901693519),(1973,35667112104275346087731225),(1974,968389380955103382),(1977,65289927079803932852248712),(1980,1008911876761067551),(1981,105559626563617),(1983,576514084792041504),(1985,123158188081185),(1989,85767947296801),(1991,4722659249284775673885),(1992,414381198463688733),(1993,7084369463007519711265),(1994,576514084792107040),(1995,878307482668359705),(1996,414381199000559647),(1997,576529479699750971),(1999,864776896872398881),(2004,12214788174),(2005,12214788202),(2006,1121514516997619865),(2007,70428083376767420421308561),(2008,819734305005428752),(2009,9298028294199628144764),(2010,136354475286606),(2011,3948044634570407501871),(2012,9150593965844059193473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576334 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28c2d78a310a19 0x2c5c2f4850503ee 0x2b32051c907161a 0x1ed20fbcc890cea) (w 0x104e3fe880112ba 0x219c435895d0f81 0x141433a84128a0b 0x6d40dc81f68827)) (q (w 0x19d43f745058376 0xd040fb4565902a 0x163e0518ce70c9e 0x166e3f486730fa1) (w 0x17a640086731125 0x19d443580f30e59 0x190e2ba858e8c5f 0x1abe43386750ff9))) (q (q (w 0x18be3178f910e45 0x1ac643486750ffd 0x1ed235bcc931751 0x188a39fc7c10cea) (w 0x2002175cdcb05d6 0x1ffa3b9c86b0cea 0x3222410c88f0ce6 0x1db243ccd670ce6)) (q (w 0x7da452c6c50ce6 0x104e20982e305b2 0x1fca473c12312ad 0x19d406c490792be) (w 0x2e7c01185031e5e 0x14144b580a30cae 0x80c26b89090aca 0x19d441840238d62)))) (q (q (q (w 0x98c2df40d98fe2 0x98e32c86570882 0x7fe10381ff09e5 0x81e43186750ff1) (w 0x319a279c6750e45 0x24245da87730bb6 0x3644b584890146 0xb8c2bd49179d02)) (q (w 0x170c14880b903ee 0x15ee4b580a3129e 0x25ac30e82bb0826 0x241432e897b0d96) (w 0x25ac638858e8827 0x104e11184128b1f 0x245c5cf80231735 0x1594282896b0146))) (q (q (w 0x19744bd86af0d96 0x36743b9495f920a 0x28c482895f0bb6 0x25ec35886af12d6) (w 0x195c6ff495f8cba 0x36448489f58a86 0x176c3b986af0d62 0x163a4fbc96b0146)) (q (w 0x16b22c7c5a30b3e 0x245a321c96b0c86 0x163c3218591173e 0x25ac051895f13ee) (w 0x1abc36585650a0a 0x3a04728862e922f 0x2414484802307de 0x190c1db84d70a06))))) (q (q (q (q (w 0x16b430983e50c9a 0x3642b2850512d6 0x25ec35886af0d96 0x245c2c48a570cba) (w 0x104c32740238146 0x104e2d180a30b1e 0x163e32c8657136d 0x24142c78d0d0e7d)) (q (w 0x163e35787730a86 0x1ec73786750dcd 0x196432b89b88c5f 0x1e0c45a873e8c87) (w 0x8e432e897b0c86 0x1dcc2a186170b9a 0x162401184130bb6 0x1abc4b580a3122e))) (q (q (w 0x2b7474046438d62 0xfec201807d173e 0x2a412d86bd040a 0x195c2dc85bb0726) (w 0x159428286390cb2 0x1dcc2a1820701b2 0x25ec0fe819b0d5e 0x7dc0eb873f0cba)) (q (w 0x163c32181f9192a 0x1ac42e685db0c2e 0x162401184130bce 0x1f6051896b122e) (w 0x1e0a103c62f01b1 0x150c03e84039372 0x17342ed86170ee6 0x245c2c480230826)))) (q (q (q (w 0x196432b86af0d62 0x2422011c96b0146 0x1ac420d80d912ee 0x1674011407d8046) (w 0x141401184eb14ae 0x1f410380a30aca 0x2082011c65d12f6 0x1f6011881f144e)) (q (w 0x8c4048a27166d 0x103e20785e8840f 0x19cc444881b144d 0x2292209c0230ffa) (w 0x163e0068013002e 0x16e6339897f0829 0xfbc2dc8e6f0829 0x12cc103807d1c5e))) (q (q (w 0x10d4214841b076a 0x16e6011865d12f6 0x6403d8add0825 0x340098017101a) (w 0x10d420d8207148a 0x10a4520865d12f6 0x28c31c89650ce6 0x17a60118535085e)) (q (w 0x17a2317c9190145 0x8c297862f0b72 0xfbc32b89d48b73 0x162403e82071c5e) (w 0x28c1da83b11626 0x1ed22f4c0230966 0x1f32317c70101a6 0x18bc339871501a6)))))) (q (q (q (q (q (w 0x81c5da84128c5f 0x103c24484a1120e 0x8c2598e2f0bd2 0x3642259c3b1076a) (w 0x323210ac219042a 0x2ed4717421997e2 0x12245128413120e 0x104e2c78b370046)) (q (w 0x6ec0da81b910f1 0x190e27d8b8a8bd3 0x19d63e686730f69 0x28c2f486430825) (w 0x3ad2209c023081e 0x344068811176a 0x103c2448207144e 0x81e01184130952))) (q (q (w 0x21dc42b84d713a1 0x81c41a8919108e 0x12a420780a30cae 0x1eea103c0230826) (w 0x1c140f180d3056e 0x1f1a452c0cb1b1a 0x1c3c0f180d3056e 0x32c4528bb51b62)) (q (w 0xdc2452c659093a 0x100c3de43718cba 0x1fcc425854306e2 0x195c45287071092) (w 0x21021b8c2390cb2 0xadc065882f130e 0xecc3c1808303c6 0x2cec3df44038446)))) (q (q (q (w 0x88c1b884030e12 0x12f455e8155062a 0xecc1d3861311ea 0x16e45cd85cd0c2e) (w 0x164427d8a050ca6 0x104c25482070146 0x12242598023081e 0x210441783c10cb2)) (q (w 0x55418a822306e2 0x122420785cd0c2e 0x194c5cd861311ea 0xe9c55e8591140a) (w 0x81c27d85b90766 0x104c25484bd0146 0xdc442c84b30046 0x55418a88f50446))) (q (q (w 0x194c2e686130c2e 0x16445cd8abd140a 0x81c1d983a709f6 0x12cc2dc84890146) (w 0x104c25e84a9081e 0x239c2e942078046 0x255a1b8c3150b36 0x183c1548715019e)) (q (w 0x2e3410c8675038e 0x2084244865906e2 0x15a4329864d0b9a 0x25ec1fc81e903e6) (w 0x81c2d7801b07ca 0x38bc32e80a30046 0x8c10385af0036 0x19d406b861086e3))))) (q (q (q (q (w 0x3ec4838957056e 0x7cc0f483710956 0x6c59b848907f2 0x16e429d82070b5e) (w 0x1ff21b8c3e50046 0xdc4201c8890ce6 0x81c01185af0036 0x100c4fd867486e3)) (q (w 0x88c43c82511cde 0x25ec0518a050ca6 0xdc42d682390cba 0x81c2d7801b0b72) (w 0x233c2cd440f8046 0x8e4410840f0d76 0x21e41288e6f03d6 0x16bc00d86530446))) (q (q (w 0x28c1038a050046 0x16e41b8897b0b5a 0x366c2cd440f8cba 0x19744bd82390d76) (w 0x104c6dd82348827 0x7ac207867312fe 0x88c4bd887904a2 0x194c1b885ad0472)) (q (w 0x16e4051865d140a 0x81c2d7801b1042 0x14744ab43718046 0x196420183c1081f) (w 0x28944838b370912 0x163c2f48a810e2a 0x8c10385af0036 0x104e05183710b22)))) (q (q (q (w 0x19cc3808b1b081d 0x2a0424486590826 0xdc42c88a25120e 0x6c2c785e90146) (w 0xdc601182070b5e 0x16b432e823906c9 0x29ac2cd82031bee 0x9d423b84390c5e)) (q (w 0xf04545864512f6 0x1f448386cb0806 0x182425d83e51c5e 0x135c48884fb09fe) (w 0x2cdc2c785e906e2 0x12cc10385af0036 0x28c32e86590b72 0x14e2011c0230912))) (q (q (w 0x105203ec4ff030e 0x1ec20a420780f2 0x1914475427587de 0xdc6477880c86cb) (w 0x38aa201cd0b0c35 0x18541b2440f91f6 0x1a544ad8a4519e6 0x28c2f285e70046)) (q (w 0x104e011861a86cb 0x1794225c9f30895 0x1a2a259c64d08ef 0x25ac01180a30af6) (w 0x135c46987f48af7 0x46439b458f92ae 0x20842c785170ce6 0x255c26b84ff1c5e))))))) (q (q (q (q (q (q (w 0x20822c7c0a312d6 0x14dc20d841507de 0x166e4b5858f0046 0x16e637886730db9) (w 0x16e403c859b1c5d 0x255c2c78537086a 0x25ea2c7c02312d6 0x16e632e859b80fe)) (q (w 0x164c2b984f50b59 0x1d243aa84db1222 0x28c32e85330b72 0x25ea27ac58f0c0a) (w 0x197427a85371a32 0x5c00c44f58046 0x1b7c20745b98026 0x10d449880790dd2))) (q (q (w 0x18e427a853d0a72 0x23f227ac0230146 0x13d632e84f50b36 0x14522e9cbe50b59) (w 0x216442485370836 0x145601184f50d5e 0x24242f4c3ef0d61 0x2b7420c841b0a6e)) (q (w 0x184627a80230782 0x4b46798cef0a6d 0x8c05183711d02 0x184e2c78575036a) (w 0x145630986110a29 0xee4484876f0d61 0x298c2f28b6519e6 0x6d427a851511de)))) (q (q (q (w 0x163c011857512c6 0x7ac2e945158146 0x23bc09d86211712 0xd92308c57512c6) (w 0x105458f89091022 0x7ac17985ad0836 0x13d453186210c8a 0x14543088baf0aea)) (q (w 0xd9605180230b1e 0x303228ac66703ed 0x28c28a80a31b96 0x67c0ff451586ca) (w 0x98c2c0858707fa 0x145c6e08543078a 0x15ec09187731d46 0x1ac4365890507de))) (q (q (w 0x195c0db8dcb174e 0x13d405186390cb2 0x1abc2b4890911fa 0x12cc568419f8b1e) (w 0x1ac41f781d51d02 0x67c0fb859314b6 0x8c05185730d5e 0x15941b284f50b1e)) (q (w 0x13cc4c4419f9212 0x3a020eac9090232 0xee4263843d16ca 0x1dcc48486571b82) (w 0x163c011819f12c6 0x13d428a81d50146 0x19342f285e911fa 0x24242c780a30b26))))) (q (q (q (q (w 0x241415d8b3e83ff 0x2e9c31188ff0e7e 0x7dc6e582eb174a 0x67c4b1877303fe) (w 0x163c01180a30cb2 0x163a0cfc8fd06ca 0x145c35841ff8826 0x15cc0eacb5b03aa)) (q (w 0x14142c780a303fe 0x135c48488fd0aca 0x14140ea41ff833e 0x135c48488fd0aca) (w 0x174a0eac0a3033e 0x10f47408b891976 0x7dc324802309a6 0x15cc3b983650bce))) (q (q (w 0x28c0ff85db03aa 0x241408a83ef0b1e 0x135c35885170246 0x67e48488fd033e) (w 0x28dc59085431f6d 0xb9415d8529192a 0x64c4bd862101f2 0x135c27f824b043a)) (q (w 0x10bc47d8cf30ba6 0x195c1d283ad0ae6 0x6c2d780230cba 0x6e40db858f033e) (w 0x1afa07cc3ef0146 0x4c00b87491506 0x75627f8911001a 0x7de29b841b0829)))) (q (q (q (w 0xfbc0cf84f50046 0x7fc26b81d483ff 0x6e40cf80a301f2 0x32546e287e481f3) (w 0x256c4bd819305ca 0x174c11c824b043a 0x13fc4888a450ae6 0x16bc27a865d09ee)) (q (w 0x103c0db858f0036 0x67c0dc80f9103e 0x33ca0eac0a30046 0x207c0ea81ff954e) (w 0x28c0dc859301f2 0x3e62c7819f0046 0x188a0eac81f03fd 0x169c6c385e70936))) (q (q (w 0x98c48c81d484c7 0x307c4ad41d58a6e 0x23b2131c81f1b0e 0x98c2a98645103e) (w 0x7560ea84f709f6 0xedc2b9859f0ba5 0x16442a98cf3148a 0xfbc27b81f684c7)) (q (w 0xd940cf80f903aa 0x28c011858f09ea 0x98c4fa881a85d7 0x3e40ea858905d6) (w 0x163c1b2819f0036 0x206a131c0a30046 0x131a175c3711b8e 0x339c3f143fd8246)))))) (q (q (q (q (q (w 0x100c27644139b62 0x145c21c843d09ae 0x104c2f3812307fa 0x7541f782eb1b62) (w 0x3e41df86570036 0x67c13184f506ca 0x100e05180230b1e 0xff40968b611b81)) (q (w 0x100c53783ef05fa 0xd9407c83bf03aa 0x163c27a819f0cae 0x7da209c0a30046) (w 0x7de1f7851709ae 0x14dc276842f1609 0x100c53783ef05d6 0xd9407c83bf03aa))) (q (q (w 0x8c2c784f5033e 0x339c39042eb8146 0x10bc23b440383de 0x285c29b82eb0caa) (w 0x7dc08c840309fe 0xefc0ea82630826 0x13d401180a301f2 0x67c00d85af06ca)) (q (w 0x2fb431140f98b1e 0x179c29b86510532 0x215c2c785e7039e 0x8c0cf80f91022) (w 0x25743ed41cf8146 0xaec17287bf192a 0x8744ad897b0326 0x14cc2b985d30a56)))) (q (q (q (w 0x16bc32e84ff1222 0x216442b840f0036 0x20441b281cf1906 0x28c011858f033e) (w 0x320c2c981ff01f2 0x3e44088857039e 0x28c2c78365033e 0x20240ff40f98046)) (q (w 0x36401180a3106a 0x14dc2ce80f9166e 0x67e01180f901b2 0x36343eb821d1929) (w 0xaec0f585e712ba 0x1eec4bd895b0c36 0x15cc29985d30cba 0x6c2d7819f1222))) (q (q (w 0x364404840f166e 0x20dc05188350046 0x92c0c941cf81f2 0x2e943108d8d05ca) (w 0x174c27f81cf175e 0x24442b9840f0a66 0x67c41a80d91012 0x28c01180f9166e)) (q (w 0x28e5ea83788047 0x25ea06cc0231815 0x37c43eb40f99152 0x5b45dc83150682) (w 0xb9453087050e4e 0x186c30f85730576 0x2f9c6c685931012 0x29443704193975e))))) (q (q (q (q (w 0x73e318828a833f 0x174c12b861515b5 0x1b8412584eb0b76 0x20d441c854314a2) (w 0xd043cf85930ca6 0x35ec41d81cf0fae 0x64c2e685e50bb6 0x2ebc5f38d8d106e)) (q (w 0x64c2ed8e5f1012 0x20c44a28cec839f 0x201c32984d71222 0x1dc4165867f0b26) (w 0x36341078833058e 0xedc1fd8baf17ce 0x15cc41a85e51012 0x64c0e782bb0c42))) (q (q (w 0x1f5a0e7c0230fe2 0x397c0e783410516 0x1fc40c985db1af6 0x2ebc5f38d8d0046) (w 0x150c4dc8ada839f 0x1c141728e5f1072 0x17345d78837039e 0x64c2ed883b1af6)) (q (w 0x1fc20c9c0230fe2 0x8c0c98fa906c2 0x2ee41a08278839f 0x17147278ddb0172) (w 0x1a2c2ed8a390b86 0x73c3658e5f0326 0x73e1608c768327 0x165a0eac1251c01)))) (q (q (q (w 0x56c39341ff8682 0x9e66b7865284c7 0xbae01189811815 0x302a1b0cb1f0829) (w 0x62460e43659d86 0x1c1c0ab874c8807 0x1ca41c582dd0827 0x4b41008ad304a6)) (q (w 0xbb4209447782aa 0xe2c19b87770e52 0x94c78a8b6b1486 0xf4e1e9847702aa) (w 0x380a209c4fd1d35 0x2ab223bcb4914ea 0x381423b82011c46 0x1d340b287f3182e))) (q (q (w 0x1d3223bc3d30dc6 0x1b8c23b872902b2 0x57c3a6447787a6 0xf4c37184770e0e) (w 0x7ac76c831088ef 0x211c55683371bd6 0x126c78d82008937 0x1ca43838c171c0a)) (q (w 0x211c3a6815902be 0x11de23b83d30dc6 0x126e48a8bfb1de5 0x11dc3f981650e99) (w 0x20b21e9c3d30dc6 0x2324605447796ce 0x134e012810a8967 0x27a276c3ef1541)))))))) (q (q (q (q (q (q (q (w 0xfaa279c06b085a 0x11ac06443eb805a 0x13d614c8b288193 0x141619983350eed) (w 0x210228ac6271815 0x3502294cc0b0c66 0x15c119820d0472 0x95c5e7830f03f2)) (q (w 0x1ef438382c513fa 0x80419c884f1d72 0x1132295c74d0f42 0x14141c34565816e) (w 0xf4c1bc457b849a 0x163e76f8c0a8b0f 0x15ee0c8857b0715 0x2c0a2cbc0b904f9))) (q (q (w 0x12ee1ff89110976 0x1ada2d3cc990d6d 0x174e10e8227196a 0x179619e8a890c9d) (w 0x15ba2f3cc1f190d 0x60c24d456f83be 0x17a61608a768937 0x163e6598eb90b1d)) (q (w 0x2b8c60385051c3d 0x19b44278843035e 0x14aa282c0230cd6 0x33ac2bd852b9176) (w 0x2c743d08cb31596 0x213c33888430672 0x8042828851020e 0x329a2bdc58f0046)))) (q (q (q (w 0x8341c2800f00ae 0x15ec3bb8ba9049e 0x14144288b1d0672 0x15ee100858f0046) (w 0xe2408381910a55 0xe143d08cb305da 0x14ae12782010672 0x14ac42186710a51)) (q (w 0x3ae43bb884b1966 0x11da294c107109e 0x135c37188430ce2 0x269c59c818b031e) (w 0xf4c2c98ae31c96 0x11de083884f0402 0x28542e38ccb192d 0x14a413785e30a57))) (q (q (w 0x8042bd833908ee 0x11dc705857a88ef 0x1ef45068ab88a53 0x276c69082011d72) (w 0x2e0c0e387770a52 0xf4c3d086cb1092 0x8c100857b0f7a 0x14a623b87f31a42)) (q (w 0x163e2e581ab0899 0x13ac2d64611861e 0x71c50686108c27 0x1e8449086cb1092) (w 0x164c5dc8cb50bc2 0x3ae43de85290682 0x11dc69082010af6 0x14a6230856488ef))))) (q (q (q (q (w 0x3ae44258cb30a29 0x80423b88510a0a 0x1b2c7808ab88403 0x1d7223bc26f036e) (w 0x18245af450592a6 0x15963358c0a8a2b 0x110c05380a501e1 0xe1c0f58ed8814f)) (q (w 0x41c3e740f18712 0x15ee5e487cc8887 0x4ca311ca530045 0x18b4605405f80be) (w 0x18be7c587f48c5b 0x19d6399815b0ffd 0x1abe3f482c10fa1 0x1ac6401815b0e6d))) (q (q (w 0x302a22cc4590fed 0x192c2cc46bb929a 0x2c744b347078456 0x22fc3a8473f8046) (w 0x1b3c16286f08edf 0x2f442de838a8ee3 0x125459a45bd85be 0x1b6c14386d08ee7)) (q (w 0xa1e18a8339069a 0x224a368c5f9004d 0x1c23cfc66b0036 0x93c63e404d809a) (w 0xa7463e47a18492 0xa761c4838703d6 0x142a3dec17f19b9 0x24ac53e450b8756)))) (q (q (q (w 0x20b615f89fc9043 0x42408683e71439 0x2126092814887cf 0x213e16d82d51905) (w 0x18bc7bd84ff10a5 0x24e049828c90f3 0x3a2146c18b013d 0x3a2452c4a91bde)) (q (w 0x20aa454c8f71526 0x1df4010866d020e 0x35cc60548a99152 0x69434b88a90046) (w 0x1b4475a469784e2 0x6941398e550d2e 0x327450d41a584e2 0x210c7b5870a8d2f))) (q (q (w 0x1d62454c8670ea2 0x8c761875b0c5a 0x15d4671462d9302 0x1d440b084589177) (w 0x233e53484598e16 0x3ce2469c98510cd 0x210c418886f0bf6 0x1c4a421c75110d6)) (q (w 0xd92312c7170c4a 0x3944c080231caa 0x9cc3ba8273034a 0x6960d280e501ba) (w 0x37b23bace551815 0x239e5fd8b25030e 0x7fa475ca9b1815 0x2da40d441ff89f6)))))) (q (q (q (q (q (w 0x70c23f8b9f077a 0xf3422b85d10872 0x15842b1862d0e96 0x25ec4a385bb0b7e) (w 0x20c368820f18a2 0x15a42b985750eae 0x95c671897d0ebe 0x694009800704d2)) (q (w 0x1d1c39d82ad1332 0x9cc3ad8bd50ea6 0x395436882ea8387 0x9cc0e181070eae) (w 0x395408382ea8387 0x216428b8d7a841f 0x135c10786d11ad6 0xd046168653022a))) (q (q (w 0xef64cc81b10b26 0x108c2d682510dd5 0x16446bd88ab0836 0x1ff42548b9f10ce) (w 0x15d408386d11d86 0x20c1078baf0912 0x4c1348273077a 0x70c1568999034a)) (q (w 0x2e7c25b80e88387 0x1bac5b3886681d3 0x267460586d11af6 0x26040118197151e) (w 0x26747ca420f9cd6 0x39ac10780e11086 0x25ec34c8023067e 0x229424486971302)))) (q (q (q (w 0x15d4041806712b2 0x4c07485a30b42 0x9c40d280071332 0xab413981c319c6) (w 0x1654117420f84d2 0x3a403385a3041e 0x824009800704e2 0x70c67185750106)) (q (w 0x9a4156899904e6 0x2c141b24067834a 0x1cc2074c9810046 0x1ff444588671362) (w 0x3a417586d1004e 0x1a6434b80230ae6 0x17b45dd861f0b9a 0x82400980670c3e))) (q (q (w 0x70c67185750106 0xab44cc827304d2 0x278430f4067834a 0x2acc3a840e997b2) (w 0x23440938450834b 0x21920e1c1551cd6 0xb8c45d420f845a 0x9a613482730106)) (q (w 0x172138c45312f5 0x17630282df189a 0x27941e786710fb9 0x26921b2c233055b) (w 0x1d7a1decfb5020e 0x11745c944238cda 0xc945fb86410436 0x21c408c8139026e))))) (q (q (q (q (w 0xddc0ee87810eae 0x17ec32f832f1346 0x1ff427485f50bfe 0x4de2ff89810046) (w 0x11ba09ccf050b95 0x17fc3fe421b89ba 0x2c5436581d4864b 0x9cc2368101067e)) (q (w 0x11b475c81371536 0x23642128034826f 0x228c2aa80b30d8e 0x9cc54b8a6b1c02) (w 0x7944e08d88806b 0x3924365803483ab 0x18e454d846d026e 0xb9425e8620806b))) (q (q (w 0x17fc01a87e2826f 0x29fc132863e806b 0x266c274811b1a62 0xbf432f86590202) (w 0x17fc2fd860308da 0x3a143c141018bea 0x6241c3838b062a 0xb7c47b870f0202)) (q (w 0x219c0918eb90cbe 0x17fc32c86650436 0xfd2080c46d118e 0x124c2be84730776) (w 0x13942eb86a50c7a 0x10fc57084c709c2 0x235c35486c30006 0xc5c0ee82110cfe)))) (q (q (q (w 0x196406888e111e6 0x17d42fd86030cbe 0xb4a001c31b0246 0x2384479821503ba) (w 0x180c32f86590c7a 0x17fc43887810bea 0xb946f785cd0636 0x197c6c880030e1e)) (q (w 0x1e042368eb9118e 0x219c09188711032 0xc6c32c86650436 0xc042ff81010ffa) (w 0x1ff418d81230cbe 0x17fc3ab85ff0202 0x4065ea8c0a8007 0x46e5e883390b79))) (q (q (w 0x17fc7aa80031115 0x3d6c111826a8007 0x18146818bd10716 0x315a0eecc6505be) (w 0x23341c3421b84ae 0x19ac3c9426585aa 0x225218bcd6705a7 0x259c20243bb8f3e)) (q (w 0x25cc6d98fb887eb 0x212a212c1071ea6 0x115e3a686e31b72 0x117622b843d0c55) (w 0x1d0c3ec8ce917bd 0x11764bd845d0dfe 0x216a239cdbf1119 0x124e6cd87590e7a))))))) (q (q (q (q (q (q (w 0x173a1f0cb1907c1 0x4d470044e1820e 0x235c36586530142 0x36342c984e10b5e) (w 0x352c18a82851412 0x8f41208d9104ae 0x3c1c1018afb0472 0x195c41982a11072)) (q (w 0x31bc3708107080a 0x318c3eb81890e96 0x20bc5ea897b0322 0x25cc6d98d8c8143) (w 0x20f2050c0a11ea6 0x138620282418cd6 0xe2c14f82491b19 0x139616f8f5317a2))) (q (q (w 0x1c9c63783631071 0x20fc27084e50312 0x1f5c5ea897b0142 0x20c41de80208143) (w 0x2865ea897b0142 0xc0457085b30cc1 0x4a21b1c4dd0246 0x8842f38b151da2)) (q (w 0x19c15b42098412 0x158616f8c6509cb 0x9a415a86cb1b15 0x15844928999020e) (w 0x15f616f80a117fa 0x33442be8c9d03a5 0xb7c4cc856117fa 0xb4c748457d8142)))) (q (q (q (w 0x15f427042d38666 0x24cc7344595907e 0x31442ca83391412 0x2c746c645958142) (w 0x16562ca82db05aa 0x15f42ca84e1107d 0x2a8c1048ab889c3 0x35142878cb7179e)) (q (w 0x265c7da85c51146 0x138413984050d96 0x822050c0a10afa 0x18545168d450306) (w 0x22e41108ed90b5a 0x9cc0d88adb0b8a 0x16b430a8d448413 0x82411583410446))) (q (q (w 0x9cc2e281b115b6 0x351432385ac8413 0x17140f582e303e6 0x1e746bb8cf289c3) (w 0x7a42d686470b32 0x32b45c682b50f06 0x82455c8d8d09c2 0x171476884770142)) (q (w 0x9cc36588a3148a 0x5aa104c809106a 0x138655c8a5f1c42 0x28b46a281ff1501) (w 0x13840d88adb0c2e 0x29141048b850a7a 0x202441a85c51146 0x9cc05086cb08ee))))) (q (q (q (q (w 0x194c09a86108413 0x9cc45183410b26 0x16b4275819e89c3 0x8c45c82211db2) (w 0x20d44048bd512f6 0xaec45180a10fe2 0xb9438285c50c2a 0x11dc36584e11a8a)) (q (w 0x67e13981b115b6 0xc5419f8f411a3d 0x138441f8627033e 0x1fc410488311072) (w 0x1b2c2e285cd0142 0x2b045d7419f84e6 0x254415d883d056a 0xc540118bd506ea))) (q (q (w 0x11dc0cf8d8d1572 0x5ec13986cb14d6 0x82441880a10fe2 0xb8456c8e008413) (w 0x67c6c682090e0a 0x9cc36584771da2 0xbc0168a4a833f 0x100410f8c48805b)) (q (w 0x82645b893e805f 0x9cc527821f03aa 0x29aa0eac29903ca 0x31240d181a70736) (w 0x26a438041a79172 0x15f601183751006 0x3c200802f0419 0xae40ea8b14805f)))) (q (q (q (w 0x22c20eac273056a 0x2d1a017c009005e 0x197c7b542b98742 0x10060db8c948743) (w 0x1bb2272c4e50565 0x165640f82430c26 0x25c22ccc3c1164d 0x195c71a45a38cae)) (q (w 0xb8c27245b38cc6 0xcf471b45bb83a2 0x1b2c53545bd95ce 0xb8458087108b7f) (w 0x174633186570576 0x1d642ca8dcd033d 0x1b2c2e288a30c8e 0x2e340df81e303d2))) (q (q (w 0x1ffc6c387330ba2 0x38dc19c83410686 0x21dc72a866312f6 0x38da2cac3150b7a) (w 0xbee72a82fb196a 0x84078863b10d1 0x31240d380dd05f6 0x147c58a88770cae)) (q (w 0x20e217dce551172 0x7e4331823700fe 0x88417d8a4b037e 0x25ec55c81b11172) (w 0x39542de85950cc6 0x69c15a42fb8eb2 0x165428f82fb195a 0x147c0d342fb9caa)))))) (q (q (q (q (q (w 0x39545f085be834f 0x67c3318e248b2b 0x7e44bd874f0b7b 0x6fc17d86330cc6) (w 0x65a2dfce55171a 0x25404c80e1199e 0x1b2c37288a31c02 0x25ec0f181e71ae2)) (q (w 0xce41a080110fea 0x38dc3a78857067a 0x293c4858053009e 0x1654009800f0b7e) (w 0x2e3415a81a7062a 0x39543318657195a 0x26617d863305fa 0x195c3fa862f06e9))) (q (q (w 0x38dc19c81978cc6 0x78e17e890b062a 0xb8c2be82b91005 0xdd464487010fe6) (w 0xdd43a241e78576 0xce41a08bd303ce 0x20120f3c3150576 0x1c5c0ab8375185e)) (q (w 0x195c0f38cd70e72 0x189c72a865f0cc6 0xc5404c82bb05f6 0x79c1a18e3683cf) (w 0x324c0f180e501ba 0x18cc72a88b9149e 0x78e04c82bb05f6 0x79e00381b70419)))) (q (q (q (w 0xae60f180070419 0x28b40788d751671 0x26415c81b90442 0x79c06e8009000e) (w 0xae60f183091c6e 0x16ec65a85531b41 0xc2471b81e70572 0x1c50981e31caa)) (q (w 0x8261048d8883cf 0x1cac4e98b010fe9 0xce41a186630cae 0xc5415d82fb0c66) (w 0xa6410f820905c2 0x39540f181e7034e 0x370a0f1ce370132 0xd0464141e7891a))) (q (q (w 0x25ea104c8b91926 0x1d3c0df86630b7a 0x79471b820903f2 0x39540f180991496) (w 0x26646082fb0c66 0x78e12682ed0705 0x1c8c3a281590db9 0x18cc5d941e594ba)) (q (w 0x396c42942099f3e 0x3dec3198f82843f 0x12ec37642b98a42 0x1d640b081650e22) (w 0x87c3ff881f10ee 0x88455c42e18572 0x13fc17dc653061a 0xb84319862f0686))))) (q (q (q (q (w 0xb8646082b9043e 0xe2418780571ba9 0x5541708339179e 0x8a170ce371182) (w 0x2ac44bd4309873e 0xe7e2ed85c2867b 0x8a0c9c1070325 0xef401141af835e)) (q (w 0x78e0c581e2877b 0x104a2bec3671169 0x10940114413830e 0x165668889c6884b) (w 0xff202cc67100b1 0xcdc41045bd8c6e 0x77608d81dc8b7f 0x2b42169c33905a5))) (q (q (w 0x24cc66945d191de 0x179e1b582368baf 0x12722f6c5fb130d 0xda4154449d9536) (w 0x13c60f984f086d3 0x226a213c5fb084d 0x17d4293436b86d6 0x15be2a4856e8a4f)) (q (w 0x302a2fdc6011681 0x88c2e946118bfe 0x168e0b285a28ba7 0x1322237cd1108dd) (w 0xeb402044c982c6 0x4ee477813a8083 0xd8a309cbd51ce9 0x18dc6f243638c62)))) (q (q (q (w 0x1960bf80648c2b 0x14622d3c3410b4d 0x19645ae45199302 0x134633984d08c57) (w 0xdda316c6731815 0x1621bbc36d0046 0xebc28540598c0a 0xb4e16980228a17)) (q (w 0x102318c36713d5 0x38c02340418866 0x169e0db85a6808f 0x134228cc0230a31) (w 0x16c430644d18c02 0x11d632f865708ea 0x16c617682e70015 0xdaa31dce470f91))) (q (q (w 0x195c4f4436b8486 0x3914437463d8cbe 0x5ae0b585c68c7f 0x19864478627112d) (w 0x2212332cecd0ffd 0xce429546738c66 0xc3c365858e8a57 0x11b429585e10672)) (q (w 0x207a295ce551c6e 0x23022c7c8110c66 0x1b2c4a7452b8a56 0x3bec71b8e550d2f) (w 0x1a964fc87408d33 0xdd41ea82850add 0x66411d860b0c1a 0x35c1b48983117e))))))))) (q (q (q (q (q (q (q (q (w 0xf262ac83c887ab 0x41e480a908f1 0x1b0c3488e3304ce 0x6a433f86810d42) (w 0xde40ec82850656 0x35c63b88bf06ea 0x76423a43c98582 0xde4248832b0ab3)) (q (w 0x22fc1b483c906ea 0xb0432f86630cae 0x764198456f81ae 0xdd41bc8285042e) (w 0xa1606b88bf06d2 0x197c33186570ade 0x18e41708e550b5e 0xb0446082fd1c6e))) (q (q (w 0x14ac332809917d2 0x21d43c28ebb0d32 0x195c142456f8c66 0x18e4170865f0cc6) (w 0xb0446082fd1c6e 0x3aec34c852b0cca 0x1e14306c09917d2 0x11c2340c63310ea)) (q (w 0x99c27383ed087e 0x6a423a86930f16 0xc9c19581d90d0e 0x22fc1b4837506f2) (w 0x20742b786810232 0x195c319878510ea 0x39542d7865f0cc6 0xb0446082fd05c2)))) (q (q (q (w 0x35c34c852b0cca 0xfb604c8be91d76 0x11e41e083d50399 0x176413380010152) (w 0x1b0c349868d0916 0x19fc343868308ea 0xc9c195837903b2 0x197c0cb88bf06d2)) (q (w 0x4c442a877901ae 0x16bc32b86630582 0x38dc31c82e11caa 0x2645f488c105fa) (w 0x3aec34c852b0cca 0x198c32b828507da 0x38dc31c82e10cbe 0x199416088c105fa))) (q (q (w 0x2fa475d86990a56 0xfb442a87790132 0x21543bc860c8003 0x15641bc41cd87da) (w 0xda419583c90922 0x7340988197117e 0xfb43bc88550002 0x19941608ebb01ae)) (q (w 0x230417e869917d2 0x197c33186570a56 0xb8472a85af0132 0x25ea000ce370c72) (w 0x1b540cbc663038e 0xcac2a481df0cfa 0xdd41bc860b064e 0x16bc32f86630cae))))) (q (q (q (q (w 0x230417e8be905c2 0x1b2c2e285cd1dfa 0x2fa406a8e550132 0x65c1b440d58132) (w 0x197c5f48efd01aa 0x1b543b140d58132 0x26406a819d0332 0x2641608be881ab)) (q (w 0x67617d8e36832f 0x3560cb80d51d75 0x65e39986330e55 0x410081350339) (w 0x23040cb83431caa 0x35671b80d50132 0x6aa0cec9b5043d 0x39543bd81ab8d96))) (q (q (w 0x2f3c19c830f00ae 0x3543328e371182 0x143c2e6819c839b 0x15c4e987a911be) (w 0x305c0c080f0833b 0x240ce8b2f03b3 0x2fa472a8941039a 0xce41878bcf0132)) (q (w 0x230471b80d50cca 0xce40ec87a8833b 0x7340d586c8839b 0xc3c02b8e551282) (w 0x38dc4608bcf0672 0x2ae44d3893c80af 0xce40ce863300ae 0x26471b88c10cca)))) (q (q (q (w 0x3bea02bc0d50c0a 0x395471b80570d2e 0x3560c4853880af 0x2b320cec07b046d) (w 0x164c32381ab9412 0x1f742c48d94839b 0x1cb20ecca150c9a 0xd343ee82ad0972)) (q (w 0x7343298b39062a 0x1e945b88da503b2 0x101432b86cb10d2 0x2a1a0e6c85307ea) (w 0x28419c87dd079e 0x281c32941d990d2 0x234c4348da503b2 0x195c42981cd10d6))) (q (q (w 0x101433883f5080a 0x148c0c28e30839b 0x19c44e284150de2 0x217c3388f1907de) (w 0x109443687e9111e 0xfd405087af080a 0x173c36584e083b3 0x265c6b341df8672)) (q (w 0x76419c8a0903be 0xbf41b241d987ea 0x94c373807b0472 0x25ec05083f51a96) (w 0x101432e81d90ce2 0x99c4cb87dc84cf 0x99e0ec84050ce2 0xfd419c81df0355)))))) (q (q (q (q (q (w 0x99c0ec84050ce2 0x33fc32c88a88357 0x1cfc72582dd026a 0x99c0e680a1159a) (w 0xfd40ec84050ce2 0x28241a68eac84cf 0x6ac3ee886904ce 0x135c20283f50ce2)) (q (w 0x21420d5c1d9039a 0x19ac38b86591e6a 0x7662bb85ac839b 0x1ec20e6c18f0399) (w 0xad2133c2391b36 0x1644366865306fa 0x1d243aa8a251736 0x28fa142cac10356))) (q (q (w 0xa1422680090172 0x10142828ac108be 0x118c2ce864c850b 0x1d541428cf30a6e) (w 0x6ac20285050e92 0x80c4a38a86850b 0x4744bd82030272 0x1d5c202865717aa)) (q (w 0x4e636580a10e9e 0xce40ef8a091cd1 0x14143aa81390e86 0x1c641428759080a) (w 0x1d0a09cc1ab0312 0x1d644cb83ef0926 0x2f544bd874f0142 0x345c11c813909ae)))) (q (q (q (w 0x2845ea897b00f6 0xa160d585211abe 0x31fc0ef83e10e85 0x135c0c485ad0aee) (w 0xfbc6a589110cae 0x2843a785330eb2 0x4e42028505050a 0x77e0d587550e92)) (q (w 0x192c2c98a0918fd 0x14141428d4b03be 0x217a09cc139080a 0x225c39b888f150a) (w 0xa1621e8f9883bf 0xb7642f866b10c1 0xb8627384e30d45 0x12433c83c51115))) (q (q (w 0x121c07280e3121a 0x131c49784390882 0x139c27184210772 0xfbc28b82071b82) (w 0x1ce437988910232 0x19ac41487911102 0x6440c480a103be 0xb7432b81390356)) (q (w 0xc843f542fb880a 0x6a4365813314d6 0xcc07782c90112 0x1ab406680a5014e) (w 0xe8c17084390d56 0x138c2448421098e 0x145c0fb820709ce 0x1bcc448811907de))))) (q (q (q (q (w 0x1e4444087170e72 0xeec0ef866b1052 0x63c0aa80a105f6 0x4e40d581910312) (w 0x11b420282dd0cae 0x1bcc33586f08067 0x62433581de8113 0x4e405081ab080a)) (q (w 0x29c0e68896814f 0x101404480790066 0x4e40d581910142 0x22142a387e28067) (w 0x1c4478e8a48814f 0x33628d83c107de 0x3343ec8afb1095 0x29ac4bd8257014e))) (q (q (w 0x28415086cb0b96 0x34424e40a78cba 0x29c4268713092a 0x34fc38840a78872) (w 0x29c26383ef1096 0x29e32b80a10232 0x1bd424a8ebf0a39 0x33632c80a10e52)) (q (w 0x1c2424a8caf0a39 0x28406680a71082 0x4e40c781890cb2 0x7a457540a78356) (w 0x33f464185ad04ae 0x1f6c18a834b06fe 0x28942c88b390ca6 0xf0c4bd8a4519e6)))) (q (q (q (w 0x217409a86cb16e2 0x4e40c488571022 0x6ac32e86570066 0x29402f81a8819b) (w 0xc435586a30592 0x139c27184c70842 0xfbc4bb81190092 0x1f7c3e987691b9e)) (q (w 0x1bfc3f287210ece 0x32c072828719fa 0x7a457582b704ae 0xdfc67285ad03ae) (w 0x1224253831506fa 0x4d429b8b390ca6 0x6440c4818f02aa 0x11b432b80330272))) (q (q (w 0x11c32e897b019a 0xc60d580a70142 0x208c28a811903ed 0x284018888d0e6a) (w 0x6ac01981390312 0x7da018c0a7019a 0x208c08c8049944a 0x282202fc88d0e6a)) (q (w 0x28941ce81bd0c8e 0x352c02f81350a6e 0xc42c885930b3e 0xcc09c81890142) (w 0xc605380cd0356 0x154c43d81350c99 0x11142e840a58aaa 0x23bc679805f01df))))))) (q (q (q (q (q (q (w 0x10bc29a85330852 0x6ac09c81890062 0xcc05380a5019a 0x36d46c240318142) (w 0x210202fc7771906 0x29e1b08417195e 0x212c3888db510b5 0x368c6cb8d910406)) (q (w 0x3362d785370912 0x192c2d681e91eb5 0x284053841b019a 0x4e40d58189031e) (w 0xc5412782db0cae 0xcc504833912f6 0x33632e80310b5e 0x6fc36482030bcd))) (q (q (w 0x11c7ad80e50ed2 0x82c02d80cd1a0a 0xce4095897b0102 0x4e40d982db1412) (w 0x190c03983f70cba 0xcc01885af163a 0x16e0d581890322 0xd1c19c837d1aa5)) (q (w 0x2b6c627838480e7 0x2c6402440819aa6 0x213c6c381bd1902 0x624050808105aa) (w 0x24cc0d58643163a 0x2cba024c03300e6 0x1cc499804911ba 0x2c740d58189008e)))) (q (q (q (w 0x366c42d40498066 0x25ec32b8dcf08ba 0x17b422b40738cba 0xac424480cb1b46) (w 0x1cc26b8aed0a6e 0x8d405381bf0836 0x352c11c897b132e 0x16c024805f05aa)) (q (w 0x6240c780a1163a 0xcc09c81ab0322 0xc601885af0cba 0x145c103842105c1) (w 0x19dc447811907de 0x21f439b86f110be 0x2841b68031104a 0x6ac0c881890a42))) (q (q (w 0xc601986390272 0xce04c82731181 0x1012024c3471795 0x1e436b40318062) (w 0x64409c803100fe 0x282018c1ab0142 0x31fa02dc65d0b36 0x2dac04d8a430452)) (q (w 0x6ac681843504a6 0x36cc79e405f8062 0x2844f7807b0112 0x3d4c03a805b00be) (w 0x1ec4bd40738062 0x28403989730112 0x16c02f865d0062 0x15c202dc40500ea))))) (q (q (q (q (w 0x2b1a02fc2290456 0x8ac4b9892d141e 0x1faa039c2490712 0x282040c7e90cd6) (w 0x1cc20d805b082a 0x223a039c0310356 0xb7403983ef0cd6 0x2840188973080a)) (q (w 0xb7403983ef1122 0xc44b980a1080a 0x16c61b826480e7 0x27bc0188a430472) (w 0xc47a983170cba 0x379a04cc40500e6 0x8e46cd40a7823a 0x29c18a8389019b))) (q (q (w 0x29e6408d870406 0x4ce19c89331b91 0x36cc64181ef014e 0x27bc7a9805b0132) (w 0xc5a04cc03100e6 0x16c2028d9b16c6 0x6ac04c840313de 0x361c03980311ea6)) (q (w 0x6ac04c84031902 0x16e03980311ea6 0x1eac63e845309a9 0xcdc0998387062e) (w 0x320c45b8d6700b6 0x3d4c03980990806 0x1492018c0310356 0xc202dc43d09ae)))) (q (q (q (w 0x1fc3af405d80ba 0x222c704875680e7 0x38243a640998e62 0x264308872910a2) (w 0x6147898d5e814f 0xc463281dd04ae 0xc42b087dd010e 0x26fc3c185ac8273)) (q (w 0x41c16f83ab07be 0x30e45d641a98062 0x6ae6e682391732 0x6a4261847b0ea2) (w 0x2cac07d861d08ce 0x6fc66880a117ba 0x9a415a811b09ca 0x1814626810717fa))) (q (q (w 0x1d7a0e6c03105be 0x734010866d0356 0x119c261847b04e2 0x2cac07d861d0352) (w 0x6fc13482b517ba 0x13945fe811b19a2 0xb7c3028c4d0142 0x224207dc031020e)) (q (w 0x41c3f580730b2a 0x46e01880a101f6 0x1f740d4c07f0b29 0x19b401041ab8ea2) (w 0x2840d588688043 0x3ec0df811b0042 0xe1403982668237 0x1fac16f80a11eb6)))))) (q (q (q (q (q (w 0xc408380211122 0x924127826a80e7 0x6ae01882df0c0a 0x6ac5cc831518ad) (w 0x1fac4488073039b 0x95c07d81070042 0x86018811b18ca 0x1f7463282570399)) (q (w 0x8408d803101f6 0x3d6c066838480e7 0x3ec3ee82df00e6 0x21bc09c86e700f6) (w 0x8408d8031020e 0x15ac01088690142 0x64454c402181f6 0x88c14f805c80e7))) (q (q (w 0xb7c5e88c070716 0xb7c3c140cd8062 0x2dd43a140fb8062 0x3c2c25480a71d86) (w 0x28403382af1326 0x62401881af020e 0x25ec127824900ba 0x95c01080cd17aa)) (q (w 0x318c74680fb0356 0xb7c039823912f6 0x1760108bd50062 0x2863ab85ff0e99) (w 0x29e3ec8df50601 0x29c2ff80990fc5 0x41c48181010142 0x840668189035e)))) (q (q (q (w 0x1745cc8257062a 0x2ff413440998062 0x41c16f8605189a 0x4ec56b40a78062) (w 0x16b42b980990952 0x62405383550456 0x1745cc81070526 0x2660188021019a)) (q (w 0x26429a85a10c41 0x84066803105be 0x35dc01783548133 0x41c67d84f50f1e) (w 0x2e6401080cd0312 0xad4159802b00ba 0x2cac01882df0132 0x26415a82b30056))) (q (q (w 0x2b6a010c03105be 0xb7c04c80210362 0x2f544bd40218062 0x17fc00187e28057) (w 0x39407181ac8007 0x3cb46b0870a8063 0x266576808280bb 0x4bc095804f02a1)) (q (w 0x4340c58044814f 0x2ddc33240cd821e 0x3ee2fb8c0a81c7 0x43e0aa8cc914d1) (w 0x5540878cc908b1 0x1f7430088ae821f 0x46e42988670f82 0x4ba095cfb10dd5))))) (q (q (q (q (w 0xfbc2de413980a6 0x71c06783688317 0x6b668088608357 0x222a0e6c4230ea1) (w 0x53c73541dd88b6 0x19a440141df82aa 0x8a6352875c840f 0x302a11ac6af0f65)) (q (w 0x119c2f742658ec2 0x1ecc30087e284cf 0x38541158a5a84d3 0x4540bf8e9284d7) (w 0xa1e06d8ea884e3 0x99214fc8a71ee5 0x9964c089df0046 0x2ea157c2571571))) (q (q (w 0x178c60640bb81b6 0x29e053814c8563 0x24646798b9b1449 0xb34071863c856f) (w 0x2fa41628e370cbe 0x230472a805704e6 0x163c2e082b681c7 0xade72a80571c6e)) (q (w 0x274c244815501c5 0x18242548efb0956 0x29da071c58f1c6e 0x199418a834316aa) (w 0x333c2048b390ca6 0x182451280e30a76 0x128471b858f0cc6 0x2fa425589d3058a)))) (q (q (q (w 0x230472a805704e6 0x21da071c4a91df6 0x3952164c8570c66 0xf5c2e842cd826a) (w 0xb6e29b82d588fe 0xb3416d8445056d 0x38e1648e5501c6 0xade0e386731365)) (q (w 0x82405e8e351df5 0x19445a78665062a 0x195c22285c1142a 0x9cc5f48e370cc6) (w 0x87c4608e5500ae 0x8242d940bd81c6 0xc5419c83430cca 0x15c1398be91c6e))) (q (q (w 0x337a104c8c11caa 0xaec16086650b3e 0x15c1398be91c6e 0xa9c166c8c11caa) (w 0x258c77d82090ca6 0x95c32f866307b6 0x38c10f827317d2 0x2f423f84830196)) (q (w 0x395446080571c6e 0xedc36583c2817b 0x395471b858f017a 0x82477d40bd8592) (w 0x395471b8a5b0413 0x82216dc0e3043e 0x20c16d864714c6 0x15c1378e370682)))))))) (q (q (q (q (q (w 0x87c16488c11caa 0x38dc05e8e5701c6 0x2fa205ece55026a 0x395402b8273056e) (w 0x198c4bd82099182 0x3bec16682a4856f 0x197c33181071672 0xadc1398be904ae)) (q (w 0x230402b8e37026a 0x12b42d242cd9caa 0xb3433286d51df6 0x95c36583c3026a) (w 0x15c1398be91c6e 0xadc05e88c11caa 0xade60b8f10817b 0x4b609680210401))) (q (q (w 0xb3642b86370fc1 0x1cb43fb81710dcd 0x107c196417382e6 0x22e216dcf9506b6) (w 0x22c216fc51f041a 0x18443a642e1995a 0x388421888e685f7 0xc9e0fc8a868603)) (q (w 0xbea195c0c11091 0x295451142fb97aa 0x34b203ec4ff00fa 0x1412196cb25086a) (w 0x351c3a243618036 0x84741874486cb 0xe1c1998d1686ff 0xb1437b818f0716)))) (q (q (q (w 0x1d743a082bb0452 0x25ec6318d628747 0x14c409d43c98472 0x1d746c08388879f) (w 0xf5412983c887ab 0x1d5c26b8bd5079e 0x1bdc56282010ebe 0x1d744888505139e)) (q (w 0x1d543a487410eb6 0xf241b287188793 0x1d7c66c8bfb09ae 0x1d543a48911139e) (w 0x345c1c443c98eb6 0x31fa1e7c18f1596 0xf3c1998d171aa2 0xf241b2818f15c6))) (q (q (w 0x336426b8d490e86 0x2fec38c875f0e9e 0x1d2448889cf0eba 0x1d741bf875b0eaa) (w 0x1c64488875f09ae 0x1d6c3aa874917f6 0xdfe1728dee86cb 0x1d5c3688cd90201)) (q (w 0xf3e254813a8793 0x301c5718d1b197d 0x1d3421e85250e86 0x135c1e481af079e) (w 0x1d245fd87190e9e 0x3641b2875b0eaa 0x1d5c66c8bd50da2 0x4d417d875681b3))))) (q (q (q (q (w 0x1d543a4891106c2 0x36666c80d90b5e 0x64a17dcb9d1815 0x207c1b8881b1b32) (w 0xbaa0c9c5691046 0x2c3a1b0ca9b048e 0x88c1138cb50326 0x1bba0c9c1b91846)) (q (w 0x8e43d6836108e6 0x88c1138cb51caa 0xd961508ba886c3 0x4dc389816d0145) (w 0x8c40083650f96 0x28e0db86210576 0x1f9c05180210801 0x1cd410e823906c2))) (q (q (w 0x13fc1118227196a 0xde2051cc230326 0x33dc38443619302 0x3ce0798d110f7e) (w 0x3cc39589c30e3d 0xaec178861b0b9a 0x64c61184ff09ae 0x88c1138cb51536)) (q (w 0x28c0c986210042 0x8e41b9862081e7 0x286418c8d110326 0x1c7a1b2cc230046) (w 0x13fc1b2872b146a 0x193c2e68c231caa 0x88c1138cb51536 0x10f47cc871886cb)))) (q (q (q (w 0x308c27f84d70e56 0x1fd40b68f8e86e7 0xaec1b9805b0e12 0x8c1b281370c42) (w 0x308c051819301e6 0x1fd4011836080b7 0x8e438487f502da 0x188415d8021026e)) (q (w 0xc443a140f38326 0x10f42ea81150232 0x395426b821d01e6 0x88c1138cb51846) (w 0xc3421e8b4281e7 0x87407987210e56 0x193c2e68e5509fe 0x89c65a8a9b1846))) (q (w 0x100439040f38446 0x32d410e8400822b 0x1d0a1b0c223044e 0xd8472a84d715fa) (w 0x89c65a8115087a 0x88c10e8c2309fe 0x11581e6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11946385495),(1,9298122885732439351328),(2,16617195862012035674647215093927985158),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,136904298209394),(14,4353827965996720799751),(16,1581239),(17,1572993),(19,16241320050),(20,118761685377159),(21,46),(22,1094484123408851079),(23,133603213631635),(24,7932973750639742083210),(25,16308953211),(26,58033051563499017048899616),(29,65289410570967669760229511),(32,65289521436104438704316561),(33,4612167953620597694493),(35,14429905043),(36,1139544311153041589),(37,360630428254605757145961990680317421237181017301181628031546404487174),(38,918828892453724301),(40,1089941486756053054),(42,535981688145772576),(43,1458299),(44,100614307520609),(45,626472923812681137772282175547),(46,1008892088638775327),(47,62871116281949232206905489),(48,1121502421430042769),(50,5132014197182096328222133653192844),(51,1121499123834839191),(57,123708011643025),(62,5132056289260196125301374752891025),(64,1135043458022514746),(65,1026919683100868776),(68,1135043455203942416),(73,66498631664601462463430801),(76,9335079442970366541992),(80,14362271774),(81,626472923812681137772282396759),(82,139103590604914),(83,66497856892333821558685842),(85,8117414157133615882380),(93,64987511238522682488291475),(94,1761403),(95,16644874359),(100,995394484165582994),(102,4381495708741934918596408827347078),(106,1013430876934512797),(108,123709890822174),(113,15101255803),(116,1121529362283692178),(119,1094493471136981192),(120,8412584595705812050080),(121,42041886243827580171504338054190653498),(124,12886392878),(125,576527830633398327),(128,8590934134),(131,16980582593),(135,9187487451792253583393),(138,42041886243827579950125362883718733882),(141,1008908583327236192),(149,100065222778896),(150,14362820694),(153,9334921798841533825192),(154,16309264599),(155,1121523865665069209),(156,102264984453263),(157,121510532145352),(158,557138306314228841378277933192),(159,1022419930287661190),(160,136355683680375),(181,9150679556779517911218),(185,1008911880117420065),(197,3948013104425213583391),(198,564568668108990981562980049041),(201,76473745618636425389285549),(203,10469990428),(206,2914864812664348262417),(207,133603213631566),(208,873790146729820294),(209,873792345753075846),(210,138553498247198),(211,8965964399369407094918),(212,3947959048583153762335),(213,35667111960142563678347289),(214,138546787246155),(215,136904298471553),(222,107214464712872),(225,67707963330605608711839777),(228,2089335797133173826439968242941962),(230,138553498542110),(231,4464503914743111925791),(233,11275657350),(234,1094477526070411414),(236,1062963874759049385),(238,138550679928951),(239,67707963330606158870315041),(241,869298093518168209),(242,105563586428961),(243,4464643554371925893176),(247,810742502202245148),(250,12483272827),(251,68010046828697926813040654),(253,160629893875422822442727869808710179446806),(255,1139534414541709485),(256,14362787926),(258,2170465435547780508135207559380998),(259,1117015865776078881),(260,8254775335),(261,12483657899),(262,11544125578),(263,125909115338785),(266,549499081882705946),(268,1116998272919207993),(269,806203161198420015),(271,15033393248),(276,1116998272918429726),(278,125906967076897),(282,9150449853955188408377),(288,136348099911758),(298,1116963084386091070),(305,702604427185627167),(306,136352328269888),(307,1135043461982658740),(308,102266796171322),(309,1139547611231649965),(312,66497856833785376866967579),(314,3948013103325701857297),(316,76473265967241366862971018),(317,1089973376620331187),(318,1089971177462849682),(319,7121285486749087408281),(320,8929093428119875035250),(322,4243165518152532975647),(323,64986551913254707258335368),(324,310374242490502703344517289643383903584392),(325,70376932425787),(326,62871263855890825760309384),(327,1427417854162581457445396562946634865632149570),(334,74055635544825806093287538),(335,4624921765511848427887129443590280),(342,1117015865373499435),(343,103366643777587),(344,1139544311152943261),(347,8265010639266032779297),(348,105561371451425),(356,1876091),(358,15369453691),(360,4501275802401184669725),(361,9150436343705391923329),(362,118761685926097),(365,8275540068722560238990303989088288),(366,138555109154906),(367,1094478076094898348),(368,1094477526137757846),(373,12885901430),(378,1121522214183026840),(381,1117025757085777982),(383,549472143847866410),(384,75264044999724857205956753),(385,481918149437243418),(386,549471593488007194),(388,133049564938337),(395,9298276004824792498305),(402,105561102934080),(403,770174366729855055),(404,123617277192009961460531234),(405,56826413324833400894414988),(406,68917073721247615507734673),(408,2515266397298923014271456770277404),(414,1490990),(428,7121285486749087408273),(429,576514084523606048),(430,614076596982460083579682824349),(431,123158187950113),(433,37783175050993310567456799),(436,4353683833213707083798),(437,292759817121161233),(439,355825057190502431),(440,14497112150),(443,292768064666468384),(445,37782879903088132489699359),(447,1121530462734835865),(459,1013428127618302105),(460,1135009369000632363),(462,16376553667),(463,1139547611231699154),(464,37178269378793632556113945),(465,9150598473292647440414),(477,1135040162104877170),(478,15033442382),(479,139104932429854),(481,1139544311555875029),(486,13423403142),(487,1121520017106198728),(488,108807751515375703471489062),(489,14362001441),(492,5302214686),(499,4624936620792319960538468557439124),(501,70125667467947568205463687),(504,106115221364881),(508,136355079848104),(510,4501415426636164587551),(511,8412728728487013326993),(512,9335142475223409205418),(519,9335079445721628819616),(520,73446855664506345747865631),(521,8301958157414907936913),(522,43985767317518),(524,43435675926542),(531,576523980329639998),(539,837769589873303595),(541,995362593965752394),(545,1121502422302162998),(549,1089989871308267720),(551,133055135768722),(552,66496823744058005491163275),(554,481935743771099215),(567,316941969902793790093026131999),(571,16308986037),(572,531472590289027094),(574,1026926829993599147),(588,1013428676904624273),(589,1026944423119003801),(591,7674696810111240904840),(601,9150548930944343949374),(603,9187505488733100589209),(605,9335079445720152088721),(612,316948316947814207633490173977),(614,549489738181656650),(615,68727597850686),(616,73446708122085550532780070),(617,65287897906425678936473735),(618,576527280475168830),(621,139099764621342),(623,864776896872423488),(626,1121499123901980838),(629,1026937277300359313),(630,3948040130970779901969),(632,1135028616092393641),(633,7563957791726800871560),(642,138555109154846),(644,138553499295900),(645,118210990121095),(646,75264044999736955525202114),(647,139103321989277),(648,3800466176182080364561),(649,35667112144807742734065689),(651,481935743771074586),(652,864756006822567967),(654,4353827965996116467737),(655,1094478076094898315),(659,549505681502953534),(660,121510397894811),(662,436899747295928349),(674,76473745663674068514472104),(677,2312459644815663563120083932143647),(678,73449401725068868234485894),(690,563017031751745598),(694,12214788186),(700,436884901674221593),(701,74960115993963020622987318),(702,463901001410535466),(707,64682254103210836734967856),(709,576529479699750974),(710,32947139672586426409041964),(711,1597563),(714,481917598876090382),(715,1089987120515678387),(716,7785057480492215623759),(721,4538191809096831983633),(722,9335174031209676832968),(723,76473708765659781815255213),(725,1139544310817661106),(728,8412584594056007590023),(732,107212048482320),(733,1121499123834757255),(734,409872651033993247),(735,7121285480150742540412),(743,1139547061408465069),(744,118761685926088),(745,76473745411448850015985837),(746,549489738181656602),(747,9335115465721481019580),(750,1139547611231690973),(751,38991658108215576318369817),(754,1139540460647653546),(755,211692274780987406),(756,4464404833902378016800),(757,1117027414004367540),(765,463901001544753174),(771,1012672734756945604285812719641),(772,76472970819354333613318338),(776,576527829425643582),(777,8590901278),(778,414381199000723515),(785,101166680899713),(786,1135040157205880856),(789,75262753434885378041192464),(790,549505682912059454),(791,105563585986593),(792,463901001343385614),(797,138550679920694),(799,138553498493024),(813,963870382660976690),(816,138555109105784),(818,12885909568),(819,139102986281117),(823,7896026202246511738904),(826,864776897475911711),(828,14351864145614343323654),(829,465521978325794411181817249814),(831,15089887040847405711394),(833,14499591230488700059682),(834,14647165183078376472610),(835,14794739135668052885538),(836,14757976291497346859072),(837,1139547611231617208),(842,16711983320),(845,80273610948638),(846,68917073721255861844885649),(847,14647165200672710262850),(851,80273610948710),(856,9150449837458353037343),(859,8929070911222122463402),(861,74961665777177539824582718),(862,37480722140563735033741346),(863,702641815480746012),(864,70376663900219),(866,1116972981198831736),(869,227),(872,16241320039),(874,544971292731129894),(892,684627416971264024),(899,15906611389),(909,9334921798841869369497),(926,414381198463688735),(946,819735405792378934),(948,837749804301860922),(950,864771402066083904),(951,8264573738418621046834),(952,9150269686871960772624),(953,4464643538427195088921),(954,133049497862206),(955,963869287847886934),(958,1008886590141939808),(959,64080595611984007657504902),(963,563003285842886688),(966,1139516820207960209),(969,1135006073687965820),(971,136903694753961),(972,623997044361322215168565248160),(974,9298276039460415529129),(975,1089994813539852402),(976,1089977224776786034),(977,797216303042912298),(980,10470252679),(981,76171477315281164759933111),(990,65289410557456870878118033),(1035,133605831188693),(1046,4353724365611158724633),(1058,581012186189774870),(1084,1139532214645243937),(1100,1026942225639678146),(1101,2287612463763440263185),(1102,4722659247634904252433),(1103,4353895526037841174575),(1104,136904567431383),(1105,133605831123122),(1107,8412692696941886718105),(1110,102261426741275),(1111,70376663769147),(1112,1094477526070378630),(1113,125904550895649),(1115,124806650757288),(1116,1094478076094898346),(1118,1491007),(1119,391843957598208031),(1120,1523835),(1121,8301958174457740894356),(1122,16643973226),(1123,16644751479),(1124,136353804632183),(1125,16644489335),(1127,123158188458017),(1128,123158188392481),(1129,123153020641376),(1130,8965991420966902775942),(1133,118211527385238),(1137,67706967134359789363265632),(1138,1121523864993988761),(1140,1368201),(1141,1089941486755831870),(1143,14497276099),(1144,963850593868234838),(1145,562985691509030944),(1148,106115221495968),(1149,123709555286176),(1152,1026919682631073959),(1153,16912957563),(1158,1134987379708313724),(1159,8265010643114793304097),(1160,9335079445721964413122),(1161,1139531664957218976),(1162,123708548317337),(1165,1008906376451637281),(1166,517972787999858758),(1167,117659958960158),(1169,1135024766056366199),(1171,1117015867252465760),(1172,1121496924475826326),(1174,106114483224733),(1177,16980418748),(1178,136353804115998),(1179,1013429225385042039),(1180,136347428249630),(1181,136351656632350),(1184,16309330098),(1185,1139516821147631770),(1186,123314123386405014953541657),(1188,14430003350),(1189,1116998272918937664),(1190,1117015865104982112),(1191,1139547611231699122),(1194,102259950567438),(1197,9335174021313803600056),(1200,1139534415615631438),(1201,1139547611231748312),(1203,138555109933185),(1204,136354475286558),(1206,1117015865105063990),(1207,864758204167880730),(1209,139101174341792),(1210,3800470679781707800623),(1211,481935193277063182),(1212,123157785567328),(1213,507950),(1215,1116971880478531599),(1216,1572927),(1217,4722659247634971361311),(1221,136354475286630),(1222,16309330130),(1223,216198623187427342),(1224,118211795427475),(1226,102265051201563),(1228,16711983288),(1230,138553498763357),(1231,752144571701780511),(1232,4464503913093844484121),(1234,138553498542158),(1235,1116994424628682904),(1237,2287643988960831848462),(1238,6494024117452704669832),(1239,1116998273120780461),(1241,100061598310439),(1245,65289669010057027776749704),(1246,136354475204704),(1252,117659959230487),(1253,74960522106096258303393944),(1254,9335174031210079281335),(1257,10201554968),(1259,4543636121564276837891334390202390),(1260,6604465837232668205078),(1262,1116998270905163831),(1263,136352327721024),(1265,123708011552925),(1266,136351925076011),(1267,35667111987164711735386134),(1269,3800308532600788828174),(1270,869291496716894365),(1272,35667111987164711735410735),(1278,4353683833214512390169),(1279,36574359754197344811474969),(1280,68916704763853643288092819),(1281,4243237584542865252399),(1285,869296444452053111),(1287,1135030814645682332),(1288,581012736281559062),(1291,1139514620849135674),(1295,123157517099104),(1296,118211594494102),(1298,8412728726839155589314),(1299,9187505493132019597506),(1300,3948017612972643278877),(1301,58032940865028971502764074),(1303,869295894763380881),(1304,1135044011537137865),(1305,4243233079294842822703),(1309,1013416029835354127),(1310,623996742166607659126263726214),(1313,106115020226720),(1314,1026944424327389378),(1315,9298280542513307254996),(1317,1094477526070509718),(1318,123709555318944),(1319,1094477526070542490),(1323,139104060383445),(1324,648552434423423018),(1325,1139547611231781084),(1329,136905573990569),(1330,819734300642762767),(1331,819734300173066256),(1333,1094498968359362743),(1334,1013430876196315281),(1336,4353697344013394558998),(1337,1121520016703504534),(1341,819754099772031030),(1342,869298094524833945),(1344,8412728726838417309849),(1345,3948017612972643049501),(1346,4612167953620597465117),(1347,481939042305957930),(1349,1099011914909532372),(1350,1139536614840238273),(1352,563003285842771994),(1355,1099011914909311159),(1357,16241320023),(1358,604188189162971132675796426774),(1359,4543735173391551892811294102880392),(1362,106114483200145),(1364,4353895520541424082966),(1365,4353683833214512390166),(1366,869297544769020057),(1367,55616491349509745386070151),(1371,9335174025709970989229),(1372,103366643826860),(1373,5755933623141227905055),(1374,76473745596118426715701408),(1379,74962108616168486349439136),(1380,106115489931424),(1381,1013416031648391321),(1382,1008905284121591904),(1383,1139544861982597307),(1386,864791188308623407),(1387,1121520017039089872),(1390,463918595744325646),(1393,106115422855328),(1394,4612235510914348630090),(1400,36876185511338519071940639),(1407,9298276039463033012434),(1416,75264044999739702894657693),(1417,1139544312227045589),(1418,1094478076094898330),(1420,85768014356507),(1422,139104462839981),(1425,576525630670856254),(1426,123708816728209),(1429,136904835391622),(1436,1139540462862344379),(1438,9335169527061367455956),(1445,118211594018951),(1448,901257829801652386657408204843),(1453,9335079443521531822237),(1458,1089989871509602502),(1461,106115489857681),(1462,1139516819335520401),(1463,972895730301067417),(1465,8412584596254762442891),(1466,4722915986900672438303),(1468,7969961829224621981831),(1469,1139516821147566234),(1470,76473524199153047258488986),(1471,58032387359115173029216285),(1472,1089975025887764626),(1474,8412728728488221622432),(1475,8412728728488422949024),(1476,133055337078985),(1478,1094477526137757862),(1480,5839052830),(1485,139104597278925),(1486,16644980855),(1487,9187505488733838868674),(1488,1121502421899804825),(1493,133603750527158),(1495,136903694672041),(1496,65288746528717261354746001),(1498,4243215057748501389391),(1499,53199119357155448965939336),(1500,139104597016749),(1502,1094477526137757864),(1504,1062977069368320145),(1506,64383048328715367900954771),(1508,563016481593065532),(1510,123160135016604),(1511,1139516821147631786),(1513,105563586494497),(1514,63),(1515,851282596369686674),(1517,517963990832963606),(1521,626472622208469602207069176002),(1523,1139547609419407541),(1524,12214820918),(1525,1139544312226742453),(1527,616555801939071663091001532552),(1531,37783433282878050847334432),(1532,117269494144196338226946082),(1533,8412728729037172129949),(1536,1139540463198052540),(1537,133605831155925),(1538,1139540462862295197),(1539,136902151053472),(1540,119311374639250),(1541,70376932425790),(1543,1094478076094881962),(1544,869291496448458905),(1545,869287647553724561),(1546,869297544567718041),(1547,106115020071065),(1548,136351925067834),(1551,139104060121269),(1552,7121294492848293650486),(1553,139102986313901),(1554,1121529913046163637),(1555,7121294495598012334134),(1556,103366643761299),(1557,544755278406032920444406988938),(1558,76472970648196653763477643),(1560,869296444452053046),(1561,102258474082319),(1564,16309174450),(1567,873796744135131270),(1568,73450582442805770187129014),(1569,34760565381070958293868591),(1570,118211594076294),(1571,864774697849143329),(1572,103366643605651),(1574,15369437304),(1576,106115422945453),(1581,1008906378531954727),(1582,65288746582760457151651976),(1583,38688024583653881232490513),(1585,9664061455),(1588,106114214731921),(1589,9298023790048297885727),(1593,117659958960218),(1594,554660008826812758685718421535),(1597,105557411618831),(1599,98967590600734),(1600,837768498281513018),(1601,98967590600794),(1602,819708464736944157),(1604,864790096045736000),(1605,9298276039463032791218),(1607,6604465833934066016281),(1608,963875878675734592),(1609,102816753819818),(1611,121510397894802),(1615,5755947168027185471570),(1616,1094492917018550406),(1617,4722659249834464370713),(1618,1121502422503882858),(1620,846779545893945483),(1622,1094477526137757831),(1626,1139547611231781052),(1628,435806883542358030672054009992),(1630,869297544769216672),(1632,7121289991998317871264),(1633,869297544567799968),(1638,1008911882129981473),(1639,8412728724089973784721),(1640,68915671629080378624761991),(1642,54408192786748712834834463),(1643,16912441374),(1645,98967925956638),(1647,1139516821147680944),(1648,1121526063547621552),(1650,9150648024434629542056),(1654,436899747295928345),(1657,8412728728488490205378),(1658,9150404799260976144438),(1663,1117015867252736089),(1667,8412728714190879137937),(1671,941344690761965702),(1672,516155),(1673,869298643206905886),(1674,4722803382067185049629),(1675,106114953125918),(1676,123709084262415),(1677,1121502422503882782),(1681,1121502422637977753),(1682,896308694488260742),(1683,869294795721678902),(1685,7121262966551994310710),(1686,68917073721255315042222240),(1689,65288783476248604570755208),(1690,100059182391311),(1692,4722929486155488034848),(1693,292760367212609550),(1694,4722897966455654572094),(1697,1135030261869674529),(1698,9298276039463032750258),(1704,1013416030842986649),(1707,1089989317391171718),(1710,7084252339176946802713),(1711,869283245211238416),(1713,463901001410535438),(1714,7121271967153038532638),(1715,1116991675178483832),(1716,4501492001574866247722),(1718,8265136729060617158800),(1720,4722659249833927499793),(1725,16241320014),(1726,968374535332282392),(1727,4722659247634904244241),(1730,810742502202212376),(1731,98967590600810),(1734,98967590600782),(1735,100060793004071),(1737,6973418741901662961693),(1739,85765866643483),(1747,5608057922228349820951),(1749,123155504037921),(1750,265738769448386574),(1751,477896845173195353846318374943),(1752,98967590600806),(1757,1116992771199459367),(1760,355825057190371342),(1766,355810761995763743),(1767,837755298772369439),(1770,11879669898),(1772,102265051119674),(1776,869298093786661009),(1785,562985691509096480),(1788,68917073725751215135105169),(1790,66497856833787026402869393),(1792,1094498968627724434),(1795,1121529912375124149),(1799,1013430876934242449),(1800,9187505493132220842144),(1801,3800421136337515962385),(1802,1139547611231649980),(1803,9335043399330544656560),(1804,3984978655114472939567),(1805,4501523500931586908202),(1806,1121502422235349149),(1812,9150449851751937613857),(1819,2064507),(1821,806210858115325990),(1824,837755300987248698),(1828,12214788183),(1829,139101174431917),(1830,105563317329944),(1832,9335174031210079502548),(1834,1982587),(1838,73146948904729977818603692),(1840,1007694),(1842,139102986395821),(1843,9150404794861318774800),(1845,123158188490785),(1846,7986897002),(1848,9335083948771232022684),(1849,864771402066083903),(1851,1134992876326101017),(1852,3948040130970779901981),(1853,8412557569709464420508),(1854,1121514517064655001),(1855,136903627448473),(1860,9297996781647895527547),(1866,12483518599),(1868,6863008500583537827867),(1870,837749804301860987),(1871,55617266144289887205113992),(1872,1094492919233421465),(1874,8264983604474263158880),(1877,4464404830053416165406),(1879,30239724199966),(1880,1121529912375025817),(1881,8154420235271450837128),(1883,65289853400915678606860424),(1884,14362787959),(1885,1007646),(1888,67706967192906584519057504),(1889,16242098295),(1890,16643973198),(1891,16643973150),(1893,9003105606937009922230),(1897,864793391291703329),(1899,123158187851809),(1901,12214788211),(1902,837768498281513083),(1904,68917073689727917956006041),(1905,450657326354883521571874848799),(1906,106111194562666),(1909,614085964091062825059390668838),(1910,68917073743778260310032537),(1914,12483256350),(1915,7969961814929763008662),(1917,16644006008),(1919,869298093987930257),(1921,941308952808382478),(1924,102266796204086),(1926,1116994974384054330),(1928,123155772473377),(1930,869297544030847121),(1931,1139516821147566131),(1936,83569393803297),(1937,102264782938136),(1938,100065759649816),(1939,68915413320603656676008073),(1942,85772108308513),(1945,8265105217604838694970),(1950,810742502202146832),(1954,1121502421430018193),(1955,106115489833105),(1957,56825306493165181198278796),(1958,105559962165281),(1959,7084207325725359611937),(1960,4543737650481146651058823999266847),(1962,14362271834),(1969,105565331054656),(1970,869298643206905946),(1972,4501487489728901693519),(1974,968389380955103382),(1977,65289927079803932852248712),(1980,1008911876761067551),(1983,576514084792041504),(1985,123158188081185),(1993,7084369463007519711265),(1994,576514084792107040),(1995,878307482668359705),(1996,414381199000559647),(1997,576529479699750971),(2004,12214788174),(2005,12214788202),(2006,1121514516997619865),(2007,70428083376767420421308561),(2009,9298028294199628144764)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576334 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cc08a84010fb5 0x32d410e80a300b6 0x161a02dc223044e 0x80401087f30046) (w 0x8431082bb1302 0x64c11c805b0402 0x1c8c5bf87f080b7 0x1ffa051c02306f2)) (q (w 0x1fd2079c02306f2 0x3ca08ac02306f2 0x45427f84d70146 0x14f40aa83811302) (w 0x188448883d70576 0x16c236837116ca 0x6e411c8cb50326 0x308c27b8223044e))) (q (q (w 0x8c72a82fa80b7 0x308c09a805b0492 0x44414d810a8147 0x46458c872081e7) (w 0x1fbc3fd8910822b 0x1cbc39289108327 0x4543ed421d89fe 0x13404e41159b2e)) (q (w 0x89e2ed8a62809b 0x1dd214dc25700ad 0x56c3f742fb9536 0x10d40c643618e4a) (w 0xd9620d853e831b 0xdce010834d1395 0xf263da81650db1 0x15121eace990f7d)))) (q (q (q (w 0x199460543db844e 0x8417543df8046 0x340e984e487c3 0x6e40d88a270c2e) (w 0x24445228ce087db 0x39cc21343f589ee 0x20444778823101a 0xfd40068013002e)) (q (w 0x164c5dc83ed00b6 0x8c0dc8e650b9e 0x16e1a081ff0042 0x2c54017822104f1) (w 0xd0402d88b90a3e 0x9e60c7891480b7 0xb3c38f80210e45 0x72c2b342cf858a))) (q (q (w 0x32820e5c659078e 0xb3c37a43c78012 0xfb62d78a30859f 0xc3c188826f01e1) (w 0xfde1748cbc87eb 0x76e0f081db0ac5 0x89c34a82990a89 0x120a113ce150d16)) (q (w 0x187a200c445094a 0x33b46ae44039d96 0x1c2c0ba8700880b 0x5ec26f44098dea) (w 0x5b43964405880a 0x101620484050fee 0x10263f285430fc5 0x25d220bc76f0f81))))) (q (q (q (q (w 0xf0420c86310afe 0x108e64884188843 0x108a113c26b044d 0x108e3fa87ff07de) (w 0x1d02212c333181d 0xcbc39843c98792 0xcc72a44299116 0x10c646382ea8067)) (q (w 0x3a7a001c0030259 0x6e476e443f85ae 0x2cc0ea4441836a 0x9cc5358e01016e) (w 0x1c24314871683ab 0x19c43368ee4889b 0x10342d644538046 0x22cc3fd4457880e))) (q (q (w 0x1db40ad86be88b3 0x117631482ea88b7 0x2e1a02ac48900a9 0x10f450844638c12) (w 0x11c454e873488e3 0x119c16786f501a6 0x1cbc5c2845f096a 0x1c7c32e86590e4a)) (q (w 0x1cdc24487290042 0x1c7222fc023020e 0x8438f8731038e 0x1cdc16282a908cf) (w 0x1c7c32e8659020e 0x117a238c0230042 0x8c0c78279043a 0x1bd4069847084f3)))) (q (q (q (w 0x8c010871f04f2 0xda213cc46d0e56 0xb3c38c80cf08ce 0x9e439484ab0dea) (w 0x1cdc010871f0cb2 0x5aa13cc023020e 0x12a429e416b97ae 0x180c09a8200859f)) (q (w 0x117e2fe80270542 0x15b4233c4dd1ed1 0x1b2c7d58c410872 0x9c32f82271116) (w 0x219c41b82fd0bfa 0x117c301820115ae 0x11c630082a11196 0x222c2b684dd00a9))) (q (q (w 0x17f401384a30b4a 0x2b5c4338471095a 0x232c22f86030402 0x1cc202ac6010542) (w 0x5e47c9816f0c56 0x3c9402a815502df 0x2b5c43384710962 0x232c22f86030402)) (q (w 0x3c9202ac6010542 0xa84465860102de 0x9245d0416f82aa 0x291421780ee82f3) (w 0x128c07744718952 0x5e46d840ef875a 0x5bc3fe8e070f2e 0x9c300815502fa)))))) (q (q (q (q (q (w 0x3dfc15088cb0bfa 0x1964113888b09ba 0x11c4433841b08be 0x232c07784eb0256) (w 0x180c10085fd004e 0xa8440d887300aa 0x5bc1ad40ef8c02 0x196407784890962)) (q (w 0x15423888670836 0x232c30088731036 0x180c10085fd004e 0x156150856d0542) (w 0xe7c2e2844917ad 0x52077ce150bb6 0x22e20b7c3450692 0x61c19641798686))) (q (q (w 0xd6e1628c8e865b 0x71c1d6c0770bcd 0x1465ea805088bf 0x20ec0138e5516e9) (w 0x1dd2239c75b0612 0x27f416288930036 0x11cc435818f0e26 0x843e58bd5004e)) (q (w 0x11ce3d6875b04ae 0xaec14089fd0e25 0x9c3d08ae30716 0xe2a140c0210f96) (w 0x11cc140447583da 0xa06136875b04ae 0x9c15581c7110d 0x843e587ad17aa)))) (q (q (q (w 0x1d6c12b87cb019e 0xc2402844738042 0x1c4c565886b1caa 0xa0413e8b8108e6) (w 0xcdc7a340518042 0x2f5401387748503 0xce458e8ab888e7 0x11cc184886b0776)) (q (w 0x70435e405180a2 0xc741908e19046e 0x1fc28b8abb09ce 0x1d6c08ec11d0406) (w 0x1f2c5ea87890e6a 0xc7642e8e550042 0x278c27f829d0ca1 0xc7214ec34d0312))) (q (q (w 0xeec14e883b0f3e 0x22343f3830910d6 0x9c60580510f5a 0xda2013cbd51caa) (w 0x8c2394051838e 0x2adc2d64027804e 0x514089429d8b26 0xdb40118ca28613)) (q (w 0xc860c78ee0863b 0x1c3c2f985650e2d 0x1bfc7918d110e2a 0x71c2ca43bb8952) (w 0x8453686fd18c6 0x244437d86c10046 0x289425386ff0776 0x1c5438785f30e22))))) (q (q (q (q (w 0xeee38687030952 0x2f40118e4d1815 0x129c48885911672 0x1c5438785f3144a) (w 0xeec38687030952 0x1c3c2f981008777 0x1c5c33587110c4e 0xeee25487150776)) (q (w 0x1c542f9866b0201 0x1c5c38787110c4e 0x33cc22282d488e7 0x189408042d58a6e) (w 0x14e416a81af0da2 0x11cc1dd87030e1a 0x4d451844458e1e 0x11cc1dd84450276))) (q (q (w 0x1c3409a82d4888b 0x1bda239c3bb0e06 0x1c2437d83ef06de 0x1c445b287050772) (w 0x1bfa23fc3bb08e6 0x48c2c486f5180a 0xfbc0fb85810232 0x1c2472a87110a86)) (q (w 0x1e43878473004e 0x14dc21a86cf0dee 0x111423f84f70e0a 0x13fc29c40798776) (w 0x111675c8c0a8233 0x1c2a23fc36d05d5 0x41c38a44879e42 0x3d146c2448b8ce2)))) (q (q (q (w 0x19b424587168923 0x272a249c70b0917 0x841c383890ba6 0x4f224ac1b70672) (w 0xc844888a8107c6 0x4a43d4801301d6 0x244c07884ff1852 0x24cc010818f07ea)) (q (w 0x7fc58e81b70672 0x41c4d38c5081e3 0x1d72078c02101e2 0x105c0f387cd117e) (w 0x1bc40b3886c8253 0x14a461c413d8eba 0xc3c18682211672 0xce4100812904ae))) (q (q (w 0x232415d80f1163a 0x2ee2078c02105e2 0x392c19c80f10b9a 0x6dc08382f881e3) (w 0x840788e4b0362 0x14741e087ba81e3 0x80467a86fd0f8e 0x4a601081071192)) (q (w 0x71c2f381f90cf5 0x1dc3b882a88443 0x27f2187c1c70442 0x222438782c5055e) (w 0x3c419c8129061e 0x22f419e81071192 0x279a094c0211392 0x4a43a087570746))))))) (q (q (q (q (q (q (w 0x232419e88bd1392 0x2daa094c021020e 0xce4094830f8322 0xcf626487be8253) (w 0x1f021d1c0211391 0x23244368c5b13ae 0x4a40838bd512f6 0x20f21fac3a30042)) (q (w 0x2f544bd8d8f1342 0x105e0108201020e 0x222416282af1555 0x105c55483390eae) (w 0x41c67f88c901e2 0xe8c01082010252 0x88403f8704855f 0xce4157870f0dee))) (q (q (w 0x41c5ea897b1192 0x1d02110c3a30042 0x2f544b686fd067a 0x23241fa82010252) (w 0x4a61108021020e 0x4cc55c830b0bc9 0x337c19c824f0b3e 0x4a4078871b0443)) (q (w 0x3ac23280cc855f 0x37540038507179a 0x9b414a8acf0b22 0x93c23e8099052e) (w 0x63c1578b7b1286 0x16fc38d8cdf070e 0xce449980f10252 0xab2078c6390042)))) (q (q (q (w 0x7ec4ff4129820e 0x41c3cc41fb858a 0x8c178801b0b5e 0x114c43481af097a) (w 0x21a40d784bd0a72 0x34c100429588a6 0x2c4450783cf14e2 0x1c4444281c71c22)) (q (w 0x6c0d7825f052a 0x843e48659020e 0x21a443b881f0046 0x27fc3ac429588a6) (w 0x1f2432e8659052f 0x103a156c0230042 0x97c15642af88c6 0x97e01180210f92))) (q (q (w 0x19643ac80cf03f5 0x8c01087c90cba 0x3bb20fdc81d10ea 0xab648a840f1222) (w 0xe640fd8711031e 0x1f9414a89e50cd6 0x21a443b881f0046 0xa5c38841fb88a6)) (q (w 0x3b941578257031e 0x196431c80f1179e 0x207c01087c90cba 0x8c229886910ee) (w 0x361c6528cbc852f 0x223c0d78c0715c6 0x7ec14b88910cd6 0x114c43481f90046))))) (q (q (q (q (w 0x1f74336839883f7 0x7ec10180230252 0x135c27f8dd88253 0x10d413a86da852f) (w 0x1f6c3eb853b0836 0x9d60fd8203052e 0x4cc24a84ab0145 0xe2435b826f03d6)) (q (w 0xce40788bcf070e 0x8c010865d04ea 0x19ac41340a383f2 0x6d418b426f9056) (w 0xb4c66042758376 0x1034563824f062e 0x9d45128a45170e 0x129c2508ae304de))) (q (q (w 0x28c0fc80230952 0xa5e661802284eb 0xc5c12784f10715 0x14bc0118ae3052e) (w 0x34c5ed8c8285a7 0x6c6038d271b0a 0x188c19ec0230042 0x8410084890716)) (q (w 0x9d416984bd0046 0xcf21d1c1f90146 0x84100848915c6 0x28c13a82d3097a) (w 0x16b219ec02303f2 0x186419e83890e0e 0xb4c29780230746 0xb4c1fb81f90146)))) (q (q (q (w 0xb4e05181f90046 0x20f44bf8add1111 0x20fc709888a867b 0x10d4044833d0cd6) (w 0x84100853b0836 0x279c6d8433d8046 0x2b8c6c28a7b01a6 0x8c010865d0cb2)) (q (w 0x276418643a3897a 0xcf417783a2879f 0x80416982970576 0x28c011802104ea) (w 0x177c6c642d383f2 0x301c6938d851b62 0x80414b8489097a 0x188c0fc802104ea))) (q (q (w 0x9d601182d30716 0x188c13a824f062d 0x8c14b82d30716 0x20fa13ac0a303f2) (w 0x10f422a82418482 0x135c16e8817004e 0x1b2c29e8539148a 0x8c0da8c0704de)) (q (w 0x2b8c14b831685a7 0x310c6d842978046 0x8c01082e914f6 0xba63cc802285bb) (w 0x1ec174836515b9 0x1cc1998f3d1b62 0x8c57182dd070e 0x3632039c01b0b5e)))))) (q (q (q (q (q (w 0xb4c14b807307ee 0x2b8c05181fb03f2 0x4ea039c2750046 0x80429c829791f6) (w 0x9d4011802100e6 0x98412d820480e7 0xaa415381c1038a 0x8120e0c65d0cb2)) (q (w 0xaf416182610396 0x196406982a90556 0x80c3e987df0cba 0x1ec78141cb838e) (w 0xba436d87d70a7e 0x1bfc17884bd07e2 0x6c2d780230396 0x72e10187e30102))) (q (q (w 0x8042548297170d 0x20400d84090396 0x1cc21b87d50fc2 0x80c01180210146) (w 0x19b43c9407383f6 0x301c1fb80a3959a 0x72e0118ae3020e 0xe2464981eb0265)) (q (w 0x72c4b38339070e 0x1cc094802315c6 0x33c03c407383f2 0x71c3f141339392) (w 0x1bfc4f282c50552 0x1964094818f035e 0x7ec10180230cba 0x19ac44541cb80e6)))) (q (q (q (w 0xcdc0ca81af1b76 0x95c0e38bcf061a 0x8432c89fd0552 0x21c01181cb03f2) (w 0x816076865d00e6 0x36ec15582571a89 0x8432c84250d96 0x8c0e5865d03f2)) (q (w 0x22242a183d084b7 0x8c01086591b76 0x1ad4162825b004e 0x7ec0fe82bd0cfe) (w 0x96e0cd82050586 0x93c2908d6d0131 0x2f3c5bd8cdf0d12 0xdb443f825b0c72))) (q (q (w 0x3b4043807303f2 0x72c15d8c51058a 0x7f415e86870046 0x814161819b03f6) (w 0x219c336888a8133 0x263c130c1c704b7 0x65419b83850472 0xaec04c8107035e)) (q (w 0x8c0e58073040a 0x21e0768077010e 0x6bc414866d1025 0x201a04cc023020e) (w 0x6561c7839106de 0xb144408f1713f9 0x81601186590cd6 0x9d6440866d10c5))))) (q (q (q (q (w 0x81443e8107035e 0x1cc0fc8023010e 0x316c15440878396 0x8c010865d0cb2) (w 0x172c2cc8200840b 0x1e5c12b88e50912 0x28c4d282ab0aea 0x1094365886718b6)) (q (w 0x7e4010865d0cb2 0x314403981af020e 0x1a0a14bc02305e2 0xaac169c6b30506) (w 0x234c62d81db07a2 0x81414b802710ce 0x8432e86590e16 0x18140fd81fd0336))) (q (q (w 0x41c03981af04ea 0xb4c1e841db8046 0x28cc2a182ab03c2 0x9c0e0888b038e) (w 0x7f40cd865d0cb2 0x6bc13a860503f6 0x706011810700e6 0x15d428888e50401)) (q (w 0x109444580a3134a 0x122c1788c510382 0x41c0d781db0cda 0x8c03981f90042) (w 0x1c5c335871483b7 0x7860118967031e 0x882102c18f00f1 0x2aac15d822198a2)))) (q (q (q (w 0x7845e78b7b04ae 0x19640ca808703b6 0x8c0e5807303f2 0x63c33886e6810f) (w 0x337c12987710de2 0x41c12b82a70576 0x8c32e8659179e 0x94c33686e6832b)) (q (w 0xccc61283850382 0x26603980990046 0x1a3c1228dcd1349 0x26405181d70d0a) (w 0xaa415582830d96 0x197432c8c5104c2 0x7f40cd802306da 0x65413a896703f6))) (q (q (w 0x7e403981cb010e 0xaec1be83ce8133 0x8c32e86590132 0x26603981f90396) (w 0x2640c881af0111 0x8c0e58087032a 0x14da043c07303f2 0x16b42c88a25026a)) (q (w 0x1adc04cc3c3148a 0xe0464982f903e6 0x3c45bd86cb0442 0x1f3433587cf0672) (w 0x1ee43e2818f035e 0x110a0cac0230042 0x6543e0896d0cda 0x70601180210f66)))))))) (q (q (q (q (q (q (q (w 0xee4612891d004d 0x121436580a38146 0x31442b485751116 0x1c5c17888e50962) (w 0x96a0e5c9670046 0x15d424286cb0146 0x23942588c510ad2 0x72c336870b05e2)) (q (w 0x2dea051c02312ce 0x262a0e5c0230442 0x72c15d81db93e2 0x28c5e7810704ae) (w 0x32c32e8659040a 0x21c06b8201019e 0x7ec10180730382 0x72e011802103f2))) (q (q (w 0x72c094818f0dfd 0x7040118087019e 0x7e40fd820300e6 0x7cc3658098810f) (w 0xe0464986b705f2 0xce40d7818f0042 0x88404cc02301e2 0x1d543a4850516f6)) (q (w 0x1cc01181af0e86 0x21c0fc81fb0406 0x1cc043896880e7 0x72e24980228253) (w 0x21c09481070399 0x21a2039c0730046 0x19b43e7408788a6 0x4a601180210f82)))) (q (q (q (w 0x8e40f9c65d14b1 0x7ee039802304a6 0x7f6693857d1b61 0x8163e7866b0f99) (w 0x8413d85a71cb9 0x76a110c2910046 0x844b6865d0cb2 0xaec12b81070046)) (q (w 0x76e0fd8023070a 0x8840788c4914e5 0x8413d827d0b2e 0x19ba110c2910046) (w 0x27f44d5424588e6 0x311213ac65d0cb2 0x1c09a80e716fa 0x26413b830b041a))) (q (q (w 0x6c4d3893301e2 0x840c782210b5e 0x45c18240998046 0x1c7c3a080990f66) (w 0x318c12282750f72 0x63c0c481910442 0xe241c282bb03b6 0x1cc01180210cae)) (q (w 0x81204cc1fb04ae 0x196428281e113fa 0x45e0d780230042 0x76e094865913f9) (w 0x732110c65d046d 0x259c17881cb03b6 0xe241c282bb022e 0x2640fd82570046))))) (q (q (q (q (w 0x72e45f82008133 0x36c409982bb00a1 0x2e841c58c2718fe 0x16bc13d8335180e) (w 0x8432c81af0036 0x14604c82930046 0xc5c19a82ff0101 0x95c03980230cae)) (q (w 0x14404c8293062a 0x300c7078c2a83b7 0x62457f88170762 0x3c05a80b9015a) (w 0xa4c0108bd706aa 0x2b601186cb0362 0xb1403b8dbb0bcd 0x45c0f081950112))) (q (q (w 0x2d601180210322 0x45e01180210409 0xe2c15d81331555 0x45c0108659016a) (w 0xc1c28280231aa2 0x95c03980ad016b 0x2b602881db0132 0x76c05680b504f5)) (q (w 0x1cc011802100a2 0x14604c829304ae 0x8e4111824f03f9 0x1cc011802100a2) (w 0x1ba2028c0990526 0x94c68b80151136 0x8c32e8239049e 0x195c17f8742815b)))) (q (q (q (w 0xce4039831504ae 0x2d602880230132 0x1cc32b8abb12a9 0x15dc26241958836) (w 0x14ec2d6818f078e 0x192432385e10a6e 0xc540ca86cb0b86 0x263404180b5020e)) (q (w 0x1cc1a680b1015a 0xce413d8bd70172 0x8c028834b0042 0x14ea056c0990526) (w 0x346401186491476 0x2e405686cb0b86 0x14419c8bd704f6 0x26414980230042))) (q (q (w 0x25a403f83bc80a3 0x2b60288023020e 0x2d60e6807f1349 0x1fa2056c051015a) (w 0xbfa05cc7dd0ce2 0x95c04c831500e6 0xce408380b90cae 0x26602880990046)) (q (w 0x2e609482610b29 0x6563ee866d0fd5 0x33c06b80a30401 0x8412d85fb0196) (w 0x4a404382570046 0x2e40ca40a380a2 0x2b404c81cd0146 0x386a028c051010e)))))) (q (q (q (q (q (w 0x2d42f340878cae 0x4a4039825b038e 0x322c0134099839a 0x1cc08b80870147) (w 0x1eea056c6cb00a2 0x308438f87bf0086 0xbbc14a80870f9e 0x1cc01080ad0036)) (q (w 0x10e01183150132 0x32041a48e411bb1 0x10c04087eb05de 0x1412021c0230532) (w 0x6bc08b808908be 0x8c021838a8103 0x10e03980990102 0x31fa043c65d13d5))) (q (q (w 0x309c79e81c7075a 0xccc19a802105de 0x26404080430716 0x902021c02300e6) (w 0x45c04481c7033a 0x10e039865d0086 0x226445866b1111 0x2240d78c071b61)) (q (w 0x2b601183350666 0x6c3f18e1b0f8d 0x1cc01180210cae 0x26402180ad062a) (w 0xcf2021c0430112 0x2b604c84f1170e 0x363416e82cf0401 0xc5c6c3801b0716)))) (q (q (q (w 0x10d401181910042 0x644521401b8132 0x2e841fc40b58046 0x17c24f85ad07d2) (w 0x8c0c8801b0456 0x26402180b5086a 0x301c13780ac8037 0x10d401181910716)) (q (w 0x6c0da80990086 0x6bc04080888037 0x1cc01183890322 0x1d5a00dc01b0132) (w 0x6c11c865d1136 0x94c0108a6700e6 0x1d02021c0230036 0x299c02181c71136))) (q (q (w 0x6c12982390cba 0x10e011802100e6 0x2066c68a871905 0x8e432e80430461) (w 0x9a00dc0730036 0x363c2f340438b96 0x1264044cc630e96 0x202401180211222)) (q (w 0x1b2c32285c48133 0x226c3a540ad8b5a 0x2b411c82530dc2 0x8040698bdb004e) (w 0x264244860907ca 0xc843dd882f0e0a 0x8c010865d1222 0x13ec404805100e6))))) (q (q (q (q (w 0x26641a801b12c2 0x8429d81910111 0x364c3eb40898046 0x143c59c86530e4e) (w 0x22401186570b3a 0x22604c80730036 0x6c4725835d12e5 0x2660838021036e)) (q (w 0x3baa044c0890779 0x25b44c581c70cba 0x41c03980890042 0x1612056c0230036) (w 0x195c6b440b58cae 0xe140c782f88173 0x34e01180210712 0x2fac06bc023020e))) (q (q (w 0x3cf444d8c7e822f 0x45c11c82530492 0x45e011865d17d6 0x6c03980ad0b3e) (w 0x373c30a89b28253 0x2724422807f0bce 0xe6c21c8a450642 0x4d410080f10b8e)) (q (w 0x12426b84f709fe 0x14403980210bc6 0x24cc05680890046 0x164409480d30036) (w 0x8c0838073022e 0x2b2024c01b015a 0x8a069c01b01ae 0x1f5206bc01b1c2e)))) (q (q (q (w 0x1c941068bcf1452 0x8c009881f1022 0x45e044801b00a2 0x145c447825f0e21) (w 0x8c00d81071632 0x280c42d41298112 0x21a094c5890252 0x2ae43d987e31866)) (q (w 0x45c52283210252 0x35c26b84f709fe 0x14403980230042 0x6c2c885930aa6) (w 0x12401380d3015a 0x8e403981f2810f 0x21e011808704a6 0xe12069c30f0045))) (q (q (w 0x193c2f58c1f0f46 0x41c039865d1802 0x8c00d80ad01a6 0x31fa024c049010e) (w 0x7bc640865705a2 0xce41a6834b068e 0x6c0398049062a 0x29140ec40498046)) (q (w 0x13dc38381171222 0x6d40d880ad09ae 0x6c1a68049049e 0x2e43ed40878046) (w 0x2e604480730fca 0xf62069cabb0eb1 0x195c06980b51576 0x34646af853a816b))))))) (q (q (q (q (q (q (w 0x1484011807f00f6 0x1cc05a80b881a7 0xd3419c83150112 0x21c32685890046) (w 0x2eac59e40b58036 0x8c08380210752 0x7040c587408173 0x840e389b30f92)) (q (w 0x1d5a06bc0890046 0x1f1c44287e3023a 0x8dc0cc89b301ae 0x2e1413c85cb0872) (w 0x197432b8b3d19e6 0x18e402880730042 0x6c410581b5020e 0x191c05c80d30d96))) (q (q (w 0x8c19c834d016a 0x2b400d80870092 0x7dc3f240b98112 0x35e32b81151576) (w 0x26cc06b8eaf0e81 0x34c05c8a57046e 0x8432e80b50c8e 0xc54056808900e6)) (q (w 0x8c00d834d0672 0x12243074087810e 0x160c3e385370aae 0x19442c485cd0b3a) (w 0x195c1c282bb0ca6 0x41c3e6824f0cb2 0x1efa05ac0230042 0x1c7c05a84d71506)))) (q (q (q (w 0x8c01081890442 0x843e4838900fe 0x6c056808900e6 0x21c0118049049e) (w 0x2d656480228037 0xa9c12c825d0095 0x1f8c3988995047a 0x369c44288711032)) (q (w 0x75c010865914ce 0x8840e281c70332 0xe1455c82330576 0x63c12780510362) (w 0x2d401181890322 0x2b402480870036 0x1cc32e808900fe 0x71c63182368037))) (q (q (w 0x1d041c487570322 0x12412780870036 0x8c010865d015a 0x16dc021401b80e6) (w 0x1742011c4390a82 0x93c6a840498952 0x14609a8a5a8097 0x9a039cd45004d)) (q (w 0x100c01340879146 0x197400d897a8113 0x952056c4b30037 0x6c60540b58036) (w 0x15c46a8e548173 0x9a069c00f0012 0x4d41ff40d7878e 0x55425e853c822f))))) (q (q (q (q (w 0x794735843517a6 0xf4c2fa86b0823b 0xdc408b4129926a 0x474094846d0956) (w 0x39ac5e981e508b2 0x4a613187f0823b 0x1d2448a80d907fd 0x2f4c0f2845902aa)) (q (w 0x1420c418b9cd6 0xfbc0a98121003a 0x4a433a8c9f0a2e 0x117431740058c52) (w 0xd840ad84bb0e72 0x4745e984590316 0x1200ec1e51cd6 0x14f42448a8107f6))) (q (q (w 0x1fe43b58435023a 0x18bc274811707a6 0x12ec635872302aa 0x2f4c0f284590fde) (w 0x1600e87451cd6 0x2c8a00ec01b0b15 0x189c41c411d8036 0x189c4424129907e)) (q (w 0x62e6d78c7e82a7 0x1b3a0cac01b0889 0x1bda0cec6d302c2 0x6760ce817702ca) (w 0x2dd2080c01b0201 0xc6c1b141af8036 0x231c7288a9a8383 0x3ee00d80fa838b)))) (q (q (q (w 0x9a0e6c5c7004d 0x235401341d78b92 0x76e00d837883b3 0x3e520f0c5af089d) (w 0x176c01341f38036 0x7f62f0802683f7 0x1902102c449004d 0x6c7bf420b8036)) (q (w 0x8861398026841b 0xdd2115c277004d 0x6c4c142318036 0x8f62d78a468467) (w 0x9a120ca6b004d 0x292c013424594b6 0x966589802684ab 0xa2a12dc01b1a79))) (q (q (w 0x6c26a425d8036 0x98600d828e84bf 0x9a131c5af1711 0x2ef4013426f9516) (w 0x9d6601802684e7 0x9a13bc9cd004d 0x253c0134279984a 0x9f63d5802684f7)) (q (w 0x9a141c5af0b9d 0x2a5c013428b995a 0xa4e45c8026851f 0x9a14acb8d004d) (w 0x32d401342978f3a 0xb4e700802685a3 0x9a16ec01b115d 0x6c23742e99d42)))))) (q (q (q (q (q (w 0xc1e00d8d1485ff 0x35c2185c01b1139 0x6c6bf430d8036 0xc5e2d78ec2861f) (w 0x35ea19ac5af1739 0x22c401343398b5e 0xd562d58026867b 0x9a1aec5af1aad)) (q (w 0x16bc0a04361947a 0x4d609a80268283 0x9a1b1c51f004d 0x134401343658a9a) (w 0xde600d861286eb 0x3e6a1becbab004d 0x6c21343818036 0xe8e5278026870b))) (q (q (w 0x9a1d6c5af0895 0xe7c01343b99ca2 0xe761ce8026873f 0x9a1dec963004d) (w 0x6c30843c38bba 0xf3e23b8026878f 0xf462d7801b11d5 0x39520cfc19f004d)) (q (w 0x16bc07443e98b5e 0x69e0d3802681d3 0x317a017c02f004d 0x250401343f58036) (w 0xb6016802687f3 0x9a135c26b004d 0xac401343db87b6 0xb7e16f80268563)))) (q (q (q (w 0xb6a1fdc01b0d75 0x16bc17d42db8036 0x6c08d42fb8036 0xb8617080268237) (w 0x9a1ffc411004d 0x6c69c40ef81de 0x5e60bc80268037 0x9a0b5c16b004d)) (q (w 0x89c013440388e2 0x10062008026844f 0x2f8a0eac1d5004d 0xb5401344098b5e) (w 0x146028802685ab 0x9a08bc117004d 0x14013440d9d62 0x9e73386dc800b))) (q (q (w 0x53a207c1410171 0x1b92208c0ab025e 0x5dc429872b0602 0x215c0aa8c4702da) (w 0x5de38487f51022 0xb720bdc17b090d 0x22f405c44178bf2 0xd346fe8c30884b)) (q (w 0xe161c287be884f 0x133a21bc48903e5 0x7ca21ec7cd117a 0x17438f8489190a) (w 0x12a43e087410962 0x11160ae87408887 0x110c21e84090f9d 0x1ee43e28a25094e))))) (q (q (q (q (w 0x321422281f28813 0x1c7c24484090f82 0x80445e83848813 0x12ec36c43858812) (w 0x12a41e882008813 0x109221ec8bd07d2 0x50621e83e90282 0x16fa21ec9370171)) (q (w 0x1f02221c7cf0f1a 0x10de26b8141086e 0x1bf43da82f1070d 0xa32224c16302d2) (w 0xd146108d2b007a 0x1bf43da86d9028e 0x58c0b481670892 0x5043e08385086e))) (q (q (w 0x1f143dc88990e82 0x5061f488bd081e 0x1b620a3c1630e81 0x1ed438f86fd0886) (w 0x5a40ae816302ce 0x57c36c438582aa 0x289425583bb0856 0x5543dc87c50a72)) (q (w 0x103e5528c308777 0x1b6421bc34d070e 0x59c3da871f0dfa 0x1f0448d815d02c6) (w 0xeee0aa87410776 0x110e38f81570e81 0x1bf40a387c109fe 0x56420487c08897)))) (q (q (q (w 0x1d043dc87c502ba 0x1d02227c44b0813 0x1c7c27f87c102ce 0x10dc3da4453889e) (w 0x13fc22986d91236 0x554225844f0e3e 0xa341dd80ac886f 0x34ac08180691e12)) (q (w 0xe1c17384271862 0xe143da834d0892 0x55445e87411236 0x12ec3e084370c72) (w 0x1c7a056c7b90f8a 0x1bf2056c0ad0812 0x19421c2c0ad0886 0x1ed4592834d00fa))) (q (q (w 0x1d040b181610f82 0x1f1405686fd070a 0x1f621b81550f72 0xe1c54081051185) (w 0xd3437e87c10a72 0x1d041e4815f02ce 0x10dc0aa87b90f8a 0x1d02056c07d0db2)) (q (w 0x1b64056871f02b2 0x305473d407d80fa 0x1efc1c087b31e2a 0x10ac29f8c69126e) (w 0x55c0ac86fd0db2 0x1f3c0aa87c50e82 0x1f02056c71f00fa 0x2b638f80ad088a))))))))) (q (q (q (q (q (q (q (q (w 0x1f3c45e801d0f7d 0xe06464807d003b 0x1bf43e0818d0db1 0x1d040ab815d02b2) (w 0x1c7c3dc87c5015a 0x2b403e8508815b 0x56421a86d8815b 0x1c7c0aa80ad0a7a)) (q (w 0x1efc314843d0e82 0x1c7c3a081570dfa 0x22f403e87cf015a 0xec423583e6815b) (w 0x1ed40ad8740831b 0x14fa056c71f015a 0x34aa0adca810612 0x2b448d87b5182e))) (q (q (w 0xe1648d87b48613 0xc221ddc0c51a56 0x25c04e806b02b6 0x2b40aa87b90f8a) (w 0x50c1c183848613 0x1ed20a1c0ad02aa 0x2440aa891b0716 0x2a0475b8cce8123)) (q (w 0x1ee43e2840b0122 0x34aa048c0ad02aa 0x24c1c283c9868a 0x1ee43e281131132) (w 0x341c1dd80ad02aa 0x1f141848091012a 0x24605681550f72 0x1ed41c18c691841)))) (q (q (q (w 0x341c048808d1236 0x1f143dc8155015a 0x24e0128764811b 0x2a02184c053015e) (w 0xf247a543bb8826 0xf260568155013e 0x22c1c18c6902dd 0xeec48d87b50792)) (q (w 0x1ee43e28765015e 0x94089808d015a 0x22e04881550212 0x3ac0a581410269) (w 0x22c007806300a6 0x5540898109004a 0x246a045c091015a 0x34ac048c7b51a0e))) (q (q (w 0xeee05687b90f8a 0x27c035815b0285 0x2b40aa87b90f8a 0xeea046c08b011a) (w 0x22c04680ad018a 0x308414481508117 0x1f1417382ed1a56 0x3fc05681550f72)) (q (w 0xa6453d408d820a 0x27c0a880ff83d6 0xc0466784fd135e 0x2b40aa87b90f8a) (w 0x22c082891b0762 0x2a0448d41438f6a 0x1ee43e2814302b7 0x1ac0ad41438f6a))))) (q (q (q (q (w 0x1ee43e287b50286 0x1a40464143815a 0x22c05681431862 0x1a46188090811b) (w 0x22c05687b90f8a 0x49c04980948123 0xa6453d835303d6 0x26bc0a58151015e)) (q (w 0x1ee43e2830109f2 0x24e056807d02aa 0x246a0a1c22306a5 0x3dc048836d0126) (w 0xc240a440938116 0xbb46958c21012a 0x3dc056815505ce 0x26bc07f809e82b7))) (q (q (w 0x2bc1808ccf1e96 0x1ee43e287651236 0x24c07b80ad02aa 0x22c048815b0f6a) (w 0xc5426b857a81ff 0x3d2c0a58301026a 0x3c029891b01d6 0x1ee43e2802501fe)) (q (w 0x2b403e87cf02aa 0x2440ad87b501ee 0x333c48d40ff8116 0x1ed404980ff012e) (w 0x5543dc87c502b6 0x27a049c0910116 0xc0466782f703d6 0x1ee43e2836d1236)))) (q (q (q (w 0x31c07980910116 0x2340aa80930216 0x103c045408d815a 0x22e056808d0f6a) (w 0xbda046cc210709 0x1ee468340918532 0x2b2049c7c5015a 0x24c045803d011a)) (q (w 0x1ed407e8386811b 0x2340aa80931236 0x103c08640fd8116 0x24c48d87b50282) (w 0x3fe0aa80ad01fa 0x50661882471dfd 0x504066818d0981 0x4d40aa87b90f8a))) (q (q (w 0x112401e803701fe 0x2340aa87c10e82 0xfc049891b0f6a 0xe0a066c0fd0116) (w 0x55406281031a56 0x30c41c140fd815a 0x3340a88069011e 0x23448d87b501fa)) (q (w 0x2b40aa808b0126 0x59c24d87c08117 0x2b43dc87c50e82 0x27a045c08b0db2) (w 0xc041c0408d84a2 0x1f143dc832d02aa 0x2324212408f815a 0x1b640af87408127)))))) (q (q (q (q (q (w 0x23e04586fd011e 0x1bf404781470f81 0x61c6fc408b8116 0x1f3c3148092811f) (w 0x10d429d87bf09fe 0x1ee40c3832d0602 0x2fa405c40ad8f8a 0x1092066c8cb117a)) (q (w 0x3fe1f480fd9db6 0x1f1a0a0c3e90171 0x6520a3c2010782 0x61e460815b917a) (w 0x656254813505a9 0x3fc3dc87c5030e 0x1f147084187819a 0x1f143dc8b110f72))) (q (q (w 0xc3c3ca40cd819a 0x62410c87b50db2 0x1d0405680cd0306 0x11e426587be8613) (w 0x1efa1a9c65f0832 0xb1c1098331006a 0xc2c1b5830d0596 0x1d8c3e187950172)) (q (w 0x1ed40c382fd0262 0x22c1a986fd0312 0x60c4e488bd0db2 0x6540a38201019a) (w 0x3fc18487c50f72 0x1eec3a080ad14ca 0x232c2548eb8815b 0x4c602a8f0c819b)))) (q (q (q (w 0x164c02882a11195 0xa8430182010bfa 0x1b9c21985ac80a3 0x10841ba807b0ad2) (w 0x21a44188c5b10ce 0x2e203dc2a10fee 0x10cc5e0414780a2 0x1444c08140830f)) (q (w 0x6260aa89730283 0x39aa109ccff0809 0x1ec1db430986a2 0x164c32781fd102a) (w 0x1ee15080f90372 0x234215cc2b90171 0x3392185c15512e6 0xc362838bcd085a))) (q (q (w 0x80402882b900f5 0x92c18682070a06 0x164c329864f03fa 0x25cc4c0830b0362) (w 0x1ee15081550312 0x33942d683e50a79 0x340b885b88573 0x10d40c9c193043a)) (q (w 0xeda185c42f148a 0x274a0c9c4fb0326 0x2e40cb866502da 0xae41258193122a) (w 0x260403d84ff0616 0x194c32781fd12e6 0x1442c981b90362 0xae203dc18902aa))))) (q (q (q (q (w 0x6c412c8b850616 0x64e0aa85930372 0x17c24f803f19c9 0x84a02fc2230362) (w 0x5ac0e680b1031a 0x13ac0fe864d08c2 0xdf40c9817300be 0xd441a5822305ee)) (q (w 0xa840c4807b0682 0x164c0dc81b1036e 0x3a7412e405f82aa 0x2c61a5830880f7) (w 0x1c9421a81710031 0x3400980170fde 0x88c05882af0572 0x6e40d883510696))) (q (q (w 0x1952058c1550b26 0x4d4329416b843a 0x17c05885930506 0x2044156817680bf) (w 0xc2a058c10702aa 0xab429e85390752 0x5c60838155097a 0x1fbc392816d0e05)) (q (w 0x2af427b830a82db 0x5540b8816d1c22 0xd44735816d820e 0x5c602f81070372) (w 0x5ce02f81071cd5 0x1a44048327045d 0x5f42a185b90496 0x207c40a87ef1036)))) (q (q (q (w 0xb44083800d1022 0x15cc0c341778b26 0x5f45ad866682fb 0x5dc46885930372) (w 0x17c0b8810702e6 0x206c5da820082e7 0x384424484a91012 0x2c40b684ff0a72)) (q (w 0x17c0b882d102e6 0x164c0dc82a102aa 0x51e4c081468163 0x164c16883e9020e) (w 0xb040f3416d86a2 0x2f410f86650402 0x173405c81718542 0x164c32984ff0c9e))) (q (q (w 0x2d4028898106a2 0x2644c0816d00a2 0x339429985068133 0x339205ac3a5074e) (w 0xbe40c78bcd0bae 0x193c23480b51c96 0x164c0d881b70ca6 0xd2c4b98249020e)) (q (w 0x3ccc1838742816b 0x5b639087db0fba 0x26604c82a10169 0x122404440b58282) (w 0x135c0fd86cb03e6 0x2640a3408984d6 0x51e17e88c10283 0x260405c81711df5))))))) (q (q (q (q (q (q (w 0x1f720b8c09900a2 0x5c416883410112 0x2c42c982a1028e 0xd040444147816a) (w 0x22411a82308113 0x9741a087d10fba 0x17345dc83411182 0x2c402882a1028e)) (q (w 0x22605a80991302 0xf7a0a3c3c304d5 0x14405889810bd2 0x168c05c41718132) (w 0x277425d80270452 0x200c11889810542 0x51c0dc80f902e2 0x2644c080b50112))) (q (q (w 0x9e15080510162 0x9c408811d103d 0x9e04c898100a2 0x1460a080990cc9) (w 0x82477d8e3b00ad 0xb4407c814100a2 0x2d42c98027062a 0x219a013c0990542)) (q (w 0x3d3c40a40519e9a 0x3de2044c00d0026 0x26676b837904b6 0x262058c017053d) (w 0x21e45ea86cb038a 0xfc05883d30a02 0x234400b820f16b6 0x26628188cf02aa)))) (q (q (q (w 0x2d61258069013d 0xf9c17382ed0029 0x2bc49980f9802e 0x36ac03780c10292) (w 0xd3403e805f16da 0x140c04c8021020e 0x1cba04cc00f02aa 0x2be432875502ba)) (q (w 0x13ac1db803f0519 0xa140e6411d84a6 0x1ca407887210283 0x2461f80db0166) (w 0x3e2059c00f002e 0x11a439580b30186 0x5c26b8071023a 0x101c56340b3801e))) (q (q (w 0x94c08383ab0b22 0x3c40a0816c82e3 0x3e461f80db07a6 0x1184234885310da) (w 0x2cc08e815d0186 0x5c00484d700ba 0x3c440b88071015e 0x41c02f800f02aa)) (q (w 0x264735802100fa 0x12345ed81cc8167 0x32c61f80db07a6 0x118423480f90e9e) (w 0x1d44796811d0186 0x5c403880b309b6 0x41c03e805f015e 0x2647358f110042))))) (q (q (q (q (w 0x5540048017001e 0x16c401b81128133 0xb9c17680108167 0x44c1a38f268187) (w 0x2cc34d80c30706 0x132059c46508d6 0x13ac1db811d007e 0x1d243a88f2d0166)) (q (w 0x5c412980af0132 0x41c02f81551e22 0x136735802100fa 0x1afa059c0c30715) (w 0x32e2065c77d02ba 0xdc08e8eb3004a 0x2cc03880cb001a 0x1f402f804d00ba))) (q (q (w 0x84083825302e2 0x5547358f11015e 0x9743b4404d8132 0x94c1c188c10b62) (w 0x1c608380210262 0x2be3be81670031 0x16c4005824f0705 0x1bc0a480c5015e)) (q (w 0x2640aa812f00e2 0x1342df834d0a06 0x1f4083805f0c72 0x30c1c3406f8042) (w 0x1341a6815500de 0x8403e810700be 0x1341a6890e80df 0x1be037807182aa)))) (q (q (q (w 0x3b5c3de84af0845 0x18c03a8f4f004a 0x55463a809d028a 0x233c01f804d0132) (w 0xf4a065c16911a2 0x2f5425786650a4e 0x2e207cc169119e 0x38a4148811d80ae)) (q (w 0x3e462e8113025f 0x32240628bef040e 0x2f540b480cb04a2 0x2d404c80890a06) (w 0x13446888cf007e 0x37c3be40cb82aa 0x3e60a280630216 0x52406f8ea50271))) (q (q (w 0x2b341a780c501e6 0x3e463a806504a2 0x554467803f016a 0xedc46884eb0196) (w 0x140428180990112 0xfaa032c06f009a 0x34cc60f80eb0b52 0x9445668c5d01e6)) (q (w 0x13401f80b50132 0x943be40f982aa 0x2740a280630216 0x55403280f918ea) (w 0x13ac06588cf007e 0x26404483b711a2 0x1bc02685010a06 0x87c49382ea804b)))))) (q (q (q (q (q (w 0x32c01284bf095e 0x233c04483b709d6 0x140404c806f11a2 0xbaa012c04d0a06) (w 0xefc25789351d76 0xedc467803f016a 0x14043a484eb0a06 0x940aa804d11a2)) (q (w 0x18c269808480cb 0x1be04f809d028a 0x336c62e812f1a65 0x2d41df806500de) (w 0x234446784eb007e 0xedc3a88bd502aa 0x140428180250e92 0x305c68b4065809a))) (q (q (w 0xe0c2d8869a80df 0x1f402f806f0166 0x84083834d00e2 0x2640aa802500ca) (w 0xd344994025809a 0x1340128865045a 0x1367968750804b 0x215a01cc0390211)) (q (w 0x5ac441405f97b6 0xebc18a831b0632 0x211a032c5530aaa 0x36c405f85ff1142) (w 0x1be0dc81b50376 0x1943f0805f051d 0x1ddc0b080d10462 0x228438684890576)))) (q (q (q (w 0x153c1bf86951332 0x31fc4c08c890aaa 0x17e0dd81b9036a 0x1bc3f082cd04b9) (w 0x19412f828e80cb 0x15542a7805f10fe 0x1a5202fc8571302 0x9ba032c2f5097a)) (q (w 0xed42aa854f04be 0x19443f88571302 0x3ec43f407180be 0x19403880bd0f8a) (w 0x1cba02fc98100be 0x285c24484d70a5a 0x154416883bd048a 0x6e40da8c890aa6))) (q (q (w 0x6ec1f4805f10ca 0x21dc31388830c6a 0x1cbc0ba85e880cb 0x21944c08315142e) (w 0x21dc31388830c6a 0xa3c644887f0f8a 0xfa40dd80650882 0x6d40dc854f0aaa)) (q (w 0x189c441893300be 0x36c42fc82eb10ee 0x1e4c22e885680cb 0x1c60dd81b9036a) (w 0xb94244817b0f0d 0x1f1443f8c4d047a 0xed403885fd0be2 0x17c4328c890aa2))))) (q (q (q (q (w 0x6ec0dc81b50f26 0xaec626407190ae 0x18040e382a50daa 0x6d4644897b1b62) (w 0x1f144c081b90376 0x1c41fc828f04ae 0xfe2038c5550a9e 0x6e4032407d8436)) (q (w 0xc6c03e81bb036a 0x6e40dd81b51912 0x21dc4c0897b0fc2 0x6ec0da879300e2) (w 0x150c04040658372 0x6e40da81bb1b62 0x26044bd88770406 0x1c4052826e80e3))) (q (q (w 0x1941da85550a9e 0x24cc1a18e7080e3 0xed41d980710fc2 0x2a3202fc06500be) (w 0x19602f8521076a 0x21dc038c6270171 0x36c430080650f26 0xd9c0dd81b50372)) (q (w 0x17c01087c50f4e 0x19619b838880bf 0x1f65ea82c90171 0x1f402f806f10c9) (w 0x1be7a7877c80bf 0x114203ec53d119d 0x335c05c408182fe 0x29631f80b88133)))) (q (q (q (w 0x9a2059c0af0d35 0x180408040bf80aa 0x2f5407180b88197 0x3e615d82b281a3) (w 0x4d2097c05f16e5 0x4bc53e414183c2 0x5ae02f832c825f 0x6040b6c2ed11f1)) (q (w 0x4bc49680c282e3 0x1c073818102e2 0x2e2003c05f0042 0xcdc1a683491d12) (w 0xb9c0c08bd50712 0x1d9417886c50bee 0x2e600380df0042 0x2e4075892d0b61))) (q (q (w 0x2e602f81810042 0x92450580830239 0x17c1738bd50172 0x61412984f28107) (w 0x3ae1d881408173 0x229a08ec05f076d 0x17c500412f80be 0x5ce02f8a2482e3)) (q (w 0x289a0bac05f1489 0x17c00a417780be 0x4602f8010802b 0x2e7a005c05f0015) (w 0x17c5c3417b80be 0x60602f84b682ff 0x333a0c2c05f16b5 0x17c668418780be)))))))) (q (q (q (q (q (q (w 0x63602f8e7a8313 0x30b20c9c05f0d39 0x17c5fd419780be 0x6e602f84ea836b) (w 0x14320ddc05f0511 0x17c24d41c580be 0x79e02f8d2c839b 0x16c20fec05f1201)) (q (w 0x17c1ed420f80be 0x86e02f83008427 0x100a0b7c05f02dd 0x17c708421d80be) (w 0x88e02f82d4843f 0x2c4208bc05f022d 0x17c190422980be 0x23e02f808e845b))) (q (q (w 0x2c20cac05f0329 0x17c06140b180be 0x15602a825c80bf 0x292061cbd507f5) (w 0x8be4a680a597aa 0x6dc16c818909c9 0x6de2de880e8313 0x8d61c9839115c9)) (q (w 0x1d1a11ec89f0f35 0x1f4c1c98391036e 0x2064300823c836f 0x20a211ec395071e) (w 0xf843db4235846a 0x1edc0198245847a 0x202c40c85ff047a 0x8f401987b68497)))) (q (q (q (w 0x89c5cd817a84b3 0x209421d817b83f6 0xe341c882450be6 0x92c40c880f0726) (w 0x8d6409880f046a 0x9ec41285f30c59 0x26043f682210d96 0x8f43db82590042)) (q (w 0x2b5a12dc1b71032 0x21c09a807302ea 0x6dc11086cb079e 0x92c12c823504b6) (w 0x6de11e87b7071a 0x20640db85f90489 0x9920dbc1b707d2 0x1fbc54887f7032a))) (q (q (w 0x8d63a2812305fa 0x20141cf89df0a31 0x25bc21c86cb046a 0x108c3a281230c6e) (w 0xfbc1018a2b18f6 0x4d40bd42358c6e 0x8f62dd800a82f7 0x6840b080f90461)) (q (w 0xb4c7d6839b0df2 0x1a6c3b683610086 0x26040938125027e 0x9f2021c2210042) (w 0xa2c11e80f98d96 0xc5419d833f0086 0x2f12021c29302f2 0x57c3a2413f888e))))) (q (q (q (q (w 0x5e60ce87010dba 0x6763a48f970e05 0xee2044c0170111 0x29b40b941a184ea) (w 0x21bc0b586f2848b 0x1d7c73b816302be 0x232c175424b9056 0x6260c4823c84b3)) (q (w 0x40211ecbd5078d 0x2f54153425b9182 0x3dcc0f8810c84bf 0x60e06084ab0306) (w 0x4020f8cbd507a1 0x2f5417d426587d2 0xfbc5a88a8684d7 0x2ee10280ba84df))) (q (q (w 0x76a11bcbd5046d 0x2f541bb41db97aa 0x9f65ea82a884eb 0xaaa118cbd50461) (w 0x6dc34f428397aa 0xa260db8678850b 0x2fda130c1b704c1 0x6dc0e4428d97aa)) (q (w 0xa460db858c8393 0x251214fcbd50c59 0x2f541fa42a5836e 0x3ee5ea80fa854f) (w 0x2620dbc1b705b5 0x2f54038409997aa 0x10e02183a280e3 0x97a154c0bd0201)))) (q (q (q (w 0xa8405f425f84ae 0x1e0078006817f 0x132007c2a10261 0x50464b404d80ba) (w 0x4c62fa877280bb 0xe820a0c229043d 0x8f43fe421f891e 0xaae19a81008453)) (q (w 0x3a7a156c5f90201 0x9341238793041e 0x201401b806b012a 0x350c0b381690de6) (w 0x9363af815510de 0x934157c4ab1499 0x20ac486850b023a 0x92c38b840102aa))) (q (q (w 0x544609816e849b 0x201403581350182 0x350c0b381690de6 0x120c08e84ab10de) (w 0x934102c2051442 0x10043af81551056 0x812126c24b0e2e 0x10043af81551056)) (q (w 0x2012102c24b0e2e 0x59c0b486f30172 0x4bc255886f1a86 0x8144868029003e) (w 0x20ac1258717049a 0xabc38b401f8ebe 0x201205cc1550496 0x1c5c6a181691f66)))))) (q (q (q (q (q (w 0x21bc0b386f302c6 0x350a05cc75f0172 0x64c11642059f66 0x2e40aa882b040a) (w 0x5a4047886e8327 0x1d7c0c9880518d6 0x2e41258717025e 0x78424041939056)) (q (w 0x13e41f183d71ee6 0x21bc06a822d036a 0x5940b38739100a 0x4bc0c986f302b2) (w 0x7c05c824b0e2e 0x7e3af81551056 0x1e4a05cc1ad1b81 0x86c14b40d585c6))) (q (q (w 0xd9419f833b0f26 0x1ca0acc82b0516 0xb9416b80738d96 0x1c5c43786f302b2) (w 0x5840b4800502ca 0x84402822102aa 0x3e607c87ea82b3 0x8c20b0c5f30201)) (q (w 0x8440282730576 0x3520b3c3150362 0x20fa06ac0f90532 0x7e40c9c5e700fe) (w 0x74c0d983570086 0x35414a828b037e 0xbf4015802102ce 0xa2c0d382b481ab)))) (q (q (q (w 0x17fc44541678442 0x20ac018810110a2 0x1e4c110805706c6 0xbf407c82d905c6) (w 0x64a07cc0d502ce 0x7e407c8255037e 0x1d7c01580d50526 0x3540ac875e81ab)) (q (w 0x3e615d81da81ab 0x56619182150415 0x24b460b816d0315 0x62e2908dab02aa) (w 0x5a63af81691009 0x64e034835102a1 0x44e17981810225 0x252447784ab01cd))) (q (q (w 0x1ee03d876881cf 0x17cc4788049104d 0x1a9c1cd83a50bfe 0x60619c81008093) (w 0x48e3fa81230fa1 0x69e06f803701e5 0x1d720d6cbc9040d 0x3ea0e9c71502c6)) (q (w 0x786010808b07d2 0x55401282b106e5 0x14840e981e11e5a 0x9466b80fa804b) (w 0x84045816303a6 0x36ac5528d1a804b 0x7867a28d6483a7 0x74e6d58f2d03a6))))) (w 0x102c5fd04c9 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,11946385495),(1,1135024766324760608),(2,105563586183201),(3,106113409409163),(5,98967590600839),(7,136351925067831),(8,98967590600843),(10,98967590600851),(12,657604719695413264),(13,563003285842821152),(14,138550679879734),(15,9298127369542132793377),(16,1581239),(17,97863179329587),(18,9150454338857413648409),(19,16979959863),(20,118761685377159),(21,46),(22,896319142465953906),(23,102816619323506),(24,7932973750639742083210),(25,1499259),(26,58033051563499017048899616),(28,55616823422429918951276679),(29,65289410570967669760229511),(32,65289521436104438704316561),(33,842273747042017394),(35,14429905043),(36,8301913115370246422647),(37,123708011520153),(38,123155772538913),(40,123158188048417),(42,8187764791),(43,1458299),(44,100614307520609),(45,1139534413333717165),(46,121510263677074),(47,869296444452053131),(48,1121502421430042769),(50,869297544232173725),(51,1121499123834839191),(55,8265006116423945207841),(56,8389574763),(57,1135043457620263026),(60,123709487775768),(61,837749804301860982),(62,7969930294128874291233),(64,66496713050082214595928203),(65,58337496848404189543587986),(67,124259109585010),(68,123158390112289),(69,12214255649),(70,7674606730970861240456),(71,1013428676434567313),(72,9150449855604658192552),(73,136353804632186),(76,16912400414),(80,14362271774),(81,9298276030114432434290),(82,138553498452064),(83,66497856892333821558685842),(85,8117414157133615882380),(86,123707273224246),(87,67705232996282978609143839),(88,64987289796530653948436616),(89,8264798949741574537249),(90,7674624745370176069768),(92,9297717502938815127566),(93,64986330538815023928729714),(94,1761403),(95,12483223607),(97,1117015865105006688),(100,995394484165582994),(101,8188125239),(102,123709622239351),(104,15101255798),(105,106665178456187),(106,1135009922716500082),(107,118207567519858),(108,123709890822174),(113,15101255803),(115,8302003214303781601414),(116,1121512318041210995),(117,995413729310515346),(119,626472923849592661209804882034),(120,139102583791803),(121,7969808679346279465096),(124,101709188038688),(125,8188272695),(126,12214812787),(127,1491059),(128,999542),(131,16980582593),(135,9187487451792253583393),(137,616555801939017619895204610184),(138,102265050619931),(139,8302003213752079622258),(140,1139534415279685789),(141,123157786050656),(142,116561924391106),(145,864793387331739675),(148,16912441422),(149,100065222778896),(150,14362820694),(151,977399330331181209),(152,544983388365709337),(153,8301854571868054609943),(154,14832820338),(155,1121523865665069209),(156,102264984453263),(157,121510532145352),(158,1117015862554853409),(159,64987621918987124745617555),(160,1121520015293808797),(161,9298023808194401697969),(163,1139547610023305330),(169,8389615718),(172,4612235508163421773850),(173,14362787962),(176,8188272743),(179,846779546632380530),(180,1135012667535925281),(181,1013428126678753425),(182,106114214789273),(183,869298643206906003),(184,7933045819780329840787),(185,1013429227600052418),(186,123709286916290),(187,1121520016837673154),(188,105563317993505),(189,1139547609352388722),(190,1121526063077630097),(191,1013430876867412128),(192,8188223566),(193,68010010214469245141696659),(194,1139532215182966941),(195,1013426478418247825),(196,1121499123834781831),(197,869281049409757217),(198,842272097908883612),(201,76472675437228434505498769),(202,1121520016703373426),(203,9334894775043940892811),(206,107215269855265),(207,102816619053134),(208,9335174021863626686578),(209,873792345753075846),(210,138553498247198),(211,65289927174381174294454407),(212,3947959048583153762335),(213,35667111960142563678347289),(214,614085966415559773069731397665),(215,549504031027224607),(218,1013431425616593053),(219,123315045737123898165157920),(220,116562259886225),(221,36723858606824665919647665611294736520),(222,107214464712872),(224,37783175050993310903001119),(225,67707963330605608711839777),(226,9187491977385200910530),(228,255045873156951779398740230154),(229,7896026149469886496799),(230,123708078530713),(231,4464503914743111925791),(233,616561846531181668095207153694),(234,1017931176080760946),(235,1099002567986659442),(236,7158178972145177116786),(237,35737886392352),(238,138550679928951),(239,67707963330606158870315041),(240,75262753542973420916056094),(241,869298093518168209),(242,105563586428961),(243,8302003221452083970208),(247,810742502202245148),(248,8188223575),(249,53332488683552),(250,12483272827),(251,68010046828697926813040654),(253,139104933027954),(254,98967590600871),(255,1139534414541709485),(256,14362787926),(258,942135),(259,1117015865776078881),(260,8254775335),(262,53332488618016),(263,869296444452053127),(265,9335174016363585175666),(268,1116998272919207993),(270,9187491976835042394226),(271,37178269419326029202448409),(272,102816619585650),(273,8302025743849005531250),(275,1139547609688113266),(276,105561304260672),(277,102816350888050),(279,1135043460573085792),(280,35738154893344),(281,292764765326147615),(282,58032387354604975325405231),(283,25841342136334),(286,8188125271),(288,1017928977057505394),(290,68010194898114652940017809),(298,842273746773524594),(300,136352328237178),(301,1523830),(302,8188248123),(303,806209208243904534),(304,20771662185251023817211120256314605640),(305,118211527385203),(306,966771),(307,1135043461982658740),(308,102266796171322),(309,942167),(311,901257829801652386658414878796),(312,66497856833785376866967579),(313,842274297670336626),(314,35738154827808),(315,9335174021861613166706),(316,1121520564580032626),(317,1139547610090455154),(318,531455546046595094),(319,7121285486749087408281),(320,106115422724241),(321,531454995955236886),(322,1787984033285242952),(323,64986551913254707258335368),(324,1751918947952836614),(326,4612235508163824492576),(327,1099002566443196530),(328,4021867635813772754988),(329,846779546565165170),(330,842274297670320242),(333,1007667),(334,76473745506026091659526317),(335,67078330433601),(338,15052993577442018426905),(339,292766964282294289),(340,1761398),(341,16643997811),(342,8188223591),(347,8265010639266032779297),(359,1121520016703488160),(366,7919591483),(367,846779546565181554),(368,842274297670189170),(372,968374537346556018),(373,12885901430),(383,29319845736439718850330655),(385,481918149437243418),(386,549471593488007194),(391,292764765259030545),(395,14362271859),(398,292766964819157017),(402,105561102934080),(404,123617277192009961460531234),(405,56826413324833400894414988),(412,7986896974),(414,842273745699651698),(426,1139528917520367730),(428,7121285486749087408273),(429,6604479378817808588825),(430,968356393055731827),(431,123158187950113),(433,846779546564911218),(436,4353683833213707083798),(439,355825057190502431),(440,14497112150),(441,76473708544979550105477272),(445,37782879903088132489699359),(459,1013428127618302105),(460,1135009369000632363),(462,16376160370),(463,1139547610090717298),(470,972894081906180211),(479,139104932429854),(481,1139547610023698546),(486,13423403142),(487,12550840434),(489,14362001441),(490,837769589873172507),(492,5302214686),(500,1007731),(502,1135044009792184435),(504,106115221364881),(507,1121502422638174368),(510,4501415426636164587551),(511,37783138157505163483897887),(518,1121515066619011186),(520,66497856892333821558620298),(522,43985767317518),(523,63228831555643),(532,1134992874849968189),(536,136353804714106),(543,55315034689386229911437448),(550,138548666654744),(555,127558181560496),(557,58034195383254618657267743),(563,37783433350449639390330959),(570,869295894494969993),(572,531472590289027094),(575,8188248129),(584,616552476876518354750654259224),(588,1013428676904624273),(614,549489738181656650),(621,139099764621342),(626,1121499123901980838),(630,3948040130970779901969),(633,7563957791726800871560),(649,35667112144807742734065689),(651,481935743771074586),(677,2312459644815663563120083932143647),(694,12214788186),(700,436884901674221593),(711,1597563),(714,481917598876090382),(746,549489738181656602),(747,9335115465721481019580),(755,211692274780987406),(771,1012672734756945604285812719641),(797,138550679920694),(813,963870382660976690),(816,138555109105784),(818,12885909568),(831,15089887040847405711394),(845,80273610948638),(851,80273610948710),(869,227),(926,414381198463688735),(950,864771402066083904),(959,64080595611984007657504902),(969,1135006073687965820),(971,136903694753961),(990,65289410557456870878118033),(1046,4353724365611158724633),(1110,102261426741275),(1115,124806650757288),(1120,1523835),(1122,16643973226),(1123,16644751479),(1125,16644489335),(1127,123158188458017),(1128,123158188392481),(1133,118211527385238),(1137,67706967134359789363265632),(1140,1368201),(1145,562985691509030944),(1153,16912957563),(1162,123708548317337),(1167,117659958960158),(1169,1135024766056366199),(1172,1121496924475826326),(1180,136347428249630),(1181,136351656632350),(1189,1116998272918937664),(1197,9335174021313803600056),(1210,3800470679781707800623),(1211,481935193277063182),(1212,123157785567328),(1223,216198623187427342),(1224,118211795427475),(1230,138553498763357),(1231,752144571701780511),(1238,6494024117452704669832),(1245,65289669010057027776749704),(1246,136354475204704),(1252,117659959230487),(1257,10201554968),(1263,136352327721024),(1266,136351925076011),(1270,869291496716894365),(1295,123157517099104),(1303,869295894763380881),(1330,819734300642762767),(1334,1013430876196315281),(1341,819754099772031030),(1346,4612167953620597465117),(1347,481939042305957930),(1352,563003285842771994),(1359,4543735173391551892811294102880392),(1362,106114483200145),(1365,4353683833214512390166),(1366,869297544769020057),(1367,55616491349509745386070151),(1381,1013416031648391321),(1382,1008905284121591904),(1386,864791188308623407),(1387,1121520017039089872),(1393,106115422855328),(1400,36876185511338519071940639),(1429,136904835391622),(1445,118211594018951),(1463,972895730301067417),(1468,7969961829224621981831),(1480,5839052830),(1485,139104597278925),(1488,1121502421899804825),(1495,136903694672041),(1496,65288746528717261354746001),(1499,53199119357155448965939336),(1508,563016481593065532),(1513,105563586494497),(1515,851282596369686674),(1523,1139547609419407541),(1524,12214820918),(1532,117269494144196338226946082),(1540,119311374639250),(1544,869291496448458905),(1545,869287647553724561),(1547,106115020071065),(1548,136351925067834),(1561,102258474082319),(1570,118211594076294),(1576,106115422945453),(1581,1008906378531954727),(1588,106114214731921),(1593,117659958960218),(1597,105557411618831),(1599,98967590600734),(1600,837768498281513018),(1601,98967590600794),(1611,121510397894802),(1620,846779545893945483),(1638,1008911882129981473),(1642,54408192786748712834834463),(1643,16912441374),(1671,941344690761965702),(1673,869298643206905886),(1677,1121502422503882782),(1681,1121502422637977753),(1682,896308694488260742),(1690,100059182391311),(1693,292760367212609550),(1697,1135030261869674529),(1713,463901001410535438),(1715,1116991675178483832),(1726,968374535332282392),(1735,100060793004071),(1749,123155504037921),(1750,265738769448386574),(1752,98967590600806),(1766,355810761995763743),(1776,869298093786661009),(1785,562985691509096480),(1806,1121502422235349149),(1819,2064507),(1828,12214788183),(1840,1007694),(1842,139102986395821),(1845,123158188490785),(1846,7986897002),(1852,3948040130970779901981),(1854,1121514517064655001),(1855,136903627448473),(1866,12483518599),(1877,4464404830053416165406),(1884,14362787959),(1885,1007646),(1888,67706967192906584519057504),(1890,16643973198),(1891,16643973150),(1897,864793391291703329),(1905,450657326354883521571874848799),(1914,12483256350),(1915,7969961814929763008662),(1917,16644006008),(1919,869298093987930257),(1928,123155772473377),(1930,869297544030847121),(1938,100065759649816),(1942,85772108308513),(1960,4543737650481146651058823999266847),(1962,14362271834),(1969,105565331054656),(1970,869298643206905946),(1974,968389380955103382),(1977,65289927079803932852248712),(1985,123158188081185),(1996,414381199000559647),(2004,12214788174),(2005,12214788202),(2006,1121514516997619865),(2007,70428083376767420421308561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576334 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x7865528d1b03c1 0x5540b181d30049 0x55470e40258a42 0x3cb46d584911e5a) (w 0x36ac5528521004a 0x274a0b1cf2d0a42 0x3ec38a41d3804a 0x74c010808b02c6)) (q (w 0x1e43854025804a 0x4d413181b482c7 0x1d240af86de83a7 0x55455288e282bf) (w 0x28bc760420b804a 0xdcc11742158706 0x86e0d982ef0042 0xd644bc810f0185))) (q (q (w 0x9401081550436 0x5c07340c38416 0x84061816b001a 0x36453640c384a6) (w 0x39e3a484a702e6 0x39c29c849901b1 0x39e122853881b3 0x10d40f38faf08ad)) (q (w 0x55c39280e704a6 0x554061804d01b2 0x4d2026c02502c6 0x5fc010808b040a) (w 0x58c0268dab02be 0x4ea012c155004a 0x942558539122a 0x31a40de404d82aa)))) (q (q (q (w 0x92061cc17154a 0x1dfa06cc1551826 0x17c107806b11b6 0x3dc5db8095013a) (w 0xe0c05380c70206 0x3040c98014812b 0x53c0318084813b 0x25408280290272)) (q (w 0xe0c173809d014e 0x1a43c94085869a 0x2761c1814f05ce 0x39e1a283490f25) (w 0x4e402980db003d 0x1a40558094803f 0x2741738793003e 0x36404280e70706))) (q (q (w 0x7e0aa80250186 0x104405580530129 0x320c042c069029e 0x2567b2838305ce) (w 0xb9c56683490109 0x7c04a84dd042a 0x554012804d0186 0x9200fc4d701b2)) (q (w 0x20c1c540859dfe 0x2567cc8c808107 0x99c6b38bc903ad 0x25421c84830962) (w 0x2f5c07388b70106 0xd24689816f1eca 0x21418a834d068a 0x940108155003e))))) (q (q (q (q (w 0x7e0aa806501b2 0x7a041c0df155d 0x574566401f84a6 0x3782042c1ef18fe) (w 0x940f1808502aa 0x21204ac04d003e 0x5b4042409d98d2 0x402055c15515c6)) (q (w 0x5545d081f5001e 0x2ac12980210116 0x2541a58d43004a 0x9404e801f009a) (w 0xfc2007c04d003e 0x3e012800f05ce 0x7e012804d056e 0x4c00b80af0e91))) (q (q (w 0xe40054095801a 0x2ca01cc0df041e 0x3c4401280db000e 0x344a003c04d001e) (w 0x3c441a482ed1ea2 0x3a541128064813b 0x7b41c140ab8072 0x5c2057c2ed0212)) (q (w 0x5403680b11a4a 0x1c05980b7015e 0x5340a8804f0156 0x3c788802502aa) (w 0x11d2036c01f009a 0x3c44036816f05da 0x554012804d001e 0x2be07d813c8157)))) (q (q (q (w 0x2cc02f810d0962 0x240c010808b0156 0xe40038337069a 0x3c788806d0692) (w 0x554012801f009a 0x17c04e810880bf 0x1b41a48039000e 0x3c788802502aa)) (q (w 0xea02fc01f009a 0x121201dc4af01be 0x2ba036c4af07ba 0x43413f84b11206) (w 0x1140c282ed03da 0x84045815500da 0x3c04a8f11004a 0x116003805f009a))) (q (q (w 0x114084809d0711 0x134007801f000e 0x2b3202fc155004a 0x1b678882490316) (w 0x11408482ed00be 0x3c0128155000e 0xe2003c01f009a 0x1c0aa801f0492)) (q (w 0xe41a48389004a 0x554788801f000e 0x1e026800f004a 0x2ca01cc24f00d9) (w 0xe4608800b0022 0x9400380c102aa 0x7c026800f1e22 0x7c01c815513da)))))) (q (q (q (q (q (w 0x1e026800f1e22 0x402007cc190201 0xf2c4dd401f817e 0x1ac034811d0016) (w 0xa404b4025801a 0x2342014c155006e 0x1c0aa80290a7a 0xa6003815500fa)) (q (w 0xe6003815500f9 0x14fc0da81450075 0x31c012403b801a 0xdc0d381110216) (w 0xe406f803b11a2 0x9600381550052 0x554012853d1cd5 0x2440a84025800e))) (q (q (w 0x2c062843f0106 0x12c406f80b504a2 0x1ac0aa8037013e 0x2344735800d025e) (w 0x3ac00380250956 0xdc04b80091696 0x34097806b02aa 0x12ac00388d11cd6)) (q (w 0x5ac0bc400b804a 0x2c467802597a6 0x14e2005c00d000e 0x23440f284ab036a) (w 0x34003815502f2 0x2f4a014c00b07c6 0xa401b88cf02d6 0x92014c00d000e)))) (q (q (q (w 0x2de201bc00d000e 0x31c29c81b500ba 0x37c085800d0012 0xa40aa80370956) (w 0xe406485388073 0x37c25580f30216 0xa40048155006e 0x42c06381b88013)) (q (w 0x39ac467802901be 0x1c468800b001a 0x25e2014c00902aa 0x12940dc40379da6) (w 0x234446780290073 0x1c005800d0012 0x2e01c88d08013 0x50a014c16910dd))) (q (q (w 0x18c040814f018a 0xee0e985388073 0x36c7b981831a1d 0x116255800902aa) (w 0x1a6c00c81650ed9 0x12ac0aa803a8033 0x2402280190026 0x1c21a817903ca)) (q (w 0x17e2588226809b 0x1b61eb80090799 0x1c026800b119d 0x2dbc02a808a8017) (w 0x2c6668007119e 0x1b4003804d0112 0x13646581008017 0x233c02ac19d0049))))) (q (q (q (q (w 0x5541cb406d800e 0x81c0b0805080fb 0x358c0154083800e 0x27c04b823900ea) (w 0x14fa03ac06301ea 0xaac09a80830956 0x20e005815500da 0xd7407082050115)) (q (w 0xeac01f80b10123 0x39ac00481350276 0xb3c46784b111a2 0x24201fc00702aa) (w 0x1ef41d640918012 0x36c0608991188a 0x234473580090122 0xb3c00388cf0962))) (q (q (w 0x246005808302aa 0x26a04ac0db01ad 0x29c04081430272 0x1d4045408180c6) (w 0xe204dc15501c2 0xf7404f80970272 0x20404d8485079a 0x103404a806f00c6)) (q (w 0x2401f8091044e 0x12c402888d11cd6 0x55400582cf119e 0x442005c083000e) (w 0xe601e809f03d6 0x55400281191205 0x1b4255800b000e 0x1c00583e9006e)))) (q (q (q (w 0x49406080ba8017 0x2c004806f03b2 0x1c0448e6b119e 0xf40dc808c806f) (w 0xcfc19d80c70022 0x55409a81df0386 0x2c0938089119e 0x2344735803700c6)) (q (w 0xcec0a44037800e 0x9444d6403f818a 0x1bc0938ca880db 0x554034833f0656) (w 0x39ac467800b0012 0x2a034c00711a2 0x94427940818622 0x2240aa812f0107))) (q (q (w 0x233c0348011007a 0x2360038e6b11a2 0x44467803d0105 0x55473588d100d2) (w 0x3845d84083800e 0x44c26b81ac8123 0xf404481550386 0x14204ac8d1119e)) (q (w 0x22c1eb803900ea 0x24404a80c7023a 0xd0c04680830052 0x1a40088081062a) (w 0x49c01f88d1006e 0x55400588cf1cd6 0x47402080070112 0x2340418095018e))))))) (q (q (q (q (q (q (w 0x20418a83430052 0x4401b808911a2 0x233c7358127007e 0x1a40aa800b000e) (w 0xfc008803d00da 0x233c0058155024e 0x1a400388d11cd6 0xa1c0f581ba8053)) (q (w 0xfc0a58015007a 0x1bc09280db0182 0x2c00481550052 0x2244688e6b119e) (w 0x4fa014c069000e 0xf408e801504da 0x49406d80c10f7a 0x1ac037812f0162))) (q (q (w 0x224034802900c6 0x5544678e6b11a2 0x2e0058009000e 0x5544c881870a79) (w 0x56255846d06e2 0x5434d808f08b5 0x24003846d06e2 0x14f200ac00b0956)) (q (w 0x540f28019008a 0x2400381550956 0x2c00380550016 0x2c07680248013) (w 0x5600380090026 0x2c00a807d00f1 0x14f200cc00b086a 0x640f284ab0076)))) (q (q (q (w 0x4c005801500f2 0x1e00381550012 0x38da004c2bf04f9 0x847d5400b81e2) (w 0x2c46040158202 0x6612f80568017 0x404005c0bd0015 0x560058014804b)) (q (w 0xab200cc2c50031 0x4a4080402987d2 0xe67aa8100806f 0x25d414182570045) (w 0x2c3324023838e 0xf6542871e8077 0xfe0cd8199046d 0x832020c0070125))) (q (q (w 0x6da022c41d09de 0xb1c33f8055854a 0x6a44474063808a 0xaaa034c7e9107a) (w 0x39402c406b87d2 0x3e460800e80b3 0x2a1a036c1b90de1 0x23144f280690aba)) (q (w 0x217c444883d0202 0x152c42c40698056 0x4042f98ec5118a 0x1ac026802b0542) (w 0x3e460800f00d2 0x2e2034c23d0259 0x17a037c83f00fe 0xa43f1405f826a))))) (q (q (q (q (w 0xa1435c826e80eb 0x1cf41fe84d90b6a 0x17e4736887107de 0x107420f81011182) (w 0x23040c0407d9182 0x105403f802a8103 0x1f416e8e6d07de 0x1f631c80750102)) (q (w 0x70403a84171115 0x1f8a03ac07d00ea 0x1b2c0d0407d847a 0xbfc26b8081844e) (w 0xe740bd812d00fa 0x2fe203ec8c103f6 0xf144c78289051a 0x48408f836f0abe))) (q (q (w 0xfbc0158c330a2e 0x1d9c3ef88c10fca 0x1fac26e87d70fc6 0x20e460810100fa) (w 0xe64037855b150d 0x222c41f88910056 0x20c1ff82dd00fa 0xab2037c00f00ea)) (q (w 0x1bc42c80759182 0x23040bd803880fb 0x12c477b40839022 0x23e070808d9cfa) (w 0x1de415d80630e12 0x8fc11d8df310aa 0xac03f82031a76 0x1f6c0418861105e)))) (q (q (q (w 0x1bc007807d10b6 0xe6460806f0072 0xaa037c02910cd 0x5ec437831b15e2) (w 0x214c40a87dd1182 0x3c460806910d2 0xe601c806f10ce 0x1a601c88c101f9)) (q (w 0x2304037c2690201 0x20e2b6810080fb 0x3eac7d4837b03b9 0x1b2c09a80ef05ba) (w 0x20c460815b00fa 0xe400788c100d2 0xfb201cc0390236 0x18d400a4069895a))) (q (q (w 0x7c01083d480fb 0x2a41f981c88107 0xc7c1828a910b2a 0x36b42ea8303042e) (w 0x1efc3e784dd1a6a 0x20c08088cb020e 0x80c00f87c70f86 0x20e01080150056)) (q (w 0x84041801f0f81 0x84037407d80fa 0x402037c00b00fa 0x230400f407d819a) (w 0x230400f80ac8107 0x14f2048c06f0042 0x84460843500fa 0x3340fb407d80de)))))) (q (q (q (q (q (w 0x1efc3dd8a6505ba 0x24e04187b30f92 0x24408a802100fa 0x644049407d80de) (w 0x84048811500fa 0x3bd4080406f80de 0x1bc77a801e80fb 0x2465c88130803f)) (q (w 0x1d02003c00707a5 0x7e0378021003e 0xa44130406f85d6 0x25615687fc8127) (w 0x25e6048c97044d 0x9ea04dc1f1000d 0x3c763409d84ae 0x1c11e8050813f))) (q (q (w 0x26e460809a814f 0x3c77a809f0201 0x236172808c801f 0x4b204fc8c1035d) (w 0xb9404f85ff011e 0xe43f887b50ffa 0x3bda047c083003e 0x8a4096809f81c2)) (q (w 0x7c3da82e5175e 0x3ae2054c8c10106 0x40436c85f9022e 0x1f1c38f8319054e) (w 0x73446080830f66 0xc172809e8157 0xb945d7895b04b6 0x23c25e80a90156)))) (q (q (q (w 0x2b5a047c00f0056 0x125c049409f8836 0x7cc0ac841d083e 0x1fd411a84dd0036) (w 0x17e40bd88050246 0x1f44460860500de 0x1c043fb87f10ff2 0xac01c87fd011e)) (q (w 0x144a00dc01f001e 0x1ff400d812d0bfe 0xe43f887f70e02 0x221200dc08f003e) (w 0x1fc42c88ad03ee 0x1be25483390bf2 0x1bc047c1350445 0xac00784a904b6))) (q (q (w 0xc5c175406f8036 0x24e03788c1003e 0x96c00183c30101 0x3c00d806f0126) (w 0x23200dc07d0007 0x23ca037c6f71afa 0x37cc16580630476 0x5ec3af87530e76)) (q (w 0x1d0c3a8801b0bf2 0x1d5c3a5801f0e8a 0x20c3a0802b00de 0x1d5a00dc00f0006) (w 0x6c254808f00ea 0x96a00dc00f0006 0xe001801b0142 0x15200dc147077d))))) (q (q (q (q (w 0x26c0014045808a 0x1442ff825c80ab 0x1540028141199a 0x23040018155000e) (w 0x3ae2001c01f001e 0x25c1cf400f843a 0x22401c874880a3 0x7e001801f0fde)) (q (w 0x3400f804900f5 0xe0018013002e 0xccc001400d85fa 0x5e09380028027) (w 0xa00fc3430005 0x88400140398626 0x15611580028093 0xa037c3410005))) (q (q (w 0x9040014075867e 0x1f612a800280f7 0xa040cae30005 0x9dc001408384e6) (w 0x23e13c80028113 0xa049c28f0005 0xa4c00140979a46 0x28614a80028137)) (q (w 0xa054cc510005 0x2ab400140ab9e2a 0x2c619e8002815f 0xa059c1970005) (w 0x63400140b586c6 0x2e61e78002816f 0xa006c00d0069 0x67c001403583fe)))) (q (q (q (w 0x2fe27280028177 0xa033c0670005 0xb4001402f805e 0x16e02d8002805b) (w 0xa060c2df0005 0xa0400140c385c2 0x31e7328002818b 0xa064c1d50005)) (q (w 0x34c00140cd81e2 0x35e1fb800281a7 0xa032c0650005 0x10c00140d98312) (w 0x35606a80028087 0x9d2001c1670005 0xb040e540db865e 0x34c02840df84ae))) (q (q (w 0x1d5a069c3e9017a 0x38da065c7410196 0x3ae08080e781a6 0x2b2a076c44d0201) (w 0x36c3e740138026 0x36e3da80ad0e3e 0x31ca012c8cb0049 0x3be1008923001a)) (q (w 0x8c2011c02308f1 0x8404a40f18652 0x6fc05f409587d2 0x2cc0fc82e3046e) (w 0x39403386a70072 0x3a47b64039808e 0x175a059c04700cf 0x1bc2c9829d02fa)))))))) (q (q (q (q (q (q (q (w 0x1be17182d91b62 0x1bc01580390165 0x90c375831700fe 0x25413285f90472) (w 0x2a7a01cc02b01fe 0x1a9c00b8053009e 0x19c01080e501c2 0x1bc05f88e90072)) (q (w 0x17e411c82430dd6 0x2541328317008e 0x2fa00bc02b01fe 0x25400b80f9133e) (w 0xfa40c0802b01fe 0x2ebc5f38010802f 0x17e402384a90d4e 0x40402d80d9062e))) (q (q (w 0x4607f83e9002e 0x8ec11f806301e1 0x181c13a4017808a 0x1c3c022801703b6) (w 0x21c43c080e10073 0x11c0468038808f 0x1e04438888b10ce 0x60413283170bf2)) (q (w 0x71201cc3e9012a 0x99418b80690952 0x3fc01580110072 0xa43ab401180d6) (w 0x2ac04240118022 0x2b32014c1551e22 0x1946d5824719aa 0x55406b8029012e)))) (q (q (q (w 0x4413580068073 0x11e17280be8023 0x13e0aa80610071 0xbbc78880af1b55) (w 0xa201cc039009e 0x55406b8f1100c2 0x78404b8daa8053 0x1c12014c1550052)) (q (w 0x8a004cd8f0012 0x87c37e40238782 0x13e555865b0f82 0x1d143da81ab0ff9) (w 0x1ed43fe86010e02 0x84433f804480a7 0xaf40e38ad50bce 0x31ec3fe80530586))) (q (q (w 0x1ed43f88701100a 0x1d143b587f90fee 0x5c4454045919e 0x316c0e3870f10e2) (w 0x1f3a02dc23306d2 0x1f0c3e086fd002e 0x3c94438801680c3 0x16c30081dd143e)) (q (w 0x1fc119803f00c2 0xafc011870e807f 0x87c3e3405b8056 0x6bc02d87c10dfa) (w 0x7e4021405b8056 0x6c40df8357046e 0x20c05080030366 0xa0a001c02b0022))))) (q (q (q (q (w 0x18040e38219013a 0x1b2c3fe8053008a 0x1d143da8701019e 0x5ea021c0110056) (w 0x6414f40458022 0x11602288ca8033 0xafc22640538552 0x3b2030c03f035e)) (q (w 0x740158061019e 0xafc067803e80c3 0x157c00b8dcc807f 0x1f1c2b683ef06de) (w 0x3c9401f87630f86 0x1847d581dd143e 0x3ea401b403f8056 0x233c029803f00c3))) (q (q (w 0x95c027403f8086 0xac0d7805b0002 0x675c89c90402 0x3ae400080090f75) (w 0x10c015803f1392 0x1d7c00b85788003 0x1d5a004c7530e76 0x43a082a90c02)) (q (w 0x9c00c84da802f 0x5c4e4891f0012 0x1bdc3a587510e82 0xac46780430002) (w 0x2602280d10003 0x5e3ff80711009 0x66416829b035d 0xac00b801d006e)))) (q (q (q (w 0xfe004800100f2 0x4d43fa809f12ed 0x1fc43ff8c7b1296 0x10a2021c0110056) (w 0xc74187812b02d6 0x11601582bf0c02 0x1f3c056803d0f7d 0x10c7d480450f92)) (q (w 0x403c8009007e 0xf601d81008013 0xac0d7801913a5 0x6601581af17d2) (w 0xf400c8e6108fd 0x2600482011c92 0x80400d80910eb9 0x1d0437b801101a2))) (q (q (w 0x3c29b40198132 0x24ec48f84a9026a 0x400480110032 0x401981008003) (w 0x440bd89de8013 0x3c19287f2801f 0x1b2c04440198012 0x16b201fc0110037)) (q (w 0x30c0f4805900da 0xaec11c82430142 0x191c1188275016e 0x31c0608315003e) (w 0x26f403d809300ba 0xfc01786cb0172 0x44024802b06aa 0x7c00d88c6803f)))))) (q (q (q (q (q (w 0x233c00880010032 0x119c3fa40098012 0x1b2c05d807b0872 0x35401987f70ffe) (w 0x6600080110012 0x68c018802d0909 0xc5404d80b50182 0x24c15d86170462)) (q (w 0x1fc01786cb0006 0x6e00880bb0056 0x6c36580a30005 0x1fc00480490032) (w 0x233c00880bb0056 0x1b2c06440198002 0x6400080110037 0x6941ec84cc8033))) (q (q (w 0x1b2c03d84390e9e 0x6400880330176 0x7f2004c0010012 0xd403e80b103a2) (w 0x2b5c0b9847b00e6 0x21c02e81750446 0xbc36580b900f6 0x400cc0110092)) (q (w 0x44000801b0012 0x2e6c0bb82268003 0x2600881fb0786 0x9200dc0110329) (w 0xb60008021020e 0x1cc2011c0230055 0x13b4542812b018a 0x7742b68a1f0c02)))) (q (q (q (w 0xb400581af0042 0x2e00080150056 0x8c0d781531115 0x4cc00d82011d72) (w 0x4010802b0016 0x40108061005a 0x31438f400b805a 0x13b40808a850256)) (q (w 0x5601087bf0042 0x543e0801b02b5 0x1eec3e787c90c76 0x401680210016) (w 0x401080ca8017 0x2e016800b19ae 0x198402b835b0899 0x401088cb0202))) (q (q (w 0x5431d81ae802b 0x2c465802b005a 0xb401b80010042 0x4010800b1196) (w 0xb400588cb0132 0xa2000c0010042 0xa8c119400b8072 0x3d8c0804015931e)) (q (w 0x1542588c088037 0x9c13d839f0426 0x8e008808f0002 0x3ea2014c6cb01d5) (w 0x4aa016c7311cf2 0x3ea4276851704e2 0x13740008011026a 0xb4017c0750ada))))) (q (q (q (q (w 0x15b40ee86011b62 0x39fc0148fab143e 0x8c008808f0002 0x11fc00b40298d96) (w 0x8c014801781de 0x142011c6cb01ce 0x4413d805500be 0xbc77140298002)) (q (w 0x29ec75c87bf0f76 0x1f3c00e8eb91cfe 0x1f24365808f0052 0x4400080230f82) (w 0x26401383be803b 0x743a087570c02 0x2f406f8056803b 0x232c01e40239df6))) (q (q (w 0x8c0804027803a 0x8e00e88cb004e 0x232c0118be905d5 0x95c7554023803a) (w 0xa7c3a0802b00ae 0x1d743a089390e8a 0x1fca00ec01d0046 0xbac40185f5001e)) (q (w 0x231a007c03f0066 0xbac01f800f003e 0xa007c01d0066 0x2ec03f800105ca) (w 0x74008800f0056 0x417480728007 0xc46380110092 0x7401982eb001e)))) (q (q (q (w 0x1d3c00681008007 0x3eb401f874d01aa 0x4401980490002 0x3b1c14f875c801b) (w 0xc3a2800d0066 0x18cc1af4003803a 0x180c17580031f06 0x1e00180070116)) (q (w 0xc0038033014d 0x8040e78efa8007 0x38c1048be901a6 0xc01586cb0076) (w 0x962003cebb1c6e 0x2600180070012 0x1c0088117002d 0x3600180010012))) (q (q (w 0x36a007c0070035 0x4ac03b8243002a 0xc006800f0202 0x32c0158009000e) (w 0x7340024007800e 0xc0008011000e 0x4dc06e8b2a800b 0x1240008929008e)) (q (w 0x6421840078022 0xc00280070066 0x840bd80248007 0x160018011019a) (w 0x3ae424481f30149 0x2a405b8e7f0f2e 0x25c178808f133a 0x1b2c00280210002))))))) (q (q (w 0x8402680110006 0x1e0028e370006 0x1c00580210081 0x160028e370006) (w 0x7340258081016d 0xc0028013031e 0xe1cd80018002 0x17e4300807b0f71)) (q (w 0xe00086cb0006 0x6ba002c58f0001 0x14404881b0006 0xac00087490002) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h95 h109 h119 h120 h123 h125 h128 h143
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u120 (R u119 Z2834 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2837 119) 120) 127)
  have u103 := (R u127 (R u120 (R u119 Z2840 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2841 119) 120) 127)
  have u133 := (R Z3363 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2576334 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4076,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1037,(R u34 Z1916 34),(R u63 Z3036 63)⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),Z4151,(R (R (R Z350 u79 79) u87 87) u103 103),(R (R (R Z350 u79 79) u87 87) u103 103)⟩,Z1288,(R Z2218 u111 111),Z3488⟩,⟨Z604,(R Z1470 u157 157),Z2374,Z3925⟩,⟨Z815,Z1649,(R (R Z2721 u55 55) u181 181),(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4097,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1109 82),Z2018,(R (R Z3122 u123 123) u128 128)⟩,⟨Z406,Z1341,Z2250,Z3637⟩,⟨Z633,Z1508,Z2435,Z3945⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1723 34),(R u120 (R u119 Z2891 119) 120),(R Z4023 u87 87)⟩⟩,⟨⟨⟨Z186,(R Z4114 u109 109),Z186,Z186⟩,Z1188,Z2083,(R Z3201 u190 190)⟩,⟨Z486,Z1401,Z2270,Z3848⟩,⟨Z713,Z1535,Z2488,(R Z3964 u79 79)⟩,⟨Z922,Z1763,Z2948,Z4041⟩⟩,⟨⟨⟨Z262,(R Z4132 u109 109),Z262,Z262⟩,Z1251,(R u98 Z2148 98),(R u63 Z3239 63)⟩,⟨Z548,Z1428,Z2335,(R Z3906 u103 103)⟩,⟨Z783,(R u63 Z1566 63),(R (R Z2615 u55 55) u179 179),(R Z3982 u87 87)⟩,⟨(R u18 Z985 18),(R u98 Z1837 98),Z2997,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4080 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1057,(R u98 Z1943 98),Z3087⟩,⟨⟨Z366,(R Z4156 u115 115),Z366,Z366⟩,(R u18 Z1299 18),Z2223,Z3495⟩,⟨Z612,Z1481,(R Z2378 u109 109),(R Z3930 u109 109)⟩,⟨Z819,(R (R Z1656 u95 95) u128 128),Z2753,Z4011⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4101,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1119 82),(R u120 Z2051 120),(R u63 Z3127 63)⟩,⟨(R u1 Z426 1),(R Z1366 u155 155),Z2255,Z3670⟩,⟨(R (R Z666 u79 79) u109 109),Z1513,(R Z2458 u176 176),Z3950⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1732 98),(R u120 Z2898 120),(R (R Z4028 u87 87) u115 115)⟩⟩,⟨⟨⟨Z194,(R Z4118 u115 115),Z194,Z194⟩,(R u120 Z1223 120),Z2106,Z3222⟩,⟨(R Z510 u66 66),Z1410,Z2282,Z3868⟩,⟨Z718,Z1540,(R u34 (R u18 Z2557 18) 34),(R Z3968 u79 79)⟩,⟨Z936,Z1769,(R Z2963 u125 125),(R Z4045 u117 117)⟩⟩,⟨⟨⟨Z287,(R Z4136 u117 117),Z287,Z287⟩,Z1262,(R u98 Z2160 98),(R (R u63 (R Z3247 u55 55) 63) u191 191)⟩,⟨(R Z560 u79 79),Z1433,Z2339,Z3911⟩,⟨Z787,(R u63 Z1572 63),Z2647,Z3986⟩,⟨(R u82 Z1000 82),(R u98 Z1841 98),Z3013,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4084 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1077 18),Z1955,(R Z3096 u188 188)⟩,⟨⟨Z395,(R Z4161 u117 117),Z395,Z395⟩,(R u82 Z1316 82),Z2231,Z3553⟩,⟨Z616,(R (R Z1497 u95 95) u125 125),(R u63 Z2388 63),(R Z3935 u117 117)⟩,⟨Z823,(R u34 (R u1 Z1666 1) 34),(R u120 Z2793 120),Z4015⟩⟩,⟨⟨⟨Z146,(R Z4105 u103 103),Z146,Z146⟩,(R (R Z1151 u55 55) u151 151),Z2055,(R u63 Z3137 63)⟩,⟨(R u65 Z446 65),(R Z1388 u95 95),Z2259,Z3756⟩,⟨Z671,Z1525,Z2474,(R Z3955 u115 115)⟩,⟨(R u82 Z906 82),(R u98 Z1739 98),Z2919,(R Z4033 u87 87)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4123,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u120 Z1227 120),(R Z2116 u109 109),(R (R Z3226 u125 125) u128 128)⟩,⟨Z519,Z1414,(R Z2299 u173 173),Z3896⟩,⟨Z723,Z1546,(R u98 (R u82 Z2583 82) 98),(R Z3972 u79 79)⟩,⟨Z951,(R u34 Z1802 34),Z2972,Z4050⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4141 u115 115),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1273,(R Z2191 u171 171),(R u63 Z3270 63)⟩,⟨(R Z588 u140 140),Z1439,Z2344,Z3916⟩,⟨Z791,(R Z1627 u160 160),(R Z2673 u56 56),(R Z3993 u103 103)⟩,⟨(R u82 Z1010 82),Z1868,(R u63 Z3019 63),(R Z4067 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4091 u115 115),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1094 18),(R (R Z1984 u55 55) u167 167),Z3117⟩,⟨Z402,(R u82 Z1325 82),Z2239,Z3602⟩,⟨Z622,Z1503,(R u63 Z2398 63),(R Z3940 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R u65 Z1692 65) 98),(R Z2804 u117 117),(R Z4019 u87 87)⟩⟩,⟨⟨⟨Z175,(R (R Z4109 u103 103) u117 117),Z175,Z175⟩,Z1182,Z2064,Z3177⟩,⟨(R u65 Z452 65),(R (R Z1393 u95 95) u123 123),Z2266,Z3813⟩,⟨(R Z695 u142 142),Z1530,(R (R Z2484 u111 111) u128 128),Z3960⟩,⟨(R u82 Z912 82),Z1746,(R Z2933 u185 185),Z4037⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4127 u109 109) u115 115),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1236,(R u34 Z2126 34),(R u63 Z3233 63)⟩,⟨Z541,Z1424,Z2330,Z3901⟩,⟨Z779,(R u63 Z1557 63),Z2604,(R (R Z3976 u79 79) u117 117)⟩,⟨(R u18 Z971 18),(R u98 Z1827 98),Z2990,Z4054⟩⟩,⟨⟨⟨Z309,Z4147,Z309,Z309⟩,Z1282,(R Z2196 u171 171),Z3317⟩,⟨Z597,Z1444,Z2368,Z3921⟩,⟨Z795,(R Z1631 u160 160),Z2693,(R Z3997 u109 109)⟩,⟨Z1023,(R (R (R Z1904 u103 103) u109 109) u117 117),(R u63 Z3029 63),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4077,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1038,(R u34 Z1917 34),(R u63 Z3037 63)⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),Z4152,(R (R (R Z351 u79 79) u87 87) u103 103),(R (R (R Z351 u79 79) u87 87) u103 103)⟩,(R u18 Z1290 18),(R (R Z2219 u111 111) u123 123),Z3489⟩,⟨Z605,(R Z1471 u157 157),Z2375,Z3927⟩,⟨Z816,(R Z1653 u95 95),(R (R Z2722 u55 55) u181 181),(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4098,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1113 82),Z2020,(R Z3123 u128 128)⟩,⟨(R u1 Z414 1),Z1350,Z2252,Z3639⟩,⟨Z634,Z1509,Z2449,Z3946⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R Z1729 u2 2) 34),(R u120 (R u119 Z2892 119) 120),(R (R Z4024 u87 87) u109 109)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4115,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1190,Z2088,(R Z3202 u190 190)⟩,⟨Z489,Z1402,Z2271,Z3849⟩,⟨Z714,Z1536,Z2499,(R Z3965 u79 79)⟩,⟨Z924,Z1764,(R (R Z2959 u123 123) u125 125),Z4042⟩⟩,⟨⟨⟨Z275,Z4133,Z275,Z275⟩,Z1254,(R u98 Z2151 98),(R u63 Z3240 63)⟩,⟨Z554,Z1429,Z2336,Z3907⟩,⟨Z784,(R u63 Z1568 63),(R (R Z2616 u55 55) u179 179),Z3983⟩,⟨(R u82 Z997 82),(R u98 Z1838 98),Z2998,(R Z4059 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4081,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1071 u87 87) u117 117),(R u98 Z1944 98),(R Z3093 u188 188)⟩,⟨⟨Z382,(R Z4157 u115 115),Z382,Z382⟩,(R u18 Z1303 18),Z2226,Z3496⟩,⟨Z613,Z1490,(R Z2379 u109 109),Z3931⟩,⟨Z820,(R (R Z1657 u95 95) u128 128),Z2762,Z4012⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4102,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1120 82),Z2052,(R u63 Z3128 63)⟩,⟨(R u65 Z437 65),(R Z1367 u155 155),Z2256,Z3697⟩,⟨(R (R Z667 u79 79) u109 109),Z1514,(R Z2459 u176 176),(R Z3951 u109 109)⟩,⟨(R u82 Z901 82),(R u98 Z1735 98),(R u120 Z2901 120),(R (R Z4029 u87 87) u117 117)⟩⟩,⟨⟨⟨(R Z218 u133 133),(R Z4119 u117 117),(R Z218 u133 133),(R Z218 u133 133)⟩,(R u120 Z1224 120),(R Z2111 u109 109),Z3223⟩,⟨Z512,Z1411,Z2293,Z3890⟩,⟨Z719,Z1541,(R u34 (R u18 Z2560 18) 34),(R (R Z3969 u79 79) u103 103)⟩,⟨Z937,Z1781,(R (R Z2964 u123 123) u125 125),Z4047⟩⟩,⟨⟨⟨Z288,Z4138,Z288,Z288⟩,Z1265,(R u98 Z2161 98),(R u63 Z3265 63)⟩,⟨(R Z564 u79 79),Z1436,Z2341,(R Z3912 u115 115)⟩,⟨Z788,(R u63 Z1573 63),Z2655,Z3987⟩,⟨(R u82 Z1007 82),Z1850,Z3015,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4085,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1081 18),(R (R Z1979 u55 55) u167 167),Z3111⟩,⟨⟨Z399,Z4165,Z399,Z399⟩,(R u82 Z1319 82),Z2232,Z3559⟩,⟨Z617,(R (R Z1499 u95 95) u125 125),(R u63 Z2392 63),Z3937⟩,⟨(R Z824 u79 79),(R u34 (R u1 Z1668 1) 34),(R u120 Z2794 120),Z4016⟩⟩,⟨⟨⟨Z158,(R Z4106 u103 103),Z158,Z158⟩,(R (R Z1153 u55 55) u151 151),(R u120 Z2056 120),(R u63 Z3138 63)⟩,⟨(R u65 Z447 65),(R (R Z1389 u95 95) u123 123),Z2261,Z3794⟩,⟨(R Z692 u142 142),Z1527,Z2476,(R Z3956 u117 117)⟩,⟨(R u82 Z907 82),(R u98 Z1740 98),Z2922,Z4034⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4124 u109 109),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u120 Z1228 120),Z2117,(R (R Z3227 u125 125) u128 128)⟩,⟨Z522,Z1418,(R Z2300 u173 173),(R Z3897 u79 79)⟩,⟨Z726,Z1548,(R u98 (R u82 Z2586 82) 98),(R Z3973 u79 79)⟩,⟨(R (R Z966 u87 87) u115 115),(R u34 Z1810 34),Z2977,Z4051⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z4142 u115 115),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1274,(R Z2192 u171 171),(R u63 Z3271 63)⟩,⟨(R Z590 u140 140),Z1440,Z2345,Z3917⟩,⟨Z792,(R Z1628 u160 160),(R u120 Z2690 120),(R Z3994 u103 103)⟩,⟨(R u82 Z1011 82),Z1872,(R u63 Z3023 63),Z4068⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4092 u115 115),Z88,Z88⟩,(R u18 Z1095 18),Z2011,(R (R Z3118 u123 123) u128 128)⟩,⟨Z403,(R u82 Z1328 82),Z2241,Z3613⟩,⟨Z625,Z1504,(R u63 Z2399 63),Z3942⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u65 Z1694 65) 98),(R u120 (R u119 Z2886 119) 120),(R Z4020 u87 87)⟩⟩,⟨⟨⟨Z176,(R Z4111 u103 103),Z176,Z176⟩,Z1184,Z2065,(R Z3198 u190 190)⟩,⟨Z455,Z1394,Z2267,Z3816⟩,⟨Z701,Z1532,(R (R Z2485 u111 111) u128 128),(R Z3961 u79 79)⟩,⟨(R u82 Z914 82),Z1751,(R Z2934 u185 185),(R Z4038 u103 103)⟩⟩,⟨⟨⟨Z244,(R (R Z4128 u109 109) u117 117),Z244,Z244⟩,Z1239,(R u34 Z2131 34),(R u63 Z3235 63)⟩,⟨Z542,Z1425,Z2331,Z3902⟩,⟨Z780,(R u63 Z1560 63),Z2608,(R Z3978 u79 79)⟩,⟨(R u18 Z972 18),(R u98 Z1828 98),Z2992,(R Z4055 u109 109)⟩⟩,⟨⟨⟨Z310,Z4148,Z310,Z310⟩,Z1283,Z2200,Z3318⟩,⟨Z598,Z1446,Z2369,(R Z3922 u87 87)⟩,⟨Z796,Z1643,(R Z2697 u115 115),(R Z3998 u109 109)⟩,⟨Z1025,Z1905,(R u63 Z3030 63),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4078,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1039,(R u34 Z1922 34),Z3071⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),(R (R Z4153 u115 115) u117 117),(R (R (R Z352 u79 79) u87 87) u103 103),(R (R (R Z352 u79 79) u87 87) u103 103)⟩,(R u18 Z1293 18),(R (R Z2221 u111 111) u123 123),Z3491⟩,⟨Z607,(R Z1473 u157 157),(R Z2376 u109 109),(R Z3928 u103 103)⟩,⟨Z817,(R (R Z1654 u95 95) u128 128),(R (R Z2724 u55 55) u181 181),(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4099,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1114 82),Z2026,(R u63 Z3125 63)⟩,⟨(R u1 Z415 1),(R Z1363 u155 155),Z2253,Z3641⟩,⟨Z650,Z1510,(R Z2456 u176 176),Z3948⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1730 98),(R u120 (R u119 Z2895 119) 120),(R Z4025 u87 87)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4116,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1208 u56 56),Z2093,Z3220⟩,⟨Z497,Z1404,Z2273,Z3854⟩,⟨Z715,Z1538,(R (R Z2537 u115 115) u117 117),(R Z3966 u79 79)⟩,⟨Z934,Z1765,(R (R Z2960 u123 123) u125 125),Z4043⟩⟩,⟨⟨⟨Z276,Z4134,Z276,Z276⟩,Z1259,(R u98 Z2154 98),(R u63 Z3243 63)⟩,⟨Z558,Z1430,Z2337,(R Z3908 u109 109)⟩,⟨Z785,(R u63 Z1569 63),(R (R Z2619 u55 55) u179 179),Z3984⟩,⟨(R u82 Z998 82),(R u98 Z1839 98),Z3003,(R Z4060 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4082,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1072 u87 87) u117 117),(R u98 Z1948 98),(R Z3094 u188 188)⟩,⟨⟨Z389,(R Z4159 u117 117),Z389,Z389⟩,(R u18 Z1305 18),Z2229,Z3500⟩,⟨Z614,(R (R Z1495 u95 95) u125 125),(R Z2380 u109 109),Z3933⟩,⟨Z821,Z1659,(R Z2776 u56 56),Z4013⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4103 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1121 82),(R u120 Z2053 120),(R u63 Z3135 63)⟩,⟨(R u65 Z440 65),Z1370,Z2257,Z3703⟩,⟨(R (R Z668 u79 79) u109 109),Z1515,(R Z2460 u176 176),Z3952⟩,⟨(R u82 Z902 82),(R u98 Z1736 98),(R (R u120 Z2911 120) u128 128),(R Z4031 u87 87)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4121,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1225,(R Z2112 u109 109),(R (R Z3224 u125 125) u128 128)⟩,⟨Z513,Z1412,(R Z2297 u173 173),Z3891⟩,⟨Z720,Z1542,(R u34 (R u18 Z2561 18) 34),(R Z3970 u79 79)⟩,⟨Z940,(R (R Z1795 u103 103) u115 115),Z2965,Z4048⟩⟩,⟨⟨⟨Z293,Z4139,Z293,Z293⟩,Z1267,Z2170,(R u63 Z3267 63)⟩,⟨Z565,Z1437,Z2342,(R Z3913 u117 117)⟩,⟨Z789,Z1606,Z2656,Z3988⟩,⟨(R u82 Z1008 82),Z1854,Z3016,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4086,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1083 18),(R (R Z1982 u55 55) u167 167),Z3112⟩,⟨⟨Z400,Z4166,Z400,Z400⟩,(R u82 Z1322 82),Z2233,Z3561⟩,⟨Z618,Z1500,(R u63 Z2394 63),Z3938⟩,⟨(R Z825 u79 79),(R u34 (R u1 Z1669 1) 34),(R u120 Z2795 120),(R Z4017 u87 87)⟩⟩,⟨⟨⟨Z159,(R Z4107 u103 103),Z159,Z159⟩,(R (R Z1154 u55 55) u151 151),(R u120 Z2057 120),(R u63 Z3139 63)⟩,⟨(R u65 Z449 65),(R (R Z1390 u95 95) u123 123),Z2262,Z3800⟩,⟨(R Z693 u142 142),Z1528,Z2479,Z3958⟩,⟨(R u82 Z909 82),(R u98 Z1742 98),Z2926,Z4035⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4125 u109 109),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1229 u87 87),(R u34 Z2119 34),(R Z3229 u128 128)⟩,⟨Z524,Z1421,(R Z2302 u173 173),Z3899⟩,⟨Z777,Z1551,(R u98 (R u82 Z2587 82) 98),(R Z3974 u79 79)⟩,⟨(R (R Z969 u87 87) u115 115),(R u34 Z1813 34),Z2978,Z4052⟩⟩,⟨⟨⟨Z300,(R Z4143 u117 117),Z300,Z300⟩,Z1277,(R Z2193 u171 171),(R u63 Z3274 63)⟩,⟨Z593,Z1441,Z2348,Z3918⟩,⟨Z793,(R Z1629 u160 160),(R u120 Z2691 120),Z3995⟩,⟨(R u82 Z1012 82),Z1875,(R u63 Z3024 63),(R Z4069 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4093 u117 117),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1103 82),Z2013,(R (R Z3119 u123 123) u128 128)⟩,⟨Z404,(R u82 Z1329 82),Z2242,Z3632⟩,⟨Z628,Z1506,(R u63 Z2401 63),(R Z3943 u87 87)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u65 Z1695 65) 98),(R u120 (R u119 Z2888 119) 120),(R Z4021 u87 87)⟩⟩,⟨⟨⟨Z184,(R Z4112 u103 103),Z184,Z184⟩,Z1185,Z2076,(R Z3199 u190 190)⟩,⟨Z460,Z1397,Z2268,Z3817⟩,⟨Z704,Z1533,(R (R Z2486 u111 111) u128 128),(R Z3962 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1752,(R Z2935 u185 185),Z4039⟩⟩,⟨⟨⟨Z249,(R Z4130 u109 109),Z249,Z249⟩,Z1247,(R u34 Z2137 34),(R u63 Z3236 63)⟩,⟨Z546,Z1426,Z2332,Z3903⟩,⟨Z781,(R u63 Z1562 63),Z2609,(R Z3979 u79 79)⟩,⟨(R u18 Z981 18),(R u98 Z1829 98),Z2994,Z4056⟩⟩,⟨⟨⟨Z319,Z4149,Z319,Z319⟩,Z1285,Z2211,Z3324⟩,⟨Z599,Z1447,Z2370,Z3923⟩,⟨Z797,Z1644,Z2710,Z4000⟩,⟨Z1027,(R u34 Z1910 34),(R u63 Z3031 63),(R Z4073 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4079 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1043,(R u98 Z1942 98),Z3081⟩,⟨⟨Z353,(R Z4155 u115 115),Z353,Z353⟩,(R u18 Z1297 18),(R (R Z2222 u111 111) u123 123),Z3493⟩,⟨Z609,Z1478,(R Z2377 u109 109),Z3929⟩,⟨Z818,(R (R Z1655 u95 95) u128 128),(R (R Z2726 u55 55) u181 181),(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4100,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1115 82),Z2029,(R u63 Z3126 63)⟩,⟨(R u1 Z421 1),(R Z1364 u155 155),Z2254,Z3649⟩,⟨Z652,Z1512,(R Z2457 u176 176),(R Z3949 u103 103)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1731 98),(R u120 Z2897 120),(R Z4027 u87 87)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4117,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1222,Z2094,Z3221⟩,⟨Z498,Z1406,Z2275,Z3866⟩,⟨Z717,Z1539,(R u34 (R u18 Z2551 18) 34),(R Z3967 u79 79)⟩,⟨Z935,Z1766,(R (R Z2961 u123 123) u125 125),(R Z4044 u115 115)⟩⟩,⟨⟨⟨Z283,(R Z4135 u115 115),Z283,Z283⟩,Z1260,(R u98 Z2157 98),(R u63 Z3246 63)⟩,⟨(R Z559 u79 79),Z1432,Z2338,Z3909⟩,⟨Z786,(R u63 Z1571 63),(R (R Z2620 u55 55) u179 179),Z3985⟩,⟨(R u82 Z999 82),(R u98 Z1840 98),Z3004,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4083 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1076,(R u98 Z1949 98),(R Z3095 u188 188)⟩,⟨⟨Z391,(R Z4160 u117 117),Z391,Z391⟩,(R u18 Z1306 18),Z2230,Z3547⟩,⟨Z615,(R (R Z1496 u95 95) u125 125),(R u63 Z2385 63),(R Z3934 u115 115)⟩,⟨Z822,(R u34 (R u1 Z1663 1) 34),(R Z2779 u56 56),Z4014⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4104 u103 103) u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1126,(R u120 Z2054 120),(R u63 Z3136 63)⟩,⟨(R u65 Z443 65),Z1381,Z2258,Z3729⟩,⟨(R (R Z670 u79 79) u109 109),Z1516,Z2472,Z3954⟩,⟨(R u82 Z903 82),(R u98 Z1737 98),Z2912,(R Z4032 u87 87)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4122,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u120 Z1226 120),(R Z2115 u109 109),(R (R Z3225 u125 125) u128 128)⟩,⟨Z518,Z1413,(R Z2298 u173 173),Z3895⟩,⟨Z721,Z1545,(R u98 (R u82 Z2577 82) 98),(R (R Z3971 u79 79) u109 109)⟩,⟨Z941,Z1799,Z2966,Z4049⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4140,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1268,Z2173,(R u63 Z3268 63)⟩,⟨(R Z587 u140 140),Z1438,Z2343,Z3915⟩,⟨Z790,Z1617,(R Z2670 u56 56),Z3992⟩,⟨(R u82 Z1009 82),Z1866,Z3017,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4090,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1087 18),(R (R Z1983 u55 55) u167 167),Z3113⟩,⟨⟨Z401,Z4167,Z401,Z401⟩,(R u82 Z1323 82),Z2236,Z3582⟩,⟨Z621,Z1501,(R u63 Z2396 63),Z3939⟩,⟨(R Z826 u79 79),(R u98 (R u65 Z1689 65) 98),Z2799,(R Z4018 u87 87)⟩⟩,⟨⟨⟨Z172,(R (R Z4108 u103 103) u115 115),Z172,Z172⟩,(R (R Z1155 u55 55) u151 151),(R Z2059 u103 103),(R u63 Z3140 63)⟩,⟨(R u65 Z450 65),(R (R Z1392 u95 95) u123 123),Z2265,Z3810⟩,⟨(R Z694 u142 142),Z1529,(R (R Z2482 u111 111) u128 128),Z3959⟩,⟨(R u82 Z910 82),(R u98 (R Z1745 u66 66) 98),Z2932,Z4036⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4126 u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1235,(R u34 Z2125 34),(R u63 Z3232 63)⟩,⟨Z531,Z1423,Z2329,(R Z3900 u87 87)⟩,⟨Z778,Z1552,Z2598,(R (R Z3975 u79 79) u115 115)⟩,⟨Z970,(R u98 Z1826 98),Z2989,(R Z4053 u103 103)⟩⟩,⟨⟨⟨Z308,(R Z4144 u117 117),Z308,Z308⟩,Z1280,(R Z2195 u171 171),(R Z3290 u56 56)⟩,⟨Z594,Z1442,Z2367,(R Z3919 u79 79)⟩,⟨Z794,(R Z1630 u160 160),(R u120 Z2692 120),Z3996⟩,⟨Z1021,(R (R (R Z1899 u103 103) u109 109) u117 117),(R u63 Z3025 63),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4094 u117 117),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1107 82),Z2016,(R (R Z3120 u123 123) u128 128)⟩,⟨Z405,(R u82 Z1332 82),Z2247,Z3635⟩,⟨Z631,Z1507,(R u63 Z2402 63),Z3944⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1719 34),(R u120 (R u119 Z2889 119) 120),(R (R Z4022 u87 87) u103 103)⟩⟩,⟨⟨⟨Z185,(R Z4113 u103 103),Z185,Z185⟩,Z1187,Z2077,(R Z3200 u190 190)⟩,⟨Z472,Z1400,Z2269,Z3823⟩,⟨Z707,Z1534,(R Z2487 u128 128),(R (R Z3963 u79 79) u87 87)⟩,⟨Z917,Z1754,(R Z2938 u185 185),(R Z4040 u109 109)⟩⟩,⟨⟨⟨Z261,(R Z4131 u109 109),Z261,Z261⟩,Z1248,(R u98 Z2145 98),(R u63 Z3237 63)⟩,⟨Z547,Z1427,Z2333,Z3905⟩,⟨Z782,(R u63 Z1563 63),Z2614,(R Z3980 u79 79)⟩,⟨(R u18 Z983 18),(R u98 Z1836 98),Z2995,Z4057⟩⟩,⟨⟨⟨Z320,Z4150,Z320,Z320⟩,Z1286,(R (R Z2217 u111 111) u123 123),Z3328⟩,⟨Z601,(R Z1469 u157 157),Z2371,Z3924⟩,⟨Z814,Z1646,Z2719,Z4004⟩,⟨Z1032,(R u34 Z1911 34),(R u63 Z3035 63),(R Z4074 u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
