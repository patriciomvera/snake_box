import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2457765 : Store4 := (node (node (node (node (node (lf 90119) (lf 1116994424494424216) (lf 860261) (lf 3473785)) (node (lf 14429659287) (lf 5436416071) (lf 7315726417) (lf 128653464518686)) (node (lf 87971601760398) (lf 1522279351851835458) (lf 141304224719085) (lf 133054732320846)) (node (lf 96218744414351) (lf 136903761928345) (lf 3408193) (lf 96218744414351))) (node (node (lf 42333143932939) (lf 4094124085) (lf 1071984270166999206) (lf 1179715)) (node (lf 119309428072601) (lf 43435877294091) (lf 1099011914909499570) (lf 12483674170)) (node (lf 88521357598865) (lf 7852499029) (lf 2097390) (lf 136354475212896)) (node (lf 16308936883) (lf 53332555767837) (lf 3342667) (lf 16308936883))) (node (node (lf 114908697059469) (lf 1135011022027194524) (lf 7315742795) (lf 123155503644696)) (node (lf 12550643867) (lf 15906480331) (lf 9298262528114529304756) (lf 123157516910646)) (node (lf 1876141) (lf 118761685926086) (lf 3383707) (lf 136355146301546)) (node (lf 12416622741) (lf 139103322218701) (lf 3318163) (lf 12416622741))) (node (node (lf 1728691) (lf 125358554317000) (lf 1941613) (lf 126454307012636)) (node (lf 6936696433977169445004) (lf 53331750412365) (lf 1121530463204868280) (lf 133053390143546)) (node (lf 15637881001) (lf 66526963769369) (lf 3326245) (lf 15637881001)) (node (lf 1515577) (lf 141302345441489) (lf 3539303) (lf 1515577)))) (node (node (node (lf 2617368583) (lf 3959840795) (lf 1908965) (lf 3219847)) (node (lf 12282224791) (lf 14027399367) (lf 1990771) (lf 1425443)) (node (lf 2214846493) (lf 1745107) (lf 141304224653501) (lf 14362124374)) (node (lf 1071952929991475342) (lf 9150593986187708924056) (lf 3522881) (lf 1071952929991475342))) (node (node (lf 112161729937549) (lf 8389107765) (lf 1908841) (lf 15704653930)) (node (lf 7969822186296669536392) (lf 15772262603) (lf 66528306159669) (lf 15033811040)) (node (lf 123705863938201) (lf 14832836821) (lf 141304157634784) (lf 15705350250)) (node (lf 16308986035) (lf 12839492372788570325020) (lf 3457359) (lf 16308986035))) (node (node (lf 936828446616682632) (lf 581699) (lf 130307900334283) (lf 133051108442136)) (node (lf 1532059) (lf 15906611405) (lf 1693419988130267192) (lf 128655075131446)) (node (lf 56628540137479) (lf 118211594469526) (lf 3391773) (lf 138555109113976)) (node (lf 1499191) (lf 9298167940976408625308) (lf 3473761) (lf 1499191))) (node (node (lf 14295441557) (lf 56630687948871) (lf 139104127639725) (lf 138548935098396)) (node (lf 8117414155484147122316) (lf 6510223437) (lf 1024059) (lf 14362001475)) (node (lf 129204361732267) (lf 123709622509769) (lf 3277107) (lf 129204361732267)) (node (lf 66524279136281) (lf 1153045214430625952) (lf 3342701) (lf 66524279136281)))) (node (node (node (lf 92919001391241) (lf 103916399583387) (lf 1612345848116297798) (lf 3416479)) (node (lf 1253401) (lf 14564335817) (lf 64329148424243) (lf 15033172003)) (node (lf 6509830175) (lf 16309215443) (lf 139104664395965) (lf 133055269191766)) (node (lf 1466419) (lf 14161633435) (lf 3260741) (lf 1466419))) (node (node (lf 43432789794823) (lf 139100906021045) (lf 13282196222757368004680) (lf 85772107743256)) (node (lf 17044376608779) (lf 6241755211) (lf 139104933028083) (lf 15704899690)) (node (lf 1008894837687255184) (lf 9003002018649834406036) (lf 3285391) (lf 16644874360)) (node (lf 3825639445) (lf 15101304989) (lf 3293523) (lf 3825639445))) (node (node (lf 1269909) (lf 696397) (lf 131407411962027) (lf 11678220316)) (node (lf 85837127663781805736280084) (lf 1504246261309063182) (lf 141303956283577) (lf 12482797626)) (node (lf 127005338443943) (lf 48934106603545) (lf 3440927) (lf 127005338443943)) (node (lf 1396146674501730326) (lf 1585320401323098192) (lf 3162467) (lf 1396146674501730326))) (node (node (lf 30238650343447) (lf 118211393167559) (lf 1135037413527748780) (lf 102265185058846)) (node (lf 1288047087694594070) (lf 123709085573321) (lf 1702428836518248506) (lf 16241279043)) (node (lf 128654538801323) (lf 119311441666201) (lf 3473719) (lf 128654538801323)) (node (lf 136901614297269) (lf 106993846205060452603936802) (lf 3482023) (lf 136901614297269)))) (node (node (node (lf 109962438246537) (lf 103366643761306) (lf 128108608643239) (lf 10604380190)) (node (lf 119307817394327) (lf 15638012041) (lf 133605898215603) (lf 16241279011)) (node (lf 6509830169) (lf 7852433491) (lf 1153060609204125884) (lf 15369764960)) (node (lf 11289920815357093109794) (lf 120960373571738) (lf 3342663) (lf 11289920815357093109794))) (node (node (lf 113811198713999) (lf 139100905971869) (lf 1049465172316979368) (lf 102264782405656)) (node (lf 102815008792731) (lf 7315628109) (lf 139104664576181) (lf 102266795671606)) (node (lf 160535408967714) (lf 1540279456911474710) (lf 3449251) (lf 133056342933606)) (node (lf 12416622771) (lf 14832738461) (lf 3473751) (lf 12416622771))) (node (node (lf 1466519) (lf 1876169) (lf 1071986469458690218) (lf 113260167282716)) (node (lf 121506840682645) (lf 1071971074416656526) (lf 141303956185305) (lf 12483076154)) (node (lf 126455515512999) (lf 66526426882121) (lf 3178789) (lf 126455515512999)) (node (lf 101167352135846) (lf 12986944727638820388896) (lf 3359079) (lf 101167352135846))) (node (node (lf 47830836371463) (lf 117661570236615) (lf 16040911055) (lf 123155906297886)) (node (lf 88521357615247) (lf 123709085524113) (lf 8389501021) (lf 123159127523406)) (node (lf 12684992653) (lf 136903762026649) (lf 3473723) (lf 12684992653)) (node (lf 136901614280857) (lf 133056343867619) (lf 3252619) (lf 136901614280857))))) (node (node (node (node (lf 1161964990027087878) (lf 1531963) (lf 893029) (lf 3506553)) (node (lf 100615985504407) (lf 5973352521) (lf 893033) (lf 133051511095326)) (node (lf 87421510402190) (lf 14430150867) (lf 141304224719069) (lf 136353267253326)) (node (lf 131403384971431) (lf 9150593986187843240136) (lf 3440961) (lf 131403384971431))) (node (node (lf 95118293082253) (lf 4094124061) (lf 8781695141208057757862) (lf 13825605710)) (node (lf 6789122479188201341064) (lf 12175328511995280900106) (lf 133605831098546) (lf 1425475)) (node (lf 123705863954585) (lf 14564368595) (lf 17249050873) (lf 138553498501216)) (node (lf 12550856883) (lf 68725987057741) (lf 3391821) (lf 12550856883))) (node (node (lf 114908697059465) (lf 499769) (lf 7181459531) (lf 15369175064)) (node (lf 12550660251) (lf 13758980237) (lf 9298276040562678857908) (lf 12214640694)) (node (lf 1876149) (lf 972895731106496662) (lf 3293455) (lf 138554169589866)) (node (lf 16443187381) (lf 123709890863261) (lf 3375457) (lf 16443187381))) (node (node (lf 945853788618670228) (lf 1630279) (lf 8389501005) (lf 128653330300956)) (node (lf 8117288054694580748428) (lf 5436465229) (lf 1153058409375531192) (lf 136351925076026)) (node (lf 1044936279962468488) (lf 123709622509781) (lf 3162407) (lf 1044936279962468488)) (node (lf 3825655861) (lf 1153045214430691536) (lf 3211625) (lf 3825655861)))) (node (node (node (lf 4764852231) (lf 11584825526706189451290) (lf 1941733) (lf 3244411)) (node (lf 14429708439) (lf 14564270279) (lf 7852679267) (lf 12214255651)) (node (lf 53328528793629) (lf 16309199059) (lf 141304224522429) (lf 15369683030)) (node (lf 130853629149326) (lf 14832787659) (lf 3547567) (lf 130853629149326))) (node (node (lf 112161730035853) (lf 8389107741) (lf 8121032807) (lf 16241524850)) (node (lf 7969822190145161576584) (lf 15772278987) (lf 68727597867093) (lf 1425509)) (node (lf 123705863938193) (lf 16443449557) (lf 3162371) (lf 16241279077)) (node (lf 1482805) (lf 15101305045) (lf 3490127) (lf 1482805))) (node (node (lf 936836693155233932) (lf 614467) (lf 130307900334251) (lf 136349643374616)) (node (lf 1286173) (lf 8707854109071898132620) (lf 1693419988130136120) (lf 133053121708086)) (node (lf 1324087979878400006) (lf 1777753) (lf 3522845) (lf 1324087979878400006)) (node (lf 31339772698647) (lf 1843297) (lf 3490145) (lf 31339772698647))) (node (node (lf 99516339658901) (lf 47834057990151) (lf 130307900154029) (lf 10603487262)) (node (lf 8117414157133615890572) (lf 6510223433) (lf 942187) (lf 15033172035)) (node (lf 129205167038635) (lf 136904298930391) (lf 3309875) (lf 129205167038635)) (node (lf 8120639541) (lf 1153045214162190496) (lf 3285391) (lf 8120639541)))) (node (node (node (lf 110511187435657) (lf 102816351084699) (lf 1612345848116297766) (lf 3383707)) (node (lf 84628054252200188107210772) (lf 15638077641) (lf 7718199347) (lf 1876003)) (node (lf 2214830105) (lf 1990867) (lf 139104127525053) (lf 136353804124246)) (node (lf 32439284441139) (lf 14765670602) (lf 3293509) (lf 32439284441139))) (node (node (lf 1215988393071165446) (lf 103916399599773) (lf 136904835915977) (lf 86871619387416)) (node (lf 32437673631771) (lf 7315497035) (lf 136905641320661) (lf 16241770610)) (node (lf 319523) (lf 1761367) (lf 3293443) (lf 16912449637)) (node (lf 7852204085) (lf 16980353237) (lf 3342675) (lf 7852204085))) (node (node (lf 1466517) (lf 11953940565911115726914) (lf 131407411765419) (lf 100066027552796)) (node (lf 85837127663781805736280076) (lf 1504246261309030414) (lf 136905641238745) (lf 113262180548666)) (node (lf 127005875314855) (lf 53332287348809) (lf 3473695) (lf 127005875314855)) (node (lf 1396146124410372118) (lf 1585320401323098144) (lf 3228003) (lf 1396146124410372118))) (node (node (lf 47830836387863) (lf 127007486189767) (lf 16040943847) (lf 10603749406)) (node (lf 1288047087694594062) (lf 114912858284177) (lf 2072701) (lf 16643981379)) (node (lf 128655344124075) (lf 136903762043033) (lf 3506487) (lf 128655344124075)) (node (lf 101717107875993) (lf 106994141370980030466244642) (lf 3506545) (lf 101717107875993)))) (node (node (node (lf 1812062219) (lf 846779546229620890) (lf 131407143526567) (lf 1425552)) (node (lf 119309428007063) (lf 8560262142083443769480) (lf 134156727894226) (lf 16643981347)) (node (lf 88521357631641) (lf 6241853525) (lf 1153060608667254972) (lf 126458870415456)) (node (lf 133602945179827) (lf 14094516378) (lf 3162443) (lf 133602945179827))) (node (node (lf 113811198828687) (lf 139100905906333) (lf 1117020815994978472) (lf 10201096216)) (node (lf 10671595675) (lf 100344827939109294114947084) (lf 139104933028053) (lf 12214362166)) (node (lf 1417385) (lf 1540279456911376406) (lf 3482023) (lf 136354877866086)) (node (lf 12685058227) (lf 16980353181) (lf 3490135) (lf 12685058227))) (node (node (lf 1728663) (lf 1745101) (lf 1071986469458493610) (lf 117658213859356)) (node (lf 103914654638221) (lf 1071971074416623758) (lf 1153058410180968664) (lf 15369453626)) (node (lf 12416524455) (lf 66526426882073) (lf 3195173) (lf 12416524455)) (node (lf 101167352135830) (lf 141302345474265) (lf 3424615) (lf 101167352135830))) (node (node (lf 47832447049751) (lf 126457663258823) (lf 16040911023) (lf 10604027934)) (node (lf 720663361889681550) (lf 941365585509941392) (lf 8389369917) (lf 15369617486)) (node (lf 15906349229) (lf 136904298930377) (lf 3277117) (lf 15906349229)) (node (lf 136901614182553) (lf 133056612303075) (lf 3375481) (lf 136901614182553))))) (node (node (node (node (lf 1006706695) (lf 4094124083) (lf 958565) (lf 3539321)) (node (lf 118208171548823) (lf 7047094345) (lf 860241) (lf 136350046027806)) (node (lf 1318945) (lf 14430150867) (lf 141304224719037) (lf 138552290541646)) (node (lf 131403384971407) (lf 8265118743802991411352) (lf 3473729) (lf 131403384971407))) (node (node (lf 112710479126669) (lf 8389107771) (lf 1071984270166769830) (lf 14362476630)) (node (lf 7969714099905612644488) (lf 13893214411) (lf 2007157) (lf 13825851470)) (node (lf 123705863954577) (lf 14832804051) (lf 17249050849) (lf 15436914790)) (node (lf 133603213631667) (lf 53332555702301) (lf 3359055) (lf 133603213631667))) (node (node (lf 114908697043081) (lf 466977) (lf 131407546245323) (lf 126454038577176)) (node (lf 1302683) (lf 14832771277) (lf 2039929) (lf 15369420854)) (node (lf 125356406571176) (lf 118761685926038) (lf 3522841) (lf 136355683172466)) (node (lf 16443220149) (lf 139103322218653) (lf 3408225) (lf 16443220149))) (node (node (lf 10537345173) (lf 47834058006599) (lf 13429788191944845590604) (lf 133051376877596)) (node (lf 8117414157133615939732) (lf 53331750412361) (lf 1024115) (lf 138550948364346)) (node (lf 1400875) (lf 136903762043093) (lf 3211559) (lf 1400875)) (node (lf 3825655833) (lf 1013430876934635680) (lf 3309929) (lf 3825655833)))) (node (node (node (lf 2617434119) (lf 103916399648939) (lf 2007269) (lf 3342715)) (node (lf 14429905047) (lf 15638012103) (lf 7852679251) (lf 12482723875)) (node (lf 2214846489) (lf 16309215443) (lf 139104664527069) (lf 126458199326806)) (node (lf 130853629116558) (lf 14832787611) (lf 3178821) (lf 130853629116558))) (node (node (lf 1171471) (lf 11658900734477227950108) (lf 7047274569) (lf 16644178040)) (node (lf 7969822190145161560200) (lf 128656686547147) (lf 68727597867061) (lf 1876142)) (node (lf 123705863905425) (lf 14564368533) (lf 3187075) (lf 16242221170)) (node (lf 4094074931) (lf 15101305037) (lf 3539279) (lf 4094074931))) (node (node (lf 936836693155233928) (lf 680003) (lf 130307900137643) (lf 138548666662936)) (node (lf 33537051025429) (lf 1695823) (lf 1693419987324829752) (lf 136351656640566)) (node (lf 1324114368157466630) (lf 53332287348821) (lf 3359007) (lf 1324114368157466630)) (node (lf 1396146674501828646) (lf 53332555800657) (lf 3514795) (lf 1396146674501828646))) (node (node (lf 117108525703317) (lf 98530627489893313900199942) (lf 139104127393965) (lf 11678236702)) (node (lf 1302559) (lf 123709085573325) (lf 942139) (lf 15435874371)) (node (lf 129205167055019) (lf 123709622509721) (lf 3359031) (lf 129205167055019)) (node (lf 8120639513) (lf 1859683) (lf 3375473) (lf 8120639513)))) (node (node (node (lf 110512261177481) (lf 103366643826858) (lf 1612345848116068390) (lf 10201727000)) (node (lf 84628054252200188107210760) (lf 15638143177) (lf 134706483716307) (lf 15435874339)) (node (lf 53328528777241) (lf 5973385299) (lf 1153060609204256988) (lf 138552827412566)) (node (lf 63225610018867) (lf 14765670554) (lf 3342661) (lf 63225610018867))) (node (node (lf 96217938927759) (lf 139100906021037) (lf 136904835915945) (lf 11678187544)) (node (lf 1270046982634954762) (lf 6241787981) (lf 136905641320629) (lf 16644423800)) (node (lf 417827) (lf 48934106488855) (lf 3326211) (lf 16913309820)) (node (lf 4094074901) (lf 14832803997) (lf 3359063) (lf 4094074901))) (node (node (lf 1728661) (lf 1679561) (lf 129207851638955) (lf 102265050841116)) (node (lf 103914386186389) (lf 1504245711217672206) (lf 136905641238713) (lf 117660227125306)) (node (lf 127005875364007) (lf 66526963769431) (lf 3490079) (lf 127005875364007)) (node (lf 101717107859607) (lf 1585320401323032608) (lf 3309923) (lf 101717107859607))) (node (node (lf 47832447000599) (lf 127008023060679) (lf 16040943823) (lf 113260301500446)) (node (lf 1288047087694561294) (lf 123709085573265) (lf 8389566557) (lf 16912449603)) (node (lf 12684992683) (lf 136904298930389) (lf 3522871) (lf 12684992683)) (node (lf 136901614297257) (lf 133606435250403) (lf 3309941) (lf 136901614297257)))) (node (node (node (lf 5033287691) (lf 102816283967642) (lf 127008828350631) (lf 12214992950)) (node (lf 119307280490633) (lf 1663051) (lf 134156727894194) (lf 16912449571)) (node (lf 88521357631633) (lf 7852466261) (lf 1139544861982818492) (lf 128657893703776)) (node (lf 12550840499) (lf 1810525) (lf 3244363) (lf 12550840499))) (node (node (lf 113260302041231) (lf 851282596235411612) (lf 1925227) (lf 113259898847256)) (node (lf 12550643867) (lf 14027432139) (lf 139104933028021) (lf 113261912113206)) (node (lf 1876137) (lf 1540278906820018198) (lf 3514795) (lf 138553901154406)) (node (lf 16443154611) (lf 139103322218709) (lf 3539287) (lf 16443154611))) (node (node (lf 1466523) (lf 1876173) (lf 1062978719843958954) (lf 123155772080156)) (node (lf 121508719763613) (lf 1071970524325265550) (lf 1153058410180968632) (lf 126456320278586)) (node (lf 15637749927) (lf 66526963769429) (lf 3260709) (lf 15637749927)) (node (lf 101167352037526) (lf 123709890961569) (lf 3457383) (lf 101167352037526))) (node (node (lf 10671562903) (lf 126458200129735) (lf 16040714415) (lf 15369224222)) (node (lf 87971601793174) (lf 1728595) (lf 68727329366109) (lf 126457662455886)) (node (lf 15906218125) (lf 123709622395033) (lf 3350935) (lf 15906218125)) (node (lf 833265998702641304) (lf 1876069) (lf 3424633) (lf 833265998702641304))))) (node (node (node (node (lf 1543626759) (lf 4094124059) (lf 1876195) (lf 3187075)) (node (lf 118209782161559) (lf 7047159881) (lf 202317388120144) (lf 138549069316126)) (node (lf 18144022470681) (lf 16309199059) (lf 141304224653533) (lf 123159664394326)) (node (lf 130853629149350) (lf 9150562459341049888920) (lf 3506497) (lf 130853629149350))) (node (node (lf 94568470151309) (lf 4094074909) (lf 1071983720075411622) (lf 15033565280)) (node (lf 7969822190145161576596) (lf 129206509478091) (lf 66528306159701) (lf 14362722390)) (node (lf 88521223381137) (lf 16443416787) (lf 17249018081) (lf 15704342629)) (node (lf 16308953267) (lf 68725987057693) (lf 3440975) (lf 16308953267))) (node (node (lf 720655664502898824) (lf 175925887434784) (lf 131407546245291) (lf 128653061865496)) (node (lf 12550660251) (lf 15906513101) (lf 1693419988130267224) (lf 126456051843126)) (node (lf 1368103) (lf 118761685827734) (lf 3244315) (lf 138554706460786)) (node (lf 16443154581) (lf 139103053717661) (lf 3440993) (lf 16443154581))) (node (node (lf 12147957909) (lf 56630151028807) (lf 139104127639757) (lf 136349911810076)) (node (lf 8117414157133615939724) (lf 6510223439) (lf 1024107) (lf 13825065027)) (node (lf 102816082665643) (lf 119311441764505) (lf 3326247) (lf 102816082665643)) (node (lf 8120639543) (lf 1153045214430691488) (lf 3244397) (lf 8120639543)))) (node (node (node (lf 4765048839) (lf 103916399648923) (lf 1892455) (lf 3391869)) (node (lf 118209782210711) (lf 13490512009) (lf 7852679219) (lf 14362001443)) (node (lf 53328528793625) (lf 1761491) (lf 139104664527037) (lf 128657222615126)) (node (lf 1071952929991475342) (lf 14832722075) (lf 3227973) (lf 1071952929991475342))) (node (node (lf 43432789794827) (lf 103916399665309) (lf 8121032777) (lf 16912613500)) (node (lf 1269787) (lf 1679437) (lf 112434676543674628493180980) (lf 15436464230)) (node (lf 1008894837821505688) (lf 16443482325) (lf 3227907) (lf 16643981413)) (node (lf 7852171315) (lf 16980386013) (lf 3277139) (lf 7852171315))) (node (node (lf 936836693155217544) (lf 811075) (lf 131407411962059) (lf 86871887822876)) (node (lf 51131384569883) (lf 1504246261309063238) (lf 141303956283625) (lf 138550679928886)) (node (lf 100617059377319) (lf 66526426882133) (lf 3408159) (lf 100617059377319)) (node (lf 1396146674501828630) (lf 53332555800609) (lf 3539297) (lf 1396146674501828630))) (node (node (lf 1237015) (lf 98531217821732469624815622) (lf 1067481769849749676) (lf 100066161770526)) (node (lf 17044242358287) (lf 114912858316945) (lf 876603) (lf 15704342595)) (node (lf 102266259734699) (lf 136903762043081) (lf 3424567) (lf 102266259734699)) (node (lf 101717107974297) (lf 63229100089443) (lf 3457393) (lf 101717107974297)))) (node (node (node (lf 110512261243017) (lf 103366643826842) (lf 1612345298024710182) (lf 10470162460)) (node (lf 101715094462613) (lf 14564270217) (lf 134706483585203) (lf 15704342563)) (node (lf 6509830173) (lf 6241820755) (lf 1153060609204256956) (lf 15033213024)) (node (lf 63225878470707) (lf 14765605018) (lf 3162439) (lf 63225878470707))) (node (node (lf 113810124972175) (lf 139100906021021) (lf 136904835670185) (lf 100065759117336)) (node (lf 10671595675) (lf 5436448781) (lf 139104664576213) (lf 16912859260)) (node (lf 811043) (lf 1540279456911474758) (lf 3350935) (lf 128658296356966)) (node (lf 7852236853) (lf 16980353229) (lf 3424599) (lf 7852236853))) (node (node (lf 1269911) (lf 1745097) (lf 1071986469458690250) (lf 10469531676)) (node (lf 103914654638229) (lf 1071971074416656582) (lf 136905641107641) (lf 123157785346106)) (node (lf 100067236446375) (lf 53332287348761) (lf 3522847) (lf 100067236446375)) (node (lf 828762948696850582) (lf 1585320401054597152) (lf 3342691) (lf 828762948696850582))) (node (node (lf 30238650327047) (lf 127008023109831) (lf 16040943791) (lf 117658348077086)) (node (lf 1288046537603203086) (lf 123709085556881) (lf 8389566525) (lf 117661569302606)) (node (lf 15906218155) (lf 123709622493337) (lf 3440955) (lf 15906218155)) (node (lf 136901614297241) (lf 128658297356515) (lf 3342709) (lf 136901614297241)))) (node (node (node (lf 5033385995) (lf 1548349) (lf 1071984270166999238) (lf 12483428410)) (node (lf 119309428007061) (lf 58829174317131) (lf 134156727763122) (lf 12215238710)) (node (lf 123705863954589) (lf 5973385237) (lf 2105583) (lf 133055940280416)) (node (lf 133603213615283) (lf 68725987057749) (lf 3293515) (lf 133603213615283))) (node (node (lf 79724190736521) (lf 1135011022429913260) (lf 7315742819) (lf 117657945423896)) (node (lf 1286299) (lf 14832738507) (lf 9150688575524852891828) (lf 117659958689846)) (node (lf 1482925) (lf 119311441748167) (lf 3547567) (lf 133056611369066)) (node (lf 12685090997) (lf 123709890928797) (lf 3244381) (lf 12685090997))) (node (node (lf 1728667) (lf 1876181) (lf 1071985919098699946) (lf 15369207836)) (node (lf 121506572181645) (lf 1712209) (lf 1153058410180837560) (lf 128655343566906)) (node (lf 12416524425) (lf 66526963769417) (lf 3309861) (lf 12416524425)) (node (lf 100617260679318) (lf 141302345474209) (lf 3506535) (lf 100617260679318))) (node (node (lf 12282175639) (lf 1646665) (lf 1076488969238724782) (lf 126454441230366)) (node (lf 87971601793166) (lf 63227757764691) (lf 14020088509751603462204) (lf 128656685744206)) (node (lf 1062952877763674252) (lf 136904298930329) (lf 3375425) (lf 1062952877763674252)) (node (lf 1116994424628740264) (lf 827491) (lf 3449251) (lf 1116994424628740264))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11923a5c30d0681 0xb9c167474d8806 0x1d4614882608e9f 0x1d4e16e828905b1) (w 0x15fc3aac6130bb1 0x184c2a64757882e 0x3c43acc57f0a9b 0x1c6c21587208eb7)) (q (w 0x1d7e309857e8ebb 0x1d8601c82ef05b1 0x1774264853b0c01 0x162629f85888ec7) (w 0x1d9622b84950725 0x160c3b3c5ff0bf9 0x1dae1fa841e8ed3 0x171a3b6c37104c1))) (q (q (w 0xf5c3b7c5fd0bfe 0xf5a3b9c4cb0ee3 0x10ac26347758222 0x1de62a685c28eef) (w 0x132a3bdc6130bf5 0x170a2fec5390bfa 0x1d542fd477d8c26 0x1dfe21587770822)) (q (w 0x115a3c0c53b0bb9 0x1e0e280851f0556 0x104a3c2c2ab0725 0x12543c247638ec6) (w 0x10ea3c1c5030f06 0xc341c9478782ba 0x1e2e02e83948f13 0x128a3c6c2bd0ea1)))) (q (q (q (w 0x1e46281878f8f16 0x1e423c9c6130bd9 0x1e463c1870f061a 0x1e561a480570729) (w 0x1e5e13082ef0c51 0xfdc24a82770f29 0x10343c1870f0f22 0xbcc13047918a06)) (q (w 0xb5c31482ef85de 0x1e5a3cac40d0a3e 0x1ac23cbc40d0512 0x76a3ccc6290072) (w 0x1e7603f879b834e 0x1e543cb879905b1 0x1b223cac4b70a3e 0x1e5e0f081e70f36))) (q (q (w 0x69c251841d03bd 0x1e7e02e84a28f37 0xa94130827307ee 0x12dc281840d072a) (w 0x1dbc26547958f2a 0x1a043cb87750f43 0xb7c1ca80c500ae 0x1e5c3cc82da8f2f)) (q (w 0x140c252851f0f2a 0x1c74291874106aa 0x1e4618987910a4a 0x179a29fc53f0aad) (w 0x94c232858f0bf2 0x155e0b6818e88cb 0x8522f3c0af0431 0x15c07f4795834a))))) (q (q (q (q (w 0x19c23ccc1010f2f 0x77a3d1c66d02da 0x1e423d2c417028e 0x3141ca47838f06) (w 0x10940b081d88f23 0x189a0a9c51f02a6 0x49408047a78222 0x1eae0f381cc8f53)) (q (w 0xd1a3d6c1c30985 0x17623d7c2890522 0x3d23d8c4870f26 0x145a3d9c10f00e2) (w 0x198a3dac17502ee 0x1e323dbc6590556 0xe541f383e90646 0x55421047b9872e))) (q (q (w 0x1ef6258849e8f77 0x3f23dfc75901e9 0x1f0633686a7010a 0x172a3e1c03b01fd) (w 0x1f1e2c387c58b9a 0x17c42d447c987aa 0x1f362e685aa8f97 0xf5229cc5390add)) (q (w 0xeec391456f8ef2 0x1f4617882608f9f 0xf9c1f583c1077a 0x9dc16b47d38a4a) (w 0x1f461d687d08fab 0x9841e082ed07d1 0x14943e9837d06ee 0xf041de82608fa7)))) (q (q (q (w 0xedc15283968783 0x1db61b3876c8faf 0x1ee23ecc155030d 0x8f428b47db875e) (w 0x5040a1840b081a 0x1f7e17682608fbb 0x132a3f0c6130ad9 0x1f842bf47e38ed2)) (q (w 0x14f629e85728fcb 0x14523f3c55503a2 0x16da3f4c40b081a 0x1fb62a887eb8bfe) (w 0x184c2da47ef8676 0xcec3f9c5fb0fe3 0x1fde29c85508feb 0x15562aa853d03a5))) (q (q (w 0x1c4a3fcc7eb0b4d 0x77a3fdc6bf03ce 0xedc13047fd82aa 0x1afc1aa86cc8fff) (w 0x1fc42e148018d82 0x183e308860e9007 0x16d2402c37309bd 0x79c390475f8ebe)) (q (w 0x14c42b448078d82 0x512298c55d0332 0x163412945698e16 0x102c20685169013) (w 0x203639a81449017 0x14de09c85370ac1 0x158612981b10b2a 0x30c407c07d01f9)))))) (q (q (q (q (q (w 0x204e25884de9023 0x101c40ac40d0939 0x20660638102902f 0x61a40dc30f0689) (w 0x5b422d481d82da 0x208601d8102903f 0x1272411c47d0a41 0xfd422c48258962)) (q (w 0x20a606280fc904f 0x1692415c1550319 0x20be2e1882d8c26 0x12c426d483185a6) (w 0x20d63e585529067 0x169a41bc7810b71 0x11ec21248398bfe 0x5540c7483b82aa))) (q (q (w 0x8941118668907b 0x1b741118660907f 0x199411186e09083 0x194411586b69087) (w 0x211e2158414908b 0x2126203840d0935 0xd9e1b383050689 0x212e03f81a303b5)) (q (w 0x1ad229dc53b0bdd 0x116a2f7c6a706aa 0x3f2426c17502f6 0x4fc0ff484f8236) (w 0x1dbc1ec48518276 0x214e2fd84cc87b3 0x21560dc81bf042d 0x14aa42bc1670315)))) (q (q (q (w 0xc2ac88598c0e 0x10a4264485b8272 0x129e25384ca90bb 0xa42fc3610995) (w 0x9f2295c52d0a56 0x15b40e7452d8512 0x14b416c45418a82 0xc941e4452d85ba)) (q (w 0x218e10f824690c3 0x21960f281e70c95 0xe52433c1e70d3d 0x79c3814869818e) (w 0x217e0f4885e90d7 0xfe21ecc36107b2 0x5b435443f9880e 0x21be21584cc90db))) (q (q (w 0x14623c9c7930b49 0x1ffa438c4a5043e 0x21ce1c987ff8766 0x12fa43ac05b01f9) (w 0x1f940e748778656 0x2041a14879848e 0xe3410c43438eda 0x21f6064839490f7)) (q (w 0x145243fc2710ffd 0x62a440c51b038a 0x544211488382ea 0xec01b861a8847) (w 0x166e303859a910b 0x85a3e8c3ab0fa1 0x9c41a3486390c6 0x2226186839a910f))))) (q (q (q (q (w 0x176a1eec3dd0689 0x11e43ea488b8bfe 0x22361d682608fab 0xd14447c32904c1) (w 0xd123d7c2c50f5e 0xf741ca489180ae 0x1dee3bd85a487bb 0x224e195829704c1)) (q (w 0x22561b1836904c1 0x98244bc11f07d1 0xf8c1a382bd0512 0x226e1bd82609133) (w 0x132a44ec3ab1119 0x58421c489f86b6 0x132221cc4db09be 0x55c21048a1894a))) (q (q (w 0x1f7e17887de82af 0x76c451c15b02b1 0x229e29c81ce914b 0x94c00188590b19) (w 0x11ec23b83f690b3 0x14440e284c29153 0x22b60d281de9157 0x22be1f4878d07cd)) (q (w 0xf9a458c1a50439 0x1452459c3e90522 0x79431a48b58656 0x101c1fb48b78d3e) (w 0x4f400a826087ef 0x22e62e685f2802b 0x186a45dc30d0689 0xaa41cb48bd824a)))) (q (q (q (w 0xcbc24d48bf876e 0x230e18383951183 0xb5a462c1231021 0x1f7c463c4750556) (w 0xfd435782690d4a 0xf4a464c2630d5a 0xebc28c48cb86ae 0x10dc1b784da919b)) (q (w 0x136c0b084de919f 0xd24145834491a3 0x14c6298813891a7 0x209a46ac1af091e) (w 0x1fb419c482788e6 0x1de41e948d781e2 0xe6c15f839491b3 0x237603980f091b7))) (q (q (w 0xfe246fc1a50945 0x5ec28a48e1883a 0x2396156839291c7 0x239e0e787f701e9) (w 0x12fa474c22b048d 0x91a475c1bd092e 0x4ac17d47e38fc6 0x96c12b83e307ce)) (q (w 0x23be063821691db 0xf5a478c82f07a1 0x23d619d88f39006 0x982457c51f115d) (w 0x226a47bc37d06ee 0x71410a489b86ea 0x1de41eb48f9837a 0x23f605980f091f7))))))) (q (q (q (q (q (q (w 0x10ac1b087710999 0x1c8c29187208ee3 0x240608e879891ff 0x237403983570fdd) (w 0x241613b83489207 0x1332483c783093d 0x119c22b490983da 0x243609081009217)) (q (w 0x4e245cc8b90b95 0x69424e490f8abe 0x10b417584869223 0x10b605c80fe85d7) (w 0x414088866d006e 0x245605d80fe9227 0x245e1eb882f059d 0x14f60e7853d0b75))) (q (q (w 0x73a48cc12d0c35 0x246e07887f78fee 0x3c248ec42b0821 0xb9c243491f91f6) (w 0x1ec3f780f09243 0x248e08b86508fdf 0x1ada492c2e507ad 0x1cc48f492789d2)) (q (w 0x24ae08786349253 0x324496c4e90d41 0x24c60d4892c925f 0x19b2499c1e10fc5) (w 0x12430d49358222 0x24e617383d4926f 0xf422cac59504a5 0x7b43b8493b85ce)))) (q (q (q (w 0x24fe0438634927b 0x10422b6c77d0ad9 0x7a4266477d8f62 0x250617a861a8f63) (w 0x250e03a811911e9 0x251621582e70ef9 0xbea2ddc5cd0b75 0x147c1f383e3024a)) (q (w 0xf9c09682fa928f 0xf9a4a4c51f07c6 0x17424f494b9232 0xe6c1c9894d865e) (w 0x173c2c488e8929f 0x15d62c5857492a3 0x12824a9c2df090d 0x18d2498c32f1262))) (q (q (w 0x24bc1ca494b9296 0x17425049319262 0x1adc1d984b7072a 0x24c64a784491262) (w 0x18d24a7c2df05ad 0xf4a4aac3791286 0x22e41e8495792a2 0xd6c4a54959890e)) (q (w 0x9ec1a0494b8696 0x9f613e82d692b7 0x24d630d80371269 0x2576293836b0871) (w 0x257e293836b07c5 0x7624b0c5270a41 0xb041c9415982b2 0x24c413089638592))))) (q (q (q (q (w 0x1ec07849318d5a 0x24c6189893092cb 0xf8a4b3c47504f9 0x10e24b4c2c9058e) (w 0x149c130889b064e 0x24262fd890892d7 0x18d24b6c919070d 0x181c2c6496f825a)) (q (w 0x18d22c6c2530ba2 0xc1c13045d19232 0x164c2e085f492e3 0xce24b9c253095e) (w 0x138a4bac5c70fd6 0x25de21a842102b6 0x107a2c7c58f04a5 0x1e1c213497984f2))) (q (q (w 0x10a42434787883e 0x17461ad85d092f7 0x91a4bec845048d 0x12c428a497f8b0e) (w 0x24ac33649818a46 0x1482495c08b0102 0x26164ad898388ea 0x261e15483ad0725)) (q (w 0x1adc4c4c7ff1301 0x98449788da9317 0x4ac30d492f8d5a 0x263e17b861a931b) (w 0xcdc1a5899187c6 0x1ab4497898a9327 0x1cc31a492f9262 0x200c1e8498b8676)))) (q (q (q (w 0x4fc26149958676 0x32402e816f093e 0x11d4153845b11b6 0x13cc35682611262) (w 0x164e2c98252932f 0x157c20885c104ce 0x12b424d813907da 0x177c3bb84a50956)) (q (w 0xf442e585cd0c06 0xe4a255c2e70856 0xd2c255839d0552 0x1aa44cb86a512b6) (w 0x1abc35586890d46 0x1ad43568261055e 0x7b431a44ad925e 0x12941f6849a8abf))) (q (q (w 0x128c0de84c28b97 0x261c25649978936 0x12aa256c6ad04c2 0x259c35486a50bde) (w 0xe4c1ce82c5075a 0x1a2435184ad0552 0x98415786af0d56 0x12b649786b50d5a)) (q (w 0x24be0f68113048d 0x12b435b82a910e5 0x131a256c6ad04c2 0x20431a49998ede) (w 0x266e1a58361068a 0x267633680b70ca1 0x41408881170f82 0x20bc1ea47c18666)))))) (q (q (q (q (q (w 0x20c641883d6933f 0x268630985a50e9d 0xe4a489c9130ca1 0x147c22784390652) (w 0x26961d989809347 0xd944d3c0590689 0xe6c109892c9353 0xd2c4aa49ab88b6)) (q (w 0xe7408283d492ab 0x19b4063839501fa 0x7840e7806f00f6 0x69434f895509c2) (w 0x104427484290d42 0x17342e185710bbe 0x16a42d586130be2 0x9a4173874f0b4a))) (q (q (w 0x26ac14e82ab0d4a 0x1adc0c8849b07da 0x1a9c259849f134a 0x148429386a91352) (w 0x1abc49886ad1346 0x12b4259849b093e 0x23c6478874e8b53 0x2556039810f11e9)) (q (w 0x1a7c4d1c07b039d 0x64427486a1034a 0x1d3c3bd8776934b 0x1a9c2f782690ef7) (w 0xa7415586a512b6 0x1abc2d486b50726 0x12b4197832b094a 0x1cc3fa84c69353)))) (q (q (q (w 0x19b4134842b06b6 0x25244a386a50c6a 0x21143f147f588ea 0x19424a3c35b03da) (w 0x1fd4290494991d2 0x26a435489850d4e 0x1abc2d486b504b6 0x12b4197832b094a)) (q (w 0x261623189588feb 0xca424d844f0725 0x26a63fa84ad0a42 0xeac35485ef1275) (w 0x184c2e18393073a 0x10ac13484110bb2 0x113c352895b0d4e 0x1ad425686af08ea))) (q (q (w 0x1fd424d83ed0b52 0x1b419845d99352 0x17662ec85208feb 0x26124d4c91d0d5d) (w 0x12ae21584ab05ce 0x24fe43381ed127d 0x26162668769048d 0x15c443389a50cd9)) (q (w 0x1a842f881a5018e 0x9a44d484e90bba 0x1adc1ca87850d4a 0x127c35785250756) (w 0x1dfa2b8c49b07da 0x9a4255894509fa 0x1a9415589aa8957 0x1aac34486a30956))))) (q (q (q (q (w 0x127c28f86af1262 0x1aa42f7849b07da 0x1ad42ec86a70ae2 0x245a255c5a9095a) (w 0x9a41738651022e 0x147414e86a501aa 0xcc41c983950f0a 0x24c425586b70766)) (q (w 0x15c435485ef0d5e 0x12b435a85d90d4e 0x24641f243318b52 0x237c49644ab85be) (w 0x13244d4886707da 0x184c2e685fb0bbe 0x10ac16785a50b56 0x4ac4a344fd8d5e))) (q (q (w 0xf9430d8635020a 0x1adc27e82df0956 0x1dea255c6af04d2 0x9a425586a90bde) (w 0xe4c3c2829d0d4a 0xcc425284b7065e 0x1abc2d486b5095a 0x20e42ed43318d4e)) (q (w 0x9a4255c9a90e9e 0xfb4354829d0d4a 0x126c2b883930f0a 0x1a9c198832b0652) (w 0x16a435a84ad0d5e 0x1e144ad43318bb2 0x256c194878a89fb 0x15c624f84ad0662)))) (q (q (q (w 0xaac1d989ab0d6d 0x12b449885710f0a 0x15c624f85d90a3e 0x15c4195832f09f9) (w 0x1452198c4ad0662 0xca41f544ad877a 0xb9c47844fd87d2 0xaac1ce86a504d2)) (q (w 0x15c61cd8395053a 0x1d3a2d2c3c10a29 0xcbc3c545a984d2 0x146a2d5c4a30936) (w 0xaa413045cd8a4a 0x11cc22b86ad0b56 0xcc6498833107ea 0xcc22d5c2770681))) (q (q (w 0x1ab444685d9860e 0x17c42dc89928bb7 0x1a9c13489a90bba 0x176413085db061a) (w 0x11d435286af05fa 0x1ab428f833107da 0x1cc08380f08bb3 0x31c060866d0ca2)) (q (w 0x2bc2edc4e90d42 0x17fc2a883ad072e 0x18d413483370b6e 0x25ac1a5837f0d4e) (w 0x176435a843912ba 0x125422785a50d6e 0xcc417e89310d5a 0x11d4352851f0d5e)))))))) (q (q (q (q (q (q (q (w 0x17663f983368873 0x84c2d289270d41 0x84e28f86ad092e 0x18d22eec3ad1321) (w 0x12c41bf86b70bb6 0x17ec2a887770d6a 0x16d42db86130bfe 0x12942ee834b066e)) (q (w 0xe5c0578213093a 0x9a415483ad08ba 0xc3418386a704c2 0xcc417e89310d5a) (w 0x11d4352851f0d5e 0x14942d242138872 0x12fe20684be8873 0x1eb2260c40d0981))) (q (q (w 0x103426145a5881a 0x11be205846e8987 0x11c221dc4090875 0x103444944718816) (w 0x16de20688768b6b 0x22aa2edc40d11d5 0x101425745f1865e 0x9be124826e895f)) (q (w 0x10c2151c24b0545 0x4d40cc44318802 0x52e099814a8333 0x532180c24d0601) (w 0x924136414d8266 0xfc609b83f084db 0xd9a1f9c13707e5 0x11f43b043678102)))) (q (q (q (w 0x184e1df88ec8bff 0x250a3b0c40511a9 0x14cc001478b86ae 0x14d629a80028a67) (w 0x4e2001c52f0005 0x156c09c452f8ab2 0x4e62ae81388ab3 0xaea129c59104a5)) (q (w 0x182c27842bb8b46 0x13c630684f08ab7 0xaea2a4c6110a91 0x162c2a242bb8c22) (w 0x152e2c5854a8a8b 0x158a2aec6070b2d 0x18242ac45638c0e 0x162e2fc85d28ab3))) (q (q (w 0x163a001c5f90005 0x17ac09c458f8bf2 0x94e2f582528273 0x167a2a1c5c10a85) (w 0x17042d845918b82 0x14ce2e085328b2f 0x159a2c9c5c10b25 0x15f429a45678afa)) (q (w 0xfc612783f08a6b 0xfc21f9c24f07e5 0xffc1f943f187fe 0xfee20383fa87e7) (w 0x176a1ffc4071151 0x10342f8457d864e 0x168e29288cc8b3f 0x240a2d8c1350ec1))))) (q (q (q (q (w 0x25c419845c1821e 0xd3c2c945d38d5a 0x17643bb435986b2 0x176e2ea83f28bb3) (w 0xf9431a812d004d 0x263c1a5835b0596 0x16ec060816b066e 0x26a427485df0d42)) (q (w 0xe5c29085270d6a 0x115c1f6845b075a 0x125421c86b70552 0xaa435384571192) (w 0x24c43568213061a 0x174c12d833105fa 0x84e2398520804f 0xcc435682a912e1))) (q (q (w 0x24c41fa84570597 0x1322013c02708e6 0x139c35b45eb8486 0xc1c24d84b70be3) (w 0x1ac41fb86ad04c2 0x22f433645f9804e 0x182611182468c0f 0x77a23fc2ed08fd)) (q (w 0x5d4120460b9146 0x85c0ba81708c1b 0x14cc2b54611843a 0xfdc3cf88da8ec3) (w 0x11fe23f85208f3f 0x19b403d853d0671 0x219c1a583870246 0x1a7c23f83e907c6)))) (q (q (q (w 0x96c0138191034a 0x1a9c17e85f9075a 0x176223fc6b5061a 0xbb435282691296) (w 0x1fcc19c42ed8d5e 0x219c03d853d8996 0x26433681db0d3e 0xd2c1c380a10246)) (q (w 0x129417683e907c6 0x96c1fb847f093a 0xc3435382fd075a 0x1ad401385f90f3e) (w 0x11fe27786a085db 0xbb601386b105da 0x16f42ba81e5039d 0x69434f80750672))) (q (q (w 0x1adc258849d0322 0x18d427784e70d42 0xbb42ee834b06fe 0x1e7c17e830d0d4e) (w 0x17e401383f70d62 0x1776152827c85db 0xbb42fcc5250be1 0x2302176c0270d62)) (q (w 0xc9c251479f864a 0x20d407947ad893a 0x21de079866c9073 0x224e35284790a41) (w 0x9841d582cd11c9 0x11ba451c0270d5a 0x12b4454c51902f6 0xbb44518892895b)))))) (q (q (q (q (q (w 0xbb63568261060e 0x228e07a80790a69 0xbb401385f90d61 0x22ae29a85d685db) (w 0xbdc460c12b07d1 0xbf424f48c98786 0x51c21248cd8322 0x23ae131842911ab)) (q (w 0x3ca476c98f05d9 0x2240ed48f1805a 0x10640ec4903834e 0xfa412d896c9233) (w 0xbb447683ad07c6 0x17c62f886b0924f 0x146c252821f0fc5 0x7b416085f10872))) (q (q (w 0xdb418686350726 0xf8c082834b124e 0xeb401386ad07d2 0x23b647686b505da) (w 0x194411280c10d41 0x2672493c8e9048e 0x23b24a1c113021a 0x17e601386b10bf2)) (q (w 0x23b605782fd0729 0xaf41c949478672 0x252e1d6895f061a 0x181c4aec07311ad) (w 0xdfc31a8105015e 0xfa41f182fd0696 0xb041638393072e 0x252c35385f11302)))) (q (q (q (w 0x9c1d685f90a4e 0xeac130402785da 0x98c16742ed8d5a 0x17e62c4897c8be3) (w 0x19b229ec0750a79 0x1e4c167494b811e 0x118422b4793890e 0x17c62f8834092bf)) (q (w 0x117c4b5c17708e1 0xd1a4bec45712db 0x1d419c498f80de 0x264e23084869323) (w 0x7a429e499d8a2a 0x17962c985e48a7b 0x269612388710995 0x1fc42c489ab8bf6))) (q (q (w 0x31c1cb49ad8b7a 0x13ac35849af8cda 0x26ce44883949363 0x1ab413089b58606) (w 0x12342fe49b785da 0x17f646e895d0aa2 0xce42de89ad0bf1 0x17f4057839505fa)) (q (w 0x19b431a807303da 0xbec3098125025a 0x9c35986ad04c2 0x26dc35385d1020a) (w 0x250417683e707c6 0x1ada2e8c2ed07c6 0x174429285f989ca 0x174601386b30d6a))))) (q (q (q (q (w 0x1a824a0c3590ba9 0x17f433680c709da 0xe5405781ed1286 0xddc35386350696) (w 0x9842e883630646 0x1acc35a82ed0d5a 0x22a428a45d1804e 0x5124a1c4bb1153)) (q (w 0x146423489b7837e 0x12ec46884df0a2a 0x2bc1ca49b98d5a 0xdd44dc85f89377) (w 0x98417685d10a4e 0x26c401386b30d5a 0x1452176c0270d66 0xa741c943758976))) (q (q (w 0xaac4be44bb85fa 0x17e60e284be8ba3 0x25f60578191042d 0x17e628a85f90a35) (w 0x9ba4dcc6ad0289 0x51c21049bd8016 0x27060188858937f 0x270e17387c107a9)) (q (w 0x22d24e2c5890b59 0x271e2fc88b58652 0x18d24e4c119048d 0xb3a3e0c1190f82) (w 0x1daa4dec2d1137a 0xfd44cb476b88e6 0xcec00382d49397 0xfd422b49cd84d6)))) (q (q (q (w 0x12ba4e8c473139f 0x274e26384cd0366 0x14d24eac4b90939 0xb4c167801d000e) (w 0x275e1808336800f 0xcec18080070b65 0x9fc12949d9866e 0x275c17e85af0662)) (q (w 0x1acc35186ab066e 0x163c2df83a884a7 0xb3c00e82a28753 0xae423245af85a6) (w 0x10ac232c4870573 0x26ce18689b28b7f 0x275e12387c707a5 0x1ab44e582570661))) (q (q (w 0x1dac14a834093b7 0x21f24eec33104ea 0x68c10b49df873a 0xe6a4f1c38f13c3) (w 0x142c4f189e58192 0x139435b84730a42 0x13ac35884ed0d42 0x10a446a87aa93c7)) (q (w 0x219c26584cd091e 0x21f44f188d58d3e 0x171c3b385cf0aea 0x13b435089df07a2) (w 0x13ac358847305ce 0x1d3c14e89e493c7 0x170c41689e304c6 0x13b435089df07a2))))))) (q (q (q (q (q (q (w 0x31c07e49e385ce 0x1dd403781050cda 0x279e3e2833907ae 0x27a62fd86030fe2) (w 0x54c0df81751371 0x1844258217043a 0x279a0a9c52100be 0x11cc46a49e78b76)) (q (w 0x54c46ac4eb0d62 0x13ac35884730d6a 0x54e35984ed0d42 0x1dd414e839d135d) (w 0x1f2c2e3874f07a2 0x98c19b85b90fd6 0x27a44f3857302a6 0x17bc17389e305fa))) (q (q (w 0x13b435086b50d4e 0x8415d41538d66 0x8b429583a50542 0xcdc2bd859304d6) (w 0x10bc2978139121e 0x129c0db8483091a 0x1d9c12384cb099a 0x17142e385890fe2)) (q (w 0x7b41eb85cf0b86 0xb9c0a986350232 0x1ad434486a30d56 0x13b427285ef0d4e) (w 0x12343bb40218d66 0x171c3f88767066e 0x1e044d441538b86 0xcdc2ec85b90916)))) (q (q (q (w 0x54c1e889df05fa 0x84357826905ce 0x1a842f786a70d6a 0x1682010c6b309da) (w 0x12fa0a9c5af000e 0x2594336426b837a 0x10be24683388577 0x24c40bb825508e1)) (q (w 0x11cc1fa89cf08be 0x26be0d484a28907 0x8418983f50f1d 0x276c1c5848293bf) (w 0x109c146842093b7 0x126c281852093c7 0xc4c4f4c3f508e6 0x276e01089df13b6))) (q (q (w 0x277e277887d0d41 0x186a4f5c9db0d62 0xc4c4f541218242 0x1e841e849eb8042) (w 0x12940ec82e703c2 0x69446f849f0836 0x23644b247a18a42 0x2bc063866d0216)) (q (w 0x2364156839a91b3 0xb343d088d98d3e 0x842f786a70d6a 0xedc1ce84ef0d42) (w 0x1adc4f583bb0ca2 0x27b64ed86b109ce 0x140c24f81a511b1 0x17bc35382cd13da))))) (q (q (q (q (w 0xe7427786a10042 0x27ac1dd8651076e 0x276c35884e70d6e 0x127c288821691b3) (w 0x279c0f0897e93db 0x106c08b82e703b2 0x142c2888521093a 0x19440d28217043e)) (q (w 0x25d41e9497f8776 0x19b409080fc92eb 0x1bc03a807b0c6a 0xf442e187f10672) (w 0xe344bf869f05ce 0x27ac1ce88d905fa 0x139c27786b70d42 0x17bc35389db0d62))) (q (q (w 0x172c3bd41218042 0x1abc1c9829d0956 0x8409086af04d2 0x172e35a86a70bde) (w 0x276419b83190eed 0x171c41687f10ece 0x9a417383d10b86 0x236606082168ef7)) (q (w 0x95c24f83c90b3e 0x1a8419881a504aa 0x1adc27384e90d62 0x172c1ce877a92ff) (w 0x17bc35a86890d46 0x48435780210912 0x71426141218d4e 0x1dee01788588b97)))) (q (q (q (w 0x8609083130041 0x247c131806f0691 0x1944336810b122e 0x2bc06080c7053a) (w 0x21f2090c3950726 0x13b435089db861e 0xd224f3c0210d66 0xcc414589eb80ae)) (q (w 0x4824f7c4ef0d62 0xc344d9834b05ce 0x26cc1ca89ef0d42 0x48601089e7061a) (w 0x17dc3a6825113a5 0x13340d985370bd2 0x25642e387670eee 0x3c20d9c42b07a2))) (q (q (w 0x2cc085856f8ade 0x18d403780850cda 0x6cc1a58361068a 0xeec357865105ce) (w 0x1adc358830d13d2 0x13b427484ef0d66 0x17a61ce86890d56 0x1abc48f894b11a9)) (q (w 0x91c0498771019a 0xdc4037893f0c6a 0xb9c3e083410692 0x1abc24587768e9b) (w 0x1d3413182751352 0x15142ba87550ece 0x173c2e185c70b12 0xd0a3a6c2e707a2)))))) (q (q (q (q (q (w 0x17244e143438d5a 0xe6c14e874f0f96 0x18d41a182630192 0x1944187874d06c2) (w 0x1adc3ff83b70776 0xe7435686b309ca 0x8409085e90d42 0x7a40e743438d6a)) (q (w 0x1d360c881a50d3e 0x24ac31a81e90ee1 0x98c1a0834906e2 0x304444829d0956) (w 0x1abc4cb83c907da 0xcc44ee825504ae 0x25fc273869f0d62 0xf2c35a86ad0d6e))) (q (q (w 0x1a7a3e0c2e7061a 0x1ddc1ec86af0f42 0x1d3424f84a50a06 0x171c08a85750ece) (w 0x1bc1e886350b9e 0xd041a4834b06e2 0x12aa1ecc2e7073a 0x6cc4ac8441087e)) (q (w 0x10ac17386890d56 0x98c13a899b0d5e 0x1ffc1dd865107b2 0x122418687c109e6) (w 0xe742f486a10686 0x8435a86ad0242 0x4860cf849c8043 0x17c1cb43438972)))) (q (q (q (w 0xeb4154898707b3 0x110617c861a887f 0xdf44c544ab87c6 0xbf419b45e98696) (w 0x1e8622083e48e9b 0x1f063288845125d 0x1aba46ac61b12de 0x5ac238492f8ed6)) (q (w 0x23564c688d4927f 0x1ab4241838b1395 0x18142c487c09297 0xd2c1be84cd0c6a) (w 0xfac1be855f12df 0x252c357842b0882 0x95c35a88b30762 0xc4c4e5455f804e))) (q (q (w 0x1d324bfc2570d5a 0x3042fd83950fe2 0x18d40f6896f099a 0x10ac3d0834b06fa) (w 0x1ad44bf86af04d2 0x9c27486a10d4e 0x139435984e70d62 0x1e8601086a90d6e)) (q (w 0x25be0f0884b10cd 0x23a408488c50cd9 0x1adc3e0863512de 0x115a3e0c3b10ca2) (w 0x265c1c5845f127e 0x15fc3aa89a907da 0x252c35782690f82 0x1ab42af851f0f42))))) (q (q (q (q (w 0x139c35886a70d6a 0x95c12a84e90d42 0x1adc27286b3004e 0x121a2afc0210d52) (w 0xd643d0c2e308c6 0x265c2ea82fd066e 0x10ac4d483ed07e6 0x1ab44bf86af04d2)) (q (w 0x1ac435386a30d56 0x1acc013825709ce 0x1d543f886b709ca 0x23542c2853b0afe) (w 0x1ad401086a90abe 0x1adc27286b28abf 0x9c1b489b291ab 0x84354855f11aa))) (q (q (w 0x1a842c487c0927f 0xfb44d484e90bc2 0x1d2c4cb826304ea 0x1adc35a86ad061a) (w 0x24fc013836904ae 0x84354855f11aa 0xb1c12d85f88abf 0x149445983e905da)) (q (w 0x84354855f075e 0x17e423389b08f83 0x84354855f0a4a 0x1aa4176825b0d66) (w 0x1494255493f8042 0x84354894b8abe 0xab41cb496f927e 0x262e472805f12ff)))) (q (q (q (w 0x181c03989470bf9 0x149408281ed135a 0x24fc1be86350abe 0x25bc1a580210d52) (w 0x1a9c35986b50f82 0x17f41b484aa8bfb 0x1aa449f855f0a4a 0x1aa42af83af0042)) (q (w 0x6940ec45fd8042 0x14941d788b28c0f 0x8435485fd004e 0x8d44dc47c18abe) (w 0x21c64388246927f 0x1aa42fe894b004d 0x1fc448449478042 0x19b421582690bd2))) (q (q (w 0x1ad43e0834b117a 0xdf431a83690d4e 0x1aa42fe8027128e 0x2bc4bf45e98042) (w 0x95447282fd12ba 0xda4353834b020a 0x1dac013837d0c6a 0x22f433685e90d5e)) (q (w 0xb344a3828b052a 0x8435485fd004e 0x14dc2fb45e98f82 0x17a22fec4af0bef) (w 0x157c01086a9075e 0xee41da82608043 0x117c164896a8abf 0x166c40445e988ae))))))))) (q (q (q (q (q (q (q (q (w 0xac445ec5af0f83 0xb9c2d4835304d2 0x179421849098636 0x1a9c1ab86348bcb) (w 0x251e07e808b00fa 0x5ec4a5c2c108dd 0x8724b5c5190a2a 0x148c290845300c2)) (q (w 0x840638395072e 0x9a43a6857088a7 0xc3c04583448e9b 0x25fe03e810292df) (w 0xb4c1ab802d0c6a 0x20b435382690e9a 0xdbc4b7474d8fe2 0x84c35780c70e9a))) (q (q (w 0xb9c29184ed0d42 0x139435b86ad0ffe 0x1d3635984eb0d62 0xf541e88105128d) (w 0xe74173874d0b86 0x1a8435880c708a6 0x139427684eb0d6e 0x1aa435980210cda)) (q (w 0x1d361a5877488a7 0xbfc17282e10ef5 0x273419b82cf05aa 0xd9413042ff84d2) (w 0xd341e8436586de 0xa2c4bc477b873e 0xde4130496f883e 0x24a24cdc381131b)))) (q (q (q (w 0xe6431a80af021e 0xde61a5832306f2 0x24a617e89bb12c9 0xb541a6802f1381) (w 0xb84172826905fe 0xbfe2d082a285c3 0x1d4619482c50ea1 0x17c614e838b0be1)) (q (w 0x26e24ddc3d90725 0x148c10949c1837e 0x12f40fd89b89387 0x119421484db09c6) (w 0xc6c1ab83530c6a 0x1a8c35583d507ae 0x91a18dc52309e6 0xa1c2f24225844a))) (q (q (w 0x2fc1ca4287890e 0x1f3417082ce88cb 0x2672170c2690b76 0x134e291842909a6) (w 0x146a2f2c2a91215 0x1462485c469046a 0x267629184bd0462 0xc6a4e6c9c30041)) (q (w 0xb843e585f30b92 0x1a2435186ab0b52 0x1e2c34f42e185ce 0xc6e0fd81f50c6a) (w 0x1acc170829d1375 0x242c4e686af0d4e 0x8435486b10a46 0x1adc35086a90222))))) (q (q (q (q (w 0x146c108845c85c3 0x1e2e15488bf08ce 0x274e10a805d0431 0x111e22389dd8a1e) (w 0x279e01680470c35 0x279c08887bf048d 0x87c11b802b025e 0x1c429084470a36)) (q (w 0x7d40af86350d3e 0x10dc27181e103f6 0x26d4468878b04c2 0x242c4ce89b905c2) (w 0x8429180ed0d5a 0x13ac35889cd07f2 0x139435b84ed0d42 0x26e2170c6a90d66))) (q (q (w 0x11740b5831b8636 0x136c27184bd0a1a 0x16bc159897b0a46 0xbc01885350b42) (w 0x9a416782d3053a 0x273435786890d46 0x172429d85c3105a 0xeec328810b07aa)) (q (w 0xe7401086b105ce 0xb40158936888f 0x1bc22e80f502d6 0xa4c4bd834708c2) (w 0x1eca3dfc28d0532 0x18d4097869f13ce 0xac0fd81f502be 0x143422e816b1372)))) (q (q (q (w 0x1efc26d84e3097a 0x14ec22386a70be2 0x170c2e4853f105a 0x194408583d50b9e) (w 0x1ffc1db83bb05ce 0x27341fc82e1073a 0x114c07686a90d5a 0x13ac35884ed0d42)) (q (w 0x1acc27286b70a46 0x143c2f3412f8042 0x43c03984dd123e 0xe04212863502b6) (w 0x112c1bc82610516 0xd2c35684670892 0x242c4dc843508e6 0x122170c99d0a46))) (q (q (w 0xb442da802b005a 0xae14e82a90f1a 0x16c03d81db0d3d 0x8341cc82fd0672) (w 0x186c015845b0422 0x1dd42e1882d0fe2 0x146c45a84d7046e 0x25bc17382e10a2a)) (q (w 0xb343568473086a 0x148c48589b90696 0xae3538021133a 0x18d41c0878b1319) (w 0xfe413482e712aa 0x1ab4353802b0d5e 0xae1a580210a46 0x1484170c47307f1)))))) (q (q (q (q (q (w 0xac1b283798f16 0xae01085230d5a 0x255413482130d5d 0xe041b786350d4e) (w 0xd2c01587ff05ce 0x1a843588523025e 0x139427684eb0d6e 0x8435686a908a6)) (q (w 0x1104176402b8d66 0x1ac41d783e306f2 0x13b427586b70d42 0x8429386b309ca) (w 0x10fc4d8412f8056 0x8409786ad1136 0x257a015c6b30056 0x68c0ef412f853a))) (q (q (w 0xe660e284c086f3 0x111e234823b0a35 0xbb2225c1f509c5 0x1a7a176c25704b6) (w 0x7d40fd863500ea 0x8e411d89b888a7 0x25bc19f83308983 0x1dac1fa84730516)) (q (w 0xcc414683408a1b 0xb2c24145b5861a 0xc4c25142cb8866 0x1ab449889888bcf) (w 0x1efe45c83d48f67 0x3c245ac4c11245 0xedc4c0492380e2 0xb9c230895892bf)))) (q (q (q (w 0x10a414a87ff1302 0xd924bdc34b0d5a 0xf5a4c6c30d12c6 0x19442f981170f8a) (w 0x10d426082e709a6 0xb1413044c18696 0x26d60d2821689a7 0xcc44e6c4e70d61)) (q (w 0xac010830d06de 0x164417385ae93cf 0x1e0420883f30baa 0x9a419b85b90f96) (w 0xabc15489d10d5e 0xcc449885d305fa 0xa544e68489087a 0xac1a586a90852))) (q (q (w 0x15c22c8c9e70d4e 0x18d44aa866d018e 0xcc61a583310702 0x13e42d782eb0f81) (w 0x16a41e8877b0562 0x1fac3e5853b0b8e 0xcc417e83370b72 0x1aac17384e90d42)) (q (w 0x10f41a586a90d46 0x164428686af04d2 0x1a9c166802b0042 0x67c24f433193ce) (w 0x1dec4ec4571896a 0x1adc19889cc8b23 0x841b787b28663 0x16ba3bdc02b0662))))) (q (q (q (q (w 0x1c4ec85a104a2 0x26542e1882d0fe2 0x6fc18d47c187a2 0xe744c0851908d2) (w 0x143435782690f82 0x1ecc14a82e709ba 0x1a8c21e877b0d4e 0x1aa424482cd0d12)) (q (w 0x8425885230696 0x257a18dc02b0662 0x862286c365131a 0x19b43da8235018e) (w 0x73c229807b1372 0x6440dc81a50d3e 0x1dee0f084b10a46 0x26044ce846d1371))) (q (q (w 0x1ece35687ff04c2 0x1a7c456841b0a41 0x1ecc1c0863500ea 0xc8c19c806f08a6) (w 0x1dec24e849f05fa 0x173c2e185750fe2 0x1a9c25885230696 0x1a8449d86ad0a1a)) (q (w 0x1aa44bd84dd09de 0xcc425885230696 0xc6c35880210056 0x73c46683388f67) (w 0x91c2bf87e10fe2 0x7d431a869f0232 0x6fc4dc81fb08a6 0x5ec26084dd03c2)))) (q (q (q (w 0xe744c08519043e 0x148c1a586a90f66 0xcc428686a70962 0x114e35680210056) (w 0x10a420884430e9d 0x13bc350877b09ba 0x16e42ba87cb0f02 0x127417e83370b7a)) (q (w 0x1abc1fb82690936 0x1ac428686a708a6 0xcc429184b10636 0x8401586ad0696) (w 0x2ec4a3431b8d52 0x45c08886510cda 0x9a44974331820a 0xd4c2c7444384c6))) (q (q (w 0x110c2d782530b3a 0x122435186ab087a 0x114c1e6825288a7 0x54a1e6c4890886) (w 0x25642e18463105a 0x1a2435183d1132a 0x444019445385ce 0x10541ea85430012)) (q (w 0xfcc3aa87c50baa 0x1e843be85ed0be6 0xb4c00e88bd08c6 0xb9c35186ab0b52) (w 0x9a4229834d06a6 0x1e842c683f28067 0x20b444585ed0822 0xd4c1a680330b4e))))))) (q (q (q (q (q (q (w 0xb2c357826908a6 0x1adc24486a30d56 0x1ac42da86a70852 0x1f1448485908067) (w 0x17b42f9882d0fe2 0x1abc27c8269090e 0x1a9c16582e70066 0x1a8c35584290b6a)) (q (w 0x139c35884890d12 0x267c3a740338d6e 0x222414e82cb85ce 0xd1444882631256) (w 0x114e354830d0682 0x862260c2e70f81 0x26e4493816b109a 0x147c0f081f903f6))) (q (q (w 0x1adc26d84e10662 0x49c011804683f3 0x186c4dc88450026 0x12542f4404783f6) (w 0x90c49383970736 0x11c271851f0662 0x7e425284b509fe 0x173c2e285890c1e)) (q (w 0x10b433640478d6e 0x41408b81110ca2 0x174c02383d483f3 0xb4157846303f2) (w 0x1d3c16988bd053a 0xd341a982e70d56 0x110c26083570c6a 0x1a9c35186890912)))) (q (q (q (w 0x1ac427486a108a6 0x1aa401986b709ce 0x11e010802b0636 0x194433680c1128d) (w 0xf5408281170222 0x130402387cb0b92 0x122434486a305ce 0x1a8422986a70886)) (q (w 0x1adc27386b109d2 0x84354831b0066 0x120c35740478056 0x1d3c45e829d05d6) (w 0x1a8c35587cb0a76 0x1a7a121c2e70d62 0x14dc0f081e30c0e 0xfcc20b8247028e))) (q (q (w 0x222c2f685d5050e 0x169c41685950b26 0x94c1e68353079e 0xb9c12185850b72) (w 0x131434486a30d56 0x13ec27486a10912 0x110c1d1839f09f2 0x11c1ce89b30d4e)) (q (w 0xcc35b84e70d62 0xac01086a90636 0x22d43e482468067 0x1efa023c1e1043e) (w 0x11843288487022e 0x11c28c85170776 0x137c46886a905ce 0xc6c25884db0852))))) (q (q (q (q (w 0x8401985230056 0x90e0df893e808f 0x260428c817b1381 0x234426f8047073a) (w 0xc6c01985230962 0x23a2019c0210056 0x6e44dc40478afe 0xfb422e849d02d6)) (q (w 0x1d541678411053a 0x14ec4c94253905a 0x23a42bf858504a6 0xdec29384df03c2) (w 0x84019802b004e 0xfb422e4253820a 0x1d541678411053a 0x6940ac4287905a))) (q (q (w 0x23a409688b682b3 0x41435b857f0c36 0xb449b42eb8ca2 0x20b414382d302fa) (w 0x26e40b5815905d6 0x1adc12984b509aa 0xfac21b82990852 0x1abc2da86a704d2)) (q (w 0xf8c1d886510866 0x9c1bd82930a4e 0x94e01980210056 0x6c004835110b1) (w 0x237407a833b082a 0x1cc2a687f10eaa 0x7840ac88b6850f 0x18d4143857f11d2)))) (q (q (q (w 0x186c092812d0cda 0x9a4328825305c6 0xf8c35381050762 0x1ac435085b507d6) (w 0xa4c35784e709d2 0x1aac2148433086e 0x9fc29386890d46 0xcc015802706f6)) (q (w 0x22220acc6b70042 0x20b42f882539122 0xfac08288e90afe 0x1d2c1d882890ca2) (w 0xdec293830d1366 0x14d2175c1e1004e 0x162c1f984170012 0x118c2d7859d0b42))) (q (q (w 0x23a42c0860f09fe 0x4141d88651108a 0x1a2435183eb07c6 0x78426d84a50912) (w 0x743aa82130d5e 0x110c41682cf05a6 0xdec27182eb0d4e 0x840198527004e)) (q (w 0x56435b84e70d62 0xcc01384410056 0xec44a442eb8056 0x149c1f583e3020a) (w 0xbac2bf844103c2 0x9c1bd815909c6 0x1adc010802b0a4e 0x6c45542eb8066)))))) (q (q (q (q (q (w 0x3d4078800907e6 0x98c03784150822 0x1224186874b068a 0x1a9c22182868637) (w 0x183c27f84810636 0x15fc2c0854d0eaa 0x19b431a884511d2 0xec4092812d0ca2)) (q (w 0xfac1f1861b020a 0x1abc17582df05c6 0x78427386b10426 0x56426d84e3094a) (w 0x149c34486a30d56 0xac013837b04fe 0x56635b80210066 0x5641ce85270955))) (q (q (w 0xcc015802706f6 0xebc1f141598042 0x12c426d8293050f 0x9c293837b02b2) (w 0x86010802b0066 0xae01b811d01fd 0x1a92019c5e91375 0x9f20acc0211306)) (q (w 0x1e12175c2d70516 0xa944dd431b8646 0x2bc06288768663 0xb419b82fd0736) (w 0xd4616b82d904c6 0x1e121cfc17702dd 0x26421d1c32f064e 0x8444943cd86ae)))) (q (q (q (w 0x10b64a18260879f 0xdd63ff837504c1 0xca220c059042d 0x24d40fc40338556) (w 0xbce179861a83f3 0x16c1a344438ffe 0x17e2229c5ab04ee 0xc6a231c26108ce)) (q (w 0x9cc16b431b8652 0xaac1ec87848903 0xf643ff88d487b3 0x1ab415582d704e6) (w 0x120e01086a508ea 0x139435b844307b1 0x120c01086a50d5a 0x141c01944438d66))) (q (q (w 0x11d4155845707b2 0x1a940ac844307f2 0xa543c340338042 0x1a6034806282b3) (w 0x26c2221c76f07a5 0x73a019c6b30066 0x1ec07a44838922 0x1a8406488888923)) (q (w 0xbcc2e944ab89d2 0x11d41ec8351058a 0x7e401086a50556 0x1a8415584ab0d4e) (w 0x170c29f87f109d2 0x1a9435b86a90b9e 0x1a82179c0330042 0xf4c27481f983f2))))) (q (q (q (q (w 0x1aa401086a505e6 0xbce35b89cd0d6e 0x8435285231305 0x12ae186849a86a3) (w 0x12721e7c523079d 0x135624d84c180c2 0xd4425883cf07ee 0x13fe15f888e89f3)) (q (w 0x7e61e984ef03f1 0xcc35a84f905e5 0x1dac14982d689f3 0xaac2f285d304e6) (w 0x27b22a1c47907ea 0x13bc35083950352 0x13bc35080c90626 0x8435285430d62))) (q (q (w 0x162e1dd84648b03 0xc4c336810b0ca2 0x16041794037806e 0x253c0d945818066) (w 0x26a421e82ab04c6 0x129424d83ed07ee 0x171c3aa87670eee 0x122434486ab0b86)) (q (w 0x45c48941b38d5e 0x1a9418981b28b1b 0x13bc35841b38042 0x163416c86a10556) (w 0xf4416f861b006e 0x8435281b307a6 0x694433403789e6 0x133435084a5093a)))) (q (q (q (w 0x171c3b384ef0eee 0x1ac41fb81f90856 0x1604357803708ea 0x8435284f905e6) (w 0xd1201bc0330d52 0x27920d9c311011a 0x1a8415581f98626 0x1a9401986b709d2)) (q (w 0xbce35b89cd0042 0x1ad21a8c6b506a2 0x14621e7c2f3079e 0x13bc350824310f6) (w 0x12740dc89b90f6a 0x1ac41e783f70936 0x12c426f88d106a2 0xcc35a82f30a46))) (q (q (w 0x26ca121c0370696 0xbcc356874b10fe 0xd2c12184c50bde 0x1aa401086a5006e) (w 0xa9c16b40378066 0x95415389668487 0x95412d838285af 0xe0e0d4821c86a3)) (q (w 0xf3e24388b907ad 0xdc27cc39d07b1 0x11922c0c0210d4a 0x304496458d8626) (w 0xe5c15589cc8b1f 0x163c01086a50d6e 0x1aa435b83a70ca2 0x24122c7c037073a)))))))) (q (q (q (q (q (q (q (w 0x107a2c8c05f00ae 0x26641eb415982b2 0x16be0fd84e28b3b 0x16044d845b5886a) (w 0xb1c13045c58d66 0x13240f585368b93 0xe7418989de8ba7 0x163c2a186b1006e)) (q (w 0x150e01086a50b8a 0x16041fb83130f1d 0x150c2e28037073a 0x1f5c107847e806f) (w 0x146424e817b08de 0x1ac401086a50a2a 0x31c15d869e88ff 0xc4c1ca88df015e))) (q (q (w 0x1ddc35086050a7e 0x22407e42bb89de 0xc3413883408a87 0x14941e084628b03) (w 0x163e292852088c7 0xaea2e2c03705e6 0x1abc1fb847f094a 0x1ad435385c508f2)) (q (w 0xcc013837b06d2 0xf641a581050d62 0x14941d783e307d2 0xdc17687df05e6) (w 0x8635680210d4a 0x1e1a013c0830201 0xaac364403387ea 0xd434f403789ce)))) (q (q (q (w 0xadc18f85608577 0x1ae2069c0d301a2 0xd1a15bc4e9018e 0xc4c1cd42ed86da) (w 0x139436486cb0556 0xe9c4ab42f389ce 0xe9e0b68382863f 0xadc35c86c90d96)) (q (w 0xade27484e709ca 0x11fe34f80350c39 0x18da2b0c1ed0d99 0x98c4184085810a) (w 0x17161a283490696 0x2122f7c16d0439 0xf2c366880106c2 0x3fc092861c810b))) (q (q (w 0x1e422f8c47f018a 0x170c1e985f3873a 0x1afc1ab833b0fe2 0x1f402d808b0c6e) (w 0x3fc082810300de 0x98c2f886c1018a 0x183e23f851f05b6 0x1afa179c0c505e5)) (q (w 0x1f4045863706ae 0x1a8627486b88d13 0x127c20f82ab07f5 0x10a425286c705ba) (w 0x1334265877104c6 0x1afc3b381ed11ea 0x16404585c70c6e 0x2141eb807d00b6))))) (q (q (q (q (w 0xbcc36785230d9a 0x1bc28f860f05be 0x31407f81050206 0x2162f886c108fe) (w 0x129424f848d0d95 0x1fc43b383390996 0xb9c1eb85c30b8e 0x1bc29186cd03da)) (q (w 0x21435e80ff020a 0x1b04344805900b6 0x1afc03e86370be2 0x11fc06281030116) (w 0x1b3c15b869e810b 0x139c3644085810a 0xd840f689d6856f 0xf0c1df826085e7))) (q (q (w 0x17c615385fe88ff 0x8722ffc0c70735 0x512307c2190376 0x30410c46898d8a) (w 0xcac191849a8d4b 0x1ab60b682188d57 0x25fa357c3f50d55 0x6ec28c46b1818a)) (q (w 0x1dbe40187748d6f 0x10823bdc3291119 0x47c07f477d82a2 0x1fc4429478f8172) (w 0x1ed641782d08f67 0x6323dfc1a9042d 0xfd44b647c18072 0xa5413047c9939e)))) (q (q (q (w 0xfd423986af12de 0x21360d485e6908b 0xf4a429c151030d 0x5e401448598b86) (w 0x982433c0e301ca 0x12ba43bc7d704e6 0x15ac2fa819909d2 0xacc243456b835e)) (q (w 0x177c3e682e3059e 0x622159c7550bda 0x1ffc1ca4189828e 0x98419483948beb) (w 0x22c062810290f7 0x9060dd824090ff 0xe6c1cb832509a5 0x22c41443258512))) (q (q (w 0xd14145827a89a7 0x20a6187827b8692 0x21ea446c30d0945 0x5540ee487b91b6) (w 0x182e30581da9127 0xe7e22f839f08ad 0xb62455c08b01f9 0x98216ec2dd064a)) (q (w 0x9dc212432584ea 0xe662888398916b 0xd241a2827510f5 0xc14194834490f7) (w 0x31402d8102916f 0x2ec1dd83969173 0x235602d849e919b 0x242613083070be9)))))) (q (q (q (q (q (w 0x1352489c4b11221 0xb0422f49278962 0xb9c311492b88b2 0x24be0b68020925b) (w 0xf5a1e7c2e7079d 0x823dac2e70f6a 0x1ec19c493188ee 0xaa41d68396926b)) (q (w 0x24fe4988520926f 0xb42473c07b11cd 0x31c10e494385ce 0x2526062880e928f) (w 0x5124a7c16713a5 0x1eb42d249578cfa 0x1f440c4959893a 0x110e22184ca9033))) (q (q (w 0x9e24afc0610735 0xfd4210496793c6 0x25be0ad818692db 0x11ba4bdc23513a5) (w 0x25fe28c85170592 0x77a4c6c17708dd 0x11a422c499180ba 0x26661ff849c9327)) (q (w 0x26a633383610c61 0x135e1a284d7093d 0x22aa4d8c31104f5 0x236c15648ab8186) (w 0xb0444a49b98736 0x145e25885169383 0x155a4e6c15b0319 0x5b422f455788ee)))) (q (q (q (w 0x26561ab899488bf 0x98243ac8751371 0x2924efc2f705f2 0x1fe416749e58026) (w 0x8dc35247f9866e 0x279e06083948d4b 0x27a614a828b0ed5 0x6a44ab8151073d)) (q (w 0x11cc24d84a3096a 0x54433649ef87ea 0x10824f9c95713e3 0x12d44ab843513e2) (w 0xfd426083f508e6 0x273c15389708983 0x11cc33e84c102ee 0x24ac4b8417784e6))) (q (q (w 0xfd4239867d02ee 0x10d4210417784e6 0x11ac4f789570983 0x12d413082a713a2) (w 0x19f40bb849b0966 0x5de13983f508e6 0x27442338313132d 0xfd433e825b054e)) (q (w 0x11ae23987c8854f 0x4ec0b4843b02ad 0x5440c644b588e6 0x1e7c18587848f93) (w 0x9cc0bb82a704c2 0x9e20bbc3f50cfa 0x5444f182a790f6 0x11cc33e895702de))))) (q (q (q (q (w 0x12d2185c17707ea 0x4ec0b48157051a 0x69c02e80590616 0xfd423980610342) (w 0x255c0b4866c82af 0x55c10187a28617 0x27ca0abc3f50bce 0x128c4cb81bd08d2)) (q (w 0x95c4f183130936 0x11cc0ab84590cfa 0x16415344b587ea 0x1eb40bb830700ba) (w 0x55c49584b504c2 0x55e1fa867d08e6 0x19c20bbc35b0a79 0xc4c25181a909d2))) (q (q (w 0x249a153c68707ea 0x55c15384b587ea 0x1a1c27487a282af 0xc2c1fa84d50972) (w 0xfd4239842702ba 0xca153c1570ed6 0xc2e23982570966 0xc2c4cb843304c1)) (q (w 0x68424d895708d2 0x109c0ae867d00c2 0x24ac22c81570ed6 0x6861fa8473054e) (w 0xc2e4ab84690985 0xc2c09f84b908e1 0x12743d682610866 0xa9c22c892b0342)))) (q (q (q (w 0x55c3b5842702ba 0x55e33e847307ea 0xb620d0c2ab05b1 0x1a1a153c2f50072) (w 0x18e2185c67109d2 0x18da25cc6e306b6 0x190226ac6cd06b6 0x1c8229ec35506b6)) (q (w 0x14f629e864b06ae 0x19b638383610c7d 0x1e7e04489910a85 0x14f629e866d0e25) (w 0x191a336c05f0689 0x128a4b8c71d06ae 0x1640ec499187ee 0x14824f7c1dd139f))) (q (q (w 0x55c34149f188ee 0x5760ae818c93e7 0x138a491c1071245 0x85a4fac341051a) (w 0x5440a249f7833a 0x14824fcc40707ee 0xa3c00c49fb88f6 0x1e9e3d386188033)) (q (w 0x1ee24fec16d11f1 0x22541f547b98762 0xcb4035838893ff 0x1dee1b4877a865b) (w 0x207a1ccc32f0731 0x11f4153481f88ee 0x145e2918516854f 0x15aa121c4750485))))))) (q (q (q (q (q (w 0x11ec429456b891e 0x27d61b789f490a7 0xdd24cbc849132d 0xd5c4aa43758a46) (w 0x21d6062887492ab 0x10b22eec2550bb9 0x11d42e8442d8a46 0x1e2e1db878a8ba3)) (q (w 0xca179c11905e5 0x1494256403388e6 0x280636d8144895b 0x1eb63d684c30939) (w 0xa9a41ec47b1079 0x9e43b542a78556 0xb7615582dc9407 0x1cf20a5c00f0295))) (q (q (w 0x150a502c70504d2 0x69c0ef4a07816e 0x278c21d4a098112 0x20c07e443b8842) (w 0x1ea601a87a89417 0x11c622c892b08e1 0x24ae39c842b0e89 0x283639b842b0e81)) (q (w 0x109a507c7310289 0xc9c1a2442792ce 0x25660d2895892cf 0x15ea508c4070289) (w 0x18410b41398272 0x135626a86be8af7 0x85a509c42b0991 0x274a4afc0c912be)))) (q (q (q (w 0x2c429a4a1582da 0x28660608396942f 0xb8622d82e108b9 0xd141a4828b111d) (w 0x286e02b821c88b7 0x76a50ec29d0735 0x9a44ec4a1f811a 0x9f6155827c93b3)) (q (w 0x55e34181570d01 0x2842510c197039d 0x85a511c1f103ea 0x148c28c4a258462) (w 0x238e29188e3144f 0x1372514c7290289 0x1844dc44dd8962 0x13b427586de9457))) (q (q (w 0x1ec038863e945b 0x19c403986d4945f 0x1cc35f4a318c72 0x512517ca2f0c6e) (w 0x1c940a24a338e32 0x236c22d83948e4b 0xa543a54a35861a 0x16424f4a37851a)) (q (w 0x28d451b8261065e 0x28e6186839511b6 0x223251dc07b03a1 0x1ec2aa4a3d80ba) (w 0x140c27487228aab 0xfca51fc49b0726 0x24743bb82e31282 0x1f2c3c08767059e))))) (q (q (q (q (w 0x1c1c2bc857704d2 0xa740b28a3d0416 0x1e0c51f84590df2 0x1c5c37584ef0e3a) (w 0x128c0c884890a3e 0x126c28080af094a 0x27ba0b2c4f311fe 0x10540f08807028e)) (q (w 0x23fc3b3888b0992 0x1c8c291840f0eba 0x1d542fd85d28417 0x16542ea83f3123a) (w 0x1c5c375834f06b2 0x103c3ae88ff0d22 0xaa4130827f0a46 0xb3c1718719096e))) (q (q (w 0x129438e820b0b4e 0xa7437c870704d2 0x13b438f84ef0f06 0x14da105c4e90e46) (w 0xe542eb81650442 0x1dfc17e83ed07e6 0x1a4438b820b0bb2 0x9a428184a511fe)) (q (w 0x13bc3c186f90e0e 0x13a439184ed0e3e 0x82e28f876482cb 0x27aa0c7c18f0041) (w 0x129447f877f04c6 0xfb40b2830d072a 0x1c8c28085030416 0x1c7c277871d09d2)))) (q (w 0x22441a58a3d09da 0x82c0b2830d072a 0x13b438f85010a06 0x13a439184ef0e3a) (w 0x17402c8a3482cb 0x1c7c186849f0e32 0x105c16509da 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1787965338231586822),(3,1012735900393213761054998544407),(10,954875282531164297),(12,109412682432649),(16,174),(19,824246703410585742),(21,932332544577454225),(25,74962366992199753001402566),(27,932356735510749238),(35,1855551769711738909),(52,7859258829188887683222),(66,141299459285046),(105,25942769225122153660684405521167855158816384720922),(144,1099011914909311157),(151,1071985919097937995),(156,174279304314914),(165,161632974454823),(166,161635054706694),(169,6774587275089417742384949163737111),(171,1040418382992457758),(172,74962182506742967994884294),(174,1071984816164249742),(178,9482729958947630612539),(187,4464634531228745654297),(196,1071952929991278631),(199,130853293572238),(204,1378164162030895155),(208,1071985917890781326),(217,133605160050871),(252,16309108923),(261,9482635378407653507131),(265,17181794535),(274,1441220604195176480),(288,1135011021960085660),(289,1058460275534569670),(297,1094493471136956618),(309,1117027414004367539),(310,12027664488512367419398),(311,12027736550504451858438),(317,1035946125889749142),(318,71939757272730655384002760),(323,1153060607929024720),(337,1486246156249423882),(339,1058469621383159953),(345,1616849446132883526),(347,128655075287094),(348,307042076882518961542083969090),(349,819742553087795254),(357,3579082724901047025696),(363,8671005660219488985293),(366,8781708650356396998798),(368,1090000867967975594),(373,71939572746743123132670154),(374,1013428126947156118),(375,1026937277300465809),(377,544988887400284185),(383,1837526927184322570),(384,185825116192851),(389,138550948642846),(397,129207180632271),(399,4612122915973512822813),(402,8523422700980582056135),(406,74961665934843113161072789),(408,14765646029),(417,1139544311555645621),(424,1117015867454570701),(428,122408203798455938494070850),(434,1121521666105204940),(435,14430150809),(442,9335174027361922941128),(444,102816619479190),(449,133603213525146),(460,134706416558269),(463,8781708649256550088878),(465,134705946730703),(467,1094503914618085530),(468,307039356319737415769300418588),(480,1139536065151606984),(486,12618009843415447429145),(487,3984965147614729855008),(492,15772385487),(494,8302003222548709589142),(504,194620672491619),(505,194621209395299),(507,15705358563),(508,16242229475),(509,16242262243),(511,16040878255),(529,71939646596776409152479401),(531,8781690634858846077094),(534,76473745623141674552754376),(535,12618099930801560543254),(536,1621361843598311496),(540,9335151509363786260680),(541,9150657044280012767398),(543,15772426445),(544,103366643630231),(545,36574286124867380446691360),(547,9445872505652396794013),(549,9445854489604351516841),(553,127008090284239),(557,8412710711340798935190),(559,8781708649256550097071),(561,626472622208501129055070486728),(562,14765670557),(565,9298253517067185127626),(567,130307833036972),(568,9298230999068712468650),(575,1026944424931295389),(576,8781690624962771632329),(577,93696068076206599713513494),(584,10551929453568162258958),(595,13872496542212319518776),(597,134156727894231),(598,76473561155699288189870284),(599,13724936101522781667380),(602,1139547611231772903),(604,9150422813659485626426),(605,14764630091),(607,1117027414004367540),(608,9187550532427431878822),(609,1135043461982617780),(617,14429716639),(618,9150548930945954291766),(619,75264598357019869989716118),(622,9445872513350522175672),(632,1837536825339363386),(636,15772278877),(638,1153045213960863904),(639,1026942225639629000),(646,9335174031210213744855),(651,1139547611231781052),(661,1751936541212622854),(662,8781686124661679145102),(663,213311967100962),(664,4206308040657842102306),(665,1823994135250550790),(666,1842008533760032774),(667,224856839192610),(668,3449143),(669,3481969),(670,1117015867252736089),(671,3547423),(672,1860017436120989718),(673,100616052662426),(674,3547417),(676,3416349),(677,3547421),(678,3383583),(682,10588822941716789379103),(683,1058448728514674830),(684,216060746170402),(685,1783493629810917434),(686,3187015),(687,125359158263965),(688,1116992766971658265),(689,3186983),(691,3350823),(692,963869287847886934),(693,222109201236019),(694,2892087),(695,29319845686869884500394006),(696,1121529911972421813),(698,3547447),(701,116011094728858),(702,136355885244595),(704,1094493471136932041),(708,3547457),(709,16980263069),(710,16309256349),(711,16980492513),(712,127008023109787),(713,14942313105852063088706),(714,15052993570294320398402),(715,3318099),(717,3187019),(718,36574286156395326617550880),(719,136355885326525),(721,139104597319868),(722,1135043461982617785),(724,12322888965331752706122),(725,1040450275608510671),(727,9445854489604351402137),(728,7852212275),(730,9445854489054595588249),(731,1117027414004408500),(733,3514711),(735,500916249595990120877827675837286534676546),(736,3579060201952221806617),(738,532377691032703401500782886926),(740,1067478470241165512),(741,1135043461982617789),(742,1139540463198109884),(744,1135036313881927884),(749,222109000089699),(750,8781686124661746294989),(754,1139541563380875469),(755,16309305522),(756,9298230999068712870090),(757,1693419988130267197),(759,1058448728716075162),(760,1058459725644292241),(761,14094164061),(762,1139536064144801946),(763,205065629892642),(764,77380587624863328548651220),(766,37481017459632091190165538),(767,115462278439071),(771,1094477526137757862),(772,1441184320109936669),(773,1035928531555958934),(774,1135011022027186332),(775,102816485294234),(776,1053945129088696474),(777,9445746394417000464541),(822,118761685475478),(836,819754099772031030),(848,102266796220470),(850,139100771664029),(853,133605831155925),(854,1058449279075868826),(855,1094503917571219669),(856,10671562894),(859,9445872510600199184563),(914,1035926881885814886),(933,133605160050886),(934,1585386372356243487),(935,1504255607157899334),(936,125359158403281),(937,1071970524325290126),(938,3383655),(939,1445712111812001830),(940,2629919),(941,1445673074652561430),(942,1117019166458323040),(943,2810177),(944,1382641371768242182),(945,36574286156398625823326246),(947,3449209),(948,3088705),(949,1094503917638443206),(950,1026940026482163865),(951,1544788004408262687),(952,36573806509514864780902425),(953,36574286124865180886564896),(954,1585320401054597151),(955,1693419988130259032),(956,2892063),(957,1026944424931434711),(958,8781695141208057569449),(959,4464634540025912688710),(960,3481959),(961,9482765999298917818474),(962,129207381934287),(963,74962182506742967994745030),(964,133605428486346),(965,9445872505652799709371),(966,1026940026280878283),(967,1013412731167154318),(968,14765670559),(969,3984965138268276998214),(970,1094478076094898346),(971,87971601768590),(972,10738720910),(973,8966158066798841749654),(974,133603012305049),(975,100616455323807),(976,1657393389329047629),(977,1058439931279917086),(978,108205613165563492789141574),(979,123155906691105),(980,1013406134097330321),(981,1396182408629731366),(982,9298276039463032750258),(983,8412710711340798976150),(984,13872496536165005320217),(985,1544801199621603384),(986,3579064710502537232398),(987,914316493377355804),(988,9445759910160127729818),(989,8781695141208057634991),(990,1139547611231568050),(991,133603280773274),(992,1071970522513064081),(993,932341340871843994),(994,3514721),(995,2892097),(996,1071983716652621966),(997,3481935),(998,3514703),(999,1008927823102967904),(1000,1026944424931369167),(1001,9335079445721024561305),(1002,1040449725382910154),(1003,139102114128026),(1004,1071983717189542058),(1005,9445872501804441534618),(1006,1153060608197214364),(1007,1026944424327389391),(1008,3383607),(1009,4464634531777025081376),(1010,2629943),(1011,1292563883072208918),(1012,140754468774108),(1013,3449175),(1014,2810143),(1015,26599578080272879938953242),(1016,3383639),(1017,3088727),(1018,73752592536779443454320793),(1019,1292563883072307222),(1020,26599578134329822517215302),(1021,1117010367546572857),(1022,1040432131183337622),(1023,139103523545288),(1024,9150593984536427307062),(1025,2892119),(1026,9445854496201354182809),(1027,1117015865104793657),(1028,14315123807345938333762),(1029,140754468774076),(1030,1135006073687965820),(1031,87971601793177),(1032,102815075917977),(1033,9445872513350522044600),(1034,133606032556210),(1035,16309330098),(1036,102815008759950),(1037,14497276054),(1038,1071985916481233062),(1039,1062978718233223343),(1040,932341340804694166),(1041,17181565103),(1042,1139547611231699122),(1043,1094504467595583658),(1044,126458267287702),(1045,1071983717189542030),(1046,3383631),(1047,2892111),(1048,29319698112943135964528654),(1049,9445872513350522175704),(1050,2744607),(1051,2941271),(1052,1508723469435748366),(1053,1044962120432017583),(1054,1040432130981970062),(1055,138548934582331),(1056,1035930179346415677),(1057,1089973374874959933),(1058,601709892008019875145216278732),(1059,1612355193964904486),(1060,16309330130),(1061,102816686727321),(1062,16309305531),(1063,716158662750707862),(1064,136351858475181),(1065,127005338452137),(1066,102816753819802),(1067,1071959527396843662),(1068,1855536378965327904),(1069,3689646080906900881414),(1070,1693481561117065272),(1071,13872496542762679066649),(1072,9298167940976341516444),(1073,11806758478171301412896),(1074,136349642858551),(1075,66498447071048940483936400),(1076,120960373448863),(1077,1117005962520502327),(1078,1058469070285135968),(1079,1693419987257720888),(1080,96723511441667733122908192),(1081,1139536064144818376),(1082,128656686186655),(1083,76473081513324626279194778),(1084,2213861520664204410902),(1085,8523422700980447428758),(1086,14765670587),(1087,14429708430),(1088,1153060608667254965),(1089,1071960626908471438),(1090,13892837519),(1091,972895730905194646),(1092,133605092835482),(1093,3449191),(1094,133605831139506),(1095,1026942225639637192),(1096,118761685926043),(1097,1040432681274695830),(1098,1026944424662982860),(1099,9445746396615687790749),(1100,5192861427202936655546904850555030),(1101,1121521666642092236),(1102,125359426871496),(1103,13872496542762007986201),(1104,1693488158186733624),(1105,8296213655892576140887563882840074),(1106,8486326530506415726742),(1107,1896046233139953686),(1108,9445872510601139028172),(1109,118210050654367),(1110,1094477526070509718),(1111,72241730450702581410390176),(1112,1094477526070542490),(1113,1153045214430568608),(1114,8781695141207319634086),(1115,121510465020054),(1116,14161272974),(1117,133605160050838),(1118,55497419007051623021921723318199173186),(1119,139103993176218),(1120,9445746396615687774353),(1121,133605831123098),(1122,123707608785049),(1123,129206576603334),(1124,1153045213423575185),(1125,12986944727638752886809),(1126,139101778206877),(1127,9445854496201354322089),(1128,1153058410180837545),(1129,118211594494102),(1130,134156727500951),(1131,26599578134303431016529942),(1132,103366643826845),(1133,14094540954),(1134,10551929440923711389721),(1135,1094498968359362743),(1136,133056142303399),(1137,1139547611298758829),(1138,1053963273178300620),(1139,26296202859679909463449614),(1140,1441220603993653277),(1141,1071983711954198567),(1142,14764630043),(1143,103366643826847),(1144,1288108110657085466),(1145,1544788004408262688),(1146,29319698144468883111936022),(1147,1026944424662892697),(1148,134702725243050),(1149,1292586425275514912),(1150,10551803340134145040406),(1151,1157548257859010656),(1152,87421711687822),(1153,133603012305055),(1154,1040449725517127830),(1155,77682819057231393572929642),(1156,9335147001364501561498),(1157,9445872505652396908717),(1158,716156463458951310),(1159,222108060123170),(1160,1099011914909311159),(1161,9335174031210079281335),(1162,87971601817742),(1163,29319698112943136233275424),(1164,8597223194669492920498),(1165,16926990841650492131721238),(1166,1612355193965133894),(1167,29319698112917294823981078),(1168,1657384043480358991),(1169,10551785325185745502233),(1170,12986944725439193096224),(1171,139104933011682),(1172,86446313061697219199238175),(1173,1117025763930816617),(1174,113259362132049),(1175,15772115115),(1176,1958123),(1177,6825840306605026410528),(1178,12617969311018801094687),(1179,129207717437594),(1180,1585320401323024416),(1181,1585320401323098191),(1182,4464575989931013570585),(1183,2097387),(1185,1504255607157899278),(1186,36573991003987097997140038),(1187,102816283967647),(1188,10738720921),(1189,130307833028780),(1190,1094496219781808283),(1191,103366643802285),(1192,1589839391696879645),(1193,202324166148200),(1194,3579060207452397232153),(1195,810742502202261534),(1196,76171477315281164759933111),(1197,8486475169637500305608),(1198,26599578134303431016529945),(1199,13557530811),(1200,16712057057),(1201,15906521293),(1202,10551929453568162258970),(1203,1103500670391722134),(1204,1153051811836002509),(1205,9445872510601139028171),(1206,8966189605742343676070),(1207,1071958427885191337),(1208,8634085116382599127127),(1209,2515308503280075497729613917339700),(1210,29319845722928921511723030),(1211,77380440005868694613459113),(1212,71939646596776410226475208),(1213,139100771688618),(1214,103366642786331),(1215,9445872510601138765996),(1216,1139547611231781084),(1217,17181794511),(1218,4464580488581496635424),(1219,129207717478605),(1220,9335174031210750705864),(1221,128657626087628),(1222,130307833036971),(1223,118761685827607),(1224,1094503367748239538),(1225,9335124487216131580074),(1226,29319845718421472788291606),(1227,9298276039463033012434),(1228,1099011915781652655),(1229,1121521666105114777),(1230,1139547609687875765),(1231,1508759207657734176),(1232,1860039977720168518),(1233,11437373169657520209951),(1234,7626978369978758221476110518386720),(1235,118761685926067),(1236,9150287705671201398812),(1237,8357145115710218356738211564683296),(1238,849304247537269564589394559008),(1239,133605831098555),(1240,1094501167718318230),(1241,133605428494551),(1242,1094478076094898330),(1243,1026924631305846952),(1244,128656954998938),(1245,1802442),(1246,827042477460455760500823244872),(1247,1071984270166999079),(1248,8744783635362990448843),(1249,139104932946151),(1250,2744641),(1251,77380587624863328548651225),(1252,1441205211099496473),(1253,623996742166823858302160109778),(1254,1071958427885183118),(1255,101167352037527),(1256,1094504467595583690),(1257,12617998506),(1258,1139544311555596466),(1259,3579082729847909711904),(1260,465561775529117575319551556915063255744546),(1261,14765711547),(1262,1139545411805470890),(1263,1026944424327389329),(1264,103366643867802),(1265,1071983720075436198),(1266,65289410570967669760229521),(1267,120960373448861),(1268,1094503917571219657),(1270,76473524203656097062863002),(1271,12349530278),(1272,17181794479),(1273,1058472916629209118),(1274,9445854480258100175032),(1275,103366643851418),(1276,8634098642579275219111),(1277,17181761711),(1278,1103511113872875695),(1279,77379665184062006355394720),(1280,837768498281513018),(1281,73450914556265487358607560),(1282,9298194954321929101383),(1283,100616052662429),(1284,133602945056927),(1285,824246703410593945),(1286,1117021365884239977),(1287,1116991675178483832),(1288,124806650757288),(1289,1693419988130259000),(1290,129205234262191),(1291,123615100178952994481725446),(1292,120959836577949),(1293,102816283967639),(1294,14094123083),(1295,118209849516210),(1296,11437499272096421175318),(1297,1121521114201645228),(1298,1139513522210095258),(1299,1139547611298758844),(1300,1053941280395296874),(1301,128656686342298),(1302,15704998003),(1303,963870386016215063),(1304,7896044219949998620695),(1305,1008905284121591904),(1306,1094500068206264470),(1307,133606300901577),(1308,1094502817858248858),(1309,11437373169657520111647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457765,get4 s2457765 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457765 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eac0a381870d51 0x9a448e85e10aea 0x1b0415584550df2 0x147c02e81a70736) (w 0x13a4277871d11fe 0x126c1f6820b0e0e 0x13b438f849f0322 0x13b438f831302ca)) (q (w 0x5940d486d682cb 0x1aa402f85ee8417 0x82c24e849f07ee 0x59436b8505081e) (w 0x1c7443684588417 0x82c38f83f909d6 0x1b5c207851f0a12 0x3243df420b82ca))) (q (q (w 0x285438e84eb0e3e 0x59436b820b0d52 0xb8e0b589928417 0xc4c10e845511bd) (w 0x24421a7c0c903f2 0x128a20ac95909a2 0x7e4189838308aa 0x1c742bbc1a90192)) (q (w 0x1c8c27284e70e3e 0x5960b286d70416 0x82e0f2810d048d 0x15e60d388d503b5) (w 0x136a2e9c05911a9 0x5ba26dc40d0812 0x115c22e878b08ee 0x11760d2849e82df)))) (q (q (q (w 0x11461ff845102e1 0x6822ecc26905a5 0x27f409041a188ea 0x139427487110daa) (w 0x1b540d487ac8243 0x139427481210e22 0x7b44e441218e2a 0x1aa601a87988d23)) (q (w 0x41408886770c4a 0x1d960b686a48e2f 0xf523c5c44101f9 0x16543ccc2e90b7e) (w 0x14da436c35d06be 0x1e642c948d5836e 0xd7c24583f30baa 0x1f1426684c906ba))) (q (q (w 0x16142c387670a76 0x175621582470b06 0x5b422c850913a5 0x8842ea47998a3e) (w 0xfcc2eb853703d6 0x1c5c3cc86d509da 0x48427985250e0e 0x1a3c38486e90d4e)) (q (w 0x486387871307da 0x1164238817b13a5 0x11c628f816d07e7 0x17f22eac7990d4d) (w 0x1334264835d036e 0x16c46f45fd848e 0x13bc42686d48f33 0x4841f7871107da))))) (q (q (q (q (w 0x44440886768243 0x1a44123863f020a 0x204627486d487df 0x1c3c47fc6a708e2) (w 0x484291871507da 0x484291871509ce 0x24961af89248243 0x1c3c27983ed11fd)) (q (w 0xd43c748ff89ce 0x250605e89f68f1f 0x5844c9c9cf1125 0x5863dd81550876) (w 0x1c341f689c98a3e 0x5324e7c5230242 0x1eac0e7800d801a 0x64c123857f0fc2))) (q (q (w 0x175c2b385370442 0x484347870907e2 0x149438387170e26 0x148c4e787fb0d7e) (w 0x1b5427788ff0e2a 0x175438741218d4e 0x48447f871507da 0x13ac426871087e3)) (q (w 0xfb409083f10bab 0x10840ae843a8243 0x10ee05b880e87e3 0x1bdc31280390341) (w 0xb6a2ebc2df05ce 0xc4c43e480f805a 0x148c2748714909b 0x273e272871091ff)))) (q (q (q (w 0x1b540b680c90706 0x1a9c291871511fe 0xd407f48ff8e1e 0x24740a5841293d7) (w 0x1f0437b414b8856 0x24742098267028e 0x99e21581210a3e 0x273a3e0c8110e29)) (q (w 0xe0a408c71507ea 0x20441fc89f78192 0x1a9c3e0847102da 0x5a441344718e1e) (w 0x275424e85690a02 0x51c0a887ab0322 0xae424384290842 0xf541eb835d06be))) (q (q (w 0x161c3f0853b0f8a 0x1c24374857f0b0a 0x1c5c279870f0a3e 0x1632210c5250e0e) (w 0x88c32d87c18776 0x1c442eb8421048e 0x272435f87fb09da 0x1c1c38b88ff0e26)) (q (w 0x1a9c38784710a4a 0x20461ae82b88843 0x52c266856710d9 0x1d543b3853b0f8a) (w 0x15fc2c185850b0e 0x158c0a545678856 0x8842fd852f0eaa 0x10ac2b382470bfa)))))) (q (q (q (q (q (w 0x209e43683d68acf 0x177c3aa87c50bda 0x14dc29785630296 0xf520a5c56703d6) (w 0x99c26684871022 0x1d543b3853b0f8a 0x15fc2c185850b0e 0x159e21587090dd2)) (q (w 0x14dc29d87c5104d 0x17f411086010c06 0x52c0f38567048e 0x1c3421584ed0bae) (w 0x1a3c38486e90842 0x1c4c38786250242 0x1c1c38b84f311fe 0x108635384710a4a))) (q (q (w 0xfd42f6c4ed0e21 0x18942eb85669023 0x1a9c38b84f30e26 0x1c1c21088110e1a) (w 0x1c3c47f84710a4a 0x3c173826c904f 0x2474209826707ae 0x14ec3e2859910da)) (q (w 0x180430185370eaa 0x91c2fe82210bf6 0x1a3c38486e9104e 0x1c5c27986250242) (w 0x13b4389842b0d4e 0x1c1c21088110e1a 0x1c3c47f84710a4a 0x79c2eb814a801f)))) (q (q (q (w 0x204438684ed001e 0x1a3c38486e90842 0x23fc389870f0242 0x1494383871709e6) (w 0xfba007c6a708e2 0xb9c38687fb0ace 0x15a437b8151029e 0x87c11a82310072)) (q (w 0x5b44e981870316 0x1c1c38b800f0daa 0x1c4c23884f30a4a 0x1894353851f11fe) (w 0x486277800f8e1e 0x3c09085d50da9 0x99e273800e8297 0xc4c06489ed1099))) (q (q (w 0x1b5413387150352 0x10f40a583fb0242 0x11541cd400f801e 0x52e18984a10243) (w 0x1302133c37f09bd 0xefc4ef426d82a2 0x23dc1f7c3eb07ce 0x189432d84219192)) (q (w 0x41408881090e0e 0x43431f800f0e16 0x1286007852088e3 0x6320e9c14703a5) (w 0x1dc29544c1805a 0x1666252885c8acf 0x128423b84ef0e1d 0x82407844a18daa))))) (q (q (q (q (w 0x81445345d58a9a 0x23da2ebc0f10aa2 0x158c29742c7858e 0x17f62f686d48ac7) (w 0x277a38bc11b0875 0x20461f383e906ee 0x1dc2413c4b10a31 0x10cc271485d85ce)) (q (w 0xfac1e1889a90db 0x128435348a787d2 0x23fe25b85188943 0xf8a4f6ca2f0ced) (w 0xb1c4e349fd8696 0xb1e1d783e907ce 0x1b524c9c1551325 0x12ba51ec70f09de))) (q (q (w 0xc7626484cd063a 0x12be0dd81bf03b1 0x179a460c3b11181 0x10ac2f54a3f834e) (w 0x184e30989de8bd7 0x196a520c89b07cd 0x4b44084a438256 0x29160f382469023)) (q (w 0x662523c1e70ca5 0x25f40e741998ec2 0x85c306821c8ec3 0xc2a380b48c1b) (w 0x151e2728664816b 0x1d124bec1670041 0x93419e4a4989ca 0x6340104a4b8492)))) (q (q (q (w 0xb4527c147149b 0x4d609a819894a3 0xb40ccc18b0041 0x15341a5885894a7) (w 0x1ec3fb896490b3 0x4e609c822c8fef 0x1cfa116c461079d 0x1d0a52ac4e709ca)) (q (w 0x24bc10c4a5789d6 0xbc01880b494b3 0x864120821c94b7 0x24bc10e424182da) (w 0xd4c17288f494bb 0x14e40e942e584ca 0x10d421241d38aa2 0x10d627386ce884b))) (q (q (w 0x1d2252bca570e8d 0x1d443c4a499492 0x158431b4a5f83ca 0x1d4319456190ca) (w 0x632530c333145e 0x7ec0544a63829e 0x2126424872c94cb 0x299e37f84eb0e01)) (q (w 0x512534c1710429 0x79c30e4a6b8e5a 0x13ac3944a6d8c5a 0xe941d0859494df) (w 0x101420084c68743 0x101627a87e28803 0x8c07344c789f6 0x13d601280e281cf))))))) (q (q (q (q (q (q (w 0x39a27dc4ed0e01 0x8e407240e78476 0x13ac3414a7180d6 0x29d608b861694e7) (w 0x29de41687f113b1 0x29e60f383550999 0x38a53dc269082d 0x291c3334a7d8ea2)) (q (w 0x21ae43586bc948f 0x29fe34481e7141d 0x8e611d82391401 0x2a0611f817901c5) (w 0x2a0e50084ef1451 0x28b437084ef0e7d 0x1c44275870e950b 0x1b4c27786fe950f))) (q (q (w 0x1cdc50987409513 0x1b7450986e29517 0x1b8c2778740951b 0x1a042778670951f) (w 0x1b7e27486de9523 0x2a4e27784e70dc9 0x2a5635c84ef0d91 0x2a5e34084e70d0d)) (q (w 0x203254cc4ed0d05 0x1d1a54dca0109d2 0x1b8254ec4ed09d2 0x2a7e54e86e509ca) (w 0x2a8608881190c65 0x42e087810b0c61 0x42c31981150c9d 0x45653986808217)))) (q (q (q (w 0xd8631c83610dc5 0x295a36fca930dbd 0x1b7c3a14a5794aa 0x13bc39b47439526) (w 0xe8c2d24a738dba 0x2a8e20d83f68747 0xe5a552c4e90e91 0x102420f4aa78582)) (q (w 0xd2414583889553 0x259c25f4aab868a 0x25c438745b78b6e 0x18e41ab86d492cf) (w 0x2ab6062854292e3 0x137236fc4f30dbd 0x102451c44dd8a46 0x250611789409473))) (q (q (w 0x204a413c523104d 0x72453048138a46 0x8e611b823894c3 0x99a3ddc47b0f75) (w 0x11d413e42678a4e 0xd3e0d4834e84fb 0xae21dec3bd0959 0x149c45342b98806)) (q (w 0x108609384208807 0xef2256c3f50935 0x45c18f43bd896e 0x5be233816e863f) (w 0x1b4a163c525058d 0x187a453c6dd04d2 0x2ac63158aaf89da 0x18e2559c7850e01))))) (q (q (q (q (w 0x2ade3248ab589da 0x2ae632384ef0c71 0xe1e1f584fd070d 0x23f227ec4b90da9) (w 0x107c36e4107820e 0x2aee52586e891fb 0x2af6387835b0c8d 0x207255fc3af07d1)) (q (w 0xd5436b4ac188ee 0x11dc22c46d58daa 0x2b0e4f8874288b3 0x62a4c7c263131d) (w 0x22544ad4ac582d2 0x1b4a563c30d130e 0xd5451944fb89f6 0x2802519c569141e))) (q (q (w 0x2a643384ac994c6 0x28042768a6a9533 0x1b5c276871e9403 0x2b3627686e29597) (w 0x17b436a4acf8e8a 0x17b65658acf06aa 0x2af236ac6d50dc5 0x2b4627e8a8f09de)) (q (w 0x1b5c569c4ef0e39 0x2b5e02b844095ab 0x2aaa50fc1a7143d 0x69c046849f0656) (w 0x206a555c3110366 0x36c024481b811a 0x46431c40db809a 0x181c0c188f895b3)))) (q (q (q (w 0xffc4cc89590f5a 0x22944564183834a 0x60c01047ad834a 0x2b0c01041838a42) (w 0x68c046860a914b 0x14a449f8a568c17 0xf2c29481830796 0x23e629488a48307)) (q (w 0x24320c1c1830796 0x1840ef490d806a 0x4c601a813092b3 0x266656b85050ba5) (w 0x1cb2561c0b90f15 0xe744ba4a6f94de 0x25d61cd839705fa 0xe7e1558475073d))) (q (q (w 0x150c56dc7c11531 0xd541a284a08a87 0x14dc1d04add8696 0x6dc2fb831c95bf) (w 0x2a2218ec4c9048e 0xde22fbc3d705ce 0x49c0704ae1811a 0x2b960d1821c95c7)) (q (w 0x53c0a24ae782da 0x244402d840d06f2 0x13ac3244ae991be 0xe741798aeb8c8e) (w 0x1fe03f805b10fa 0x1fc0eb81e11309 0x5140a783550346 0x8d45748a8714de)))))) (q (q (q (q (q (w 0x278451283f7043e 0x127a03fc1a315ce 0x27c418983950a06 0x2a12576c1a703af) (w 0x13ea577c3f7147e 0xf4c2e1882d0b52 0xe5414e82ab073a 0x2bc603081a70736)) (q (w 0xaac29680391561 0x4bc48b4af388ee 0x4be1738269079e 0x13ea57ac4ed0da5) (w 0x11dc1fc8af3025e 0x2bbc57881d7025f 0x10ac03f84a106aa 0x5145748a6e80ff))) (q (q (w 0x28941fb8235029e 0x68c57389e106f2 0xaac13d41d7811a 0x75c1878aef0736) (w 0x2ba439c4379811a 0xfdc39b823509d6 0x68c57389e1144a 0x2bc6281839489f7)) (q (w 0x29cc2768aed0e71 0xde403f84fb0dba 0x1d8a03fc0210306 0x12940a381e107da) (w 0x127c0ef81db0946 0x2a1409784a086f3 0x1e142838456825f 0x4bc13d89830556)))) (q (q (q (w 0xde41fc8a8508ee 0x24ca097cadd0856 0x210424f81db094a 0x1b7427680bf0e72) (w 0x17c0648add025e 0x60c03f805d00ae 0x444327407f8042 0xeec1ca412f822e)) (q (w 0x13ee11b89e086f3 0x150a3b1c1051559 0x4bc08284fb0222 0x1fc3b1812f017e) (w 0x9a43ab407f8306 0x70404f82008307 0x6cc0ef8063029e 0x2340d38311143e))) (q (q (w 0x1d141188ae88383 0x1d0427384eb0e92 0x5d435a8ae707ee 0x1fc4f081a3043a) (w 0x24e441785a889f7 0xe7414e82ab0e06 0x2b3c18983950736 0x1cec38984fb151e)) (q (w 0x70452b44fb80fe 0x7063058ae703ae 0x2340e08a35159d 0x70603f873109f6) (w 0x7020ebc4770315 0x60c12344fb8192 0x241c0f081470e06 0x1ad44f881db03be))))) (q (q (q (q (w 0x1e120c1c73b0e26 0x2aac13d876d076e 0xfb411181830366 0x17c05f84a30cce) (w 0x13bc3a4805d00ae 0x1b8c5478acf09d2 0x1cc41e581c109f6 0x281c342418380fe)) (q (w 0x41408b81110cce 0x12203fc07f0306 0x12631586490022 0xab20c1c1bd0d6d) (w 0xa3c05441bd9042 0xcbc2d241c18516 0xa3e0d38903093e 0x1cda27dc9cf0e29))) (q (q (w 0x229a2a1c73909d6 0x128a305ca0509d2 0x1c1235ac05d00be 0x46430a46b789d2) (w 0x1d5e17883e28e6f 0x10e23b1c10d0c79 0x26ea417c25508ce 0x23441448418582)) (q (w 0x56655481589053 0x271a152c2a51129 0x29844f648a78582 0x1e2e063878a9267) (w 0x118c44a830d130d 0x18f24e7c3630fd2 0x44c30b49ed86b6 0x29861898790940b)))) (q (q (q (w 0xe0a554c5890c11 0xc943a5414b8296 0xd061448340864b 0xb82178c2f10859) (w 0x1852555c16f02ea 0x44c32a4a05940a 0x42430b4ae98c72 0x2bce095861e95db)) (q (w 0x190257bc1110e39 0x2bdc3404af9821a 0x2bf6086863095f7 0x187a57fc1190c8d) (w 0x1c43ad4b01823a 0x1cdc3134b038416 0x2bf60848afc8e6f 0x2c1617c812d07d5))) (q (q (w 0x19e257fcaff0e39 0x2c1e097865d0212 0x2923f3c7e701e1 0x19d2584c0650102) (w 0x61c0104b0b85ce 0x2c3e1b483c0961b 0x2bf431981130c9d 0x2bf608486688c67)) (q (w 0x85c0cf81670289 0x6a4308419f8432 0x11ec0a884249623 0x9b623d826c884b) (w 0x2c4e123821f13a5 0x8416482bf103d 0xbe409283ea857f 0x1b04088866e87d7)))))))) (q (q (q (q (q (q (q (w 0x2a8457c8678962b 0x3f4098810295f3 0x2c5e1ff80208263 0x62258ccaed0c31) (w 0x15d407a81d1005a 0x2340ef41898a7e 0x28bc499866e9637 0x28be04088ba9267)) (q (w 0x18aa3f6c7ed0679 0x24340104b1d824e 0x2c86095862a963f 0x82a591c2250dc1) (w 0x11ec0104b258b12 0x2ca63e383d6964f 0x784595c9930041 0x5a41fd4b2d848e))) (q (q (w 0x5a623d8187084e 0x3a24a1c8351285 0x2cc0794b2f80aa 0x2cce18789049663) (w 0x2e605c811d01f9 0x29259ac0b701f9 0x2cd43324b378086 0x4140888683022e)) (q (w 0x464341864900fa 0x1d440274b358222 0x279c54f4b39814a 0x1f448686b29677) (w 0xec43324b3d8c56 0x1c7c59e86830212 0x10fc52b4b3d966a 0x3f40288b36967f)))) (q (q (q (w 0x2a7a028c07d0202 0x1a0c08486650182 0x149408283e100a2 0x2cf459a871f1022) (w 0x2cfc47b40518e5a 0x1494082805107ca 0x1c7c3968b3d1022 0x2740274051966a)) (q (w 0x23dc0128b3781c6 0x1044e64b4187ca 0x8c05681bf14d6 0x1b407180e5008a) (w 0x19945a083e113be 0x1444f586830212 0x1cb4408851f0042 0x2cf459a871f020a))) (q (q (w 0x1aa401040518c56 0x1a0c31581050d53 0x1460288649021a 0xfae1f383eb08fd) (w 0x162e191858b1675 0x8644e6c16d0d65 0x2cf608e8028966b 0x146c28e852304d5)) (q (w 0x2b0c08e862a84d7 0x18ac02d80b89587 0x2b0e56182371676 0x111c28e8523097d) (w 0x392234c13f08d2 0x2ca259ec0e9167a 0x1c7c3a2869105ce 0x1db444a83650c92))))) (q (q (q (q (w 0x225a5a0c34b0e5a 0xb40814b438a4a 0x16c5a1871f0f6a 0xa743c683790e02) (w 0x2a1446680bb0556 0x1443968ac3153e 0x24d2561c58b0696 0x1ce441d86cb1252)) (q (w 0x170c134853f0fe2 0x841eb89170b9e 0x984145829505ce 0x2a1415582a90e02) (w 0xa741a580510e5a 0x864226826a9077 0x3042bd4929842e 0x162c41d823713ce))) (q (q (w 0x1c7c3888ac30d06 0x1844e6821c8af7 0x2cec54f8a570722 0x14fc07a457b8af6) (w 0xce452d85bd1077 0x1c04324807312ba 0x2cfc17e82ab11ee 0x1cb459d8a57153a)) (q (w 0x32c02886990de2 0x1c4456186830696 0x21c444f495d8af6 0x15442a687670afe) (w 0x2c841f4487183da 0x1e342bd895d0a4a 0x229a2bdc58b0e5a 0x1cb444a836b0a4a)))) (q (q (q (w 0x2bc18783948f1b 0x2692453c05101e2 0x15442a687670afe 0x26962bf89aa92bb) (w 0x15f42db81c303b5 0x144123821f0a32 0xea22dbc28b0692 0xf5c1e982b50642)) (q (w 0x161c3b387c50996 0x1c436585b70b06 0x7b44ae88a700de 0x32c02886f10e56) (w 0x13cc56186830696 0x9fc3a2878d0e3e 0x1db4324858b04c2 0x15ec39689c70582))) (q (q (w 0x8dc1548a848b6f 0x16dc1b282c10a36 0x1c022dbc57b0e5a 0x2a1415482ab1682) (w 0x562453c21f046e 0x129439c851d0892 0x1c0417387730ee2 0x1d141a58a850556)) (q (w 0x85c4c6826a82b3 0x56406086a51252 0x1db4145864903da 0x1c7c2c5872d04c2) (w 0x148c3a2851f0f1a 0x1442bd85b7114e 0xcb458e80ea82b3 0xb0c1c4851d097e)))))) (q (q (q (q (q (w 0x229c0ac82550582 0x1443c685b70a46 0xbca0acc57b0b16 0x2cd410f81ed080a) (w 0xd94324871f0e8a 0x304154876d112a 0x5643a38a9f14ae 0xd2c028872d0af6)) (q (w 0x9ae11d846882b3 0x146a0acc1591375 0x1794233851f1556 0x1ffc1c9830304c2) (w 0x14941f142c18e5a 0xcb616f82e70e3e 0x17a21c4c2e71061 0x14e451d44058716))) (q (q (w 0xa2c46344698aa2 0xb9c1eb457b8522 0x237c1ff818c8b17 0xbf43f883388b6f) (w 0x68c50d47718bf6 0x32402d89b88f1b 0xffc26885209063 0x76a453c4a3093e)) (q (w 0x20844dc492983ea 0x26ae0f781da931b 0x13a4e6c0b30fed 0x20d44b2417982f2) (w 0xe5414e80af059e 0x21b41fc48358726 0x2fc597839490db 0x2aae23a83f69437)))) (q (q (q (w 0x262a561c0fd1265 0x4ac1f3498b875e 0x20e41684b1d878a 0x2c863ff8a269073) (w 0x2c0a597c39d07a9 0x53c0104b03821a 0x25e4144841e966b 0xd6c03983388513)) (q (w 0x2cee5288a3a883f 0xe6a5a0c94f0041 0x231433b4b438556 0x45c084863f0e0e) (w 0x1a9a462c4a10226 0x231432d84a10f1e 0xf0e1e184f48f1f 0x11c63c784710ced))) (q (q (w 0x19da27ac9df009d 0x464088863f0e2e 0x231432d84710e0e 0x208c37b44718c4a) (w 0x23160208a7c8f1f 0x170c266848507ad 0x29f62a8854d0ece 0x2d16353800f13f5)) (q (w 0x280a5a3c06501c5 0x27ec0104a0393d2 0x2d2e52881d09693 0x204a5a6c0c90bdd) (w 0x31c3ed4b4f9336 0x7945a7863e8fb7 0x2d4638586bf0ff6 0xe741d789390e0d))))) (q (q (q (q (w 0xdf45824b5388e2 0x2d5640883c1160b 0x162412381ad0a61 0x10ac2d884c90c0a) (w 0x1c240c888250e26 0x16c638884710d1e 0x214421588a112fd 0x87c2fd800f0e26)) (q (w 0x11c40f0857f048e 0x2d4c23e86f690a3 0x87c42888270a42 0x1f843e2857f048e) (w 0x2d1438684710ae6 0x3c35389f103c2 0x21442d881cc90a3 0x1c3c1fb84e70e2a))) (q (q (w 0x3c35f81e113e2 0x1c445a2870d0406 0x1c52428c4a10d4e 0x1c3c1fb84e70b62) (w 0x3c0e689f10e1a 0x5b458945b18406 0x12942f587129143 0x1bdc5a98519104e)) (q (w 0x1c542908b1388fa 0x87c450870f09ce 0x1f142bf85fb048e 0x11c42d885730fc2) (w 0x15ce3868711001e 0xd2c1bf858b0e0d 0x8b438345b188e2 0xd2c1bf84291302)))) (q (q (q (w 0x2d4440984dd076e 0x1bdc38784e70e2a 0x18fc290847d08ee 0x21442b987fb03ca) (w 0x1afc2388711168a 0x8b625086a7001e 0x15ce23382a9103d 0xdd622c886d06e9)) (q (w 0x75a428c9dd09bd 0x21441ba41d782da 0x2a1c0b685731336 0x1224353870b001e) (w 0x79431f87fb03c2 0x122427d84a10d7e 0x5140a885dc86eb 0x267401c818d10ae))) (q (q (w 0x11f41ce862505be 0x1c1c37b83d307ae 0xd2c1bf899b0b62 0x1284353870b08e2) (w 0xdd61ba822c89f7 0x11c42bf88a1150d 0x1a9c116848906ea 0x6445a645b18942)) (q (w 0x16c43f08a87039a 0x122425086a70d7e 0x2d52116c375045a 0x1e5a1bac70b001e) (w 0x1a9c01a87a9024a 0x24cc3b089228b63 0x128435f85b10cee 0x18fa1bac3750c7e))))))) (q (q (q (q (q (q (w 0x1fec0f2881309f6 0x17aa27dc6bf03c2 0x87c58945b1894a 0x1c3427d82470a42) (w 0x139c5438715168a 0x11c42bf85c30bf6 0x13ee21e86a7001e 0x3c1ba8a4307d1)) (q (w 0x139c38a87e10a9a 0x1894123821f09f6 0x248416f870708e2 0x2d4c28d8461090e) (w 0x3c35388230dee 0x1c542388247043e 0x1324300853b09ce 0x1bdc5a98519094a))) (q (q (w 0x11c4123821f1046 0x10ac2738715001e 0xdd63538b450e1a 0x11844b489210e0d) (w 0x3c5a985151152 0x1334252834b0f1e 0x16143b3853b0992 0x1c5400783750b06)) (q (w 0x2d14386842b09ce 0xc721bac6a7087a 0x173c2e385890ece 0x1a3c384842b06ea) (w 0x1c3427584e708e2 0x83c553431d968a 0x12c441389811152 0x25fc09d819e86eb)))) (q (q (q (w 0x173c2c48247043e 0x1bdc1ba8b53071a 0x2094290849b08fa 0x11c418e87130962) (w 0x139c38a870b001e 0x1a9c5438b4507ee 0xdd20cfc43d0942 0x1fec5a88825076e)) (q (w 0x1c541fb819f03c2 0x10f454384e7168a 0x1c3a0cfc4a1001e 0x8b40a3819f1582) (w 0x3d20cfc4a10d4e 0x1dc50b422d9696 0xf218ec0f301ea 0x512243c18b0186))) (q (q (w 0xf9a27dc233045e 0x3d433745dd913a 0xd341a985948bd7 0x149458789c68c03) (w 0x1b3443786c68c4b 0x1a3e02c85ee8c7f 0x1a9e24f859f10d1 0x173a35fc4ed0d71)) (q (w 0x9440a946f79552 0x170c277882d14ee 0x216a0a9c26907ae 0x2540498005036a) (w 0xa2c27f41b581ea 0x273a384c2d905b6 0x6d4123470b86d2 0x1c563ad8246836b))))) (q (q (q (q (w 0x55402d83f711bd 0x198a3adc16d0c0e 0x79c37147618212 0x1e5e08486668f1f) (w 0x1b2c34180510921 0x21465a187428ff7 0x21b610b859f0729 0x89651087e50449)) (q (w 0xcec19e83150601 0x25fe1d78a9e9247 0x1aca4e7c02f0acd 0x23cc19c49dd93e2) (w 0x28861dd89ba91e7 0xde24eec9dd1509 0x29de05f8a43861e 0x1b2c359815512b1))) (q (q (w 0x22e419c868300f6 0x9a401687f10e72 0xf5c3fc87b50b86 0x1494291871f0bda) (w 0x277402d82fd0e22 0xeec0ac8051065a 0x28841558701053a 0x5661bc8a77150a)) (q (w 0x5624eec12713c9 0x7b43b94159817e 0x22fa4f2cab706c2 0xde2510c261017e) (w 0x2a1451080bf0612 0x28860ac84ed0db6 0x2a1253bc5251165 0x29455b4aa7927e)))) (q (q (q (w 0x2d1658186b89627 0x1ae41488b031625 0x20e40168a6301b6 0x154433801505ce) (w 0x954010847700b6 0xde411c821f04ae 0xe5c15586d3053a 0x2b2c0888a85017e)) (q (w 0x13b41dd8a2114ee 0x298c5a240db82b2 0x49c0168ab70523 0xb9c0108ab11072) (w 0x41428f85251596 0x53c0fa81dc90cf 0x29920eecb030d72 0x77455b80171336))) (q (q (w 0x219c2fc802100b6 0x95436d80db01ae 0x8e410f8a2104ae 0xaac369829d06f2) (w 0x2a141dd80bf072e 0x2a206bc15909da 0x266c0fd805b00aa 0x3d200bc255002e)) (q (w 0x1c42bf854d14b6 0x36e08684ed0416 0xdec5658a5b0f69 0x36c35c844b0696) (w 0x10dc00b8ab7021a 0x1a3436886db0bf2 0x1dd206dc25709da 0x2adc1b086910f8e)))))) (q (q (q (q (q (w 0x17b43da41dd959e 0x2b2c088830f14b6 0x35c06d85250a46 0x288434686d10196) (w 0xa741bc8239043e 0x2fc1cb82ab0da6 0x5642768a850776 0x2b64594869081af)) (q (w 0x2b2c567836105ce 0x2adc55385250a46 0x1b4c06b8a990e2e 0x87c05f83970556) (w 0x56427683bb150a 0x36e05d8b3c81af 0x1b4c09382e713c9 0x3a407282ab0052))) (q (q (w 0x4445678a85072e 0x1b4a074c0db1532 0x279456745f985ce 0x1ed605f80e88d23) (w 0x2b2c25284bf038e 0x146c2e6851d0a46 0x9540ac84ed01ae 0x2a14510825704d6)) (q (w 0x9543da40d78776 0x219e09488b28f6b 0x9ac43387b51595 0x5642768a850776) (w 0x35c2878501094a 0x288412b84bf038e 0xaac23a87528f6b 0xb9c07986d3005a)))) (q (q (q (w 0x2bc0f6869114fa 0xd845678a8501d2 0x36c54c8ab7021e 0x12940ac84ed04aa) (w 0x35c28784bf038e 0x2884542825704d6 0x2ac2074c7b50776 0x71e56588b30256)) (q (w 0x14041dd8a2101d2 0x2bcc45940e981ae 0x6540e747b58776 0x2c0c2a881390a72) (w 0x65603884ed01e2 0x7840ca80af1485 0x1b6427980cb09c6 0x112c35c810f0d1a))) (q (q (w 0x25dc36e410f89da 0x2554224844504d2 0x43e08785fd1376 0x1124222826911f9) (w 0xa2c2fe89bb12aa 0x43c500419586de 0x2a1417383bb04d6 0x10dc0ca8ab709da)) (q (w 0x2b2c1ec86d305ce 0x9ac25e8a010f6a 0x140407483bb04ae 0x13b454280d71442) (w 0xde2087cab702b2 0x2a6405d80db00aa 0x95c1358255021e 0x143c1dd8a851442))))) (q (q (q (q (w 0x44441a40db81ae 0x1ae42fe8a9904d2 0x112c4fa80bb0dba 0x266c0fd83950b6a) (w 0x1b4c17380db002e 0x10dc3da8acb07b2 0x140407484bd1402 0x95c13582550db6)) (q (w 0x2a1406b83bb1442 0xa206dc15909da 0x15450d80e5024e 0x2fc12a83bb06f2) (w 0xeec510825704d6 0x108c36e4029950a 0x245c214842b04c6 0x17b2074c2e7079e))) (q (q (w 0x1b4c01080e9061e 0xaac2248445159e 0xde41cb8017053a 0x219c5658111017e) (w 0xeec01482390a12 0x35c2308a210db6 0xa60ac84ed150a 0x77425382b50751)) (q (w 0x1b4436c836105e6 0x91c2c1876709da 0x2adc0868acf03da 0x32c46781c701d3) (w 0x296c148410f84fe 0x65634686d1005a 0x10dc1a5844b0d71 0x15fc56783390416)))) (q (q (q (w 0x15442a688710fd6 0xde417e819501ea 0x11143698021017e 0x17f44dd8a310556) (w 0x8e4284810d021e 0xeec27980cb043e 0x13b454280d71442 0x2adc07680db02b2)) (q (w 0x12a409c410f8052 0x1a3436c82e70d22 0x1b4a09cc4ed159e 0x444074813907b2) (w 0x43c51385a31596 0xeec27980cb0052 0x13b45428a2104fe 0x22ca014c0db02b2))) (q (q (w 0xd455840db823e 0x113422280210316 0x35c0148a99119a 0x144c4e94029950a) (w 0x3a606389ea81af 0x223a087c52516a9 0x4e605180a7052e 0x118a0acc0bd01c1)) (q (w 0x5da0cac37706fa 0x132a0bbc48f0926 0x17ec4d18355091e 0x71e2de87f10aea) (w 0x12341ca839d0885 0x2bc0e3893505fa 0x71e1aa8a7d12ca 0x12420eec51f0459))))))))) (q (q (q (q (q (q (q (q (w 0xe6a116c07b0fda 0x117a135c39710c2 0x1394324427f88ee 0x290214bc64d0523) (w 0x149c23f88c90256 0xf3e49686268753 0x3d2211c16d08b1 0x2cc434344458ef2)) (q (w 0x1cf2224c6e50cd2 0x1f22225c6dd09d2 0x554010445f88f6 0x56c42a8144894f) (w 0x14063ad8020897b 0xcea287c7fd0041 0xd5e1ab85b580ea 0x9dc188808d0691))) (q (q (w 0x15e425e81de84ef 0x22c40ba81a50ba6 0x15e622e805f136a 0x17f63c6817515ad) (w 0x1e32324c7630ce9 0x284440a45018a02 0x22c40ba84bd0d23 0x1d8e0df815b034a)) (q (w 0x69424e85050829 0x76c0648762882b 0x28445a081a503be 0x56c20385790386) (w 0x14160d281df03b6 0x141420a86b51369 0x140420ac1a503b6 0x13442cf884c8a03)))) (q (q (q (w 0x1e6420385790a02 0x237a20ac41515ae 0x1e3402d85fd08a2 0x77c3b189b488a3) (w 0x1eb2268c1a503b6 0x134435a83ff0836 0x6960d2845103be 0x14821ffc0c909a1)) (q (w 0x191a20ac415034a 0x42408986811416 0x1d5c4c54451820a 0x98429183af1136) (w 0x18142ba81dc8a03 0xd540f38a7914fa 0x14943a2892b02ca 0x14452b85210a46))) (q (q (w 0x1220eec54300f6 0x1ec19e85bd164a 0x61413488b9022a 0xfec13685210a86) (w 0x8744ed8a8705fa 0x16c49486cb043e 0x85c11a8a2514d6 0xe54030802114ae)) (q (w 0xab416182bd14ce 0x12fc54280c9072e 0xe540308a250612 0x12654280c914ae) (w 0x2bac1e6875f0415 0x140408a80170e3e 0x1243eb882104c2 0x29bc25f89290d96))))) (q (q (q (q (w 0x2a1c02d830905fa 0x2894535821f13b6 0xe540308217046a 0x2a1452b80c90042) (w 0x22a44208514802f 0x150a00bca57002e 0x1e1c3fc804984d2 0xd4413c8a67065a)) (q (w 0x295c1fd82550fae 0xa741ca82fd14de 0x1c7c1aa80c9072e 0x1d1454289db150e) (w 0x1fc0ee86ca830b 0xcb60a889e284f3 0x9840de811504f2 0x148c292871f030a))) (q (q (w 0x8d453580170a3e 0x16c5438217144a 0xe5c4ed80610612 0x29bc52b83fb072a) (w 0x5e54280210192 0x116c543832d03b9 0x674030811514d6 0x85c4af81bd0d96)) (q (w 0x142c220894f13c2 0x8406483fb0a3e 0x29bc3ff83b7150a 0x1c300418594ae) (w 0xb3c19b833d053e 0xbf42e1882d0fe2 0x26e413482e71272 0x11ec23e854314ce)))) (q (q (q (w 0x1cfc39586f10d32 0x8454280c900a2 0x295c1d7871f073a 0x5c0c28a870a42) (w 0xc3c41189b8837b 0x32400b8185037a 0xf4a00bca850042 0xd542c5418586aa)) (q (w 0x7761aa83d6837b 0x7d459a81a303b1 0x5c27582351452 0x9e65428a570462) (w 0x45214fc7f1085d 0x198c2288109018e 0x5c2758a57046e 0xc0c2fa4309950a))) (q (q (w 0xbcc38e430384ae 0x2b82196c39d075e 0x8c411a8a29029e 0x13ac0108a57150a) (w 0x7cc425442f802e 0x5c27582351452 0x11065428a570462 0x20843dd804914cd)) (q (w 0x1bc08a8429018e 0xcdc19c841f099a 0x15fc2c187f10ece 0x7b43f18247091a) (w 0x2a1c2208aeb157a 0x87c1fd8309085e 0x13ac13c8741150a 0xbc2024c021002e)))))) (q (q (q (q (q (w 0x148c1f186ff0662 0x9b42a14279875e 0xd2c4b3827904d2 0x5dc19c833d0e82) (w 0x2a1c52f80750926 0x8d45148a6f07f6 0x15fc3f880910462 0x12436481e5048e)) (q (w 0x13ac11b86630226 0x2a1452b821f002e 0xbc61cc89da84f3 0x8d4514834b11a2) (w 0x2a1400b84eb0462 0xc2652b852304f2 0x162c38e83af13b5 0x148423e8a670612))) (q (q (w 0x91c2c387c50a46 0x44c02486c903ca 0x5c27582370cc6 0x9e45428a57043e) (w 0x1d0419689da8613 0x5c27582790612 0x845428a57043e 0x1c7408b89d684f3)) (q (w 0x198c10f839d075e 0x13ac52b8a85046e 0x24343144309802e 0x1f8c247887900de) (w 0x8413c8647043e 0x13ac02486c903ce 0xb1c38e432d802e 0x11ba163c105022e)))) (q (q (q (w 0x14941b6851512d2 0xa1456f441f846a 0x107c38e877507a6 0x1f1403d84cd033e) (w 0x161c08a88790ece 0x129424784a90b06 0xb1c3f18247065a 0x29bc3a081e70612)) (q (w 0x87c37786970e4e 0x2a1452b82370cc6 0x9e432380490d92 0x2012184c01709d6) (w 0x28a40fd852305e2 0x17fa0fdc231046a 0xa7419b811505fa 0x23d448b87f100f6))) (q (q (w 0x9a42c582e70b86 0x14842a1847d14ce 0x8d451483fb04da 0x148c02486c90462) (w 0x2a1c11b8663022e 0x9e4323830903f6 0x295c542801709d6 0x2d54314426d8042)) (q (w 0x148c136871d05e3 0x191c52b8a6f0612 0x9b600b84eb04f2 0x1c9c29b82e90c01) (w 0xf52184c6ef0d2e 0x91c0f1830915be 0x12442a6857f0b86 0x1c9c0fd8a8706a6))))) (q (q (q (q (w 0x198c10f86ef0d2e 0x1b2452b8a85046e 0x9b413c86470092 0xc2600b84eb0e3a) (w 0xe842ca82e907a9 0x161c2a687c5063a 0xd7c1ae82470afe 0x1c74184874103ce)) (q (w 0x87c37786970e4e 0x12436482370cc6 0x295c00b84eb04da 0x29bc52b810f150a) (w 0x5c27582790c8e 0xba600b84eb0c52 0x5c27588230dfd 0xabc29a86008613))) (q (q (w 0x16bc21b87ff085a 0x1c9c53781fb150e 0x8d451486ef0d2e 0x9e43238a570462) (w 0xc4542826d0696 0x13ac1748309005e 0x16fc49c41fb802e 0x161c29d87c505ce)) (q (w 0xd7c1ae82470b0a 0x150c0fd874103ce 0x87c377872714aa 0xc2413680490d92) (w 0x28a422f801709d6 0x8c400b84eb046a 0xba40168a8514ae 0x10444c7887883f7)))) (q (q (q (w 0x2a2c215848b091e 0x1d543b3877d0a86 0x91c0cf857f0b06 0x5743a081e706aa) (w 0xfec0fd851f0a46 0x8c411a8a29043e 0x13ac02486c914ae 0x2a14136834b002e)) (q (w 0xbc2024c2e9005a 0x29bc024871d0a4a 0x13ac13c864714ae 0xd43144049802e) (w 0x191c02481151032 0x2a1400b84eb04f2 0x18a42918b548093 0x198c08b82c70e3a))) (q (q (w 0x574024802082bb 0x295c11b82790c8e 0x5c2758a8514de 0x15f44a5851c8093) (w 0x85c1ca839702ce 0x8406485230432 0x57652b8049150a 0x67c56b830f08b5)) (q (w 0x1245428a6f038e 0xeec3318117076e 0x79c292871d02ba 0x13ac29187410d92) (w 0x26320aeca57002e 0x31c10b806115ae 0x124542815d022a 0x4544e4807e822b))))))) (q (q (q (q (q (q (w 0x149438e852307f6 0x8452b801709d6 0x4560648a84802f 0x5c0aec8230041) (w 0x5c5158216802f 0x5e5428049022a 0x15e2024c75b03b5 0x1e5453480490386)) (q (w 0x12609f8729002e 0x244408ac4a707ed 0x5c02481c5095e 0x1c3c55e83388093) (w 0x12943f8845d05fa 0x2af412387e30afe 0x2c6c3a08647021a 0x12f40fa81f30d02))) (q (q (w 0x1d6c514808903c2 0x1344458806f02ce 0x5c10f80210192 0x22b209fc0490e52) (w 0x59c514814f15ae 0x5c09f87950092 0x17f40b840498042 0x237c1fb81550f1a)) (q (w 0x181c0ed801700b6 0x2664290413f802e 0x5120a7c017034a 0x16dc30841678d22) (w 0x153407a802d0626 0x2a5c08682470afe 0x7cc0a7864d0112 0x6fc108817502ce)))) (q (q (q (w 0x7543c68ad7043e 0x124273801700de 0x5c1ff813f03c2 0x209455185208093) (w 0x1243a180170a46 0x128c3b8889e827f 0x129c0ec414f894a 0xfdc0a7849c82cf)) (q (w 0x2a3c56881ed02ce 0x20c2508ab9027e 0x7640ed806f011e 0x2752047c049002e) (w 0x1d0c0ad8201022a 0x13140478049002e 0x140c5a4408f8122 0x23c04481de8123))) (q (q (w 0x456189849e811f 0xf9a09fcad30da9 0x53e2928123075e 0x13142508355027d) (w 0x14840628af0827f 0x127c25183f70836 0xc4c0248743002e 0x23c55c808303be)) (q (w 0x452041c049002e 0x20c547808f8962 0x20e0248743002e 0x33434686d10169) (w 0x24c103801b000a 0x151412380f5012a 0xce42de85890a7e 0x696039810d11ae))))) (q (q (q (q (w 0x14066868d0169 0x25404982070036 0x14fc2a280f101ea 0x2a3c26587e30c0a) (w 0x93424f84a50962 0x5c03981a505fa 0x20c548810d0e86 0x56c58d40058092)) (q (w 0x127c0e184b10402 0x5c00284a1061a 0x7840248ab90e86 0x70e0d98016812b) (w 0xfdc47184330ffd 0x12c4511883309b6 0x70c5688523104a 0x1d0c00b80950696))) (q (q (w 0x24641fb40958092 0x5c0e3c4dd104a 0x75604a80490e86 0x28f456881ed0009) (w 0x1240ea8a8f1572 0x223459583f6800b 0x1604a8017000a 0x1d0c00b81f7038d)) (q (w 0x127a04ac0050092 0xf8a0e3c4b7060e 0x2c1a0eac29306fa 0x13bc36b41d986f2) (w 0x18a20fdcaf70222 0xf4a108c61f09de 0x59c1fb426d873a 0x22a424a88e482cf)))) (q (q (q (w 0x9541be83e30fbe 0xebc2928407002e 0x1f8c15e89fc84f3 0x129424a8aed10e6) (w 0x173421c821f0476 0x1494203826108da 0x14945aa8279075e 0x2b7211dc407002e)) (q (w 0x87c2fa87e300ae 0x145428d84a5092a 0x101c3ff826108da 0xd2c0e1813e84f3) (w 0x7cc0f78a830476 0x5c0e3816703c2 0x2a440028095151e 0x70e02487430106))) (q (q (w 0x28f44ba806f0a1d 0x22a4186838d0716 0xfdc0e184a5093e 0x7ec56a827904aa) (w 0x7bc5418a910476 0x59c0f0800503e6 0x20c04a8a8f038e 0xb1e00b80490e86)) (q (w 0xb6e13988f105b5 0xe5447280af08f2 0xb7c454895d092a 0xb1c2218773073a) (w 0x2b540fd827904aa 0x25454781e10476 0x2a0c0e180831522 0x59c00281f303de)))))) (q (q (q (q (q (w 0x1243a181c707ee 0x2bc16d4279802e 0xa6a163c39511ca 0x1064009804f0142) (w 0x98c3fe81df0c36 0xce419b817d00de 0xc3424a8a3d0a3a 0x101c13082c705fa)) (q (w 0xe7413c851f07ee 0xb7c3f1821f0886 0x1fc429f8ad50ee6 0x70c26586050bf6) (w 0x7bc541823b03f6 0x5c0e381e103e6 0x59c3a18095151e 0x1240418a91000a))) (q (q (w 0x1bc3fe817282fb 0x2bc16180f102fe 0x147424a85f510e6 0x14fc0be825508da) (w 0x1f8c1ce8605043e 0xfdc20384430996 0x2a0c11d8ad503f6 0x59c0f081f303de)) (q (w 0x2545478017038e 0x1d0c0418a91000a 0x4520b3c1c30092 0x59e00b8167094a) (w 0x5ce3f885c30b15 0x2a243aa8269108d 0x132429288230bf6 0x7840a3842b15aa)))) (q (q (q (w 0x76c0ef8a7300fe 0x25454787430ffa 0x223451e849d094a 0x84024801702ce) (w 0x3d20bfc06f02fb 0x2bc29f8877101e 0xce446b84790b7a 0x1d0c56a813f00fe)) (q (w 0xf8a0e1ca3d151e 0x14941d787d30132 0x2afa0e1c7430386 0x14941d783e30132) (w 0x4fc0b983388133 0x70c544809915aa 0x26651e8a8f0e86 0x28f456a813f11e5))) (q (q (w 0x70e4ef821082e7 0x5f404c82df02e6 0x140418a9102fe 0x1d0c0e38095151e) (w 0x12742068049111a 0x5c0b384a305fa 0x14940e18abe800b 0x1034002810503f6)) (q (w 0x2a440e38167093a 0x5c02487430106 0x1d0c0e38016800b 0x14941d787e90386) (w 0x7ec54840498e86 0x7ec5308a908107 0x198a04ac049002e 0x25204cc65509de))))) (q (q (q (q (w 0x1d0c08b80990776 0xab204ac04915aa 0x4402780250056 0x23340738a711506) (w 0x4140fd8a910176 0x45c04c83bb0796 0x2ae2015c2110e86 0x2afa015c02b0232)) (q (w 0xac56a804f8a4a 0xae0828743012a 0x5c204ac23711b1 0x3fc10e8627006a) (w 0x41411a8b07018e 0x59c3c58b0682cf 0x41455f809502cf 0x254082816682fb))) (q (q (w 0x21320b3c17d0a4a 0x2c1c06382170a16 0x1f0c43a417d812a 0x2c1c063821d02e2) (w 0x2c1a0bfc105046a 0x5fc0e1c217018e 0xac0b383cb012a 0x18cc4088b1882cf)) (q (w 0x5fc1d787e90fb6 0x17220bfc095020a 0x29dc2d185cd096e 0x5fc40581c3075e) (w 0x59c0828017012a 0x14940be41678056 0x59e015801702ce 0x18bc06380e90c21)))) (q (q (q (w 0x3a608281090d0e 0x24540b8803b10e9 0x5fe1d8884c82fb 0x5f454b81110e46) (w 0x19a40608233043a 0xac082801701d2 0x5fc57b40e982ce 0x8cc10e817d152e)) (q (w 0xac08280170182 0x5f607484e702ce 0x44c54b89490c8d 0x139c0be86630212) (w 0x3a60b3810501d2 0x126a0bec1110e45 0x148c419417f8962 0x71e239896c8387))) (q (q (w 0x2c720efc25b0779 0x4ac1e141ef8a4a 0x7ee12e882e83e7 0xc0a11dc2c91081) (w 0xaa40b7425d84be 0x6561bf819482df 0xfaa12fc5250e15 0x131403f4279823a)) (q (w 0x97e1b5825e8537 0x85a156c52306e9 0x1d82161c02b01d2 0xb0c0608afd09ce) (w 0x59c07488ef152e 0x3243a1402b8056 0x59e21a86c881d3 0x1d0c00b886d093d)))))))) (q (q (q (q (q (q (w 0x32c0d5860c8587 0x6c00580b5026a 0x15fc2a689650922 0x85c10f824710f2) (w 0x1bd403d820303ce 0x6ae03d833d0d3a 0x16f42c481e710c5 0x1d2416182fd0356)) (q (w 0x5c244874301d2 0x6ae015800502ce 0x58a161c51f1499 0x284425984cf002a) (w 0x236c45389fb13f2 0x2c442518571093e 0x5d400b81ab0626 0x1d0c074821d042e))) (q (q (w 0x9cc21240158c5e 0x6ae1fb85e682c7 0x45200ac017002a 0x1d0c0748217038a) (w 0xc4c4dc4115802e 0x5440c68039058f 0x5c23d8115028a 0x87410b81750e52)) (q (w 0x18a4010874301d2 0x5c0d5801509ce 0x2194221871c802b 0x1db41b288950e82) (w 0xe7419783250696 0xac07488db072a 0x22341fb881702ce 0x67c186849f094a)))) (q (q (q (w 0x45600b8005002a 0x1d2443284430e45 0xd2c3b68365112a 0xe541ce832f064a) (w 0x59c01580e911b6 0x129444683f7102e 0x540cf830d093e 0x4542738017000a)) (q (w 0x9840b18144802b 0x15c44dc832f07ee 0x21a4251849f11b6 0x5d40b88017102e) (w 0x2a5c063821d11de 0x5c1898743002a 0x23bc353801681d3 0x3a400a8a970e86))) (q (q (w 0xe5200ac0170626 0x40c02d849f0a22 0x3a600a8217002e 0x5c074803b058d) (w 0x213a074c021018e 0x9b456a41158176 0x13a0b1c5a30a32 0x148c5a441718246)) (q (w 0x164a10bc3f70357 0xc84142890f0da2 0x4cc10281ad056a 0xf4c20084cb099a) (w 0x170c2fd81d1039e 0xce42de87f10aea 0xd541e5833302e6 0x1c9c27786d882e7))))) (q (q (q (q (w 0x16240b9824684db 0xd540f383390b7a 0x1bbc27786d082e7 0xad41908972850b) (w 0x132c1e983d70502 0x1fc43b387c5066e 0xd542bf85830b0e 0xad618980168503)) (q (w 0x127c25285f30885 0xac00b8355056a 0x3a454a8a8f03ce 0xebc3c842c7800a) (w 0x1240b842db802a 0x26b419c4171802a 0x2ae4568807505d3 0xebc16d82fd02e2))) (q (q (w 0x79c1638ad50a4a 0xccc00a802b151e 0x23c0748005152a 0x13a047c015002e) (w 0x110a024c0150092 0xd6c0d240e986aa 0x2ae4096821082e3 0x5cc56a804902e2)) (q (w 0x2a4403d802b05fa 0x1454a81e7011e 0xaf43ef88e48093 0x14941d7839307c6) (w 0x12dc206834b027e 0x541998049093e 0x6b442d412d802e 0xcec00d800b0266)))) (q (q (q (w 0x259424881d1039e 0x17ec29f85750fe2 0x4b43f184cb0c0a 0x79c024849f094a) (w 0xa14136802b002e 0x2a540478a9100f6 0x1f5c2fb400b800a 0x2ae41338b4f15aa)) (q (w 0x87c123820b03c2 0x1fc42c485c302c6 0x235c19c80af0b7a 0x148c00b84b100f6) (w 0x6fc0bd8a828093 0x23442198b211312 0x1241a588130386 0x205c24f83f705fa))) (q (q (w 0x2a3c41284b10a46 0x5c54a8a910016 0x23c00a802b000a 0x8d41188a108017) (w 0x24442680168093 0x128c1fb8015011f 0x250c07a4091802e 0x128c04783f6825b)) (q (w 0x5415a849f0016 0x79c337400b802e 0x58e3e38184811f 0x18720b9c5251691) (w 0x14943f441a5821e 0x2409a420b8e32 0x28ec4d182270036 0x15d4123849112ca)))))) (q (q (q (q (q (w 0x1eaa004c5890a7e 0xc3424f41358fca 0xad62658267894a 0x14005819f0bf6) (w 0xfdc44642bd802e 0x15940e6814d081e 0x67c24485590a62 0x1dc00b80050016)) (q (w 0xaf42a687e101e2 0x1de0158247044e 0x1dc2c187670569 0x5c002800b033e) (w 0x5360648a3480ef 0xaf607882b580de 0x1004163c6050a7e 0x205c01580770db2))) (q (q (w 0x5c002800b033e 0x88c13387e280ef 0x14005819f0056 0xb1c2654267802e) (w 0x1ae4186849f094a 0x205c015826700ee 0x5c002800b033e 0x9d402b85f480ef)) (q (w 0x22343a5834507ee 0x67c40b8015061a 0xb1e00b80050016 0x1a3203bc0770696) (w 0x1f9c277806f029a 0x1dc099868b0d2e 0x2c0cf88170056 0x276a03bc017000a)))) (q (q (q (w 0x2a5416383710ffe 0x205c00a856103ce 0x5c002800b033e 0x14c40e7414d898a) (w 0x19ec335857505b7 0x1224477866f056a 0xbc60628a34856b 0x1a34178806f05b5)) (q (w 0xad454a826d1522 0x181410f82270aea 0x129413384cb0fc6 0xc34163849f0696) (w 0x67c40b802b0912 0x1dc00b80050016 0xde404c4077829a 0x205c04582f084cf))) (q (q (w 0x5c002800b033e 0x543e0809884db 0xaf432742b5802e 0x181429f82b5012a) (w 0x127c1a584a50996 0x54015830d058e 0x14005819f102e 0x1dc136814d002e)) (q (w 0x2560f4844280ef 0x1ef45478091093d 0x14005819f061a 0x1dc048c017002a) (w 0x1d4c2e482d880ef 0x24c0668246829b 0x197432085890a8a 0xac26584430c0a))))) (q (q (w 0x1bc1a583790122 0xe541d7839d146a 0x236c40b876d002a 0x12941638077015e) (w 0x2c0cf830d093e 0x1db42b08017000a 0xc3416388db0f7a 0x67c40b8077015e)) (w 0x5c00280150016 0xb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1787965338231586822),(2,1917106),(3,1012735900393213761054998544407),(4,71946777681974904163101240706308759581),(6,161635054706711),(7,17248731222),(11,1982698),(12,109412682432649),(16,174),(19,824246703410585742),(20,139104462782621),(25,74962366992199753001402566),(27,932356735510749238),(35,1855551769711738909),(36,1139535512979595432),(39,139103322112160),(40,16241279009),(52,7859258829188887683222),(63,136354878382177),(65,1053965470590550049),(66,141299459285046),(71,819742001720664094),(74,299616551934913580619228512281),(76,128655343976476),(90,19949415999091713996046342),(92,842260552030011537),(105,25942769225122153660684405521167855158816384720922),(107,1139541012685217962),(109,9445746396615218028701),(115,76472675437228434505547921),(116,36574286124867380379582496),(131,10551803339584254976022),(133,711654513232846881),(135,1139536065151049873),(138,87421711753366),(144,1058470721096081562),(150,29319366044502370287796238),(151,86871888371745),(152,67706302975003145121497238),(154,1445722004530806822),(156,564567458592767445992035500180),(159,8634085150472828559449),(165,9003105611884879298714),(166,71939831050698651388690574),(167,1139534415279677593),(169,1271282688770091462077457424766480533688680471),(171,1040418382992457758),(172,6936818032816577216652),(174,2097359),(176,9150657044280012890287),(177,11843354684208932642848),(178,141302277398624),(179,138554170064950),(180,73148535446330700582985894),(183,9445872505652799709356),(184,56219515116004345651650585),(185,16980435169),(187,4464630027627306311705),(188,7674696810111240904840),(190,1135030259721445407),(191,1139547611231699154),(193,1153060607593193651),(194,12987052816778924843040),(196,8782872670736649887936917281169430),(199,130853293572238),(202,76473487373228242582053017),(204,15973302414),(207,14362787926),(208,129206576603278),(210,9335079445719346782262),(213,16980582631),(217,133605160050871),(218,29233222134314316329596796922178171858345584148490),(222,12987052816778589233184),(224,7416487435122425118868),(225,1139547611231748312),(227,1094503917638443174),(233,1292624905967648790),(234,9445782428162291474585),(235,129205167054990),(236,9335061423072889487393),(238,12987052816778589241376),(239,1139544312092827861),(247,1139534415279661201),(249,8301958157414907936913),(252,16309108923),(253,1139544861915750605),(261,139103590645856),(264,15704998032),(265,17181794535),(267,139104932937955),(274,37783174879837282938126358),(278,26297162157928485549760526),(284,1139514620849135674),(285,1941709),(288,76170997447705630625464474),(289,1058460275534569670),(297,1094493471136956618),(302,139102651064474),(303,9335110970919289037015),(307,9335106459071042240540),(309,9298167931629888307354),(311,12027736550504451858438),(315,1094501717474140343),(316,77379665184062552822489233),(317,1035946125889749142),(318,8671005660219488985288),(319,1058470170803527855),(320,3579438404525043678253357002968269971989626912),(322,15704997955),(323,1153060607929024720),(324,71939646596776410226499790),(327,76171477315278417524351135),(328,133051108532248),(331,138554706690072),(333,126456119107681),(335,15237537589268316872726),(337,1486246156249423882),(338,8412728726839155613899),(339,1058469621383159953),(342,76473745663677369733832883),(345,1616849446132883526),(347,128655075287094),(348,37480722275694266527842370),(349,819742553087795254),(351,129207449002171),(352,626470808561476750534359187570),(353,17248338062),(357,3579082724901047025696),(363,8671005660219488985293),(366,8781708650356396998798),(368,1090000867967975594),(369,9335124487216131694765),(370,3579060206902842753046),(372,42540427859477222344168563295893323798),(373,71939572746743123132670154),(374,1013428126947156118),(375,1026937277300465809),(377,544988887400284185),(383,1837526927184322570),(384,185825116192851),(389,138550948642846),(397,129207180632271),(399,563003285641297949),(402,73450766964290252902662348),(408,14765646029),(416,972895731106586825),(417,1139544311555645621),(423,133606434889911),(424,1117015867454570701),(427,12618009843414642122777),(428,122408203798455938494070850),(432,9150422813660022513722),(434,1121521666105204940),(435,14430150809),(444,139102315061402),(449,133603213525146),(451,633900261816929525609371271320),(452,3579064710502268796942),(460,134706416558269),(463,1058470171139063982),(464,123314123386407213708361757),(465,9298276040563148579001),(467,1094503914618085530),(468,9187505493130878361745),(480,1139536065151606984),(486,12618009843415447429145),(487,123159127916625),(492,15772385487),(494,8302003222548709589142),(503,77379665184062552889598097),(504,74962182506741865060286606),(505,9298230999068712591530),(507,15705358563),(508,16242229475),(509,16242262243),(513,9187505493131415257245),(514,9298230999068712870099),(522,16308986039),(528,9445759910159926370449),(529,1062978719843836079),(531,8781690634858846077094),(536,1621361843598311496),(541,87971601817753),(543,15772426445),(545,36574286124867380446691360),(546,1589788262728384526),(547,9445872505652396794013),(548,708177871660773688811612012558),(549,138553901662310),(553,127008090284239),(556,1062978719843737770),(557,8412710711340798935190),(561,626472622208501129055070486728),(562,14765670557),(564,10588822942266880737311),(565,9298253517067185127626),(568,14362001441),(575,1026944424931295389),(576,8781690624962771632329),(577,93696068076206599713513494),(579,71938687167898153225773200),(584,10551929453568162258958),(592,14362820694),(595,15503646887),(597,134156727894231),(598,1099011915513651410),(602,1139547611231772903),(604,9150422813659485626426),(605,14764630091),(608,130853629116431),(609,1135043461982617780),(611,4612231005115496464416),(617,14429716639),(618,9150548930945954291766),(619,75264598357019869989716118),(621,140754200338648),(622,1139547611231748280),(632,1837536825339363386),(634,68917073707718123921178760),(636,15772278877),(637,1026924631440031901),(638,9150548933144977547322),(639,1026942225639629000),(646,9335174031210213744855),(651,1139547611231781052),(661,1751936541212622854),(662,8781686124661679145102),(663,213311967100962),(664,4206308040657842102306),(665,1823994135250550790),(667,224856839192610),(668,3449143),(669,3481969),(670,1117015867252736089),(671,3547423),(672,1860017436120989718),(674,3547417),(675,133051376967708),(676,3416349),(677,3547421),(678,3383583),(682,10588822941716789379103),(683,1058448728514674830),(684,216060746170402),(685,1783493629810917434),(686,3187015),(687,125359158263965),(688,136351656902713),(689,162184676409378),(691,117570471175457090184601610),(692,963869287847886934),(693,222109201236019),(694,2892087),(695,29319845686869884500394006),(697,1139539912099848367),(698,3547447),(699,16309379259),(701,129207180583113),(704,1094493471136932041),(708,3547457),(709,1585320401054588960),(710,16309256349),(711,16980492513),(712,127008023109787),(714,15052993570294320398402),(715,3318099),(716,1693488165703065656),(717,3187019),(718,36574286156395326617550880),(721,139104597319868),(722,1135043461982617785),(724,12322888965331752706122),(725,1040450275608510671),(728,1693488158186725437),(730,12617969311017995788313),(733,3514711),(735,500916249595990120877827675837286534676546),(736,3579060201952221806617),(738,532377691032703401500782886926),(741,1135043461982617789),(742,1139540463198109884),(744,1135036313881927884),(745,16376553623),(746,15237276345301798739990),(747,151046518514938761147261861910),(748,12322888959833724805134),(749,222109000089699),(750,9445759910163886178464),(754,1139541563380875469),(756,9298230999068712870090),(757,86444911428887246354432014),(758,9150675054829426393177),(759,1058448728716075162),(760,1058459725644292241),(762,1139536064144801946),(764,927843784329928762),(772,1441184320109936669),(773,9298194954326089850951),(774,9298001285247925452954),(775,102816485294234),(777,633894217187840460212910923921),(786,626472622208505632654697898199),(793,86871888822305),(799,113648177664763678119362614),(804,927828394858102817),(822,118761685475478),(836,819754099772031030),(839,1058448728514576535),(848,102266796220470),(850,139100771664029),(852,10738720913),(853,133605831155925),(854,1058449279075868826),(855,1094503917571219669),(856,10671562894),(858,16309305499),(859,138552290164795),(863,102266796138550),(874,9150593984536695742522),(879,15704998013),(891,1589803107813163037),(900,71939498977782876071387278),(906,2213861508018545573910),(907,10671595673),(914,1035926881885814886),(923,123155504037921),(929,16913350842),(933,133605160050886),(934,1585386372356243487),(935,1504255607157899334),(936,125359158403281),(937,1071970524325290126),(938,3383655),(940,2629919),(942,1117019166458323040),(946,1139539910891790493),(947,3449209),(948,3088705),(949,1094503917638443206),(950,1026940026482163865),(951,1544788004408262687),(953,36574286124865180886564896),(955,1693419988130259032),(956,2892063),(957,1026944424931434711),(959,4464634540025912688710),(960,3481959),(961,9482765999298917818474),(962,129207381934287),(964,133605428486346),(967,1116994966062047287),(969,3984965138268276998214),(971,1116978477548183583),(973,8966158066798841749654),(974,133603012305049),(975,100616455323807),(976,1657393389329047629),(977,1058439931279917086),(978,108205613165563492789141574),(979,123155906691105),(980,1013406134097330321),(981,1396182408629731366),(983,8412710711340798976150),(984,13872496536165005320217),(985,1544801199621603384),(987,914316493377355804),(988,9445759910160127729818),(991,133603280773274),(994,3514721),(997,3481935),(998,3514703),(999,1008927823102967904),(1000,1026944424931369167),(1002,1040449725382910154),(1004,1071983717189542058),(1006,1153060608197214364),(1007,1026944424327389391),(1008,3383607),(1009,4464634531777025081376),(1012,140754468774108),(1013,3449175),(1014,1292580927314640918),(1015,26599578080272879938953242),(1016,3383639),(1017,3088727),(1018,73752592536779443454320793),(1019,26296202859679909463449626),(1020,26599578134329822517215302),(1021,86447125146319662665621518),(1022,1040432131183337622),(1023,139103523545288),(1024,9150593984536427307062),(1025,2892119),(1027,1117015865104793657),(1028,14315123807345938333762),(1030,1135006073687965820),(1032,9445759910164154228881),(1033,1139547611231617208),(1037,14497276087),(1038,1071985916481233062),(1039,1062978718233223343),(1040,932341340804694166),(1041,17181565103),(1043,1139547611231649980),(1044,126458267287735),(1045,1071983717189542030),(1046,3383631),(1048,128656686407831),(1051,2941271),(1052,24181431311140196295327758),(1053,1950076232918024206),(1054,1040432130981970062),(1055,138548934582331),(1057,1089973374874959933),(1058,601709892008019875145216278732),(1060,15369650290),(1061,102816686727321),(1062,16309256379),(1064,1135022568711340186),(1065,127005338452137),(1066,102816753819802),(1067,1071959527396843662),(1068,1292652396577259552),(1070,36573806509514315025088537),(1071,13872496542762679066649),(1074,136349642858551),(1075,9445746396615218012313),(1076,120960373448863),(1077,1117005969499996217),(1079,1693419987257720888),(1080,710654963137306973800625340441),(1081,1139536064144818376),(1084,2213861520664204410902),(1085,8523422700980447428758),(1086,14765670587),(1087,14429708430),(1088,1153060608667254965),(1089,1071960626908471438),(1090,13892837519),(1091,972895730905194646),(1092,133605092835482),(1093,3449191),(1094,133605831139506),(1096,118761685926043),(1097,1040432681274695830),(1098,1026944424662982860),(1099,9445746396615687790749),(1100,5192861427202936655546904850555030),(1101,1121521666642092236),(1102,125359426871496),(1104,11806974655902626807840),(1105,8296213655892576140887563882840074),(1106,17181933754),(1108,9445872510601139028172),(1109,118210050654367),(1111,72241730450702581410390176),(1114,8781695141207319634086),(1115,121510465020054),(1116,14161272974),(1117,133605160050838),(1118,55497419007051623021921723318199173186),(1119,139103993176218),(1120,1153045213624901777),(1121,133605831123098),(1122,4624926718781908451817054773846159),(1123,129206576603334),(1124,1153045213423575185),(1125,12986944727638752886809),(1128,1153058410180837545),(1129,118211594494102),(1130,1842036575736143906),(1133,14094540954),(1134,10551929440923711389721),(1136,133056142303399),(1139,26296202859679909463449614),(1140,1441220603993653277),(1141,1071983711954198567),(1142,14764630043),(1146,29319698144468883111936022),(1147,1026944424662892697),(1148,138555109933242),(1149,1292586425275514912),(1151,9445872510050443632828),(1152,87421711687822),(1153,133603012305055),(1154,1040449725517127830),(1155,77682819057231393572929642),(1156,9335147001364501561498),(1157,9445872505652396908717),(1158,788217356233130129),(1159,222108060123170),(1160,1099011914909311159),(1161,9335174031210079281335),(1162,87971601817742),(1165,16926990841650492131721238),(1166,1612355193965133894),(1167,29319698112917294823981078),(1168,1657384043480358991),(1169,12619095225769386360854),(1170,12987052816778052313120),(1171,139104933011682),(1175,15772115115),(1176,1958123),(1177,963870386419859479),(1178,12617969311018801094687),(1179,129207717437594),(1180,1585320401323024416),(1181,1585320401323098191),(1182,4464575989931013570585),(1183,2097387),(1184,12550840477),(1186,36573991003987097997140038),(1187,102816283967647),(1188,10738720921),(1190,1094496219781808283),(1192,1589839391696879645),(1193,202324166148200),(1195,810742502202261534),(1196,116010759012502),(1197,8486475169637500305608),(1200,16712057057),(1201,15906521293),(1202,10551929453568162258970),(1205,9445872510601139028171),(1207,1071958427885191337),(1208,7896044216647773003834),(1210,61056435924611024069853206),(1212,71939646596776410226475208),(1213,139100771688618),(1214,12550774955),(1215,133056008265914),(1216,1139547611231781084),(1217,17181794511),(1218,4464580488581496635424),(1219,129207717478605),(1224,1094503367748239538),(1225,127005942538415),(1226,29319845718421472788291606),(1227,9298276039463033012434),(1229,1121521666105114777),(1230,1139547609687875765),(1231,1508759207657734176),(1232,1860039977720168518),(1233,11437373169657520209951),(1234,1020139972958652042525473701920),(1235,118761685926067),(1236,9150287705671201398812),(1237,824258249557745814),(1239,133605831098555),(1240,1094501167718318230),(1241,133605428494551),(1243,1026924631305846952),(1244,128656954998938),(1245,1802442),(1246,827042477460455760500823244872),(1247,1071984270166999079),(1248,8744783635362990448843),(1249,139104932946151),(1250,2744641),(1251,77380587624863328548651225),(1252,9482743473603058524335),(1253,623996742166823858302160109778),(1254,215419400557778545337688121373),(1255,963141229284181177200663519247),(1256,1094504467595583690),(1257,12617998506),(1260,465561775529117575319551556915063255744546),(1261,14765711547),(1262,65289410557456870878118033),(1263,1026944424327389329),(1267,120960373448861),(1268,1094503917571219657),(1269,788217906391629969),(1270,7600743172038122463310),(1271,12349530278),(1272,17181794479),(1273,1058472916629209118),(1275,16308986026),(1277,17181761711),(1279,77379665184062006355394720),(1280,1089973376486047912),(1281,73450914556265487559999694),(1282,85772108693537),(1283,100616052662429),(1284,133602945056927),(1285,824246703410593945),(1286,1117021365884239977),(1287,1116991675178483832),(1289,1693419988130259000),(1290,129205234262191),(1291,123615100178952994481725446),(1292,120959836577949),(1294,14094123083),(1295,133605092688055),(1302,15704998003),(1303,133605160050841),(1304,7896044219949998620695),(1305,74961665921321318558793817),(1306,1094500068206264470),(1307,133606300901577),(1308,133606300901530),(1309,11437373169657520111647),(1311,16309305527),(1314,1441218405239021600),(1315,1116992773615460380),(1316,138555110080632),(1317,188022327369750),(1318,15973269646),(1319,15973072935),(1320,15972229135),(1321,15973302287),(1324,129205234262170),(1325,195614475623089176797392363535),(1326,129205167079578),(1327,3210003715043029680153),(1328,16309256351),(1329,1071957328373555342),(1334,136351656837177),(1336,76472675473257231524511897),(1337,128658297012326),(1338,85771571437601),(1339,1139534415548457120),(1340,13872496536165609562167),(1341,13208332681419566997542),(1342,10588976087196414443552),(1343,9150404814659709632569),(1344,5111711970866114490478215791067284),(1345,1053944579467083944),(1348,128656686399566),(1350,113648177664765879021682744),(1351,136355146842232),(1352,128655343992862),(1353,16912957547),(1354,128655344189494),(1355,138554169868318),(1356,133053390503966),(1357,1135009372759752872),(1358,16913416251),(1359,16913416378),(1360,86871619936289),(1362,138555109081147),(1364,1950091078002802717),(1365,131407076417743),(1366,12282232991),(1367,12483428467),(1368,16241868944),(1369,8929282598548227899470),(1370,102264782872600),(1371,133053390454808),(1372,128655343943704),(1373,188030850195478),(1376,129205167055014),(1377,64684246684886104099962903),(1378,1071985915675910286),(1379,601709891971126391395910795464),(1380,589315680502772166238040866874),(1381,133055940870240),(1382,136351925076083),(1383,136355683713144),(1386,128657894359136),(1389,1139512970910605342),(1393,56825306493165181198278796),(1394,102816619511962),(1395,1058448729051619482),(1396,837755302798901281),(1399,128658297012407),(1401,1013412181545558074),(1402,113262180851790),(1404,123155906756641),(1405,1053965468711075873),(1406,1134992876326101023),(1407,1053965468308422689),(1408,837758052048543802),(1410,1153045213155106961),(1411,123155906789409),(1412,7969961801733878521992),(1413,927828391167139870),(1414,15973302438),(1415,9335079445721964552407),(1418,1008906382692761633),(1419,1958115),(1420,86871888756769),(1423,87421443293329),(1425,96722994631040267217993760),(1427,1958119),(1429,15503655095),(1430,1441278886632980512),(1431,1585388571379499040),(1433,127008023109782),(1434,12282306727),(1435,4462667441650463633521819805425804),(1436,4624936607492623158634518515122312),(1437,93700532062156804384350223),(1439,138554707288269),(1440,12617998509),(1441,129206710821018),(1443,8117288054694580789388),(1444,2097383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457765 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xebc31289c1072d 0x1c8c27486d68017 0x1d543058410802b 0x1de54080e48057) (w 0x24631c81ed0dc5 0x82049c8570041 0xc444d740cd90a6 0xad6273864684db)) (q (w 0x23c34242bd8c9a 0xb1e3c786b8811f 0x130a16cc96f0041 0x5ec4c042db8656) (w 0x23ec07942f1904e 0xc263b68b088607 0x18a18ec1e910b9 0x228401043218102))) (q (q (w 0x195411586e4865b 0x6a40a5422b907e 0x9a419b414b8192 0x4f40a08a0086a7) (w 0x24fc00b43758286 0x8f21deca9f0a46 0x146c44081750052 0xaa423383b705c2)) (q (w 0x2a7a0baca9f002e 0x1d44ca40298052 0xf0e35086ce85c3 0x148c1dd87dd0ffd) (w 0xfae291893e87cf 0xce436380750c89 0x69c54a43ff86a6 0x232c2e187f1079a)))) (q (q (q (w 0xc3422d43cd800a 0x1641e684a10803 0x9540028259073a 0x2b5404c811707ce) (w 0xf361de83eb075e 0xf3417e821702fd 0x85e1de83eb1572 0x10cc18983f702fd)) (q (w 0xfac10b83810386 0x85e1dd83bd07ce 0x126a1e6ca750c4d 0x2ac56143e7880a) (w 0x47449940ab80de 0x3641ea80a9079e 0x1bc0ed80ab020a 0xbf41c68499067a))) (q (q (w 0x13a44b840a9873a 0xf4c1e781270c9a 0x128408283d51196 0x193427486388157) (w 0x101608c88ca81b3 0x101406c80530159 0x16ec054849f0156 0x104401585df0b86)) (q (w 0x5941e483e707da 0xe7426f851f0a4e 0xa54214825704aa 0x231c305844b0532) (w 0x128414687430526 0x10cc10b83bd146e 0x1ccc27486d88057 0xac267893e8153))))) (q (q (q (q (w 0x362015c2170e86 0xdbc3a540ab8232 0x98c3b5860b0942 0x294a146c743077a) (w 0x1adc36942958a3e 0x44438b830a8533 0x20b42e183d50156 0xf9e00a82e705a6)) (q (w 0x41408889150615 0xfb45288416880b 0x1d543a7829d0bd2 0x101449c85c3105a) (w 0x10160168743073a 0x2ac1ab88031195 0x16402981c101b2 0x11ac250838b0946))) (q (q (w 0x112c3b5832507ea 0x541e483e7080a 0xef4271851f0a4e 0x95c12a8743073a) (w 0xa64015828d04b2 0xb9c17041c1842e 0xdbc06c80150942 0xe740e0838106f6)) (q (w 0x85c14c802b051a 0xa7401682d48383 0xc2c05d839b0206 0xcdc037807305fa) (w 0x170c41687f10676 0xdbc49d80d90942 0x1012039c34b0702 0xfd451f42e1842e)))) (q (q (q (w 0x147c1f382e10896 0x541e4807309c6 0x9543a1839d077a 0xa64015828d04ae) (w 0x1ce10b81c10786 0x70644d852709c5 0x138424a80bf1685 0xf24039857b0ba2)) (q (w 0x95c12c802b0382 0x85c3a183bd04aa 0x9ac183894c8057 0x17a4203855f04c2) (w 0x94a039c4750556 0x1cc16282d7061a 0x11d415585e907ea 0xf4c3bc80f280e7))) (q (q (w 0x2bc062830b0216 0xbac01683731112 0x1cc1a587510e12 0x17a420383f50abe) (w 0xe741de82ab08ea 0x85c00a802b0e86 0x14ac0d8852e80e7 0x2cc017803101a2)) (q (w 0x1bd4054830b0892 0x34627486690d3a 0x3640f289030785 0x344085c0350d62) (w 0x162429f854b048e 0x8449c85cf0c5e 0x157c33481170456 0xe741de84e90e6a)))))) (q (q (q (q (q (w 0x1cc14c80150056 0x42c30f40d1842e 0x1b9447483bd0042 0x24e42e785890caa) (w 0x14cc01880f48217 0x3ca0d8c0b10ace 0x14bc0d8856f139e 0x23d20d8c1e3121e)) (q (w 0x12844b88a310c16 0xf0c4c98a1f0f3a 0x8ac12380210362 0x162429f810b0616) (w 0x2a41de89390b9e 0x1a3414c801505ce 0x195408b86550da2 0x1cc06886db0abe))) (q (q (w 0xac10b839d002a 0x1c1416f827c80e7 0x161c3e2893907aa 0x116c08b822b048e) (w 0xcbc256849f00b2 0xe741de83c9060e 0x542af86690e86 0x1cd444e807303c2)) (q (w 0x17426b40d1842e 0x9f4186888900ae 0x1bdc49c410b93a2 0x42c14c811703c2) (w 0x34415482c9058a 0x2274334801500e6 0x1d0c1ce83bd0abe 0x34610b84e90e6a)))) (q (q (q (w 0x82085c0970229 0x18bc05d811593d6 0x5408281110616 0xd4079830a8363) (w 0xc429941c1805a 0xc2a129c0f3005e 0x18bc0e082531202 0x841038221121e)) (q (w 0x1a7437a80a9048e 0x14fc2c481e109d2 0x13a40d889390b9e 0x9541ce83c9002a) (w 0xa64068802b04ae 0x1d2c250402b842e 0x24fa0d8c2630c16 0x85c3a1802b0a4e))) (q (q (w 0x8401c862e8057 0xaac23a875309d2 0x85c3a180d10056 0x34618988508057) (w 0xb4c250836f0361 0x24e42e1882d0bb2 0xb4068829905ce 0x24520e0c40f077a)) (q (w 0xa744d042539602 0x10cc23585c3051a 0x70414c844b1272 0x157c05d825301a2) (w 0x1d0c1ce83bd0772 0x85c00a802b0db6 0xa644a889388383 0x31406842538dca))))) (q (q (q (q (w 0x70432a83bd04a6 0x85c00a802b073a 0x292068c07303c2 0x187c009810b00fa) (w 0x19542af80ab0702 0x1b6c0688105022e 0x1cc10b80150056 0x28c422288ca81a3)) (q (w 0x2874096410b8942 0xc342c08299017e 0x116c037836f077a 0xe741de810b061a) (w 0x54068830b0222 0xac36d855f0772 0x15ba085c21701b2 0xb9c0178031016a))) (q (q (w 0x160422d829900de 0xe741de836f061a 0xc2c08886d10d1a 0xee4065801501a2) (w 0x85c01586db0abe 0x237400d81b4816b 0x173c2c4853f0a8a 0x128451889711196)) (q (w 0x2a406c810b016a 0x4440f086d10d1a 0x1cc06880150616 0x6e015839d042e) (w 0x91c0e782290a61 0x682085c5890aea 0x24e41ea86d305be 0x6d408585ce836b)))) (q (q (q (w 0xb405a84a100f6 0x2a43a183bd0912 0x4440f086e50d1a 0xe7406880150616) (w 0x85c0fb83c30056 0x1002054c0730036 0x124407a84a100de 0x42e01c861e816b)) (q (w 0x24e40da80210da6 0x2a405a854d0b86 0xee400d81f70786 0x1b6c3a1839d077a) (w 0x1cc068830b0222 0x6e10b802b002a 0x4440f080470dc9 0x5403980d10616))) (q (q (w 0xac00d8655042e 0x12841548888808f 0x3cc0578491016a 0xf0c0fb8a308153) (w 0x2bc03780a9146a 0x1d0c1de80f301ea 0x34418581110db6 0x85c015801500e6)) (q (w 0x6d2023c0470a9a 0x1954023802d12a2 0x34418581110036 0xe7400a807303c2) (w 0x85c01586e50e86 0x6c29388a48037 0x50454d401b842e 0x26ea015c143027a))))))) (q (q (q (q (q (q (w 0xac4cd82a90036 0x13a430f40478e86 0x12ec1a940738c5e 0x280c22540a98b52) (w 0x170c41687f10152 0x6c1de82990b16 0x1364199834b0e86 0x11c29380150156)) (q (w 0x15ec18d83848153 0x11c3a185270152 0x11e3a1893f0666 0x12843c482a906c9) (w 0x1d0c00d83bd008e 0xb9c00a40478056 0x6c16782df07c6 0xaac14c829d008e))) (q (q (w 0x277c03940a98e86 0x170400a852707c6 0x26cc250802b01b2 0x12cc062830b015e) (w 0xfd40d8805d093e 0xaac00d83950d6a 0xae1de80470e86 0xef401581f70f39)) (q (w 0xb40a3818e8057 0x14fc44580f7082e 0x2bc05485ad0b4e 0x112c22a844f07da) (w 0xaac35a83f50362 0xc2c01583c300f6 0x26cc2508395018a 0xef400d8743008e)))) (q (q (q (w 0x54583812c8153 0xa6414e8527052a 0xc2c1e1807b0556 0x1d0c02389b30942) (w 0xac05483bd0036 0x163406286b508aa 0x1d0c1de801b072a 0x19a2015c3bd0626)) (q (w 0x2a632a804789d2 0xae00d802b1375 0xb3c158824b1179 0x60c2c6823c8157) (w 0xef441382f1000a 0xfac01585230036 0xa04123401b8056 0x2d60b2871a8057))) (q (q (w 0x3462c5880306a5 0x34a07bc11b1229 0x2b6c18540d38506 0x14944f8411b960e) (w 0x2a44185811b0307 0x63e11b86328237 0xebc2d1849713cd 0x285400b80050c66)) (q (w 0x27c454b418f831e 0x1842f7418f831e 0x2a5c05e83b113ce 0x63e0c785250c66) (w 0x13943d189f70d05 0x6c61018687152e 0x285411b810f160d 0x6c608d81b10cfa))))) (q (q (q (q (w 0x5c0dac1a90009 0x6c608d81b10383 0x46c0d8818f15f1 0x100c17c83a88237) (w 0x2c1444e83e8831f 0x56603281588363 0x27fc44a82f50c25 0x9dc4c841f79192)) (q (w 0x82101c1a70622 0x108c010411b8236 0x19f4084865e842f 0x8f625888d08453) (w 0xf4a129c46112a5 0x170c12383d501a6 0x153c2a685490afe 0x43c39040d38446))) (q (q (w 0x44c08b864b0c5a 0x7b431842578e62 0x9de47b814e84d7 0x26da13ec47505b9) (w 0x209c409823d09b6 0xfd435a423d8a46 0xa0e1e388fe8503 0xa3631881170c81)) (q (w 0xa5618d857b04c1 0x2272162c47f112d 0xbc411e42c9960a 0x1abc4f48260847b) (w 0xb760eb81c085af 0x1c3439d81dd0e35 0x192c086868485c3 0x5e60bc823e85d7)))) (q (q (q (w 0x8fe09e81411505 0x5c49780c915c9 0xbbc55842f1882a 0x2b2c14d8273118e) (w 0x26ec1d9897f0ffe 0x2a7c1ba8acf0556 0x9ce178801b002e 0x1421e8907127d)) (q (w 0xbbe13981a70626 0x127c17783a303b5 0x14178801b0626 0xcda0edc273034e) (w 0x20f401042738fe2 0x16c02b8b4285df 0x120edc1db05e3 0x76e0ed8017034e))) (q (q (w 0x177217cc0390041 0x148c023432f960a 0xd5e01a8020808f 0x139c01085ef0cc5) (w 0x151a1b9c5230cd2 0x148c33483730352 0x195406480470caa 0x51c1614047808e)) (q (w 0xe0601a861686e7 0x265a1c2c345001d 0x230c24d83950a06 0x2c1a1d1c6b50626) (w 0xe8a1dec10501fa 0x6d404c43c7808e 0xf9e1e381b587ea 0x204583831d0c61)))))) (q (q (q (q (q (w 0x199c32c89b10116 0x100633083cb008e 0x241c2e9805d1469 0x1fc32984010f06) (w 0xfdc21e865f0622 0x11c1e58529078e 0x15d459d84908803 0x1982201c51f0a7e)) (q (w 0x1e7452341b5836a 0x14a2202c1e104d6 0x104627980470796 0x101602384050ccd) (w 0xeac22a85cb0429 0x21340fc81a90296 0x197405484e70cc6 0xf1c02384f30822))) (q (q (w 0xd54200800e8297 0x149432e80470cce 0x196401c8616842b 0x100432d82690ca2) (w 0x1d5448e840f0cba 0x10ac10a84cd0bf6 0xfb40238667081e 0x52c3348525078e)) (q (w 0x3a01cc3c7036a 0xd2c1aa89a9145e 0x6d632e80470cce 0x17ec3aa83730825) (w 0x199c21581b5099a 0x14941e383ed008e 0x198401c814b0cd2 0xd2201cc40507ce)))) (q (q (q (w 0x24d20a5c3110f36 0xd541c241b58b7a 0x3c040830f0696 0x11c33383551352) (w 0x8562728668801f 0x1494188c0390cca 0x1952007c00f0cba 0xe4332837389da)) (q (w 0x183442a80a6870b 0x18321e3c05f00aa 0x18e1e3806300ce 0x40a033c5250429) (w 0x13b432a80c70d1e 0xe0401c8665002e 0x68432c41038ca2 0x1f141eb858b05be))) (q (q (w 0x228429285870cba 0xe1427280170cd2 0xe0600780390cca 0x9ac523884b06e5) (w 0x199c1c0826b83c2 0x194401c8665008e 0x162c3db839686e7 0x161c35687c50a16)) (q (w 0x13ac07988a1015e 0x19741c28a7d002e 0x199432883110a4a 0x3c02386670072) (w 0xdcc01681030c9e 0x1994023866704d6 0x19c583400f8072 0xe43328103001e))))) (q (q (q (q (w 0xe61a0895a801f 0x1482023c8830041 0x47c50340678a46 0x9ae3d4862a8207) (w 0x282a188c12513d5 0x4ac0fb43418246 0x15ac2cb830083ef 0x5b423b83f286e7)) (q (w 0xe741ec87008703 0x65459f43858b16 0x2cda0cac01711ee 0x267c1684127824e) (w 0xe6c1ca829d073a 0x170c597839285a3 0x3cc41c854d053a 0x210a1cdc2d1015e))) (q (q (w 0x15c2f743c78052 0xf9e00b86b300b2 0x1b821f9c1e903a1 0x16d2200c3e7153a) (w 0x74c07a440586b6 0x17bc01681870322 0x1ec00b82dd02da 0x6e60dc87fc83a7)) (q (w 0x2c8a16ec52313e1 0x79c02886b31142 0x104e4c9829a8823 0x55414d441b8d66) (w 0x26f400082a2883f 0x22f42ae859b04de 0xd741d285bf1012 0x1f141eb83d5124a)))) (q (q (q (w 0x16142c3882d0a76 0x1b2a000c2e70afe 0x18240f081e70826 0x221a137c0510d66) (w 0xfe42f282c1052a 0x11dc155872d1666 0x5c17886b3002e 0x1d1413780010e02)) (q (w 0x2a7c00d84e90cca 0x1cac37886e10052 0xccc00b843d00a2 0x5c0308b4284df) (w 0xb9c03082d08583 0xb42f782c10e02 0x14413781d70192 0x1ce2137c6b3002e))) (q (q (w 0x76c4c9870101a2 0x1bc401581e70d96 0xe9602886b30e56 0x18240f3841b0d95) (w 0xe7455943d580a2 0x5c02881850b16 0x173c2c483d48827 0xf1c1d282fd0826)) (q (w 0xa433286e109d2 0x104a1d2c01b0e8a 0xac2c382fd0f8a 0x1bc41d281e1048e) (w 0x13a41e380510e56 0xae00d87450dc2 0x161c3e283850309 0x17b401581eb048e)))))))) (q (q (q (q (q (q (q (w 0x1441e3801b0e8a 0x9bc38880170796 0xd40e986828057 0x32457386cb0c56) (w 0x9bc388802b03ae 0x1acc00b847700a2 0x14629289fa8057 0x9be359802b0e3e)) (q (w 0xe040b688e1030d 0xf6c2008a9f068e 0x11ec015871f13f6 0x5c13787110d66) (w 0x276c1378a9e868f 0x2a7a137c711068e 0xac38f86b30306 0x1c7c2928212868f))) (q (q (w 0x9ac3fd43858056 0xe964fd86b284d7 0x1c7c359802d04d5 0x15340eb83e70056) (w 0x149c3a284110afe 0xac38f86cb074a 0x1acc1c2874704de 0x5b423d87d9068e)) (q (w 0x9ae00b86b3068e 0x1aca137c381153d 0x9bc015871f0306 0x5c13583f90d66) (w 0x9ae23c88b48057 0x2254121833f130d 0x1e22121c63d0c86 0xda432183c1054a)))) (q (q (q (w 0x90c00b82bd0c7a 0xd8c321863d0fbe 0x190c23182968487 0xd8c3218369158e) (w 0x90e1b58243059a 0xa44019833f1395 0xda41b5864309e6 0x1932137c24306c6)) (q (w 0x90c239826f0b1e 0x2c18685f48487 0xad2005c36906d6 0x83c2e6426f8486) (w 0xc3c00589630523 0x90c44a80051572 0x19341b486430782 0x914264400b84de))) (q (q (w 0x3641d789b28487 0x191a122cab70016 0x193412284e70aee 0x22a2122c3af052e) (w 0x27ec4f88039064e 0xbd44ef82f70042 0x91429283e30c86 0xa5a01cc6150016)) (q (w 0x2c12280391366 0xe64f586348017 0xe2122c9270055 0x1cdc550828d0176) (w 0xaa01cc641020a 0x1841ca426f911a 0xa3600283af00ba 0x1c4a14bc3af0729))))) (q (q (q (q (w 0x276c08b868503a6 0x144c333872110d2 0x116423b86a5052e 0xe0c1fc80171492) (w 0x274c0d186cd00c2 0x155424841d3843a 0x1a1443d87970e26 0xd402c86cd00c2)) (q (w 0x61c316814702aa 0x11dc3988a0f0466 0x644307821903a6 0x75c016816d043a) (w 0x74e0b681d310a6 0xaa152c3830055 0xdfc19742b59362 0x2c6431982290a4e))) (q (q (w 0x2c1a15ec105160e 0x8a458c8633065e 0x277c0d842f5820a 0xddc58c8229020a) (w 0x6c63198b0705ea 0x6c60d88109001d 0x6c60d8811b1631 0x8a630c810d0c29)) (q (w 0xaa17ac91d0db9 0x66c01542f7861a 0xc3624e802a8337 0xaa193c49f0055) (w 0x6a4015432f87ea 0xcfe24483fa8353 0xaa1a3c4990055 0x12c40154363892a)))) (q (q (q (w 0xdfe25b802a86d3 0xaa183c3070055 0x125c01543138626 0x69e0d3802a8707) (w 0xfe21c2c8890055 0x230c01543a58912 0xf1e4cb802a8783 0xaa1eac9810055)) (q (w 0x272c01541df83be 0xf9e3b5802a87b7 0xaa1fac74b0055 0x6cc01543f98a1a) (w 0x7e60fc802a8367 0xaa1fdc489138d 0x1aac01540338066 0x10462c0802a8803))) (q (q (w 0xaa209c6af0055 0x244c015441b8b1a 0x10b6235802a884b 0xe62217c9090055) (w 0x211401543998912 0x10d63df802a8867 0xaa21bc4ab0055 0x145c01544399222)) (q (w 0x111626e802a8883 0xaa224ca390055 0xd0c015444f946a 0xd3e1a7802a8687) (w 0xaa228c4b50055 0x1e740154459909a 0x117e256802a88bb 0xaa231c489153d)))))) (q (q (q (q (q (w 0x1224565428f851e 0x11ae51f802a88cf 0x17b2236c4891531 0x1ad4015446f8912) (w 0x123e3c4802a8917 0xaa192c3250055 0x5fc015449394c2 0x70e0e1802a82ff)) (q (w 0xaa0b4c48902d1 0x12244bf42ad855a 0x71e0e3802a892b 0x5a20ac4150055) (w 0x12240ba40178912 0x125e4d9802a82eb 0xaa014c4890051 0x9b401542038406))) (q (q (w 0xdd6244837484db 0xaa141c2830055 0x52c01542818502 0xb5e16b802a8297) (w 0xaa0cac4890329 0xe9c015423d847a 0x126645d802a874f 0xaa1d1c3a30055)) (q (w 0x1224160402b9412 0xb2616488108583 0xf32244c4771589 0x142c1e4449b816e) (w 0x236c4fd83dd116e 0x9021eec9db01ba 0xe94211851302f6 0x1844ed83dd01ba)))) (q (q (q (w 0x7041d385ef0d5a 0x376063808b1156 0x5ee062830f10f5 0xada1eec47b07e1) (w 0x1b141b286cf057e 0xade3628365076e 0x1ffc1b885610659 0xf4c2e780170b12)) (q (w 0x2c3c360834b073a 0x2c3c36081170d8a 0x139436742bf8d8a 0x194c15b82bf065b) (w 0x1db42b98016856f 0xafe27286cf0d8a 0x1b0414a80010d79 0x13ac12f85731142))) (q (q (w 0x1b1435d86c3002e 0x1b3c36682b70666 0x374337810909ca 0xade15f85610ca6) (w 0x139400b85730d9d 0x8436282b706ca 0xa5400b42b78d7e 0x1b142c586bd0662)) (q (w 0xe8215fc39d0696 0xb429b838904ca 0x22840b6818b03d6 0xa5435e802108ee) (w 0x1a2c36186cd06a2 0x67c1a586c50d76 0x176436341eb8796 0x5b40c58853005a))))) (q (q (q (q (w 0xb9c0c5c02108ee 0xcc6198829484cb 0x1a2419882650d79 0x7ac291899d1216) (w 0x20b427686b9002e 0xafc2e785c30b12 0xe7415b819f0d8a 0x7ae32981170ca6)) (q (w 0x62c50a82310d11 0xb9c010816d12f6 0x1afc1e985c3105a 0xadc0cf8117002e) (w 0x62e32981eb0696 0x7ae15483b71375 0x7ac14a818b0d79 0x251a0c5c6c5002e))) (q (q (w 0x21a41fd8061089a 0x65421f89331136 0x149436280170d7e 0x62c36083af1376) (w 0x3c43374195856e 0xbf41ca8869015e 0x1584089887105d2 0xebc292819f0d7e)) (q (w 0x8ec47b86370d9a 0x194c1a586c507f6 0x62c36083af0a4a 0x5a0cac195056e) (w 0x1b040ca889b03d6 0x62e19686c50316 0x1b141bd83a90c39 0x18410d41958316)))) (q (q (q (w 0x30450c89e7089a 0xa400b83fb046e 0x1b3c0ca8525078a 0x1ee20cac18b09ca) (w 0x8205dc11f0176 0x139400b86cf0eca 0x194a08fc18b0052 0x1b041e2818b8226)) (q (w 0x1b0210dc6370232 0x6963628117034a 0x27ac34f421b8436 0xf1430e8b15016e) (w 0x86e082821b0ca6 0x8c6362810f1629 0x8de02080b7168d 0x13411b807d0201))) (q (q (w 0x29c4344404d8576 0x13400880b701ce 0x13610d81050462 0x13602681a50ca5) (w 0x39e026818b0c6d 0x21408c80bb0d81 0x39c02686370d8a 0x406086866e81cf)) (q (w 0x1874026863701ce 0x18dc36282c8809b 0x42433780850226 0x194c08b86c10c3a) (w 0x44e486869e81cf 0x23da0c5c07d1629 0x1f402b8b1503e6 0x28c05680e70d8a))))))) (q (q (q (q (q (q (w 0x28e0738065020a 0x2b8c46281bf02f1 0x26c05c80b701f6 0x17419340ad813e) (w 0x6542d280b980be 0x2b458a818f03e6 0x39c02681050d8a 0x27e12d80a3013e)) (q (w 0x27c47b80ad1629 0x39c02681050d8a 0x44c58a409f8146 0x1b1404f802511ee) (w 0x27e051809b01ce 0x1f4056c0650149 0x3ee073809f020a 0x37c089c9df07c9))) (q (q (w 0xec41f240df80da 0x41436280e713be 0x1a240ad82c282f3 0x15c3fa80e5038a) (w 0x41405280e700b6 0x5e41df83e50082 0x3ec58a842101be 0x39c08286c50046)) (q (w 0x38a020c09f0146 0x39c08283bf00ae 0x28c04b80410316 0x1f427a8b14812f) (w 0x10404b81050d8a 0x39c04f8105015a 0x25e15d8b148083 0xddc07585cb0171)))) (q (q (q (w 0xf9404e811f024e 0xfc04b818f08fe 0x13408286c50086 0xfe020801301ce) (w 0x29a021c1bf03fd 0x41402583e100ae 0xfc00880d50086 0x10840208105031e)) (q (w 0x44a025c6c501ce 0x4c23f806d013a 0x11447b83e4809b 0x116009847f004a) (w 0x114075804b01c5 0x414362847f009a 0x106020801301ce 0x39c08289151629))) (q (q (w 0xfe30e8041007e 0x10636280850589 0x18dc08680bb0cdd 0x39c1f086c5007e) (w 0x21406d8040808b 0x39c022810d0cde 0x39c1d8803f0c6e 0x18dc04281008083)) (q (w 0x9e430e4045807e 0x40402280e70d8a 0x10601f86370082 0x18dc02081190d81) (w 0x4ac1f7403f807e 0xc8c3a889e68083 0x116362804113be 0x18fa025c5610c7d))))) (q (q (q (q (w 0x104c2b082470ed2 0xf0c14181df043e 0x135401f89df008a 0x7dc095818f0842) (w 0x1063628041032a 0x4ac02083b107d1 0x7bc30e40418c3a 0x102022c195065a)) (q (w 0x13635086cf0a4a 0x18fa036c32f0701 0x10cc2b083ff0fe6 0x9841f2834b06fa) (w 0xc1c35e819f13be 0xaa401b82fd05ee 0xec40b38a1913ce 0x149c367861d0256))) (q (q (w 0x11402680410a4a 0x95c33340378d8a 0x195408b86d68083 0x7340d78530808b) (w 0x73c00681cc809b 0x25e14b81d8801b 0x1ddc1f684a5086d 0xc9413186c7123a)) (q (w 0x12a04ec6c507ea 0xedc04e82d70eda 0x170c3aa86c50766 0xe741e985c70ece) (w 0x113a025c6cd007e 0x276137848b00b2 0x236a04fc03f0595 0xf1c1d689630522)))) (q (q (q (w 0x9bc17b836b112a 0x1b1404e40a38802 0x9841548a94815b 0x1264193828b0656) (w 0x116402b805d0692 0xbdc362848f072a 0x13fc0fc83c28173 0x2ee36280b90ffe)) (q (w 0x35604289fb0d3d 0x32c1e4804b1061 0xd2c3bd86c10652 0x2ec12a845b06de) (w 0x32e36282f70172 0x139c364868f0d3d 0x194c1dd80c10d9e 0x2e412a845b0196))) (q (q (w 0x32e05d86c505ee 0xfdc08380d50cdd 0xf0c1dd804b0ca6 0x162c2e7853f015a) (w 0xd2c35e877b0d82 0xdc431b836f007e 0x2ec12a845b00de 0x1ae436282f70172)) (q (w 0x22c2f5404b8196 0x14fc1c7844f00de 0x1dec36083d30b9e 0xe741a5803f0d8a) (w 0x19ba05dc02d0172 0xe1405780f3018a 0x1d44384802d0176 0x1b041e985cf0a7e)))))) (q (q (q (q (q (w 0xd2c01f86c50ef6 0x2ee02580b9073a 0x12c05d84791555 0xbc41fb404b815a) (w 0x126405682f70b56 0x15c24c40bb8096 0xe7404f40cb8096 0xfd435e82630172)) (q (w 0x32c1c2829d0176 0xe9c1e1409f8096 0x27c36083af0d3e 0x59a04fc0b90196) (w 0x2b41fb82750ffe 0x2e4362804b07ea 0xb2430e404b813e 0x6c400409f8d8a))) (q (q (w 0x1aec3458153015b 0x1ae4025819f007e 0x9ca05cc2e70796 0x24e412285c31002) (w 0x944158842d0602 0x16842d982a3055e 0xb4c003829d003a 0xfc35d868b0e9e)) (q (w 0xf2c21e804b033e 0x162a003c32f05ce 0x1c41685c3015a 0x12c01f80b90d8e) (w 0x14941e140078796 0x24cc00386c1013e 0x752003c04b01da 0x117a00ec525075e)))) (q (q (q (w 0xb9c2ce84a50626 0x1b34019801d0d82 0x1b1401f83c308a2 0x10a419a80ed1266) (w 0x67c13486c707ce 0x1e00382630096 0x101c12c840912f1 0xf7401d8426803b)) (q (w 0x207419f403388f6 0x11ec29085230066 0x142421140338042 0x5c0b689d30092) (w 0x11ec290803302a2 0x11ec0c640338042 0x27e0eb80168093 0x5b400b40ad8076))) (q (q (w 0x5a05cc47b030e 0x121c12040bb942a 0x7405d84fb002e 0xd405c81510302) (w 0x27c01980ad08f6 0xebc105401d8042 0x85c394409f8796 0x102c2038a9b09ce)) (q (w 0x50c0a0813d101a 0x2e606e8020815b 0x291204fc09f0159 0x2ee27b80ad82c6) (w 0x85a065c3b113cd 0x212206ac40b080e 0x35606a83750626 0x1bec01080c71041))))) (q (q (q (q (w 0x268c1a9806f0cfa 0x17ec2ba87f1039e 0x28cc21584cd0c0a 0x15a404f873114fe) (w 0x1b1409e81430282 0x255c03d897481b7 0x28432f80fd022e 0x8e4107834b0716)) (q (w 0x70c1ea81fd0136 0x1c9406d84450882 0x27c38c840b0812 0x1cd4002819109de) (w 0x10dc2b4872909ce 0x212417e813d0282 0x103400b84390d8a 0x50c06a823f080e))) (q (q (w 0x139c0d587348137 0x28604d80d50e52 0x1f84026851f137d 0x1f8c1ce857f0fd2) (w 0x197c08b80ad148a 0x10241fe821f0472 0x1cd427787190d26 0x1b142b4872909ce)) (q (w 0x10e453f87310136 0x50c0508a33047e 0x3542068017086e 0x27c09e8141080e) (w 0x14741c68434809b 0x139c4248735009a 0x3543948017047e 0x136205840d0286)))) (q (q (q (w 0x43a04dc06f0f51 0x1ecc19c409f809a 0x2b63b783388143 0x1db206ac04d04c1) (w 0x1343d740db809a 0x39e026889481bf 0x22ba075c04d1131 0x1341ed40fb809a)) (q (w 0x41e02681448203 0x1d42087c04d07f1 0x1342af4113809a 0x49e026842e823f) (w 0x21ea09ec04d10e5 0x1344ef4141809a 0x51602687d08287 0x113a0a8c04d08b5))) (q (q (w 0x134408415b809a 0x59e026889c82c7 0x2ce20bcc04d08fd 0x13427d418b809a) (w 0x4e60268138831b 0x9da0a6c04d0299 0x1340c74195809a 0x696026827c831f)) (q (w 0xb5a0d7c04d03ed 0x13416441bf809a 0x5ee026817a8387 0x2720e2c04d0611) (w 0x134051409d809a 0x136026877a8147 0x2aea0e6c07507e5 0x6920eac6e900f6))))))))) (q (q (q (q (q (q (q (q (w 0x8b4078802d015e 0x76603d824d0492 0x37e06f806f0add 0x1bca0efc01b0de5) (w 0x27c31d41ef923a 0x4340fbc6210dd6 0x63c37541f98222 0x19cc15e81110c42)) (q (w 0x53c37541fd820a 0xd2c1aa86730c76 0x92419b81d5080a 0x10420a7c6e9049a) (w 0xbdc155813d0af6 0x4f427486f483ff 0x1b4417b82ab0822 0xe9c02b866c8417))) (q (q (w 0x9b2105c6a30416 0x82c107c28507ee 0x3542f886208417 0x1a8c02b834904e2) (w 0xbdc5a182f7041e 0x82e105820f0636 0x1bd43c0817f03dd 0xfdc52584e70b72)) (q (w 0x694037805b0dde 0x1bb412782491042 0x1a8c01d820b0dd2 0x247441b814e82ff) (w 0x13a437986f503df 0x1b4412782490036 0x1bb40bf80c7041f 0x139c377417f8416)))) (q (q (q (w 0x7f437a81d90437 0x1a8c23e85210a46 0x1e0448e86f30ce6 0x7542de85b90a7e) (w 0x82c374817f0ce6 0x5fe376824f0492 0x1a8c00b82ab04fd 0x76427686d083b3)) (q (w 0x19ca0bfc17f074a 0x1a8c0ea8abb0136 0xebc07384968137 0x1f343a786eb130e) (w 0x247410785df05ee 0x6c27486f30dea 0x92436884ed050a 0x1b9c376824f0496))) (q (q (w 0x6c445041d982fe 0x178417b80cb0b12 0x258437981e7123a 0x374127824908ee) (w 0xbdc4d3420b8d46 0x82c1fb80050146 0x60c1c040a38dda 0x1a8c05183a5002e)) (q (w 0x5c16e83808147 0x72c450420b874a 0x155c01681fd025a 0x16b42c486730d46) (w 0x51c124824b0e9e 0x10dc1b486f48397 0x72c37783f709ce 0x247420b86f30416))))) (q (q (q (q (w 0x1bac3a785a71116 0x92c12480dd0146 0x1b9c37686a3049e 0x267a051c1d902fe) (w 0x195c3a782e7022e 0xe741d783bb0dd6 0x1208bc24b0492 0x7bc37941cb855a)) (q (w 0x139c37a81170396 0x72e12782490dde 0x1d3c375809b0c41 0x92c12487cd0b76) (w 0x26e051817f0dce 0x75433980c3074d 0xb416a85a70fd6 0x1b9c351824b0aae))) (q (q (w 0x51c05181d902fe 0x93c04d85df082e 0x1bb40e586ed0492 0x764051817f0dce) (w 0x28c56080168147 0x26c2ef8417028e 0x93c12486ed03b2 0x1d3c0fb409b8d46)) (q (w 0x16e40c487cb03ca 0x75403d81f90b7a 0x92437480330ce6 0x1a8c04d847b0496) (w 0x1d3c4e288a08067 0x7e437986eb03ce 0x84c33989c30a4a 0x92c124803301ba)))) (q (q (q (w 0x5b427286f50136 0x1a8c27686d1002e 0x207c06b83d88067 0x5b401986e70556) (w 0x139400b86d10dea 0x41a019c6a309da 0x5b41a182e310a6 0x1b6197847b00da)) (q (w 0x1bac16f8525050d 0x92c124874f059e 0xa041898b428147 0x1f2c05186e70187) (w 0x17940a781bf0b72 0x13a437986f5013a 0xcbc03686d10036 0xa1206bc6a308f6))) (q (q (w 0x26c01980d70382 0x26e197809c8067 0x1bd44e4832f0435 0x11ec02889fb12c2) (w 0x14601986bb0d46 0x133404f81ed0c75 0x1b9c051834b0c42 0x139c37a85251046)) (q (w 0x177c3aa87cd0bf6 0x93c124891d0856 0x1bd421282848147 0x1bbc01986bb09ce) (w 0x28c379805107ee 0x14602886ed0dde 0x1bd4274834f0da1 0x1aec02889f10a4a)))))) (q (q (q (q (q (w 0x1aea028c6a30066 0x77a051c033082a 0x92417387f906aa 0x1b9a06bc24d0496) (w 0x1aec05180d703b6 0x1ba402886eb0066 0x35e197846a8147 0x1aea06ec0330d76)) (q (w 0xb3405180331052 0x43c08b823c829f 0x37437784e70dea 0x6ca06ec0a3029e) (w 0xe5406286730e9a 0x1bbc27386f5022e 0x1d3c41685c305ce 0x92412580510dd6))) (q (q (w 0x28c17b80330d76 0x1bcc48e86ed01ae 0x1d3c2d3888b01ba 0x1aec127824b0492) (w 0x37602886eb0066 0x37e1ce82df01bd 0xb407988590365 0x19cc08880df0342)) (q (w 0x2d0c1ce80af018a 0x1bac01986bb0f0a 0x1b9c05182f700a2 0x374373820301ba) (w 0x14601986bb0146 0x11844a280670de5 0x93c12484770846 0x1aec0ed86e7002e)))) (q (q (q (w 0x1bd427686d10066 0x1bac351805109ca 0x19e02886ed074a 0x28e22981130fa9) (w 0x37629f84c101e9 0x37e0aa847b0981 0x43e23981551039 0x13b43688067002e)) (q (w 0x1a8c01986bb00a2 0x1260aa80488067 0x139400b81830de9 0xce02880330d46) (w 0x1672028c0c915cd 0xb9c21580d1091a 0x3460c0802080cf 0x5a089c1d70041))) (q (q (w 0x1fc233405180a2 0x6c00b89f10a4a 0x146028811788c6 0x53e0288213002d) (w 0x554181802d0585 0x206c237416d85ce 0x1494233816d0696 0x6c57a8463029e)) (q (w 0x76c00b8051021e 0xe0401040518042 0x5041d28380821f 0x118c2f78059061e) (w 0x118a0a7c021002e 0xe120a7c14f0192 0xc14034417f8556 0x436086868680d3))))) (q (q (q (q (w 0xbdc24b898701cd 0x71c2cc830c8303 0x6440a38005065e 0x14e43b381cf03a2) (w 0x1402e815a8307 0x12642f281be8313 0x6860c48473065e 0xcbc0ad805d04dd)) (q (w 0x4dc53d86948367 0x57c05341338266 0x1941b681291612 0x8cc0b589d2814f) (w 0x57e22a8186826f 0x27aa015c1550055 0x1d64248411d823a 0xcc1ac416b948a))) (q (q (w 0xe0198002830f 0x16fa0e3c0331145 0xcc2ca41cb8066 0x75e019852a83ab) (w 0x27620ecc033142d 0xcc2b341df8066 0x7be01982b883cb 0x296a0fbc0330741)) (q (w 0xcc0a941f98066 0x26019800882a7 0x2069c03301a5 0x2340a540018066) (w 0x52e026825e8067 0x25920feca6d048d 0x1a1a101c07b0fda 0xe52105c7230222)))) (q (q (q (w 0x50c317420f85ee 0xdb457e817907ca 0x1a1c082810d0c9a 0x1a1c0be825b04aa) (w 0x27741b380d482fb 0x1a1c57e834500aa 0x5f4086864d01b6 0x120c265417d8c5e)) (q (w 0x117427e421b83ce 0x1b8c1d5877f0b4a 0xc4c05780b3072a 0x8b625283a307da) (w 0x11ac0d383ed0f49 0x1c0c0f4863c834f 0xd401d86228463 0xee03e890c806b))) (q (q (w 0x5ea11bc1110ce1 0x1c448d408b8116 0x6e4449417b83d2 0xd8404a86388373) (w 0x7bc49040958dc6 0x20424c41ef8862 0x6260d981888473 0x5f211bc2370dad)) (q (w 0x20418780bf012e 0x71204bcb0715f2 0x47e1dc811f0026 0x47c07281bb00ed) (w 0x414032830f0642 0x13cc3d38b0715f2 0x1de5838097017e 0x18cc1b680810689))))))) (q (q (q (q (q (q (w 0xec42324097861e 0x134c03b830f012e 0x1ea40104077820a 0x19540848670812f) (w 0x3960848214817f 0x2fa08fc0810569 0x38205fc02909da 0x562035c06b045e)) (q (w 0x1dc08280230466 0x8e3d38b0715f2 0x38c08380110315 0x2f4040806500d6) (w 0x2c1c57c8077020a 0x1a2035c0230f4e 0x4406a8107033a 0x2f4040806513ba))) (q (q (w 0x1ac01280db038a 0x2be458387a70046 0x5e2008c077020a 0xf9405280630026) (w 0x50c02f806100aa 0x4140408367068a 0x441b6809f00ee 0x29c00c82ec8027)) (q (w 0x4c58c80811612 0x4e008810506da 0x661a284e505ed 0x1dc00c805b0195) (w 0x8a40d78525021a 0x44009800b0c66 0x1540a783268017 0x7cc029894105b6)))) (q (q (q (w 0x1dc05e800b01ce 0x18cc0c781af0a4a 0x4c1148011020a 0x2bfa005c0770172) (w 0x4141e58afb1292 0x4e0e589388023 0x170a00cc1d30041 0x8e46580e9053e)) (q (w 0x1972012c15311e9 0x60c2e340558776 0x15d42ea81ce80bf 0x1962a089a480c7) (w 0x18e2e780630b85 0x14e43f5821b0671 0x1b401040698ece 0x1b60dc802080d7))) (q (q (w 0x1af203bc07903ad 0x1c0a003c07b000e 0x3203cc939030a 0x11a4248400d8ac6) (w 0x2961ae81d48103 0x1bc03d81b30941 0x2344ac85c4814f 0x2360aa882b005a)) (q (w 0x8205ec9c90425 0x12401040cb81be 0x2f619780bc81bf 0x81c52240e18042) (w 0x29f40c180f10b06 0x14bc03b80dc81c7 0x840aa808d0942 0x89c06789390b9e))))) (q (q (q (q (w 0x195405882e708e6 0x1b6434680510052 0x43e281dc80ef 0x1dc59680018b0e) (w 0x1b6421e80290caa 0x1b4c36b82e70dc6 0xb9c000407789e6 0x173c018883a8003)) (q (w 0x2c449c81e503ae 0xd7c0fb408d819e 0x292067c56f123e 0x20e418182a106be) (w 0x23406781e5005e 0x291411385370a5e 0xa432a8001005f 0x10f427980770d72))) (q (q (w 0xb9c371868d0db2 0x1de23186d30dae 0x1da046c1610041 0x17c0ee407789da) (w 0xb1c25080a700bf 0x8405e809b0d72 0x1dc37186d705ce 0x291410389648137)) (q (w 0x382052c5830aa2 0xeec20d40bd80ee 0x3760598667019f 0x8840c981e310f1) (w 0x14ec0f785e30ab2 0x247c2b78553069a 0xb9c27980dd12ca 0x1cbc34d86cd154a)))) (q (q (q (w 0x39e172843d081e 0x16241bc8a450ca5 0xbf405780b3040e 0x162c056891f0b9e) (w 0x1284073835505ce 0x162a056c32f013a 0x2b41e181e700c6 0x128400380e706aa)) (q (w 0x1dc19780bd013a 0x29425040638136 0x201c04e80a70306 0x18c39080e10d82) (w 0x18e03b832f0136 0x29c250835501c5 0x2f435e886b013a 0x18c36987030df2))) (q (q (w 0x2d0a031c077065e 0x5543fe895900ba 0x176031802105e2 0x171c35f807b00d1) (w 0x28c2508355030a 0xaac4dd82ab073a 0x8943e7865c80d3 0x28c250807b139a)) (q (w 0x1b0440381971376 0x17456680690dae 0x18c06180630556 0xebc27286e480bb) (w 0xe5c057805080c7 0x14602e84ed00c6 0x11cc0b0815502bd 0x3aa028c0510042)))))) (q (q (q (q (q (w 0x9741cb839500b6 0x224202dc5250296 0x52c02d89bb0722 0x13b402e806308c6) (w 0x5dc476817a80b7 0x27c25c863905d2 0x187c231807b0a4a 0x13b435c82c700c6)) (q (w 0x144566805b0942 0xe2c080405180ba 0x11cc1d5805b8bd2 0x14406b4063865e) (w 0xcbc14083c080d3 0xf8c149828880ef 0x14942f281bf01aa 0x26e1978473075e))) (q (q (w 0x28e52281830b05 0xf94201834b0369 0x28c1158af31182 0x1ae4163861f0286) (w 0x79c05140a58dc6 0x29e552822b0786 0x60c103855112c9 0xdc056c1e70146)) (q (w 0x18c0528aa5014e 0x1dc04d810105fa 0xcbc04e84a1000e 0xde02e805100d2) (w 0x14615583af1375 0xf640b381450901 0x17423980370556 0xeec274820a806f)))) (q (q (q (w 0xa4583405d960e 0x16a031c03701da 0x2c1c23983b50776 0x3b4583841b065e) (w 0x70a02dc063006e 0x18e58c8633001e 0x1a601b80ed017d 0x18c03bc3b10835)) (q (w 0x3b401b810900b6 0x16e00b803780d2 0x18e010847b02c1 0xe6a034c037151d) (w 0x26e36982f70196 0xb421383470735 0x8423d81550092 0x1b5c173809b000a))) (q (q (w 0x12602d80370da6 0x5b405780b304cd 0xd545448005068e 0x27ec4e480330942) (w 0x2d22019c0370042 0x1a402d80330a52 0xce01b8ad50092 0x2c1c024c05d0835)) (q (w 0x16c0768033046e 0x17603d80ac8067 0xd8204dc15b0941 0x60a052c34b0472) (w 0x162c0c485c700de 0x29616386b9014a 0x294250807b00bd 0x1b4c35c82c705ce))))) (q (q (q (q (w 0x17e019806900b6 0x1bc48d82070145 0x79c00281890322 0x17454a40a58096) (w 0x16c02f80a50942 0x2b5401b803300d2 0xdc0768083006e 0x74202ec1db0067)) (q (w 0xe740a383d30ada 0x1644224820f04d6 0xd2c0f3890500de 0x17e229804b05ee) (w 0x29602e80371529 0x1f8424285fb14f1 0x6442e389a303ba 0x1ec0f380050306))) (q (q (w 0xdc02f84a1014a 0x16c034805d0066 0xdc041803715aa 0xdc3a1817301da) (w 0x16e08b80208067 0x402d802f0d71 0x1b4c17380290caa 0x1b64566843d09e6)) (q (w 0x532000c0330d1a 0x115c4dd83b30216 0x423a839f0556 0x119c2768033074a) (w 0x1462000c463002e 0x24fc00b402f8b62 0xf8a02ec4630a4a 0x12941a5851504a6)))) (q (q (q (w 0x1d9c29d8a13099a 0x149412385830b0a 0x174000405f8856 0x50c53b83868003) (w 0x149404f81af0256 0xde432e405d878a 0xebc02a4069852e 0xc018812c80ab)) (q (w 0x10f40bf855b0da6 0x1954058809d07ee 0xde4037829d0dae 0xbdc0ad8385052e) (w 0xe372868d015e 0xb9c1c480ef11e9 0xe0c4b5403186aa 0xebc1cb893f000a))) (q (q (w 0xc436b8525052e 0x2bc0ed86d304d2 0xc25086dd0dca 0x20e01980010dc6) (w 0xbf400483790ca9 0xd5453c80a10c0a 0x2c1430f40a180f6 0x22fc0b881270c72)) (q (w 0x149414b828d05fa 0xb1c21580a10dae 0xc25080830d72 0xcc37186e50dba) (w 0x262001c0af0002 0x24fa007c00f127e 0x29cc38d80838a4a 0x29629280b48143)))))))) (q (q (q (q (q (q (w 0x17c09481ed1571 0x27c42908ad501f6 0x15400780a10042 0x1541838397014a) (w 0x2bc06e829b00d2 0x14a2007c2070166 0x1d0c01089f100ee 0x4019800f0cd2)) (q (w 0x26a007c0030166 0x15643c806f00f6 0x152034ca470ca6 0x33c3a483c303ce) (w 0x824103800f00d2 0x405780030166 0x87c292802e8007 0x14ec3e28012801f))) (q (q (w 0x16142c3835d06be 0xb9c2158a45130a 0xbe0cd89aa8027 0x60202ac5d70e29) (w 0x1fc0524069875e 0xaa409e409b93e2 0x2bbc04d80208143 0xfb4235409b8066)) (q (w 0x128413480a7923a 0x3cc2a8888b1052 0x1932056c1db0532 0x3c446e806f005e) (w 0x9a405385e10a7e 0x298c4148a9b0942 0x11dc056802d0912 0x1d243a182990042)))) (q (q (q (w 0xcc0ed809b0e7a 0x199a04dc0030002 0xe7424b40a781a6 0x2b62c589390696) (w 0x192c050c0a101b5 0x1bc038849911a6 0x2b42e7853f01e2 0x2c603482f70e42)) (q (w 0x1bc02a80ad0dad 0x1a416685c3056a 0x9ea034c04b03ce 0x1a42a680f100de) (w 0xb3417b804b0162 0xb9417380aa80d3 0xc5404f872100f2 0x80c3f7886514da))) (q (q (w 0x1b8c366826900aa 0x26c019872f0e76 0x170c2a987cb059a 0x1e600180f10a9a) (w 0x1b5c360880700a9 0x3c0b181fc8157 0x14da007c6c70c6e 0x1fdc36c84f1035a)) (q (w 0x3c0f38a4500aa 0x29405583af10e2 0x170c0998079037a 0x15343b3888b0afe) (w 0x128400380f10aa2 0xc01982cd00d2 0x3e21e80010136 0x1cbc1ce83bb014d))))) (q (q (q (q (w 0xf641d787210d36 0x1c0c0ff84a112ca 0x18f2034c6e30d9a 0x1c424c88d30142) (w 0x79c369805500de 0x12e17b804b03fe 0x1b4c435800700a9 0x2912003c0010d7a)) (q (w 0xb1c2788a8d11aa 0x1d9c36c868d0d72 0x1e62a6857f0aa2 0xe741d781850d81) (w 0x3c42a685c307b2 0x2840f380548143 0x401980f100f2 0x13e40c24079887a))) (q (q (w 0x3cc016852c8143 0x1b0405085cf0a7e 0x11d403c807b00a2 0x12c25080070556) (w 0xc019800f00d2 0x1282003c0010136 0x2740c881e70fee 0xfdc5478005152a)) (q (w 0xf4c37b80a8801f 0xaa4247839d0772 0xd2c1b680db0e46 0x1c4250864d0932) (w 0x79c02a806f00f6 0x1c37287490d9e 0xcc001809b001e 0xc400a40038002)))) (q (q (q (w 0x128430586d30dc6 0x1e0ed84f31052 0xbd43d081870bb5 0x1fac445853b0676) (w 0x10ac36c85510aa6 0x8b4193400f8dba 0x2a6c0cd831303f2 0x3d40168a630912)) (q (w 0x1a344f88477001e 0x1b4c27386dd0dc6 0x13cc41484a10c16 0xc601086df03b6) (w 0xbfa025c1a70db9 0x1f3416a801f038e 0x17842ef82b30a7e 0x1b74346842b0096))) (q (q (w 0x20a4250860b0da6 0xc403780ef03b6 0x139c37184f3000e 0x7e14d86e2800f) (w 0x21c11580910e29 0x261c0a883b100de 0xbdc00f80150302 0xc00386df09e6)) (q (w 0x3c200ac0330002 0x182c36984e7001e 0x12a007c1db09e6 0x2b2200fc5511116) (w 0x8423b802f0912 0x28c400f80f3005a 0x1284305800f00de 0x1b7c0ed8007002a)))))) (q (q (q (q (w 0xc27980330dc6 0xc27480ed0002 0x25427b82f2800f 0x13cc36b811f01b2) (w 0x3e1ce86b90dc6 0x98c2bf875505e9 0x13411583f5148a 0xfdc0bf800f0762)) (q (w 0xcc04e820f07da 0x1b8c000800309e6 0x3e05780070d72 0x1b5426380bb0885) (w 0x5625086e30dae 0xcf443384030b79 0x5c406a860b01b2 0xe5c17e83070556))) (q (q (w 0x24dc03d83b1072a 0x248c0ec85b2803f 0x69451d860b0292 0x15fc01685bd0fc2) (w 0x1954522816b0012 0x5436f801f0456 0x2bc00784a100f6 0x1a34000800309e6)) (q (w 0x1ae401986dd0dc6 0x2a32004c007058e 0x1c542a884f70ece 0xb1c00180f1001f) (w 0x5601980070012 0xc7c24783b90ca9 0xdb406d86d70552 0x1c424c86390696)))) (q (q (q (w 0x2741fb801500de 0x1ae400180010066 0x2592000c007058e 0x4250807b001e) (w 0xc35c82c70012 0xc2748033000e 0x145425282428003 0x1e4c2d384610ece)) (q (w 0x2d449f4003859e 0x4088800795aa 0xd8c0b740098066 0xa74001400f83f6) (w 0xc1c21582690726 0x17416f82eb0c92 0x414292804f013e 0x6c41d8800b08e2))) (w 0x7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136351924355103),(1,5132063715993036289404727322271777),(2,1917106),(3,126458871103584),(4,136354475753503),(5,1761313),(6,767553655654936990042514931746),(7,633901773343188466615534846066),(8,128649974784033),(9,168800160716412188592305843176370319319072),(11,1917043),(12,1117021912754765944),(13,2039994),(14,8523359635189951357043),(16,174),(17,20106906153539448682002546451022028822),(18,155185875094005305429377127048888541528096),(19,824246703410585742),(20,12483534963),(21,1040432130981879922),(26,96217938911310),(27,1117021915707818015),(28,123155503128600),(29,96217938993297),(31,12214255649),(32,1139547055636545569),(33,1116996623853338792),(34,1008908581581832225),(35,130854568697998),(36,8264853000082317336609),(39,139103322112160),(40,139103993340111),(45,126456320942195),(46,9335169517713907490961),(47,626465670072868126606024441888),(49,136354945843383),(50,42540427859477222344028936863635210262),(51,299616249924842123846734176288),(53,129208119943282),(54,127005875413142),(57,16912957584),(59,15100780658),(63,136354878382177),(64,26296202859673312393682958),(65,16980467937),(66,141299459285046),(69,15503909023),(70,1117023564975587511),(71,1116992773749678110),(73,130854434480270),(75,123705729663121),(76,128655343976476),(78,15168364658),(80,106394143028113660692848672),(81,571964872362016925109367078934),(82,141304224596064),(92,14429937823),(95,102265185525793),(102,15503540393),(103,16979828850),(104,11476983951),(108,138550948593688),(111,15503646862),(112,1117021915707793522),(114,1134992875722121247),(123,87421711753358),(129,123707340349597),(131,12081004712),(135,138554237534395),(137,15772115086),(138,87971601793169),(141,86871149649950),(142,788217356501598353),(144,1058470721096081562),(151,86871888371745),(152,67706302975003145121497238),(153,1612415116274950179),(154,1445722004530806822),(155,129205167038621),(156,66800678634040638034854036),(159,8634085150472828559449),(160,1040449725516693654),(171,1040418382992457758),(174,2097359),(178,141302277398624),(180,69823362217046124644319347),(185,16980435169),(186,140751247196275),(187,4464630027627306311705),(192,1058469622255902834),(196,127008022642802),(198,103916399558813),(202,1139534414474371225),(204,15973302414),(207,14362787926),(208,1139537713747378290),(212,12550824050),(213,16980582631),(216,10604478497),(224,1917115),(230,11437526309087280939033),(237,1695927),(238,12987052816778589241376),(239,56831271426894235268499945912483307554),(245,16980467917),(255,1139539912771100786),(264,15704998032),(265,17181794535),(267,129758144512187),(280,9150512885651294593079),(283,1008908581716049953),(290,139104932872306),(326,16980459745),(327,76171477216193176596111474),(332,138552291049550),(338,102815746965618),(339,1058469621383159953),(352,113811467223155),(353,17248338062),(355,1116994974383554617),(360,63474287563835883835883534),(364,130854300237993),(368,871584749544235018415329902624),(375,127005875323022),(380,13892722831),(389,138550948642846),(392,1013406134097363089),(393,1728626),(398,36573806509514314957979673),(407,129208120270962),(415,15705333875),(416,1013410532143874201),(425,12618036865563303231567),(427,10671497359),(441,526983834202955827),(447,139104664330354),(460,134705007009907),(465,141303889018994),(466,15436898419),(467,1058448728514576498),(478,1008892088773951521),(486,123155772473377),(487,123159127916625),(501,16980582635),(507,15705358563),(511,846820506821127387566534443087),(514,12618117929805699014681),(522,12550856818),(527,824254950284402785),(531,8781690634858846077094),(538,103366643630194),(541,87971601817753),(547,9445872505652396794013),(549,138553901662310),(561,16912957555),(563,123157785501792),(565,15168102514),(566,102265185525790),(567,9150593984536695955545),(568,14362001441),(581,15167873138),(585,14765252722),(586,123709890707571),(587,120960776331378),(589,1008893738108452897),(592,14362820694),(595,15503646887),(604,9150422813659485626426),(617,14429716639),(638,9150548933144977547322),(662,8781686124661679145102),(670,1117015867252736089),(688,136351656902713),(698,3547447),(709,1585320401054588960),(711,16980492513),(721,139104597319868),(764,927843784329928762),(775,102816485294234),(852,10738720913),(856,10671562894),(863,102266796138550),(874,9150593984536695742522),(923,123155504037921),(929,16913350842),(938,3383655),(942,1117019166458323040),(947,3449209),(953,36574286124865180886564896),(975,100616455323807),(981,1396182408629731366),(984,13872496536165005320217),(985,1544801199621603384),(994,3514721),(1008,3383607),(1016,3383639),(1040,932341340804694166),(1046,3383631),(1071,13872496542762679066649),(1079,1693419987257720888),(1086,14765670587),(1087,14429708430),(1090,13892837519),(1116,14161272974),(1133,14094540954),(1139,26296202859679909463449614),(1141,1071983711954198567),(1148,138555109933242),(1175,15772115115),(1176,1958123),(1179,129207717437594),(1182,4464575989931013570585),(1183,2097387),(1188,10738720921),(1196,116010759012502),(1200,16712057057),(1213,139100771688618),(1214,12550774955),(1217,17181794511),(1218,4464580488581496635424),(1219,129207717478605),(1244,128656954998938),(1245,1802442),(1257,12617998506),(1270,7600743172038122463310),(1271,12349530278),(1273,1058472916629209118),(1282,85772108693537),(1286,1117021365884239977),(1302,15704998003),(1314,1441218405239021600),(1318,15973269646),(1319,15973072935),(1324,129205234262170),(1326,129205167079578),(1327,3210003715043029680153),(1337,128658297012326),(1339,1139534415548457120),(1340,13872496536165609562167),(1351,136355146842232),(1352,128655343992862),(1353,16912957547),(1354,128655344189494),(1364,1950091078002802717),(1366,12282232991),(1367,12483428467),(1370,102264782872600),(1372,128655343943704),(1382,136351925076083),(1396,837755302798901281),(1402,113262180851790),(1411,123155906789409),(1413,927828391167139870),(1414,15973302438),(1419,1958115),(1420,86871888756769),(1423,87421443293329),(1427,1958119),(1429,15503655095),(1434,12282306727),(1440,12617998509),(1444,2097383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457765 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2fc0d880770011 0x261a000c00101da 0x2004c525001e 0xa343a1400f8036) (w 0x7e4f68702802b 0x1012008c0110e39 0x7c437402f8f66 0x7e37e87030462)) (q (w 0xc618c8373039d 0x217a012c2690049 0x1cec0f480750062 0x4cc01283ff0c8a) (w 0x1fc43aa8767003e 0x173c2e185c70aea 0x7e250853d07ae 0x9631c87b10dc5))) (q (q (w 0x82018c8210041 0x4c40104033854e 0x1360b480208097 0x8202ac3a70041) (w 0x107c01040698622 0xae015802080e3 0x8203bc11d0041 0xec0104035806a)) (q (w 0xee00584708043 0x9420288eb0399 0x9637186390972 0x1f140508049025d) (w 0x7fc0cf8a790c06 0x10ac33c86710392 0x4342846d0cfe 0x77c18b83528093)))) (q (q (q (w 0x1f142c583d10076 0x17ec301882d0fe2 0x193a03cc42b099a 0x4c24b82230776) (w 0xd2c1aa803b0cee 0x12433a8b0b00f2 0x19ac338843d08da 0x19fc34286790cf6)) (q (w 0x13cc0e48001011e 0x26ea009c0010616 0xaac22b893f0a0e 0x2aba024c475074a) (w 0x11418e8ab50042 0x1b5c36e86d30052 0x2b34024801309da 0x7fc155852c8093))) (q (q (w 0x4c024888508ea 0x18e4010861e80f3 0x1ee36e85f9127a 0x8142ba8a4f0f55) (w 0xd5453c89850c0a 0x79c0e4887f033e 0x31418982d0810f 0xd5c01a83cf0123)) (q (w 0xd62158087005a 0x3dc2e78aa90cc1 0x12443f801f05c2 0x1bf417380130392) (w 0xb4048408780f2 0xd437e82e7010e 0x24c402481e700f6 0xba01ac01300f2))))) (q (q (q (q (w 0xbe38386410a7a 0xd438d81650a41 0x252401c40359262 0x126a03dc1050232) (w 0xbc03e80fd163e 0x1c6c37c875d04d2 0x2c01d81e700f6 0x4c03c8035020a)) (q (w 0x1ac443f801e8017 0x31418982d1005a 0x1e4390870305ce 0x1b8c0e480130092) (w 0xb4168401f8016 0xd5c07b8038805f 0x7c31680410232 0x23e4009800b0e42))) (q (q (w 0x4e21d83cc8017 0x193c1bf805d0c31 0x17c10f82230b46 0x2c185846d075e) (w 0x4047867f0ce2 0x2417d401f8392 0x1442238a770006 0x2940d883af009e)) (q (w 0x7c08280bf0616 0x433f800b0796 0x2609189488007 0x7e202835b0f65) (w 0x1ca01ac0830015 0x9a400f40338066 0x14841ef8180803f 0xa6400f819f09a6)))) (q (q (q (w 0x2421580d90066 0x24c40f384630392 0xc00580350896 0xa40ca8ae88007) (w 0x7e292817509da 0xce04b805700d1 0x4342800b0c5a 0x1da001c01b0006)) (q (w 0x11430f800b816e 0xe658f861e806b 0xe54037839d0045 0x12c29e8ab5033e) (w 0x314010808b1172 0x19c40148aaf06ae 0xdc36b86e3058e 0x8600181c909da))) (q (q (w 0x8e001803708d9 0x192014c0030116 0x2ad427e817700ea 0x125429281eb032a) (w 0x8437182c708c6 0x8c0e48029033e 0x13b401a402189da 0x187a010c0210046)) (q (w 0x13b401080230066 0x7e00f84628043 0xc19783a3127d 0x8da001c01b0042) (w 0xc5164021806a 0x41400987368047 0x149c5a4401386ae 0xce01182448053)))))) (q (q (q (q (q (w 0xce0198b170a41 0x51c2fc82c302b9 0x15d43e287ab03ba 0x29e41ab86050c06) (w 0x10ac04e819f0c3e 0x2a3c0118a7307ee 0x72400180050322 0xd600d80010ce2)) (q (w 0x1d9c0cf80390049 0x160c0c487e10fe2 0x28c123806f0afe 0x7241638003151e) (w 0x2c9c00d80010ce2 0x8c02c81a0804b 0xc201bc003000a 0x43388059018a))) (q (q (w 0x6dc2ba800c8063 0x17e42c587730b9e 0xdc36a80310da6 0xb1c01a840f004a) (w 0x1400d8a8f0322 0x1b6434681c90dae 0xa32006c0230006 0x1d0c00680258006)) (q (w 0x94010400d8006 0x360018743001a 0x2614111800b0131 0x4404e813f0c52) (w 0x13bc54881e7141a 0x3400183f7151e 0x842005c0010046 0x297c0378ab9163e)))) (q (q (q (w 0x33c33182230146 0x140c8800d09de 0xc0f38037033e 0x2a4400881c90046) (w 0x40058a8f09de 0xca005c00d0006 0xc3a1800b0a46 0xe0018743004a)) (q (w 0x1482005c085127d 0x4236400d810a 0x19bc04289828023 0x2a540ed8003001e) (w 0x232010c1db0006 0xa3c2494023867e 0xfac00840258626 0x19e44f9807e8063))) (q (q (w 0xc400180010cde 0x6c294403187d6 0x2a42018c031127e 0x1afa007c031001e) (w 0x22c03f40318006 0x37c4ac802e8067 0x19c36e8089018a 0x11bc57a80710bf2)) (q (w 0x12840108acd09da 0x6c00780310066 0x2c54a402188ce 0x1fc017c00f0006) (w 0x3e015800e8067 0x6c0108033005e 0x1b02003c0070057 0x84001802b001e))))) (q (q (q (q (w 0x16c0184007800e 0xc2c0418a90801f 0x86003801b0002 0x1c001800b0029) (w 0x24c42c780248017 0x541fb846a802b 0x1c010800f0016 0x494556400f8036)) (q (w 0x5cc54981568043 0x44000800f000e 0x80409082d88023 0x1b44ac812301f2) (w 0x2cac044879f01be 0x129c59380630046 0x1c008800b001e 0x5cc07087428047))) (q (q (w 0x44005800f0046 0xa4003400b800e 0x19e2003c00b001e 0x1c001803f00fe) (w 0x163c185400b8002 0x2a4400589310002 0x2fc4f9400b8002 0x4548400f800e)) (q (w 0x60058001001e 0x41439b8013004d 0x1aa40018007007e 0x2e0038001020a) (w 0x1c01f80010042 0x7c005400f8006 0x400a80070002 0x2c0038003007e)))) (q (q (q (w 0x281424583408023 0x441fb8a2d0206 0x1c0008003007e 0x1e7a005c00f0016) (w 0x40058105094e 0x6c0018007007e 0xe064821c8003 0x274c030851310f9)) (q (w 0x85c08780030002 0xe000892f074a 0x324003c0550001 0x2001c0010006) (w 0x6a4000400b925e 0x460648000801f 0x200ac0c10001 0x864000401b818e))) (q (q (w 0x8610e8000803f 0x2011c97d0001 0x8d40004025841a 0xa61198000804f) (w 0x2015c2a50001 0x24c000402f9682 0xce4e980008063 0x201aca590001)) (q (w 0x634000403794ba 0xee08980008073 0x201fc4150001 0x25ec00040418346) (w 0x1260878000808b 0x2025c1c10001 0x183c00040198032 0x14621a8000809f))))))) (q (q (q (q (q (w 0x202ac0b90001 0x1ac000401d803a 0x609b800080af 0x27ba001c0030095) (w 0x27ba02dc1f5166a 0x8c068810703e2 0x9c017405b80b6 0x1c0254027820e)) (q (w 0xbe0208036800f 0x12020c00b002d 0xdc0024025804a 0x14020800e800b) (w 0xc0668026801f 0x1a1a013c00f009e 0x158427286cf0102 0x24dc1ca83df0272))) (q (q (w 0x14841a48529033e 0x10c5868147083a 0xd401d802d164e 0x12402c805300c2) (w 0xc002800f004e 0x160078003019a 0x9e022804f020d 0x2c62002c005002d)) (q (w 0x66408382f90052 0xc593801f009e 0x46a01ac00f000a 0x41c01e802901ca) (w 0xd400f804f0332 0x3c0018b27004e 0x3c00180cd000a 0x3340834005800e)))) (q (q (q (w 0x3e09a8a44800f 0x2c32002c0110009 0x129c593833f0016 0xfc001800500c6) (w 0x239c3434005800a 0x13840f084e50d9e 0x1341e484190652 0x12406681070072)) (q (w 0xe640cf82c11372 0xb41ca88db0282 0x149c02c819100c2 0x13c010801f0332) (w 0x140d58b271692 0x8600880410006 0x149c1de8001000d 0x5c01b821300b2))) (q (q (w 0xc00280410042 0x6020804f0022 0x400a8961160d 0xc0028b270042) (w 0x402b804a8003 0x16c58640018006 0x1400084a7149a 0x12a000c003164e)) (q (w 0xe400f40058016 0x11c00f40078276 0x51c007400b910a 0x3410f8191161a) (w 0x2c9c00c8033006e 0x5c0018001000a 0x260048a04801b 0x340828115079a))))) (q (q (q (w 0x1402a801d000e 0x1401580010006 0x1c12002c0010036 0xf3c272872305a2) (w 0x149c030802d06ae 0x6ac10980370076 0x15400e80230016 0xd5c0184007964e)) (q (w 0x1400380168017 0x1600180010022 0x7c00980290011 0x2c002810501fe) (w 0x2c9c00e80230022 0x1600080550006 0x1402b802500a1 0x6c002802b0006))) (q (w 0xcfc21340058002 0x44177802f110a 0x154593801d0046 0xc00284a70002) (w 0x5007e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h24 h32 h56 h59 h61 h73 h95 h97 h109 h111 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457765 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z1446 u96 96),(R u34 (R u18 Z2557 18) 34),Z3862⟩,⟨(R u73 Z542 73),(R u34 Z1800 34),(R u56 Z2871 56),Z3976⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2089 u9 9) u45 45),Z3214,Z4111⟩,⟨Z1167,Z2269,Z3615,Z1167⟩⟩,⟨⟨Z256,(R u32 Z1501 32),(R Z2642 u123 123),(R Z3904 u8 8)⟩,⟨Z610,Z1856,(R Z2963 u125 125),(R Z4018 u23 23)⟩,⟨Z808,(R u34 Z2134 34),(R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127),Z4139⟩,⟨(R u73 Z1271 73),Z2342,Z3670,(R u73 Z1271 73)⟩⟩,⟨⟨Z383,(R Z1552 u96 96),(R u61 Z2708 61),Z3931⟩,⟨(R u109 Z654 109),(R u98 Z1937 98),Z3016,Z4041⟩,⟨(R u82 Z912 82),(R (R Z2217 u111 111) u123 123),Z3341,Z4160⟩,⟨(R u82 Z1328 82),Z2369,Z3756,(R u82 Z1328 82)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2753,Z3955⟩,⟨Z718,Z2013,(R Z3121 u123 123),Z4062⟩,⟨(R u82 Z1011 82),Z2242,Z3496,(R u82 Z1011 82)⟩,⟨Z1394,Z2478,Z3792,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u61 Z1466 61),(R u98 (R u82 Z2583 82) 98),Z3868⟩,⟨(R u73 Z550 73),(R u98 Z1826 98),Z2912,(R Z3981 u23 23)⟩,⟨(R u32 Z780 32),(R u109 (R u73 Z2097 73) 109),Z3218,Z4116⟩,⟨(R Z1178 u88 88),Z2275,Z3619,(R Z1178 u88 88)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u32 Z1513 32),Z2647,(R Z3913 u8 8)⟩,⟨Z615,(R u109 Z1886 109),Z2969,(R Z4025 u23 23)⟩,⟨Z816,(R u98 Z2154 98),(R (R Z3316 u96 96) u120 120),Z4144⟩,⟨(R u73 Z1280 73),(R Z2354 u45 45),Z3684,(R u73 Z1280 73)⟩⟩,⟨⟨(R Z402 u88 88),(R u34 (R u1 Z1663 1) 34),Z2732,Z3937⟩,⟨(R u109 (R u73 Z663 73) 109),(R u98 Z1948 98),(R (R Z3093 u59 59) u64 64),Z4045⟩,⟨Z937,(R (R Z2222 u111 111) u123 123),Z3452,Z4167⟩,⟨Z1341,Z2381,Z3761,Z1341⟩⟩,⟨⟨(R u73 Z489 73),Z1763,Z2788,Z3960⟩,⟨Z722,(R u56 Z2025 56),(R u63 (R u61 Z3128 61) 63),Z4081⟩,⟨Z1053,Z2254,Z3559,Z1053⟩,⟨Z1404,(R Z2485 u111 111),Z3817,Z1404⟩⟩⟩,⟨⟨⟨Z184,Z1481,(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨Z565,(R u98 Z1836 98),Z2922,Z3999⟩,⟨(R u32 Z787 32),(R u73 Z2106 73),Z3222,Z4121⟩,⟨Z1235,(R u109 Z2320 109),Z3637,Z1235⟩⟩,⟨⟨Z318,Z1533,(R Z2671 u20 20),Z3918⟩,⟨Z620,(R u34 Z1910 34),Z2992,(R Z4029 u23 23)⟩,⟨(R Z829 u96 96),Z2166,Z3324,Z4150⟩,⟨(R u18 Z1302 18),(R u109 Z2359 109),Z3704,(R u18 Z1302 18)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u34 Z1723 34),Z2739,(R Z3943 u23 23)⟩,⟨Z694,(R (R Z1982 u47 47) u55 55),Z3110,Z4051⟩,⟨Z950,Z2227,Z3463,Z950⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),Z3765,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z518,Z1777,(R Z2805 u120 120),Z3965⟩,⟨(R (R Z747 u31 31) u47 47),Z2042,(R u61 (R Z3149 u45 45) 61),Z4097⟩,⟨(R (R Z1072 u69 69) u81 81),Z2258,Z3577,(R (R Z1072 u69 69) u81 81)⟩,⟨Z1424,Z2511,Z3830,Z1424⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1497 u95 95) u125 125),Z2624,(R Z3897 u8 8)⟩,⟨Z598,(R u98 Z1841 98),Z2958,Z4011⟩,⟨(R u32 Z796 32),(R u34 Z2125 34),(R Z3226 u125 125),Z4134⟩,⟨(R Z1260 u9 9),(R (R u109 Z2327 109) u125 125),Z3651,(R Z1260 u9 9)⟩⟩,⟨⟨Z336,Z1545,(R Z2696 u120 120),Z3924⟩,⟨Z647,(R u34 Z1922 34),Z2998,Z4034⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R (R Z2193 u47 47) u59 59),Z3333,Z4155⟩,⟨(R u82 Z1316 82),(R u109 Z2364 109),Z3721,(R u82 Z1316 82)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u98 Z1737 98),(R Z2748 u125 125),Z3949⟩,⟨Z710,(R Z2008 u111 111),Z3114,Z4057⟩,⟨(R (R Z966 u67 67) u81 81),Z2231,Z3488,(R (R Z966 u67 67) u81 81)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2461 u64 64),Z3784,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z530,(R (R Z1794 u67 67) u97 97),(R u127 Z2849 127),Z3972⟩,⟨Z752,Z2055,(R u61 Z3185 61),Z4105⟩,⟨(R u82 Z1119 82),Z2265,Z3594,(R u82 Z1119 82)⟩,⟨Z1436,(R (R Z2538 u81 81) u97 97),Z3854,Z1436⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1447,(R u34 (R u18 Z2560 18) 34),Z3863⟩,⟨Z544,(R u34 Z1810 34),(R u56 (R u24 Z2872 24) 56),Z3978⟩,⟨(R (R Z776 u95 95) u111 111),(R u109 Z2091 109),Z3215,Z4112⟩,⟨Z1168,Z2270,Z3616,Z1168⟩⟩,⟨⟨Z287,(R u32 Z1503 32),Z2643,(R Z3906 u8 8)⟩,⟨Z612,(R Z1877 u45 45),(R (R Z2964 u123 123) u125 125),(R Z4020 u23 23)⟩,⟨Z810,(R u98 Z2145 98),(R u127 Z3291 127),Z4140⟩,⟨(R u73 Z1273 73),Z2343,Z3672,(R u73 Z1273 73)⟩⟩,⟨⟨Z386,(R u32 (R u24 Z1617 24) 32),(R u61 Z2717 61),Z3933⟩,⟨(R u73 Z656 73),(R u98 Z1938 98),Z3017,Z4042⟩,⟨(R u82 Z914 82),(R Z2218 u111 111),Z3388,Z4161⟩,⟨(R u82 Z1329 82),Z2370,Z3758,(R u82 Z1329 82)⟩⟩,⟨⟨(R u73 Z455 73),Z1746,(R u56 Z2767 56),Z3956⟩,⟨Z719,(R u56 Z2014 56),(R Z3122 u123 123),Z4063⟩,⟨(R Z1021 u88 88),Z2250,Z3498,(R Z1021 u88 88)⟩,⟨(R u32 Z1395 32),(R Z2482 u111 111),Z3794,(R u32 Z1395 32)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1468 u31 31),(R u98 (R u82 Z2586 82) 98),Z3869⟩,⟨(R u73 Z551 73),(R u98 Z1827 98),(R u61 Z2917 61),Z3983⟩,⟨Z781,(R u73 Z2100 73),Z3219,Z4117⟩,⟨(R (R Z1179 u88 88) u95 95),(R u109 Z2307 109),Z3620,(R (R Z1179 u88 88) u95 95)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u32 Z1516 32),(R u56 Z2652 56),(R Z3915 u8 8)⟩,⟨Z616,(R u109 Z1892 109),Z2977,(R Z4026 u23 23)⟩,⟨Z818,(R u98 Z2157 98),Z3317,Z4147⟩,⟨Z1288,(R u109 Z2356 109),Z3686,Z1288⟩⟩,⟨⟨(R Z403 u88 88),(R u34 (R u1 Z1666 1) 34),Z2733,Z3938⟩,⟨Z671,Z1955,(R (R Z3094 u59 59) u64 64),Z4047⟩,⟨(R (R Z938 u20 20) u23 23),Z2223,Z3458,(R (R Z938 u20 20) u23 23)⟩,⟨Z1349,Z2435,Z3762,Z1349⟩⟩,⟨⟨Z497,Z1764,Z2789,Z3961⟩,⟨Z723,(R u56 Z2028 56),(R u63 (R u61 Z3135 61) 63),Z4085⟩,⟨Z1058,Z2255,Z3560,Z1058⟩,⟨(R u32 Z1407 32),(R Z2486 u111 111),Z3823,(R u32 Z1407 32)⟩⟩⟩,⟨⟨⟨Z185,Z1490,(R (R Z2616 u55 55) u59 59),Z3881⟩,⟨Z588,(R u98 Z1837 98),(R u61 Z2931 61),Z4002⟩,⟨(R u32 Z789 32),(R u109 (R u73 Z2109 73) 109),Z3223,Z4122⟩,⟨Z1236,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3639,Z1236⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z1534,Z2681,Z3919⟩,⟨Z621,(R u34 Z1911 34),Z2994,(R Z4031 u23 23)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2170,Z3325,Z4151⟩,⟨(R u18 Z1303 18),(R u109 Z2361 109),Z3706,(R u18 Z1303 18)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u34 (R Z1729 u2 2) 34),Z2742,Z3944⟩,⟨Z695,(R (R Z1983 u47 47) u55 55),Z3111,Z4053⟩,⟨Z952,Z2228,Z3464,Z952⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2458 u47 47) u64 64),Z3769,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z519,Z1778,(R u127 Z2843 127),Z3967⟩,⟨(R (R Z748 u31 31) u47 47),Z2044,Z3177,Z4099⟩,⟨(R (R Z1075 u69 69) u81 81),Z2259,Z3578,(R (R Z1075 u69 69) u81 81)⟩,⟨Z1428,Z2513,Z3831,Z1428⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z1498 u125 125),Z2633,(R (R Z3900 u8 8) u23 23)⟩,⟨Z601,Z1850,(R (R Z2959 u123 123) u125 125),Z4013⟩,⟨Z804,(R u34 Z2128 34),(R Z3227 u125 125),Z4135⟩,⟨Z1265,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3661,Z1265⟩⟩,⟨⟨Z346,Z1546,(R Z2699 u120 120),Z3926⟩,⟨(R u109 Z648 109),Z1929,Z3003,Z4036⟩,⟨(R u82 Z906 82),(R (R Z2195 u47 47) u59 59),Z3335,Z4156⟩,⟨(R u82 Z1319 82),(R u109 Z2365 109),Z3722,(R u82 Z1319 82)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u98 Z1739 98),(R Z2750 u125 125),Z3950⟩,⟨Z711,(R Z2009 u111 111),(R Z3118 u123 123),Z4058⟩,⟨(R u82 Z998 82),Z2233,Z3489,(R u82 Z998 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2473,Z3787,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z531,(R (R Z1795 u67 67) u97 97),(R u127 Z2850 127),Z3973⟩,⟨(R Z772 u111 111),(R Z2060 u120 120),(R u61 Z3187 61),Z4107⟩,⟨(R u82 Z1120 82),Z2266,Z3602,(R u82 Z1120 82)⟩,⟨Z1440,(R (R Z2539 u81 81) u97 97),Z3858,Z1440⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u61 Z1454 61),(R u34 (R u18 Z2561 18) 34),Z3864⟩,⟨Z545,(R u34 Z1811 34),(R u56 (R u24 Z2878 24) 56),Z3979⟩,⟨Z777,(R u73 Z2094 73),Z3216,Z4113⟩,⟨Z1171,Z2271,Z3617,Z1171⟩⟩,⟨⟨Z288,(R u32 Z1504 32),(R Z2645 u123 123),(R Z3907 u8 8)⟩,⟨Z613,(R u109 Z1880 109),Z2965,(R Z4022 u23 23)⟩,⟨Z812,(R u98 Z2148 98),(R u127 Z3293 127),Z4142⟩,⟨Z1274,Z2344,Z3680,Z1274⟩⟩,⟨⟨Z392,(R u32 (R u24 Z1623 24) 32),Z2729,Z3934⟩,⟨(R u109 (R u73 Z657 73) 109),(R u98 Z1942 98),Z3071,Z4043⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2219 u111 111) u123 123),Z3439,Z4165⟩,⟨(R u82 Z1332 82),Z2371,Z3759,(R u82 Z1332 82)⟩⟩,⟨⟨(R u73 Z486 73),Z1751,(R Z2778 u22 22),Z3958⟩,⟨Z720,Z2016,(R u63 (R u61 Z3125 61) 63),Z4064⟩,⟨Z1023,Z2252,Z3500,Z1023⟩,⟨(R u32 Z1400 32),(R Z2483 u111 111),Z3799,(R u32 Z1400 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1478,(R u98 (R u82 Z2587 82) 98),Z3872⟩,⟨(R u73 Z554 73),(R u98 Z1828 98),(R u61 Z2918 61),Z3985⟩,⟨(R u32 Z783 32),(R u109 Z2102 109),Z3220,Z4118⟩,⟨(R (R Z1180 u88 88) u95 95),(R u109 Z2309 109),Z3632,(R (R Z1180 u88 88) u95 95)⟩⟩,⟨⟨Z300,(R Z1525 u22 22),(R u56 Z2653 56),(R Z3916 u8 8)⟩,⟨Z617,(R (R Z1901 u69 69) u97 97),Z2978,(R Z4027 u23 23)⟩,⟨Z821,(R u98 Z2158 98),Z3318,Z4148⟩,⟨(R u18 Z1293 18),(R u109 Z2357 109),Z3688,(R u18 Z1293 18)⟩⟩,⟨⟨(R Z404 u88 88),(R u34 (R u1 Z1668 1) 34),Z2736,Z3939⟩,⟨Z677,Z1958,(R (R Z3096 u59 59) u64 64),Z4048⟩,⟨(R (R Z940 u20 20) u23 23),Z2224,Z3460,(R (R Z940 u20 20) u23 23)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2446,Z3763,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z498,Z1768,Z2799,(R Z3963 u23 23)⟩,⟨Z724,Z2039,(R u63 (R u61 Z3137 61) 63),Z4091⟩,⟨Z1064,Z2256,Z3572,Z1064⟩,⟨(R u32 Z1413 32),Z2488,Z3826,(R u32 Z1413 32)⟩⟩⟩,⟨⟨⟨Z186,(R (R Z1495 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),(R Z3895 u8 8)⟩,⟨Z590,(R u98 Z1839 98),Z2946,Z4005⟩,⟨Z790,(R u34 Z2119 34),(R Z3224 u125 125),Z4123⟩,⟨Z1239,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3641,Z1239⟩⟩,⟨⟨Z334,Z1535,Z2682,(R Z3922 u23 23)⟩,⟨(R (R Z643 u9 9) u45 45),(R u34 Z1916 34),Z2995,(R Z4032 u23 23)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2179,Z3327,Z4152⟩,⟨(R u18 Z1305 18),(R u109 Z2362 109),Z3716,(R u18 Z1305 18)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u98 Z1735 98),Z2745,Z3945⟩,⟨Z703,(R (R Z1984 u47 47) u55 55),Z3112,Z4054⟩,⟨Z961,Z2229,Z3465,Z961⟩,⟨Z1375,(R (R Z2459 u47 47) u64 64),Z3773,Z1375⟩⟩,⟨⟨Z522,Z1780,(R u127 Z2846 127),Z3969⟩,⟨(R (R Z749 u31 31) u47 47),Z2046,(R u61 Z3183 61),Z4101⟩,⟨(R u82 Z1107 82),Z2261,Z3579,(R u82 Z1107 82)⟩,⟨Z1429,Z2525,Z3848,Z1429⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z1499 u95 95) u125 125),Z2636,(R Z3901 u8 8)⟩,⟨Z606,Z1852,(R (R Z2960 u123 123) u125 125),Z4015⟩,⟨Z805,(R u34 Z2131 34),(R Z3228 u125 125),Z4136⟩,⟨(R u73 Z1267 73),Z2329,Z3665,(R u73 Z1267 73)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z1547 u96 96),Z2700,Z3928⟩,⟨(R u73 Z650 73),(R u98 Z1932 98),Z3004,Z4038⟩,⟨(R u82 Z909 82),(R (R Z2196 u47 47) u59 59),Z3337,Z4157⟩,⟨(R u82 Z1323 82),Z2367,Z3724,(R u82 Z1323 82)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u98 Z1740 98),(R Z2751 u125 125),Z3952⟩,⟨Z713,(R Z2010 u111 111),(R Z3119 u123 123),Z4059⟩,⟨(R u82 Z1000 82),Z2235,Z3493,(R u82 Z1000 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2474,Z3789,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u73 Z539 73),(R (R Z1796 u67 67) u97 97),(R u127 Z2852 127),Z3974⟩,⟨(R (R Z773 u95 95) u111 111),Z2064,Z3194,Z4108⟩,⟨(R u82 Z1121 82),Z2267,Z3613,(R u82 Z1121 82)⟩,⟨(R Z1441 u96 96),Z2541,Z3860,(R Z1441 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u61 Z1457 61),(R u98 (R u82 Z2577 82) 98),Z3866⟩,⟨Z548,(R u34 Z1813 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3980⟩,⟨Z778,(R u109 Z2096 109),Z3217,Z4115⟩,⟨(R (R Z1177 u88 88) u95 95),Z2273,Z3618,(R (R Z1177 u88 88) u95 95)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u32 Z1512 32),(R Z2646 u123 123),(R Z3909 u8 8)⟩,⟨Z614,Z1881,Z2968,(R Z4023 u23 23)⟩,⟨Z814,(R u98 Z2151 98),(R u127 Z3296 127),Z4143⟩,⟨(R u73 Z1277 73),Z2345,Z3683,(R u73 Z1277 73)⟩⟩,⟨⟨(R Z400 u88 88),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2730,Z3935⟩,⟨(R u109 Z660 109),(R u98 Z1943 98),(R (R Z3092 u59 59) u64 64),Z4044⟩,⟨Z917,(R (R Z2221 u111 111) u123 123),Z3445,Z4166⟩,⟨(R u82 Z1334 82),Z2374,Z3760,(R u82 Z1334 82)⟩⟩,⟨⟨(R u73 Z488 73),Z1752,Z2787,Z3959⟩,⟨Z721,(R u56 Z2019 56),(R u63 (R u61 Z3126 61) 63),Z4079⟩,⟨Z1051,Z2253,Z3506,Z1051⟩,⟨(R u32 Z1401 32),(R Z2484 u111 111),Z3813,(R u32 Z1401 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1479,Z2594,Z3874⟩,⟨Z557,(R u98 Z1829 98),(R u61 Z2919 61),Z3995⟩,⟨Z784,(R u109 (R u73 Z2103 73) 109),Z3221,Z4119⟩,⟨(R Z1181 u95 95),(R u109 Z2311 109),Z3635,(R Z1181 u95 95)⟩⟩,⟨⟨Z315,Z1532,(R u56 Z2664 56),(R Z3917 u8 8)⟩,⟨Z618,Z1905,Z2990,(R Z4028 u23 23)⟩,⟨(R Z826 u96 96),(R u98 Z2160 98),Z3321,Z4149⟩,⟨(R u18 Z1297 18),(R u109 Z2358 109),Z3703,(R u18 Z1297 18)⟩⟩,⟨⟨(R Z405 u88 88),(R u34 (R u1 Z1669 1) 34),Z2738,Z3940⟩,⟨Z681,(R (R Z1979 u47 47) u55 55),Z3108,Z4049⟩,⟨Z948,Z2226,Z3462,Z948⟩,⟨(R (R Z1364 u31 31) u59 59),Z2448,Z3764,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z512,Z1770,(R Z2802 u120 120),Z3964⟩,⟨Z735,Z2041,(R u63 (R u61 Z3139 61) 63),Z4093⟩,⟨(R (R Z1070 u69 69) u81 81),Z2257,Z3575,(R (R Z1070 u69 69) u81 81)⟩,⟨Z1423,Z2499,Z3829,Z1423⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1496 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),(R Z3896 u8 8)⟩,⟨Z594,(R u98 Z1840 98),Z2948,Z4007⟩,⟨(R u32 Z793 32),(R u34 Z2122 34),(R Z3225 u125 125),Z4133⟩,⟨Z1248,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3642,Z1248⟩⟩,⟨⟨Z335,Z1536,Z2693,Z3923⟩,⟨(R u73 Z645 73),(R u34 Z1918 34),Z2997,(R Z4033 u23 23)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2191 u47 47) u59 59),Z3328,Z4153⟩,⟨(R u18 Z1306 18),(R u109 Z2363 109),Z3719,(R u18 Z1306 18)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u98 Z1736 98),(R Z2747 u125 125),Z3947⟩,⟨Z709,(R Z2005 u111 111),Z3113,Z4056⟩,⟨(R (R Z964 u67 67) u81 81),Z2230,Z3467,(R (R Z964 u67 67) u81 81)⟩,⟨(R Z1388 u95 95),(R (R Z2460 u47 47) u64 64),Z3774,(R Z1388 u95 95)⟩⟩,⟨⟨Z529,Z1789,(R u127 Z2847 127),Z3970⟩,⟨(R (R Z750 u31 31) u47 47),Z2052,(R u61 Z3184 61),Z4103⟩,⟨(R u82 Z1109 82),Z2262,Z3593,(R u82 Z1109 82)⟩,⟨Z1430,(R (R Z2537 u81 81) u97 97),Z3849,Z1430⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1500,(R Z2641 u123 123),(R Z3902 u8 8)⟩,⟨Z607,Z1855,(R (R Z2961 u123 123) u125 125),(R Z4017 u23 23)⟩,⟨Z807,(R u34 Z2132 34),(R u127 Z3250 127),Z4138⟩,⟨Z1268,Z2341,Z3668,Z1268⟩⟩,⟨⟨Z380,(R Z1548 u96 96),(R u61 Z2705 61),Z3929⟩,⟨(R u109 (R u73 Z651 73) 109),(R u98 Z1936 98),Z3015,Z4039⟩,⟨(R u82 Z910 82),Z2198,Z3339,Z4159⟩,⟨(R u82 Z1325 82),Z2368,Z3745,(R u82 Z1325 82)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u98 Z1742 98),(R Z2752 u125 125),Z3954⟩,⟨Z715,Z2011,(R Z3120 u123 123),Z4060⟩,⟨(R u82 Z1010 82),Z2240,Z3495,(R u82 Z1010 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2477,Z3791,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u73 Z541 73),Z1799,(R Z2855 u120 120),Z3975⟩,⟨(R (R Z774 u95 95) u111 111),Z2067,(R Z3203 u64 64),Z4109⟩,⟨(R Z1126 u88 88),Z2268,Z3614,(R Z1126 u88 88)⟩,⟨(R Z1442 u96 96),(R u34 (R u18 Z2551 18) 34),Z3861,(R Z1442 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
